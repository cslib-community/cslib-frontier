/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.HamiltonianCycle.FormulaGraph
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Characteristic-Free Reversible Switch-Gadget Reduction from Boolean Sums of Formulas to `HC`

This module constructs Valiant's characteristic-free (`[CommSemiring K]`) directed Hamiltonian cycle
reduction from the Boolean sum of any compiled `GatedDAG K n m k` (and hence any arithmetic
formula `F : Formula (arithSignature K) (n + m)`) to the directed Hamiltonian cycle sum
`Matrix.hamiltonianCycleSum`, with **exact weight-preserving bijection** between valid Hamiltonian
cycles and pairs `(α, S)` of a Boolean assignment `α : Fin m → Bool` and an active `src → snk`
path `S : Finset (Fin k)`.

Unlike the permanent selector gadget (which requires `2 * half = 1` to cancel spurious cycle covers
of length-`2` rosettes), every gadget here uses purely combinatorial 3-vertex reversible XOR
switches (`a ↔ b ↔ c`) and directed bypasses, so there are zero cancellations and the identity
holds identically over every commutative semiring `K` (including characteristic `2`).

## Main definitions

* `Cslib.Circuits.Arithmetic.GatedDAG.HCVertex`: vertex type of the switch-gadget graph.
* `Cslib.Circuits.Arithmetic.GatedDAG.hcMatrix`: specialization matrix of the switch-gadget graph.

## Main results

* `Cslib.Circuits.Arithmetic.GatedDAG.hamiltonianCycleSum_hcMatrix`:
  `(hcMatrix G).hamiltonianCycleSum = ∑ α : Fin m → Bool, G.evalPoly α` over every commutative
  semiring `K`.
* `Cslib.Circuits.Arithmetic.isProjection_booleanSum_formula_hamiltonianCycleSum`:
  `booleanSum m (F.eval ...)` is a Valiant projection of
  `(genericMatrix K (22 * F.size + 3 * m + 15)).hamiltonianCycleSum` over every `[CommSemiring K]`.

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

/-- Lexicographic enumeration of all pairs `(u, v) : Fin N × Fin N`. -/
private def pairList (N : ℕ) : List (Fin N × Fin N) :=
  (List.finRange N).flatMap fun u => (List.finRange N).map fun v => (u, v)

private theorem nodup_pairList (N : ℕ) : (pairList N).Nodup := by
  dsimp only [pairList]
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => (List.nodup_finRange N).map fun _ _ h => (Prod.mk.inj h).2, ?_⟩
  refine (List.nodup_finRange N).pairwise_of_forall_ne fun u _ v _ huv => ?_
  intro p hp1 hp2
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hp1
  obtain ⟨_, _, heq⟩ := List.mem_map.1 hp2
  exact huv (Prod.mk.inj heq).1.symm

private theorem mem_pairList {N : ℕ} (p : Fin N × Fin N) : p ∈ pairList N :=
  List.mem_flatMap.2 ⟨p.1, List.mem_finRange p.1,
    List.mem_map.2 ⟨p.2, List.mem_finRange p.2, rfl⟩⟩

/-- Ordered, duplicate-free list of DAG edges `(u, v)` gated by Boolean variable `r : Fin m`. -/
private def gatedList (G : GatedDAG K n m k) (r : Fin m) :
    List (Fin (k + 2) × Fin (k + 2)) :=
  (pairList (k + 2)).filter fun p =>
    match G.edge p.1 p.2 with
    | some (_, some r') => decide (r' = r)
    | _ => false

private theorem nodup_gatedList (G : GatedDAG K n m k) (r : Fin m) : (gatedList G r).Nodup :=
  (nodup_pairList (k + 2)).filter _

private theorem mem_gatedList_iff (G : GatedDAG K n m k) (r : Fin m)
    (p : Fin (k + 2) × Fin (k + 2)) :
    p ∈ gatedList G r ↔ ∃ wt, G.edge p.1 p.2 = some (wt, some r) := by
  dsimp only [gatedList]
  rw [List.mem_filter]
  refine ⟨fun ⟨_, h⟩ => ?_, fun ⟨wt, h⟩ => ⟨mem_pairList p, by rw [h]; exact decide_eq_true rfl⟩⟩
  cases he : G.edge p.1 p.2 with
  | none => rw [he] at h; cases h
  | some q =>
    rcases q with ⟨wt, g⟩
    cases g with
    | none => rw [he] at h; cases h
    | some r' =>
      rw [he] at h
      have hrr : r' = r := of_decide_eq_true h
      subst hrr
      exact ⟨wt, rfl⟩

/-- Number of edges in `G` gated by Boolean variable `r : Fin m`. -/
def segCount (G : GatedDAG K n m k) (r : Fin m) : ℕ :=
  (gatedList G r).length

private theorem sum_segCount_eq_gatedEdgeCount (G : GatedDAG K n m k) :
    ∑ r : Fin m, segCount G r = G.gatedEdgeCount := by
  have hcard : ∀ r : Fin m, segCount G r = (gatedList G r).toFinset.card := fun r =>
    (List.toFinset_card_of_nodup (nodup_gatedList G r)).symm
  simp_rw [hcard]
  rw [← Finset.card_biUnion]
  · refine congrArg Finset.card (Finset.ext fun p => ?_)
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset, mem_gatedList_iff,
      Finset.mem_filter]
    constructor
    · rintro ⟨r, wt, he⟩; rw [he]; rfl
    · intro h
      cases he : G.edge p.1 p.2 with
      | none => rw [he] at h; cases h
      | some q =>
        rcases q with ⟨wt, g⟩
        cases g with
        | none => rw [he] at h; cases h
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

/-- The `l`-th edge of `G` gated by variable `r`. -/
private def gatedEdge (G : GatedDAG K n m k) (r : Fin m) (l : Fin (segCount G r)) :
    Fin (k + 2) × Fin (k + 2) :=
  (gatedList G r)[l.val]

private theorem gatedEdge_mem (G : GatedDAG K n m k) (r : Fin m) (l : Fin (segCount G r)) :
    gatedEdge G r l ∈ gatedList G r :=
  List.getElem_mem l.isLt

private theorem gatedEdge_spec (G : GatedDAG K n m k) (r : Fin m) (l : Fin (segCount G r)) :
    ∃ wt, G.edge (gatedEdge G r l).1 (gatedEdge G r l).2 = some (wt, some r) :=
  (mem_gatedList_iff G r _).1 (gatedEdge_mem G r l)

private theorem gatedEdge_lt (G : GatedDAG K n m k) (r : Fin m) (l : Fin (segCount G r)) :
    (gatedEdge G r l).1.val < (gatedEdge G r l).2.val := by
  obtain ⟨wt, h⟩ := gatedEdge_spec G r l
  exact G.acyclic _ _ (by rw [h]; rfl)

private theorem gatedEdge_inj_same (G : GatedDAG K n m k) (r : Fin m)
    {l₁ l₂ : Fin (segCount G r)} (h : gatedEdge G r l₁ = gatedEdge G r l₂) : l₁ = l₂ :=
  Fin.ext ((List.Nodup.getElem_inj_iff (nodup_gatedList G r)).1 h)

private theorem gatedEdge_gate_eq (G : GatedDAG K n m k) {r₁ r₂ : Fin m}
    {l₁ : Fin (segCount G r₁)} {l₂ : Fin (segCount G r₂)}
    (h : gatedEdge G r₁ l₁ = gatedEdge G r₂ l₂) : r₁ = r₂ := by
  obtain ⟨wt₁, h1⟩ := gatedEdge_spec G r₁ l₁
  obtain ⟨wt₂, h2⟩ := gatedEdge_spec G r₂ l₂
  rw [h, h2] at h1
  exact Option.some.inj (Prod.mk.inj (Option.some.inj h1)).2.symm

/-- Weight label of the `l`-th edge gated by `r`. -/
private def gatedEdgeWeight [Zero K] (G : GatedDAG K n m k) (r : Fin m)
    (l : Fin (segCount G r)) : Fin n ⊕ K :=
  match G.edge (gatedEdge G r l).1 (gatedEdge G r l).2 with
  | some (wt, _) => wt
  | none => .inr 0

/-- Find the first index of `x` in `l`, returning `Option (Fin l.length)`. -/
private def listFindFinIdx {α : Type*} [DecidableEq α] : (l : List α) → α → Option (Fin l.length)
  | [], _ => none
  | a :: tl, x =>
    if a = x then some ⟨0, Nat.zero_lt_succ _⟩
    else (listFindFinIdx tl x).map fun i => ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

private theorem listFindFinIdx_getElem {α : Type*} [DecidableEq α] :
    ∀ (l : List α) (x : α) (i : Fin l.length),
      listFindFinIdx l x = some i → l[i.val] = x
  | [], _, i, _ => i.elim0
  | a :: tl, x, i, h => by
    dsimp only [listFindFinIdx] at h
    by_cases hax : a = x
    · rw [ite_eq_left hax] at h
      cases h
      exact hax
    · rw [ite_eq_right hax] at h
      cases hf : listFindFinIdx tl x with
      | none => rw [hf] at h; cases h
      | some j =>
        rw [hf, Option.map_some] at h
        cases h
        exact listFindFinIdx_getElem tl x j hf

private theorem listFindFinIdx_isSome_of_mem {α : Type*} [DecidableEq α] :
    ∀ (l : List α) {x : α}, x ∈ l → (listFindFinIdx l x).isSome
  | [], _, h => by cases h
  | a :: tl, x, h => by
    dsimp only [listFindFinIdx]
    by_cases hax : a = x
    · rw [ite_eq_left hax]; rfl
    · rw [ite_eq_right hax]
      rcases List.mem_cons.1 h with rfl | htl
      · exact absurd rfl hax
      · have ih := listFindFinIdx_isSome_of_mem tl htl
        cases hf : listFindFinIdx tl x with
        | none => rw [hf] at ih; cases ih
        | some j => rfl

/-- Lookup index of a gated edge `p` inside `gatedList G r`. -/
private def findGatedIdx (G : GatedDAG K n m k) (r : Fin m)
    (p : Fin (k + 2) × Fin (k + 2)) : Option (Fin (segCount G r)) :=
  listFindFinIdx (gatedList G r) p

private theorem findGatedIdx_eq_some (G : GatedDAG K n m k) (r : Fin m)
    {p : Fin (k + 2) × Fin (k + 2)} (hp : p ∈ gatedList G r) :
    ∃ l : Fin (segCount G r), findGatedIdx G r p = some l ∧ gatedEdge G r l = p := by
  have hsome := listFindFinIdx_isSome_of_mem (gatedList G r) hp
  cases hf : findGatedIdx G r p with
  | none =>
    dsimp only [findGatedIdx] at hf
    rw [hf] at hsome; cases hsome
  | some l =>
    exact ⟨l, rfl, listFindFinIdx_getElem (gatedList G r) p l hf⟩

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

private theorem card_hcVertex (k m : ℕ) (sc : Fin m → ℕ) :
    Fintype.card (HCVertex k m sc) =
      2 + 9 * k + (m + ∑ r : Fin m, (max 1 (sc r) + 1) + ∑ r : Fin m, sc r * 3) := by
  change @Fintype.card _ (Fintype.ofEquiv _ _) = _
  rw [Fintype.ofEquiv_card]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_prod,
    Fintype.card_sigma]
  omega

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

private theorem eleven_le_card_hcVertex (G : GatedDAG K n m k) :
    11 ≤ Fintype.card (HCVertex k m (segCount G)) := by
  rw [card_hcVertex]; have := G.pos; omega

/-! ### 2. Switch-Gadget Edges and Specialization Matrix -/

/-- Endpoint in `HCVertex` where DAG edges leaving `u : Fin (k + 2)` originate. -/
private def dagSrcV {sc : Fin m → ℕ} (u : Fin (k + 2)) : HCVertex k m sc :=
  if h0 : u.val = 0 then .src
  else if h1 : u.val ≤ k then .dagOut ⟨u.val - 1, by omega⟩
  else .snk

/-- Endpoint in `HCVertex` where DAG edges entering `v : Fin (k + 2)` terminate. -/
private def dagDstV {sc : Fin m → ℕ} (v : Fin (k + 2)) : HCVertex k m sc :=
  if h0 : v.val = 0 then .src
  else if h1 : v.val ≤ k then .dagIn ⟨v.val - 1, by omega⟩
  else .snk

/-- Next vertex on the master spine after `i : Fin k` (wraps back to `.src` at `k - 1`). -/
private def nextMaster {sc : Fin m → ℕ} (i : Fin k) : HCVertex k m sc :=
  if h : i.val + 1 < k then .master ⟨i.val + 1, h⟩ else .src

/-- Unique successor of `.snk`: enters variable diamond `0` if `m > 0`, else `.master 0`. -/
private def afterSnk {sc : Fin m → ℕ} (hk : 0 < k) : HCVertex k m sc :=
  if h : 0 < m then .varTop ⟨0, h⟩ else .master ⟨0, hk⟩

/-- Exit vertex of variable diamond `r`: next `varTop`, or `.master 0` at `r = m - 1`. -/
private def varBot {sc : Fin m → ℕ} (hk : 0 < k) (r : Fin m) : HCVertex k m sc :=
  if h : r.val + 1 < m then .varTop ⟨r.val + 1, h⟩ else .master ⟨0, hk⟩

/-- Last spine index `max 1 (sc r)` of variable diamond `r`. -/
private abbrev spineLast {sc : Fin m → ℕ} (r : Fin m) : Fin (max 1 (sc r) + 1) :=
  Fin.last (max 1 (sc r))

/-- Edge label table of the switch-gadget graph (`none` = absent edge, `some w` = allowed edge of
weight `Sum.elim X C w`). -/
private def hcEdgeLabel [Zero K] [One K] (G : GatedDAG K n m k)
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
          y = .varSpine r ⟨l.val, by have := l.isLt; omega⟩ ∨
          y = .varSpine r ⟨l.val + 1, by have := l.isLt; omega⟩ then
        some (.inr 1)
      else none
    | ⟨1, _⟩ => if y = .varSw r l 0 ∨ y = .varSw r l 2 then some (.inr 1) else none
    | ⟨2, _⟩ =>
      if y = .varSw r l 1 ∨ y = dagDstV (gatedEdge G r l).2 then some (.inr 1) else none

/-- Syntactic edge support of the switch-gadget graph (independent of zero divisors in `K`). -/
private def hcAllow [Zero K] [One K] (G : GatedDAG K n m k)
    (x y : HCVertex k m (segCount G)) : Prop :=
  (hcEdgeLabel G x y).isSome

private instance instDecidableHcAllow [Zero K] [One K] (G : GatedDAG K n m k) (x y) :
    Decidable (hcAllow G x y) := by
  unfold hcAllow; infer_instance

/-- Weighted adjacency matrix of the switch-gadget graph over `MvPolynomial (Fin n) K`. -/
noncomputable def hcMatrix [CommSemiring K] (G : GatedDAG K n m k) :
    Matrix (HCVertex k m (segCount G)) (HCVertex k m (segCount G)) (MvPolynomial (Fin n) K) :=
  Matrix.of fun x y =>
    match hcEdgeLabel G x y with
    | none => 0
    | some w => Sum.elim X C w

theorem isSubstMatrix_hcMatrix [CommSemiring K] (G : GatedDAG K n m k) :
    IsSubstMatrix (hcMatrix G) := by
  intro x y
  dsimp only [hcMatrix, Matrix.of_apply]
  cases hcEdgeLabel G x y with
  | none => exact .zero
  | some w => exact ⟨w, rfl⟩

private theorem hcMatrix_eq_zero_of_not_allow [CommSemiring K] (G : GatedDAG K n m k)
    {x y : HCVertex k m (segCount G)} (h : ¬ hcAllow G x y) :
    hcMatrix G x y = 0 := by
  dsimp only [hcMatrix, Matrix.of_apply]
  dsimp only [hcAllow] at h
  cases hl : hcEdgeLabel G x y with
  | none => rfl
  | some w => rw [hl] at h; exact absurd rfl h

private theorem hcMatrix_eq_one_of_label_one [CommSemiring K] (G : GatedDAG K n m k)
    {x y : HCVertex k m (segCount G)} (h : hcEdgeLabel G x y = some (.inr 1)) :
    hcMatrix G x y = 1 := by
  dsimp only [hcMatrix, Matrix.of_apply]
  rw [h]
  change Sum.elim X C (Sum.inr (1 : K)) = 1
  simp only [Sum.elim_inr, map_one]

/-! ### 3. General Hamiltonian-Cycle and 3-Node XOR Switch Lemmas -/

private theorem exists_enter_of_isCycleOn {V : Type*} [Finite V] {σ : Perm V}
    (hσ : σ.IsCycleOn Set.univ) {T : Set V} {a b : V} (ha : a ∈ T) (hb : b ∉ T) :
    ∃ x ∉ T, σ x ∈ T := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hc : σ.IsCycleOn ((univ : Finset V) : Set V) := by simpa only [Finset.coe_univ] using hσ
  have hex : ∃ t : ℕ, (σ ^ t) b ∈ T := by
    obtain ⟨t, _, ht⟩ := hc.exists_pow_eq (mem_univ b) (mem_univ a)
    exact ⟨t, ht.symm ▸ ha⟩
  let t := Nat.find hex
  have ht_mem : (σ ^ t) b ∈ T := Nat.find_spec hex
  have ht_pos : 0 < t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    rw [ht0, pow_zero, Perm.one_apply] at ht_mem
    exact hb ht_mem
  refine ⟨(σ ^ (t - 1)) b, Nat.find_min hex (by omega), ?_⟩
  rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel ht_pos]
  exact ht_mem

private theorem pow_ne_self_of_isCycleOn {V : Type*} [Fintype V] {σ : Perm V}
    (hσ : σ.IsCycleOn Set.univ) {d : ℕ} (hd0 : 0 < d) (hd : d < Fintype.card V) (x : V) :
    (σ ^ d) x ≠ x := by
  intro hfix
  have hc : σ.IsCycleOn ((univ : Finset V) : Set V) := by simpa only [Finset.coe_univ] using hσ
  have hmod : ∀ t : ℕ, (σ ^ t) x = (σ ^ (t % d)) x := by
    intro t
    have hmul : ∀ q : ℕ, (σ ^ (q * d)) x = x := by
      intro q
      induction q with
      | zero => simp only [zero_mul, pow_zero, Perm.one_apply]
      | succ q ih =>
        rw [Nat.succ_mul, pow_add, Perm.mul_apply, hfix, ih]
    conv_lhs => rw [← Nat.div_add_mod t d]
    rw [add_comm, pow_add, Perm.mul_apply, mul_comm d _, hmul]
  have hsurj : Function.Surjective fun r : Fin d => (σ ^ r.val) x := fun y => by
    obtain ⟨t, _, ht⟩ := hc.exists_pow_eq (mem_univ x) (mem_univ y)
    exact ⟨⟨t % d, Nat.mod_lt t hd0⟩, (hmod t).symm.trans ht⟩
  have hle : Fintype.card V ≤ d := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective _ hsurj
  omega

private theorem xorSwitch3 {V : Type*} [Fintype V] {σ : Perm V}
    (hσ : σ.IsCycleOn Set.univ) (hcard : 3 ≤ Fintype.card V)
    {a b c : V} (hac : a ≠ c)
    (hout : σ b = a ∨ σ b = c)
    (hin : ∀ x, σ x = b → x = a ∨ x = c) :
    (σ b = c ∧ σ a = b ∧ σ c ≠ b ∧ ∀ x, σ x = a → x ≠ b) ∨
    (σ b = a ∧ σ c = b ∧ σ a ≠ b ∧ ∀ x, σ x = c → x ≠ b) := by
  have hno2 : (σ ^ 2) b ≠ b := pow_ne_self_of_isCycleOn hσ (by omega) (by omega) b
  have hinv_apply : σ (σ⁻¹ b) = b := σ.apply_symm_apply b
  have hpre : σ⁻¹ b = a ∨ σ⁻¹ b = c := hin (σ⁻¹ b) hinv_apply
  rcases hout with hba | hbc'
  · right
    have hinv_ne : σ⁻¹ b ≠ a := fun h => hno2 (by
      rw [sq, Perm.mul_apply, hba, ← h, hinv_apply])
    have hinv_c : σ⁻¹ b = c := hpre.resolve_left hinv_ne
    have hcb : σ c = b := by rw [← hinv_c, hinv_apply]
    refine ⟨hba, hcb, fun h => hac (σ.injective (h.trans hcb.symm)), fun x hx hb => ?_⟩
    subst hb
    exact hac (hba.symm.trans hx)
  · left
    have hinv_ne : σ⁻¹ b ≠ c := fun h => hno2 (by
      rw [sq, Perm.mul_apply, hbc', ← h, hinv_apply])
    have hinv_a : σ⁻¹ b = a := hpre.resolve_right hinv_ne
    have hab' : σ a = b := by rw [← hinv_a, hinv_apply]
    refine ⟨hbc', hab', fun h => hac (σ.injective (hab'.trans h.symm)), fun x hx hb => ?_⟩
    subst hb
    exact hac (hx.symm.trans hbc')

private theorem val_finRotate_of_lt {N : ℕ} (i : Fin N) (hlt : i.val + 1 < N) :
    (finRotate N i).val = i.val + 1 := by
  cases N with
  | zero => exact i.elim0
  | succ m' =>
    rw [finRotate_apply, Fin.val_add_one]
    have hne : i ≠ Fin.last m' := fun h => by
      have := congrArg Fin.val h; rw [Fin.val_last] at this; omega
    exact ite_eq_right hne

private theorem val_finRotate_of_last {N : ℕ} (i : Fin N) (hlast : ¬ i.val + 1 < N) :
    (finRotate N i).val = 0 := by
  cases N with
  | zero => exact i.elim0
  | succ m' =>
    rw [finRotate_apply, Fin.val_add_one]
    have heq : i = Fin.last m' := Fin.ext (by rw [Fin.val_last]; have := i.isLt; omega)
    exact ite_eq_left heq

/-- Equivalence `Fin L.length ≃ V` induced by a duplicate-free complete list `L`. -/
private noncomputable def equivOfCompleteNodup {V : Type*} (L : List V) (hnd : L.Nodup)
    (hmem : ∀ x : V, x ∈ L) : Fin L.length ≃ V :=
  Equiv.ofBijective (fun i : Fin L.length => L[i.val])
    ⟨fun _ _ h => Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 h),
      fun x => by
        obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.1 (hmem x)
        exact ⟨⟨i, hi⟩, hget⟩⟩

/-- Cyclic permutation induced by a duplicate-free complete list `L`. -/
private noncomputable def cycleOfList {V : Type*} (L : List V) (hnd : L.Nodup)
    (hmem : ∀ x : V, x ∈ L) : Perm V :=
  (equivOfCompleteNodup L hnd hmem).permCongr (finRotate L.length)

private theorem cycleOfList_apply_getElem {V : Type*} (L : List V) (hnd : L.Nodup)
    (hmem : ∀ x : V, x ∈ L) (i : Fin L.length) :
    cycleOfList L hnd hmem L[i.val] = L[(finRotate L.length i).val] := by
  let e := equivOfCompleteNodup L hnd hmem
  change e (finRotate L.length (e.symm (e i))) = e (finRotate L.length i)
  rw [e.symm_apply_apply]

private theorem cycleOfList_isCycleOn {V : Type*} (L : List V) (hnd : L.Nodup)
    (hmem : ∀ x : V, x ∈ L) (hne : L ≠ []) :
    (cycleOfList L hnd hmem).IsCycleOn Set.univ := by
  let e := equivOfCompleteNodup L hnd hmem
  have hpos : 0 < L.length := List.length_pos_of_ne_nil hne
  have hpow : ∀ (t : ℕ) (ht : t < L.length),
      (finRotate L.length ^ t) ⟨0, hpos⟩ = ⟨t, ht⟩ := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      rw [pow_succ', Perm.mul_apply, ih (by omega)]
      exact Fin.ext (val_finRotate_of_lt ⟨t, by omega⟩ ht)
  have hrot : (finRotate L.length).IsCycleOn Set.univ := by
    refine ⟨Set.bijOn_univ.2 (finRotate L.length).bijective, fun a _ b _ => ?_⟩
    have hreach : ∀ u : Fin L.length, (finRotate L.length).SameCycle ⟨0, hpos⟩ u := fun u =>
      ⟨(u.val : ℤ), by rw [zpow_natCast, hpow u.val u.isLt]⟩
    exact (hreach a).symm.trans (hreach b)
  refine ⟨Set.bijOn_univ.2 (cycleOfList L hnd hmem).bijective, fun x _ y _ => ?_⟩
  obtain ⟨t, ht⟩ := hrot.2 (Set.mem_univ (e.symm x)) (Set.mem_univ (e.symm y))
  refine ⟨t, ?_⟩
  change (e.permCongr (finRotate L.length) ^ t) x = y
  rw [show e.permCongr (finRotate L.length) ^ t = e.permCongr (finRotate L.length ^ t) from
      (map_zpow e.permCongrHom _ t).symm,
    Equiv.permCongr_apply, ht, e.apply_symm_apply]

private theorem cycleOfList_rel_of_isChain {V : Type*} {R : V → V → Prop} (L : List V)
    (hnd : L.Nodup) (hmem : ∀ x : V, x ∈ L) (hne : L ≠ [])
    (hc : List.IsChain R (L ++ [L.head hne])) (x : V) :
    R x (cycleOfList L hnd hmem x) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (hmem x)
  rw [cycleOfList_apply_getElem L hnd hmem ⟨i, hi⟩]
  have hstep := hc.getElem i (by simp only [List.length_append, List.length_singleton]; omega)
  rw [List.getElem_append_left hi] at hstep
  by_cases hlt : i + 1 < L.length
  · rw [List.getElem_append_left hlt] at hstep
    simpa only [val_finRotate_of_lt ⟨i, hi⟩ hlt] using hstep
  · rw [List.getElem_append_right (by omega)] at hstep
    have h0 : i + 1 - L.length = 0 := by omega
    simp only [h0, List.getElem_singleton, List.head_eq_getElem_zero] at hstep
    simpa only [val_finRotate_of_last ⟨i, hi⟩ hlt] using hstep

private theorem listEdgeProd_eq_prod_fin {V R : Type*} [CommSemiring R] (w : V → V → R) :
    ∀ (L : List V) (a : V),
      listEdgeProd w (L ++ [a]) =
        ∏ i : Fin L.length, w L[i.val] (if h : i.val + 1 < L.length then L[i.val + 1] else a)
  | [], a => by simp only [List.nil_append, listEdgeProd, List.length_nil, Finset.univ_eq_empty,
      Finset.prod_empty]
  | b :: rest, a => by
    rw [List.cons_append]
    cases rest with
    | nil =>
      simp only [List.nil_append, listEdgeProd, mul_one, List.length_singleton,
        Fin.prod_univ_one]
      rfl
    | cons c tl =>
      change w b c * listEdgeProd w ((c :: tl) ++ [a]) = _
      rw [listEdgeProd_eq_prod_fin w (c :: tl) a]
      symm
      let f : Fin ((c :: tl).length + 1) → R := fun i =>
        w (b :: c :: tl)[i.val]
          (if h : i.val + 1 < (b :: c :: tl).length then (b :: c :: tl)[i.val + 1] else a)
      change (∏ i : Fin ((c :: tl).length + 1), f i) = _
      rw [Fin.prod_univ_succ]
      refine congrArg (w b c * ·) (Finset.prod_congr rfl fun i _ => ?_)
      dsimp only [f]
      simp only [Fin.val_succ, List.getElem_cons_succ, List.length_cons,
        Nat.add_lt_add_iff_right]

private theorem cycleOfList_prod_eq_listEdgeProd {V R : Type*} [Fintype V] [CommSemiring R]
    (M : Matrix V V R) (L : List V) (hnd : L.Nodup) (hmem : ∀ x : V, x ∈ L) (hne : L ≠ []) :
    (∏ x : V, M x (cycleOfList L hnd hmem x)) =
      listEdgeProd (fun a b => M a b) (L ++ [L.head hne]) := by
  let e := equivOfCompleteNodup L hnd hmem
  rw [← Fintype.prod_equiv e (fun i => M (e i) (cycleOfList L hnd hmem (e i)))
    (fun x => M x (cycleOfList L hnd hmem x)) (fun _ => rfl)]
  rw [listEdgeProd_eq_prod_fin]
  refine Finset.prod_congr rfl fun i _ => ?_
  change M L[i.val] (cycleOfList L hnd hmem L[i.val]) = _
  rw [cycleOfList_apply_getElem]
  by_cases hlt : i.val + 1 < L.length
  · rw [dite_eq_left hlt]
    congr 1
    simp only [val_finRotate_of_lt i hlt]
  · rw [dite_eq_right hlt, List.head_eq_getElem_zero]
    congr 1
    simp only [val_finRotate_of_last i hlt]

/-! ### 4. Structural Analysis of Valid Hamiltonian Cycles -/

section CycleAnalysis

variable (G : GatedDAG K n m k)

private theorem dagSrcV_src : dagSrcV (sc := segCount G) G.src = .src := rfl

private theorem dagSrcV_internal (i : Fin k) :
    dagSrcV (sc := segCount G) (G.internal i) = .dagOut i := by
  dsimp only [dagSrcV, internal]
  rw [dite_eq_right (by omega), dite_eq_left (by omega)]
  exact congrArg HCVertex.dagOut (Fin.ext (by dsimp only; omega))

private theorem dagDstV_internal (i : Fin k) :
    dagDstV (sc := segCount G) (G.internal i) = .dagIn i := by
  dsimp only [dagDstV, internal]
  rw [dite_eq_right (by omega), dite_eq_left (by omega)]
  exact congrArg HCVertex.dagIn (Fin.ext (by dsimp only; omega))

private theorem dagSrcV_snk : dagSrcV (sc := segCount G) G.snk = .snk := by
  dsimp only [dagSrcV, snk, Fin.last]
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]

private theorem dagDstV_snk : dagDstV (sc := segCount G) G.snk = .snk := by
  dsimp only [dagDstV, snk, Fin.last]
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]

private theorem varBot_ne_varSpine (r r' : Fin m) (j : Fin (max 1 (segCount G r') + 1)) :
    varBot (sc := segCount G) G.pos r ≠ .varSpine r' j := by
  dsimp only [varBot]; split_ifs <;> intro h <;> cases h

private theorem varBot_ne_varSw (r r' : Fin m) (l : Fin (segCount G r')) (p : Fin 3) :
    varBot (sc := segCount G) G.pos r ≠ .varSw r' l p := by
  dsimp only [varBot]; split_ifs <;> intro h <;> cases h

private theorem dagDstV_ne_varSw (v : Fin (k + 2)) (r : Fin m) (l : Fin (segCount G r))
    (p : Fin 3) : dagDstV (sc := segCount G) v ≠ .varSw r l p := by
  dsimp only [dagDstV]; split_ifs <;> intro h <;> cases h

private theorem isSome_ite_none {α : Type*} {P : Prop} [Decidable P] {w : α} :
    (if P then some w else none).isSome = true ↔ P := by
  split_ifs with h <;> simp [h]

variable [Zero K] [One K]

/-- A valid Hamiltonian cycle in the switch-gadget graph: a single cycle on all vertices using
only syntactically allowed edges `hcAllow G`. -/
private def ValidCycle (σ : Perm (HCVertex k m (segCount G))) : Prop :=
  σ.IsCycleOn Set.univ ∧ ∀ x, hcAllow G x (σ x)

private theorem hcAllow_snk {y} (h : hcAllow G .snk y) : y = afterSnk G.pos :=
  isSome_ite_none.1 h

private theorem hcAllow_dagIn {i y} (h : hcAllow G (.dagIn i) y) : y = .dagOut i :=
  isSome_ite_none.1 h

private theorem hcAllow_master {i y} (h : hcAllow G (.master i) y) :
    y = .eqSw1 i 0 ∨ y = .eqSw1 i 2 :=
  isSome_ite_none.1 h

private theorem hcAllow_eqSw1_0 {i y} (h : hcAllow G (.eqSw1 i 0) y) :
    y = .eqSw1 i 1 ∨ y = .eqSw2 i 2 :=
  isSome_ite_none.1 h

private theorem hcAllow_eqSw1_1 {i y} (h : hcAllow G (.eqSw1 i 1) y) :
    y = .eqSw1 i 0 ∨ y = .eqSw1 i 2 :=
  isSome_ite_none.1 h

private theorem hcAllow_eqSw1_2 {i y} (h : hcAllow G (.eqSw1 i 2) y) :
    y = .eqSw1 i 1 ∨ y = .dagIn i :=
  isSome_ite_none.1 h

private theorem hcAllow_eqSw2_0 {i y} (h : hcAllow G (.eqSw2 i 0) y) :
    y = .eqSw2 i 1 ∨ y = nextMaster i :=
  isSome_ite_none.1 h

private theorem hcAllow_eqSw2_1 {i y} (h : hcAllow G (.eqSw2 i 1) y) :
    y = .eqSw2 i 0 ∨ y = .eqSw2 i 2 :=
  isSome_ite_none.1 h

private theorem hcAllow_eqSw2_2 {i y} (h : hcAllow G (.eqSw2 i 2) y) :
    y = .eqSw2 i 1 ∨ y = nextMaster i :=
  isSome_ite_none.1 h

private theorem hcAllow_varTop {r y} (h : hcAllow G (.varTop r) y) :
    y = .varSpine r 0 ∨ y = .varSpine r (spineLast r) :=
  isSome_ite_none.1 h

private theorem hcAllow_varSw_0 {r l y} (h : hcAllow G (.varSw r l 0) y) :
    y = .varSw r l 1 ∨
      y = .varSpine r ⟨l.val, by have := l.isLt; omega⟩ ∨
      y = .varSpine r ⟨l.val + 1, by have := l.isLt; omega⟩ :=
  isSome_ite_none.1 h

private theorem hcAllow_varSw_1 {r l y} (h : hcAllow G (.varSw r l 1) y) :
    y = .varSw r l 0 ∨ y = .varSw r l 2 :=
  isSome_ite_none.1 h

private theorem hcAllow_varSw_2 {r l y} (h : hcAllow G (.varSw r l 2) y) :
    y = .varSw r l 1 ∨ y = dagDstV (gatedEdge G r l).2 :=
  isSome_ite_none.1 h

omit [Zero K] [One K] in
private def hcInSpec (x : HCVertex k m (segCount G)) : HCVertex k m (segCount G) → Prop
  | .eqSw1 i p =>
    (p = 0 ∧ (x = .master i ∨ x = .eqSw1 i 1)) ∨
    (p = 1 ∧ (x = .eqSw1 i 0 ∨ x = .eqSw1 i 2)) ∨
    (p = 2 ∧ (x = .master i ∨ x = .eqSw1 i 1))
  | .eqSw2 i p =>
    (p = 0 ∧ (x = .dagOut i ∨ x = .eqSw2 i 1)) ∨
    (p = 1 ∧ (x = .eqSw2 i 0 ∨ x = .eqSw2 i 2)) ∨
    (p = 2 ∧ (x = .eqSw1 i 0 ∨ x = .eqSw2 i 1))
  | .varSw r l p =>
    (p = 0 ∧ (x = dagSrcV (gatedEdge G r l).1 ∨ x = .varSw r l 1)) ∨
    (p = 1 ∧ (x = .varSw r l 0 ∨ x = .varSw r l 2)) ∨
    (p = 2 ∧ (x = .varSw r l 1 ∨
      x = .varSpine r ⟨l.val, by have := l.isLt; omega⟩ ∨
      x = .varSpine r ⟨l.val + 1, by have := l.isLt; omega⟩))
  | .varSpine r j =>
    (x = .varTop r ∧ (j = 0 ∨ j = spineLast r)) ∨
    (segCount G r = 0 ∧
      ((j = spineLast r ∧ x = .varSpine r 0) ∨ (j = 0 ∧ x = .varSpine r (spineLast r)))) ∨
    (0 < segCount G r ∧
      ((∃ j' : Fin (max 1 (segCount G r) + 1), x = .varSpine r j' ∧ j'.val + 1 = j.val) ∨
       (∃ l : Fin (segCount G r), x = .varSw r l 0 ∧ (l.val = j.val ∨ l.val + 1 = j.val))))
  | _ => True

private theorem hcAllow_hcInSpec {x y : HCVertex k m (segCount G)} (h : hcAllow G x y) :
    hcInSpec G x y := by
  cases x with
  | src =>
    cases y with
    | dagIn _ => trivial
    | varSw r l p =>
      rcases isSome_ite_none.1 h with ⟨rfl, hsrc⟩
      exact Or.inl ⟨rfl, Or.inl (by rw [hsrc, dagSrcV_src])⟩
    | _ => cases h
  | snk => rw [hcAllow_snk G h]; dsimp only [afterSnk]; split_ifs <;> trivial
  | dagIn j => rw [hcAllow_dagIn G h]; trivial
  | dagOut j =>
    cases y with
    | eqSw2 i p =>
      rcases isSome_ite_none.1 h with ⟨rfl, rfl⟩
      exact Or.inl ⟨rfl, Or.inl rfl⟩
    | dagIn _ | snk => trivial
    | varSw r l p =>
      rcases isSome_ite_none.1 h with ⟨rfl, hint⟩
      exact Or.inl ⟨rfl, Or.inl (by rw [hint, dagSrcV_internal])⟩
    | _ => cases h
  | master j =>
    rcases hcAllow_master G h with rfl | rfl
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · exact Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)
  | eqSw1 j q =>
    fin_cases q
    · rcases hcAllow_eqSw1_0 G h with rfl | rfl
      · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)
    · rcases hcAllow_eqSw1_1 G h with rfl | rfl
      · exact Or.inl ⟨rfl, Or.inr rfl⟩
      · exact Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)
    · rcases hcAllow_eqSw1_2 G h with rfl | rfl
      · exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
      · trivial
  | eqSw2 j q =>
    fin_cases q
    · rcases hcAllow_eqSw2_0 G h with rfl | rfl
      · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
      · dsimp only [nextMaster]; split_ifs <;> trivial
    · rcases hcAllow_eqSw2_1 G h with rfl | rfl
      · exact Or.inl ⟨rfl, Or.inr rfl⟩
      · exact Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)
    · rcases hcAllow_eqSw2_2 G h with rfl | rfl
      · exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
      · dsimp only [nextMaster]; split_ifs <;> trivial
  | varTop r =>
    rcases hcAllow_varTop G h with rfl | rfl
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · exact Or.inl ⟨rfl, Or.inr rfl⟩
  | varSpine r' j' =>
    dsimp only [hcAllow, hcEdgeLabel] at h
    by_cases h1 : y = varBot G.pos r' ∧ (j' = 0 ∨ j' = spineLast r')
    · rw [h1.1]; dsimp only [varBot]; split_ifs <;> trivial
    · rw [ite_eq_right h1] at h
      by_cases h2 : segCount G r' = 0
      · rw [ite_eq_left h2] at h
        rcases isSome_ite_none.1 h with ⟨hj0, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨h2, Or.inl ⟨rfl, congrArg (HCVertex.varSpine r') (Fin.ext hj0)⟩⟩)
        · exact Or.inr (Or.inl ⟨h2, Or.inr ⟨rfl, rfl⟩⟩)
      · rw [ite_eq_right h2] at h
        cases y with
        | varSpine r j =>
          rcases isSome_ite_none.1 h with ⟨rfl, hsucc⟩
          exact Or.inr (Or.inr ⟨Nat.pos_of_ne_zero h2, Or.inl ⟨j', rfl, hsucc⟩⟩)
        | varSw r l p =>
          rcases isSome_ite_none.1 h with ⟨rfl, rfl, hj | hj⟩
          · exact Or.inr (Or.inr
              ⟨rfl, Or.inr (Or.inl (congrArg (HCVertex.varSpine r) (Fin.ext hj.symm)))⟩)
          · exact Or.inr (Or.inr
              ⟨rfl, Or.inr (Or.inr (congrArg (HCVertex.varSpine r) (Fin.ext hj.symm)))⟩)
        | _ => cases h
  | varSw r' l' q =>
    fin_cases q
    · rcases hcAllow_varSw_0 G h with rfl | rfl | rfl
      · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
      · exact Or.inr (Or.inr ⟨Nat.pos_of_ne_zero (by have := l'.isLt; omega),
          Or.inr ⟨l', rfl, Or.inl rfl⟩⟩)
      · exact Or.inr (Or.inr ⟨Nat.pos_of_ne_zero (by have := l'.isLt; omega),
          Or.inr ⟨l', rfl, Or.inr rfl⟩⟩)
    · rcases hcAllow_varSw_1 G h with rfl | rfl
      · exact Or.inl ⟨rfl, Or.inr rfl⟩
      · exact Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)
    · rcases hcAllow_varSw_2 G h with rfl | rfl
      · exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
      · dsimp only [dagDstV]; split_ifs <;> trivial

private theorem hcAllow_in_eqSw1 {x} {i : Fin k} {p : Fin 3}
    (h : hcAllow G x (.eqSw1 i p)) :
    (p = 0 ∧ (x = .master i ∨ x = .eqSw1 i 1)) ∨
    (p = 1 ∧ (x = .eqSw1 i 0 ∨ x = .eqSw1 i 2)) ∨
    (p = 2 ∧ (x = .master i ∨ x = .eqSw1 i 1)) :=
  hcAllow_hcInSpec G h

private theorem hcAllow_in_eqSw2 {x} {i : Fin k} {p : Fin 3}
    (h : hcAllow G x (.eqSw2 i p)) :
    (p = 0 ∧ (x = .dagOut i ∨ x = .eqSw2 i 1)) ∨
    (p = 1 ∧ (x = .eqSw2 i 0 ∨ x = .eqSw2 i 2)) ∨
    (p = 2 ∧ (x = .eqSw1 i 0 ∨ x = .eqSw2 i 1)) :=
  hcAllow_hcInSpec G h

private theorem hcAllow_in_varSw {x} {r : Fin m} {l : Fin (segCount G r)} {p : Fin 3}
    (h : hcAllow G x (.varSw r l p)) :
    (p = 0 ∧ (x = dagSrcV (gatedEdge G r l).1 ∨ x = .varSw r l 1)) ∨
    (p = 1 ∧ (x = .varSw r l 0 ∨ x = .varSw r l 2)) ∨
    (p = 2 ∧ (x = .varSw r l 1 ∨
      x = .varSpine r ⟨l.val, by have := l.isLt; omega⟩ ∨
      x = .varSpine r ⟨l.val + 1, by have := l.isLt; omega⟩)) :=
  hcAllow_hcInSpec G h

private theorem hcAllow_in_varSpine {x} {r : Fin m} {j : Fin (max 1 (segCount G r) + 1)}
    (h : hcAllow G x (.varSpine r j)) :
    (x = .varTop r ∧ (j = 0 ∨ j = spineLast r)) ∨
    (segCount G r = 0 ∧
      ((j = spineLast r ∧ x = .varSpine r 0) ∨ (j = 0 ∧ x = .varSpine r (spineLast r)))) ∨
    (0 < segCount G r ∧
      ((∃ j' : Fin (max 1 (segCount G r) + 1), x = .varSpine r j' ∧ j'.val + 1 = j.val) ∨
       (∃ l : Fin (segCount G r), x = .varSw r l 0 ∧ (l.val = j.val ∨ l.val + 1 = j.val)))) :=
  hcAllow_hcInSpec G h

/-- Mode A / Mode B dichotomy for the equality coupler at internal vertex `i : Fin k`. -/
private theorem eqCoupler_cases {σ : Perm (HCVertex k m (segCount G))} (hv : ValidCycle G σ)
    (i : Fin k) :
    (σ (.eqSw1 i 1) = .eqSw1 i 0 ∧
      σ (.master i) = .eqSw1 i 2 ∧ σ (.eqSw1 i 2) = .eqSw1 i 1 ∧
      σ (.eqSw1 i 0) = .eqSw2 i 2 ∧ σ (.eqSw2 i 2) = .eqSw2 i 1 ∧
      σ (.eqSw2 i 1) = .eqSw2 i 0 ∧ σ (.eqSw2 i 0) = nextMaster i ∧
      σ (.dagIn i) = .dagOut i ∧ σ (.dagOut i) ≠ .eqSw2 i 0 ∧
      ∀ x, σ x = .dagIn i → x ≠ .eqSw1 i 2) ∨
    (σ (.eqSw1 i 1) = .eqSw1 i 2 ∧
      σ (.master i) = .eqSw1 i 0 ∧ σ (.eqSw1 i 0) = .eqSw1 i 1 ∧
      σ (.eqSw1 i 2) = .dagIn i ∧ σ (.dagIn i) = .dagOut i ∧
      σ (.dagOut i) = .eqSw2 i 0 ∧ σ (.eqSw2 i 0) = .eqSw2 i 1 ∧
      σ (.eqSw2 i 1) = .eqSw2 i 2 ∧ σ (.eqSw2 i 2) = nextMaster i) := by
  have hcard : 3 ≤ Fintype.card (HCVertex k m (segCount G)) :=
    (by omega : 3 ≤ 11).trans (eleven_le_card_hcVertex G)
  have hdagIn : σ (.dagIn i) = .dagOut i := hcAllow_dagIn G (hv.2 (.dagIn i))
  have hsw1 := xorSwitch3 hv.1 hcard (a := .eqSw1 i 0) (b := .eqSw1 i 1) (c := .eqSw1 i 2)
    (fun h => by cases h) (hcAllow_eqSw1_1 G (hv.2 (.eqSw1 i 1)))
    (fun x hx => by
      rcases hcAllow_in_eqSw1 G (hx ▸ hv.2 x) with ⟨h0, _⟩ | ⟨_, hx'⟩ | ⟨h2, _⟩
      · cases h0
      · exact hx'
      · cases h2)
  have hsw2 := xorSwitch3 hv.1 hcard (a := .eqSw2 i 0) (b := .eqSw2 i 1) (c := .eqSw2 i 2)
    (fun h => by cases h) (hcAllow_eqSw2_1 G (hv.2 (.eqSw2 i 1)))
    (fun x hx => by
      rcases hcAllow_in_eqSw2 G (hx ▸ hv.2 x) with ⟨h0, _⟩ | ⟨_, hx'⟩ | ⟨h2, _⟩
      · cases h0
      · exact hx'
      · cases h2)
  rcases hsw1 with ⟨h1b, h1a, h1c_ne, h1a_in⟩ | ⟨h1b, h1c, h1a_ne, h1c_in⟩
  · -- Mode B: eqSw1 goes 0 -> 1 -> 2
    right
    have h1c_dag : σ (.eqSw1 i 2) = .dagIn i :=
      (hcAllow_eqSw1_2 G (hv.2 (.eqSw1 i 2))).resolve_left h1c_ne
    have h1a_pre : σ (.master i) = .eqSw1 i 0 := by
      have hpre := hcAllow_in_eqSw1 G (by rw [← σ.apply_symm_apply (.eqSw1 i 0)]; exact hv.2 _)
      rcases hpre with ⟨_, hm | h1⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
      · rw [← hm, σ.apply_symm_apply]
      · exact absurd h1 (h1a_in _ (σ.apply_symm_apply _))
      · cases h1
      · cases h2
    rcases hsw2 with ⟨h2b, h2a, h2c_ne, h2a_in⟩ | ⟨h2b, h2c, h2a_ne, h2c_in⟩
    · have h2c_nm : σ (.eqSw2 i 2) = nextMaster i :=
        (hcAllow_eqSw2_2 G (hv.2 (.eqSw2 i 2))).resolve_left h2c_ne
      have h2a_pre : σ (.dagOut i) = .eqSw2 i 0 := by
        have hpre := hcAllow_in_eqSw2 G (by rw [← σ.apply_symm_apply (.eqSw2 i 0)]; exact hv.2 _)
        rcases hpre with ⟨_, hd | h1⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
        · rw [← hd, σ.apply_symm_apply]
        · exact absurd h1 (h2a_in _ (σ.apply_symm_apply _))
        · cases h1
        · cases h2
      exact ⟨h1b, h1a_pre, h1a, h1c_dag, hdagIn, h2a_pre, h2a, h2b, h2c_nm⟩
    · exfalso
      have hpre := hcAllow_in_eqSw2 G (by rw [← σ.apply_symm_apply (.eqSw2 i 2)]; exact hv.2 _)
      rcases hpre with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, hsw | h1⟩
      · cases h0
      · cases h1
      · have heq : σ (.eqSw1 i 0) = .eqSw2 i 2 := by rw [← hsw, σ.apply_symm_apply]
        rw [h1a] at heq; cases heq
      · exact absurd h1 (h2c_in _ (σ.apply_symm_apply _))
  · -- Mode A: eqSw1 goes 2 -> 1 -> 0
    left
    have h1a_sw2 : σ (.eqSw1 i 0) = .eqSw2 i 2 :=
      (hcAllow_eqSw1_0 G (hv.2 (.eqSw1 i 0))).resolve_left h1a_ne
    have h1c_pre : σ (.master i) = .eqSw1 i 2 := by
      have hpre := hcAllow_in_eqSw1 G (by rw [← σ.apply_symm_apply (.eqSw1 i 2)]; exact hv.2 _)
      rcases hpre with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, hm | h1⟩
      · cases h0
      · cases h1
      · rw [← hm, σ.apply_symm_apply]
      · exact absurd h1 (h1c_in _ (σ.apply_symm_apply _))
    rcases hsw2 with ⟨h2b, h2a, h2c_ne, h2a_in⟩ | ⟨h2b, h2c, h2a_ne, h2c_in⟩
    · exfalso
      have hsame := σ.injective (h1a_sw2.trans h2b.symm)
      cases hsame
    · have h2a_nm : σ (.eqSw2 i 0) = nextMaster i :=
        (hcAllow_eqSw2_0 G (hv.2 (.eqSw2 i 0))).resolve_left h2a_ne
      have hdag_ne : σ (.dagOut i) ≠ .eqSw2 i 0 := fun hd => by
        have := σ.injective (hd.trans h2b.symm); cases this
      have hpre_ne : ∀ x, σ x = .dagIn i → x ≠ .eqSw1 i 2 := fun x hx hx2 => by
        subst hx2; rw [h1c] at hx; cases hx
      exact ⟨h1b, h1c_pre, h1c, h1a_sw2, h2c, h2b, h2a_nm, hdagIn, hdag_ne, hpre_ne⟩

/-- 3-way dichotomy for each gated-edge switch `varSw r l`: Forward (DAG edge), Reverse L→R,
or Reverse R→L (4-cycles ruled out since `|V| ≥ 11`). -/
private theorem varSw_cases {σ : Perm (HCVertex k m (segCount G))} (hv : ValidCycle G σ)
    (r : Fin m) (l : Fin (segCount G r)) :
    (σ (.varSw r l 1) = .varSw r l 2 ∧
      σ (dagSrcV (gatedEdge G r l).1) = .varSw r l 0 ∧
      σ (.varSw r l 0) = .varSw r l 1 ∧
      σ (.varSw r l 2) = dagDstV (gatedEdge G r l).2) ∨
    (σ (.varSw r l 1) = .varSw r l 0 ∧
      σ (.varSw r l 2) = .varSw r l 1 ∧
      σ (.varSpine r ⟨l.val, by have := l.isLt; omega⟩) = .varSw r l 2 ∧
      σ (.varSw r l 0) = .varSpine r ⟨l.val + 1, by have := l.isLt; omega⟩) ∨
    (σ (.varSw r l 1) = .varSw r l 0 ∧
      σ (.varSw r l 2) = .varSw r l 1 ∧
      σ (.varSpine r ⟨l.val + 1, by have := l.isLt; omega⟩) = .varSw r l 2 ∧
      σ (.varSw r l 0) = .varSpine r ⟨l.val, by have := l.isLt; omega⟩) := by
  have hcard11 := eleven_le_card_hcVertex G
  have hsw := xorSwitch3 hv.1 (by omega) (a := .varSw r l 0) (b := .varSw r l 1) (c := .varSw r l 2)
    (fun h => by cases h) (hcAllow_varSw_1 G (hv.2 (.varSw r l 1)))
    (fun x hx => by
      rcases hcAllow_in_varSw G (hx ▸ hv.2 x) with ⟨h0, _⟩ | ⟨_, hx'⟩ | ⟨h2, _⟩
      · cases h0
      · exact hx'
      · cases h2)
  rcases hsw with ⟨hb, ha, hc_ne, ha_in⟩ | ⟨hb, hc, ha_ne, hc_in⟩
  · left
    have hc_dst : σ (.varSw r l 2) = dagDstV (gatedEdge G r l).2 :=
      (hcAllow_varSw_2 G (hv.2 (.varSw r l 2))).resolve_left hc_ne
    have ha_src : σ (dagSrcV (gatedEdge G r l).1) = .varSw r l 0 := by
      have hpre := hcAllow_in_varSw G (by rw [← σ.apply_symm_apply (.varSw r l 0)]; exact hv.2 _)
      rcases hpre with ⟨_, hsrc | h1⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
      · rw [← hsrc, σ.apply_symm_apply]
      · exact absurd h1 (ha_in _ (σ.apply_symm_apply _))
      · cases h1
      · cases h2
    exact ⟨hb, ha_src, ha, hc_dst⟩
  · have ha_out : σ (.varSw r l 0) = .varSpine r ⟨l.val, by have := l.isLt; omega⟩ ∨
        σ (.varSw r l 0) = .varSpine r ⟨l.val + 1, by have := l.isLt; omega⟩ :=
      (hcAllow_varSw_0 G (hv.2 (.varSw r l 0))).resolve_left ha_ne
    have hc_pre : σ (.varSpine r ⟨l.val, by have := l.isLt; omega⟩) = .varSw r l 2 ∨
        σ (.varSpine r ⟨l.val + 1, by have := l.isLt; omega⟩) = .varSw r l 2 := by
      have hpre := hcAllow_in_varSw G (by rw [← σ.apply_symm_apply (.varSw r l 2)]; exact hv.2 _)
      rcases hpre with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, h1 | hs0 | hs1⟩
      · cases h0
      · cases h1
      · exact absurd h1 (hc_in _ (σ.apply_symm_apply _))
      · exact Or.inl (by rw [← hs0, σ.apply_symm_apply])
      · exact Or.inr (by rw [← hs1, σ.apply_symm_apply])
    have hno4 := pow_ne_self_of_isCycleOn hv.1 (d := 4) (by omega) (by omega) (.varSw r l 2)
    rcases hc_pre with h0 | h1
    · rcases ha_out with ho0 | ho1
      · exfalso
        apply hno4
        simp only [pow_succ', pow_zero, mul_one, Perm.mul_apply, hc, hb, ho0, h0]
      · exact Or.inr (Or.inl ⟨hb, hc, h0, ho1⟩)
    · rcases ha_out with ho0 | ho1
      · exact Or.inr (Or.inr ⟨hb, hc, h1, ho0⟩)
      · exfalso
        apply hno4
        simp only [pow_succ', pow_zero, mul_one, Perm.mul_apply, hc, hb, ho1, h1]

/-- Extracted Boolean assignment from a valid Hamiltonian cycle: `α r = true` iff `varTop r`
enters the left endpoint `varSpine r 0`. -/
private def extractAssign (σ : Perm (HCVertex k m (segCount G))) (r : Fin m) : Bool :=
  decide (σ (.varTop r) = .varSpine r 0)

/-- Extracted active internal-vertex subset: `i ∈ S` iff `eqSw1 i` is in Mode A. -/
private def extractActive (σ : Perm (HCVertex k m (segCount G))) : Finset (Fin k) :=
  Finset.univ.filter fun i => σ (.eqSw1 i 1) = .eqSw1 i 0

private theorem varDiamond_zero_spec {σ : Perm (HCVertex k m (segCount G))} (hv : ValidCycle G σ)
    (r : Fin m) (h0 : segCount G r = 0) :
    (extractAssign G σ r = true ∧
      σ (.varTop r) = .varSpine r 0 ∧
      σ (.varSpine r 0) = .varSpine r (spineLast r) ∧
      σ (.varSpine r (spineLast r)) = varBot G.pos r) ∨
    (extractAssign G σ r = false ∧
      σ (.varTop r) = .varSpine r (spineLast r) ∧
      σ (.varSpine r (spineLast r)) = .varSpine r 0 ∧
      σ (.varSpine r 0) = varBot G.pos r) := by
  have hne : (0 : Fin (max 1 (segCount G r) + 1)) ≠ spineLast r := fun h => by
    have := congrArg Fin.val h; simp only [Fin.val_zero, Fin.val_last] at this; omega
  rcases hcAllow_varTop G (hv.2 (.varTop r)) with ht0 | ht1
  · left
    have hpre1 := hcAllow_in_varSpine G (by
      rw [← σ.apply_symm_apply (.varSpine r (spineLast r))]; exact hv.2 _)
    have h01 : σ (.varSpine r 0) = .varSpine r (spineLast r) := by
      rcases hpre1 with ⟨ht, _⟩ | ⟨_, ⟨_, hs0⟩ | ⟨hbad, _⟩⟩ | ⟨hpos, _⟩
      · exfalso
        have htop : σ (.varTop r) = .varSpine r (spineLast r) := by rw [← ht, σ.apply_symm_apply]
        rw [ht0] at htop; exact hne (eq_of_heq (HCVertex.varSpine.inj htop).2)
      · rw [← hs0, σ.apply_symm_apply]
      · exact absurd hbad.symm hne
      · omega
    have h1out := hv.2 (.varSpine r (spineLast r))
    dsimp only [hcAllow, hcEdgeLabel] at h1out
    by_cases hb : σ (.varSpine r (spineLast r)) = varBot G.pos r
    · exact ⟨decide_eq_true ht0, ht0, h01, hb⟩
    · exfalso
      rw [ite_eq_right (fun h => hb h.1), ite_eq_left h0] at h1out
      split_ifs at h1out with hstep
      · rcases hstep with ⟨hbad, _⟩ | ⟨_, hto0⟩
        · exact hne (Fin.ext hbad.symm)
        · exact absurd (σ.injective (ht0.trans hto0.symm)) (fun h => by cases h)
      · cases h1out
  · right
    have hpre0 := hcAllow_in_varSpine G (by
      rw [← σ.apply_symm_apply (.varSpine r 0)]; exact hv.2 _)
    have h10 : σ (.varSpine r (spineLast r)) = .varSpine r 0 := by
      rcases hpre0 with ⟨ht, _⟩ | ⟨_, ⟨hbad, _⟩ | ⟨_, hs1⟩⟩ | ⟨hpos, _⟩
      · exfalso
        have htop : σ (.varTop r) = .varSpine r 0 := by rw [← ht, σ.apply_symm_apply]
        rw [ht1] at htop; exact hne (eq_of_heq (HCVertex.varSpine.inj htop).2).symm
      · exact absurd hbad hne
      · rw [← hs1, σ.apply_symm_apply]
      · omega
    have h0out := hv.2 (.varSpine r 0)
    dsimp only [hcAllow, hcEdgeLabel] at h0out
    by_cases hb : σ (.varSpine r 0) = varBot G.pos r
    · have hfalse : extractAssign G σ r = false := by
        dsimp only [extractAssign]
        rw [decide_eq_false_iff_not, ht1]
        intro h; exact hne (eq_of_heq (HCVertex.varSpine.inj h).2).symm
      exact ⟨hfalse, ht1, h10, hb⟩
    · exfalso
      rw [ite_eq_right (fun h => hb h.1), ite_eq_left h0] at h0out
      split_ifs at h0out with hstep
      · rcases hstep with ⟨_, hto1⟩ | ⟨hbad, _⟩
        · exact absurd (σ.injective (ht1.trans hto1.symm)) (fun h => by cases h)
        · exact hne hbad
      · cases h0out

private theorem varSw_rev_of_to_spine {σ : Perm (HCVertex k m (segCount G))}
    (hv : ValidCycle G σ) {r : Fin m} {l : Fin (segCount G r)}
    {u : Fin (max 1 (segCount G r) + 1)} (h : σ (.varSw r l 0) = .varSpine r u) :
    σ (.varSw r l 1) = .varSw r l 0 := by
  rcases varSw_cases G hv r l with ⟨_, _, ha, _⟩ | ⟨hrev, _, _, _⟩ | ⟨hrev, _, _, _⟩
  · rw [ha] at h; cases h
  · exact hrev
  · exact hrev

private theorem preimage_varSw_of_rev {σ : Perm (HCVertex k m (segCount G))}
    (hv : ValidCycle G σ) {r : Fin m} {l : Fin (segCount G r)} {p : Fin 3}
    {x : HCVertex k m (segCount G)} (hrev : σ (.varSw r l 1) = .varSw r l 0)
    (hσx : σ x = .varSw r l p) :
    (∃ q : Fin 3, x = .varSw r l q) ∨
    x = .varSpine r ⟨l.val, by have := l.isLt; omega⟩ ∨
    x = .varSpine r ⟨l.val + 1, by have := l.isLt; omega⟩ := by
  rcases varSw_cases G hv r l with ⟨hfwd, _, _, _⟩ | ⟨_, h21, hs0, _⟩ | ⟨_, h21, hs1, _⟩
  · rw [hrev] at hfwd; cases hfwd
  · fin_cases p
    · exact Or.inl ⟨1, σ.injective (hσx.trans hrev.symm)⟩
    · exact Or.inl ⟨2, σ.injective (hσx.trans h21.symm)⟩
    · exact Or.inr (Or.inl (σ.injective (hσx.trans hs0.symm)))
  · fin_cases p
    · exact Or.inl ⟨1, σ.injective (hσx.trans hrev.symm)⟩
    · exact Or.inl ⟨2, σ.injective (hσx.trans h21.symm)⟩
    · exact Or.inr (Or.inr (σ.injective (hσx.trans hs1.symm)))

private theorem hcAllow_varSpine_out_of_pos {r : Fin m}
    {j : Fin (max 1 (segCount G r) + 1)} {y : HCVertex k m (segCount G)}
    (hpos : 0 < segCount G r) (h : hcAllow G (.varSpine r j) y) :
    y = varBot G.pos r ∨
    (∃ j' : Fin (max 1 (segCount G r) + 1), y = .varSpine r j' ∧ j.val + 1 = j'.val) ∨
    (∃ l : Fin (segCount G r), y = .varSw r l 2 ∧ (l.val = j.val ∨ l.val + 1 = j.val)) := by
  dsimp only [hcAllow, hcEdgeLabel] at h
  by_cases hb : y = varBot G.pos r
  · exact Or.inl hb
  · rw [ite_eq_right (fun h' => hb h'.1), ite_eq_right (Nat.ne_of_gt hpos)] at h
    cases y with
    | varSpine r' j' =>
      rcases isSome_ite_none.1 h with ⟨rfl, hj'⟩
      exact Or.inr (Or.inl ⟨j', rfl, hj'⟩)
    | varSw r' l p =>
      rcases isSome_ite_none.1 h with ⟨rfl, rfl, hl⟩
      exact Or.inr (Or.inr ⟨l, rfl, hl⟩)
    | _ => cases h

/-- For `segCount G r > 0` and `α r = true`, every spine step `l → l + 1` is forced left-to-right
(direct bypass if `varSw r l` is Forward; reverse L→R detour if `varSw r l` is Reverse) and the
rightmost spine vertex exits to `varBot`. -/
private theorem varDiamond_pos_true {σ : Perm (HCVertex k m (segCount G))} (hv : ValidCycle G σ)
    (r : Fin m) (hpos : 0 < segCount G r) (htrue : extractAssign G σ r = true) :
    σ (.varTop r) = .varSpine r 0 ∧
    σ (.varSpine r (spineLast r)) = varBot G.pos r ∧
    ∀ l : Fin (segCount G r),
      (σ (.varSw r l 1) = .varSw r l 2 ∧
        σ (.varSpine r ⟨l.val, by have := l.isLt; omega⟩) =
          .varSpine r ⟨l.val + 1, by have := l.isLt; omega⟩) ∨
      (σ (.varSw r l 1) = .varSw r l 0 ∧
        σ (.varSpine r ⟨l.val, by have := l.isLt; omega⟩) = .varSw r l 2 ∧
        σ (.varSw r l 2) = .varSw r l 1 ∧
        σ (.varSw r l 0) = .varSpine r ⟨l.val + 1, by have := l.isLt; omega⟩) := by
  have ht0 : σ (.varTop r) = .varSpine r 0 := of_decide_eq_true htrue
  have hcard11 := eleven_le_card_hcVertex G
  have hne0last : (0 : Fin (max 1 (segCount G r) + 1)) ≠ spineLast r := fun h => by
    have := congrArg Fin.val h; simp only [Fin.val_zero, Fin.val_last] at this; omega
  have hseg : ∀ l : Fin (segCount G r),
      (σ (.varSw r l 1) = .varSw r l 2 ∧
        σ (.varSpine r ⟨l.val, by have := l.isLt; omega⟩) =
          .varSpine r ⟨l.val + 1, by have := l.isLt; omega⟩) ∨
      (σ (.varSw r l 1) = .varSw r l 0 ∧
        σ (.varSpine r ⟨l.val, by have := l.isLt; omega⟩) = .varSw r l 2 ∧
        σ (.varSw r l 2) = .varSw r l 1 ∧
        σ (.varSw r l 0) = .varSpine r ⟨l.val + 1, by have := l.isLt; omega⟩) := by
    intro l
    let T : Set (HCVertex k m (segCount G)) :=
      { x | (∃ u : Fin (max 1 (segCount G r) + 1), l.val + 1 ≤ u.val ∧ x = .varSpine r u) ∨
            (∃ (l' : Fin (segCount G r)) (p : Fin 3),
              l.val + 1 ≤ l'.val ∧ x = .varSw r l' p ∧ σ (.varSw r l' 1) = .varSw r l' 0) }
    have ha : HCVertex.varSpine r (spineLast r) ∈ T :=
      Or.inl ⟨spineLast r, by simp only [Fin.val_last]; have := l.isLt; omega, rfl⟩
    have hb : HCVertex.varTop r ∉ T := by
      rintro (⟨_, _, h⟩ | ⟨_, _, _, h, _⟩) <;> cases h
    obtain ⟨x, hxnot, hxin⟩ := exists_enter_of_isCycleOn hv.1 ha hb
    have hboundary :
        (x = .varSpine r ⟨l.val, by have := l.isLt; omega⟩ ∧
          σ x = .varSpine r ⟨l.val + 1, by have := l.isLt; omega⟩) ∨
        (x = .varSw r l 0 ∧ σ x = .varSpine r ⟨l.val + 1, by have := l.isLt; omega⟩) := by
      rcases hxin with ⟨u, hu_ge, hσx⟩ | ⟨l', p, hl'_ge, hσx, hrev⟩
      · rcases hcAllow_in_varSpine G (hσx ▸ hv.2 x) with
          ⟨rfl, hu0 | hulast⟩ | ⟨hz, _⟩ | ⟨_, ⟨j', rfl, hj'⟩ | ⟨l', rfl, hl' | hl'⟩⟩
        · rw [hu0] at hu_ge; simp only [Fin.val_zero] at hu_ge; omega
        · rw [ht0] at hσx
          exact absurd ((eq_of_heq (HCVertex.varSpine.inj hσx).2).trans hulast) hne0last
        · omega
        · by_cases hj_eq : j'.val = l.val
          · exact Or.inl ⟨congrArg (HCVertex.varSpine r) (Fin.ext hj_eq),
              hσx.trans (congrArg (HCVertex.varSpine r) (Fin.ext (by dsimp only; omega)))⟩
          · exact absurd (Or.inl ⟨j', by omega, rfl⟩) hxnot
        · exact absurd (Or.inr ⟨l', 0, by omega, rfl, varSw_rev_of_to_spine G hv hσx⟩) hxnot
        · by_cases hl'_eq : l'.val = l.val
          · cases Fin.ext hl'_eq
            exact Or.inr ⟨rfl,
              hσx.trans (congrArg (HCVertex.varSpine r) (Fin.ext (by dsimp only; omega)))⟩
          · exact absurd (Or.inr ⟨l', 0, by omega, rfl, varSw_rev_of_to_spine G hv hσx⟩) hxnot
      · exfalso
        rcases preimage_varSw_of_rev G hv hrev hσx with ⟨q, rfl⟩ | rfl | rfl
        · exact hxnot (Or.inr ⟨l', q, hl'_ge, rfl, hrev⟩)
        · exact hxnot (Or.inl ⟨_, hl'_ge, rfl⟩)
        · exact hxnot (Or.inl ⟨_, by dsimp only; omega, rfl⟩)
    rcases hboundary with ⟨rfl, hdirect⟩ | ⟨rfl, hsw_exit⟩
    · rcases varSw_cases G hv r l with
        ⟨hfwd, _, _, _⟩ | ⟨hrev, h21, hs0, _⟩ | ⟨hrev, h21, hs1, h0s0⟩
      · exact Or.inl ⟨hfwd, hdirect⟩
      · rw [hdirect] at hs0; cases hs0
      · exfalso
        refine pow_ne_self_of_isCycleOn hv.1 (d := 5) (by omega) (by omega)
          (.varSpine r ⟨l.val, by have := l.isLt; omega⟩) ?_
        simp only [pow_succ', pow_zero, mul_one, Perm.mul_apply, hdirect, hs1, h21, hrev, h0s0]
    · rcases varSw_cases G hv r l with ⟨_, _, ha, _⟩ | ⟨hrev, h21, hs0, ho1⟩ | ⟨_, _, _, ho0⟩
      · rw [ha] at hsw_exit; cases hsw_exit
      · exact Or.inr ⟨hrev, hs0, h21, ho1⟩
      · exfalso
        have := congrArg Fin.val (eq_of_heq (HCVertex.varSpine.inj (ho0.symm.trans hsw_exit)).2)
        dsimp only at this; omega
  refine ⟨ht0, ?_, hseg⟩
  rcases hcAllow_varSpine_out_of_pos G hpos (hv.2 (.varSpine r (spineLast r))) with
    hb | ⟨j', _, hj'⟩ | ⟨l', hval, h1 | h2⟩
  · exact hb
  · have := j'.isLt; simp only [Fin.val_last] at hj'; omega
  · have := l'.isLt; simp only [Fin.val_last] at h1; omega
  · rcases hseg l' with ⟨hfwd, _⟩ | ⟨_, hs0, _, _⟩
    · cases σ.injective (hval.trans hfwd.symm)
    · have hv' := congrArg Fin.val (eq_of_heq (HCVertex.varSpine.inj
        (σ.injective (hval.trans hs0.symm))).2)
      simp only [Fin.val_last] at hv' h2; omega

/-- For `segCount G r > 0` and `α r = false`, every gated switch `varSw r l` is forced into
Reverse R→L (disabling all `r`-gated DAG edges!) and `varSpine r 0` exits to `varBot`. -/
private theorem varDiamond_pos_false {σ : Perm (HCVertex k m (segCount G))} (hv : ValidCycle G σ)
    (r : Fin m) (hpos : 0 < segCount G r) (hfalse : extractAssign G σ r = false) :
    σ (.varTop r) = .varSpine r (spineLast r) ∧
    σ (.varSpine r 0) = varBot G.pos r ∧
    ∀ l : Fin (segCount G r),
      σ (.varSw r l 1) = .varSw r l 0 ∧
      σ (.varSpine r ⟨l.val + 1, by have := l.isLt; omega⟩) = .varSw r l 2 ∧
      σ (.varSw r l 2) = .varSw r l 1 ∧
      σ (.varSw r l 0) = .varSpine r ⟨l.val, by have := l.isLt; omega⟩ := by
  have hnot0 : σ (.varTop r) ≠ .varSpine r 0 := of_decide_eq_false hfalse
  have htlast : σ (.varTop r) = .varSpine r (spineLast r) :=
    (hcAllow_varTop G (hv.2 (.varTop r))).resolve_left hnot0
  have hcard11 := eleven_le_card_hcVertex G
  have hseg : ∀ l : Fin (segCount G r),
      σ (.varSw r l 1) = .varSw r l 0 ∧
      σ (.varSpine r ⟨l.val + 1, by have := l.isLt; omega⟩) = .varSw r l 2 ∧
      σ (.varSw r l 2) = .varSw r l 1 ∧
      σ (.varSw r l 0) = .varSpine r ⟨l.val, by have := l.isLt; omega⟩ := by
    intro l
    let H : Set (HCVertex k m (segCount G)) :=
      { x | (∃ u : Fin (max 1 (segCount G r) + 1), u.val ≤ l.val ∧ x = .varSpine r u) ∨
            (∃ (l' : Fin (segCount G r)) (p : Fin 3),
              l'.val < l.val ∧ x = .varSw r l' p ∧ σ (.varSw r l' 1) = .varSw r l' 0) }
    have ha : HCVertex.varSpine r 0 ∈ H := Or.inl ⟨0, Nat.zero_le _, rfl⟩
    have hb : HCVertex.varTop r ∉ H := by
      rintro (⟨_, _, h⟩ | ⟨_, _, _, h, _⟩) <;> cases h
    obtain ⟨x, hxnot, hxin⟩ := exists_enter_of_isCycleOn hv.1 ha hb
    have hsw_enter : x = .varSw r l 0 ∧
        σ x = .varSpine r ⟨l.val, by have := l.isLt; omega⟩ := by
      rcases hxin with ⟨u, hu_le, hσx⟩ | ⟨l', p, hl'_lt, hσx, hrev⟩
      · rcases hcAllow_in_varSpine G (hσx ▸ hv.2 x) with
          ⟨rfl, hu0 | hulast⟩ | ⟨hz, _⟩ | ⟨_, ⟨j', rfl, hj'⟩ | ⟨l', rfl, hl' | hl'⟩⟩
        · exact absurd (hσx.trans (congrArg (HCVertex.varSpine r) hu0)) hnot0
        · rw [hulast] at hu_le; simp only [Fin.val_last] at hu_le; have := l.isLt; omega
        · omega
        · exact absurd (Or.inl ⟨j', by omega, rfl⟩) hxnot
        · by_cases hl'_eq : l'.val = l.val
          · have hle : l' = l := Fin.ext hl'_eq
            subst hle
            exact ⟨rfl, hσx.trans (congrArg (HCVertex.varSpine r) (Fin.ext hl'.symm))⟩
          · exact absurd (Or.inr ⟨l', 0, by omega, rfl, varSw_rev_of_to_spine G hv hσx⟩) hxnot
        · exact absurd (Or.inr ⟨l', 0, by omega, rfl, varSw_rev_of_to_spine G hv hσx⟩) hxnot
      · exfalso
        rcases preimage_varSw_of_rev G hv hrev hσx with ⟨q, rfl⟩ | rfl | rfl
        · exact hxnot (Or.inr ⟨l', q, hl'_lt, rfl, hrev⟩)
        · exact hxnot (Or.inl ⟨_, by dsimp only; omega, rfl⟩)
        · exact hxnot (Or.inl ⟨_, by dsimp only; omega, rfl⟩)
    rcases hsw_enter with ⟨rfl, h0s0⟩
    rcases varSw_cases G hv r l with ⟨_, _, ha', _⟩ | ⟨_, _, _, ho1⟩ | ⟨hrev, h21, hs1, ho0⟩
    · rw [ha'] at h0s0; cases h0s0
    · exfalso
      have := congrArg Fin.val (eq_of_heq (HCVertex.varSpine.inj (ho1.symm.trans h0s0)).2)
      dsimp only at this; omega
    · exact ⟨hrev, hs1, h21, ho0⟩
  refine ⟨htlast, ?_, hseg⟩
  rcases hcAllow_varSpine_out_of_pos G hpos (hv.2 (.varSpine r 0)) with
    hb | ⟨j', hval, hj'⟩ | ⟨l', hval, h1 | h2⟩
  · exact hb
  · exfalso
    have ⟨hrev, hs1, h21, ho0⟩ := hseg ⟨0, hpos⟩
    have h1eq : (⟨1, by omega⟩ : Fin (max 1 (segCount G r) + 1)) = j' :=
      Fin.ext (by simp only [Fin.val_zero, zero_add] at hj'; exact hj')
    refine pow_ne_self_of_isCycleOn hv.1 (d := 5) (by omega) (by omega) (.varSpine r 0) ?_
    have hval' : σ (.varSpine r 0) = .varSpine r ⟨1, by omega⟩ := hval.trans (by rw [h1eq])
    simp only [pow_succ', pow_zero, mul_one, Perm.mul_apply, hval', hs1, h21, hrev]
    exact ho0
  · exfalso
    have hv' := congrArg Fin.val (eq_of_heq (HCVertex.varSpine.inj
      (σ.injective (hval.trans (hseg l').2.1.symm))).2)
    simp only [Fin.val_zero] at hv'; omega
  · simp only [Fin.val_zero] at h2; omega

/-! #### 4d. DAG Path Extraction and Cycle Uniqueness -/

omit [Zero K] [One K] in
private theorem dagSrcV_inj_of_le {u₁ u₂ : Fin (k + 2)} (hu₁ : u₁.val ≤ k) (hu₂ : u₂.val ≤ k)
    (h : dagSrcV (sc := segCount G) u₁ = dagSrcV (sc := segCount G) u₂) : u₁ = u₂ := by
  dsimp only [dagSrcV] at h
  by_cases h1 : u₁.val = 0 <;> by_cases h2 : u₂.val = 0
  · exact Fin.ext (h1.trans h2.symm)
  · rw [dite_eq_left h1, dite_eq_right h2, dite_eq_left hu₂] at h; cases h
  · rw [dite_eq_right h1, dite_eq_left hu₁, dite_eq_left h2] at h; cases h
  · rw [dite_eq_right h1, dite_eq_left hu₁, dite_eq_right h2, dite_eq_left hu₂] at h
    have hv := congrArg Fin.val (HCVertex.dagOut.inj h)
    dsimp only at hv
    exact Fin.ext (by omega)

omit [Zero K] [One K] in
private theorem dagSrcV_ne_varSw (u : Fin (k + 2)) (r : Fin m) (l : Fin (segCount G r))
    (p : Fin 3) : dagSrcV (sc := segCount G) u ≠ .varSw r l p := by
  dsimp only [dagSrcV]; split_ifs <;> intro h <;> cases h

omit [Zero K] [One K] in
private theorem pairwise_lt_chainNodes (S : Finset (Fin k)) :
    (G.chainNodes S).Pairwise (· < ·) := by
  dsimp only [chainNodes]
  rw [List.cons_append, List.pairwise_cons]
  have hlt_fr : (List.finRange k).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [List.getElem_finRange, Fin.lt_def, Fin.val_cast]
    exact hab
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [List.mem_append] at hx
    rcases hx with hx | hx
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
      change (0 : Fin (k + 2)).val < i.val + 1; simp only [Fin.val_zero]; omega
    · rw [List.mem_singleton] at hx; subst hx
      change (0 : Fin (k + 2)).val < k + 1; simp only [Fin.val_zero]; omega
  · rw [List.pairwise_append]
    refine ⟨(hlt_fr.filter _).map G.internal (fun _ _ h => Nat.succ_lt_succ h),
      List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
    rw [List.mem_singleton] at hy; subst hy
    change i.val + 1 < k + 1; omega

omit [Zero K] [One K] in
private theorem mem_chainNodes_iff (S : Finset (Fin k)) (u : Fin (k + 2)) :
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

omit [Zero K] [One K] in
private theorem chainNodes_length_ge_two (S : Finset (Fin k)) : 2 ≤ (G.chainNodes S).length := by
  dsimp only [chainNodes]; simp only [List.length_append, List.length_cons, List.length_nil]
  omega

omit [Zero K] [One K] in
private theorem chainNodes_getElem_zero (S : Finset (Fin k)) :
    (G.chainNodes S)[0]'(by have := chainNodes_length_ge_two G S; omega) = G.src := rfl

omit [Zero K] [One K] in
private theorem chainNodes_getElem_last (S : Finset (Fin k)) :
    (G.chainNodes S)[(G.chainNodes S).length - 1]'(by
      have := chainNodes_length_ge_two G S; omega) = G.snk := by
  let mid := ((List.finRange k).filter fun i => decide (i ∈ S)).map G.internal
  have hL : G.chainNodes S = G.src :: (mid ++ [G.snk]) := by
    dsimp only [chainNodes, mid]; rw [List.cons_append]
  have hlen : (G.src :: (mid ++ [G.snk])).length - 1 = mid.length + 1 := by
    simp only [List.length_cons, List.length_append, List.length_nil]; omega
  simp only [hL]
  rw [show (G.src :: (mid ++ [G.snk]))[(G.src :: (mid ++ [G.snk])).length - 1]'(by
      have := chainNodes_length_ge_two G S; rw [hL] at this; omega) =
      (G.src :: (mid ++ [G.snk]))[mid.length + 1]'(by
        simp only [List.length_cons, List.length_append, List.length_nil]; omega) from by
    congr 1]
  rw [List.getElem_cons_succ, List.getElem_append_right le_rfl]
  simp only [Nat.sub_self, List.getElem_singleton]

private theorem mem_zip_tail_iff {α : Type*} (L : List α) (p : α × α) :
    p ∈ L.zip L.tail ↔ ∃ (t : ℕ) (ht : t + 1 < L.length), L[t] = p.1 ∧ L[t + 1] = p.2 := by
  induction L generalizing p with
  | nil =>
    simp only [List.tail_nil, List.zip_nil_left, List.not_mem_nil, false_iff, not_exists]
    intro t ht; simp only [List.length_nil] at ht; omega
  | cons a tl ih =>
    cases tl with
    | nil =>
      simp only [List.tail_cons, List.zip_nil_right, List.not_mem_nil, false_iff, not_exists]
      intro t ht; simp only [List.length_singleton] at ht; omega
    | cons b rest =>
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact ⟨0, by simp only [List.length_cons]; omega, (Prod.mk.inj h).1.symm,
            (Prod.mk.inj h).2.symm⟩
        · obtain ⟨t, ht, h1, h2⟩ := (ih p).1 h
          exact ⟨t + 1, by simp only [List.length_cons] at ht ⊢; omega, h1, h2⟩
      · rintro ⟨t, ht, h1, h2⟩
        cases t with
        | zero => exact Or.inl (Prod.ext h1.symm h2.symm)
        | succ t' =>
          exact Or.inr ((ih p).2 ⟨t', by simp only [List.length_cons] at ht ⊢; omega, h1, h2⟩)

/-- Every active DAG source vertex (`src` or `internal i` with `i ∈ extractActive G σ`) takes a
unique active DAG edge (direct ungated or Forward-mode gated) to an active target (`internal j`
with `j ∈ extractActive G σ` or `snk`). -/
private theorem dagStep_of_validCycle {σ : Perm (HCVertex k m (segCount G))} (hv : ValidCycle G σ)
    {u : Fin (k + 2)} (hu : u = G.src ∨ ∃ i ∈ extractActive G σ, u = G.internal i) :
    ∃ v : Fin (k + 2),
      G.IsActiveEdge (extractAssign G σ) u v ∧ u.val < v.val ∧
      (v = G.snk ∨ ∃ j ∈ extractActive G σ, v = G.internal j) ∧
      (((∃ wt, G.edge u v = some (wt, none)) ∧ σ (dagSrcV u) = dagDstV v) ∨
       (∃ (r : Fin m) (l : Fin (segCount G r)),
         gatedEdge G r l = (u, v) ∧ extractAssign G σ r = true ∧
         σ (dagSrcV u) = .varSw r l 0 ∧ σ (.varSw r l 0) = .varSw r l 1 ∧
         σ (.varSw r l 1) = .varSw r l 2 ∧ σ (.varSw r l 2) = dagDstV v)) := by
  have hdagIn_active : ∀ j : Fin k, ∀ x : HCVertex k m (segCount G),
      σ x = .dagIn j → x ≠ .eqSw1 j 2 → j ∈ extractActive G σ := fun j x hx hne => by
    simp only [extractActive, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases eqCoupler_cases G hv j with hA | hB
    · exact hA.1
    · exact absurd (σ.injective (hx.trans hB.2.2.2.1.symm)) hne
  have handle_varSw : ∀ (r : Fin m) (l : Fin (segCount G r)),
      (gatedEdge G r l).1 = u → σ (dagSrcV u) = .varSw r l 0 →
      ∃ v : Fin (k + 2),
        G.IsActiveEdge (extractAssign G σ) u v ∧ u.val < v.val ∧
        (v = G.snk ∨ ∃ j ∈ extractActive G σ, v = G.internal j) ∧
        (((∃ wt, G.edge u v = some (wt, none)) ∧ σ (dagSrcV u) = dagDstV v) ∨
         (∃ (r : Fin m) (l : Fin (segCount G r)),
           gatedEdge G r l = (u, v) ∧ extractAssign G σ r = true ∧
           σ (dagSrcV u) = .varSw r l 0 ∧ σ (.varSw r l 0) = .varSw r l 1 ∧
           σ (.varSw r l 1) = .varSw r l 2 ∧ σ (.varSw r l 2) = dagDstV v)) := by
    intro r l h1 hσu
    have hfwd : σ (.varSw r l 1) = .varSw r l 2 ∧
        σ (.varSw r l 0) = .varSw r l 1 ∧
        σ (.varSw r l 2) = dagDstV (gatedEdge G r l).2 := by
      rcases varSw_cases G hv r l with ⟨hb, _, ha, hc⟩ | ⟨hrev, _, _, _⟩ | ⟨hrev, _, _, _⟩
      · exact ⟨hb, ha, hc⟩
      · exfalso
        have := σ.injective (hσu.trans hrev.symm)
        exact dagSrcV_ne_varSw G u r l 1 this
      · exfalso
        have := σ.injective (hσu.trans hrev.symm)
        exact dagSrcV_ne_varSw G u r l 1 this
    have hα : extractAssign G σ r = true := by
      cases hval : extractAssign G σ r with
      | true => rfl
      | false =>
        have hpos : 0 < segCount G r := Nat.pos_of_ne_zero (by have := l.isLt; omega)
        have hrev := ((varDiamond_pos_false G hv r hpos hval).2.2 l).1
        rw [hfwd.1] at hrev; cases hrev
    let v := (gatedEdge G r l).2
    have huv : gatedEdge G r l = (u, v) := Prod.ext h1 rfl
    obtain ⟨wt, hedge⟩ := gatedEdge_spec G r l
    rw [huv] at hedge
    have hlt : u.val < v.val := G.acyclic u v (by rw [hedge]; rfl)
    have hv_mem : v = G.snk ∨ ∃ j ∈ extractActive G σ, v = G.internal j := by
      by_cases hvT : v.val = k + 1
      · exact Or.inl (Fin.ext hvT)
      · let j : Fin k := ⟨v.val - 1, by omega⟩
        have hvj : v = G.internal j := Fin.ext (by dsimp only [internal, j]; omega)
        have hdst : dagDstV (sc := segCount G) v = .dagIn j := by
          rw [hvj, dagDstV_internal]
        have hjS : j ∈ extractActive G σ :=
          hdagIn_active j (.varSw r l 2) (hfwd.2.2.trans hdst) (fun h => by cases h)
        exact Or.inr ⟨j, hjS, hvj⟩
    exact ⟨v, ⟨wt, some r, hedge, fun r' hr' => by cases hr'; exact hα⟩, hlt, hv_mem,
      Or.inr ⟨r, l, huv, hα, hσu, hfwd.2.1, hfwd.1, hfwd.2.2⟩⟩
  rcases hu with rfl | ⟨i, hiS, rfl⟩
  · have hallow := hv.2 .src
    dsimp only [hcAllow, hcEdgeLabel] at hallow
    cases hval : σ .src with
    | dagIn j =>
      rw [hval] at hallow; dsimp only at hallow
      cases he : G.edge G.src (G.internal j) with
      | none => rw [he] at hallow; cases hallow
      | some q =>
        rcases q with ⟨wt, g⟩
        cases g with
        | some r => rw [he] at hallow; cases hallow
        | none =>
          have hjS : j ∈ extractActive G σ :=
            hdagIn_active j .src hval (fun h => by cases h)
          refine ⟨G.internal j, ⟨wt, none, he, fun _ hr => by cases hr⟩,
            G.acyclic _ _ (by rw [he]; rfl), Or.inr ⟨j, hjS, rfl⟩,
            Or.inl ⟨⟨wt, he⟩, ?_⟩⟩
          rw [dagSrcV_src, dagDstV_internal]; exact hval
    | varSw r l p =>
      rw [hval] at hallow; dsimp only at hallow
      split_ifs at hallow with hp
      · rcases hp with ⟨rfl, h1⟩
        exact handle_varSw r l h1 (by rw [dagSrcV_src]; exact hval)
      · cases hallow
    | src | snk | dagOut _ | master _ | eqSw1 _ _ | eqSw2 _ _ | varTop _ | varSpine _ _ =>
      rw [hval] at hallow; cases hallow
  · have hi_modeA : σ (.dagOut i) ≠ .eqSw2 i 0 := by
      have hi' : σ (.eqSw1 i 1) = .eqSw1 i 0 := (Finset.mem_filter.1 hiS).2
      rcases eqCoupler_cases G hv i with hA | hB
      · exact hA.2.2.2.2.2.2.2.2.1
      · rw [hi'] at hB; cases hB.1
    have hallow := hv.2 (.dagOut i)
    dsimp only [hcAllow, hcEdgeLabel] at hallow
    cases hval : σ (.dagOut i) with
    | eqSw2 i' p =>
      rw [hval] at hallow; dsimp only at hallow
      split_ifs at hallow with hp
      · rcases hp with ⟨rfl, rfl⟩; exact absurd hval hi_modeA
      · cases hallow
    | dagIn j =>
      rw [hval] at hallow; dsimp only at hallow
      cases he : G.edge (G.internal i) (G.internal j) with
      | none => rw [he] at hallow; cases hallow
      | some q =>
        rcases q with ⟨wt, g⟩
        cases g with
        | some r => rw [he] at hallow; cases hallow
        | none =>
          have hjS : j ∈ extractActive G σ :=
            hdagIn_active j (.dagOut i) hval (fun h => by cases h)
          refine ⟨G.internal j, ⟨wt, none, he, fun _ hr => by cases hr⟩,
            G.acyclic _ _ (by rw [he]; rfl), Or.inr ⟨j, hjS, rfl⟩,
            Or.inl ⟨⟨wt, he⟩, ?_⟩⟩
          rw [dagSrcV_internal, dagDstV_internal]; exact hval
    | snk =>
      rw [hval] at hallow; dsimp only at hallow
      cases he : G.edge (G.internal i) G.snk with
      | none => rw [he] at hallow; cases hallow
      | some q =>
        rcases q with ⟨wt, g⟩
        cases g with
        | some r => rw [he] at hallow; cases hallow
        | none =>
          refine ⟨G.snk, ⟨wt, none, he, fun _ hr => by cases hr⟩,
            G.acyclic _ _ (by rw [he]; rfl), Or.inl rfl, Or.inl ⟨⟨wt, he⟩, ?_⟩⟩
          rw [dagSrcV_internal, dagDstV_snk]; exact hval
    | varSw r l p =>
      rw [hval] at hallow; dsimp only at hallow
      split_ifs at hallow with hp
      · rcases hp with ⟨rfl, h1⟩
        exact handle_varSw r l h1 (by rw [dagSrcV_internal]; exact hval)
      · cases hallow
    | src | dagOut _ | master _ | eqSw1 _ _ | varTop _ | varSpine _ _ =>
      rw [hval] at hallow; cases hallow

/-- Core combinatorial theorem on a valid cycle `σ`: `(extractAssign G σ, extractActive G σ)` is
an active `src → snk` path of `G`, and `σ` traverses every consecutive edge of
`G.chainNodes (extractActive G σ)` directly (if ungated) or via its Forward-mode `varSw` (if
gated). -/
private theorem validCycle_dag_spec {σ : Perm (HCVertex k m (segCount G))} (hv : ValidCycle G σ) :
    G.IsActivePath (extractAssign G σ) (extractActive G σ) ∧
    (∀ (t : ℕ) (ht : t + 1 < (G.chainNodes (extractActive G σ)).length),
      let u := (G.chainNodes (extractActive G σ))[t]'(by omega)
      let v := (G.chainNodes (extractActive G σ))[t + 1]
      ((∃ wt, G.edge u v = some (wt, none)) ∧ σ (dagSrcV u) = dagDstV v) ∨
      (∃ (r : Fin m) (l : Fin (segCount G r)),
        gatedEdge G r l = (u, v) ∧ extractAssign G σ r = true ∧
        σ (dagSrcV u) = .varSw r l 0 ∧ σ (.varSw r l 0) = .varSw r l 1 ∧
        σ (.varSw r l 1) = .varSw r l 2 ∧ σ (.varSw r l 2) = dagDstV v)) := by
  let S := extractActive G σ
  let L := G.chainNodes S
  have hlen2 : 2 ≤ L.length := chainNodes_length_ge_two G S
  have hpw : L.Pairwise (· < ·) := pairwise_lt_chainNodes G S
  have hnd : L.Nodup := hpw.imp ne_of_lt
  have hlt_idx : ∀ {a b : ℕ} (ha : a < L.length) (hb : b < L.length),
      a < b → L[a] < L[b] := fun {a b} ha hb hab => List.pairwise_iff_getElem.1 hpw a b ha hb hab
  have hsrc_mem : ∀ (t : Fin (L.length - 1)),
      L[t.val]'(by omega) = G.src ∨ ∃ i ∈ S, L[t.val]'(by omega) = G.internal i := by
    intro t
    have ht_lt : t.val < L.length := by have := t.isLt; omega
    have hmem := (mem_chainNodes_iff G S L[t.val]).1 (List.getElem_mem ht_lt)
    rcases hmem with h0 | hi | hsnk
    · exact Or.inl h0
    · exact Or.inr hi
    · exfalso
      have hlt := hlt_idx (a := t.val) (b := L.length - 1) ht_lt (by omega)
        (by have := t.isLt; omega)
      rw [hsnk, chainNodes_getElem_last G S] at hlt
      exact lt_irrefl _ hlt
  choose f hf_act hf_lt hf_mem hf_step using fun t : Fin (L.length - 1) =>
    dagStep_of_validCycle G hv (hsrc_mem t)
  have hf_in_tail : ∀ t : Fin (L.length - 1),
      ∃ j : Fin (L.length - 1), L[j.val + 1]'(by omega) = f t := by
    intro t
    have hmem : f t ∈ L := by
      rw [mem_chainNodes_iff G S]
      rcases hf_mem t with hsnk | hi
      · exact Or.inr (Or.inr hsnk)
      · exact Or.inr (Or.inl hi)
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hmem
    have hpos : 0 < idx := by
      by_contra h0
      have hi0 : idx = 0 := by omega
      subst hi0
      rw [chainNodes_getElem_zero G S] at hget
      have := hf_lt t
      rw [← hget] at this
      change _ < (0 : Fin (k + 2)).val at this; simp only [Fin.val_zero] at this; omega
    exact ⟨⟨idx - 1, by omega⟩, by simpa only [Nat.sub_add_cancel hpos] using hget⟩
  choose g hg using hf_in_tail
  have hg_inj : Function.Injective g := by
    intro t₁ t₂ hgeq
    have hfeq : f t₁ = f t₂ := (hg t₁).symm.trans (by rw [hgeq, hg t₂])
    have hle1 : (L[t₁.val]'(by omega)).val ≤ k := by
      have := hf_lt t₁; omega
    have hle2 : (L[t₂.val]'(by omega)).val ≤ k := by
      have := hf_lt t₂; omega
    have hu_eq : L[t₁.val]'(by omega) = L[t₂.val]'(by omega) := by
      rcases hf_step t₁ with ⟨_, h1⟩ | ⟨r₁, l₁, he1, _, _, _, _, h1⟩
      · rcases hf_step t₂ with ⟨_, h2⟩ | ⟨r₂, l₂, _, _, _, _, _, h2⟩
        · exact dagSrcV_inj_of_le G hle1 hle2 (σ.injective (h1.trans (hfeq ▸ h2.symm)))
        · exact absurd (σ.injective (h1.trans (hfeq ▸ h2.symm))) (dagSrcV_ne_varSw G _ _ _ _)
      · rcases hf_step t₂ with ⟨_, h2⟩ | ⟨r₂, l₂, he2, _, _, _, _, h2⟩
        · exact absurd (σ.injective (h2.trans (hfeq.symm ▸ h1.symm))) (dagSrcV_ne_varSw G _ _ _ _)
        · have hsw := σ.injective (h1.trans (hfeq ▸ h2.symm))
          have hr : r₁ = r₂ := (HCVertex.varSw.inj hsw).1
          subst hr
          have hl : l₁ = l₂ := eq_of_heq (HCVertex.varSw.inj hsw).2.1
          subst hl
          exact (Prod.mk.inj (he1.symm.trans he2)).1
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hu_eq)
  have hg_le : ∀ t : Fin (L.length - 1), t.val ≤ (g t).val := by
    intro t
    by_contra hlt'
    have hlt_gt : (g t).val + 1 ≤ t.val := by omega
    by_cases heq : (g t).val + 1 = t.val
    · have h1 := hf_lt t
      have hsame : L[(g t).val + 1]'(by omega) = L[t.val]'(by omega) := by congr 1
      rw [← hg t, hsame] at h1; omega
    · have h1 := hlt_idx (a := (g t).val + 1) (b := t.val) (by omega) (by omega) (by omega)
      rw [hg t] at h1
      have h2 := hf_lt t
      change (f t).val < _ at h1; omega
  have hg_id : ∀ t : Fin (L.length - 1), g t = t := by
    let e := Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg_inj)
    have hsum : ∑ t : Fin (L.length - 1), t.val = ∑ t : Fin (L.length - 1), (g t).val :=
      (Equiv.sum_comp e Fin.val).symm
    have hpt := (Finset.sum_eq_sum_iff_of_le (fun t _ => hg_le t)).1 hsum
    intro t
    exact Fin.ext (hpt t (Finset.mem_univ t)).symm
  have hf_succ : ∀ (t : ℕ) (ht : t + 1 < L.length),
      f ⟨t, by omega⟩ = L[t + 1] := fun t ht => by
    have h1 := hg ⟨t, by omega⟩
    rw [hg_id ⟨t, by omega⟩] at h1
    exact h1.symm
  refine ⟨?_, fun t ht => ?_⟩
  · rw [IsActivePath, List.isChain_iff_getElem]
    intro t ht
    have htL : t + 1 < L.length := ht
    have hf_eq := hf_succ t htL
    change G.IsActiveEdge (extractAssign G σ) L[t] L[t + 1]
    rw [← hf_eq]
    exact hf_act ⟨t, by omega⟩
  · have htL : t + 1 < L.length := ht
    have hs := hf_step ⟨t, by omega⟩
    rw [hf_succ t htL] at hs
    exact hs

/-- A gated switch `varSw r l` is in Forward mode iff its edge is traversed by `chainNodes S`. -/
private theorem validCycle_varSw_fwd_iff {σ : Perm (HCVertex k m (segCount G))}
    (hv : ValidCycle G σ) (r : Fin m) (l : Fin (segCount G r)) :
    σ (.varSw r l 1) = .varSw r l 2 ↔
      gatedEdge G r l ∈
        (G.chainNodes (extractActive G σ)).zip (G.chainNodes (extractActive G σ)).tail := by
  have hspec := (validCycle_dag_spec G hv).2
  constructor
  · intro hfwd
    have hsw := (varSw_cases G hv r l).resolve_right (by
      rintro (⟨hrev, _⟩ | ⟨hrev, _⟩) <;> (rw [hfwd] at hrev; cases hrev))
    let u := (gatedEdge G r l).1
    have hu_le : u.val ≤ k := by have := gatedEdge_lt G r l; omega
    have hu_mem : u = G.src ∨ ∃ i ∈ extractActive G σ, u = G.internal i := by
      by_cases hu0 : u.val = 0
      · exact Or.inl (Fin.ext hu0)
      · let i : Fin k := ⟨u.val - 1, by omega⟩
        have hui : u = G.internal i := Fin.ext (by dsimp only [internal, i]; omega)
        have hiS : i ∈ extractActive G σ := by
          simp only [extractActive, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases eqCoupler_cases G hv i with hA | hB
          · exact hA.1
          · exfalso
            have hsrc : σ (dagSrcV u) = .varSw r l 0 := hsw.2.1
            rw [hui, dagSrcV_internal, hB.2.2.2.2.2.1] at hsrc; cases hsrc
        exact Or.inr ⟨i, hiS, hui⟩
    have hu_in_L : u ∈ G.chainNodes (extractActive G σ) := by
      rw [mem_chainNodes_iff G _]
      rcases hu_mem with h0 | hi
      · exact Or.inl h0
      · exact Or.inr (Or.inl hi)
    obtain ⟨t, ht, hget⟩ := List.mem_iff_getElem.1 hu_in_L
    have ht1 : t + 1 < (G.chainNodes (extractActive G σ)).length := by
      by_contra hge
      have htlast : t = (G.chainNodes (extractActive G σ)).length - 1 := by omega
      subst htlast
      rw [chainNodes_getElem_last G _] at hget
      have : u.val = k + 1 := congrArg Fin.val hget.symm
      omega
    rw [mem_zip_tail_iff]
    refine ⟨t, ht1, hget, ?_⟩
    rcases hspec t ht1 with ⟨_, hdir⟩ | ⟨r', l', he', _, h0', _, _, _⟩
    · exfalso
      rw [hget] at hdir
      have := hsw.2.1.symm.trans hdir
      exact dagDstV_ne_varSw G _ r l 0 this.symm
    · rw [hget] at h0'
      have hsw' := hsw.2.1.symm.trans h0'
      have hr : r = r' := (HCVertex.varSw.inj hsw').1
      subst hr
      have hl : l = l' := eq_of_heq (HCVertex.varSw.inj hsw').2.1
      subst hl
      exact (Prod.mk.inj he').2.symm
  · intro hmem
    rw [mem_zip_tail_iff] at hmem
    obtain ⟨t, ht1, h1, h2⟩ := hmem
    rcases hspec t ht1 with ⟨⟨wt, hnone⟩, _⟩ | ⟨r', l', he', _, _, _, hfwd', _⟩
    · exfalso
      obtain ⟨wt', hsome⟩ := gatedEdge_spec G r l
      rw [← h1, ← h2, hnone] at hsome; cases hsome
    · have heq : gatedEdge G r' l' = gatedEdge G r l := he'.trans (Prod.ext h1 h2)
      have hr : r' = r := gatedEdge_gate_eq G heq
      subst hr
      have hl : l' = l := gatedEdge_inj_same G r' heq
      subst hl
      exact hfwd'

/-- **Uniqueness of the Hamiltonian cycle given `(α, S)`**: two valid cycles with the same
extracted Boolean assignment and active internal-vertex set are equal. -/
private theorem validCycle_unique {σ₁ σ₂ : Perm (HCVertex k m (segCount G))}
    (hv₁ : ValidCycle G σ₁) (hv₂ : ValidCycle G σ₂)
    (hα : extractAssign G σ₁ = extractAssign G σ₂)
    (hS : extractActive G σ₁ = extractActive G σ₂) : σ₁ = σ₂ := by
  have hfwd_iff : ∀ r l, σ₁ (.varSw r l 1) = .varSw r l 2 ↔ σ₂ (.varSw r l 1) = .varSw r l 2 := by
    intro r l
    rw [validCycle_varSw_fwd_iff G hv₁, validCycle_varSw_fwd_iff G hv₂, hS]
  have hspec₁ := (validCycle_dag_spec G hv₁).2
  have hspec₂ := (validCycle_dag_spec G hv₂).2
  have hdag_eq : ∀ u : Fin (k + 2),
      (u = G.src ∨ ∃ i ∈ extractActive G σ₁, u = G.internal i) →
      σ₁ (dagSrcV u) = σ₂ (dagSrcV u) := by
    intro u hu
    have hu_in : u ∈ G.chainNodes (extractActive G σ₁) := by
      rw [mem_chainNodes_iff G _]
      rcases hu with rfl | hi
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hi)
    obtain ⟨t, ht, hget⟩ := List.mem_iff_getElem.1 hu_in
    have ht1 : t + 1 < (G.chainNodes (extractActive G σ₁)).length := by
      by_contra hge
      have htlast : t = (G.chainNodes (extractActive G σ₁)).length - 1 := by omega
      subst htlast
      rw [chainNodes_getElem_last G _] at hget
      rcases hu with rfl | ⟨i, _, rfl⟩
      · have := congrArg Fin.val hget; change k + 1 = 0 at this; omega
      · have := congrArg Fin.val hget; change k + 1 = i.val + 1 at this; omega
    have hs1 := hspec₁ t ht1
    have ht1' : t + 1 < (G.chainNodes (extractActive G σ₂)).length := by rwa [← hS]
    have hs2 := hspec₂ t ht1'
    have hget1 : (G.chainNodes (extractActive G σ₂))[t]'(by omega) = u := by
      simpa only [← hS] using hget
    have hget2 : (G.chainNodes (extractActive G σ₂))[t + 1]'ht1' =
        (G.chainNodes (extractActive G σ₁))[t + 1]'ht1 := by simp only [← hS]
    rw [hget] at hs1
    rw [hget1, hget2] at hs2
    rcases hs1 with ⟨⟨wt₁, he1⟩, h1⟩ | ⟨r₁, l₁, he1, _, h1, _, _, _⟩
    · rcases hs2 with ⟨_, h2⟩ | ⟨r₂, l₂, he2, _, _, _, _, _⟩
      · exact h1.trans h2.symm
      · obtain ⟨wt₂, hsome⟩ := gatedEdge_spec G r₂ l₂
        rw [he2, he1] at hsome; cases hsome
    · rcases hs2 with ⟨⟨wt₂, he2⟩, _⟩ | ⟨r₂, l₂, he2, _, h2, _, _, _⟩
      · obtain ⟨wt₁, hsome⟩ := gatedEdge_spec G r₁ l₁
        rw [he1, he2] at hsome; cases hsome
      · have heq : gatedEdge G r₁ l₁ = gatedEdge G r₂ l₂ := he1.trans he2.symm
        have hr : r₁ = r₂ := gatedEdge_gate_eq G heq
        subst hr
        have hl : l₁ = l₂ := gatedEdge_inj_same G r₁ heq
        subst hl
        exact h1.trans h2.symm
  apply Equiv.ext
  intro x
  cases x with
  | src => simpa only [dagSrcV_src] using hdag_eq G.src (Or.inl rfl)
  | snk => exact (hcAllow_snk G (hv₁.2 .snk)).trans (hcAllow_snk G (hv₂.2 .snk)).symm
  | dagIn i =>
    exact (hcAllow_dagIn G (hv₁.2 (.dagIn i))).trans (hcAllow_dagIn G (hv₂.2 (.dagIn i))).symm
  | dagOut i =>
    by_cases hi : i ∈ extractActive G σ₁
    · simpa only [dagSrcV_internal] using hdag_eq (G.internal i) (Or.inr ⟨i, hi, rfl⟩)
    · have hi2 : i ∉ extractActive G σ₂ := hS ▸ hi
      have hB1 := (eqCoupler_cases G hv₁ i).resolve_left fun hA =>
        hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, hA.1⟩)
      have hB2 := (eqCoupler_cases G hv₂ i).resolve_left fun hA =>
        hi2 (Finset.mem_filter.2 ⟨Finset.mem_univ i, hA.1⟩)
      exact hB1.2.2.2.2.2.1.trans hB2.2.2.2.2.2.1.symm
  | master i =>
    by_cases hi : i ∈ extractActive G σ₁
    · have hA1 := (eqCoupler_cases G hv₁ i).resolve_right fun hB => by
        have h1 := (Finset.mem_filter.1 hi).2; rw [hB.1] at h1; cases h1
      have hA2 := (eqCoupler_cases G hv₂ i).resolve_right fun hB => by
        have h2 := (Finset.mem_filter.1 (hS ▸ hi)).2; rw [hB.1] at h2; cases h2
      exact hA1.2.1.trans hA2.2.1.symm
    · have hB1 := (eqCoupler_cases G hv₁ i).resolve_left fun hA =>
        hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, hA.1⟩)
      have hB2 := (eqCoupler_cases G hv₂ i).resolve_left fun hA =>
        (hS ▸ hi) (Finset.mem_filter.2 ⟨Finset.mem_univ i, hA.1⟩)
      exact hB1.2.1.trans hB2.2.1.symm
  | eqSw1 i p =>
    by_cases hi : i ∈ extractActive G σ₁
    · have hA1 := (eqCoupler_cases G hv₁ i).resolve_right fun hB => by
        have h1 := (Finset.mem_filter.1 hi).2; rw [hB.1] at h1; cases h1
      have hA2 := (eqCoupler_cases G hv₂ i).resolve_right fun hB => by
        have h2 := (Finset.mem_filter.1 (hS ▸ hi)).2; rw [hB.1] at h2; cases h2
      fin_cases p
      · exact hA1.2.2.2.1.trans hA2.2.2.2.1.symm
      · exact hA1.1.trans hA2.1.symm
      · exact hA1.2.2.1.trans hA2.2.2.1.symm
    · have hB1 := (eqCoupler_cases G hv₁ i).resolve_left fun hA =>
        hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, hA.1⟩)
      have hB2 := (eqCoupler_cases G hv₂ i).resolve_left fun hA =>
        (hS ▸ hi) (Finset.mem_filter.2 ⟨Finset.mem_univ i, hA.1⟩)
      fin_cases p
      · exact hB1.2.2.1.trans hB2.2.2.1.symm
      · exact hB1.1.trans hB2.1.symm
      · exact hB1.2.2.2.1.trans hB2.2.2.2.1.symm
  | eqSw2 i p =>
    by_cases hi : i ∈ extractActive G σ₁
    · have hA1 := (eqCoupler_cases G hv₁ i).resolve_right fun hB => by
        have h1 := (Finset.mem_filter.1 hi).2; rw [hB.1] at h1; cases h1
      have hA2 := (eqCoupler_cases G hv₂ i).resolve_right fun hB => by
        have h2 := (Finset.mem_filter.1 (hS ▸ hi)).2; rw [hB.1] at h2; cases h2
      fin_cases p
      · exact hA1.2.2.2.2.2.2.1.trans hA2.2.2.2.2.2.2.1.symm
      · exact hA1.2.2.2.2.2.1.trans hA2.2.2.2.2.2.1.symm
      · exact hA1.2.2.2.2.1.trans hA2.2.2.2.2.1.symm
    · have hB1 := (eqCoupler_cases G hv₁ i).resolve_left fun hA =>
        hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, hA.1⟩)
      have hB2 := (eqCoupler_cases G hv₂ i).resolve_left fun hA =>
        (hS ▸ hi) (Finset.mem_filter.2 ⟨Finset.mem_univ i, hA.1⟩)
      fin_cases p
      · exact hB1.2.2.2.2.2.2.1.trans hB2.2.2.2.2.2.2.1.symm
      · exact hB1.2.2.2.2.2.2.2.1.trans hB2.2.2.2.2.2.2.2.1.symm
      · exact hB1.2.2.2.2.2.2.2.2.trans hB2.2.2.2.2.2.2.2.2.symm
  | varTop r =>
    have hr := congrFun hα r
    cases hv1 : extractAssign G σ₁ r with
    | true =>
      have hv2 : extractAssign G σ₂ r = true := hr.symm.trans hv1
      exact (of_decide_eq_true hv1).trans (of_decide_eq_true hv2).symm
    | false =>
      have hv2 : extractAssign G σ₂ r = false := hr.symm.trans hv1
      have h1 := (hcAllow_varTop G (hv₁.2 (.varTop r))).resolve_left (of_decide_eq_false hv1)
      have h2 := (hcAllow_varTop G (hv₂.2 (.varTop r))).resolve_left (of_decide_eq_false hv2)
      exact h1.trans h2.symm
  | varSpine r j =>
    have hr := congrFun hα r
    by_cases h0 : segCount G r = 0
    · cases hv1 : extractAssign G σ₁ r with
      | true =>
        have hv2 : extractAssign G σ₂ r = true := hr.symm.trans hv1
        have h1 := (varDiamond_zero_spec G hv₁ r h0).resolve_right (by rw [hv1]; intro h; cases h.1)
        have h2 := (varDiamond_zero_spec G hv₂ r h0).resolve_right (by rw [hv2]; intro h; cases h.1)
        by_cases hj0 : j.val = 0
        · have hj' : j = 0 := Fin.ext hj0
          rw [hj']; exact h1.2.2.1.trans h2.2.2.1.symm
        · have hj' : j = spineLast r := Fin.ext (by
            have := j.isLt; simp only [Fin.val_last]; omega)
          rw [hj']; exact h1.2.2.2.trans h2.2.2.2.symm
      | false =>
        have hv2 : extractAssign G σ₂ r = false := hr.symm.trans hv1
        have h1 := (varDiamond_zero_spec G hv₁ r h0).resolve_left (by rw [hv1]; intro h; cases h.1)
        have h2 := (varDiamond_zero_spec G hv₂ r h0).resolve_left (by rw [hv2]; intro h; cases h.1)
        by_cases hj0 : j.val = 0
        · have hj' : j = 0 := Fin.ext hj0
          rw [hj']; exact h1.2.2.2.trans h2.2.2.2.symm
        · have hj' : j = spineLast r := Fin.ext (by
            have := j.isLt; simp only [Fin.val_last]; omega)
          rw [hj']; exact h1.2.2.1.trans h2.2.2.1.symm
    · have hpos : 0 < segCount G r := Nat.pos_of_ne_zero h0
      cases hv1 : extractAssign G σ₁ r with
      | true =>
        have hv2 : extractAssign G σ₂ r = true := hr.symm.trans hv1
        have h1 := varDiamond_pos_true G hv₁ r hpos hv1
        have h2 := varDiamond_pos_true G hv₂ r hpos hv2
        by_cases hjlast : j.val = segCount G r
        · have hj' : j = spineLast r := Fin.ext (by simp only [Fin.val_last]; omega)
          rw [hj']; exact h1.2.1.trans h2.2.1.symm
        · let l : Fin (segCount G r) := ⟨j.val, by have := j.isLt; omega⟩
          have hj' : j = ⟨l.val, by have := l.isLt; omega⟩ := Fin.ext rfl
          rw [hj']
          rcases h1.2.2 l with ⟨hf1, hstep1⟩ | ⟨hr1, hstep1, _, _⟩
          · have hf2 := (hfwd_iff r l).1 hf1
            have hstep2 := (h2.2.2 l).resolve_right (by intro h; rw [hf2] at h; cases h.1)
            exact hstep1.trans hstep2.2.symm
          · have hnf2 : σ₂ (.varSw r l 1) ≠ .varSw r l 2 := fun hf2 => by
              have hf1 := (hfwd_iff r l).2 hf2; rw [hr1] at hf1; cases hf1
            have hstep2 := (h2.2.2 l).resolve_left (fun h => hnf2 h.1)
            exact hstep1.trans hstep2.2.1.symm
      | false =>
        have hv2 : extractAssign G σ₂ r = false := hr.symm.trans hv1
        have h1 := varDiamond_pos_false G hv₁ r hpos hv1
        have h2 := varDiamond_pos_false G hv₂ r hpos hv2
        by_cases hj0 : j.val = 0
        · have hj' : j = 0 := Fin.ext hj0
          rw [hj']; exact h1.2.1.trans h2.2.1.symm
        · let l : Fin (segCount G r) := ⟨j.val - 1, by have := j.isLt; omega⟩
          have hj' : j = ⟨l.val + 1, by have := l.isLt; omega⟩ := Fin.ext (by dsimp only [l]; omega)
          rw [hj']
          exact (h1.2.2 l).2.1.trans (h2.2.2 l).2.1.symm
  | varSw r l p =>
    have hr := congrFun hα r
    have hpos : 0 < segCount G r := Nat.pos_of_ne_zero (by have := l.isLt; omega)
    by_cases hfwd1 : σ₁ (.varSw r l 1) = .varSw r l 2
    · have hfwd2 := (hfwd_iff r l).1 hfwd1
      have hsw1 := (varSw_cases G hv₁ r l).resolve_right (by
        rintro (⟨h, _⟩ | ⟨h, _⟩) <;> (rw [hfwd1] at h; cases h))
      have hsw2 := (varSw_cases G hv₂ r l).resolve_right (by
        rintro (⟨h, _⟩ | ⟨h, _⟩) <;> (rw [hfwd2] at h; cases h))
      fin_cases p
      · exact hsw1.2.2.1.trans hsw2.2.2.1.symm
      · exact hsw1.1.trans hsw2.1.symm
      · exact hsw1.2.2.2.trans hsw2.2.2.2.symm
    · have hnf2 : σ₂ (.varSw r l 1) ≠ .varSw r l 2 := fun h => hfwd1 ((hfwd_iff r l).2 h)
      cases hv1 : extractAssign G σ₁ r with
      | true =>
        have hv2 : extractAssign G σ₂ r = true := hr.symm.trans hv1
        have h1 := ((varDiamond_pos_true G hv₁ r hpos hv1).2.2 l).resolve_left (fun h => hfwd1 h.1)
        have h2 := ((varDiamond_pos_true G hv₂ r hpos hv2).2.2 l).resolve_left (fun h => hnf2 h.1)
        fin_cases p
        · exact h1.2.2.2.trans h2.2.2.2.symm
        · exact h1.1.trans h2.1.symm
        · exact h1.2.2.1.trans h2.2.2.1.symm
      | false =>
        have hv2 : extractAssign G σ₂ r = false := hr.symm.trans hv1
        have h1 := (varDiamond_pos_false G hv₁ r hpos hv1).2.2 l
        have h2 := (varDiamond_pos_false G hv₂ r hpos hv2).2.2 l
        fin_cases p
        · exact h1.2.2.2.trans h2.2.2.2.symm
        · exact h1.1.trans h2.1.symm
        · exact h1.2.2.1.trans h2.2.2.1.symm

end CycleAnalysis

/-! ### 5. Explicit Tour Construction, Bijection, and `hamiltonianCycleSum_hcMatrix` -/

section TourConstruction

variable (G : GatedDAG K n m k)

/-- Whether edge `p` is traversed by `G.chainNodes S`. -/
private def isUsedEdge (S : Finset (Fin k)) (p : Fin (k + 2) × Fin (k + 2)) : Bool :=
  decide (p ∈ (G.chainNodes S).zip (G.chainNodes S).tail)

/-- Vertex segment emitted for a single DAG edge `(u, v)` along `chainNodes S`. -/
private def dagEdgeBody (u v : Fin (k + 2)) : List (HCVertex k m (segCount G)) :=
  (match G.edge u v with
   | some (_, some r) =>
     match findGatedIdx G r (u, v) with
     | some l => [.varSw r l 0, .varSw r l 1, .varSw r l 2]
     | none => []
   | _ => []) ++
  (if h0 : v.val = 0 then []
   else if h1 : v.val ≤ k then [.dagIn ⟨v.val - 1, by omega⟩, .dagOut ⟨v.val - 1, by omega⟩]
   else [.snk])

/-- DAG portion of the Hamiltonian tour (`src` through `snk`). -/
private def dagTour (S : Finset (Fin k)) : List (HCVertex k m (segCount G)) :=
  .src :: (((G.chainNodes S).zip (G.chainNodes S).tail).flatMap fun p => dagEdgeBody G p.1 p.2)

/-- One segment of variable diamond `r` when `α r = true` (L→R). -/
private def varSegTrue (S : Finset (Fin k)) (r : Fin m) (l : Fin (segCount G r)) :
    List (HCVertex k m (segCount G)) :=
  (if isUsedEdge G S (gatedEdge G r l) then []
   else [.varSw r l 2, .varSw r l 1, .varSw r l 0]) ++
  [.varSpine r ⟨l.val + 1, by have := l.isLt; omega⟩]

/-- One segment of variable diamond `r` when `α r = false` (R→L). -/
private def varSegFalse (r : Fin m) (l : Fin (segCount G r)) :
    List (HCVertex k m (segCount G)) :=
  [.varSw r l 2, .varSw r l 1, .varSw r l 0,
   .varSpine r ⟨l.val, by have := l.isLt; omega⟩]

/-- Tour block through variable diamond `r`. -/
private def varBlock (α : Fin m → Bool) (S : Finset (Fin k)) (r : Fin m) :
    List (HCVertex k m (segCount G)) :=
  .varTop r ::
  if segCount G r = 0 then
    if α r then [.varSpine r 0, .varSpine r (spineLast r)]
    else [.varSpine r (spineLast r), .varSpine r 0]
  else if α r then
    .varSpine r 0 :: ((List.finRange (segCount G r)).flatMap (varSegTrue G S r))
  else
    .varSpine r (spineLast r) ::
      (((List.finRange (segCount G r)).reverse).flatMap (varSegFalse G r))

/-- Variable-diamond portion of the Hamiltonian tour. -/
private def varTour (α : Fin m → Bool) (S : Finset (Fin k)) :
    List (HCVertex k m (segCount G)) :=
  (List.finRange m).flatMap (varBlock G α S)

/-- Tour block through internal-vertex equality coupler `i`. -/
private def masterBlock (S : Finset (Fin k)) (i : Fin k) :
    List (HCVertex k m (segCount G)) :=
  if i ∈ S then
    [.master i, .eqSw1 i 2, .eqSw1 i 1, .eqSw1 i 0, .eqSw2 i 2, .eqSw2 i 1, .eqSw2 i 0]
  else
    [.master i, .eqSw1 i 0, .eqSw1 i 1, .eqSw1 i 2, .dagIn i, .dagOut i,
     .eqSw2 i 0, .eqSw2 i 1, .eqSw2 i 2]

/-- Master-chain portion of the Hamiltonian tour. -/
private def masterTour (S : Finset (Fin k)) : List (HCVertex k m (segCount G)) :=
  (List.finRange k).flatMap (masterBlock G S)

/-- Full Hamiltonian tour list corresponding to `(α, S)`. -/
private def tourList (α : Fin m → Bool) (S : Finset (Fin k)) :
    List (HCVertex k m (segCount G)) :=
  dagTour G S ++ varTour G α S ++ masterTour G S

private theorem tourList_ne_nil (α : Fin m → Bool) (S : Finset (Fin k)) :
    tourList G α S ≠ [] := by
  dsimp only [tourList, dagTour]
  simp only [List.cons_append, ne_eq, reduceCtorEq, not_false_eq_true]

private theorem nodup_of_complete_length {V : Type*} [Fintype V]
    (L : List V) (hmem : ∀ x : V, x ∈ L) (hlen : L.length = Fintype.card V) :
    L.Nodup := by
  classical
  have huniv : L.toFinset = Finset.univ := Finset.eq_univ_iff_forall.2 fun x =>
    List.mem_toFinset.2 (hmem x)
  have hdedup_len : L.dedup.length = L.length := by
    rw [← List.card_toFinset, huniv, Finset.card_univ, hlen]
  have heq : L.dedup = L := (List.dedup_sublist L).eq_of_length hdedup_len
  rw [← heq]
  exact List.nodup_dedup L

private theorem finRange_eq_cons_of_pos (N : ℕ) (hN : 0 < N) :
    List.finRange N = ⟨0, hN⟩ :: (List.finRange N).tail := by
  cases N with
  | zero => omega
  | succ m' => rw [List.finRange_succ]; rfl

/-- Every vertex of `HCVertex` occurs in `tourList G α S` whenever `G.IsActivePath α S`. -/
private theorem mem_tourList (α : Fin m → Bool) (S : Finset (Fin k))
    (hact : G.IsActivePath α S) (x : HCVertex k m (segCount G)) :
    x ∈ tourList G α S := by
  dsimp only [tourList]
  have hchain_pairs : ∀ p ∈ (G.chainNodes S).zip (G.chainNodes S).tail,
      G.IsActiveEdge α p.1 p.2 := fun p hp => by
    obtain ⟨t, ht, h1, h2⟩ := (mem_zip_tail_iff (G.chainNodes S) p).1 hp
    rw [← h1, ← h2]
    exact List.isChain_iff_getElem.1 hact t ht
  have hdag_io (i : Fin k) :
      HCVertex.dagIn i ∈ tourList G α S ∧ HCVertex.dagOut i ∈ tourList G α S := by
    dsimp only [tourList]
    by_cases hi : i ∈ S
    · have hmemL : G.internal i ∈ G.chainNodes S :=
        (mem_chainNodes_iff G S _).2 (Or.inr (Or.inl ⟨i, hi, rfl⟩))
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hmemL
      have hpos : 0 < idx := by
        by_contra h0
        have hi0 : idx = 0 := by omega
        subst hi0
        rw [chainNodes_getElem_zero G S] at hget
        have := congrArg Fin.val hget; change 0 = i.val + 1 at this; omega
      have hbody : ∀ v ∈ ([.dagIn i, .dagOut i] : List (HCVertex k m (segCount G))),
          v ∈ dagTour G S ++ varTour G α S ++ masterTour G S := fun v hv => by
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ ?_))
        refine List.mem_flatMap.2 ⟨((G.chainNodes S)[idx - 1], G.internal i),
          (mem_zip_tail_iff _ _).2 ⟨idx - 1, by omega, rfl,
            by simpa only [Nat.sub_add_cancel hpos] using hget⟩, ?_⟩
        dsimp only [dagEdgeBody]
        refine List.mem_append_right _ ?_
        rw [dite_eq_right (by dsimp only [internal]; omega),
          dite_eq_left (by dsimp only [internal]; omega)]
        have hi_eq : (⟨(G.internal i).val - 1, by dsimp only [internal]; omega⟩ : Fin k) = i :=
          Fin.ext (by dsimp only [internal]; omega)
        rwa [hi_eq]
      exact ⟨hbody _ List.mem_cons_self, hbody _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    · refine ⟨List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩),
        List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩)⟩ <;>
      · dsimp only [masterBlock]; rw [ite_eq_right hi]
        simp only [List.mem_cons, true_or, or_true]
  cases x with
  | src =>
    exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  | snk =>
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ ?_))
    have hlen := chainNodes_length_ge_two G S
    let t := (G.chainNodes S).length - 2
    have ht : t + 1 < (G.chainNodes S).length := by omega
    have hv : (G.chainNodes S)[t + 1] = G.snk := by
      simpa only [show t + 1 = (G.chainNodes S).length - 1 from by omega] using
        chainNodes_getElem_last G S
    refine List.mem_flatMap.2 ⟨((G.chainNodes S)[t], G.snk),
      (mem_zip_tail_iff _ _).2 ⟨t, ht, rfl, hv⟩, ?_⟩
    dsimp only [dagEdgeBody]
    refine List.mem_append_right _ ?_
    rw [dite_eq_right (by change (k + 1 : ℕ) ≠ 0; omega),
      dite_eq_right (by change ¬ k + 1 ≤ k; omega)]
    exact List.mem_singleton_self _
  | dagIn i => exact (hdag_io i).1
  | dagOut i => exact (hdag_io i).2
  | master i =>
    refine List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩)
    dsimp only [masterBlock]; split_ifs <;> exact List.mem_cons_self
  | eqSw1 i p =>
    refine List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩)
    dsimp only [masterBlock]
    split_ifs <;> fin_cases p <;> simp
  | eqSw2 i p =>
    refine List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩)
    dsimp only [masterBlock]
    split_ifs <;> fin_cases p <;> simp
  | varTop r =>
    refine List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨r, List.mem_finRange r, List.mem_cons_self⟩))
  | varSpine r j =>
    refine List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨r, List.mem_finRange r, List.mem_cons_of_mem _ ?_⟩))
    by_cases h0 : segCount G r = 0
    · rw [ite_eq_left h0]
      by_cases hj0 : j.val = 0
      · have hj' : j = 0 := Fin.ext hj0
        rw [hj']; cases α r <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons,
          true_or, or_true]
      · have hj' : j = spineLast r := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
        rw [hj']; cases α r <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons,
          true_or, or_true]
    · rw [ite_eq_right h0]
      cases hα : α r with
      | true =>
        rw [ite_eq_left rfl]
        by_cases hj0 : j.val = 0
        · have hj' : j = 0 := Fin.ext hj0
          rw [hj']; exact List.mem_cons_self
        · refine List.mem_cons_of_mem _ (List.mem_flatMap.2
            ⟨⟨j.val - 1, by have := j.isLt; omega⟩, List.mem_finRange _, ?_⟩)
          dsimp only [varSegTrue]
          refine List.mem_append_right _ ?_
          have hj' : (⟨j.val - 1 + 1, by have := j.isLt; omega⟩ :
              Fin (max 1 (segCount G r) + 1)) = j := Fin.ext (by dsimp only; omega)
          rw [hj']; exact List.mem_singleton_self _
      | false =>
        rw [ite_eq_right (by decide)]
        by_cases hjlast : j.val = segCount G r
        · have hj' : j = spineLast r := Fin.ext (by simp only [Fin.val_last]; omega)
          rw [hj']; exact List.mem_cons_self
        · refine List.mem_cons_of_mem _ (List.mem_flatMap.2
            ⟨⟨j.val, by have := j.isLt; omega⟩, List.mem_reverse.2 (List.mem_finRange _), ?_⟩)
          dsimp only [varSegFalse]
          have hj' : (⟨j.val, by have := j.isLt; omega⟩ : Fin (max 1 (segCount G r) + 1)) = j :=
            Fin.ext rfl
          rw [hj']; simp only [List.mem_cons, true_or, or_true]
  | varSw r l p =>
    by_cases hused : isUsedEdge G S (gatedEdge G r l) = true
    · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ ?_))
      have hmem_zip : gatedEdge G r l ∈ (G.chainNodes S).zip (G.chainNodes S).tail :=
        of_decide_eq_true hused
      refine List.mem_flatMap.2 ⟨gatedEdge G r l, hmem_zip, List.mem_append_left _ ?_⟩
      obtain ⟨wt, he⟩ := gatedEdge_spec G r l
      obtain ⟨l', hf, hl'⟩ := findGatedIdx_eq_some G r
        (p := ((gatedEdge G r l).1, (gatedEdge G r l).2)) (gatedEdge_mem G r l)
      have hll : l' = l := gatedEdge_inj_same G r hl'
      subst hll
      rw [he]
      dsimp only
      rw [hf]
      fin_cases p <;> simp
    · refine List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.2 ⟨r, List.mem_finRange r, List.mem_cons_of_mem _ ?_⟩))
      have hne0 : segCount G r ≠ 0 := by have := l.isLt; omega
      rw [ite_eq_right hne0]
      cases hα : α r with
      | true =>
        rw [ite_eq_left rfl]
        refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨l, List.mem_finRange l, ?_⟩)
        dsimp only [varSegTrue]
        rw [ite_eq_right hused]
        refine List.mem_append_left _ ?_
        fin_cases p <;> simp
      | false =>
        rw [ite_eq_right (by decide)]
        refine List.mem_cons_of_mem _ (List.mem_flatMap.2
          ⟨l, List.mem_reverse.2 (List.mem_finRange l), ?_⟩)
        dsimp only [varSegFalse]
        fin_cases p <;> simp

/-- Exact length identity: `(tourList G α S).length = Fintype.card (HCVertex k m (segCount G))`
whenever `G.IsActivePath α S`. -/
private theorem tourList_length (α : Fin m → Bool) (S : Finset (Fin k))
    (hact : G.IsActivePath α S) :
    (tourList G α S).length = Fintype.card (HCVertex k m (segCount G)) := by
  let pairs := (G.chainNodes S).zip (G.chainNodes S).tail
  have hnd_pairs : pairs.Nodup := by
    have hpw := pairwise_lt_chainNodes G S
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    have ha : a.val < (G.chainNodes S).length - 1 := by
      have := a.isLt
      simp only [pairs, List.length_zip, List.length_tail] at this; omega
    have hb : b.val < (G.chainNodes S).length - 1 := by
      have := b.isLt
      simp only [pairs, List.length_zip, List.length_tail] at this; omega
    have hget : ∀ (t : Fin pairs.length),
        (pairs[t.val]).1 = (G.chainNodes S)[t.val]'(by
          have := t.isLt; simp only [pairs, List.length_zip, List.length_tail] at this; omega) :=
      fun t => by simp only [pairs, List.getElem_zip]
    have heq1 : (G.chainNodes S)[a.val]'(by omega) = (G.chainNodes S)[b.val]'(by omega) :=
      (hget a).symm.trans ((congrArg Prod.fst hab).trans (hget b))
    exact Fin.ext ((List.Nodup.getElem_inj_iff (hpw.imp ne_of_lt)).1 heq1)
  let gUsed := (pairs.filter fun p => ((G.edge p.1 p.2).bind Prod.snd).isSome).length
  have hlen_dag : (dagTour G S).length = 2 + 2 * S.card + 3 * gUsed := by
    dsimp only [dagTour]
    rw [List.length_cons, List.length_flatMap]
    have hbody : ∀ p ∈ pairs,
        (dagEdgeBody G p.1 p.2).length =
          (if ((G.edge p.1 p.2).bind Prod.snd).isSome then 3 else 0) +
          (if p.2.val = 0 then 0 else if p.2.val ≤ k then 2 else 1) := by
      intro p _
      dsimp only [dagEdgeBody]
      rw [List.length_append]
      congr 1
      · cases he : G.edge p.1 p.2 with
        | none => rfl
        | some q =>
          rcases q with ⟨wt, g⟩
          cases g with
          | none => rfl
          | some r =>
            obtain ⟨l, hf, _⟩ :=
              findGatedIdx_eq_some G r (p := (p.1, p.2))
                ((mem_gatedList_iff G r (p.1, p.2)).2 ⟨wt, he⟩)
            dsimp only
            rw [hf]; rfl
      · split_ifs <;> rfl
    rw [List.map_congr_left hbody, List.sum_map_add]
    have hsum_g :
        (pairs.map fun p => if ((G.edge p.1 p.2).bind Prod.snd).isSome then 3 else 0).sum =
        3 * gUsed := by
      dsimp only [gUsed]
      clear hbody hnd_pairs hact
      induction pairs with
      | nil => simp only [List.map_nil, List.sum_nil, List.filter_nil, List.length_nil, mul_zero]
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        by_cases h : ((G.edge a.1 a.2).bind Prod.snd).isSome = true
        · rw [h]; simp only [↓reduceIte, List.length_cons]; omega
        · have hf : ((G.edge a.1 a.2).bind Prod.snd).isSome = false := Bool.eq_false_iff.2 h
          rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    have hsum_v : (pairs.map fun p => if p.2.val = 0 then 0 else if p.2.val ≤ k then 2 else 1).sum =
        2 * S.card + 1 := by
      have htail : pairs.map Prod.snd = (G.chainNodes S).tail := by
        dsimp only [pairs]
        have hlen := chainNodes_length_ge_two G S
        cases hL : G.chainNodes S with
        | nil => rw [hL] at hlen; simp only [List.length_nil] at hlen; omega
        | cons a tl =>
          simp only [List.tail_cons]
          exact List.map_snd_zip (by simp only [List.length_cons]; omega)
      rw [show (pairs.map fun p => if p.2.val = 0 then 0 else if p.2.val ≤ k then 2 else 1) =
          (pairs.map Prod.snd).map (fun v => if v.val = 0 then 0 else if v.val ≤ k then 2 else 1)
          from by rw [List.map_map]; rfl, htail]
      dsimp only [chainNodes]
      rw [List.cons_append, List.tail_cons, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton]
      have hsnk : (if G.snk.val = 0 then 0 else if G.snk.val ≤ k then 2 else 1) = 1 := by
        rw [ite_eq_right (by dsimp only [snk, Fin.last]; omega),
          ite_eq_right (by dsimp only [snk, Fin.last]; omega)]
      rw [hsnk, List.map_map]
      have hmid : (((List.finRange k).filter fun i => decide (i ∈ S)).map
          ((fun v : Fin (k + 2) => if v.val = 0 then 0 else if v.val ≤ k then 2 else 1) ∘
            G.internal)).sum = 2 * S.card := by
        have hconst : ∀ i ∈ (List.finRange k).filter fun i => decide (i ∈ S),
            ((fun v : Fin (k + 2) => if v.val = 0 then 0 else if v.val ≤ k then 2 else 1) ∘
              G.internal) i = 2 := fun i _ => by
          change (if (G.internal i).val = 0 then 0 else if (G.internal i).val ≤ k then 2 else 1) = 2
          rw [ite_eq_right (by dsimp only [internal]; omega),
            ite_eq_left (by dsimp only [internal]; omega)]
        rw [List.map_congr_left hconst, List.map_const', List.sum_replicate, smul_eq_mul]
        have hflt_len : ((List.finRange k).filter fun i => decide (i ∈ S)).length = S.card := by
          have hnd_flt : ((List.finRange k).filter fun i => decide (i ∈ S)).Nodup :=
            (List.nodup_finRange k).filter _
          rw [← List.toFinset_card_of_nodup hnd_flt]
          refine congrArg Finset.card (Finset.ext fun i => ?_)
          simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
            decide_eq_true_eq]
        rw [hflt_len, mul_comm]
      rw [hmid]
    rw [hsum_g, hsum_v]; omega
  have hlen_master : (masterTour G S).length + 2 * S.card = 9 * k := by
    dsimp only [masterTour]
    rw [List.length_flatMap]
    have hmb : ∀ i ∈ List.finRange k,
        (masterBlock G S i).length = if i ∈ S then 7 else 9 := fun i _ => by
      dsimp only [masterBlock]; split_ifs <;> rfl
    have htoFin_k : (List.finRange k).toFinset = Finset.univ :=
      Finset.eq_univ_iff_forall.2 fun i => List.mem_toFinset.2 (List.mem_finRange i)
    rw [List.map_congr_left hmb, ← List.sum_toFinset _ (List.nodup_finRange k), htoFin_k]
    have hadd : (∑ i : Fin k, (if i ∈ S then 7 else 9)) +
        ∑ i : Fin k, (if i ∈ S then 2 else 0) = ∑ _i : Fin k, 9 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl
    have h2S : ∑ i : Fin k, (if i ∈ S then 2 else 0) = 2 * S.card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    have h9k : ∑ _i : Fin k, 9 = 9 * k := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    omega
  have hlen_var : (varTour G α S).length + 3 * gUsed =
      m + (∑ r : Fin m, (max 1 (segCount G r) + 1)) + ∑ r : Fin m, segCount G r * 3 := by
    let gUsedR (r : Fin m) : ℕ :=
      ((List.finRange (segCount G r)).filter fun l => isUsedEdge G S (gatedEdge G r l)).length
    have hblock : ∀ r : Fin m,
        (varBlock G α S r).length + 3 * gUsedR r =
          1 + (max 1 (segCount G r) + 1) + segCount G r * 3 := by
      intro r
      dsimp only [varBlock, gUsedR]
      by_cases h0 : segCount G r = 0
      · rw [ite_eq_left h0]
        have hlen0 : ((List.finRange (segCount G r)).filter
            fun l => isUsedEdge G S (gatedEdge G r l)).length = 0 := by
          have := List.length_filter_le (fun l => isUsedEdge G S (gatedEdge G r l))
            (List.finRange (segCount G r))
          rw [List.length_finRange] at this; omega
        rw [hlen0]
        cases α r <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons,
          List.length_nil] <;> omega
      · rw [ite_eq_right h0]
        cases hα : α r with
        | true =>
          rw [ite_eq_left rfl, List.length_cons, List.length_cons, List.length_flatMap]
          have hseg : ∀ l ∈ List.finRange (segCount G r),
              (varSegTrue G S r l).length = if isUsedEdge G S (gatedEdge G r l) then 1 else 4 := by
            intro l _; dsimp only [varSegTrue]; split_ifs <;> rfl
          rw [List.map_congr_left hseg]
          have hsum_seg : ∀ L : List (Fin (segCount G r)),
              (L.map fun l => if isUsedEdge G S (gatedEdge G r l) then 1 else 4).sum +
                3 * (L.filter fun l => isUsedEdge G S (gatedEdge G r l)).length = 4 * L.length := by
            intro L
            induction L with
            | nil => simp only [List.map_nil, List.sum_nil, List.filter_nil, List.length_nil]
            | cons a tl ih =>
              simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons]
              by_cases hu : isUsedEdge G S (gatedEdge G r a) = true
              · rw [hu]; simp only [↓reduceIte, List.length_cons]; omega
              · have hf : isUsedEdge G S (gatedEdge G r a) = false := Bool.eq_false_iff.2 hu
                rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
          have h1 := hsum_seg (List.finRange (segCount G r))
          rw [List.length_finRange] at h1
          omega
        | false =>
          rw [ite_eq_right (by decide), List.length_cons, List.length_cons, List.length_flatMap]
          have hseg : ∀ l ∈ (List.finRange (segCount G r)).reverse,
              (varSegFalse G r l).length = 4 := fun _ _ => rfl
          rw [List.map_congr_left hseg, List.map_const', List.sum_replicate, smul_eq_mul,
            List.length_reverse, List.length_finRange]
          have hnone_used : ((List.finRange (segCount G r)).filter
              fun l => isUsedEdge G S (gatedEdge G r l)).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro l _ hused
            have hmem_zip : gatedEdge G r l ∈ pairs := of_decide_eq_true hused
            obtain ⟨t, ht, h1, h2⟩ := (mem_zip_tail_iff (G.chainNodes S) _).1 hmem_zip
            obtain ⟨wt, g, hedge, hact_e⟩ := List.isChain_iff_getElem.1 hact t ht
            obtain ⟨wt', he'⟩ := gatedEdge_spec G r l
            rw [← h1, ← h2, hedge] at he'
            have hg : g = some r := (Prod.mk.inj (Option.some.inj he')).2
            have htrue := hact_e r hg
            rw [hα] at htrue; cases htrue
          rw [hnone_used]; omega
    have hsum_gUsedR : ∑ r : Fin m, gUsedR r = gUsed := by
      let grFin (r : Fin m) : Finset (Fin (k + 2) × Fin (k + 2)) :=
        (Finset.univ.filter fun l : Fin (segCount G r) => isUsedEdge G S (gatedEdge G r l)).image
          (gatedEdge G r)
      have hcard_r : ∀ r : Fin m, gUsedR r = (grFin r).card := fun r => by
        dsimp only [gUsedR, grFin]
        rw [Finset.card_image_of_injective _ (fun _ _ h => gatedEdge_inj_same G r h)]
        have hnd_flt : ((List.finRange (segCount G r)).filter
            fun l => isUsedEdge G S (gatedEdge G r l)).Nodup :=
          (List.nodup_finRange _).filter _
        rw [← List.toFinset_card_of_nodup hnd_flt]
        refine congrArg Finset.card (Finset.ext fun l => ?_)
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
          Finset.mem_filter, Finset.mem_univ]
      simp_rw [hcard_r]
      rw [← Finset.card_biUnion]
      · dsimp only [gUsed]
        rw [← List.toFinset_card_of_nodup (hnd_pairs.filter _)]
        refine congrArg Finset.card (Finset.ext fun p => ?_)
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, grFin, Finset.mem_image,
          Finset.mem_filter, List.mem_toFinset, List.mem_filter, isUsedEdge, decide_eq_true_eq]
        constructor
        · rintro ⟨r, l, hp_in, rfl⟩
          obtain ⟨wt, he⟩ := gatedEdge_spec G r l
          exact ⟨hp_in, by rw [he]; rfl⟩
        · rintro ⟨hp_in, hsome⟩
          cases he : G.edge p.1 p.2 with
          | none => rw [he] at hsome; cases hsome
          | some q =>
            rcases q with ⟨wt, g⟩
            cases g with
            | none => rw [he] at hsome; cases hsome
            | some r =>
              obtain ⟨l, _, hl⟩ := findGatedIdx_eq_some G r ((mem_gatedList_iff G r p).2 ⟨wt, he⟩)
              exact ⟨r, l, hl.symm ▸ hp_in, hl⟩
      · intro r₁ _ r₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [grFin, Finset.mem_image] at hp1 hp2
        obtain ⟨l₁, _, rfl⟩ := hp1
        obtain ⟨l₂, _, heq⟩ := hp2
        exact hne (gatedEdge_gate_eq G heq.symm)
    dsimp only [varTour]
    have htoFin_m : (List.finRange m).toFinset = Finset.univ :=
      Finset.eq_univ_iff_forall.2 fun r => List.mem_toFinset.2 (List.mem_finRange r)
    rw [List.length_flatMap, ← List.sum_toFinset _ (List.nodup_finRange m), htoFin_m,
      ← hsum_gUsedR, Finset.mul_sum, ← Finset.sum_add_distrib]
    simp_rw [hblock, Finset.sum_add_distrib]
    have hm : ∑ _r : Fin m, 1 = m := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    rw [hm]
  dsimp only [tourList]
  rw [List.length_append, List.length_append, card_hcVertex]
  omega

private theorem tourList_nodup (α : Fin m → Bool) (S : Finset (Fin k))
    (hact : G.IsActivePath α S) : (tourList G α S).Nodup :=
  nodup_of_complete_length (tourList G α S) (mem_tourList G α S hact) (tourList_length G α S hact)

/-! #### 5b. Chain Validity, Weight Product, and Exact Bijection -/

private theorem isChain_append_mid {V : Type*} {R : V → V → Prop}
    (l₁ : List V) (mid : V) (l₂ : List V)
    (h1 : List.IsChain R (l₁ ++ [mid])) (h2 : List.IsChain R (mid :: l₂)) :
    List.IsChain R (l₁ ++ mid :: l₂) := by
  induction l₁ with
  | nil => exact h2
  | cons a rest ih =>
    cases rest with
    | nil =>
      rw [List.singleton_append, List.isChain_cons_cons] at h1 ⊢
      exact ⟨h1.1, h2⟩
    | cons b rest' =>
      simp only [List.cons_append, List.isChain_cons_cons] at h1 ⊢
      exact ⟨h1.1, ih h1.2⟩

private theorem listEdgeProd_eq_one_of_isChain {V R : Type*} [CommSemiring R] {w : V → V → R} :
    ∀ {L : List V}, List.IsChain (fun a b => w a b = 1) L → listEdgeProd w L = 1
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, hc => by
    rw [List.isChain_cons_cons] at hc
    dsimp only [listEdgeProd]
    rw [hc.1, one_mul]
    exact listEdgeProd_eq_one_of_isChain hc.2

private theorem cycleOfList_apply_of_pair {V : Type*} (L : List V) (hnd : L.Nodup)
    (hmem : ∀ x : V, x ∈ L) {pre suf : List V} {a b : V} (hL : L = pre ++ a :: b :: suf) :
    cycleOfList L hnd hmem a = b := by
  have hi : pre.length < L.length := by
    rw [hL, List.length_append, List.length_cons, List.length_cons]; omega
  have hi1 : pre.length + 1 < L.length := by
    rw [hL, List.length_append, List.length_cons, List.length_cons]; omega
  have ha : L[pre.length] = a := by
    simp only [hL, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
  have hb : L[pre.length + 1] = b := by
    have hsub : pre.length + 1 - pre.length = 1 := by omega
    simp only [hL, List.getElem_append_right (Nat.le_succ _), hsub,
      List.getElem_cons_succ, List.getElem_cons_zero]
  rw [← ha, cycleOfList_apply_getElem L hnd hmem ⟨pre.length, hi⟩]
  simpa only [val_finRotate_of_lt ⟨pre.length, hi⟩ hi1] using hb

private theorem isChain_finRange_flatMap {V : Type*} {R : V → V → Prop} :
    ∀ (N : ℕ) (block : Fin N → List V) (headV : Fin N → V) (endV : V),
      (∀ i : Fin N, ∃ rest, block i = headV i :: rest) →
      (∀ i : Fin N, List.IsChain R
        (block i ++ [if h : i.val + 1 < N then headV ⟨i.val + 1, h⟩ else endV])) →
      List.IsChain R ((List.finRange N).flatMap block ++ [endV])
  | 0, _, _, endV, _, _ => List.isChain_singleton endV
  | N + 1, block, headV, endV, hhd, hch => by
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.append_assoc]
    cases N with
    | zero =>
      have h0 := hch 0
      rw [dite_eq_right (by simp)] at h0
      simpa only [List.finRange_zero, List.flatMap_nil, List.nil_append] using h0
    | succ m' =>
      have hrec := isChain_finRange_flatMap (m' + 1) (fun j => block j.succ)
        (fun j => headV j.succ) endV
        (fun j => hhd j.succ) (fun j => by
          have hj := hch j.succ
          by_cases hlt : j.val + 1 < m' + 1
          · have hlt' : j.succ.val + 1 < m' + 1 + 1 := by simp only [Fin.val_succ]; omega
            rw [dite_eq_left hlt'] at hj; rw [dite_eq_left hlt]; exact hj
          · have hlt' : ¬ j.succ.val + 1 < m' + 1 + 1 := by simp only [Fin.val_succ]; omega
            rw [dite_eq_right hlt'] at hj; rw [dite_eq_right hlt]; exact hj)
      obtain ⟨rest1, h1⟩ := hhd ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m')⟩
      have htail_hd : ∃ tl,
          (List.finRange (m' + 1)).flatMap (fun a => block a.succ) ++ [endV] =
            headV ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m')⟩ :: tl := by
        rw [List.finRange_succ, List.flatMap_cons, List.append_assoc,
          show Fin.succ (0 : Fin (m' + 1)) = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m')⟩
            from rfl, h1, List.cons_append]
        exact ⟨_, rfl⟩
      obtain ⟨tl, htl⟩ := htail_hd
      rw [htl] at hrec ⊢
      have h0 := hch 0
      have h01 : (0 : Fin (m' + 1 + 1)).val + 1 < m' + 1 + 1 := by
        simp only [Fin.val_zero]; omega
      rw [dite_eq_left h01] at h0
      exact isChain_append_mid (block 0) _ tl h0 hrec

section ChainAndWeight

variable [CommSemiring K]

/-- Every edge of `masterBlock G S i ++ [nextMaster i]` has label `some (.inr 1)`. -/
private theorem isChain_masterBlock (S : Finset (Fin k)) (i : Fin k) :
    List.IsChain (fun a b => hcEdgeLabel G a b = some (.inr 1))
      (masterBlock G S i ++ [nextMaster i]) := by
  dsimp only [masterBlock]
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi]
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
      and_true, hcEdgeLabel, true_or, or_true, ↓reduceIte]
  · rw [ite_eq_right hi]
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
      and_true, hcEdgeLabel, true_or, or_true, ↓reduceIte]

/-- Every edge of `masterTour G S ++ [.src]` has label `some (.inr 1)`. -/
private theorem isChain_masterTour (S : Finset (Fin k)) :
    List.IsChain (fun a b => hcEdgeLabel G a b = some (.inr 1))
      (masterTour G S ++ [.src]) :=
  isChain_finRange_flatMap k (masterBlock G S) HCVertex.master .src
    (fun i => by dsimp only [masterBlock]; split_ifs <;> exact ⟨_, rfl⟩)
    (isChain_masterBlock G S)

omit [CommSemiring K] in
private theorem masterTour_cons (S : Finset (Fin k)) :
    ∃ rest, masterTour G S = .master ⟨0, G.pos⟩ :: rest := by
  dsimp only [masterTour]
  rw [finRange_eq_cons_of_pos k G.pos, List.flatMap_cons]
  dsimp only [masterBlock]; split_ifs <;> exact ⟨_, rfl⟩

/-- Every edge of `varBlock G α S r ++ [varBot G.pos r]` has label `some (.inr 1)`. -/
private theorem isChain_varBlock (α : Fin m → Bool) (S : Finset (Fin k)) (r : Fin m) :
    List.IsChain (fun a b => hcEdgeLabel G a b = some (.inr 1))
      (varBlock G α S r ++ [varBot G.pos r]) := by
  dsimp only [varBlock]
  rw [List.cons_append]
  have htop_step : ∀ y, (y = .varSpine r 0 ∨ y = .varSpine r (spineLast r)) →
      hcEdgeLabel G (.varTop r) y = some (.inr 1) := fun y hy => by
    dsimp only [hcEdgeLabel]; rw [ite_eq_left hy]
  have hbot_step : ∀ j : Fin (max 1 (segCount G r) + 1), (j = 0 ∨ j = spineLast r) →
      hcEdgeLabel G (.varSpine r j) (varBot G.pos r) = some (.inr 1) := fun j hj => by
    dsimp only [hcEdgeLabel]; rw [ite_eq_left ⟨rfl, hj⟩]
  by_cases h0 : segCount G r = 0
  · rw [ite_eq_left h0]
    cases α r
    · rw [ite_eq_right (by decide)]
      simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
        and_true]
      refine ⟨htop_step _ (Or.inr rfl), ?_, hbot_step _ (Or.inl rfl)⟩
      dsimp only [hcEdgeLabel]
      rw [ite_eq_right (fun h => varBot_ne_varSpine G r r 0 h.1.symm), ite_eq_left h0]
      exact ite_eq_left (Or.inr ⟨rfl, rfl⟩)
    · rw [ite_eq_left rfl]
      simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
        and_true]
      refine ⟨htop_step _ (Or.inl rfl), ?_, hbot_step _ (Or.inr rfl)⟩
      dsimp only [hcEdgeLabel]
      rw [ite_eq_right (fun h => varBot_ne_varSpine G r r (spineLast r) h.1.symm), ite_eq_left h0]
      exact ite_eq_left (Or.inl ⟨rfl, rfl⟩)
  · rw [ite_eq_right h0]
    have hpos : 0 < segCount G r := Nat.pos_of_ne_zero h0
    cases hα : α r with
    | true =>
      rw [ite_eq_left rfl, List.cons_append, List.isChain_cons_cons]
      refine ⟨htop_step _ (Or.inl rfl), ?_⟩
      have hsuf : ∀ (d : ℕ) (hd : d ≤ segCount G r),
          List.IsChain (fun a b => hcEdgeLabel G a b = some (.inr 1))
            (.varSpine r ⟨segCount G r - d, by omega⟩ ::
              (((List.finRange (segCount G r)).drop (segCount G r - d)).flatMap
                (varSegTrue G S r) ++ [varBot G.pos r])) := by
        intro d
        induction d with
        | zero =>
          intro _
          have hdrop : (List.finRange (segCount G r)).drop (segCount G r - 0) = [] := by
            rw [Nat.sub_zero, List.drop_eq_nil_iff, List.length_finRange]
          rw [hdrop, List.flatMap_nil, List.nil_append, List.isChain_cons_cons]
          have hlast : (⟨segCount G r - 0, by omega⟩ : Fin (max 1 (segCount G r) + 1)) =
              spineLast r := Fin.ext (by simp only [Fin.val_last]; omega)
          exact ⟨hbot_step _ (Or.inr hlast), List.isChain_singleton _⟩
        | succ d ih =>
          intro hd
          let l : Fin (segCount G r) := ⟨segCount G r - (d + 1), by omega⟩
          have hdrop : (List.finRange (segCount G r)).drop (segCount G r - (d + 1)) =
              l :: (List.finRange (segCount G r)).drop (segCount G r - d) := by
            refine List.ext_getElem
              (by simp only [List.length_drop, List.length_finRange, List.length_cons]; omega)
              fun t ht _ => ?_
            cases t with
            | zero =>
              simp only [List.getElem_drop, List.getElem_finRange, List.getElem_cons_zero, l]
              exact Fin.ext (by simp only [Fin.val_cast]; omega)
            | succ t' =>
              simp only [List.getElem_drop, List.getElem_finRange, List.getElem_cons_succ]
              exact Fin.ext (by simp only [Fin.val_cast]; omega)
          rw [hdrop, List.flatMap_cons, List.append_assoc]
          have hih := ih (by omega)
          have hsp_eq : (⟨l.val + 1, by have := l.isLt; omega⟩ :
              Fin (max 1 (segCount G r) + 1)) = ⟨segCount G r - d, by omega⟩ :=
            Fin.ext (by dsimp only [l]; omega)
          dsimp only [varSegTrue]
          rw [hsp_eq, List.append_assoc, List.singleton_append]
          by_cases hu : isUsedEdge G S (gatedEdge G r l) = true
          · rw [ite_eq_left hu, List.nil_append, List.isChain_cons_cons]
            refine ⟨?_, hih⟩
            dsimp only [hcEdgeLabel]
            rw [ite_eq_right (fun h => varBot_ne_varSpine G r r _ h.1.symm), ite_eq_right h0]
            exact ite_eq_left ⟨rfl, by omega⟩
          · rw [ite_eq_right hu, List.cons_append, List.cons_append, List.cons_append,
              List.nil_append]
            simp only [List.isChain_cons_cons]
            refine ⟨?_, ?_, ?_, ?_, hih⟩
            · dsimp only [hcEdgeLabel]
              rw [ite_eq_right (fun h => varBot_ne_varSw G r r l 2 h.1.symm), ite_eq_right h0]
              exact ite_eq_left ⟨rfl, rfl, Or.inl rfl⟩
            · dsimp only [hcEdgeLabel]; exact ite_eq_left (Or.inl rfl)
            · dsimp only [hcEdgeLabel]; exact ite_eq_left (Or.inl rfl)
            · dsimp only [hcEdgeLabel]
              refine ite_eq_left (Or.inr (Or.inr (congrArg (HCVertex.varSpine r) hsp_eq.symm)))
      have hfull := hsuf (segCount G r) le_rfl
      have hzero : (⟨segCount G r - segCount G r, by omega⟩ :
          Fin (max 1 (segCount G r) + 1)) = 0 := Fin.ext (Nat.sub_self _)
      rw [hzero, Nat.sub_self, List.drop_zero] at hfull
      exact hfull
    | false =>
      rw [ite_eq_right (by decide), List.cons_append, List.isChain_cons_cons]
      refine ⟨htop_step _ (Or.inr rfl), ?_⟩
      have hpre : ∀ (t : ℕ) (ht : t ≤ segCount G r),
          List.IsChain (fun a b => hcEdgeLabel G a b = some (.inr 1))
            (.varSpine r ⟨t, by omega⟩ ::
              ((((List.finRange (segCount G r)).take t).reverse).flatMap (varSegFalse G r) ++
                [varBot G.pos r])) := by
        intro t
        induction t with
        | zero =>
          intro _
          simp only [List.take_zero, List.reverse_nil, List.flatMap_nil, List.nil_append,
            List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact hbot_step _ (Or.inl rfl)
        | succ t ih =>
          intro ht
          let l : Fin (segCount G r) := ⟨t, by omega⟩
          have htake : (List.finRange (segCount G r)).take (t + 1) =
              (List.finRange (segCount G r)).take t ++ [l] := by
            refine List.ext_getElem
              (by simp only [List.length_take, List.length_finRange, List.length_append,
                List.length_singleton]; omega)
              fun u hu _ => ?_
            have hu' : u < t + 1 := by
              simp only [List.length_take, List.length_finRange] at hu; omega
            by_cases hlt : u < t
            · rw [List.getElem_append_left
                  (by simp only [List.length_take, List.length_finRange]; omega),
                List.getElem_take, List.getElem_take]
            · have hue : u = t := by omega
              subst u
              rw [List.getElem_append_right
                  (by simp only [List.length_take, List.length_finRange]; omega),
                List.getElem_take, List.getElem_finRange]
              simp only [List.length_take, List.length_finRange,
                Nat.min_eq_left (by omega : t ≤ segCount G r), Nat.sub_self,
                List.getElem_singleton]
              exact Fin.ext rfl
          rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append,
            List.flatMap_cons, List.append_assoc]
          dsimp only [varSegFalse]
          simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
          refine ⟨?_, ?_, ?_, ?_, ih (by omega)⟩
          · dsimp only [hcEdgeLabel]
            rw [ite_eq_right (fun h => varBot_ne_varSw G r r l 2 h.1.symm), ite_eq_right h0]
            exact ite_eq_left ⟨rfl, rfl, Or.inr rfl⟩
          · dsimp only [hcEdgeLabel]; exact ite_eq_left (Or.inl rfl)
          · dsimp only [hcEdgeLabel]; exact ite_eq_left (Or.inl rfl)
          · dsimp only [hcEdgeLabel]; exact ite_eq_left (Or.inr (Or.inl rfl))
      have hfull := hpre (segCount G r) le_rfl
      have htake_all : (List.finRange (segCount G r)).take (segCount G r) =
          List.finRange (segCount G r) := by
        rw [List.take_of_length_le (by rw [List.length_finRange])]
      have hlast : (⟨segCount G r, by omega⟩ : Fin (max 1 (segCount G r) + 1)) =
          spineLast r := Fin.ext (by simp only [Fin.val_last]; omega)
      simpa only [htake_all, hlast] using hfull

/-- Every edge of `varTour G α S ++ [.master ⟨0, G.pos⟩]` has label `some (.inr 1)`. -/
private theorem isChain_varTour (α : Fin m → Bool) (S : Finset (Fin k)) :
    List.IsChain (fun a b => hcEdgeLabel G a b = some (.inr 1))
      (varTour G α S ++ [.master ⟨0, G.pos⟩]) :=
  isChain_finRange_flatMap m (varBlock G α S) HCVertex.varTop (.master ⟨0, G.pos⟩)
    (fun _ => ⟨_, rfl⟩)
    (isChain_varBlock G α S)

omit [CommSemiring K] in
private theorem varTour_append_master_cons (α : Fin m → Bool) (S : Finset (Fin k)) :
    ∃ rest, varTour G α S ++ masterTour G S = afterSnk G.pos :: rest := by
  by_cases hm : 0 < m
  · dsimp only [varTour]
    rw [finRange_eq_cons_of_pos m hm, List.flatMap_cons, List.append_assoc]
    have ha : afterSnk (sc := segCount G) G.pos = .varTop ⟨0, hm⟩ := by
      dsimp only [afterSnk]; rw [dite_eq_left hm]
    rw [ha]; exact ⟨_, rfl⟩
  · have hm0 : m = 0 := by omega
    have hnil : varTour G α S = [] := by
      dsimp only [varTour]
      have : List.finRange m = [] := by
        rw [List.eq_nil_iff_length_eq_zero, List.length_finRange, hm0]
      rw [this, List.flatMap_nil]
    rw [hnil, List.nil_append]
    have ha : afterSnk (sc := segCount G) G.pos = .master ⟨0, G.pos⟩ := by
      dsimp only [afterSnk]; rw [dite_eq_right hm]
    rw [ha]; exact masterTour_cons G S

/-- Chain validity and exact weight-product identity on the DAG tour segment. -/
private theorem dagTour_chain_and_prod (α : Fin m → Bool) (S : Finset (Fin k))
    (hact : G.IsActivePath α S) :
    List.IsChain (hcAllow G) (dagTour G S ++ [afterSnk G.pos]) ∧
    listEdgeProd (fun a b => hcMatrix G a b) (dagTour G S ++ [afterSnk G.pos]) =
      G.pathWeight α S := by
  have haux : ∀ (L : List (Fin (k + 2))) (hne : L ≠ []),
      L.Pairwise (· < ·) →
      List.IsChain (G.IsActiveEdge α) L →
      L.getLast hne = G.snk →
      let tour := dagSrcV (sc := segCount G) (L.head hne) ::
        (L.zip L.tail).flatMap (fun p => dagEdgeBody G p.1 p.2)
      List.IsChain (hcAllow G) (tour ++ [afterSnk G.pos]) ∧
      listEdgeProd (fun a b => hcMatrix G a b) (tour ++ [afterSnk G.pos]) =
        listEdgeProd (G.edgeWeight α) L := by
    intro L
    induction L with
    | nil => intro hne; exact absurd rfl hne
    | cons u rest ih =>
      intro hne hpw hch hlast
      cases rest with
      | nil =>
        have husnk : u = G.snk := hlast
        subst husnk
        simp only [List.head_cons, List.tail_cons, List.zip_nil_right, List.flatMap_nil,
          List.singleton_append, dagSrcV_snk, List.isChain_cons_cons, List.isChain_singleton,
          and_true, listEdgeProd, mul_one]
        have hlab : hcEdgeLabel G .snk (afterSnk G.pos) = some (.inr 1) := by
          dsimp only [hcEdgeLabel]; exact ite_eq_left rfl
        exact ⟨by dsimp only [hcAllow]; rw [hlab]; rfl, hcMatrix_eq_one_of_label_one G hlab⟩
      | cons v tl =>
        rw [List.isChain_cons_cons] at hch
        have hlt_uv : u.val < v.val := (List.pairwise_cons.1 hpw).1 v List.mem_cons_self
        have hu_le : u.val ≤ k := by omega
        obtain ⟨ih_ch, ih_prod⟩ := ih (List.cons_ne_nil v tl) (List.pairwise_cons.1 hpw).2 hch.2
          (by simpa only [List.getLast_cons (List.cons_ne_nil v tl)] using hlast)
        obtain ⟨wt, g, hedge, hact_g⟩ := hch.1
        have hbody_split :
            ∃ pre : List (HCVertex k m (segCount G)),
              dagEdgeBody G u v = pre ++ [dagSrcV v] ∧
              List.IsChain (hcAllow G) ((dagSrcV u :: pre) ++ [dagSrcV v]) ∧
              listEdgeProd (fun a b => hcMatrix G a b) ((dagSrcV u :: pre) ++ [dagSrcV v]) =
                G.edgeWeight α u v := by
          have hv_pos : 1 ≤ v.val := by omega
          have hd_chain :
              ∀ (w : Fin n ⊕ K) (x : HCVertex k m (segCount G)),
                hcEdgeLabel G x (dagDstV v) = some w →
                ∃ pre',
                  (if h0 : v.val = 0 then []
                   else if h1 : v.val ≤ k then
                     [.dagIn ⟨v.val - 1, by omega⟩, .dagOut ⟨v.val - 1, by omega⟩]
                   else [.snk]) = pre' ++ [dagSrcV v] ∧
                  List.IsChain (hcAllow G) ((x :: pre') ++ [dagSrcV v]) ∧
                  listEdgeProd (fun a b => hcMatrix G a b) ((x :: pre') ++ [dagSrcV v]) =
                    Sum.elim X C w := by
            intro w x hx
            rw [dite_eq_right (by omega)]
            by_cases hvle : v.val ≤ k
            · rw [dite_eq_left hvle]
              obtain ⟨j, hj⟩ : ∃ j : Fin k, v = G.internal j :=
                ⟨⟨v.val - 1, by omega⟩, Fin.ext (by dsimp only [internal]; omega)⟩
              have hj_val : v.val = j.val + 1 := congrArg Fin.val hj
              have hj_eq : (⟨v.val - 1, by omega⟩ : Fin k) = j := Fin.ext (by dsimp only; omega)
              have hdst : dagDstV (sc := segCount G) v = .dagIn j := by rw [hj, dagDstV_internal]
              have hsrc : dagSrcV (sc := segCount G) v = .dagOut j := by rw [hj, dagSrcV_internal]
              rw [hdst] at hx
              rw [hj_eq, hsrc]
              refine ⟨[.dagIn j], rfl, ?_, ?_⟩
              · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons,
                  List.isChain_singleton, and_true]
                refine ⟨by dsimp only [hcAllow]; rw [hx]; rfl, ?_⟩
                dsimp only [hcAllow, hcEdgeLabel]; rw [ite_eq_left rfl]; rfl
              · simp only [List.cons_append, List.nil_append, listEdgeProd]
                have h1 : hcMatrix G x (.dagIn j) = Sum.elim X C w := by
                  dsimp only [hcMatrix, Matrix.of_apply]; rw [hx]
                have h2 : hcMatrix G (.dagIn j) (.dagOut j) = 1 :=
                  hcMatrix_eq_one_of_label_one G
                    (by dsimp only [hcEdgeLabel]; exact ite_eq_left rfl)
                rw [h1, h2, mul_one, mul_one]
            · rw [dite_eq_right hvle]
              have hv_snk : v = G.snk := Fin.ext (by dsimp only [snk, Fin.last]; omega)
              have hdst : dagDstV (sc := segCount G) v = .snk := by rw [hv_snk, dagDstV_snk]
              have hsrc : dagSrcV (sc := segCount G) v = .snk := by rw [hv_snk, dagSrcV_snk]
              rw [hdst] at hx
              rw [hsrc]
              refine ⟨[], rfl, ?_, ?_⟩
              · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons,
                  List.isChain_singleton, and_true]
                dsimp only [hcAllow]; rw [hx]; rfl
              · simp only [List.cons_append, List.nil_append, listEdgeProd, mul_one]
                dsimp only [hcMatrix, Matrix.of_apply]; rw [hx]
          cases g with
          | none =>
            have hlab : hcEdgeLabel G (dagSrcV u) (dagDstV v) = some wt := by
              by_cases hu0 : u.val = 0
              · have hu_eq : u = G.src := Fin.ext hu0
                have hsrc : dagSrcV (sc := segCount G) u = .src := by rw [hu_eq, dagSrcV_src]
                rw [hsrc]
                by_cases hvle : v.val ≤ k
                · obtain ⟨j, hj⟩ : ∃ j : Fin k, v = G.internal j :=
                    ⟨⟨v.val - 1, by omega⟩, Fin.ext (by dsimp only [internal]; omega)⟩
                  have hdst : dagDstV (sc := segCount G) v = .dagIn j := by
                    rw [hj, dagDstV_internal]
                  rw [hdst]
                  dsimp only [hcEdgeLabel]
                  rw [← hu_eq, ← hj, hedge]
                · exfalso
                  have hv_snk : v = G.snk := Fin.ext (by dsimp only [snk, Fin.last]; omega)
                  have hbad : G.edge G.src G.snk = some (wt, none) := by
                    simpa only [hu_eq, hv_snk] using hedge
                  dsimp only [src, snk] at hbad
                  rw [G.no_st] at hbad; cases hbad
              · obtain ⟨i, hi⟩ : ∃ i : Fin k, u = G.internal i :=
                  ⟨⟨u.val - 1, by omega⟩, Fin.ext (by dsimp only [internal]; omega)⟩
                have hsrc : dagSrcV (sc := segCount G) u = .dagOut i := by rw [hi, dagSrcV_internal]
                rw [hsrc]
                by_cases hvle : v.val ≤ k
                · obtain ⟨j, hj⟩ : ∃ j : Fin k, v = G.internal j :=
                    ⟨⟨v.val - 1, by omega⟩, Fin.ext (by dsimp only [internal]; omega)⟩
                  have hdst : dagDstV (sc := segCount G) v = .dagIn j := by
                    rw [hj, dagDstV_internal]
                  rw [hdst]
                  dsimp only [hcEdgeLabel]
                  rw [← hi, ← hj, hedge]
                · have hv_snk : v = G.snk := Fin.ext (by dsimp only [snk, Fin.last]; omega)
                  have hdst : dagDstV (sc := segCount G) v = .snk := by rw [hv_snk, dagDstV_snk]
                  rw [hdst]
                  dsimp only [hcEdgeLabel]
                  rw [← hi, ← hv_snk, hedge]
            obtain ⟨pre', hpre', hch', hpr'⟩ := hd_chain wt (dagSrcV u) hlab
            refine ⟨pre', ?_, hch', hpr'.trans ?_⟩
            · dsimp only [dagEdgeBody]; rw [hedge, List.nil_append, hpre']
            · dsimp only [edgeWeight]; rw [hedge]
          | some r =>
            have hαr : α r = true := hact_g r rfl
            obtain ⟨l, hf, hl⟩ :=
              findGatedIdx_eq_some G r (p := (u, v)) ((mem_gatedList_iff G r (u, v)).2 ⟨wt, hedge⟩)
            have hwt_eq : gatedEdgeWeight G r l = wt := by
              dsimp only [gatedEdgeWeight]; rw [hl, hedge]
            have hlab0 : hcEdgeLabel G (dagSrcV u) (.varSw r l 0) = some wt := by
              by_cases hu0 : u.val = 0
              · have hu_eq : u = G.src := Fin.ext hu0
                have hsrc : dagSrcV (sc := segCount G) u = .src := by rw [hu_eq, dagSrcV_src]
                rw [hsrc]
                dsimp only [hcEdgeLabel]
                rw [ite_eq_left ⟨rfl, (congrArg Prod.fst hl).trans hu_eq⟩, hwt_eq]
              · obtain ⟨i, hi⟩ : ∃ i : Fin k, u = G.internal i :=
                  ⟨⟨u.val - 1, by omega⟩, Fin.ext (by dsimp only [internal]; omega)⟩
                have hsrc : dagSrcV (sc := segCount G) u = .dagOut i := by rw [hi, dagSrcV_internal]
                rw [hsrc]
                dsimp only [hcEdgeLabel]
                rw [ite_eq_left ⟨rfl, (congrArg Prod.fst hl).trans hi⟩, hwt_eq]
            have hlab01 : hcEdgeLabel G (.varSw r l 0) (.varSw r l 1) = some (.inr 1) := by
              dsimp only [hcEdgeLabel]; exact ite_eq_left (Or.inl rfl)
            have hlab12 : hcEdgeLabel G (.varSw r l 1) (.varSw r l 2) = some (.inr 1) := by
              dsimp only [hcEdgeLabel]; exact ite_eq_left (Or.inr rfl)
            have hlab2 : hcEdgeLabel G (.varSw r l 2) (dagDstV v) = some (.inr 1) := by
              dsimp only [hcEdgeLabel]
              exact ite_eq_left (Or.inr (congrArg dagDstV (congrArg Prod.snd hl).symm))
            obtain ⟨pre', hpre', hch', hpr'⟩ := hd_chain (.inr 1) (.varSw r l 2) hlab2
            refine ⟨[.varSw r l 0, .varSw r l 1, .varSw r l 2] ++ pre', ?_, ?_, ?_⟩
            · dsimp only [dagEdgeBody]; rw [hedge]; dsimp only; rw [hf, hpre', List.append_assoc]
            · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at hch' ⊢
              exact ⟨by dsimp only [hcAllow]; rw [hlab0]; rfl,
                by dsimp only [hcAllow]; rw [hlab01]; rfl,
                by dsimp only [hcAllow]; rw [hlab12]; rfl, hch'⟩
            · simp only [List.cons_append, List.nil_append, listEdgeProd] at hpr' ⊢
              have hm0 : hcMatrix G (dagSrcV u) (.varSw r l 0) = Sum.elim X C wt := by
                dsimp only [hcMatrix, Matrix.of_apply]; rw [hlab0]
              rw [hm0, hcMatrix_eq_one_of_label_one G hlab01,
                hcMatrix_eq_one_of_label_one G hlab12, hpr']
              simp only [Sum.elim_inr, map_one, mul_one]
              dsimp only [edgeWeight]; rw [hedge]; exact (ite_eq_left hαr).symm
        obtain ⟨pre, hpre, hch_pre, hpr_pre⟩ := hbody_split
        have hstep_list :
            (dagSrcV (sc := segCount G) u ::
              ((u :: v :: tl).zip (u :: v :: tl).tail).flatMap
                (fun p => dagEdgeBody G p.1 p.2)) ++ [afterSnk G.pos] =
            (dagSrcV u :: pre) ++
              dagSrcV v ::
                (((v :: tl).zip (v :: tl).tail).flatMap (fun p => dagEdgeBody G p.1 p.2) ++
                  [afterSnk G.pos]) := by
          simp only [List.tail_cons, List.zip_cons_cons, List.flatMap_cons, hpre,
            List.cons_append, List.append_assoc]
          rfl
        change List.IsChain (hcAllow G)
            ((dagSrcV (sc := segCount G) u ::
              ((u :: v :: tl).zip (u :: v :: tl).tail).flatMap
                (fun p => dagEdgeBody G p.1 p.2)) ++ [afterSnk G.pos]) ∧
          listEdgeProd (fun a b => hcMatrix G a b)
            ((dagSrcV (sc := segCount G) u ::
              ((u :: v :: tl).zip (u :: v :: tl).tail).flatMap
                (fun p => dagEdgeBody G p.1 p.2)) ++ [afterSnk G.pos]) =
          G.edgeWeight α u v * listEdgeProd (G.edgeWeight α) (v :: tl)
        rw [hstep_list]
        refine ⟨isChain_append_mid (dagSrcV u :: pre) (dagSrcV v) _ hch_pre ih_ch, ?_⟩
        rw [listEdgeProd_append_mid, hpr_pre]
        exact congrArg (G.edgeWeight α u v * ·) ih_prod
  have hne : G.chainNodes S ≠ [] := by
    have := chainNodes_length_ge_two G S
    intro h; rw [h] at this; simp only [List.length_nil] at this; omega
  have hlast : (G.chainNodes S).getLast hne = G.snk := by
    rw [List.getLast_eq_getElem]; exact chainNodes_getElem_last G S
  have hhead : (G.chainNodes S).head hne = G.src := rfl
  have hres := haux (G.chainNodes S) hne (pairwise_lt_chainNodes G S) hact hlast
  simpa only [hhead, dagSrcV_src, dagTour, pathWeight] using hres

/-- Full cyclic tour `tourList G α S ++ [.src]` uses only allowed edges and has edge-weight
product equal to `G.pathWeight α S`. -/
private theorem tourList_chain_and_prod (α : Fin m → Bool) (S : Finset (Fin k))
    (hact : G.IsActivePath α S) :
    List.IsChain (hcAllow G) (tourList G α S ++ [.src]) ∧
    listEdgeProd (fun a b => hcMatrix G a b) (tourList G α S ++ [.src]) = G.pathWeight α S := by
  have ⟨hdag_ch, hdag_pr⟩ := dagTour_chain_and_prod G α S hact
  have hvar_ch := isChain_varTour G α S
  have hmas_ch := isChain_masterTour G S
  obtain ⟨restM, hmas_hd⟩ := masterTour_cons G S
  have hvm_lab : List.IsChain (fun a b => hcEdgeLabel G a b = some (.inr 1))
      (varTour G α S ++ masterTour G S ++ [.src]) := by
    rw [List.append_assoc, hmas_hd, List.cons_append]
    rw [hmas_hd, List.cons_append] at hmas_ch
    exact isChain_append_mid (varTour G α S) (.master ⟨0, G.pos⟩) (restM ++ [.src]) hvar_ch hmas_ch
  have hvm_allow : List.IsChain (hcAllow G) (varTour G α S ++ masterTour G S ++ [.src]) :=
    hvm_lab.imp fun _ _ h => by dsimp only [hcAllow]; rw [h]; rfl
  have hvm_prod : listEdgeProd (fun a b => hcMatrix G a b)
      (varTour G α S ++ masterTour G S ++ [.src]) = 1 :=
    listEdgeProd_eq_one_of_isChain (hvm_lab.imp fun _ _ h => hcMatrix_eq_one_of_label_one G h)
  obtain ⟨restVM, hvm_hd⟩ := varTour_append_master_cons G α S
  have hsplit :
      tourList G α S ++ [.src] = dagTour G S ++ (afterSnk G.pos :: (restVM ++ [.src])) := by
    dsimp only [tourList]
    rw [List.append_assoc, List.append_assoc, ← List.append_assoc (varTour G α S), hvm_hd,
      List.cons_append]
  rw [hvm_hd, List.cons_append] at hvm_allow hvm_prod
  rw [hsplit]
  refine ⟨isChain_append_mid (dagTour G S) (afterSnk G.pos) (restVM ++ [.src])
    hdag_ch hvm_allow, ?_⟩
  rw [listEdgeProd_append_mid, hdag_pr, hvm_prod, mul_one]

/-- Permutation built from `(α, S)` with `hact : G.IsActivePath α S`. -/
private noncomputable def buildTourPerm (α : Fin m → Bool) (S : Finset (Fin k))
    (hact : G.IsActivePath α S) : Perm (HCVertex k m (segCount G)) :=
  cycleOfList (tourList G α S) (tourList_nodup G α S hact) (mem_tourList G α S hact)

private theorem buildTourPerm_valid (α : Fin m → Bool) (S : Finset (Fin k))
    (hact : G.IsActivePath α S) : ValidCycle G (buildTourPerm G α S hact) := by
  refine ⟨cycleOfList_isCycleOn _ _ _ (tourList_ne_nil G α S), fun x => ?_⟩
  exact cycleOfList_rel_of_isChain _ _ _ (tourList_ne_nil G α S)
    (tourList_chain_and_prod G α S hact).1 x

omit [CommSemiring K] in
private theorem extractAssign_buildTourPerm (α : Fin m → Bool) (S : Finset (Fin k))
    (hact : G.IsActivePath α S) :
    extractAssign G (buildTourPerm G α S hact) = α := by
  funext r
  have hfr_split : ∃ l₁ l₂, List.finRange m = l₁ ++ r :: l₂ :=
    List.append_of_mem (List.mem_finRange r)
  obtain ⟨l₁, l₂, hl⟩ := hfr_split
  have hblock_split : ∃ suf,
      varBlock G α S r =
        .varTop r :: (if α r then .varSpine r 0 else .varSpine r (spineLast r)) :: suf := by
    dsimp only [varBlock]
    by_cases h0 : segCount G r = 0
    · rw [ite_eq_left h0]; cases α r <;> exact ⟨_, rfl⟩
    · rw [ite_eq_right h0]; cases α r <;> exact ⟨_, rfl⟩
  obtain ⟨suf, hsuf⟩ := hblock_split
  have hL : tourList G α S =
      (dagTour G S ++ l₁.flatMap (varBlock G α S)) ++
        .varTop r :: (if α r then .varSpine r 0 else .varSpine r (spineLast r)) ::
          (suf ++ l₂.flatMap (varBlock G α S) ++ masterTour G S) := by
    dsimp only [tourList, varTour]
    rw [hl, List.flatMap_append, List.flatMap_cons, hsuf]
    simp only [List.append_assoc, List.cons_append]
  have hstep := cycleOfList_apply_of_pair (tourList G α S) (tourList_nodup G α S hact)
    (mem_tourList G α S hact) hL
  dsimp only [extractAssign, buildTourPerm]
  rw [hstep]
  cases α r with
  | true => simp only [↓reduceIte, decide_true]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
    intro h
    have hv := congrArg Fin.val (eq_of_heq (HCVertex.varSpine.inj h).2)
    simp only [Fin.val_last, Fin.val_zero] at hv; omega

omit [CommSemiring K] in
private theorem extractActive_buildTourPerm (α : Fin m → Bool) (S : Finset (Fin k))
    (hact : G.IsActivePath α S) :
    extractActive G (buildTourPerm G α S hact) = S := by
  ext i
  simp only [extractActive, Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (List.mem_finRange i)
  by_cases hi : i ∈ S
  · have hL : tourList G α S =
        (dagTour G S ++ varTour G α S ++ l₁.flatMap (masterBlock G S) ++
          [.master i, .eqSw1 i 2]) ++
          .eqSw1 i 1 :: .eqSw1 i 0 ::
            ([.eqSw2 i 2, .eqSw2 i 1, .eqSw2 i 0] ++ l₂.flatMap (masterBlock G S)) := by
      dsimp only [tourList, masterTour]
      rw [hl, List.flatMap_append, List.flatMap_cons]
      dsimp only [masterBlock]; rw [ite_eq_left hi]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    have hstep := cycleOfList_apply_of_pair (tourList G α S) (tourList_nodup G α S hact)
      (mem_tourList G α S hact) hL
    exact ⟨fun _ => hi, fun _ => hstep⟩
  · have hL : tourList G α S =
        (dagTour G S ++ varTour G α S ++ l₁.flatMap (masterBlock G S) ++
          [.master i, .eqSw1 i 0]) ++
          .eqSw1 i 1 :: .eqSw1 i 2 ::
            ([.dagIn i, .dagOut i, .eqSw2 i 0, .eqSw2 i 1, .eqSw2 i 2] ++
              l₂.flatMap (masterBlock G S)) := by
      dsimp only [tourList, masterTour]
      rw [hl, List.flatMap_append, List.flatMap_cons]
      dsimp only [masterBlock]; rw [ite_eq_right hi]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    have hstep := cycleOfList_apply_of_pair (tourList G α S) (tourList_nodup G α S hact)
      (mem_tourList G α S hact) hL
    refine ⟨fun h => ?_, fun h => absurd h hi⟩
    change buildTourPerm G α S hact (.eqSw1 i 1) = .eqSw1 i 0 at h
    dsimp only [buildTourPerm] at h
    rw [hstep] at h; cases h

private theorem prod_hcMatrix_buildTourPerm (α : Fin m → Bool) (S : Finset (Fin k))
    (hact : G.IsActivePath α S) :
    (∏ x, hcMatrix G x (buildTourPerm G α S hact x)) = G.pathWeight α S := by
  dsimp only [buildTourPerm]
  rw [cycleOfList_prod_eq_listEdgeProd (hcMatrix G) (tourList G α S)
    (tourList_nodup G α S hact) (mem_tourList G α S hact) (tourList_ne_nil G α S)]
  exact (tourList_chain_and_prod G α S hact).2

end ChainAndWeight

end TourConstruction

/-! ### 6. Main Characteristic-Free Reduction Theorems -/

/-- **Exact characteristic-free Hamiltonian cycle identity for the switch-gadget graph**: over
every commutative semiring `K` (including characteristic `2`), the directed Hamiltonian cycle sum
of `hcMatrix G` equals `∑ α : Fin m → Bool, G.evalPoly α`. -/
theorem hamiltonianCycleSum_hcMatrix [CommSemiring K] (G : GatedDAG K n m k) :
    (hcMatrix G).hamiltonianCycleSum = ∑ α : Fin m → Bool, G.evalPoly α := by
  classical
  let V := HCVertex k m (segCount G)
  have hrestrict_hc :
      (hcMatrix G).hamiltonianCycleSum =
        ∑ σ : Perm V with ValidCycle G σ, ∏ x, hcMatrix G x (σ x) := by
    unfold Matrix.hamiltonianCycleSum
    symm
    refine Finset.sum_subset (fun σ hσ => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢; exact hσ.1) ?_
    intro σ hσ hnot
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ hnot
    have hna : ¬ ∀ x, hcAllow G x (σ x) := fun hall => hnot ⟨hσ, hall⟩
    push Not at hna
    obtain ⟨x, hx⟩ := hna
    exact Finset.prod_eq_zero (Finset.mem_univ x) (hcMatrix_eq_zero_of_not_allow G hx)
  have hrestrict_rhs :
      (∑ α : Fin m → Bool, G.evalPoly α) =
        ∑ p : (Fin m → Bool) × Finset (Fin k) with G.IsActivePath p.1 p.2,
          G.pathWeight p.1 p.2 := by
    simp only [evalPoly, ← Fintype.sum_prod_type']
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro p _ hnot
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    exact G.pathWeight_eq_zero_of_not_isActivePath p.1 hnot
  rw [hrestrict_hc, hrestrict_rhs]
  symm
  refine Finset.sum_bij (fun p hp =>
      buildTourPerm G p.1 p.2 (Finset.mem_filter.1 hp).2)
    (fun p hp => Finset.mem_filter.2 ⟨Finset.mem_univ _,
      buildTourPerm_valid G p.1 p.2 (Finset.mem_filter.1 hp).2⟩)
    (fun p₁ hp₁ p₂ hp₂ heq => by
      have h1 := extractAssign_buildTourPerm G p₁.1 p₁.2 (Finset.mem_filter.1 hp₁).2
      have h2 := extractAssign_buildTourPerm G p₂.1 p₂.2 (Finset.mem_filter.1 hp₂).2
      have h3 := extractActive_buildTourPerm G p₁.1 p₁.2 (Finset.mem_filter.1 hp₁).2
      have h4 := extractActive_buildTourPerm G p₂.1 p₂.2 (Finset.mem_filter.1 hp₂).2
      rw [heq] at h1 h3
      exact Prod.ext (h1.symm.trans h2) (h3.symm.trans h4))
    (fun σ hσ => by
      have hv : ValidCycle G σ := (Finset.mem_filter.1 hσ).2
      have hact : G.IsActivePath (extractAssign G σ) (extractActive G σ) :=
        (validCycle_dag_spec G hv).1
      refine ⟨(extractAssign G σ, extractActive G σ),
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hact⟩, ?_⟩
      exact validCycle_unique G (buildTourPerm_valid G _ _ hact) hv
        (extractAssign_buildTourPerm G _ _ hact) (extractActive_buildTourPerm G _ _ hact))
    (fun p hp => (prod_hcMatrix_buildTourPerm G p.1 p.2 (Finset.mem_filter.1 hp).2).symm)

end GatedDAG

/-- **Characteristic-free Valiant projection from Boolean sums of arithmetic formulas to directed
Hamiltonian cycle**: over every commutative semiring `K` (including characteristic `2`), the
Boolean sum `booleanSum m (F.eval (arithInterpretationWith K C) X)` of any arithmetic formula
`F : Formula (arithSignature K) (n + m)` is a Valiant projection of
`(genericMatrix K (22 * F.size + 3 * m + 15)).hamiltonianCycleSum`. -/
theorem isProjection_booleanSum_formula_hamiltonianCycleSum {K : Type u} [CommSemiring K]
    {n m : ℕ} (F : Formula (arithSignature K) (n + m)) :
    IsProjection (booleanSum m (F.eval (arithInterpretationWith K C) X))
      (genericMatrix K (22 * F.size + 3 * m + 15)).hamiltonianCycleSum := by
  let D := GatedDAG.ofFormula F
  have heq : booleanSum m (F.eval (arithInterpretationWith K C) X) =
      (GatedDAG.hcMatrix D.dag).hamiltonianCycleSum := by
    rw [GatedDAG.hamiltonianCycleSum_hcMatrix, booleanSum]
    exact Finset.sum_congr rfl fun α _ => (GatedDAG.evalPoly_ofFormula F α).symm
  have hcard : Fintype.card (GatedDAG.HCVertex D.numInternal m (GatedDAG.segCount D.dag)) ≤
      22 * F.size + 3 * m + 15 := by
    have h1 := GatedDAG.card_hcVertex_le D.dag
    have h2 := GatedDAG.numInternal_ofFormula_le F
    have h3 := GatedDAG.gatedEdgeCount_ofFormula_le F
    dsimp only [D] at h1 ⊢
    omega
  rw [heq]
  exact (GatedDAG.isSubstMatrix_hcMatrix D.dag).isProjection_hamiltonianCycleSum_of_le .src hcard

end Cslib.Circuits.Arithmetic
