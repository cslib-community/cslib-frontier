/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.Basic
public import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Pairwise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Nechiporuk's bound for deterministic branching programs

Fixing all variables outside a block `Y : Finset ι` collapses every transition querying `i ∉ Y` to
a deterministic jump, contracting any `BranchingProgram ι Bool` with `k` nodes reading variables
in `Y` to a program over `Y` of `k` query nodes and at most `2` sink outcomes. Each such
restricted program is determined by the contracted start target (`k + 2` choices) together with the
two contracted outgoing targets of each of the `k` `Y`-query nodes (`(k + 2) ^ (2 * k)` choices),
yielding `#(BitString.subfunctions P.eval Y) ≤ (k + 2) ^ (2 * k + 1)`.

Summing over pairwise disjoint blocks gives the deterministic branching-program part of
[Jukna, Section 15.1, Theorem 15.1][Jukna2012] in integer-rounded form. The size is the number of
nodes, including sinks. The proof contracts nodes directly and allows inessential variables.
The element-distinctness specialization gives the finite bound underlying the deterministic
`Ω(n² / log² n)` bound in [Jukna, Section 15.1, Theorem 15.3][Jukna2012].

## Main definitions

* `Cslib.BranchingPrograms.BranchingProgram.Nodes.queriesIn`: the finset of node indices in `P`
  whose step queries a coordinate in `Y`.

## Main results

* `Cslib.BranchingPrograms.card_subfunctions_le_of_branchingProgram`: at most `(k + 2) ^ (2 k + 1)`
  subfunctions on a block queried at `k` nodes.
* `Cslib.BranchingPrograms.sum_log_div_le_three_mul_size`,
  `Cslib.BranchingPrograms.card_mul_le_two_mul_size_add_mul_clog`: Nechiporuk's bound over
  pairwise disjoint blocks.
* `Cslib.BranchingPrograms.mul_le_size_of_branchingProgram_elementDistinctness`,
  `Cslib.BranchingPrograms.mul_clog_le_size_of_branchingProgram_elementDistinctness`:
  `Ω(n² / log² n)` branching program lower bound for element distinctness.

## References

* [E. I. Nechiporuk, *On a Boolean function*][Nechiporuk1966]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Section 15.1][Jukna2012]
-/

@[expose] public section

namespace Cslib.BranchingPrograms

open Finset Cslib.BitString

namespace BranchingProgram

namespace Nodes

variable {ι α : Type*} [DecidableEq ι]

/-- Indices of nodes in `P` that query a coordinate in `Y`. -/
def queriesIn (Y : Finset ι) : {n : ℕ} → Nodes ι α n → Finset (Fin n)
  | _, .empty => ∅
  | n + 1, .node P step =>
    let prev := (P.queriesIn Y).map Fin.castSuccEmb
    match step with
    | .sink _ => prev
    | .branch i _ => if i ∈ Y then insert (Fin.last n) prev else prev

@[simp] theorem queriesIn_empty (Y : Finset ι) :
    (Nodes.empty : Nodes ι α 0).queriesIn Y = ∅ :=
  rfl

/-- A new sink keeps exactly the earlier query indices. -/
@[simp] theorem queriesIn_node_sink (Y : Finset ι) {n : ℕ} (P : Nodes ι α n) (b : Bool) :
    (P.node (.sink b)).queriesIn Y = (P.queriesIn Y).map Fin.castSuccEmb :=
  rfl

/-- A new branch adds its index exactly when its variable lies in the block. -/
@[simp] theorem queriesIn_node_branch (Y : Finset ι) {n : ℕ} (P : Nodes ι α n)
    (i : ι) (next : α → Fin n) :
    (P.node (.branch i next)).queriesIn Y =
      if i ∈ Y then insert (Fin.last n) ((P.queriesIn Y).map Fin.castSuccEmb)
      else (P.queriesIn Y).map Fin.castSuccEmb :=
  rfl

private theorem mem_queriesIn_castSucc {Y : Finset ι} {n : ℕ} {P : Nodes ι α n}
    {step : Step ι α (Fin n)} {u : Fin n} (hu : u ∈ P.queriesIn Y) :
    u.castSucc ∈ (P.node step).queriesIn Y := by
  have hmem : u.castSucc ∈ (P.queriesIn Y).map Fin.castSuccEmb :=
    Finset.mem_map_of_mem Fin.castSuccEmb hu
  cases step with
  | sink b => exact hmem
  | branch i next =>
    rw [queriesIn_node_branch]
    split_ifs
    · exact Finset.mem_insert_of_mem hmem
    · exact hmem

private theorem mem_queriesIn_last_branch {Y : Finset ι} {n : ℕ} {P : Nodes ι α n}
    {i : ι} {next : α → Fin n} (hi : i ∈ Y) :
    Fin.last n ∈ (P.node (.branch i next)).queriesIn Y := by
  simp [hi]

private theorem last_notMem_map_castSucc {n : ℕ} (s : Finset (Fin n)) :
    Fin.last n ∉ s.map Fin.castSuccEmb := by
  intro h
  obtain ⟨u, -, hu⟩ := Finset.mem_map.mp h
  exact Fin.castSucc_ne_last u hu

private theorem last_notMem_queriesIn_sink {Y : Finset ι} {n : ℕ} {P : Nodes ι α n}
    {b : Bool} : Fin.last n ∉ (P.node (.sink b)).queriesIn Y := by
  simpa only [queriesIn_node_sink] using last_notMem_map_castSucc (P.queriesIn Y)

private theorem mem_queriesIn_of_castSucc {Y : Finset ι} {n : ℕ} {P : Nodes ι α n}
    {step : Step ι α (Fin n)} {u : Fin n} (hu : u.castSucc ∈ (P.node step).queriesIn Y) :
    u ∈ P.queriesIn Y := by
  cases step with
  | sink b =>
    simpa using hu
  | branch i next =>
    rw [queriesIn_node_branch] at hu
    split_ifs at hu with hi
    · rcases Finset.mem_insert.mp hu with hEq | hmem
      · exact absurd hEq (Fin.castSucc_ne_last u)
      · simpa using hmem
    · simpa using hu

private theorem mem_of_last_mem_queriesIn_branch {Y : Finset ι} {n : ℕ} {P : Nodes ι α n}
    {i : ι} {next : α → Fin n} (hlast : Fin.last n ∈ (P.node (.branch i next)).queriesIn Y) :
    i ∈ Y := by
  rw [queriesIn_node_branch] at hlast
  split_ifs at hlast with hi
  · exact hi
  · exact (last_notMem_map_castSucc (P.queriesIn Y) hlast).elim

/-- For pairwise disjoint variable blocks, total query-node counts are at most the number of
nodes in the branching program. -/
theorem sum_card_queriesIn_le {κ : Type*} {s : Finset κ} {Y : κ → Finset ι}
    (hY : (s : Set κ).PairwiseDisjoint Y) :
    ∀ {n : ℕ} (P : Nodes ι α n), ∑ k ∈ s, #(P.queriesIn (Y k)) ≤ n
  | 0, .empty => by simp
  | n + 1, .node P step => by
    classical
    have ih := sum_card_queriesIn_le hY P
    cases step with
    | sink b => simpa only [queriesIn_node_sink, Finset.card_map] using ih.trans (Nat.le_succ n)
    | branch i next =>
      have hcard (k : κ) :
          #((P.node (.branch i next)).queriesIn (Y k)) =
            #(P.queriesIn (Y k)) + if i ∈ Y k then 1 else 0 := by
        rw [queriesIn_node_branch]
        split_ifs with hk
        · rw [Finset.card_insert_of_notMem (last_notMem_map_castSucc _), Finset.card_map]
        · rw [Finset.card_map, Nat.add_zero]
      simp_rw [hcard, Finset.sum_add_distrib]
      have hones : (∑ k ∈ s, if i ∈ Y k then (1 : ℕ) else 0) ≤ 1 := by
        rw [← Finset.card_filter]
        refine Finset.card_le_one.2 fun a ha b hb => ?_
        by_contra hab
        exact Finset.disjoint_left.mp (hY (Finset.mem_filter.mp ha).1
          (Finset.mem_filter.mp hb).1 hab) (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
      omega

/-! ### Contracting transitions outside `Y` -/

private def liftQuery {Y : Finset ι} {n : ℕ} {P : Nodes ι Bool n} (step : Step ι Bool (Fin n))
    (u : {v : Fin n // v ∈ P.queriesIn Y}) :
    {v : Fin (n + 1) // v ∈ (P.node step).queriesIn Y} :=
  ⟨u.val.castSucc, mem_queriesIn_castSucc u.property⟩

/-- Follow non-`Y` transitions using the outside assignment `z`, returning either a sink value or
the first reachable node querying `Y`. -/
private def follow (Y : Finset ι) (z : ι → Bool) :
    {n : ℕ} → (P : Nodes ι Bool n) → Fin n → Bool ⊕ {v : Fin n // v ∈ P.queriesIn Y}
  | 0, .empty, v => v.elim0
  | n + 1, .node P step, v =>
    Fin.lastCases
      (match step with
       | .sink b => Sum.inl b
       | .branch i next =>
         if hi : i ∈ Y then Sum.inr ⟨Fin.last n, mem_queriesIn_last_branch hi⟩
         else Sum.map id (liftQuery (.branch i next)) (P.follow Y z (next (z i))))
      (fun u => Sum.map id (liftQuery step) (P.follow Y z u)) v

/-- The contracted target of taking branch `b` out of a `Y`-query node `u`. -/
private def branchDest (Y : Finset ι) (z : ι → Bool) :
    {n : ℕ} → (P : Nodes ι Bool n) →
      {v : Fin n // v ∈ P.queriesIn Y} → Bool → Bool ⊕ {w : Fin n // w ∈ P.queriesIn Y}
  | 0, .empty, u, _ => u.val.elim0
  | _, .node P step, ⟨v, hv⟩, b =>
    Fin.lastCases
      (match step with
       | .sink _ => fun hlast => (last_notMem_queriesIn_sink hlast).elim
       | .branch i next => fun _ =>
         Sum.map id (liftQuery (.branch i next)) (P.follow Y z (next b)))
      (fun u' hu' => Sum.map id (liftQuery step)
        (P.branchDest Y z ⟨u', mem_queriesIn_of_castSucc hu'⟩ b))
      v hv

/-- The coordinate in `Y` queried at node `u` (independent of `z`). -/
private def queryVar (Y : Finset ι) :
    {n : ℕ} → (P : Nodes ι Bool n) → {v : Fin n // v ∈ P.queriesIn Y} → ι
  | 0, .empty, u => u.val.elim0
  | _, .node P step, ⟨v, hv⟩ =>
    Fin.lastCases
      (match step with
       | .sink _ => fun hlast => (last_notMem_queriesIn_sink hlast).elim
       | .branch i _ => fun _ => i)
      (fun u' hu' => P.queryVar Y ⟨u', mem_queriesIn_of_castSucc hu'⟩)
      v hv

private theorem follow_node_castSucc (Y : Finset ι) (z : ι → Bool) {n : ℕ}
    (P : Nodes ι Bool n) (step : Step ι Bool (Fin n)) (u : Fin n) :
    (P.node step).follow Y z u.castSucc = Sum.map id (liftQuery step) (P.follow Y z u) := by
  simp only [follow.eq_def Y z (n + 1) (P.node step) u.castSucc, Fin.lastCases_castSucc]

private theorem branchDest_node_castSucc (Y : Finset ι) (z : ι → Bool) {n : ℕ}
    (P : Nodes ι Bool n) (step : Step ι Bool (Fin n)) (u : Fin n)
    (hu : u.castSucc ∈ (P.node step).queriesIn Y) (b : Bool) :
    (P.node step).branchDest Y z ⟨u.castSucc, hu⟩ b =
      Sum.map id (liftQuery step) (P.branchDest Y z ⟨u, mem_queriesIn_of_castSucc hu⟩ b) := by
  simp only [branchDest.eq_def Y z (n + 1) (P.node step) ⟨u.castSucc, hu⟩ b,
    Fin.lastCases_castSucc]

private theorem queryVar_node_castSucc (Y : Finset ι) {n : ℕ}
    (P : Nodes ι Bool n) (step : Step ι Bool (Fin n)) (u : Fin n)
    (hu : u.castSucc ∈ (P.node step).queriesIn Y) :
    (P.node step).queryVar Y ⟨u.castSucc, hu⟩ =
      P.queryVar Y ⟨u, mem_queriesIn_of_castSucc hu⟩ := by
  simp only [queryVar.eq_def Y (n + 1) (P.node step) ⟨u.castSucc, hu⟩, Fin.lastCases_castSucc]

private def evalQueryTarget {Y : Finset ι} {n : ℕ} (P : Nodes ι Bool n) (x : ι → Bool) :
    Bool ⊕ {v : Fin n // v ∈ P.queriesIn Y} → Bool
  | .inl b => b
  | .inr v => P.eval x v.val

private theorem eval_liftQuery {Y : Finset ι} {n : ℕ} (P : Nodes ι Bool n)
    (step : Step ι Bool (Fin n)) (x : ι → Bool)
    (target : Bool ⊕ {v : Fin n // v ∈ P.queriesIn Y}) :
    (P.node step).evalQueryTarget x (Sum.map id (liftQuery step) target) =
      P.evalQueryTarget x target := by
  cases target with
  | inl b => rfl
  | inr v => exact eval_node_castSucc P step x v.val

private theorem branchDest_val_lt (Y : Finset ι) (z : ι → Bool) :
    ∀ {n : ℕ} (P : Nodes ι Bool n) (u : {v : Fin n // v ∈ P.queriesIn Y}) (b : Bool)
      {w : {v : Fin n // v ∈ P.queriesIn Y}},
      P.branchDest Y z u b = Sum.inr w → w.val.val < u.val.val
  | 0, .empty, u, _, _, _ => u.val.elim0
  | _, .node P step, ⟨v, hv⟩, b, w, h => by
    induction v using Fin.lastCases with
    | last =>
      cases step with
      | sink c => exact (last_notMem_queriesIn_sink hv).elim
      | branch i next =>
        simp only [branchDest, Fin.lastCases_last] at h
        cases hf : P.follow Y z (next b) with
        | inl c =>
          rw [hf] at h
          change Sum.inl c = Sum.inr w at h
          cases h
        | inr u' =>
          simp only [hf, Sum.map_inr, Sum.inr.injEq] at h
          subst h
          simp [liftQuery]
    | cast u' =>
      rw [branchDest_node_castSucc] at h
      cases hb : P.branchDest Y z ⟨u', mem_queriesIn_of_castSucc hv⟩ b with
      | inl c =>
        rw [hb] at h
        change Sum.inl c = Sum.inr w at h
        cases h
      | inr w' =>
        simp only [hb, Sum.map_inr, Sum.inr.injEq] at h
        subst h
        exact branchDest_val_lt Y z P ⟨u', mem_queriesIn_of_castSucc hv⟩ b hb

private theorem eval_eq_of_follow (Y : Finset ι) (x z : ι → Bool) :
    ∀ {n : ℕ} (P : Nodes ι Bool n) (v : Fin n),
      P.eval (Y.piecewise x z) v = P.evalQueryTarget (Y.piecewise x z) (P.follow Y z v)
  | 0, .empty, v => v.elim0
  | _, .node P step, v => by
    induction v using Fin.lastCases with
    | last =>
      cases step with
      | sink b => simp [follow, evalQueryTarget]
      | branch i next =>
        by_cases hi : i ∈ Y
        · simp [follow, hi, evalQueryTarget]
        · have hpiece : Y.piecewise x z i = z i := by simp [Finset.piecewise, hi]
          simpa only [follow, Fin.lastCases_last, hi, ↓reduceDIte, eval_node_last_branch,
            hpiece, eval_liftQuery] using eval_eq_of_follow Y x z P (next (z i))
    | cast u =>
      simpa only [follow_node_castSucc, eval_node_castSucc, eval_liftQuery] using
        eval_eq_of_follow Y x z P u

private theorem eval_eq_of_branchDest (Y : Finset ι) (x z : ι → Bool) :
    ∀ {n : ℕ} (P : Nodes ι Bool n) (u : {v : Fin n // v ∈ P.queriesIn Y}),
      P.eval (Y.piecewise x z) u.val =
        P.evalQueryTarget (Y.piecewise x z) (P.branchDest Y z u (x (P.queryVar Y u)))
  | 0, .empty, u => u.val.elim0
  | _, .node P step, ⟨v, hv⟩ => by
    induction v using Fin.lastCases with
    | last =>
      cases step with
      | sink c => exact (last_notMem_queriesIn_sink hv).elim
      | branch i next =>
        have hi : i ∈ Y := mem_of_last_mem_queriesIn_branch hv
        have hpiece : Y.piecewise x z i = x i := by simp [Finset.piecewise, hi]
        simpa only [branchDest, queryVar, Fin.lastCases_last, eval_node_last_branch, hpiece,
          eval_liftQuery] using eval_eq_of_follow Y x z P (next (x i))
    | cast u' =>
      simpa only [branchDest_node_castSucc, queryVar_node_castSucc, eval_node_castSucc,
        eval_liftQuery] using eval_eq_of_branchDest Y x z P ⟨u', mem_queriesIn_of_castSucc hv⟩

private theorem eval_query_eq_of_branchDest_eq {Y : Finset ι} {z₁ z₂ : ι → Bool}
    {n : ℕ} (P : Nodes ι Bool n)
    (hbd : P.branchDest Y z₁ = P.branchDest Y z₂) (x : ι → Bool) :
    ∀ (m : ℕ) (u : {v : Fin n // v ∈ P.queriesIn Y}),
      u.val.val = m → P.eval (Y.piecewise x z₁) u.val = P.eval (Y.piecewise x z₂) u.val := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro u hm
    rw [eval_eq_of_branchDest Y x z₁ P u, eval_eq_of_branchDest Y x z₂ P u]
    have hEq := congrFun (congrFun hbd u) (x (P.queryVar Y u))
    cases h1 : P.branchDest Y z₁ u (x (P.queryVar Y u)) with
    | inl b =>
      have h2 : P.branchDest Y z₂ u (x (P.queryVar Y u)) = Sum.inl b := hEq.symm.trans h1
      simp [h2, evalQueryTarget]
    | inr w =>
      have h2 : P.branchDest Y z₂ u (x (P.queryVar Y u)) = Sum.inr w := hEq.symm.trans h1
      have hlt : w.val.val < m := hm ▸ branchDest_val_lt Y z₁ P u _ h1
      simpa [h2, evalQueryTarget] using ih w.val.val hlt w rfl

private theorem eval_eq_of_follow_and_branchDest_eq {Y : Finset ι} {z₁ z₂ : ι → Bool}
    {n : ℕ} (P : Nodes ι Bool n) (v : Fin n)
    (hf : P.follow Y z₁ v = P.follow Y z₂ v)
    (hbd : P.branchDest Y z₁ = P.branchDest Y z₂) (x : ι → Bool) :
    P.eval (Y.piecewise x z₁) v = P.eval (Y.piecewise x z₂) v := by
  rw [eval_eq_of_follow Y x z₁ P v, eval_eq_of_follow Y x z₂ P v, ← hf]
  cases P.follow Y z₁ v with
  | inl b => rfl
  | inr u =>
    exact eval_query_eq_of_branchDest_eq P hbd x u.val.val u rfl

end Nodes

end BranchingProgram

/-! ### Nechiporuk's lemma and lower bounds for branching programs -/

open BranchingProgram

/-- Counting contracted transitions gives at most `(k + 2) ^ (2 * k + 1)` subfunctions on `Y`
when `P` has `k` nodes querying variables in `Y`. -/
theorem card_subfunctions_le_of_branchingProgram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : BranchingProgram ι Bool) (Y : Finset ι) :
    #(BitString.subfunctions P.eval Y) ≤
      (#(P.nodes.queriesIn Y) + 2) ^ (2 * #(P.nodes.queriesIn Y) + 1) := by
  classical
  let Q := {v : Fin P.size // v ∈ P.nodes.queriesIn Y}
  let Sig := (Bool ⊕ Q) × (Q → Bool → Bool ⊕ Q)
  let enc (z : ι → Bool) : Sig :=
    (P.nodes.follow Y z P.start, P.nodes.branchDest Y z)
  let evalSig (s : Sig) : (ι → Bool) → Bool :=
    if h : ∃ z, enc z = s then fun x => P.eval (Y.piecewise x h.choose) else fun _ => false
  have hsub : BitString.subfunctions P.eval Y ⊆ Finset.univ.image evalSig := by
    intro g hg
    obtain ⟨z, rfl⟩ := BitString.mem_subfunctions.mp hg
    refine Finset.mem_image.mpr ⟨enc z, Finset.mem_univ _, ?_⟩
    have hex : ∃ z', enc z' = enc z := ⟨z, rfl⟩
    have hEq := hex.choose_spec
    have hfol : P.nodes.follow Y hex.choose P.start = P.nodes.follow Y z P.start :=
      congrArg Prod.fst hEq
    have hbd : P.nodes.branchDest Y hex.choose = P.nodes.branchDest Y z :=
      congrArg Prod.snd hEq
    simp only [evalSig, hex, ↓reduceDIte]
    funext x
    exact Nodes.eval_eq_of_follow_and_branchDest_eq P.nodes P.start hfol hbd x
  have hcardSig : Fintype.card Sig =
      (#(P.nodes.queriesIn Y) + 2) ^ (2 * #(P.nodes.queriesIn Y) + 1) := by
    have hQ : Fintype.card Q = #(P.nodes.queriesIn Y) := Fintype.card_coe _
    have hSum : Fintype.card (Bool ⊕ Q) = #(P.nodes.queriesIn Y) + 2 := by
      rw [Fintype.card_sum, Fintype.card_bool, hQ, Nat.add_comm]
    simp only [Sig, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, hSum, hQ]
    rw [← pow_mul, mul_comm 2, ← pow_succ']
  calc #(BitString.subfunctions P.eval Y)
      ≤ #(Finset.univ.image evalSig) := Finset.card_le_card hsub
    _ ≤ #(Finset.univ : Finset Sig) := Finset.card_image_le
    _ = Fintype.card Sig := Finset.card_univ
    _ = _ := hcardSig

/-- Translating a lower bound `2 ^ r ≤ #(subfunctions P.eval Y)` into a query-count bound
using base-2 ceiling logarithms. -/
private theorem le_two_mul_queriesIn_add_one_mul_clog {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : BranchingProgram ι Bool) (Y : Finset ι) {r : ℕ}
    (hr : 2 ^ r ≤ #(BitString.subfunctions P.eval Y)) :
    r ≤ (2 * #(P.nodes.queriesIn Y) + 1) * Nat.clog 2 (r + 2) := by
  let k := #(P.nodes.queriesIn Y)
  change r ≤ (2 * k + 1) * Nat.clog 2 (r + 2)
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · exact Nat.zero_le _
  · have hclog1 : 1 ≤ Nat.clog 2 (r + 2) := by
      refine (Nat.lt_clog_iff_pow_lt one_lt_two).mpr ?_
      change 2 ^ 0 < r + 2
      omega
    rcases le_or_gt r k with hrk | hkr
    · calc r ≤ 2 * k + 1 := by omega
        _ = (2 * k + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (2 * k + 1) * Nat.clog 2 (r + 2) := Nat.mul_le_mul_left _ hclog1
    · have hk_clog : k + 2 ≤ 2 ^ Nat.clog 2 (r + 2) :=
        (show k + 2 ≤ r + 2 by omega).trans (Nat.le_pow_clog one_lt_two (r + 2))
      have hpow : 2 ^ r ≤ 2 ^ ((2 * k + 1) * Nat.clog 2 (r + 2)) := by
        calc 2 ^ r ≤ #(BitString.subfunctions P.eval Y) := hr
          _ ≤ (k + 2) ^ (2 * k + 1) := card_subfunctions_le_of_branchingProgram P Y
          _ ≤ (2 ^ Nat.clog 2 (r + 2)) ^ (2 * k + 1) := Nat.pow_le_pow_left hk_clog _
          _ = 2 ^ ((2 * k + 1) * Nat.clog 2 (r + 2)) := by rw [← pow_mul, Nat.mul_comm]
      exact (Nat.pow_le_pow_iff_right one_lt_two).mp hpow

/-- **Nechiporuk's bound for branching programs**, uniform-block form: if each of `#s` pairwise
disjoint blocks `Y i` has at least `2 ^ r` subfunctions under `P.eval`, then
`#s * r ≤ (2 * P.size + #s) * Nat.clog 2 (r + 2)`. -/
theorem card_mul_le_two_mul_size_add_mul_clog {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (P : BranchingProgram ι Bool) {s : Finset κ} {Y : κ → Finset ι}
    (hY : (s : Set κ).PairwiseDisjoint Y) {r : ℕ}
    (hr : ∀ i ∈ s, 2 ^ r ≤ #(BitString.subfunctions P.eval (Y i))) :
    #s * r ≤ (2 * P.size + #s) * Nat.clog 2 (r + 2) := by
  have hsum := Nodes.sum_card_queriesIn_le hY P.nodes
  calc #s * r = ∑ _i ∈ s, r := (Finset.sum_const _).symm
    _ ≤ ∑ i ∈ s, (2 * #(P.nodes.queriesIn (Y i)) + 1) * Nat.clog 2 (r + 2) :=
        Finset.sum_le_sum fun i hi => le_two_mul_queriesIn_add_one_mul_clog P (Y i) (hr i hi)
    _ = (∑ i ∈ s, (2 * #(P.nodes.queriesIn (Y i)) + 1)) * Nat.clog 2 (r + 2) :=
        (Finset.sum_mul _ _ _).symm
    _ = (2 * (∑ i ∈ s, #(P.nodes.queriesIn (Y i))) + #s) * Nat.clog 2 (r + 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ (2 * P.size + #s) * Nat.clog 2 (r + 2) := by gcongr

/-- The deterministic branching-program bound of [Jukna2012, Section 15.1, Theorem 15.1,
printed pp. 430–431] in integer-rounded form. The sum uses floor log in the numerator and
ceiling log with a shift of two in the denominator, so blocks with at most two subfunctions
contribute zero. Size counts all program nodes, including sinks. -/
theorem sum_log_div_le_three_mul_size {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (P : BranchingProgram ι Bool) {s : Finset κ} {Y : κ → Finset ι}
    (hY : (s : Set κ).PairwiseDisjoint Y) :
    ∑ i ∈ s, (Nat.log 2 #(BitString.subfunctions P.eval (Y i)) /
      Nat.clog 2 (Nat.log 2 #(BitString.subfunctions P.eval (Y i)) + 2)) ≤ 3 * P.size := by
  have hterm (i : κ) :
      Nat.log 2 #(BitString.subfunctions P.eval (Y i)) /
        Nat.clog 2 (Nat.log 2 #(BitString.subfunctions P.eval (Y i)) + 2) ≤
        3 * #(P.nodes.queriesIn (Y i)) := by
    let c := #(BitString.subfunctions P.eval (Y i))
    let k := #(P.nodes.queriesIn (Y i))
    change Nat.log 2 c / Nat.clog 2 (Nat.log 2 c + 2) ≤ 3 * k
    rcases Nat.eq_zero_or_pos k with hk | hk
    · have hcount : c ≤ 2 := by
        have h := card_subfunctions_le_of_branchingProgram P (Y i)
        change c ≤ (k + 2) ^ (2 * k + 1) at h
        simpa only [hk, Nat.reduceAdd, Nat.reduceMul, Nat.pow_one] using h
      have hlog : Nat.log 2 c ≤ 1 :=
        (Nat.log_mono_right hcount).trans (by decide)
      have hcases : Nat.log 2 c = 0 ∨ Nat.log 2 c = 1 := by omega
      rcases hcases with h | h <;> rw [h, hk] <;> decide
    · have hc : c ≠ 0 := by
        rw [Finset.card_ne_zero]
        exact ⟨fun x => P.eval ((Y i).piecewise x (fun _ => false)),
          BitString.mem_subfunctions.mpr ⟨fun _ => false, rfl⟩⟩
      have hmul := le_two_mul_queriesIn_add_one_mul_clog P (Y i) (Nat.pow_log_le_self 2 hc)
      change Nat.log 2 c ≤ (2 * k + 1) * Nat.clog 2 (Nat.log 2 c + 2) at hmul
      have hdiv : Nat.log 2 c / Nat.clog 2 (Nat.log 2 c + 2) ≤ 2 * k + 1 :=
        Nat.div_le_of_le_mul (by simpa only [Nat.mul_comm] using hmul)
      omega
  calc ∑ i ∈ s, _
      ≤ ∑ i ∈ s, 3 * #(P.nodes.queriesIn (Y i)) := Finset.sum_le_sum fun i _ => hterm i
    _ = 3 * (∑ i ∈ s, #(P.nodes.queriesIn (Y i))) := (Finset.mul_sum _ _ _).symm
    _ ≤ 3 * P.size := Nat.mul_le_mul_left _ (Nodes.sum_card_queriesIn_le hY P.nodes)

/-! ### `Ω(n² / log² n)` lower bound for element distinctness -/

/-- **Nechiporuk's branching program lower bound for element distinctness**: for `m ≤ 2 ^ t`, a
deterministic branching program deciding whether `m` blocks of `2 t` bits are pairwise distinct has
size `P.size` satisfying `m * (t * (m - 1)) ≤ (2 * P.size + m) * Nat.clog 2 (t * (m - 1) + 2)`
[Jukna2012, Section 15.1, Theorem 15.3, printed p. 432]. -/
theorem mul_le_size_of_branchingProgram_elementDistinctness {m t : ℕ} (hm : m ≤ 2 ^ t)
    {P : BranchingProgram (Fin (m * (t + t))) Bool}
    (hP : P.eval = Circuits.Boolean.elementDistinctness m (t + t)) :
    m * (t * (m - 1)) ≤ (2 * P.size + m) * Nat.clog 2 (t * (m - 1) + 2) := by
  have h := card_mul_le_two_mul_size_add_mul_clog P
    (s := Finset.univ) (Y := BitString.blockBits (t + t))
    (BitString.pairwiseDisjoint_blockBits (t + t)) (r := t * (m - 1)) fun i _ => by
      simpa only [hP] using Circuits.Boolean.two_pow_le_card_subfunctions_elementDistinctness hm i
  simpa only [Finset.card_univ, Fintype.card_fin] using h

/-- At `t = ⌈log₂ m⌉`, element distinctness on `m` blocks of `2 t` bits requires
`m * (t * (m - 1)) ≤ (2 * P.size + m) * Nat.clog 2 (t * (m - 1) + 2)`.
This is the finite inequality underlying the deterministic `Ω(n² / log² n)` bound
for this family of input lengths. -/
theorem mul_clog_le_size_of_branchingProgram_elementDistinctness {m : ℕ}
    {P : BranchingProgram (Fin (m * (Nat.clog 2 m + Nat.clog 2 m))) Bool}
    (hP : P.eval = Circuits.Boolean.elementDistinctness m (Nat.clog 2 m + Nat.clog 2 m)) :
    m * (Nat.clog 2 m * (m - 1)) ≤
      (2 * P.size + m) * Nat.clog 2 (Nat.clog 2 m * (m - 1) + 2) :=
  mul_le_size_of_branchingProgram_elementDistinctness (Nat.le_pow_clog one_lt_two m) hP

end Cslib.BranchingPrograms
