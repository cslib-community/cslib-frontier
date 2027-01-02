/-
Copyright (c) 2027 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.MachineLearning.UniformLearning.JuntaRestriction
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reducing exact `k`-junta learning to relevant-coordinate finding

Formalizes [O'Donnell, Lemma 6.37, p. 156][ODonnell2014] and
[O'Donnell, Exercise 6.31(c), p. 168][ODonnell2014], building on the constant tester and subcube
restriction sampler in `CslibFrontier.MachineLearning.UniformLearning.JuntaRestriction`. Native
multi-tape Turing machine (`ComputableInOWithOutput`) bounds live in
`CslibFrontier.MachineLearning.UniformLearning.JuntaReductionTime`.

Given any relevant-coordinate finder `find` succeeding on nonconstant `k'`-juntas (`1 ≤ k' ≤ k`)
with failure probability at most `δ / (3 * 2 ^ (k + 1))`, `juntaTreeLearner` builds a depth-`≤ k`
decision tree using disjoint sample blocks at the `2 ^ (k + 1) - 1` heap-indexed tree positions,
achieving exact `0`-error learning (`juntaTreeLearner_learns`). The breadth-first streaming
implementation `juntaTreeNodes` produces the exact same tree (`decodeHeapTree_juntaTreeNodes_eq`).

## Main definitions

* `Cslib.MachineLearning.UniformLearning.TreeNode`, `.TreeEntry`, `.JuntaConfig`, `.FindInput`,
  `.NodeActionResult`, `.BFSResult`: domain structures for the decision-tree reduction.
* `Cslib.MachineLearning.UniformLearning.juntaTreeNodes`, `.decodeHeapTree`,
  `.juntaTreeLearner`: heap-encoded breadth-first decision-tree learner (Lemma 6.37).

## Main results

* `Cslib.MachineLearning.UniformLearning.juntaTreeLearner_learns`,
  `.decodeHeapTree_juntaTreeNodes_eq`: Lemma 6.37 and Exercise 6.31(c).

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, §6.4, §6.6, Lemma 6.37 and Exercise 6.31,
  pp. 156, 167–168][ODonnell2014]
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open BitString Finset PACLearning Cslib.Probability Turing.MultiTapeTM
open Complexity.XORSAT
open scoped BigOperators Complexity.XORSAT.Dense

/-! ### Section 4: Lemma 6.37 & Exercise 6.31(c) — Decision-tree reduction -/

section DecisionTreeReduction

/-- Active node payload in a heap-encoded decision tree:
* `branchCoord = none`: leaf outputting `leafVal`,
* `branchCoord = some i`: internal node querying coordinate `i`. -/
structure TreeNode where
  /-- Leaf Boolean value (used when `branchCoord = none`). -/
  leafVal : Bool
  /-- Queried coordinate index (`none` for leaves). -/
  branchCoord : Option ℕ
  deriving DecidableEq

/-- Heap-encoded decision-tree entry: `none` for an unused slot beneath an ancestor leaf, or
`some node` for an active leaf or internal node. -/
abbrev TreeEntry := Option TreeNode

/-- Parameter bundle for the Lemma 6.37 decision-tree reduction. -/
structure JuntaConfig (π : Type) where
  /-- Finder-specific extra parameter (e.g., `m₁` for the MOS finder). -/
  param : π
  /-- Input dimension `n`. -/
  dim : ℕ
  /-- Target junta size `k`. -/
  juntaSize : ℕ
  /-- Number of restricted examples `m₀` consumed by `constTest` at each node. -/
  constSamples : ℕ
  /-- Number of restricted examples `M_find` consumed by `find` at each node. -/
  findSamples : ℕ

/-- Input bundle for a relevant-coordinate finder in the Lemma 6.37 reduction. -/
structure FindInput (π : Type) where
  /-- Finder-specific extra parameter. -/
  param : π
  /-- Restricted input dimension `n'`. -/
  dim : ℕ
  /-- Remaining junta size `k'`. -/
  juntaSize : ℕ
  /-- Labeled sample batch for the restricted function. -/
  rows : Dense.System

/-- Output of processing a single node in the Lemma 6.37 decision-tree reduction. -/
structure NodeActionResult where
  /-- Heap entry written for this node. -/
  entry : TreeEntry
  /-- Branch coordinate (`some i` to expand children, `none` for a leaf). -/
  branchCoord : Option ℕ

/-- Output of a single breadth-first queue step. -/
structure BFSResult where
  /-- Updated queue of path constraints for subsequent heap nodes. -/
  queue : List (Option PathConstraint)
  /-- Heap entry emitted at the current position. -/
  entry : TreeEntry

/-- Decode a 1-indexed heap list `nodes` into a `DecisionTree (Fin n) Bool` of depth at most `rem`
starting at heap index `u ≥ 1`. -/
@[expose] def decodeHeapTree (n : ℕ) (nodes : List TreeEntry) :
    ℕ → ℕ → DecisionTree (Fin n) Bool
  | 0, u =>
    match nodes[u - 1]? with
    | some (some ⟨b, none⟩) => .leaf b
    | _ => .leaf false
  | rem + 1, u =>
    match nodes[u - 1]? with
    | some (some ⟨b, none⟩) => .leaf b
    | some (some ⟨_, some i⟩) =>
      if h : i < n then
        .node ⟨i, h⟩ (decodeHeapTree n nodes rem (2 * u))
          (decodeHeapTree n nodes rem (2 * u + 1))
      else .leaf false
    | _ => .leaf false

/-- The decoded heap tree always has depth at most `rem`. -/
theorem depth_decodeHeapTree_le (n : ℕ) (nodes : List TreeEntry) (rem u : ℕ) :
    (decodeHeapTree n nodes rem u).depth ≤ rem := by
  induction rem generalizing u with
  | zero =>
    unfold decodeHeapTree
    cases nodes[u - 1]? with
    | none => simp
    | some e =>
      cases e with
      | none => simp
      | some node =>
        rcases node with ⟨b, oi⟩
        cases oi <;> simp
  | succ rem ih =>
    unfold decodeHeapTree
    cases nodes[u - 1]? with
    | none => simp
    | some e =>
      cases e with
      | none => simp
      | some node =>
        rcases node with ⟨b, oi⟩
        cases oi with
        | none => simp
        | some i =>
          simp only
          split_ifs
          · simp only [DecisionTree.depth_node]
            have h1 := ih (2 * u)
            have h2 := ih (2 * u + 1)
            omega
          · simp

/-- One node-processing step of the decision-tree reduction, parameterized by a relevant-coordinate
finder `find : FindInput π → Option ℕ`. -/
@[expose] def juntaNodeAction {π : Type} (find : FindInput π → Option ℕ)
    (cfg : JuntaConfig π) (ρ : PathConstraint) (B : Dense.System) : NodeActionResult :=
  let filt := filterRestriction cfg.dim ρ B
  match constTest (filt.take cfg.constSamples) with
  | some b => ⟨some ⟨b, none⟩, none⟩
  | none =>
    if cfg.juntaSize ≤ ρ.length then
      ⟨some ⟨false, none⟩, none⟩
    else
      let free := freeIndices cfg.dim ρ
      match find ⟨cfg.param, free.length, cfg.juntaSize - ρ.length,
          (filt.drop cfg.constSamples).take cfg.findSamples⟩ with
      | none => ⟨some ⟨false, none⟩, none⟩
      | some j =>
        match free[j]? with
        | none => ⟨some ⟨false, none⟩, none⟩
        | some i => ⟨some ⟨false, some i⟩, some i⟩

/-- Recursive depth-`≤ rem` decision-tree builder using 1-indexed heap blocks `blocks u`
(`1 ≤ u < 2 ^ (k + 1)`). -/
@[expose] def buildJuntaTree {π : Type} (find : FindInput π → Option ℕ)
    (cfg : JuntaConfig π) (blocks : ℕ → Dense.System) :
    ℕ → ℕ → PathConstraint → DecisionTree (Fin cfg.dim) Bool
  | 0, u, ρ =>
    match (juntaNodeAction find cfg ρ (blocks u)).entry with
    | some ⟨b, none⟩ => .leaf b
    | _ => .leaf false
  | rem + 1, u, ρ =>
    match juntaNodeAction find cfg ρ (blocks u) with
    | ⟨some ⟨b, none⟩, _⟩ => .leaf b
    | ⟨some ⟨_, some i⟩, some _⟩ =>
      if h : i < cfg.dim then
        .node ⟨i, h⟩
          (buildJuntaTree find cfg blocks rem (2 * u) (⟨i, false⟩ :: ρ))
          (buildJuntaTree find cfg blocks rem (2 * u + 1) (⟨i, true⟩ :: ρ))
      else .leaf false
    | _ => .leaf false

/-- Single breadth-first queue step corresponding to one heap block `B`. -/
@[expose] def bfsStep {π : Type} (find : FindInput π → Option ℕ)
    (cfg : JuntaConfig π) (q : List (Option PathConstraint)) (B : Dense.System) : BFSResult :=
  match q with
  | [] => ⟨[], none⟩
  | none :: qt => ⟨qt ++ [none, none], none⟩
  | some ρ :: qt =>
    match juntaNodeAction find cfg ρ B with
    | ⟨e, some i⟩ => ⟨qt ++ [some (⟨i, false⟩ :: ρ), some (⟨i, true⟩ :: ρ)], e⟩
    | ⟨e, none⟩ => ⟨qt ++ [none, none], e⟩

/-- Breadth-first streaming learner producing the heap-encoded tree entries for a list of
sample blocks. -/
@[expose] def juntaTreeNodes {π : Type} (find : FindInput π → Option ℕ)
    (cfg : JuntaConfig π) (blocks : List Dense.System) : List TreeEntry :=
  (blocks.foldl (fun acc B =>
    let res := bfsStep find cfg acc.1 B
    (res.queue, res.entry :: acc.2)) ([some []], [])).2.reverse

/-- Slice a flat labeled sample of length `(2 ^ (k + 1) - 1) * N_node` into 1-indexed heap blocks
of length `N_node`. -/
@[expose] def heapBlocks {n k N_node : ℕ}
    (e : LabeledSample (BitString n) Bool ((2 ^ (k + 1) - 1) * N_node)) :
    List Dense.System :=
  (List.range (2 ^ (k + 1) - 1)).map fun idx =>
    ((sampleSystem e).rows.drop (idx * N_node)).take N_node

/-- **The Lemma 6.37 decision-tree junta learner** [O'Donnell, p. 156][ODonnell2014]: runs the
breadth-first `juntaTreeNodes` algorithm on the `2 ^ (k + 1) - 1` disjoint blocks of `N_node`
examples, decodes the depth-`≤ k` decision tree, and evaluates it. -/
@[expose] def juntaTreeLearner {π : Type} (find : FindInput π → Option ℕ)
    (param : π) (n k m₀ M_find N_node : ℕ) :
    Learner (BitString n) Bool ((2 ^ (k + 1) - 1) * N_node) :=
  fun e =>
    let nodes := juntaTreeNodes find ⟨param, n, k, m₀, M_find⟩
      (heapBlocks (k := k) (N_node := N_node) e)
    (decodeHeapTree n nodes k 1).eval

private def heapPath {π : Type} (find : FindInput π → Option ℕ)
    (cfg : JuntaConfig π) (blocks : ℕ → Dense.System) : ℕ → Option PathConstraint
  | 0 => none
  | 1 => some []
  | u + 2 =>
    have : (u + 2) / 2 < u + 2 := by omega
    match heapPath find cfg blocks ((u + 2) / 2) with
    | none => none
    | some ρ =>
      match (juntaNodeAction find cfg ρ (blocks ((u + 2) / 2))).branchCoord with
      | none => none
      | some i => some (⟨i, decide ((u + 2) % 2 = 1)⟩ :: ρ)

private theorem heapPath_two_mul {π : Type} (find : FindInput π → Option ℕ)
    (cfg : JuntaConfig π) (blocks : ℕ → Dense.System) {u : ℕ} (hu : 1 ≤ u) :
    heapPath find cfg blocks (2 * u) =
      match heapPath find cfg blocks u with
      | none => none
      | some ρ =>
        match (juntaNodeAction find cfg ρ (blocks u)).branchCoord with
        | none => none
        | some i => some (⟨i, false⟩ :: ρ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hu
  have h2 : 2 * (1 + m) = 2 * m + 2 := by omega
  rw [h2, heapPath]
  have hdiv : (2 * m + 2) / 2 = 1 + m := by omega
  have hmod : (2 * m + 2) % 2 = 0 := by omega
  simp [hdiv, hmod]

private theorem heapPath_two_mul_add_one {π : Type} (find : FindInput π → Option ℕ)
    (cfg : JuntaConfig π) (blocks : ℕ → Dense.System) {u : ℕ} (hu : 1 ≤ u) :
    heapPath find cfg blocks (2 * u + 1) =
      match heapPath find cfg blocks u with
      | none => none
      | some ρ =>
        match (juntaNodeAction find cfg ρ (blocks u)).branchCoord with
        | none => none
        | some i => some (⟨i, true⟩ :: ρ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hu
  have h2 : 2 * (1 + m) + 1 = (2 * m + 1) + 2 := by omega
  rw [h2, heapPath]
  have hdiv : (2 * m + 1 + 2) / 2 = 1 + m := by omega
  have hmod : (2 * m + 1 + 2) % 2 = 1 := by omega
  simp [hdiv, hmod]

private def heapEntry {π : Type} (find : FindInput π → Option ℕ)
    (cfg : JuntaConfig π) (blocks : ℕ → Dense.System) (u : ℕ) : TreeEntry :=
  match heapPath find cfg blocks u with
  | none => none
  | some ρ => (juntaNodeAction find cfg ρ (blocks u)).entry

private theorem bfsFold_eq {π : Type} (find : FindInput π → Option ℕ)
    (cfg : JuntaConfig π) (blocks : ℕ → Dense.System) (L : List Dense.System)
    (t : ℕ) (acc₀ : List TreeEntry)
    (hL : ∀ j (hj : j < L.length), L[j] = blocks (t + 1 + j)) :
    L.foldl (fun acc B =>
      let res := bfsStep find cfg acc.1 B
      (res.queue, res.entry :: acc.2))
        (List.ofFn (fun j : Fin (t + 1) => heapPath find cfg blocks (t + 1 + j.val)), acc₀) =
      (List.ofFn (fun j : Fin (t + L.length + 1) =>
          heapPath find cfg blocks (t + L.length + 1 + j.val)),
        (List.ofFn (fun j : Fin L.length => heapEntry find cfg blocks (t + 1 + j.val))).reverse ++
          acc₀) := by
  induction L generalizing t acc₀ with
  | nil => simp
  | cons B rest ih =>
    have hB : B = blocks (t + 1) := by simpa using hL 0 (Nat.succ_pos _)
    have hq_append :
        List.ofFn (fun j : Fin t => heapPath find cfg blocks (t + 1 + (j.val + 1))) ++
          [heapPath find cfg blocks (2 * (t + 1)), heapPath find cfg blocks (2 * (t + 1) + 1)] =
          List.ofFn (fun j : Fin (t + 2) => heapPath find cfg blocks (t + 2 + j.val)) := by
      apply List.ext_getElem (by simp)
      intro j h1 h2
      rw [List.getElem_append, List.getElem_ofFn]
      by_cases hjt : j < t
      · simp only [List.length_ofFn, hjt, ↓reduceDIte, List.getElem_ofFn]
        congr 1
        omega
      · simp only [List.length_ofFn, hjt, ↓reduceDIte]
        have hj2 : j - t = 0 ∨ j - t = 1 := by
          simp at h2
          omega
        rcases hj2 with h0 | h1'
        · simp only [h0, List.getElem_cons_zero]
          congr 1
          omega
        · simp only [h1', List.getElem_cons_succ, List.getElem_cons_zero]
          congr 1
          omega
    have hstep :
        bfsStep find cfg
            (List.ofFn (fun j : Fin (t + 1) => heapPath find cfg blocks (t + 1 + j.val))) B =
          ⟨List.ofFn (fun j : Fin (t + 2) => heapPath find cfg blocks (t + 2 + j.val)),
            heapEntry find cfg blocks (t + 1)⟩ := by
      rw [List.ofFn_succ, hB]
      unfold bfsStep heapEntry
      have h0 : t + 1 + 0 = t + 1 := by omega
      simp only [Fin.val_zero, h0, Fin.val_succ]
      cases hp : heapPath find cfg blocks (t + 1) with
      | none =>
        have hc0 := heapPath_two_mul find cfg blocks (Nat.succ_pos t)
        have hc1 := heapPath_two_mul_add_one find cfg blocks (Nat.succ_pos t)
        simp only [hp, Nat.succ_eq_add_one] at hc0 hc1
        rw [← hq_append]
        simp only [hc0, hc1]
      | some ρ =>
        have hc0 := heapPath_two_mul find cfg blocks (Nat.succ_pos t)
        have hc1 := heapPath_two_mul_add_one find cfg blocks (Nat.succ_pos t)
        simp only [hp, Nat.succ_eq_add_one] at hc0 hc1
        rcases hact : juntaNodeAction find cfg ρ (blocks (t + 1)) with ⟨e, o⟩
        rw [hact] at hc0 hc1
        cases o with
        | none =>
          rw [← hq_append]
          simp only [hact, hc0, hc1]
        | some i =>
          rw [← hq_append]
          simp only [hact, hc0, hc1]
    simp only [List.foldl_cons, hstep]
    have hrest : ∀ j (hj : j < rest.length), rest[j] = blocks ((t + 1) + 1 + j) := by
      intro j hj
      have := hL (j + 1) (Nat.succ_lt_succ hj)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    rw [ih (t + 1) (heapEntry find cfg blocks (t + 1) :: acc₀) hrest]
    refine Prod.ext ?_ ?_
    · dsimp only
      apply List.ext_getElem (by
        simp [List.length_cons]
        omega)
      intro j _ _
      simp only [List.getElem_ofFn]
      congr 1
      simp [List.length_cons]
      omega
    · dsimp only
      rw [List.length_cons, List.ofFn_succ, List.reverse_cons, List.append_assoc]
      congr 2
      apply List.ext_getElem (by simp)
      intro j _ _
      simp only [List.getElem_ofFn, Fin.val_succ]
      congr 1
      omega

private theorem juntaNodeAction_branchCoord_of_entry {π : Type} (find : FindInput π → Option ℕ)
    (cfg : JuntaConfig π) (ρ : PathConstraint) (B : Dense.System) :
    (∀ b, (juntaNodeAction find cfg ρ B).entry = some ⟨b, none⟩ →
      (juntaNodeAction find cfg ρ B).branchCoord = none) ∧
    (∀ b i, (juntaNodeAction find cfg ρ B).entry = some ⟨b, some i⟩ →
      (juntaNodeAction find cfg ρ B).branchCoord = some i) := by
  dsimp only [juntaNodeAction]
  cases constTest ((filterRestriction cfg.dim ρ B).take cfg.constSamples) with
  | some b => simp
  | none =>
    dsimp only
    split_ifs
    · simp
    · cases find ⟨cfg.param, (freeIndices cfg.dim ρ).length, cfg.juntaSize - ρ.length,
        ((filterRestriction cfg.dim ρ B).drop cfg.constSamples).take cfg.findSamples⟩ with
      | none => simp
      | some j =>
        dsimp only
        cases (freeIndices cfg.dim ρ)[j]? with
        | none => simp
        | some i => simp

/-- **BFS-to-recursion equivalence**: decoding the heap list produced by `juntaTreeNodes` recovers
the exact recursive decision tree `buildJuntaTree`. -/
theorem decodeHeapTree_juntaTreeNodes_eq {π : Type}
    (find : FindInput π → Option ℕ) (cfg : JuntaConfig π)
    (blocks : ℕ → Dense.System) (blockList : List Dense.System)
    (hlen : 2 ^ (cfg.juntaSize + 1) - 1 ≤ blockList.length)
    (hL : ∀ j (hj : j < blockList.length), blockList[j] = blocks (j + 1)) :
    decodeHeapTree cfg.dim (juntaTreeNodes find cfg blockList) cfg.juntaSize 1 =
      buildJuntaTree find cfg blocks cfg.juntaSize 1 [] := by
  have hnodes : juntaTreeNodes find cfg blockList =
      List.ofFn (fun j : Fin blockList.length => heapEntry find cfg blocks (j.val + 1)) := by
    unfold juntaTreeNodes
    have hinit : List.ofFn (fun j : Fin 1 => heapPath find cfg blocks (0 + 1 + j.val)) =
        [some []] := by
      rw [List.ofFn_succ, List.ofFn_zero]
      simp [heapPath]
    have hfold := bfsFold_eq find cfg blocks blockList 0 []
      (fun j hj => by simpa [Nat.add_comm] using hL j hj)
    rw [hinit] at hfold
    rw [hfold]
    simp only [List.append_nil, List.reverse_reverse]
    apply List.ext_getElem (by simp)
    intro j _ _
    simp only [List.getElem_ofFn]
    congr 1
    omega
  have hget : ∀ u, 1 ≤ u → u ≤ blockList.length →
      (juntaTreeNodes find cfg blockList)[u - 1]? = some (heapEntry find cfg blocks u) := by
    intro u hu hle
    rw [hnodes, List.getElem?_ofFn]
    have hlt : u - 1 < blockList.length := by omega
    simp only [hlt, ↓reduceDIte, Nat.sub_add_cancel hu]
  have hrec : ∀ (rem u : ℕ) (ρ : PathConstraint), 1 ≤ u →
      (u + 1) * 2 ^ rem - 1 ≤ blockList.length →
      heapPath find cfg blocks u = some ρ →
      decodeHeapTree cfg.dim (juntaTreeNodes find cfg blockList) rem u =
        buildJuntaTree find cfg blocks rem u ρ := by
    intro rem
    induction rem with
    | zero =>
      intro u ρ hu hbound hp
      have hule : u ≤ blockList.length := by
        simp at hbound
        omega
      simp only [decodeHeapTree, buildJuntaTree, hget u hu hule, heapEntry, hp]
      cases (juntaNodeAction find cfg ρ (blocks u)).entry with
      | none => rfl
      | some node =>
        rcases node with ⟨b, oi⟩
        cases oi <;> rfl
    | succ rem ih =>
      intro u ρ hu hbound hp
      have hule : u ≤ blockList.length := by
        have h1 : u + 1 ≤ (u + 1) * 2 ^ (rem + 1) :=
          Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
        omega
      simp only [decodeHeapTree, buildJuntaTree, hget u hu hule, heapEntry, hp]
      obtain ⟨_, hsome⟩ := juntaNodeAction_branchCoord_of_entry find cfg ρ (blocks u)
      rcases hact : juntaNodeAction find cfg ρ (blocks u) with ⟨e, o⟩
      cases e with
      | none => simp
      | some node =>
        rcases node with ⟨b, oi⟩
        cases oi with
        | none => simp
        | some i =>
          have ho : o = some i := by simpa [hact] using hsome b i
          subst ho
          simp only
          split_ifs with hlt
          · have hb0 : (2 * u + 1) * 2 ^ rem - 1 ≤ blockList.length := by
              have h1 : (2 * u + 1) * 2 ^ rem ≤ (2 * (u + 1)) * 2 ^ rem :=
                Nat.mul_le_mul_right _ (by omega)
              have h2 : (2 * (u + 1)) * 2 ^ rem = (u + 1) * 2 ^ (rem + 1) := by
                rw [pow_succ]
                ring
              omega
            have hb1 : (2 * u + 1 + 1) * 2 ^ rem - 1 ≤ blockList.length := by
              have : (2 * u + 1 + 1) * 2 ^ rem = (u + 1) * 2 ^ (rem + 1) := by
                rw [pow_succ]
                ring
              omega
            have hp0 : heapPath find cfg blocks (2 * u) = some (⟨i, false⟩ :: ρ) := by
              simp only [heapPath_two_mul find cfg blocks hu, hp, hact]
            have hp1 : heapPath find cfg blocks (2 * u + 1) = some (⟨i, true⟩ :: ρ) := by
              simp only [heapPath_two_mul_add_one find cfg blocks hu, hp, hact]
            rw [ih (2 * u) _ (by omega) hb0 hp0, ih (2 * u + 1) _ (by omega) hb1 hp1]
          · rfl
  have hb : (1 + 1) * 2 ^ cfg.juntaSize - 1 ≤ blockList.length := by
    have : (1 + 1) * 2 ^ cfg.juntaSize = 2 ^ (cfg.juntaSize + 1) := by
      rw [pow_succ]
      ring
    omega
  exact hrec cfg.juntaSize 1 [] le_rfl hb (by simp [heapPath])

private def subtreeNodes : ℕ → ℕ → Finset ℕ
  | 0, u => {u}
  | rem + 1, u => insert u (subtreeNodes rem (2 * u) ∪ subtreeNodes rem (2 * u + 1))

private theorem mem_subtreeNodes_bounds {rem u v : ℕ} (hv : v ∈ subtreeNodes rem u) :
    ∃ d ≤ rem, u * 2 ^ d ≤ v ∧ v < (u + 1) * 2 ^ d := by
  induction rem generalizing u with
  | zero =>
    simp only [subtreeNodes, Finset.mem_singleton] at hv
    exact ⟨0, le_rfl, by omega, by omega⟩
  | succ rem ih =>
    simp only [subtreeNodes, Finset.mem_insert, Finset.mem_union] at hv
    rcases hv with rfl | h0 | h1
    · exact ⟨0, Nat.zero_le _, by simp, by simp⟩
    · obtain ⟨d, hd, hlo, hhi⟩ := ih h0
      refine ⟨d + 1, Nat.succ_le_succ hd, ?_, ?_⟩
      · rw [pow_succ]
        nlinarith
      · rw [pow_succ]
        nlinarith
    · obtain ⟨d, hd, hlo, hhi⟩ := ih h1
      refine ⟨d + 1, Nat.succ_le_succ hd, ?_, ?_⟩
      · rw [pow_succ]
        nlinarith
      · rw [pow_succ]
        nlinarith

private theorem subtreeNodes_disjoint {rem u : ℕ} (hu : 1 ≤ u) :
    Disjoint (subtreeNodes rem (2 * u)) (subtreeNodes rem (2 * u + 1)) ∧
    u ∉ subtreeNodes rem (2 * u) ∧ u ∉ subtreeNodes rem (2 * u + 1) := by
  refine ⟨Finset.disjoint_left.mpr fun v h1 h2 => ?_, ?_, ?_⟩
  · obtain ⟨d₁, _, hlo₁, hhi₁⟩ := mem_subtreeNodes_bounds h1
    obtain ⟨d₂, _, hlo₂, hhi₂⟩ := mem_subtreeNodes_bounds h2
    rcases lt_trichotomy d₁ d₂ with hlt | rfl | hgt
    · have hpow : 2 ^ (d₁ + 1) ≤ 2 ^ d₂ := Nat.pow_le_pow_right (by decide) hlt
      have h1 : (2 * u + 1) * 2 ^ d₁ ≤ (2 * u) * 2 ^ (d₁ + 1) := by
        rw [pow_succ]
        nlinarith
      have h2 : (2 * u) * 2 ^ (d₁ + 1) ≤ (2 * u + 1) * 2 ^ d₂ := by nlinarith
      omega
    · omega
    · have hpow : 2 ^ (d₂ + 1) ≤ 2 ^ d₁ := Nat.pow_le_pow_right (by decide) hgt
      have h1 : (2 * u + 1 + 1) * 2 ^ d₂ ≤ (2 * u) * 2 ^ (d₂ + 1) := by
        rw [pow_succ]
        nlinarith
      have h2 : (2 * u) * 2 ^ (d₂ + 1) ≤ (2 * u) * 2 ^ d₁ := Nat.mul_le_mul_left _ hpow
      omega
  · intro h
    obtain ⟨d, _, hlo, _⟩ := mem_subtreeNodes_bounds h
    have hp : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    nlinarith
  · intro h
    obtain ⟨d, _, hlo, _⟩ := mem_subtreeNodes_bounds h
    have hp : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    nlinarith

private theorem card_subtreeNodes_succ {rem u : ℕ} (hu : 1 ≤ u) :
    #(subtreeNodes (rem + 1) u) =
      1 + #(subtreeNodes rem (2 * u)) + #(subtreeNodes rem (2 * u + 1)) := by
  obtain ⟨hdisj, hn0, hn1⟩ := subtreeNodes_disjoint (rem := rem) hu
  have hnu : u ∉ subtreeNodes rem (2 * u) ∪ subtreeNodes rem (2 * u + 1) := by
    simp [hn0, hn1]
  rw [subtreeNodes, Finset.card_insert_of_notMem hnu, Finset.card_union_of_disjoint hdisj]
  omega

private theorem card_subtreeNodes {rem u : ℕ} (hu : 1 ≤ u) :
    #(subtreeNodes rem u) = 2 ^ (rem + 1) - 1 := by
  induction rem generalizing u with
  | zero => simp [subtreeNodes]
  | succ rem ih =>
    rw [card_subtreeNodes_succ hu, ih (by omega), ih (by omega)]
    have hpow : 1 ≤ 2 ^ (rem + 1) := Nat.one_le_two_pow
    rw [pow_succ]
    omega

private theorem buildJuntaTree_congr_subtree {π : Type}
    (find : FindInput π → Option ℕ) (cfg : JuntaConfig π)
    {blocks₁ blocks₂ : ℕ → Dense.System} {rem u : ℕ} {ρ : PathConstraint}
    (h : ∀ v ∈ subtreeNodes rem u, blocks₁ v = blocks₂ v) :
    buildJuntaTree find cfg blocks₁ rem u ρ = buildJuntaTree find cfg blocks₂ rem u ρ := by
  induction rem generalizing u ρ with
  | zero =>
    have hu : blocks₁ u = blocks₂ u := h u (by simp [subtreeNodes])
    simp only [buildJuntaTree, hu]
  | succ rem ih =>
    have hu : blocks₁ u = blocks₂ u := h u (by simp [subtreeNodes])
    have h0 : ∀ v ∈ subtreeNodes rem (2 * u), blocks₁ v = blocks₂ v :=
      fun v hv => h v (by simp [subtreeNodes, hv])
    have h1 : ∀ v ∈ subtreeNodes rem (2 * u + 1), blocks₁ v = blocks₂ v :=
      fun v hv => h v (by simp [subtreeNodes, hv])
    simp only [buildJuntaTree, hu]
    rcases juntaNodeAction find cfg ρ (blocks₂ u) with ⟨e, o⟩
    cases e with
    | none => rfl
    | some node =>
      rcases node with ⟨b, oi⟩
      cases oi with
      | none => rfl
      | some i =>
        cases o with
        | none => rfl
        | some _ =>
          dsimp only
          split_ifs
          · rw [ih h0, ih h1]
          · rfl

/-- Restricting a uniform tuple of `N` bit strings along an injection `φ : Fin M ↪ Fin N`
preserves uniform distribution on `Fin M → BitString n`. -/
theorem uniform_restrict_block_eq {n M N : ℕ} (φ : Fin M ↪ Fin N)
    (E : Set (Fin M → BitString n)) :
    ((PMF.uniformOfFintype (Fin N → BitString n)).toOuterMeasure
      {x | (fun j => x (φ j)) ∈ E}).toReal =
      ((PMF.uniformOfFintype (Fin M → BitString n)).toOuterMeasure E).toReal := by
  classical
  rw [PMF.toOuterMeasure_uniformOfFintype_toReal, PMF.toOuterMeasure_uniformOfFintype_toReal]
  let A : Finset (Fin N) := Finset.univ.image φ
  let C : Finset (Fin N) := Aᶜ
  let splitEquiv : (Fin N → BitString n) ≃ (Fin M → BitString n) × (C → BitString n) :=
    { toFun := fun x => (fun j => x (φ j), fun c => x c.val)
      invFun := fun ⟨yA, yC⟩ t =>
        if hA : ∃ j : Fin M, φ j = t then yA hA.choose
        else yC ⟨t, Finset.mem_compl.mpr fun hm => by
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
          exact hA ⟨j, hj⟩⟩
      left_inv := fun x => by
        funext t
        by_cases hA : ∃ j : Fin M, φ j = t
        · simp only [hA, ↓reduceDIte, hA.choose_spec]
        · simp only [hA, ↓reduceDIte]
      right_inv := fun ⟨yA, yC⟩ => by
        refine Prod.ext (funext fun j => ?_) (funext fun c => ?_)
        · have hA : ∃ j' : Fin M, φ j' = φ j := ⟨j, rfl⟩
          have hch : hA.choose = j := φ.injective hA.choose_spec
          simp only [hA, ↓reduceDIte, hch]
        · have hnot : ¬∃ j : Fin M, φ j = c.val := by
            rintro ⟨j, hj⟩
            exact Finset.mem_compl.mp c.property (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
          simp only [hnot, ↓reduceDIte, Subtype.coe_eta] }
  let S : Finset (Fin N → BitString n) := Finset.univ.filter fun x => (fun j => x (φ j)) ∈ E
  let Efin : Finset (Fin M → BitString n) := Finset.univ.filter (· ∈ E)
  let subEquiv : {x // x ∈ S} ≃ {y // y ∈ Efin} × (C → BitString n) :=
    { toFun := fun ⟨x, hx⟩ =>
        (⟨(splitEquiv x).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩⟩,
         (splitEquiv x).2)
      invFun := fun ⟨⟨yA, hyA⟩, yC⟩ =>
        ⟨splitEquiv.symm (yA, yC), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have h : (splitEquiv (splitEquiv.symm (yA, yC))).1 = yA :=
            congrArg Prod.fst (splitEquiv.apply_symm_apply (yA, yC))
          simpa [splitEquiv] using h.symm ▸ (Finset.mem_filter.mp hyA).2⟩⟩
      left_inv := fun ⟨x, _⟩ => Subtype.ext (splitEquiv.symm_apply_apply x)
      right_inv := fun ⟨⟨yA, _⟩, yC⟩ => by
        have h := splitEquiv.apply_symm_apply (yA, yC)
        exact Prod.ext (Subtype.ext (congrArg Prod.fst h))
          (congrArg (Prod.snd : (Fin M → BitString n) × _ → _) h) }
  have hcardAll : Fintype.card (Fin N → BitString n) =
      Fintype.card (Fin M → BitString n) * Fintype.card (C → BitString n) := by
    rw [Fintype.card_congr splitEquiv, Fintype.card_prod]
  have hcardS : #S = #Efin * Fintype.card (C → BitString n) := by
    rw [← Fintype.card_coe, Fintype.card_congr subEquiv, Fintype.card_prod, Fintype.card_coe]
  have hS_eq : #{x : Fin N → BitString n | x ∈ {y | (fun j => y (φ j)) ∈ E}} = #S := rfl
  have hE_eq : #{y : Fin M → BitString n | y ∈ E} = #Efin := rfl
  rw [hS_eq, hE_eq, hcardS, hcardAll]
  push_cast
  have hposC : (Fintype.card (C → BitString n) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact mul_div_mul_right _ _ hposC

private theorem uniform_split_bad_le {n N : ℕ} {α : Type*} (S : Finset (Fin N))
    (choice : (S → BitString n) → Option α) (E : α → Set (Fin N → BitString n))
    (hindep : ∀ a x y, (∀ t ∉ S, x t = y t) → (x ∈ E a ↔ y ∈ E a))
    {p : ℝ} (hp : 0 ≤ p)
    (hE : ∀ a, ((PMF.uniformOfFintype (Fin N → BitString n)).toOuterMeasure (E a)).toReal ≤ p) :
    ((PMF.uniformOfFintype (Fin N → BitString n)).toOuterMeasure
      {x | ∃ a, choice (fun s : S => x s.val) = some a ∧ x ∈ E a}).toReal ≤ p := by
  classical
  rw [PMF.toOuterMeasure_uniformOfFintype_toReal]
  let C : Finset (Fin N) := Sᶜ
  let combine (xS : S → BitString n) (xC : C → BitString n) : Fin N → BitString n :=
    fun t => if ht : t ∈ S then xS ⟨t, ht⟩ else xC ⟨t, Finset.mem_compl.mpr ht⟩
  let splitEquiv : (Fin N → BitString n) ≃ (S → BitString n) × (C → BitString n) :=
    { toFun := fun x => (fun s => x s.val, fun c => x c.val)
      invFun := fun ⟨xS, xC⟩ => combine xS xC
      left_inv := fun x => by
        funext t
        by_cases ht : t ∈ S <;> simp [combine, ht]
      right_inv := fun ⟨xS, xC⟩ => Prod.ext (funext fun s => by simp [combine, s.property])
        (funext fun c => by simp [combine, Finset.mem_compl.mp c.property]) }
  let Total : Finset (Fin N → BitString n) :=
    Finset.univ.filter fun x => ∃ a, choice (fun s : S => x s.val) = some a ∧ x ∈ E a
  let Slice (xS : S → BitString n) : Finset (C → BitString n) :=
    Finset.univ.filter fun xC => ∃ a, choice xS = some a ∧ combine xS xC ∈ E a
  have hsum_split (P : (Fin N → BitString n) → Prop) [DecidablePred P] :
      #{x | P x} = ∑ xS : S → BitString n, ∑ xC : C → BitString n,
        if P (combine xS xC) then 1 else 0 := by
    calc #{x | P x} = ∑ x, if P x then 1 else 0 := by simp
      _ = ∑ q : (S → BitString n) × (C → BitString n), if P (combine q.1 q.2) then 1 else 0 :=
          Fintype.sum_equiv splitEquiv _ _ fun x => by
            dsimp only [splitEquiv, Equiv.coe_fn_mk]
            simp only [show combine (fun s : S => x s.val) (fun c : C => x c.val) = x from
              splitEquiv.symm_apply_apply x]
      _ = _ := Fintype.sum_prod_type _
  have hcardTotal : #Total = ∑ xS : S → BitString n, #(Slice xS) := by
    refine (hsum_split _).trans (Finset.sum_congr rfl fun xS _ => ?_)
    simp only [Slice, Finset.card_filter]
    refine Finset.sum_congr rfl fun xC _ => ?_
    have hfst : (fun s : S => combine xS xC s.val) = xS :=
      funext fun s => by simp [combine, s.property]
    simp [hfst]
  have hcardAll : Fintype.card (Fin N → BitString n) =
      Fintype.card (S → BitString n) * Fintype.card (C → BitString n) := by
    rw [Fintype.card_congr splitEquiv, Fintype.card_prod]
  have hslice_bound (xS : S → BitString n) :
      (#(Slice xS) : ℝ) ≤ p * (Fintype.card (C → BitString n) : ℝ) := by
    cases hch : choice xS with
    | none =>
      have hemp : Slice xS = ∅ := by
        ext xC
        simp [Slice, hch]
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg hp (Nat.cast_nonneg _)
    | some a =>
      have hEa := hE a
      rw [PMF.toOuterMeasure_uniformOfFintype_toReal] at hEa
      have hcardE : #{x : Fin N → BitString n | x ∈ E a} =
          Fintype.card (S → BitString n) * #(Slice xS) := by
        refine (hsum_split (· ∈ E a)).trans ?_
        have hconst : ∀ xS' : S → BitString n,
            (∑ xC : C → BitString n, if combine xS' xC ∈ E a then 1 else 0) = #(Slice xS) := by
          intro xS'
          simp only [Slice, hch, Option.some.injEq, exists_eq_left', Finset.card_filter]
          refine Finset.sum_congr rfl fun xC _ => ?_
          simp [hindep a (combine xS' xC) (combine xS xC) fun t ht => by simp [combine, ht]]
        simp [hconst]
      rw [hcardE, hcardAll] at hEa
      push_cast at hEa
      have hposS : (Fintype.card (S → BitString n) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [mul_div_mul_left _ _ hposS,
        div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)] at hEa
      exact hEa
  have hT_eq : #{x : Fin N → BitString n |
      ∃ a, choice (fun s : S => x s.val) = some a ∧ x ∈ E a} = #Total := rfl
  simp only [Set.mem_ofPred_eq]
  rw [hT_eq, hcardTotal, hcardAll]
  push_cast
  have hsum : (∑ xS : S → BitString n, (#(Slice xS) : ℝ)) ≤
      (Fintype.card (S → BitString n) : ℝ) * (p * (Fintype.card (C → BitString n) : ℝ)) :=
    (Finset.sum_le_sum fun xS _ => hslice_bound xS).trans_eq (by simp)
  rw [div_le_iff₀ (by positivity)]
  linarith

/-! ### Private block-indexing and bad-event helpers for Lemma 6.37 -/

private def heapBlockEmb (k N_node u : ℕ) (hu1 : 1 ≤ u) (hu2 : u ≤ 2 ^ (k + 1) - 1) :
    Fin N_node ↪ Fin ((2 ^ (k + 1) - 1) * N_node) :=
  ⟨fun t => ⟨(u - 1) * N_node + t.val, by
      have hmul : (u - 1 + 1) * N_node ≤ (2 ^ (k + 1) - 1) * N_node :=
        Nat.mul_le_mul_right N_node (by omega)
      nlinarith [t.isLt]⟩,
   fun a b hab => Fin.ext (by
     have := congrArg Fin.val hab
     dsimp only at this
     omega)⟩

private def heapBlockAt {n : ℕ} (k N_node u : ℕ)
    (x : Fin ((2 ^ (k + 1) - 1) * N_node) → BitString n) : Fin N_node → BitString n :=
  if h : 1 ≤ u ∧ u ≤ 2 ^ (k + 1) - 1 then fun t => x (heapBlockEmb k N_node u h.1 h.2 t)
  else fun _ _ => false

private def heapBlockSys {n : ℕ} (k N_node : ℕ) (f : BitString n → Bool)
    (x : Fin ((2 ^ (k + 1) - 1) * N_node) → BitString n) (u : ℕ) : Dense.System :=
  (sampleSystem (examples f (heapBlockAt k N_node u x))).rows

private def subcubeErrSet {π : Type} (find : FindInput π → Option ℕ) (cfg : JuntaConfig π)
    (N_node : ℕ) (f : BitString cfg.dim → Bool) (rem u : ℕ) (ρ : PathConstraint)
    (P : Finset (Fin cfg.dim)) (z : BitString cfg.dim) :
    Set (Fin ((2 ^ (cfg.juntaSize + 1) - 1) * N_node) → BitString cfg.dim) :=
  {x | ∃ w : BitString cfg.dim, (∀ i ∈ P, w i = z i) ∧
    (buildJuntaTree find cfg (heapBlockSys cfg.juntaSize N_node f x) rem u ρ).eval w ≠ f w}

private def badHitsSet {n : ℕ} (k N_node u M : ℕ) (P : Finset (Fin n)) (z : BitString n) :
    Set (Fin ((2 ^ (k + 1) - 1) * N_node) → BitString n) :=
  {x | (hitsList P z (heapBlockAt k N_node u x)).length < M}

private def badConstSet {n : ℕ} (k N_node u m₀ : ℕ) (f : BitString n → Bool)
    (P : Finset (Fin n)) (z : BitString n) :
    Set (Fin ((2 ^ (k + 1) - 1) * N_node) → BitString n) :=
  {x | ∃ h : m₀ ≤ (hitsList P z (heapBlockAt k N_node u x)).length,
    constTest (sampleSystem (examples (subcubeRestrict P z f) (fun j : Fin m₀ =>
      (hitsList P z (heapBlockAt k N_node u x))[j.val]'(lt_of_lt_of_le j.isLt h)))).rows ≠ none}

private def badFindSet {π : Type} (find : FindInput π → Option ℕ) (cfg : JuntaConfig π)
    (N_node u : ℕ) (f : BitString cfg.dim → Bool)
    (P : Finset (Fin cfg.dim)) (z : BitString cfg.dim) :
    Set (Fin ((2 ^ (cfg.juntaSize + 1) - 1) * N_node) → BitString cfg.dim) :=
  {x | ∃ h : cfg.constSamples + cfg.findSamples ≤
      (hitsList P z (heapBlockAt cfg.juntaSize N_node u x)).length,
    match find ⟨cfg.param, cfg.dim - #P, cfg.juntaSize - #P,
        (sampleSystem (examples (subcubeRestrict P z f) (fun j : Fin cfg.findSamples =>
          (hitsList P z (heapBlockAt cfg.juntaSize N_node u x))[cfg.constSamples + j.val]'(by
            have := j.isLt
            omega)))).rows⟩ with
    | some j => ¬∃ hj : j < cfg.dim - #P,
        influence ⟨j, hj⟩ (fun y => signVal (subcubeRestrict P z f y)) ≠ 0
    | none => True}

private theorem heapBlocks_getElem_eq_heapBlockSys {n k N_node : ℕ} (f : BitString n → Bool)
    (x : Fin ((2 ^ (k + 1) - 1) * N_node) → BitString n) (j : ℕ)
    (hj : j < (heapBlocks (k := k) (N_node := N_node) (examples f x)).length) :
    (heapBlocks (k := k) (N_node := N_node) (examples f x))[j] =
      heapBlockSys k N_node f x (j + 1) := by
  have hjlt : j < 2 ^ (k + 1) - 1 := by simpa [heapBlocks] using hj
  have hcond : 1 ≤ j + 1 ∧ j + 1 ≤ 2 ^ (k + 1) - 1 := ⟨by omega, by omega⟩
  simp only [heapBlocks, List.getElem_map, List.getElem_range, heapBlockSys, heapBlockAt,
    hcond, and_self, ↓reduceDIte]
  apply List.ext_getElem
  · simp only [sampleSystem, List.length_take, List.length_drop, List.length_ofFn]
    have hmul : (j + 1) * N_node ≤ (2 ^ (k + 1) - 1) * N_node :=
      Nat.mul_le_mul_right N_node (by omega)
    have : j * N_node + N_node = (j + 1) * N_node := by ring
    omega
  · intro t h1 h2
    simp only [sampleSystem, List.getElem_take, List.getElem_drop, List.getElem_ofFn,
      examples_apply, heapBlockEmb, Function.Embedding.coeFn_mk, Nat.add_sub_cancel]

private theorem heapBlockSys_congr_of_ne {n k N_node u v : ℕ} (f : BitString n → Bool)
    (hu1 : 1 ≤ u) (hu2 : u ≤ 2 ^ (k + 1) - 1) (hvu : v ≠ u)
    {x y : Fin ((2 ^ (k + 1) - 1) * N_node) → BitString n}
    (hxy : ∀ t ∉ Finset.univ.image (heapBlockEmb k N_node u hu1 hu2), x t = y t) :
    heapBlockSys k N_node f x v = heapBlockSys k N_node f y v := by
  dsimp only [heapBlockSys, heapBlockAt]
  split_ifs with h
  · have hfun : (fun t : Fin N_node => x (heapBlockEmb k N_node v h.1 h.2 t)) =
        (fun t : Fin N_node => y (heapBlockEmb k N_node v h.1 h.2 t)) := by
      funext t
      apply hxy
      intro hmem
      obtain ⟨t', _, ht'⟩ := Finset.mem_image.mp hmem
      have hv_eq : (u - 1) * N_node + t'.val = (v - 1) * N_node + t.val := congrArg Fin.val ht'
      rcases lt_or_gt_of_ne (show u - 1 ≠ v - 1 by omega) with hlt | hgt
      · have := Nat.mul_le_mul_right N_node hlt
        nlinarith [t'.isLt]
      · have := Nat.mul_le_mul_right N_node hgt
        nlinarith [t.isLt]
    rw [hfun]
  · rfl

private theorem const_subcube_error_le {π : Type} (find : FindInput π → Option ℕ)
    (cfg : JuntaConfig π) {N_node rem u : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hm₀_pos : 1 ≤ cfg.constSamples) (hN_pos : 1 ≤ N_node)
    (hN_hits : 2 * 2 ^ cfg.juntaSize * (cfg.constSamples + cfg.findSamples) ≤ N_node)
    (htail_le : Real.exp (-(N_node : ℝ) / (2 * (4 : ℝ) ^ cfg.juntaSize)) ≤
      δ / (3 * (2 : ℝ) ^ (cfg.juntaSize + 1)))
    {f : BitString cfg.dim → Bool} {ρ : PathConstraint}
    {P : Finset (Fin cfg.dim)} {z : BitString cfg.dim}
    (hu : 1 ≤ u) (hule : u ≤ 2 ^ (cfg.juntaSize + 1) - 1) (hρ : PathRepresents ρ P z)
    (hP : #P ≤ cfg.juntaSize) {b : Bool} (hb : ∀ y, subcubeRestrict P z f y = b) :
    ((PMF.uniformOfFintype (Fin ((2 ^ (cfg.juntaSize + 1) - 1) * N_node) →
      BitString cfg.dim)).toOuterMeasure (subcubeErrSet find cfg N_node f rem u ρ P z)).toReal ≤
      (#(subtreeNodes rem u) : ℝ) * (δ / (2 : ℝ) ^ (cfg.juntaSize + 1)) := by
  have hsub : subcubeErrSet find cfg N_node f rem u ρ P z ⊆
      badHitsSet cfg.juntaSize N_node u cfg.constSamples P z := by
    intro x hx
    by_contra hge
    change ¬((hitsList P z (heapBlockAt cfg.juntaSize N_node u x)).length < cfg.constSamples) at hge
    have hge' : cfg.constSamples ≤ (hitsList P z (heapBlockAt cfg.juntaSize N_node u x)).length :=
      not_lt.mp hge
    obtain ⟨w, hwP, hne⟩ := hx
    have hfilt := filterRestriction_sampleSystem hρ f (heapBlockAt cfg.juntaSize N_node u x)
    let y₀ : Fin cfg.constSamples → BitString (cfg.dim - #P) :=
      fun j =>
        (hitsList P z (heapBlockAt cfg.juntaSize N_node u x))[j.val]'(lt_of_lt_of_le j.isLt hge')
    have htake : (filterRestriction cfg.dim ρ (heapBlockSys cfg.juntaSize N_node f x u)).take
        cfg.constSamples = (sampleSystem (examples (fun _ => b) y₀)).rows := by
      dsimp only [heapBlockSys]
      rw [hfilt]
      apply List.ext_getElem
      · simp [List.length_take, List.length_map, sampleSystem, Nat.min_eq_left hge']
      · intro j h1 h2
        simp only [List.getElem_take, List.getElem_map, sampleSystem, List.getElem_ofFn,
          examples_apply, y₀, hb]
    have hct : constTest ((filterRestriction cfg.dim ρ
        (heapBlockSys cfg.juntaSize N_node f x u)).take cfg.constSamples) = some b := by
      rw [htake]
      exact constTest_of_const hm₀_pos b y₀
    have heval : (buildJuntaTree find cfg (heapBlockSys cfg.juntaSize N_node f x) rem u ρ).eval w =
        b := by
      cases rem <;> simp [buildJuntaTree, juntaNodeAction, hct]
    have hfw : f w = b := by
      have := hb (dropCoords P w)
      rwa [subcubeRestrict, liftCoords_dropCoords hwP] at this
    exact hne (heval.trans hfw.symm)
  have hmono := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono
      (μ := (PMF.uniformOfFintype (Fin ((2 ^ (cfg.juntaSize + 1) - 1) * N_node) →
        BitString cfg.dim)).toOuterMeasure) hsub)
  have hcond : 1 ≤ u ∧ u ≤ 2 ^ (cfg.juntaSize + 1) - 1 := ⟨hu, hule⟩
  have hmarg : ((PMF.uniformOfFintype (Fin ((2 ^ (cfg.juntaSize + 1) - 1) * N_node) →
        BitString cfg.dim)).toOuterMeasure
        (badHitsSet cfg.juntaSize N_node u cfg.constSamples P z)).toReal =
      ((PMF.uniformOfFintype (Fin N_node → BitString cfg.dim)).toOuterMeasure
        {y | (hitsList P z y).length < cfg.constSamples}).toReal := by
    simpa [badHitsSet, heapBlockAt, hcond] using
      uniform_restrict_block_eq (heapBlockEmb cfg.juntaSize N_node u hu hule)
        {y | (hitsList P z y).length < cfg.constSamples}
  have hhits := uniform_card_hits_lt_le hP z hN_pos
    (le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right cfg.constSamples cfg.findSamples)) hN_hits)
  have hδ_le : δ / (3 * (2 : ℝ) ^ (cfg.juntaSize + 1)) ≤ δ / (2 : ℝ) ^ (cfg.juntaSize + 1) :=
    div_le_div_of_nonneg_left hδ.le (by positivity)
      (by linarith [pow_pos (by norm_num : (0 : ℝ) < 2) (cfg.juntaSize + 1)])
  have hcard1 : (1 : ℝ) ≤ (#(subtreeNodes rem u) : ℝ) := by
    have hpos : 1 ≤ #(subtreeNodes rem u) := by
      rw [card_subtreeNodes hu]
      have : 1 ≤ 2 ^ rem := Nat.one_le_two_pow
      rw [pow_succ]
      omega
    exact_mod_cast hpos
  refine hmono.trans ?_
  rw [hmarg]
  exact (hhits.trans htail_le).trans (hδ_le.trans (le_mul_of_one_le_left (by positivity) hcard1))

private theorem nonconst_node_bad_events_le {π : Type} (find : FindInput π → Option ℕ)
    (cfg : JuntaConfig π) {N_node u : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hm₀_const : (2 : ℝ) ^ cfg.juntaSize * Real.log (6 * (2 : ℝ) ^ (cfg.juntaSize + 1) / δ) ≤
      cfg.constSamples)
    (hN_pos : 1 ≤ N_node)
    (hN_hits : 2 * 2 ^ cfg.juntaSize * (cfg.constSamples + cfg.findSamples) ≤ N_node)
    (htail_le : Real.exp (-(N_node : ℝ) / (2 * (4 : ℝ) ^ cfg.juntaSize)) ≤
      δ / (3 * (2 : ℝ) ^ (cfg.juntaSize + 1)))
    (hfind : ∀ {n' k' : ℕ}, n' ≤ cfg.dim → 1 ≤ k' → k' ≤ cfg.juntaSize →
      ∀ g : BitString n' → Bool, IsJunta k' g → (∃ a b, g a ≠ g b) →
      ((PMF.uniformOfFintype (Fin cfg.findSamples → BitString n')).toOuterMeasure
        {y | match find ⟨cfg.param, n', k', (sampleSystem (examples g y)).rows⟩ with
             | some j => ¬∃ hj : j < n', influence ⟨j, hj⟩ (fun x => signVal (g x)) ≠ 0
             | none => True}).toReal ≤ δ / (3 * (2 : ℝ) ^ (cfg.juntaSize + 1)))
    {f : BitString cfg.dim → Bool} {P : Finset (Fin cfg.dim)} {z : BitString cfg.dim}
    (hu : 1 ≤ u) (hule : u ≤ 2 ^ (cfg.juntaSize + 1) - 1)
    (hP : #P < cfg.juntaSize) (hsubJ : IsJunta (cfg.juntaSize - #P) (subcubeRestrict P z f))
    (hnc : ∃ a b, subcubeRestrict P z f a ≠ subcubeRestrict P z f b) :
    let μ := (PMF.uniformOfFintype (Fin ((2 ^ (cfg.juntaSize + 1) - 1) * N_node) →
      BitString cfg.dim)).toOuterMeasure
    let δ_step := δ / (3 * (2 : ℝ) ^ (cfg.juntaSize + 1))
    (μ (badHitsSet cfg.juntaSize N_node u (cfg.constSamples + cfg.findSamples) P z)).toReal ≤
      δ_step ∧
    (μ (badConstSet cfg.juntaSize N_node u cfg.constSamples f P z)).toReal ≤ δ_step ∧
    (μ (badFindSet find cfg N_node u f P z)).toReal ≤ δ_step := by
  have hcond : 1 ≤ u ∧ u ≤ 2 ^ (cfg.juntaSize + 1) - 1 := ⟨hu, hule⟩
  let g := subcubeRestrict P z f
  let δ_step := δ / (3 * (2 : ℝ) ^ (cfg.juntaSize + 1))
  have hδ_step : 0 < δ_step := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have hEq : badHitsSet cfg.juntaSize N_node u (cfg.constSamples + cfg.findSamples) P z =
        {x | (fun j => x (heapBlockEmb cfg.juntaSize N_node u hu hule j)) ∈
          {y | (hitsList P z y).length < cfg.constSamples + cfg.findSamples}} := by
      ext x
      simp [badHitsSet, heapBlockAt, hcond]
    rw [hEq, uniform_restrict_block_eq (heapBlockEmb cfg.juntaSize N_node u hu hule)]
    exact (uniform_card_hits_lt_le hP.le z hN_pos hN_hits).trans htail_le
  · let Econst : Set (Fin cfg.constSamples → BitString (cfg.dim - #P)) :=
      {y | constTest (sampleSystem (examples g y)).rows ≠ none}
    have hEq : badConstSet cfg.juntaSize N_node u cfg.constSamples f P z =
        {x | (fun t => x (heapBlockEmb cfg.juntaSize N_node u hu hule t)) ∈
          {y | ∃ h : cfg.constSamples ≤ (hitsList P z y).length,
            (fun j : Fin cfg.constSamples =>
              (hitsList P z y)[j.val]'(lt_of_lt_of_le j.isLt h)) ∈ Econst}} := by
      ext x
      simp [badConstSet, Econst, g, heapBlockAt, hcond]
    rw [hEq, uniform_restrict_block_eq (heapBlockEmb cfg.juntaSize N_node u hu hule)]
    refine (uniform_hitsList_bad_le P z Econst).trans ?_
    apply constTest_nonconst_failure_le_delta hsubJ hnc hδ_step
    have hpow : (2 : ℝ) ^ (cfg.juntaSize - #P) ≤ (2 : ℝ) ^ cfg.juntaSize :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le cfg.juntaSize #P)
    have hlog_eq : 2 / δ_step = 6 * (2 : ℝ) ^ (cfg.juntaSize + 1) / δ := by
      dsimp only [δ_step]
      field_simp
      ring
    rw [hlog_eq]
    by_cases hlog : 0 ≤ Real.log (6 * (2 : ℝ) ^ (cfg.juntaSize + 1) / δ)
    · exact (mul_le_mul_of_nonneg_right hpow hlog).trans hm₀_const
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hlog)).trans
        (Nat.cast_nonneg _)
  · let Efind : Set (Fin cfg.findSamples → BitString (cfg.dim - #P)) :=
      {y | match find ⟨cfg.param, cfg.dim - #P, cfg.juntaSize - #P,
              (sampleSystem (examples g y)).rows⟩ with
           | some j => ¬∃ hj : j < cfg.dim - #P, influence ⟨j, hj⟩ (fun y => signVal (g y)) ≠ 0
           | none => True}
    let shiftEmb : Fin cfg.findSamples ↪ Fin (cfg.constSamples + cfg.findSamples) :=
      ⟨fun j => ⟨cfg.constSamples + j.val, Nat.add_lt_add_left j.isLt cfg.constSamples⟩,
       fun a b hab => Fin.ext (by
         have := congrArg Fin.val hab
         dsimp only at this
         omega)⟩
    let EfindFull : Set (Fin (cfg.constSamples + cfg.findSamples) → BitString (cfg.dim - #P)) :=
      {y | (fun j : Fin cfg.findSamples => y (shiftEmb j)) ∈ Efind}
    have hsetEq : badFindSet find cfg N_node u f P z =
        {x | (fun t : Fin N_node => x (heapBlockEmb cfg.juntaSize N_node u hu hule t)) ∈
          {y | ∃ h : cfg.constSamples + cfg.findSamples ≤ (hitsList P z y).length,
            (fun j : Fin (cfg.constSamples + cfg.findSamples) =>
              (hitsList P z y)[j.val]'(lt_of_lt_of_le j.isLt h)) ∈ EfindFull}} := by
      ext x
      simp only [badFindSet, EfindFull, Efind, shiftEmb, g, heapBlockAt, hcond, and_self,
        ↓reduceDIte, Set.mem_ofPred_eq]
      rfl
    rw [hsetEq, uniform_restrict_block_eq (heapBlockEmb cfg.juntaSize N_node u hu hule)]
    refine (uniform_hitsList_bad_le P z EfindFull).trans ?_
    rw [uniform_restrict_block_eq shiftEmb Efind]
    exact hfind (Nat.sub_le cfg.dim #P) (by omega) (Nat.sub_le cfg.juntaSize #P) g hsubJ hnc

private theorem nonconst_step_cover {π : Type} (find : FindInput π → Option ℕ)
    (cfg : JuntaConfig π) {N_node rem u : ℕ} {f : BitString cfg.dim → Bool}
    {ρ : PathConstraint} {P : Finset (Fin cfg.dim)} {z : BitString cfg.dim}
    (hρ : PathRepresents ρ P z) (hlen : ρ.length = #P) (hP : #P < cfg.juntaSize)
    {x : Fin ((2 ^ (cfg.juntaSize + 1) - 1) * N_node) → BitString cfg.dim}
    (hx : x ∈ subcubeErrSet find cfg N_node f (rem + 1) u ρ P z)
    (hH : x ∉ badHitsSet cfg.juntaSize N_node u (cfg.constSamples + cfg.findSamples) P z)
    (hC : x ∉ badConstSet cfg.juntaSize N_node u cfg.constSamples f P z)
    (hF : x ∉ badFindSet find cfg N_node u f P z) :
    ∃ (i : Fin cfg.dim), (influence i (fun y => signVal (f y)) ≠ 0 ∧ i ∉ P) ∧
      (juntaNodeAction find cfg ρ (heapBlockSys cfg.juntaSize N_node f x u)).branchCoord =
        some i.val ∧
      (x ∈ subcubeErrSet find cfg N_node f rem (2 * u) (⟨i.val, false⟩ :: ρ)
          (insert i P) (Function.update z i false) ∨
       x ∈ subcubeErrSet find cfg N_node f rem (2 * u + 1) (⟨i.val, true⟩ :: ρ)
          (insert i P) (Function.update z i true)) := by
  let g := subcubeRestrict P z f
  have hge : cfg.constSamples + cfg.findSamples ≤
      (hitsList P z (heapBlockAt cfg.juntaSize N_node u x)).length := not_lt.mp hH
  have hge0 : cfg.constSamples ≤
      (hitsList P z (heapBlockAt cfg.juntaSize N_node u x)).length := by omega
  have hfilt := filterRestriction_sampleSystem hρ f (heapBlockAt cfg.juntaSize N_node u x)
  have htake : (filterRestriction cfg.dim ρ (heapBlockSys cfg.juntaSize N_node f x u)).take
      cfg.constSamples = (sampleSystem (examples g (fun j : Fin cfg.constSamples =>
        (hitsList P z (heapBlockAt cfg.juntaSize N_node u x))[j.val]'(lt_of_lt_of_le j.isLt
          hge0)))).rows := by
    dsimp only [heapBlockSys]
    rw [hfilt]
    apply List.ext_getElem
    · simp [List.length_take, List.length_map, sampleSystem, Nat.min_eq_left hge0]
    · intro j _ _
      simp [List.getElem_take, List.getElem_map, sampleSystem, g]
  have hct_none : constTest ((filterRestriction cfg.dim ρ
      (heapBlockSys cfg.juntaSize N_node f x u)).take cfg.constSamples) = none := by
    by_contra hne
    exact hC ⟨hge0, htake ▸ hne⟩
  have hslice : ((filterRestriction cfg.dim ρ (heapBlockSys cfg.juntaSize N_node f x u)).drop
      cfg.constSamples).take cfg.findSamples =
      (sampleSystem (examples g (fun j : Fin cfg.findSamples =>
        (hitsList P z (heapBlockAt cfg.juntaSize N_node u x))[cfg.constSamples + j.val]'(by
          have := j.isLt
          omega)))).rows := by
    dsimp only [heapBlockSys]
    rw [hfilt]
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, List.length_map, sampleSystem,
        List.length_ofFn]
      omega
    · intro j _ _
      simp [List.getElem_take, List.getElem_drop, List.getElem_map, sampleSystem, g]
  have hfree := freeIndices_eq_ofFn_freeIdxEquiv hρ
  have hfreeLen : (freeIndices cfg.dim ρ).length = cfg.dim - #P := by rw [hfree, List.length_ofFn]
  have hlt_k : ¬(cfg.juntaSize ≤ #P) := by omega
  have hfind_ok : ∃ j, find ⟨cfg.param, cfg.dim - #P, cfg.juntaSize - #P,
      (sampleSystem (examples g (fun j : Fin cfg.findSamples =>
        (hitsList P z (heapBlockAt cfg.juntaSize N_node u x))[cfg.constSamples + j.val]'(by
          have := j.isLt
          omega)))).rows⟩ =
      some j ∧ ∃ hj : j < cfg.dim - #P, influence ⟨j, hj⟩ (fun y => signVal (g y)) ≠ 0 := by
    dsimp only [badFindSet] at hF
    cases hres : find ⟨cfg.param, cfg.dim - #P, cfg.juntaSize - #P,
        (sampleSystem (examples (subcubeRestrict P z f) (fun j : Fin cfg.findSamples =>
          (hitsList P z (heapBlockAt cfg.juntaSize N_node u x))[cfg.constSamples + j.val]'(by
            have := j.isLt
            omega)))).rows⟩ with
    | none =>
      exact (hF ⟨hge, by simp only [hres]⟩).elim
    | some j =>
      by_contra hbad
      exact hF ⟨hge, by
        simp only [hres]
        exact fun h => hbad ⟨j, rfl, h⟩⟩
  obtain ⟨j, hj_eq, hjlt, hjrel⟩ := hfind_ok
  have hfree_get : (freeIndices cfg.dim ρ)[j]? = some (freeIdxEquiv P ⟨j, hjlt⟩).val.val := by
    rw [hfree, List.getElem?_ofFn]
    simp only [hjlt, ↓reduceDIte]
  let i : Fin cfg.dim := (freeIdxEquiv P ⟨j, hjlt⟩).val
  have hirel : influence i (fun y => signVal (f y)) ≠ 0 ∧ i ∉ P :=
    influence_lift_of_subcubeRestrict hjrel
  have hact : juntaNodeAction find cfg ρ (heapBlockSys cfg.juntaSize N_node f x u) =
      ⟨some ⟨false, some i.val⟩, some i.val⟩ := by
    unfold juntaNodeAction
    simp only [hct_none, hlen, hlt_k, ↓reduceIte, hfreeLen, hslice, hj_eq, hfree_get]
    rfl
  refine ⟨i, hirel, by rw [hact], ?_⟩
  obtain ⟨w, hwP, hne⟩ := hx
  have htree : buildJuntaTree find cfg (heapBlockSys cfg.juntaSize N_node f x) (rem + 1) u ρ =
      .node i (buildJuntaTree find cfg (heapBlockSys cfg.juntaSize N_node f x) rem (2 * u)
          (⟨i.val, false⟩ :: ρ))
        (buildJuntaTree find cfg (heapBlockSys cfg.juntaSize N_node f x) rem (2 * u + 1)
          (⟨i.val, true⟩ :: ρ)) := by
    dsimp only [buildJuntaTree]
    rw [hact]
    simp only [i.isLt, ↓reduceDIte]
  rw [htree] at hne
  have hwIns (b : Bool) (hwi : w i = b) :
      ∀ r ∈ insert i P, w r = Function.update z i b r := fun r hr => by
    rcases Finset.mem_insert.mp hr with rfl | hrP
    · simp [hwi]
    · rw [Function.update_of_ne (fun he : r = i => hirel.2 (by rwa [← he]))]
      exact hwP r hrP
  cases hwi : w i with
  | false => exact Or.inl ⟨w, hwIns false hwi, by simpa [DecisionTree.eval, hwi] using hne⟩
  | true => exact Or.inr ⟨w, hwIns true hwi, by simpa [DecisionTree.eval, hwi] using hne⟩

private theorem badChildren_prob_le {π : Type} (find : FindInput π → Option ℕ)
    (cfg : JuntaConfig π) {N_node rem u : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {f : BitString cfg.dim → Bool} {ρ : PathConstraint}
    {P : Finset (Fin cfg.dim)} {z : BitString cfg.dim}
    (hu : 1 ≤ u) (hule : u ≤ 2 ^ (cfg.juntaSize + 1) - 1)
    (hbound : (u + 1) * 2 ^ (rem + 1) - 1 ≤ 2 ^ (cfg.juntaSize + 1) - 1)
    (hρ : PathRepresents ρ P z) (hlen : ρ.length = #P)
    (hsum : #P + (rem + 1) = cfg.juntaSize)
    (hPrel : ∀ i ∈ P, influence i (fun x => signVal (f x)) ≠ 0)
    (ih : ∀ (u' : ℕ) (ρ' : PathConstraint) (P' : Finset (Fin cfg.dim)) (z' : BitString cfg.dim),
      1 ≤ u' → (u' + 1) * 2 ^ rem - 1 ≤ 2 ^ (cfg.juntaSize + 1) - 1 →
      PathRepresents ρ' P' z' → ρ'.length = #P' → #P' + rem = cfg.juntaSize →
      (∀ i ∈ P', influence i (fun x => signVal (f x)) ≠ 0) →
      ((PMF.uniformOfFintype (Fin ((2 ^ (cfg.juntaSize + 1) - 1) * N_node) →
        BitString cfg.dim)).toOuterMeasure
        (subcubeErrSet find cfg N_node f rem u' ρ' P' z')).toReal ≤
        (#(subtreeNodes rem u') : ℝ) * (δ / (2 : ℝ) ^ (cfg.juntaSize + 1)))
    (goodChoice :
      (Finset.univ.image (heapBlockEmb cfg.juntaSize N_node u hu hule) → BitString cfg.dim) →
        Option {i : Fin cfg.dim // influence i (fun x => signVal (f x)) ≠ 0 ∧ i ∉ P}) :
    let S_u := Finset.univ.image (heapBlockEmb cfg.juntaSize N_node u hu hule)
    let BadChild (c : {i : Fin cfg.dim // influence i (fun x => signVal (f x)) ≠ 0 ∧ i ∉ P}) :=
      subcubeErrSet find cfg N_node f rem (2 * u) (⟨c.val.val, false⟩ :: ρ)
        (insert c.val P) (Function.update z c.val false) ∪
      subcubeErrSet find cfg N_node f rem (2 * u + 1) (⟨c.val.val, true⟩ :: ρ)
        (insert c.val P) (Function.update z c.val true)
    ((PMF.uniformOfFintype (Fin ((2 ^ (cfg.juntaSize + 1) - 1) * N_node) →
        BitString cfg.dim)).toOuterMeasure
        {x | ∃ c, goodChoice (fun s : S_u => x s.val) = some c ∧ x ∈ BadChild c}).toReal ≤
      (#(subtreeNodes rem (2 * u)) + #(subtreeNodes rem (2 * u + 1)) : ℝ) *
        (δ / (2 : ℝ) ^ (cfg.juntaSize + 1)) := by
  intro S_u BadChild
  apply uniform_split_bad_le S_u goodChoice BadChild
  · intro c x y hxy
    have hdisj := subtreeNodes_disjoint (rem := rem) hu
    have ht0 := buildJuntaTree_congr_subtree find cfg
      (blocks₁ := heapBlockSys cfg.juntaSize N_node f x)
      (blocks₂ := heapBlockSys cfg.juntaSize N_node f y)
      (rem := rem) (u := 2 * u) (ρ := ⟨c.val.val, false⟩ :: ρ) fun v hv =>
        heapBlockSys_congr_of_ne f hu hule (v := v) (fun he => hdisj.2.1 (he ▸ hv)) hxy
    have ht1 := buildJuntaTree_congr_subtree find cfg
      (blocks₁ := heapBlockSys cfg.juntaSize N_node f x)
      (blocks₂ := heapBlockSys cfg.juntaSize N_node f y)
      (rem := rem) (u := 2 * u + 1) (ρ := ⟨c.val.val, true⟩ :: ρ) fun v hv =>
        heapBlockSys_congr_of_ne f hu hule (v := v) (fun he => hdisj.2.2 (he ▸ hv)) hxy
    simp only [BadChild, subcubeErrSet, Set.mem_union, Set.mem_ofPred_eq, ht0, ht1]
  · positivity
  · intro c
    have hcardIns : #(insert c.val P) = #P + 1 := Finset.card_insert_of_notMem c.property.2
    have hrelIns : ∀ r ∈ insert c.val P, influence r (fun x => signVal (f x)) ≠ 0 :=
      fun r hr => by
        rcases Finset.mem_insert.mp hr with rfl | hrP
        · exact c.property.1
        · exact hPrel r hrP
    have hpow : (2 * (u + 1)) * 2 ^ rem = (u + 1) * 2 ^ (rem + 1) := by
      rw [pow_succ]
      ring
    have hb0 : (2 * u + 1) * 2 ^ rem - 1 ≤ 2 ^ (cfg.juntaSize + 1) - 1 := by
      have := Nat.mul_le_mul_right (2 ^ rem) (show 2 * u + 1 ≤ 2 * (u + 1) by omega)
      omega
    have hb1 : (2 * u + 1 + 1) * 2 ^ rem - 1 ≤ 2 ^ (cfg.juntaSize + 1) - 1 := by
      have : 2 * u + 1 + 1 = 2 * (u + 1) := by omega
      rw [this, hpow]
      exact hbound
    have h0 := ih (2 * u) (⟨c.val.val, false⟩ :: ρ) (insert c.val P)
      (Function.update z c.val false) (by omega) hb0
      (pathRepresents_cons hρ c.property.2 false) (by simp [hlen, hcardIns]) (by omega) hrelIns
    have h1 := ih (2 * u + 1) (⟨c.val.val, true⟩ :: ρ) (insert c.val P)
      (Function.update z c.val true) (by omega) hb1
      (pathRepresents_cons hρ c.property.2 true) (by simp [hlen, hcardIns]) (by omega) hrelIns
    have hu' := uniform_toReal_union_le
      (subcubeErrSet find cfg N_node f rem (2 * u) (⟨c.val.val, false⟩ :: ρ)
        (insert c.val P) (Function.update z c.val false))
      (subcubeErrSet find cfg N_node f rem (2 * u + 1) (⟨c.val.val, true⟩ :: ρ)
        (insert c.val P) (Function.update z c.val true))
    linarith

private theorem subtree_error_prob_le {π : Type} (find : FindInput π → Option ℕ)
    (cfg : JuntaConfig π) {N_node : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hm₀_pos : 1 ≤ cfg.constSamples)
    (hm₀_const : (2 : ℝ) ^ cfg.juntaSize * Real.log (6 * (2 : ℝ) ^ (cfg.juntaSize + 1) / δ) ≤
      cfg.constSamples)
    (hN_pos : 1 ≤ N_node)
    (hN_hits : 2 * 2 ^ cfg.juntaSize * (cfg.constSamples + cfg.findSamples) ≤ N_node)
    (htail_le : Real.exp (-(N_node : ℝ) / (2 * (4 : ℝ) ^ cfg.juntaSize)) ≤
      δ / (3 * (2 : ℝ) ^ (cfg.juntaSize + 1)))
    (hfind : ∀ {n' k' : ℕ}, n' ≤ cfg.dim → 1 ≤ k' → k' ≤ cfg.juntaSize →
      ∀ g : BitString n' → Bool, IsJunta k' g → (∃ a b, g a ≠ g b) →
      ((PMF.uniformOfFintype (Fin cfg.findSamples → BitString n')).toOuterMeasure
        {y | match find ⟨cfg.param, n', k', (sampleSystem (examples g y)).rows⟩ with
             | some j => ¬∃ hj : j < n', influence ⟨j, hj⟩ (fun x => signVal (g x)) ≠ 0
             | none => True}).toReal ≤ δ / (3 * (2 : ℝ) ^ (cfg.juntaSize + 1)))
    {f : BitString cfg.dim → Bool} (hf : IsJunta cfg.juntaSize f) :
    ∀ (rem u : ℕ) (ρ : PathConstraint) (P : Finset (Fin cfg.dim)) (z : BitString cfg.dim),
      1 ≤ u → (u + 1) * 2 ^ rem - 1 ≤ 2 ^ (cfg.juntaSize + 1) - 1 →
      PathRepresents ρ P z → ρ.length = #P → #P + rem = cfg.juntaSize →
      (∀ i ∈ P, influence i (fun x => signVal (f x)) ≠ 0) →
      ((PMF.uniformOfFintype (Fin ((2 ^ (cfg.juntaSize + 1) - 1) * N_node) →
        BitString cfg.dim)).toOuterMeasure (subcubeErrSet find cfg N_node f rem u ρ P z)).toReal ≤
        (#(subtreeNodes rem u) : ℝ) * (δ / (2 : ℝ) ^ (cfg.juntaSize + 1)) := by
  classical
  let N_tot := (2 ^ (cfg.juntaSize + 1) - 1) * N_node
  intro rem
  induction rem with
  | zero =>
    intro u ρ P z hu hbound hρ hlen hsum hPrel
    have hule : u ≤ 2 ^ (cfg.juntaSize + 1) - 1 := by
      simp at hbound
      omega
    have hsubJ := subcubeRestrict_isJunta hf hPrel z
    obtain ⟨b, hb⟩ := isConst_of_isJunta_zero ((show cfg.juntaSize - #P = 0 by omega) ▸ hsubJ.2)
    exact const_subcube_error_le find cfg hδ hm₀_pos hN_pos hN_hits htail_le
      hu hule hρ hsubJ.1 hb
  | succ rem ih =>
    intro u ρ P z hu hbound hρ hlen hsum hPrel
    have hule : u ≤ 2 ^ (cfg.juntaSize + 1) - 1 := by
      have h1 : u + 1 ≤ (u + 1) * 2 ^ (rem + 1) := Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
      omega
    have hsubJ := subcubeRestrict_isJunta hf hPrel z
    by_cases hconst : ∃ b : Bool, ∀ y, subcubeRestrict P z f y = b
    · obtain ⟨b, hb⟩ := hconst
      exact const_subcube_error_le find cfg hδ hm₀_pos hN_pos hN_hits htail_le
        hu hule hρ hsubJ.1 hb
    have hnc : ∃ a b, subcubeRestrict P z f a ≠ subcubeRestrict P z f b := by
      by_contra hall
      push Not at hall
      by_cases hne : Nonempty (BitString (cfg.dim - #P))
      · exact hconst ⟨subcubeRestrict P z f hne.some, fun y => hall y hne.some⟩
      · exact hconst ⟨false, fun y => (hne ⟨y⟩).elim⟩
    let S_u : Finset (Fin N_tot) := Finset.univ.image (heapBlockEmb cfg.juntaSize N_node u hu hule)
    let blockFromS (xS : S_u → BitString cfg.dim) : Fin N_node → BitString cfg.dim :=
      fun t => xS ⟨heapBlockEmb cfg.juntaSize N_node u hu hule t,
        Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩⟩
    let goodChoice (xS : S_u → BitString cfg.dim) :
        Option {i : Fin cfg.dim // influence i (fun x => signVal (f x)) ≠ 0 ∧ i ∉ P} :=
      match (juntaNodeAction find cfg ρ
          (sampleSystem (examples f (blockFromS xS))).rows).branchCoord with
      | none => none
      | some i =>
        if h : ∃ hi : i < cfg.dim,
            influence ⟨i, hi⟩ (fun x => signVal (f x)) ≠ 0 ∧ ⟨i, hi⟩ ∉ P then
          some ⟨⟨i, h.choose⟩, h.choose_spec⟩
        else none
    let BadChild (c : {i : Fin cfg.dim // influence i (fun x => signVal (f x)) ≠ 0 ∧ i ∉ P}) :=
      subcubeErrSet find cfg N_node f rem (2 * u) (⟨c.val.val, false⟩ :: ρ)
        (insert c.val P) (Function.update z c.val false) ∪
      subcubeErrSet find cfg N_node f rem (2 * u + 1) (⟨c.val.val, true⟩ :: ρ)
        (insert c.val P) (Function.update z c.val true)
    let BadChildren : Set (Fin N_tot → BitString cfg.dim) :=
      {x | ∃ c, goodChoice (fun s : S_u => x s.val) = some c ∧ x ∈ BadChild c}
    let BadHits := badHitsSet cfg.juntaSize N_node u (cfg.constSamples + cfg.findSamples) P z
    let BadConst := badConstSet cfg.juntaSize N_node u cfg.constSamples f P z
    let BadFind := badFindSet find cfg N_node u f P z
    have hcover : subcubeErrSet find cfg N_node f (rem + 1) u ρ P z ⊆
        BadHits ∪ BadConst ∪ BadFind ∪ BadChildren := by
      intro x hx
      by_cases hH : x ∈ BadHits
      · exact Or.inl (Or.inl (Or.inl hH))
      by_cases hC : x ∈ BadConst
      · exact Or.inl (Or.inl (Or.inr hC))
      by_cases hF : x ∈ BadFind
      · exact Or.inl (Or.inr hF)
      right
      obtain ⟨i, hirel, hbr, hch⟩ := nonconst_step_cover find cfg hρ hlen (by omega)
        hx hH hC hF
      have hcond : 1 ≤ u ∧ u ≤ 2 ^ (cfg.juntaSize + 1) - 1 := ⟨hu, hule⟩
      have hblockS :
          blockFromS (fun s : S_u => x s.val) = heapBlockAt cfg.juntaSize N_node u x := by
        funext t
        simp [blockFromS, heapBlockAt, hcond]
      refine ⟨⟨i, hirel⟩, ?_, hch⟩
      dsimp only [goodChoice]
      rw [hblockS]
      change (match (juntaNodeAction find cfg ρ
        (heapBlockSys cfg.juntaSize N_node f x u)).branchCoord with | none => _ | some _ => _) = _
      rw [hbr]
      have hex : ∃ hi : i.val < cfg.dim,
          influence ⟨i.val, hi⟩ (fun y => signVal (f y)) ≠ 0 ∧ ⟨i.val, hi⟩ ∉ P := ⟨i.isLt, hirel⟩
      simp only [hex, ↓reduceDIte]
    obtain ⟨hBadHits, hBadConst, hBadFind⟩ := nonconst_node_bad_events_le find cfg hδ hm₀_const
      hN_pos hN_hits htail_le hfind hu hule (by omega) hsubJ.2 hnc
    have hBadChildren := badChildren_prob_le find cfg hδ hu hule hbound hρ hlen hsum hPrel ih
      goodChoice
    have hm := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono
        (μ := (PMF.uniformOfFintype (Fin N_tot → BitString cfg.dim)).toOuterMeasure) hcover)
    have hcardEq : (#(subtreeNodes (rem + 1) u) : ℝ) =
        1 + (#(subtreeNodes rem (2 * u)) : ℝ) + (#(subtreeNodes rem (2 * u + 1)) : ℝ) := by
      exact_mod_cast card_subtreeNodes_succ hu
    have h3δ : δ / (3 * (2 : ℝ) ^ (cfg.juntaSize + 1)) + δ / (3 * (2 : ℝ) ^ (cfg.juntaSize + 1)) +
        δ / (3 * (2 : ℝ) ^ (cfg.juntaSize + 1)) = δ / (2 : ℝ) ^ (cfg.juntaSize + 1) := by ring
    have hu1 := uniform_toReal_union_le (BadHits ∪ BadConst ∪ BadFind) BadChildren
    have hu2 := uniform_toReal_union_le (BadHits ∪ BadConst) BadFind
    have hu3 := uniform_toReal_union_le BadHits BadConst
    rw [hcardEq]
    linarith

/-- **O'Donnell Lemma 6.37 & Exercise 6.31(c)** [O'Donnell, pp. 156, 168][ODonnell2014]:
given any relevant-coordinate finder `find` that succeeds on every nonconstant `k'`-junta
(`1 ≤ k' ≤ k`) on `BitString n'` (`n' ≤ n`) from `M_find` uniform examples with failure probability
at most `δ / (3 * 2 ^ (k + 1))`, `juntaTreeLearner` learns `juntaClass n k` **exactly** (uniform
error `0`) with confidence `1 - δ`. -/
theorem juntaTreeLearner_learns {π : Type} (find : FindInput π → Option ℕ)
    (param : π) {n k m₀ M_find N_node : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hm₀_const : (2 : ℝ) ^ k * Real.log (6 * (2 : ℝ) ^ (k + 1) / δ) ≤ m₀)
    (hN_hits : 2 * 2 ^ k * (m₀ + M_find) ≤ N_node)
    (hN_tail : 2 * (4 : ℝ) ^ k * Real.log (3 * (2 : ℝ) ^ (k + 1) / δ) ≤ N_node)
    (hfind : ∀ {n' k' : ℕ}, n' ≤ n → 1 ≤ k' → k' ≤ k → ∀ g : BitString n' → Bool,
      IsJunta k' g → (∃ a b, g a ≠ g b) →
      ((PMF.uniformOfFintype (Fin M_find → BitString n')).toOuterMeasure
        {y | match find ⟨param, n', k', (sampleSystem (examples g y)).rows⟩ with
             | some j => ¬∃ hj : j < n', influence ⟨j, hj⟩ (fun x => signVal (g x)) ≠ 0
             | none => True}).toReal ≤ δ / (3 * (2 : ℝ) ^ (k + 1))) :
    Learns (juntaTreeLearner find param n k m₀ M_find N_node) (juntaClass n k) 0 δ := by
  classical
  rw [learns_iff]
  intro f hf
  by_cases hδ1 : 1 ≤ δ
  · rw [PMF.toOuterMeasure_uniformOfFintype_toReal]
    have hle : (#{x : Fin ((2 ^ (k + 1) - 1) * N_node) → BitString n |
        x ∈ {y | 0 < uniformError f
          (juntaTreeLearner find param n k m₀ M_find N_node (examples f y))}} : ℝ) ≤
        Fintype.card (Fin ((2 ^ (k + 1) - 1) * N_node) → BitString n) := by
      exact_mod_cast Finset.card_le_univ _
    exact (div_le_one_of_le₀ hle (Nat.cast_nonneg _)).trans hδ1
  have hδlt : δ < 1 := lt_of_not_ge hδ1
  have hm₀_pos : 1 ≤ m₀ := by
    have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h12 : (12 : ℝ) ≤ 6 * (2 : ℝ) ^ (k + 1) / δ := by
      rw [le_div_iff₀ hδ]
      nlinarith
    have hlog1 : (1 : ℝ) ≤ Real.log (6 * (2 : ℝ) ^ (k + 1) / δ) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hmR : (1 : ℝ) ≤ m₀ := by nlinarith
    exact_mod_cast hmR
  have hN_pos : 1 ≤ N_node := by
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    nlinarith
  have htail_le : Real.exp (-(N_node : ℝ) / (2 * (4 : ℝ) ^ k)) ≤ δ / (3 * (2 : ℝ) ^ (k + 1)) := by
    have harg : -(N_node : ℝ) / (2 * (4 : ℝ) ^ k) ≤ -Real.log (3 * (2 : ℝ) ^ (k + 1) / δ) := by
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
      linarith
    calc Real.exp (-(N_node : ℝ) / (2 * (4 : ℝ) ^ k))
        ≤ Real.exp (-Real.log (3 * (2 : ℝ) ^ (k + 1) / δ)) := Real.exp_le_exp.mpr harg
      _ = δ / (3 * (2 : ℝ) ^ (k + 1)) := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hroot := subtree_error_prob_le find ⟨param, n, k, m₀, M_find⟩ hδ hm₀_pos hm₀_const hN_pos
    hN_hits htail_le hfind hf k 1 [] ∅ (fun _ => false) le_rfl
    (by
      rw [show (1 + 1) * 2 ^ k = 2 ^ (k + 1) by
        rw [pow_succ]
        ring])
    (pathRepresents_nil _) rfl (by simp) (by simp)
  have hsubRoot : {x : Fin ((2 ^ (k + 1) - 1) * N_node) → BitString n |
      0 < uniformError f (juntaTreeLearner find param n k m₀ M_find N_node (examples f x))} ⊆
      subcubeErrSet find ⟨param, n, k, m₀, M_find⟩ N_node f k 1 [] ∅ (fun _ => false) := by
    intro x hx
    change 0 < uniformError f
      (juntaTreeLearner find param n k m₀ M_find N_node (examples f x)) at hx
    by_contra hnone
    change ¬∃ w : BitString n, (∀ i ∈ (∅ : Finset (Fin n)), w i = false) ∧
      (buildJuntaTree find ⟨param, n, k, m₀, M_find⟩
        (heapBlockSys k N_node f x) k 1 []).eval w ≠ f w at hnone
    push Not at hnone
    have heq : juntaTreeLearner find param n k m₀ M_find N_node (examples f x) = f := by
      funext w
      have hdec := decodeHeapTree_juntaTreeNodes_eq find ⟨param, n, k, m₀, M_find⟩
        (heapBlockSys k N_node f x) (heapBlocks (k := k) (N_node := N_node) (examples f x))
        (by simp [heapBlocks]) (heapBlocks_getElem_eq_heapBlockSys f x)
      dsimp only [juntaTreeLearner]
      rw [hdec]
      exact hnone w (by simp)
    rw [heq, uniformError_self] at hx
    exact lt_irrefl 0 hx
  have hmono := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono
      (μ := (PMF.uniformOfFintype (Fin ((2 ^ (k + 1) - 1) * N_node) → BitString n)).toOuterMeasure)
      hsubRoot)
  have hcardRoot : (#(subtreeNodes k 1) : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
    rw [card_subtreeNodes le_rfl]
    exact_mod_cast Nat.sub_le (2 ^ (k + 1)) 1
  have hfinal : (#(subtreeNodes k 1) : ℝ) * (δ / (2 : ℝ) ^ (k + 1)) ≤ δ :=
    (mul_le_mul_of_nonneg_right hcardRoot (by positivity)).trans_eq
      (mul_div_cancel₀ δ (by positivity))
  exact (hmono.trans hroot).trans hfinal

end DecisionTreeReduction

end Cslib.MachineLearning.UniformLearning
