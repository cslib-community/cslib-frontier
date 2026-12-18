/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.MemoryHard.CMC
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Languages.Probabilistic.Notation
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parallel random oracle model and memory-hard function lower bounds

This module formalizes data-independent memory-hard functions (`iMHF`) defined by DAG labeling in
the parallel random oracle model (`pROM`) and proves the Alwen–Serbinenko reduction from `pROM`
cumulative state complexity to parallel black pebbling cumulative memory complexity
([AlwenSerbinenko2015], background provenance; internal theorem/page locators not verified).

Given an ordered acyclic graph `G : OrderedDAG V` and an oracle `H : Oracle G w`, `graphLabel G H`
evaluates each vertex recursively from its predecessors' labels and `graphFunction G T H` outputs
the labels of the target set `T`. From any execution trace of a `pROM` adversary `A` on `H`,
`exPostFactoPebbling A H` extracts a parallel pebbling sequence that is valid whenever
`noLuckyGuess A H` holds. A unified incompressibility injection (`card_subset_exPostFacto_le`)
bounds both lucky guesses and per-round pebble counts, yielding explicit `ℝ`-valued upper bounds
on `Pr[evalGame G T w A]` and `Pr[randomizedEvalGame G T w A]`. Conversely, `honestEvaluator`
realizes any valid parallel pebbling `P` with success probability `1` and cumulative state
`pebblingCMC P * w`.

## Main definitions

* `Cslib.Crypto.MemoryHard.OrderedDAG`, `Cslib.Crypto.MemoryHard.completeOrderedDAG`
* `Cslib.Crypto.MemoryHard.NodeQuery`, `Cslib.Crypto.MemoryHard.Oracle`,
  `Cslib.Crypto.MemoryHard.graphLabel`, `Cslib.Crypto.MemoryHard.graphFunction`
* `Cslib.Crypto.MemoryHard.ParallelROAdversary`, `Cslib.Crypto.MemoryHard.evalGame`,
  `Cslib.Crypto.MemoryHard.honestEvaluator`
* `Cslib.Crypto.MemoryHard.exPostFactoConfig`, `Cslib.Crypto.MemoryHard.exPostFactoPebbling`,
  `Cslib.Crypto.MemoryHard.noLuckyGuess`
* `Cslib.Crypto.MemoryHard.RandomizedParallelROAdversary`,
  `Cslib.Crypto.MemoryHard.randomizedEvalGame`

## Main results

* `Cslib.Crypto.MemoryHard.honestEvaluator_cumulativeState`,
  `Cslib.Crypto.MemoryHard.honestEvaluator_isQueryBounded`,
  `Cslib.Crypto.MemoryHard.honestEvaluator_evalGame_prob`
* `Cslib.Crypto.MemoryHard.exPostFactoPebbling_valid`,
  `Cslib.Crypto.MemoryHard.graphCMC_le_exPostFactoPebbling`
* `Cslib.Crypto.MemoryHard.card_subset_exPostFacto_le`
* `Cslib.Crypto.MemoryHard.prom_cumulativeState_tradeoff`,
  `Cslib.Crypto.MemoryHard.prom_evalGame_prob_le`,
  `Cslib.Crypto.MemoryHard.prom_evalGame_prob_le_of_depthRobust`,
  `Cslib.Crypto.MemoryHard.randomized_prom_evalGame_prob_le`

## References

* [J. Alwen and V. Serbinenko, *High Parallel Complexity Graphs and Memory-Hard
  Functions*][AlwenSerbinenko2015] (background provenance; internal locators not verified).
* [J. Alwen and J. Blocki, *Efficiently Computing Data-Independent Memory-Hard
  Functions*][AlwenBlocki2016] (background provenance; internal locators not verified).
-/

public section

namespace Cslib.Crypto.MemoryHard

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ## Ordered DAGs and graph-labeling functions (`iMHF`) -/

/-- A directed acyclic graph equipped with an ordered, duplicate-free predecessor list for each
vertex, determining the argument order to the random oracle at every node. -/
structure OrderedDAG (V : Type*) where
  /-- Immediate predecessors of each vertex in fixed argument order. -/
  preds : V → List V
  /-- Predecessor lists contain no duplicate vertices. -/
  preds_nodup : ∀ v, (preds v).Nodup
  /-- Acyclicity: the immediate-predecessor relation is well-founded. -/
  wf : WellFounded (fun u v => u ∈ preds v)

namespace OrderedDAG

/-- The underlying `Digraph` of an `OrderedDAG`, with `Adj u v ↔ u ∈ G.preds v`. -/
@[expose] def toDigraph {V : Type*} (G : OrderedDAG V) : Digraph V where
  Adj u v := u ∈ G.preds v

@[simp] theorem toDigraph_adj {V : Type*} (G : OrderedDAG V) {u v : V} :
    G.toDigraph.Adj u v ↔ u ∈ G.preds v := Iff.rfl

instance {V : Type*} [DecidableEq V] (G : OrderedDAG V) : DecidableRel G.toDigraph.Adj :=
  fun u v => inferInstanceAs (Decidable (u ∈ G.preds v))

end OrderedDAG

/-- The complete DAG `K_n^→` on `Fin n` as an `OrderedDAG`, ordering each vertex's predecessors in
strictly increasing order. -/
@[expose] def completeOrderedDAG (n : ℕ) : OrderedDAG (Fin n) where
  preds v := (List.finRange n).filter fun u => decide (u < v)
  preds_nodup v := (List.nodup_finRange n).filter _
  wf := Subrelation.wf (r := InvImage (· < ·) Fin.val)
    (fun {u v} h => by
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at h
      exact h)
    (InvImage.wf _ wellFounded_lt)

/-- The underlying digraph of `completeOrderedDAG n` is `completeDAG n`. -/
@[simp] theorem completeOrderedDAG_toDigraph (n : ℕ) :
    (completeOrderedDAG n).toDigraph = completeDAG n := by
  ext u v
  simp [completeOrderedDAG]

/-- A domain-tagged oracle query for a vertex `v` of `G` and `w`-bit labels for each immediate
predecessor of `v` in `G.preds v`. -/
@[ext]
structure NodeQuery {V : Type*} (G : OrderedDAG V) (w : ℕ) where
  /-- The vertex being evaluated. -/
  vertex : V
  /-- The `w`-bit labels supplied for each predecessor in `G.preds vertex`. -/
  predLabels : Fin (G.preds vertex).length → Cslib.BitString w

instance {V : Type*} [DecidableEq V] (G : OrderedDAG V) (w : ℕ) :
    DecidableEq (NodeQuery G w) :=
  Equiv.decidableEq (β := (v : V) × (Fin (G.preds v).length → Cslib.BitString w))
    { toFun := fun q => ⟨q.vertex, q.predLabels⟩
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

noncomputable instance {V : Type*} [Fintype V] (G : OrderedDAG V) (w : ℕ) :
    Fintype (NodeQuery G w) :=
  Fintype.ofEquiv ((v : V) × (Fin (G.preds v).length → Cslib.BitString w))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun q => ⟨q.vertex, q.predLabels⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- A `w`-bit random oracle table over the node queries of `G`. -/
abbrev Oracle {V : Type*} (G : OrderedDAG V) (w : ℕ) := NodeQuery G w → Cslib.BitString w

/-- Number of elements of a finite type satisfying a predicate (using classical decidability). -/
noncomputable def eventCard {α : Type*} [Fintype α] (P : α → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter P).card

private theorem eventCard_eq_card_filter {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] : eventCard P = (Finset.univ.filter P).card := by
  unfold eventCard
  congr 1
  ext x
  simp

section GraphLabeling

variable {V : Type*} (G : OrderedDAG V)

/-- Recursive DAG labeling `graphLabel G H v = H(v, label(u₁), …, label(uₖ))`, defined by
well-founded recursion on `G.wf`. -/
noncomputable def graphLabel {w : ℕ} (H : Oracle G w) : V → Cslib.BitString w :=
  G.wf.fix fun v rec =>
    H ⟨v, fun i => rec (G.preds v)[i.val] (List.getElem_mem i.isLt)⟩

/-- Unfolding equation for `graphLabel`. -/
theorem graphLabel_eq {w : ℕ} (H : Oracle G w) (v : V) :
    graphLabel G H v = H ⟨v, fun i => graphLabel G H (G.preds v)[i.val]⟩ := by
  conv_lhs => rw [graphLabel, WellFounded.fix_eq]
  rfl

/-- The unique correct oracle query for vertex `v` under oracle `H`. -/
@[expose] noncomputable def correctQuery {w : ℕ} (H : Oracle G w) (v : V) : NodeQuery G w :=
  ⟨v, fun i => graphLabel G H (G.preds v)[i.val]⟩

@[simp] theorem correctQuery_vertex {w : ℕ} (H : Oracle G w) (v : V) :
    (correctQuery G H v).vertex = v := rfl

/-- Evaluating `H` at `correctQuery G H v` returns `graphLabel G H v`. -/
theorem apply_correctQuery {w : ℕ} (H : Oracle G w) (v : V) :
    H (correctQuery G H v) = graphLabel G H v :=
  (graphLabel_eq G H v).symm

/-- Distinct vertices always have distinct correct queries (because queries are vertex-tagged). -/
theorem correctQuery_injective {w : ℕ} (H : Oracle G w) :
    Function.Injective (correctQuery G H) := fun _ _ h => congrArg NodeQuery.vertex h

/-- The data-independent graph function (`iMHF`) outputs the labels of all target vertices `T`. -/
noncomputable def graphFunction (T : Finset V) {w : ℕ} (H : Oracle G w) :
    (v : T) → Cslib.BitString w :=
  fun v => graphLabel G H v.val

end GraphLabeling

/-! ## Parallel random oracle model (`pROM`) adversaries and honest evaluation -/

/-- A deterministic parallel random oracle adversary for `graphFunction G T` with `w`-bit labels.
In each round `i : Fin rounds`, it maps its incoming state to a batch of parallel oracle queries
`queries i`, receives all oracle answers simultaneously, and produces an outgoing state of
`stateBits i` bits. Its initial state before round `0` has `0` bits, and after the last round
`output` extracts candidate labels for all target vertices `T`. -/
structure ParallelROAdversary {V : Type*} (G : OrderedDAG V) (T : Finset V) (w : ℕ) where
  /-- Number of parallel oracle query rounds. -/
  rounds : ℕ
  /-- Bit-length `σ_i` of the state retained after round `i`. -/
  stateBits : Fin rounds → ℕ
  /-- Parallel query batch submitted in round `i` as a function of the incoming state. -/
  queries : (i : Fin rounds) →
    Cslib.BitString (Fin.cases 0 stateBits i.castSucc) → List (NodeQuery G w)
  /-- State update at round `i` from the incoming state and batch of oracle responses. -/
  next : (i : Fin rounds) →
    Cslib.BitString (Fin.cases 0 stateBits i.castSucc) → List (Cslib.BitString w) →
      Cslib.BitString (stateBits i)
  /-- Final target-label extraction from the state after the last round. -/
  output : Cslib.BitString (Fin.cases 0 stateBits (Fin.last rounds)) →
    ((v : T) → Cslib.BitString w)

namespace ParallelROAdversary

variable {V : Type*} {G : OrderedDAG V} {T : Finset V} {w : ℕ}

/-- Bit-length of the state entering round `r` (`0` at `r = 0`, `A.stateBits i` at `r = i.succ`). -/
abbrev stateLen (A : ParallelROAdversary G T w) (r : Fin (A.rounds + 1)) : ℕ :=
  Fin.cases 0 A.stateBits r

/-- Cumulative state complexity `st(A) = ∑ i, σ_i` in bits across all rounds. -/
@[expose] def cumulativeState (A : ParallelROAdversary G T w) : ℕ :=
  ∑ i : Fin A.rounds, A.stateBits i

/-- Adversary state after the first `r` rounds when interacting with oracle `H`. -/
@[expose] def stateAt (A : ParallelROAdversary G T w) (H : Oracle G w) :
    (r : Fin (A.rounds + 1)) → Cslib.BitString (A.stateLen r) :=
  Fin.induction Fin.elim0 fun i st =>
    A.next i st ((A.queries i st).map H)

@[simp] theorem stateAt_succ (A : ParallelROAdversary G T w) (H : Oracle G w) (i : Fin A.rounds) :
    A.stateAt H i.succ =
      A.next i (A.stateAt H i.castSucc) ((A.queries i (A.stateAt H i.castSucc)).map H) :=
  Fin.induction_succ _ _ i

/-- The parallel query batch submitted by `A` in round `i` when interacting with `H`. -/
@[expose] def queryBatch (A : ParallelROAdversary G T w) (H : Oracle G w) (i : Fin A.rounds) :
    List (NodeQuery G w) :=
  A.queries i (A.stateAt H i.castSucc)

/-- Total number of oracle queries submitted by `A` across all rounds on oracle `H`. -/
@[expose] def totalQueries (A : ParallelROAdversary G T w) (H : Oracle G w) : ℕ :=
  ∑ i : Fin A.rounds, (A.queryBatch H i).length

/-- Adversary `A` makes at most `q` total oracle queries on every oracle `H`. -/
@[expose] def IsQueryBounded (A : ParallelROAdversary G T w) (q : ℕ) : Prop :=
  ∀ H : Oracle G w, A.totalQueries H ≤ q

/-- The target labels output by `A` after interacting with oracle `H`. -/
@[expose] def evalOutput (A : ParallelROAdversary G T w) (H : Oracle G w) :
    (v : T) → Cslib.BitString w :=
  A.output (A.stateAt H (Fin.last A.rounds))

/-- Adversary `A` succeeds on oracle `H` when its output equals `graphFunction G T H`. -/
@[expose] def succeeds (A : ParallelROAdversary G T w) (H : Oracle G w) : Prop :=
  A.evalOutput H = graphFunction G T H

end ParallelROAdversary

/-- The `pROM` evaluation game: sample a uniformly random oracle `H` and test whether `A` outputs
the exact target labels `graphFunction G T H`. -/
noncomputable def evalGame {V : Type} [Fintype V] [DecidableEq V] (G : OrderedDAG V)
    (T : Finset V) (w : ℕ) (A : ParallelROAdversary G T w) : Game := by
  classical
  exact do
    let H ← PMF.uniformOfFintype (Oracle G w)
    return decide (A.succeeds H)

/-- Real-valued success probability of `evalGame` as the fraction of oracles on which `A`
succeeds. -/
theorem evalGame_prob_eq {V : Type} [Fintype V] [DecidableEq V] (G : OrderedDAG V)
    (T : Finset V) (w : ℕ) (A : ParallelROAdversary G T w) :
    Pr[evalGame G T w A] =
      (eventCard A.succeeds : ℝ) / (Fintype.card (Oracle G w) : ℝ) := by
  classical
  have hmass :
      evalGame G T w A true =
        (eventCard A.succeeds : ENNReal) / (Fintype.card (Oracle G w) : ENNReal) := by
    simp only [evalGame, eventCard, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply, tsum_fintype,
      eq_comm (a := true), decide_eq_true_eq]
    rw [div_eq_mul_inv, ← Finset.sum_boole, Finset.sum_mul]
    refine Finset.sum_congr rfl fun H _ => ?_
    by_cases hH : A.succeeds H <;> simp [hH]
  change (evalGame G T w A true).toReal = _
  rw [hmass, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-! ### Honest evaluator from a valid parallel pebbling (upper bound and non-vacuity) -/

section HonestEvaluator

variable {V : Type*} [DecidableEq V]

/-- Pack a label assignment on a finite set `C` of vertices into `C.card * w` bits. -/
private noncomputable def packLabels (C : Finset V) (w : ℕ) (f : C → Cslib.BitString w) :
    Cslib.BitString (C.card * w) :=
  fun idx =>
    let p := finProdFinEquiv.symm idx
    f (C.equivFin.symm p.1) p.2

/-- Unpack `C.card * w` bits back into a label assignment on `C`. -/
private noncomputable def unpackLabels (C : Finset V) (w : ℕ)
    (s : Cslib.BitString (C.card * w)) : C → Cslib.BitString w :=
  fun v bit => s (finProdFinEquiv (C.equivFin v, bit))

omit [DecidableEq V] in
private theorem unpackLabels_packLabels (C : Finset V) (w : ℕ) (f : C → Cslib.BitString w) :
    unpackLabels C w (packLabels C w f) = f := by
  funext v bit
  simp [unpackLabels, packLabels]

/-- Configuration indexed by `Fin (P.length + 1)` matching `Fin.cases 0 (fun i => P[i].card * w)`
definitionally on `0` and `i.succ`. -/
private def configFin (P : ParallelPebbleSeq V) : Fin (P.length + 1) → Finset V :=
  Fin.cases ∅ fun i => P[i]

omit [DecidableEq V] in
private theorem configFin_eq_pebbleConfig (P : ParallelPebbleSeq V) (r : Fin (P.length + 1)) :
    configFin P r = pebbleConfig P r.val := by
  refine Fin.cases rfl (fun i => ?_) r
  simp [configFin]

/-- Unpack a state of bit-length `Fin.cases 0 (fun i => P[i].card * w) r` into a label assignment
on `configFin P r` without dependent casts. -/
private noncomputable def unpackState (P : ParallelPebbleSeq V) (w : ℕ) :
    (r : Fin (P.length + 1)) →
      Cslib.BitString (Fin.cases 0 (fun i : Fin P.length => (P[i]).card * w) r) →
      (configFin P r → Cslib.BitString w) :=
  Fin.cases (fun _ v => absurd v.property (Finset.notMem_empty v.val))
    (fun i st => unpackLabels P[i] w st)

/-- The honest `pROM` evaluator associated with any valid parallel pebbling `P` of `T` on `G`:
at each round `i`, it queries every vertex `v ∈ P[i] \ P_{i-1}` using stored predecessor labels,
stores the `w`-bit labels of all vertices in `P[i]`, and outputs the target labels from
`finalConfig P`. -/
noncomputable def honestEvaluator (G : OrderedDAG V) (T : Finset V) (w : ℕ)
    (P : ParallelPebbleSeq V) (hP : ValidParallelPebbling G.toDigraph T P) :
    ParallelROAdversary G T w :=
  let newVerts : Fin P.length → List V := fun i => (P[i] \ pebbleConfig P i.val).toList
  { rounds := P.length
    stateBits := fun i => (P[i]).card * w
    queries := fun i st =>
      let prevMap := unpackState P w i.castSucc st
      (newVerts i).attach.map fun ⟨v, hv⟩ =>
        have hv' : v ∈ P[i] \ pebbleConfig P i.val := Finset.mem_toList.mp hv
        have hstep := hP.1 i.val i.isLt
        ⟨v, fun k =>
          have hadj : G.toDigraph.Adj (G.preds v)[k.val] v := List.getElem_mem k.isLt
          have hmem : (G.preds v)[k.val] ∈ configFin P i.castSucc := by
            rw [configFin_eq_pebbleConfig, Fin.val_castSucc]
            rw [pebbleConfig_succ_eq_getElem P i.isLt] at hstep
            exact hstep.pred_mem_of_notMem (Finset.mem_sdiff.mp hv').1
              (Finset.mem_sdiff.mp hv').2 hadj
          prevMap ⟨(G.preds v)[k.val], hmem⟩⟩
    next := fun i st answers =>
      let prevMap := unpackState P w i.castSucc st
      let table : List (V × Cslib.BitString w) := (newVerts i).zip answers
      packLabels P[i] w fun ⟨v, _⟩ =>
        if hprev : v ∈ configFin P i.castSucc then prevMap ⟨v, hprev⟩
        else (table.lookup v).getD (fun _ => false)
    output := fun st =>
      let finMap := unpackState P w (Fin.last P.length) st
      fun v =>
        have hmem : v.val ∈ configFin P (Fin.last P.length) := by
          rw [configFin_eq_pebbleConfig, Fin.val_last]
          exact hP.2 v.property
        finMap ⟨v.val, hmem⟩ }

/-- The honest evaluator uses exactly `pebblingCMC P * w` cumulative bits of state. -/
theorem honestEvaluator_cumulativeState (G : OrderedDAG V) (T : Finset V) (w : ℕ)
    (P : ParallelPebbleSeq V) (hP : ValidParallelPebbling G.toDigraph T P) :
    (honestEvaluator G T w P hP).cumulativeState = pebblingCMC P * w := by
  rw [ParallelROAdversary.cumulativeState, pebblingCMC_eq_sum_fin, Finset.sum_mul]
  rfl

/-- The honest evaluator makes at most `pebblingCMC P` total oracle queries on every oracle. -/
theorem honestEvaluator_isQueryBounded (G : OrderedDAG V) (T : Finset V) (w : ℕ)
    (P : ParallelPebbleSeq V) (hP : ValidParallelPebbling G.toDigraph T P) :
    (honestEvaluator G T w P hP).IsQueryBounded (pebblingCMC P) := by
  intro H
  rw [ParallelROAdversary.totalQueries, pebblingCMC_eq_sum_fin]
  refine Finset.sum_le_sum fun i _ => ?_
  change (((P[i] \ pebbleConfig P i.val).toList.attach).map _).length ≤ (P[i]).card
  rw [List.length_map, List.length_attach, Finset.length_toList]
  exact Finset.card_le_card Finset.sdiff_subset

/-- Helper: looking up `a` in `l.zip (l.map f)` returns `some (f a)` for `a ∈ l` when `l` is
duplicate-free. -/
private theorem lookup_zip_map {α β : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup)
    (f : α → β) {a : α} (ha : a ∈ l) : (l.zip (l.map f)).lookup a = some (f a) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons]
    rcases List.mem_cons.mp ha with rfl | hmem
    · simp
    · have hne : (a == x) = false := beq_false_of_ne (fun h => hl.1 (h ▸ hmem))
      rw [hne]
      exact ih hl.2 hmem

/-- The honest evaluator succeeds on every oracle `H`. -/
theorem honestEvaluator_succeeds (G : OrderedDAG V) (T : Finset V) (w : ℕ)
    (P : ParallelPebbleSeq V) (hP : ValidParallelPebbling G.toDigraph T P) (H : Oracle G w) :
    (honestEvaluator G T w P hP).succeeds H := by
  have hinv : ∀ r : Fin (P.length + 1),
      unpackState P w r ((honestEvaluator G T w P hP).stateAt H r) =
        fun v => graphLabel G H v.val := by
    intro r
    refine Fin.induction ?_ ?_ r
    · funext ⟨v, hv⟩
      exact absurd hv (Finset.notMem_empty v)
    · intro i ih
      have hmap_ans :
          ((honestEvaluator G T w P hP).queries i
              ((honestEvaluator G T w P hP).stateAt H i.castSucc)).map H =
            ((P[i] \ pebbleConfig P i.val).toList).map (graphLabel G H) := by
        change ((P[i] \ pebbleConfig P i.val).toList.attach.map _).map H = _
        rw [List.map_map, show ((P[i] \ pebbleConfig P i.val).toList).map (graphLabel G H) =
            (P[i] \ pebbleConfig P i.val).toList.attach.map (fun x => graphLabel G H x.val) by simp]
        refine List.map_congr_left fun ⟨v, hv⟩ _ => ?_
        simp only [Function.comp_apply]
        have harg :
            (⟨v, fun k =>
              unpackState P w i.castSucc ((honestEvaluator G T w P hP).stateAt H i.castSucc)
                ⟨(G.preds v)[k.val], by
                  rw [configFin_eq_pebbleConfig, Fin.val_castSucc]
                  have hv' : v ∈ P[i] \ pebbleConfig P i.val := Finset.mem_toList.mp hv
                  have hstep := hP.1 i.val i.isLt
                  rw [pebbleConfig_succ_eq_getElem P i.isLt] at hstep
                  exact hstep.pred_mem_of_notMem (Finset.mem_sdiff.mp hv').1
                    (Finset.mem_sdiff.mp hv').2 (List.getElem_mem k.isLt)⟩⟩ : NodeQuery G w) =
              correctQuery G H v := by
          ext
          · rfl
          · exact heq_of_eq (funext fun k => congrFun ih ⟨(G.preds v)[k.val], _⟩)
        rw [harg, apply_correctQuery G H v]
      funext ⟨v, hv⟩
      have hst_succ := ParallelROAdversary.stateAt_succ (honestEvaluator G T w P hP) H i
      change unpackLabels P[i] w ((honestEvaluator G T w P hP).stateAt H i.succ) ⟨v, hv⟩ =
        graphLabel G H v
      rw [show (honestEvaluator G T w P hP).stateAt H i.succ =
          (honestEvaluator G T w P hP).next i ((honestEvaluator G T w P hP).stateAt H i.castSucc)
            (((honestEvaluator G T w P hP).queries i
              ((honestEvaluator G T w P hP).stateAt H i.castSucc)).map H) from hst_succ, hmap_ans]
      dsimp only [honestEvaluator]
      rw [unpackLabels_packLabels]
      split_ifs with hprev
      · exact congrFun ih ⟨v, hprev⟩
      · have hv_not : v ∉ pebbleConfig P i.val := by
          rwa [configFin_eq_pebbleConfig, Fin.val_castSucc] at hprev
        have hv_sdiff : v ∈ (P[i] \ pebbleConfig P i.val).toList :=
          Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hv, hv_not⟩)
        rw [lookup_zip_map (Finset.nodup_toList _) (graphLabel G H) hv_sdiff]
        rfl
  funext v
  exact congrFun (hinv (Fin.last P.length)) ⟨v.val, by
    rw [configFin_eq_pebbleConfig, Fin.val_last]
    exact hP.2 v.property⟩

/-- The honest evaluator wins `evalGame` with probability `1`. -/
theorem honestEvaluator_evalGame_prob {V : Type} [Fintype V] [DecidableEq V] (G : OrderedDAG V)
    (T : Finset V) (w : ℕ) (P : ParallelPebbleSeq V)
    (hP : ValidParallelPebbling G.toDigraph T P) :
    Pr[evalGame G T w (honestEvaluator G T w P hP)] = 1 := by
  classical
  rw [evalGame_prob_eq]
  have hcard : eventCard (honestEvaluator G T w P hP).succeeds = Fintype.card (Oracle G w) := by
    simp [eventCard, honestEvaluator_succeeds]
  rw [hcard, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

end HonestEvaluator

/-! ## Ex-post-facto parallel pebbling extraction -/

section ExPostFacto

variable {V : Type*} {G : OrderedDAG V} {T : Finset V} {w : ℕ}

/-- Vertex `v`'s correct query appears in the adversary's query batch at round `i`. -/
@[expose] def queriedAt (A : ParallelROAdversary G T w) (H : Oracle G w) (i : Fin A.rounds)
    (v : V) : Prop :=
  correctQuery G H v ∈ A.queryBatch H i

/-- Vertex `v`'s label is used as a predecessor argument inside some correct successor query in
the adversary's batch at round `i`. -/
@[expose] def usedAt (A : ParallelROAdversary G T w) (H : Oracle G w) (i : Fin A.rounds)
    (v : V) : Prop :=
  ∃ u : V, v ∈ G.preds u ∧ correctQuery G H u ∈ A.queryBatch H i

/-- Vertex `v` is needed after step `r` (`0 ≤ r ≤ A.rounds`) before being requeried: either `v`
is used in some round `j ≥ r` without being queried in `[r, j)`, or `v ∈ T` and `v` is never
queried in `[r, A.rounds)`. -/
@[expose] def neededAfter (A : ParallelROAdversary G T w) (H : Oracle G w) (r : ℕ) (v : V) :
    Prop :=
  (∃ j : Fin A.rounds, r ≤ j.val ∧ usedAt A H j v ∧
      ∀ k : Fin A.rounds, r ≤ k.val → k.val < j.val → ¬ queriedAt A H k v) ∨
    (r ≤ A.rounds ∧ v ∈ T ∧ ∀ k : Fin A.rounds, r ≤ k.val → ¬ queriedAt A H k v)

/-- The ex-post-facto pebble configuration at step `r`: all vertices `v` satisfying
`neededAfter A H r v`. -/
noncomputable def exPostFactoConfig [Fintype V] (A : ParallelROAdversary G T w) (H : Oracle G w)
    (r : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter fun v => neededAfter A H r v

theorem mem_exPostFactoConfig [Fintype V] (A : ParallelROAdversary G T w) (H : Oracle G w)
    (r : ℕ) (v : V) : v ∈ exPostFactoConfig A H r ↔ neededAfter A H r v := by
  classical
  simp [exPostFactoConfig]

/-- The ex-post-facto parallel pebbling sequence `[P₁, …, P_R]` extracted from the execution of `A`
on `H`, where `P_{i+1} = exPostFactoConfig A H (i + 1)`. -/
noncomputable def exPostFactoPebbling [Fintype V] (A : ParallelROAdversary G T w) (H : Oracle G w) :
    ParallelPebbleSeq V :=
  (List.finRange A.rounds).map fun i => exPostFactoConfig A H (i.val + 1)

@[simp] theorem length_exPostFactoPebbling [Fintype V] (A : ParallelROAdversary G T w)
    (H : Oracle G w) : (exPostFactoPebbling A H).length = A.rounds := by
  simp [exPostFactoPebbling]

private theorem pebbleConfig_exPostFactoPebbling_succ [Fintype V] (A : ParallelROAdversary G T w)
    (H : Oracle G w) {k : ℕ} (hk : k < A.rounds) :
    pebbleConfig (exPostFactoPebbling A H) (k + 1) = exPostFactoConfig A H (k + 1) := by
  rw [pebbleConfig_succ_eq_getElem _ (by simp [hk])]
  simp [exPostFactoPebbling]

/-- No lucky guess occurred on `H`: every vertex whose label is used in a successor query or the
final target output was queried strictly earlier. -/
@[expose] def noLuckyGuess [Fintype V] (A : ParallelROAdversary G T w) (H : Oracle G w) : Prop :=
  exPostFactoConfig A H 0 = ∅

/-- At the final step `A.rounds`, `exPostFactoConfig A H A.rounds = T`. -/
private theorem exPostFactoConfig_final [Fintype V] (A : ParallelROAdversary G T w)
    (H : Oracle G w) : exPostFactoConfig A H A.rounds = T := by
  ext v
  rw [mem_exPostFactoConfig, neededAfter]
  constructor
  · rintro (⟨j, hj, -, -⟩ | ⟨-, hvT, -⟩)
    · exact absurd j.isLt (by omega)
    · exact hvT
  · intro hvT
    exact Or.inr ⟨le_rfl, hvT, fun k hk => absurd k.isLt (by omega)⟩

/-- Every consecutive pair `(exPostFactoConfig A H i, exPostFactoConfig A H (i + 1))` is a legal
parallel black pebbling step on `G.toDigraph`. -/
private theorem exPostFactoConfig_step [Fintype V] (A : ParallelROAdversary G T w) (H : Oracle G w)
    (i : Fin A.rounds) :
    ParallelPebbleStep G.toDigraph (exPostFactoConfig A H i.val)
      (exPostFactoConfig A H (i.val + 1)) := by
  intro v hv
  by_cases hvi : v ∈ exPostFactoConfig A H i.val
  · exact Or.inl hvi
  · right
    intro u huv
    have hqvi : queriedAt A H i v := by
      by_contra hnq
      apply hvi
      rw [mem_exPostFactoConfig] at hv ⊢
      rcases hv with ⟨j, hj, huse, hnoq⟩ | ⟨hbound, hvT, hnoq⟩
      · refine Or.inl ⟨j, by omega, huse, fun k hk1 hk2 => ?_⟩
        rcases eq_or_lt_of_le hk1 with heq | hlt
        · exact (Fin.ext heq.symm : k = i) ▸ hnq
        · exact hnoq k (by omega) hk2
      · refine Or.inr ⟨by omega, hvT, fun k hk => ?_⟩
        rcases eq_or_lt_of_le hk with heq | hlt
        · exact (Fin.ext heq.symm : k = i) ▸ hnq
        · exact hnoq k (by omega)
    rw [mem_exPostFactoConfig]
    exact Or.inl ⟨i, le_rfl, ⟨v, huv, hqvi⟩, fun _ hk1 hk2 => by omega⟩

/-- Whenever no lucky guess occurs, `exPostFactoPebbling A H` is a valid parallel pebbling of `T`
on `G.toDigraph`. -/
theorem exPostFactoPebbling_valid [Fintype V] (A : ParallelROAdversary G T w) (H : Oracle G w)
    (hnl : noLuckyGuess A H) :
    ValidParallelPebbling G.toDigraph T (exPostFactoPebbling A H) := by
  refine ⟨?_, ?_⟩
  · intro t ht
    rw [length_exPostFactoPebbling] at ht
    rw [pebbleConfig_exPostFactoPebbling_succ A H ht]
    cases t with
    | zero =>
      rw [pebbleConfig_zero, ← hnl]
      exact exPostFactoConfig_step A H ⟨0, ht⟩
    | succ k =>
      rw [pebbleConfig_exPostFactoPebbling_succ A H (by omega)]
      exact exPostFactoConfig_step A H ⟨k + 1, ht⟩
  · rw [finalConfig, length_exPostFactoPebbling]
    cases hR : A.rounds with
    | zero =>
      rw [pebbleConfig_zero]
      have h0 : exPostFactoConfig A H 0 = T := by simpa [hR] using exPostFactoConfig_final A H
      rw [← h0, hnl]
    | succ m =>
      rw [pebbleConfig_exPostFactoPebbling_succ A H (by omega), ← hR, exPostFactoConfig_final]

/-- Whenever no lucky guess occurs, the cumulative memory complexity of `exPostFactoPebbling A H`
is at least `graphCMC G.toDigraph T`. -/
theorem graphCMC_le_exPostFactoPebbling [Fintype V] (A : ParallelROAdversary G T w)
    (H : Oracle G w) (hnl : noLuckyGuess A H) :
    graphCMC G.toDigraph T ≤ pebblingCMC (exPostFactoPebbling A H) :=
  graphCMC_le (exPostFactoPebbling_valid A H hnl)

end ExPostFacto

/-! ## Unified incompressibility injection for ex-post-facto pebbles -/

section Compression

variable {V : Type*} [DecidableEq V] {G : OrderedDAG V} {T : Finset V} {w : ℕ}

/-- Hint encoding, for each vertex `v ∈ S`, its first post-`r₀` usage query index (or `none` if
read from the final output) and its first post-`r₀` requery index (or `none` if never requeried). -/
@[ext]
private structure ExtractHint (S : Finset V) (q : ℕ) where
  firstUse : S → Option (Fin q)
  firstRequery : S → Option (Fin q)

private def extractHintEquiv (S : Finset V) (q : ℕ) :
    ExtractHint S q ≃ (S → Option (Fin q)) × (S → Option (Fin q)) where
  toFun h := (h.firstUse, h.firstRequery)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance (S : Finset V) (q : ℕ) : Fintype (ExtractHint S q) :=
  Fintype.ofEquiv _ (extractHintEquiv S q).symm

private theorem card_extractHint (S : Finset V) (q : ℕ) :
    Fintype.card (ExtractHint S q) = ((q + 1) ^ 2) ^ S.card := by
  rw [Fintype.card_congr (extractHintEquiv S q), Fintype.card_prod, Fintype.card_fun,
    Fintype.card_option, Fintype.card_fin, Fintype.card_coe, sq, mul_pow]

/-- Extract the predecessor label for `v` from a query `q_u` if `v ∈ G.preds q_u.vertex`. -/
private def extractFromQuery (G : OrderedDAG V) (v : V) (q_u : NodeQuery G w) :
    Option (Cslib.BitString w) :=
  ((List.finRange (G.preds q_u.vertex).length).find? fun k =>
      decide ((G.preds q_u.vertex)[k.val] = v)).map q_u.predLabels

private theorem extractFromQuery_correctQuery (H : Oracle G w) {u v : V} (hv : v ∈ G.preds u) :
    extractFromQuery G v (correctQuery G H u) = some (graphLabel G H v) := by
  change ((List.finRange (G.preds u).length).find?
      (fun k => decide ((G.preds u)[k.val] = v))).map
      (fun k => graphLabel G H (G.preds u)[k.val]) = some (graphLabel G H v)
  cases hfind : (List.finRange (G.preds u).length).find?
      (fun k => decide ((G.preds u)[k.val] = v)) with
  | none =>
    have hnone := List.find?_eq_none.mp hfind
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hv
    exact absurd (decide_eq_true hget) (hnone ⟨idx, hidx⟩ (List.mem_finRange _))
  | some k₀ =>
    have hsome := List.find?_some hfind
    have hk₀ : (G.preds u)[k₀.val] = v := of_decide_eq_true hsome
    simp only [Option.map_some, hk₀]

/-- Named result of processing one query batch in `simAnswerBatch`. -/
private structure BatchRes (G : OrderedDAG V) (w : ℕ) where
  answers : List (Cslib.BitString w)
  cursor : ℕ
  cache : List (NodeQuery G w × Cslib.BitString w)

/-- Named state of the forward simulator at step `r`. -/
private structure SimRes (A : ParallelROAdversary G T w) (r : Fin (A.rounds + 1)) where
  state : Cslib.BitString (A.stateLen r)
  cursor : ℕ
  extracted : V → Option (Cslib.BitString w)
  cache : List (NodeQuery G w × Cslib.BitString w)

/-- Phase A of round simulation: extract labels for vertices in `S` whose `firstUse` index falls
inside the current query batch. -/
private def simExtractBatch {S : Finset V} {q : ℕ} (hint : ExtractHint S q)
    (batch : List (NodeQuery G w)) (cursor : ℕ) (extracted : V → Option (Cslib.BitString w)) :
    V → Option (Cslib.BitString w) :=
  fun v =>
    (if hv : v ∈ S then
      match hint.firstUse ⟨v, hv⟩ with
      | none => none
      | some idx =>
        if h : cursor ≤ idx.val ∧ idx.val < cursor + batch.length then
          extractFromQuery G v batch[idx.val - cursor]
        else none
    else none).or (extracted v)

/-- Find the vertex in `S` (if any) whose `firstRequery` equals `cursor`. -/
private noncomputable def findRequeryVertex {S : Finset V} {q : ℕ} (hint : ExtractHint S q)
    (cursor : ℕ) : Option S :=
  S.attach.toList.find? fun v => decide ((hint.firstRequery v).map Fin.val = some cursor)

/-- Phase B of round simulation: answer each query in `batch` using `extracted` (at `firstRequery`
indices), `cache` (for repeated requeried keys), or `F` (for all remaining queries). -/
private noncomputable def simAnswerBatch {S : Finset V} {q : ℕ} (F : Oracle G w)
    (hint : ExtractHint S q) (extracted : V → Option (Cslib.BitString w)) :
    ℕ → List (NodeQuery G w × Cslib.BitString w) → List (NodeQuery G w) → BatchRes G w
  | cursor, cache, [] => ⟨[], cursor, cache⟩
  | cursor, cache, qry :: qrys =>
    let step : Cslib.BitString w × List (NodeQuery G w × Cslib.BitString w) :=
      match findRequeryVertex hint cursor with
      | some v =>
        let a := (extracted v.val).getD (fun _ => false)
        (a, (qry, a) :: cache)
      | none =>
        match cache.lookup qry with
        | some a => (a, cache)
        | none => (F qry, cache)
    let rest := simAnswerBatch F hint extracted (cursor + 1) step.2 qrys
    ⟨step.1 :: rest.answers, rest.cursor, rest.cache⟩

/-- Advance `SimRes` by a single round `j : Fin A.rounds`. -/
private noncomputable def simRound (A : ParallelROAdversary G T w) {S : Finset V} {q : ℕ}
    (hint : ExtractHint S q) (F : Oracle G w) (j : Fin A.rounds)
    (cur : SimRes A j.castSucc) : SimRes A j.succ :=
  let batch := A.queries j cur.state
  let ext' := simExtractBatch hint batch cur.cursor cur.extracted
  let bres := simAnswerBatch F hint ext' cur.cursor cur.cache batch
  ⟨A.next j cur.state bres.answers, bres.cursor, ext', bres.cache⟩

/-- Simulate `A` forward from round `r₀` to `r` (`r₀ ≤ r`) by `Fin.induction`, avoiding dependent
casts between `Fin (A.rounds + 1)` indices. -/
private noncomputable def simForward (A : ParallelROAdversary G T w) {S : Finset V} {q : ℕ}
    (r₀ : Fin (A.rounds + 1)) (hint : ExtractHint S q) (F : Oracle G w)
    (s₀ : Cslib.BitString (A.stateLen r₀)) :
    (r : Fin (A.rounds + 1)) → r₀ ≤ r → SimRes A r :=
  Fin.induction
    (fun hr =>
      have h0 : r₀ = 0 := Fin.le_zero_iff.mp hr
      ⟨h0 ▸ s₀, 0, fun _ => none, []⟩)
    (fun j ih hr =>
      if hlt : r₀ ≤ j.castSucc then
        simRound A hint F j (ih hlt)
      else
        have heq : r₀ = j.succ := le_antisymm hr (by
          rw [Fin.le_iff_val_le_val] at hlt ⊢
          simp only [Fin.val_castSucc, Fin.val_succ] at hlt ⊢
          omega)
        ⟨heq ▸ s₀, 0, fun _ => none, []⟩)

private theorem simForward_self (A : ParallelROAdversary G T w) {S : Finset V} {q : ℕ}
    (r₀ : Fin (A.rounds + 1)) (hint : ExtractHint S q) (F : Oracle G w)
    (s₀ : Cslib.BitString (A.stateLen r₀)) :
    simForward A r₀ hint F s₀ r₀ le_rfl = ⟨s₀, 0, fun _ => none, []⟩ := by
  revert s₀
  refine Fin.cases (fun s₀ => by simp [simForward]) (fun j s₀ => by simp [simForward]) r₀

private theorem simForward_succ (A : ParallelROAdversary G T w) {S : Finset V} {q : ℕ}
    (r₀ : Fin (A.rounds + 1)) (hint : ExtractHint S q) (F : Oracle G w)
    (s₀ : Cslib.BitString (A.stateLen r₀)) (j : Fin A.rounds) (hj : r₀ ≤ j.castSucc) :
    simForward A r₀ hint F s₀ j.succ (hj.trans (Fin.le_iff_val_le_val.mpr (by simp))) =
      simRound A hint F j (simForward A r₀ hint F s₀ j.castSucc hj) := by
  simp [simForward, hj]

/-- Extract the labels of all vertices in `S` by simulating `A` forward from `r₀` to `Fin.last`
and reading any remaining target labels from `A.output`. -/
private noncomputable def extractLabels (A : ParallelROAdversary G T w) {q : ℕ}
    (r₀ : Fin (A.rounds + 1)) (S : Finset V) (hint : ExtractHint S q) (F : Oracle G w)
    (s₀ : Cslib.BitString (A.stateLen r₀)) : S → Cslib.BitString w :=
  let final := simForward A r₀ hint F s₀ (Fin.last A.rounds) (Fin.le_last r₀)
  let out := A.output final.state
  fun v =>
    match hint.firstUse v with
    | none =>
      if hvT : v.val ∈ T then out ⟨v.val, hvT⟩
      else (final.extracted v.val).getD (fun _ => false)
    | some _ => (final.extracted v.val).getD (fun _ => false)

/-- Reconstruct all vertex labels of `G` from oracle `F` outside `S` and extracted labels `val` on
`S`, by well-founded recursion on `G.wf`. -/
private noncomputable def reconstructLabel (G : OrderedDAG V) (F : Oracle G w) (S : Finset V)
    (val : S → Cslib.BitString w) : V → Cslib.BitString w :=
  G.wf.fix fun v rec =>
    if hv : v ∈ S then val ⟨v, hv⟩
    else F ⟨v, fun i => rec (G.preds v)[i.val] (List.getElem_mem i.isLt)⟩

private theorem reconstructLabel_eq (F : Oracle G w) (S : Finset V) (val : S → Cslib.BitString w)
    (v : V) :
    reconstructLabel G F S val v =
      if hv : v ∈ S then val ⟨v, hv⟩
      else F ⟨v, fun i => reconstructLabel G F S val (G.preds v)[i.val]⟩ := by
  conv_lhs => rw [reconstructLabel, WellFounded.fix_eq]
  rfl

/-- Reconstruct the correct queries for all `v ∈ S` from `F` and `val`. -/
private noncomputable def reconstructKeys (G : OrderedDAG V) (F : Oracle G w) (S : Finset V)
    (val : S → Cslib.BitString w) : S → NodeQuery G w :=
  fun v => ⟨v.val, fun i => reconstructLabel G F S val (G.preds v.val)[i.val]⟩

/-- Patch oracle `H` at the exact keys `{ correctQuery G H v | v ∈ S }` with values `y`. -/
private noncomputable def patchOracle (G : OrderedDAG V) (S : Finset V) (H : Oracle G w)
    (y : S → Cslib.BitString w) : Oracle G w :=
  fun q =>
    if hv : q.vertex ∈ S then
      if q = correctQuery G H q.vertex then y ⟨q.vertex, hv⟩ else H q
    else H q

private theorem patchOracle_apply_correctQuery (S : Finset V) (H : Oracle G w)
    (y : S → Cslib.BitString w) (v : S) :
    patchOracle G S H y (correctQuery G H v.val) = y v := by
  simp [patchOracle, v.property]

private theorem patchOracle_apply_of_ne (S : Finset V) (H : Oracle G w)
    (y : S → Cslib.BitString w) {q : NodeQuery G w}
    (hne : ∀ v ∈ S, q ≠ correctQuery G H v) :
    patchOracle G S H y q = H q := by
  unfold patchOracle
  split_ifs with hv hq
  · exact absurd hq (hne q.vertex hv)
  · rfl
  · rfl

/-- Queries submitted by `A` on `H` in rounds `[r₀, r)`. -/
private def windowQueries (A : ParallelROAdversary G T w) (H : Oracle G w) (r₀ r : ℕ) :
    List (NodeQuery G w) :=
  ((List.finRange A.rounds).filter fun j => decide (r₀ ≤ j.val ∧ j.val < r)).flatMap
    (A.queryBatch H)

omit [DecidableEq V] in
private theorem windowQueries_self (A : ParallelROAdversary G T w) (H : Oracle G w) (r₀ : ℕ) :
    windowQueries A H r₀ r₀ = [] := by
  simp [windowQueries]

private theorem filter_finRange_succ (n r₀ r : ℕ) (h1 : r₀ ≤ r) (h2 : r < n) :
    ((List.finRange n).filter fun j => decide (r₀ ≤ j.val ∧ j.val < r + 1)) =
      ((List.finRange n).filter fun j => decide (r₀ ≤ j.val ∧ j.val < r)) ++ [⟨r, h2⟩] := by
  have haux : ∀ m (hm : m ≤ n),
      (((List.finRange n).take m).filter fun j => decide (r₀ ≤ j.val ∧ j.val < r + 1)) =
        (((List.finRange n).take m).filter fun j => decide (r₀ ≤ j.val ∧ j.val < r)) ++
          if r < m then [⟨r, h2⟩] else [] := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm' : m < n := by omega
      have htake : (List.finRange n).take (m + 1) = (List.finRange n).take m ++ [⟨m, hm'⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]
        simp
      rw [htake, List.filter_append, List.filter_append, ih (by omega), List.filter_singleton,
        List.filter_singleton, List.append_assoc, List.append_assoc]
      refine congrArg (List.append _) ?_
      rcases lt_trichotomy m r with hlt | rfl | hgt
      · simp [show ¬ r < m by omega, show ¬ r < m + 1 by omega, hlt, le_of_lt hlt]
      · simp [h1]
      · simp [hgt, show r < m + 1 by omega, show ¬ m ≤ r by omega, show ¬ m < r by omega]
  have hfull := haux n le_rfl
  rw [List.take_of_length_le (by simp)] at hfull
  simpa [h2] using hfull

omit [DecidableEq V] in
private theorem windowQueries_succ (A : ParallelROAdversary G T w) (H : Oracle G w)
    {r₀ : ℕ} {j : Fin A.rounds} (hj : r₀ ≤ j.val) :
    windowQueries A H r₀ (j.val + 1) = windowQueries A H r₀ j.val ++ A.queryBatch H j := by
  rw [windowQueries, filter_finRange_succ A.rounds r₀ j.val hj j.isLt, List.flatMap_append,
    List.flatMap_singleton]
  rfl

omit [DecidableEq V] in
private theorem windowQueries_prefix (A : ParallelROAdversary G T w) (H : Oracle G w)
    {r₀ r : ℕ} (h1 : r₀ ≤ r) (h2 : r ≤ A.rounds) :
    ∃ rest, windowQueries A H r₀ A.rounds = windowQueries A H r₀ r ++ rest := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h2
  have haux : ∀ k, r + k ≤ A.rounds →
      ∃ rest, windowQueries A H r₀ (r + k) = windowQueries A H r₀ r ++ rest := by
    intro k hk
    induction k with
    | zero => exact ⟨[], by simp⟩
    | succ k ih =>
      obtain ⟨rest, hrest⟩ := ih (by omega)
      have hj : r₀ ≤ (⟨r + k, by omega⟩ : Fin A.rounds).val := by dsimp only; omega
      rw [show r + (k + 1) = (r + k) + 1 by omega,
        windowQueries_succ A H (j := ⟨r + k, by omega⟩) hj, hrest, List.append_assoc]
      exact ⟨_, rfl⟩
  simpa [hm] using haux m (by omega)

omit [DecidableEq V] in
private theorem length_windowQueries_le_totalQueries (A : ParallelROAdversary G T w)
    (H : Oracle G w) (r₀ r : ℕ) : (windowQueries A H r₀ r).length ≤ A.totalQueries H := by
  have heq : ∀ l : List (Fin A.rounds), l.Nodup →
      (l.flatMap (A.queryBatch H)).length = ∑ j ∈ l.toFinset, (A.queryBatch H j).length := by
    intro l hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hl
      rw [List.flatMap_cons, List.length_append, ih hl.2, List.toFinset_cons,
        Finset.sum_insert (by simpa using hl.1)]
  rw [windowQueries, heq _ ((List.nodup_finRange A.rounds).filter _)]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

omit [DecidableEq V] in
private theorem mem_windowQueries_iff (A : ParallelROAdversary G T w) (H : Oracle G w)
    {r₀ r : ℕ} (qry : NodeQuery G w) :
    qry ∈ windowQueries A H r₀ r ↔
      ∃ j : Fin A.rounds, r₀ ≤ j.val ∧ j.val < r ∧ qry ∈ A.queryBatch H j := by
  simp only [windowQueries, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq]
  exact ⟨fun ⟨j, ⟨h1, h2⟩, h3⟩ => ⟨j, h1, h2, h3⟩, fun ⟨j, h1, h2, h3⟩ => ⟨j, ⟨h1, h2⟩, h3⟩⟩

omit [DecidableEq V] in
private theorem getElem_windowQueries_eq_full (A : ParallelROAdversary G T w)
    (H : Oracle G w) {r₀ r idx : ℕ} (h1 : r₀ ≤ r) (h2 : r ≤ A.rounds)
    (hidx : idx < (windowQueries A H r₀ r).length) :
    ∃ hidx' : idx < (windowQueries A H r₀ A.rounds).length,
      (windowQueries A H r₀ r)[idx] = (windowQueries A H r₀ A.rounds)[idx] := by
  obtain ⟨rest, hrest⟩ := windowQueries_prefix A H h1 h2
  refine ⟨by rw [hrest, List.length_append]; omega, ?_⟩
  simp [hrest, List.getElem_append_left hidx]

/-- Helper: first index in a list satisfying a decidable predicate, returning `Option (Fin q)`
when `l.length ≤ q`. -/
private def firstIndexWhere {α : Type*} (p : α → Bool) (l : List α) {q : ℕ} (hl : l.length ≤ q) :
    Option (Fin q) :=
  match h : l.findIdx? p with
  | none => none
  | some idx =>
    have hlt : idx < l.length := (List.findIdx?_eq_some_iff_getElem.mp h).1
    some ⟨idx, lt_of_lt_of_le hlt hl⟩

private theorem firstIndexWhere_eq_some {α : Type*} {p : α → Bool} {l : List α} {q : ℕ}
    {hl : l.length ≤ q} {idx : Fin q} (h : firstIndexWhere p l hl = some idx) :
    ∃ hlt : idx.val < l.length, p l[idx.val] = true ∧
      ∀ m (hm : m < idx.val), p (l[m]'(lt_trans hm hlt)) = false := by
  unfold firstIndexWhere at h
  split at h
  · cases h
  · rename_i i hi
    have hi_spec := List.findIdx?_eq_some_iff_getElem.mp hi
    cases h
    exact ⟨hi_spec.1, hi_spec.2.1, fun m hm => Bool.eq_false_iff.mpr (hi_spec.2.2 m hm)⟩

private theorem firstIndexWhere_eq_none {α : Type*} {p : α → Bool} {l : List α} {q : ℕ}
    {hl : l.length ≤ q} (h : firstIndexWhere p l hl = none) :
    ∀ x ∈ l, p x = false := by
  unfold firstIndexWhere at h
  split at h
  · rename_i hi
    exact List.findIdx?_eq_none_iff.mp hi
  · cases h

private theorem exists_firstIndexWhere_le {α : Type*} (p : α → Bool) (l : List α) {q m : ℕ}
    (hl : l.length ≤ q) (hm : m < l.length) (hp : p l[m] = true) :
    ∃ idx : Fin q, firstIndexWhere p l hl = some idx ∧ idx.val ≤ m := by
  cases h : firstIndexWhere p l hl with
  | none =>
    have hnone := firstIndexWhere_eq_none h l[m] (List.getElem_mem hm)
    rw [hp] at hnone
    cases hnone
  | some idx =>
    refine ⟨idx, rfl, ?_⟩
    have hspec := firstIndexWhere_eq_some h
    by_contra hgt
    have hfalse := hspec.2.2 m (by omega)
    rw [hp] at hfalse
    cases hfalse

/-- Construct the canonical `ExtractHint S q` from a `q`-query-bounded execution of `A` on `H`
starting at round `r₀`. -/
private noncomputable def mkHint (A : ParallelROAdversary G T w) {q : ℕ} (hq : A.IsQueryBounded q)
    (r₀ : Fin (A.rounds + 1)) (S : Finset V) (H : Oracle G w) : ExtractHint S q :=
  let suf := windowQueries A H r₀.val A.rounds
  have hsuf : suf.length ≤ q := (length_windowQueries_le_totalQueries A H _ _).trans (hq H)
  { firstUse := fun v =>
      firstIndexWhere
        (fun qry => decide (v.val ∈ G.preds qry.vertex ∧ qry = correctQuery G H qry.vertex))
        suf hsuf
    firstRequery := fun v =>
      firstIndexWhere (fun qry => decide (qry = correctQuery G H v.val)) suf hsuf }

private theorem mkHint_firstUse_some {A : ParallelROAdversary G T w} {q : ℕ}
    {hq : A.IsQueryBounded q} {r₀ : Fin (A.rounds + 1)} {S : Finset V} {H : Oracle G w}
    {v : S} {idx : Fin q} (h : (mkHint A hq r₀ S H).firstUse v = some idx) :
    ∃ hlt : idx.val < (windowQueries A H r₀.val A.rounds).length,
      v.val ∈ G.preds (windowQueries A H r₀.val A.rounds)[idx.val].vertex ∧
        (windowQueries A H r₀.val A.rounds)[idx.val] =
          correctQuery G H (windowQueries A H r₀.val A.rounds)[idx.val].vertex := by
  dsimp only [mkHint] at h
  obtain ⟨hlt, hdec, -⟩ := firstIndexWhere_eq_some h
  exact ⟨hlt, of_decide_eq_true hdec⟩

private theorem mkHint_firstUse_none {A : ParallelROAdversary G T w} {q : ℕ}
    {hq : A.IsQueryBounded q} {r₀ : Fin (A.rounds + 1)} {S : Finset V} {H : Oracle G w}
    {v : S} (h : (mkHint A hq r₀ S H).firstUse v = none)
    {qry : NodeQuery G w} (hqry : qry ∈ windowQueries A H r₀.val A.rounds) :
    ¬ (v.val ∈ G.preds qry.vertex ∧ qry = correctQuery G H qry.vertex) := by
  dsimp only [mkHint] at h
  simpa using firstIndexWhere_eq_none h qry hqry

private theorem mkHint_firstRequery_some {A : ParallelROAdversary G T w} {q : ℕ}
    {hq : A.IsQueryBounded q} {r₀ : Fin (A.rounds + 1)} {S : Finset V} {H : Oracle G w}
    {v : S} {idx : Fin q} (h : (mkHint A hq r₀ S H).firstRequery v = some idx) :
    ∃ hlt : idx.val < (windowQueries A H r₀.val A.rounds).length,
      (windowQueries A H r₀.val A.rounds)[idx.val] = correctQuery G H v.val ∧
        ∀ m (hm : m < idx.val),
          (windowQueries A H r₀.val A.rounds)[m]'(lt_trans hm hlt) ≠ correctQuery G H v.val := by
  dsimp only [mkHint] at h
  obtain ⟨hlt, hdec, hmin⟩ := firstIndexWhere_eq_some h
  exact ⟨hlt, of_decide_eq_true hdec, fun m hm => by simpa using hmin m hm⟩

private theorem mkHint_firstRequery_none {A : ParallelROAdversary G T w} {q : ℕ}
    {hq : A.IsQueryBounded q} {r₀ : Fin (A.rounds + 1)} {S : Finset V} {H : Oracle G w}
    {v : S} (h : (mkHint A hq r₀ S H).firstRequery v = none)
    {qry : NodeQuery G w} (hqry : qry ∈ windowQueries A H r₀.val A.rounds) :
    qry ≠ correctQuery G H v.val := by
  dsimp only [mkHint] at h
  simpa using firstIndexWhere_eq_none h qry hqry

/-- Key correctness lemma for `simAnswerBatch`: processing `batch` at offset `cursor` with oracle
`F` agreeing with `H` outside `{correctQuery G H v | v ∈ S}` returns `batch.map H` and preserves
the `cache` invariants. -/
private theorem simAnswerBatch_correct (A : ParallelROAdversary G T w) {q : ℕ}
    (hq : A.IsQueryBounded q) (r₀ : Fin (A.rounds + 1)) (S : Finset V)
    (H F : Oracle G w) (hF : ∀ qry, (∀ v ∈ S, qry ≠ correctQuery G H v) → F qry = H qry)
    (ext : V → Option (Cslib.BitString w))
    {batch : List (NodeQuery G w)} {cursor : ℕ}
    (hext_ok : ∀ v : S, ∀ idx, (mkHint A hq r₀ S H).firstRequery v = some idx →
      idx.val < cursor + batch.length → ext v.val = some (graphLabel G H v.val))
    (halign : ∀ (m : ℕ) (hm : m < batch.length),
      ∃ hlt : cursor + m < (windowQueries A H r₀.val A.rounds).length,
        batch[m] = (windowQueries A H r₀.val A.rounds)[cursor + m])
    {cache : List (NodeQuery G w × Cslib.BitString w)}
    (hcache_sound : ∀ entry ∈ cache,
      ∃ v ∈ S, entry.1 = correctQuery G H v ∧ entry.2 = graphLabel G H v)
    (hcache_complete : ∀ v : S, ∀ idx, (mkHint A hq r₀ S H).firstRequery v = some idx →
      idx.val < cursor → (correctQuery G H v.val, graphLabel G H v.val) ∈ cache) :
    let res := simAnswerBatch F (mkHint A hq r₀ S H) ext cursor cache batch
    res.answers = batch.map H ∧
      res.cursor = cursor + batch.length ∧
      (∀ entry ∈ res.cache,
        ∃ v ∈ S, entry.1 = correctQuery G H v ∧ entry.2 = graphLabel G H v) ∧
      (∀ v : S, ∀ idx, (mkHint A hq r₀ S H).firstRequery v = some idx →
        idx.val < cursor + batch.length →
        (correctQuery G H v.val, graphLabel G H v.val) ∈ res.cache) := by
  induction batch generalizing cursor cache with
  | nil =>
    exact ⟨rfl, rfl, hcache_sound, hcache_complete⟩
  | cons qry qrys ih =>
    set hint := mkHint A hq r₀ S H
    obtain ⟨hcur_lt, hqry_eq⟩ := halign 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at hcur_lt hqry_eq
    let step : Cslib.BitString w × List (NodeQuery G w × Cslib.BitString w) :=
      match findRequeryVertex hint cursor with
      | some v =>
        let a := (ext v.val).getD (fun _ => false)
        (a, (qry, a) :: cache)
      | none =>
        match cache.lookup qry with
        | some a => (a, cache)
        | none => (F qry, cache)
    have hstep_ans : step.1 = H qry ∧
        (∀ entry ∈ step.2,
          ∃ v ∈ S, entry.1 = correctQuery G H v ∧ entry.2 = graphLabel G H v) ∧
        (∀ v : S, ∀ idx, hint.firstRequery v = some idx →
          idx.val < cursor + 1 → (correctQuery G H v.val, graphLabel G H v.val) ∈ step.2) := by
      dsimp only [step]
      cases hfind : findRequeryVertex hint cursor with
      | some v =>
        have hfind_ok := List.find?_some hfind
        have hreq_v : (hint.firstRequery v).map Fin.val = some cursor :=
          of_decide_eq_true hfind_ok
        cases hrv : hint.firstRequery v with
        | none => simp [hrv] at hreq_v
        | some idx =>
          simp only [hrv, Option.map_some, Option.some.injEq] at hreq_v
          have ⟨_, hspec_eq, _⟩ := mkHint_firstRequery_some hrv
          have hqry_v : qry = correctQuery G H v.val :=
            hqry_eq.trans ((by congr 1; exact hreq_v.symm :
              (windowQueries A H r₀.val A.rounds)[cursor] =
                (windowQueries A H r₀.val A.rounds)[idx.val]).trans hspec_eq)
          have hext_v : ext v.val = some (graphLabel G H v.val) :=
            hext_ok v idx hrv (by simp only [List.length_cons]; omega)
          refine ⟨by simp [hext_v, hqry_v, apply_correctQuery], ?_, ?_⟩
          · intro entry hentry
            rcases List.mem_cons.mp hentry with rfl | hentry'
            · exact ⟨v.val, v.property, hqry_v, by simp [hext_v]⟩
            · exact hcache_sound entry hentry'
          · intro u uidx hru hlt
            by_cases heq : uidx.val = cursor
            · have ⟨_, hspec_u, _⟩ := mkHint_firstRequery_some hru
              have hqry_u : qry = correctQuery G H u.val :=
                hqry_eq.trans ((by congr 1; exact heq.symm :
                  (windowQueries A H r₀.val A.rounds)[cursor] =
                    (windowQueries A H r₀.val A.rounds)[uidx.val]).trans hspec_u)
              have huv : u.val = v.val := correctQuery_injective G H (hqry_u.symm.trans hqry_v)
              rw [huv, ← hqry_v]
              simp [hext_v]
            · exact List.mem_cons_of_mem _ (hcache_complete u uidx hru (by omega))
      | none =>
        have hno_req : ∀ v : S, ∀ idx, hint.firstRequery v = some idx → idx.val ≠ cursor := by
          intro v idx hrv heq
          have hnone := List.find?_eq_none.mp hfind v
            (Finset.mem_toList.mpr (Finset.mem_attach S v))
          simp [hrv, heq] at hnone
        have hcc_same : ∀ u : S, ∀ uidx, hint.firstRequery u = some uidx →
            uidx.val < cursor + 1 → (correctQuery G H u.val, graphLabel G H u.val) ∈ cache :=
          fun u uidx hru hlt =>
            hcache_complete u uidx hru (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt)
              (hno_req u uidx hru))
        cases hlook : cache.lookup qry with
        | some a =>
          obtain ⟨before, after, hlist, -⟩ := List.lookup_eq_some_iff.mp hlook
          obtain ⟨v, -, hvq, hva⟩ := hcache_sound (qry, a) (by simp [hlist])
          dsimp only at hvq hva
          exact ⟨by rw [hva, hvq, apply_correctQuery G H v], hcache_sound, hcc_same⟩
        | none =>
          have hne_all : ∀ v ∈ S, qry ≠ correctQuery G H v := by
            intro v hv hqv
            have hmem_suf : correctQuery G H v ∈ windowQueries A H r₀.val A.rounds := by
              rw [← hqv, hqry_eq]
              exact List.getElem_mem hcur_lt
            cases hrv : hint.firstRequery ⟨v, hv⟩ with
            | none => exact mkHint_firstRequery_none hrv hmem_suf rfl
            | some idx =>
              have ⟨_, _, hmin⟩ := mkHint_firstRequery_some hrv
              have hle : idx.val ≤ cursor := by
                by_contra hgt
                exact hmin cursor (by omega) (by rw [← hqry_eq, hqv])
              have hmem_cache := hcache_complete ⟨v, hv⟩ idx hrv
                (lt_of_le_of_ne hle (hno_req ⟨v, hv⟩ idx hrv))
              rw [← hqv] at hmem_cache
              have hbad := List.lookup_eq_none_iff.mp hlook (qry, graphLabel G H v) hmem_cache
              simp at hbad
          exact ⟨hF qry hne_all, hcache_sound, hcc_same⟩
    obtain ⟨hans, hcs, hcc⟩ := hstep_ans
    have hih := ih
      (fun v idx hrv hlt => hext_ok v idx hrv (by simp only [List.length_cons]; omega))
      (fun m hm => by
        obtain ⟨hlt, heq⟩ := halign (m + 1) (by simp; omega)
        exact ⟨by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 m] using heq⟩)
      hcs hcc
    have hbatch_def :
        simAnswerBatch F hint ext cursor cache (qry :: qrys) =
          let rest := simAnswerBatch F hint ext (cursor + 1) step.2 qrys
          ⟨step.1 :: rest.answers, rest.cursor, rest.cache⟩ := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hbatch_def]
      simp only [List.map_cons, hans, hih.1]
    · rw [hbatch_def]
      simp only [hih.2.1, List.length_cons]
      omega
    · rw [hbatch_def]
      exact hih.2.2.1
    · intro v idx hrv hlt
      rw [hbatch_def]
      exact hih.2.2.2 v idx hrv (by simp only [List.length_cons] at hlt; omega)

/-- Core forward-simulation invariant: on any oracle `F` agreeing with `H` outside
`{correctQuery G H v | v ∈ S}`, simulating `A` forward from `r₀` to `r` with `A.stateAt H r₀` and
`mkHint A hq r₀ S H` tracks the exact execution of `A` on `H` and extracts all `firstUse` labels
occurring before round `r`. -/
private theorem simForward_correct [Fintype V] (A : ParallelROAdversary G T w) {q : ℕ}
    (hq : A.IsQueryBounded q) (r₀ : Fin (A.rounds + 1)) (S : Finset V)
    (H F : Oracle G w) (hS : S ⊆ exPostFactoConfig A H r₀.val)
    (hF : ∀ qry, (∀ v ∈ S, qry ≠ correctQuery G H v) → F qry = H qry) :
    ∀ (r : Fin (A.rounds + 1)) (hr : r₀ ≤ r),
      let res := simForward A r₀ (mkHint A hq r₀ S H) F (A.stateAt H r₀) r hr
      res.state = A.stateAt H r ∧
      res.cursor = (windowQueries A H r₀.val r.val).length ∧
      (∀ v : S, ∀ idx, (mkHint A hq r₀ S H).firstUse v = some idx →
        idx.val < (windowQueries A H r₀.val r.val).length →
        res.extracted v.val = some (graphLabel G H v.val)) ∧
      (∀ entry ∈ res.cache,
        ∃ v ∈ S, entry.1 = correctQuery G H v ∧ entry.2 = graphLabel G H v) ∧
      (∀ v : S, ∀ idx, (mkHint A hq r₀ S H).firstRequery v = some idx →
        idx.val < (windowQueries A H r₀.val r.val).length →
        (correctQuery G H v.val, graphLabel G H v.val) ∈ res.cache) := by
  intro r
  have hbase : ∀ (r' : Fin (A.rounds + 1)) (heq : r₀ = r'),
      let res := simForward A r₀ (mkHint A hq r₀ S H) F (A.stateAt H r₀) r' (heq ▸ le_rfl)
      res.state = A.stateAt H r' ∧
      res.cursor = (windowQueries A H r₀.val r'.val).length ∧
      (∀ v : S, ∀ idx, (mkHint A hq r₀ S H).firstUse v = some idx →
        idx.val < (windowQueries A H r₀.val r'.val).length →
        res.extracted v.val = some (graphLabel G H v.val)) ∧
      (∀ entry ∈ res.cache,
        ∃ v ∈ S, entry.1 = correctQuery G H v ∧ entry.2 = graphLabel G H v) ∧
      (∀ v : S, ∀ idx, (mkHint A hq r₀ S H).firstRequery v = some idx →
        idx.val < (windowQueries A H r₀.val r'.val).length →
        (correctQuery G H v.val, graphLabel G H v.val) ∈ res.cache) := by
    rintro _ rfl
    rw [simForward_self]
    refine ⟨rfl, by simp [windowQueries_self], ?_, (fun _ h => by cases h), ?_⟩
    · intro _ _ _ hlt
      simp [windowQueries_self] at hlt
    · intro _ _ _ hlt
      simp [windowQueries_self] at hlt
  refine Fin.induction (fun hr => hbase 0 (Fin.le_zero_iff.mp hr)) ?_ r
  intro j ih hr
  by_cases hlt : r₀ ≤ j.castSucc
  · obtain ⟨hst, hcur, hext_prev, hcs_prev, hcc_prev⟩ := ih hlt
    rw [simForward_succ A r₀ _ F (A.stateAt H r₀) j hlt]
    unfold simRound
    set prevRes := simForward A r₀ (mkHint A hq r₀ S H) F (A.stateAt H r₀) j.castSucc hlt
    let batch := A.queries j prevRes.state
    have hbatch_eq : batch = A.queryBatch H j := by
      change A.queries j prevRes.state = A.queries j (A.stateAt H j.castSucc)
      rw [hst]
    have hwin_succ : windowQueries A H r₀.val j.succ.val =
        windowQueries A H r₀.val j.val ++ A.queryBatch H j :=
      windowQueries_succ A H (Fin.le_iff_val_le_val.mp hlt)
    have hcur_len : prevRes.cursor + batch.length =
        (windowQueries A H r₀.val j.succ.val).length := by
      rw [hwin_succ, List.length_append, hcur, hbatch_eq]
      rfl
    have hle_succ : r₀.val ≤ j.succ.val := by
      have := Fin.le_iff_val_le_val.mp hlt
      simp only [Fin.val_castSucc] at this
      simp only [Fin.val_succ]
      omega
    have halign : ∀ (m : ℕ) (hm : m < batch.length),
        ∃ hlt' : prevRes.cursor + m < (windowQueries A H r₀.val A.rounds).length,
          batch[m] = (windowQueries A H r₀.val A.rounds)[prevRes.cursor + m] := by
      intro m hm
      have hidx_lt : prevRes.cursor + m < (windowQueries A H r₀.val j.succ.val).length := by omega
      obtain ⟨hlt_s, hget⟩ := getElem_windowQueries_eq_full A H hle_succ
        (Nat.lt_succ_iff.mp j.succ.isLt) hidx_lt
      refine ⟨hlt_s, ?_⟩
      rw [← hget]
      have hget_app : (windowQueries A H r₀.val j.succ.val)[prevRes.cursor + m]'hidx_lt =
          (A.queryBatch H j)[m]'(hbatch_eq ▸ hm) := by
        simp only [hwin_succ]
        have hlen_j : (windowQueries A H r₀.val j.val).length = prevRes.cursor := hcur.symm
        rw [List.getElem_append_right (by omega)]
        congr 1
        omega
      rw [hget_app]
      simp [hbatch_eq]
    let ext' := simExtractBatch (mkHint A hq r₀ S H) batch prevRes.cursor prevRes.extracted
    have hext'_spec : ∀ v : S, ∀ idx, (mkHint A hq r₀ S H).firstUse v = some idx →
        idx.val < (windowQueries A H r₀.val j.succ.val).length →
        ext' v.val = some (graphLabel G H v.val) := by
      intro v idx hfu hlt_u
      by_cases hold : idx.val < (windowQueries A H r₀.val j.castSucc.val).length
      · have hprev := hext_prev v idx hfu hold
        have hnotge : ¬ (prevRes.cursor ≤ idx.val ∧ idx.val < prevRes.cursor + batch.length) :=
          by omega
        simp [ext', simExtractBatch, v.property, hfu, hnotge, hprev]
      · have hge : prevRes.cursor ≤ idx.val := by omega
        have hlt_b : idx.val < prevRes.cursor + batch.length := by omega
        have ⟨_, hv_pred, hq_corr⟩ := mkHint_firstUse_some hfu
        obtain ⟨_, hq_eq⟩ := halign (idx.val - prevRes.cursor) (by omega)
        have hadd : prevRes.cursor + (idx.val - prevRes.cursor) = idx.val := by omega
        have hprop : v.val ∈ G.preds batch[idx.val - prevRes.cursor].vertex ∧
            batch[idx.val - prevRes.cursor] =
              correctQuery G H batch[idx.val - prevRes.cursor].vertex := by
          simpa [hq_eq, hadd] using And.intro hv_pred hq_corr
        have hnow : extractFromQuery G v.val batch[idx.val - prevRes.cursor] =
            some (graphLabel G H v.val) := by
          conv_lhs => rw [hprop.2]
          exact extractFromQuery_correctQuery H hprop.1
        simp [ext', simExtractBatch, v.property, hfu, hge, hlt_b, hnow]
    have hext'_ok : ∀ v : S, ∀ idx, (mkHint A hq r₀ S H).firstRequery v = some idx →
        idx.val < prevRes.cursor + batch.length →
        ext' v.val = some (graphLabel G H v.val) := by
      intro v idx hrv hlt_r
      have ⟨_, hq_eq, _⟩ := mkHint_firstRequery_some hrv
      have hidx_w : idx.val < (windowQueries A H r₀.val j.succ.val).length := by omega
      obtain ⟨_, hget_w⟩ := getElem_windowQueries_eq_full A H hle_succ
        (Nat.lt_succ_iff.mp j.succ.isLt) hidx_w
      have hq_mem_w : correctQuery G H v.val ∈ windowQueries A H r₀.val j.succ.val := by
        rw [← hq_eq, ← hget_w]
        exact List.getElem_mem hidx_w
      obtain ⟨j_req, hj_req1, hj_req2, hq_req⟩ := (mem_windowQueries_iff A H _).mp hq_mem_w
      have hneeded : neededAfter A H r₀.val v.val :=
        (mem_exPostFactoConfig A H r₀.val v.val).mp (hS v.property)
      rcases hneeded with ⟨j_use, hj_use1, ⟨u, hvu, hqu⟩, hnoq⟩ | ⟨-, -, hnoq⟩
      · have hj_le : j_use.val ≤ j_req.val := by
          by_contra hgt
          exact hnoq j_req hj_req1 (by omega) hq_req
        have hqu_mem_w : correctQuery G H u ∈ windowQueries A H r₀.val j.succ.val :=
          (mem_windowQueries_iff A H _).mpr ⟨j_use, hj_use1, by omega, hqu⟩
        obtain ⟨m, hm_lt, hm_eq⟩ := List.getElem_of_mem hqu_mem_w
        obtain ⟨hm_s, hget_m⟩ := getElem_windowQueries_eq_full A H hle_succ
          (Nat.lt_succ_iff.mp j.succ.isLt) hm_lt
        have hp_m : decide (v.val ∈ G.preds (windowQueries A H r₀.val A.rounds)[m].vertex ∧
            (windowQueries A H r₀.val A.rounds)[m] =
              correctQuery G H (windowQueries A H r₀.val A.rounds)[m].vertex) = true := by
          rw [← hget_m, hm_eq]
          simp [hvu]
        obtain ⟨uIdx, huIdx, huLe⟩ := exists_firstIndexWhere_le
          (fun qry => decide (v.val ∈ G.preds qry.vertex ∧ qry = correctQuery G H qry.vertex))
          (windowQueries A H r₀.val A.rounds)
          ((length_windowQueries_le_totalQueries A H _ _).trans (hq H)) hm_s hp_m
        exact hext'_spec v uIdx huIdx (by omega)
      · exact absurd hq_req (hnoq j_req hj_req1)
    have hbatch_res := simAnswerBatch_correct A hq r₀ S H F hF ext' hext'_ok halign
      hcs_prev (by rw [hcur]; exact hcc_prev)
    refine ⟨?_, hbatch_res.2.1.trans hcur_len, hext'_spec, hbatch_res.2.2.1, ?_⟩
    · dsimp only
      rw [hbatch_res.1, ParallelROAdversary.stateAt_succ, hbatch_eq, hst]
      rfl
    · intro v idx hrv hlt_r
      exact hbatch_res.2.2.2 v idx hrv (by omega)
  · exact hbase j.succ (le_antisymm hr (by
      rw [Fin.le_iff_val_le_val] at hlt ⊢
      simp only [Fin.val_castSucc, Fin.val_succ] at hlt ⊢
      omega))

/-- Extracting labels from `patchOracle G S H y` recovers the exact true labels of `S` under `H`,
completely independent of `y`. -/
private theorem extractLabels_patchOracle [Fintype V] (A : ParallelROAdversary G T w) {q : ℕ}
    (hq : A.IsQueryBounded q) (r₀ : Fin (A.rounds + 1)) (S : Finset V) (H : Oracle G w)
    (hsuc : A.succeeds H) (hS : S ⊆ exPostFactoConfig A H r₀.val) (y : S → Cslib.BitString w) :
    extractLabels A r₀ S (mkHint A hq r₀ S H) (patchOracle G S H y) (A.stateAt H r₀) =
      fun v => graphLabel G H v.val := by
  have hF : ∀ qry, (∀ v ∈ S, qry ≠ correctQuery G H v) → patchOracle G S H y qry = H qry :=
    fun qry hne => patchOracle_apply_of_ne S H y hne
  have hsim := simForward_correct A hq r₀ S H (patchOracle G S H y) hS hF
    (Fin.last A.rounds) (Fin.le_last r₀)
  funext v
  unfold extractLabels
  cases hfu : (mkHint A hq r₀ S H).firstUse v with
  | none =>
    have hneeded : neededAfter A H r₀.val v.val :=
      (mem_exPostFactoConfig A H r₀.val v.val).mp (hS v.property)
    have hvT : v.val ∈ T := by
      rcases hneeded with ⟨j, hj, ⟨u, hvu, hqu⟩, -⟩ | ⟨-, hvT, -⟩
      · have hmem : correctQuery G H u ∈ windowQueries A H r₀.val A.rounds :=
          (mem_windowQueries_iff A H _).mpr ⟨j, hj, j.isLt, hqu⟩
        exact absurd ⟨hvu, rfl⟩ (mkHint_firstUse_none hfu hmem)
      · exact hvT
    simp only [hvT, ↓reduceDIte]
    rw [hsim.1]
    exact congrFun hsuc ⟨v.val, hvT⟩
  | some idx =>
    have ⟨hlt, _, _⟩ := mkHint_firstUse_some hfu
    have hext := hsim.2.2.1 v idx hfu (by simpa [Fin.val_last] using hlt)
    simp [hext]

/-- Topological reconstruction on `patchOracle G S H y` using the true labels on `S` recovers
`graphLabel G H` on every vertex of `G`. -/
private theorem reconstructLabel_patchOracle (S : Finset V) (H : Oracle G w)
    (y : S → Cslib.BitString w) (v : V) :
    reconstructLabel G (patchOracle G S H y) S (fun u => graphLabel G H u.val) v =
      graphLabel G H v := by
  induction v using G.wf.induction with
  | _ v ih =>
    rw [reconstructLabel_eq]
    split_ifs with hv
    · rfl
    · have hq :
          (⟨v, fun i => reconstructLabel G (patchOracle G S H y) S
              (fun u => graphLabel G H u.val) (G.preds v)[i.val]⟩ : NodeQuery G w) =
            correctQuery G H v := by
        ext
        · rfl
        · refine heq_of_eq (funext fun i => ?_)
          exact ih (G.preds v)[i.val] (List.getElem_mem i.isLt)
      have hne : ∀ u ∈ S, correctQuery G H v ≠ correctQuery G H u := fun u hu hvu =>
        hv ((correctQuery_injective G H hvu).symm ▸ hu)
      rw [hq, patchOracle_apply_of_ne S H y hne, apply_correctQuery G H v]

private theorem reconstructKeys_patchOracle (S : Finset V) (H : Oracle G w)
    (y : S → Cslib.BitString w) :
    reconstructKeys G (patchOracle G S H y) S (fun u => graphLabel G H u.val) =
      fun v => correctQuery G H v.val := by
  funext v
  ext
  · rfl
  · refine heq_of_eq (funext fun i => ?_)
    exact reconstructLabel_patchOracle S H y (G.preds v.val)[i.val]

/-- Fiber incompressibility bound: for fixed round `r₀`, pebble subset `S`, state `s₀`, and hint
`hint`, the set of matching oracles `Good` satisfies `Good.card * (2^w)^|S| ≤ |Oracle G w|`. -/
private theorem card_fiber_le [Fintype V] (A : ParallelROAdversary G T w) {q : ℕ}
    (hq : A.IsQueryBounded q) (r₀ : Fin (A.rounds + 1)) (S : Finset V)
    (s₀ : Cslib.BitString (A.stateLen r₀)) (hint : ExtractHint S q) :
    eventCard (fun H : Oracle G w =>
        A.succeeds H ∧ S ⊆ exPostFactoConfig A H r₀.val ∧
          A.stateAt H r₀ = s₀ ∧ mkHint A hq r₀ S H = hint) * (2 ^ w) ^ S.card ≤
      Fintype.card (Oracle G w) := by
  classical
  let Good := Finset.univ.filter fun H : Oracle G w =>
    A.succeeds H ∧ S ⊆ exPostFactoConfig A H r₀.val ∧
      A.stateAt H r₀ = s₀ ∧ mkHint A hq r₀ S H = hint
  let Φ : Good × (S → Cslib.BitString w) → Oracle G w :=
    fun p => patchOracle G S p.1.val p.2
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨⟨H₁, hH₁⟩, y₁⟩ ⟨⟨H₂, hH₂⟩, y₂⟩ heq
    simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and] at hH₁ hH₂
    obtain ⟨hsuc₁, hS₁, hst₁, hhint₁⟩ := hH₁
    obtain ⟨hsuc₂, hS₂, hst₂, hhint₂⟩ := hH₂
    let H' : Oracle G w := patchOracle G S H₁ y₁
    have hH'₂ : H' = patchOracle G S H₂ y₂ := heq
    have hval₁ : extractLabels A r₀ S hint H' s₀ = fun v => graphLabel G H₁ v.val := by
      rw [← hst₁, ← hhint₁]
      exact extractLabels_patchOracle A hq r₀ S H₁ hsuc₁ hS₁ y₁
    have hval₂ : extractLabels A r₀ S hint H' s₀ = fun v => graphLabel G H₂ v.val := by
      rw [hH'₂, ← hst₂, ← hhint₂]
      exact extractLabels_patchOracle A hq r₀ S H₂ hsuc₂ hS₂ y₂
    have hval_eq : ∀ v : S, graphLabel G H₁ v.val = graphLabel G H₂ v.val :=
      fun v => congrFun (hval₁.symm.trans hval₂) v
    have hkeys₁ : reconstructKeys G H' S (extractLabels A r₀ S hint H' s₀) =
        fun v => correctQuery G H₁ v.val := hval₁ ▸ reconstructKeys_patchOracle S H₁ y₁
    have hkeys₂ : reconstructKeys G H' S (extractLabels A r₀ S hint H' s₀) =
        fun v => correctQuery G H₂ v.val := by
      rw [hval₂, hH'₂]
      exact reconstructKeys_patchOracle S H₂ y₂
    have hkey_eq : ∀ v : S, correctQuery G H₁ v.val = correctQuery G H₂ v.val :=
      fun v => congrFun (hkeys₁.symm.trans hkeys₂) v
    have hHeq : H₁ = H₂ := by
      funext qry
      by_cases hq₁ : ∃ v ∈ S, qry = correctQuery G H₁ v
      · obtain ⟨v, hv, hqv⟩ := hq₁
        have hq₂ : qry = correctQuery G H₂ v := hqv.trans (hkey_eq ⟨v, hv⟩)
        calc H₁ qry = H₁ (correctQuery G H₁ v) := by rw [hqv]
          _ = graphLabel G H₁ v := apply_correctQuery G H₁ v
          _ = graphLabel G H₂ v := hval_eq ⟨v, hv⟩
          _ = H₂ (correctQuery G H₂ v) := (apply_correctQuery G H₂ v).symm
          _ = H₂ qry := by rw [hq₂]
      · have hne₁ : ∀ v ∈ S, qry ≠ correctQuery G H₁ v := fun v hv hqv => hq₁ ⟨v, hv, hqv⟩
        have hne₂ : ∀ v ∈ S, qry ≠ correctQuery G H₂ v :=
          fun v hv hqv => hq₁ ⟨v, hv, hqv.trans (hkey_eq ⟨v, hv⟩).symm⟩
        exact (patchOracle_apply_of_ne S H₁ y₁ hne₁).symm.trans
          ((congrFun heq qry).trans (patchOracle_apply_of_ne S H₂ y₂ hne₂))
    have hyeq : y₁ = y₂ := by
      funext v
      calc y₁ v = patchOracle G S H₁ y₁ (correctQuery G H₁ v.val) :=
            (patchOracle_apply_correctQuery S H₁ y₁ v).symm
        _ = patchOracle G S H₂ y₂ (correctQuery G H₂ v.val) :=
            (hkey_eq v) ▸ congrFun heq (correctQuery G H₁ v.val)
        _ = y₂ v := patchOracle_apply_correctQuery S H₂ y₂ v
    exact Prod.ext (Subtype.ext hHeq) hyeq
  have hcard := Fintype.card_le_of_injective Φ hΦ_inj
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_coe,
    Cslib.BitString.card] at hcard
  rw [eventCard_eq_card_filter]
  exact hcard

/-- **Unified incompressibility bound for ex-post-facto pebbles**: for any `q`-query-bounded
`pROM` adversary `A`, any step `r₀ : Fin (A.rounds + 1)`, and any subset `S : Finset V`, the
number of oracles `H` on which `A` succeeds and `S ⊆ exPostFactoConfig A H r₀` satisfies
`eventCard * (2^w)^|S| ≤ 2^(A.stateLen r₀) * ((q + 1)^2)^|S| * |Oracle G w|`. -/
theorem card_subset_exPostFacto_le [Fintype V] (A : ParallelROAdversary G T w) {q : ℕ}
    (hq : A.IsQueryBounded q) (r₀ : Fin (A.rounds + 1)) (S : Finset V) :
    eventCard (fun H : Oracle G w => A.succeeds H ∧ S ⊆ exPostFactoConfig A H r₀.val) *
        (2 ^ w) ^ S.card ≤
      2 ^ (A.stateLen r₀) * ((q + 1) ^ 2) ^ S.card * Fintype.card (Oracle G w) := by
  classical
  let All := Finset.univ.filter fun H : Oracle G w =>
    A.succeeds H ∧ S ⊆ exPostFactoConfig A H r₀.val
  let Fiber : Cslib.BitString (A.stateLen r₀) × ExtractHint S q → Finset (Oracle G w) :=
    fun p => Finset.univ.filter fun H : Oracle G w =>
      A.succeeds H ∧ S ⊆ exPostFactoConfig A H r₀.val ∧
        A.stateAt H r₀ = p.1 ∧ mkHint A hq r₀ S H = p.2
  have hsub : All ⊆ Finset.univ.biUnion Fiber := by
    intro H hH
    simp only [All, Finset.mem_filter, Finset.mem_univ, true_and] at hH
    refine Finset.mem_biUnion.mpr ⟨(A.stateAt H r₀, mkHint A hq r₀ S H), Finset.mem_univ _, ?_⟩
    simp [Fiber, hH.1, hH.2]
  have hcard_all : All.card ≤ ∑ p : Cslib.BitString (A.stateLen r₀) × ExtractHint S q,
      (Fiber p).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  rw [eventCard_eq_card_filter]
  calc All.card * (2 ^ w) ^ S.card
      ≤ (∑ p : Cslib.BitString (A.stateLen r₀) × ExtractHint S q, (Fiber p).card) *
          (2 ^ w) ^ S.card := Nat.mul_le_mul_right _ hcard_all
    _ = ∑ p : Cslib.BitString (A.stateLen r₀) × ExtractHint S q,
          (Fiber p).card * (2 ^ w) ^ S.card := Finset.sum_mul _ _ _
    _ ≤ ∑ _ : Cslib.BitString (A.stateLen r₀) × ExtractHint S q,
          Fintype.card (Oracle G w) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have h := card_fiber_le A hq r₀ S p.1 p.2
        rwa [eventCard_eq_card_filter] at h
    _ = Fintype.card (Cslib.BitString (A.stateLen r₀) × ExtractHint S q) *
          Fintype.card (Oracle G w) := by simp
    _ = 2 ^ (A.stateLen r₀) * ((q + 1) ^ 2) ^ S.card * Fintype.card (Oracle G w) := by
        rw [Fintype.card_prod, Cslib.BitString.card, card_extractHint]

end Compression

/-! ## Alwen–Serbinenko cumulative state complexity lower bounds -/

section LowerBound

variable {V : Type} [Fintype V] [DecidableEq V] {G : OrderedDAG V} {T : Finset V} {w : ℕ}

/-- Elementary finite geometric-tail bound: for `r ≥ 2` and any `n : ℕ`,
`∑ p ∈ Finset.Icc 1 n, (p : ℝ) / ((2 : ℝ) ^ r) ^ p ≤ 2 / (2 : ℝ) ^ r`. -/
private theorem sum_Icc_mul_div_pow_le {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    ∑ p ∈ Finset.Icc 1 n, (p : ℝ) / ((2 : ℝ) ^ r) ^ p ≤ 2 / (2 : ℝ) ^ r := by
  have hc_ge : (4 : ℝ) ≤ (2 : ℝ) ^ r := by
    exact_mod_cast (show 2 ^ 2 ≤ 2 ^ r from Nat.pow_le_pow_right (by omega) hr)
  have hc_pos : (0 : ℝ) < (2 : ℝ) ^ r := by linarith
  have hgeom : ∀ m : ℕ,
      ∑ p ∈ Finset.Icc 1 m, ((1 : ℝ) / 2) ^ (p - 1) ≤ 2 - 2 * ((1 : ℝ) / 2) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      simp only [Nat.add_sub_cancel, pow_succ]
      linarith
  have hnat_le : ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ (2 : ℝ) ^ (p - 1) := by
    intro p hp
    induction p with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simp
      | succ j =>
        have hih := ih (by omega)
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        simp only [Nat.add_sub_cancel, pow_succ] at hih ⊢
        push_cast at hih ⊢
        linarith
  have hratio : 2 / (2 : ℝ) ^ r ≤ (1 : ℝ) / 2 := by
    rw [div_le_div_iff₀ hc_pos (by norm_num)]
    linarith
  calc ∑ p ∈ Finset.Icc 1 n, (p : ℝ) / ((2 : ℝ) ^ r) ^ p
      ≤ ∑ p ∈ Finset.Icc 1 n, (1 / (2 : ℝ) ^ r) * ((1 : ℝ) / 2) ^ (p - 1) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp).1
        have hpow_eq : ((2 : ℝ) ^ r) ^ p = (2 : ℝ) ^ r * ((2 : ℝ) ^ r) ^ (p - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hp1]
        have hstep1 : (p : ℝ) / ((2 : ℝ) ^ r) ^ p ≤ (2 : ℝ) ^ (p - 1) / ((2 : ℝ) ^ r) ^ p :=
          div_le_div_of_nonneg_right (hnat_le p hp1) (by positivity)
        have hstep2 : (2 : ℝ) ^ (p - 1) / ((2 : ℝ) ^ r) ^ p =
            (1 / (2 : ℝ) ^ r) * (2 / (2 : ℝ) ^ r) ^ (p - 1) := by
          rw [hpow_eq, div_pow]
          field_simp
        exact hstep1.trans (hstep2.le.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hratio _) (by positivity)))
    _ = (1 / (2 : ℝ) ^ r) * ∑ p ∈ Finset.Icc 1 n, ((1 : ℝ) / 2) ^ (p - 1) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / (2 : ℝ) ^ r) * 2 := mul_le_mul_of_nonneg_left
        ((hgeom n).trans (sub_le_self 2 (by positivity))) (by positivity)
    _ = 2 / (2 : ℝ) ^ r := by ring

/-- Lucky-guess bound: the probability that `A` succeeds while making a lucky guess
(`¬ noLuckyGuess A H`) is at most `|V| * (q + 1)^2 / 2^w`. -/
private theorem card_luckyGuess_le (A : ParallelROAdversary G T w) {q : ℕ}
    (hq : A.IsQueryBounded q) :
    (eventCard (fun H : Oracle G w => A.succeeds H ∧ ¬ noLuckyGuess A H) : ℝ) /
        (Fintype.card (Oracle G w) : ℝ) ≤
      ((Fintype.card V * (q + 1) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ w := by
  classical
  let Lucky := Finset.univ.filter fun H : Oracle G w => A.succeeds H ∧ ¬ noLuckyGuess A H
  let ByVert : V → Finset (Oracle G w) := fun v =>
    Finset.univ.filter fun H : Oracle G w => A.succeeds H ∧ {v} ⊆ exPostFactoConfig A H 0
  have hsub : Lucky ⊆ Finset.univ.biUnion ByVert := by
    intro H hH
    have hH' := (Finset.mem_filter.mp hH).2
    obtain ⟨v, hv⟩ := Finset.ne_empty_iff_nonempty.mp hH'.2
    exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, by simp [ByVert, hH'.1, hv]⟩
  have hnat : Lucky.card * 2 ^ w ≤ Fintype.card V * (q + 1) ^ 2 * Fintype.card (Oracle G w) := by
    calc Lucky.card * 2 ^ w
        ≤ (∑ v : V, (ByVert v).card) * 2 ^ w :=
          Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
      _ = ∑ v : V, (ByVert v).card * 2 ^ w := Finset.sum_mul _ _ _
      _ ≤ ∑ _ : V, (q + 1) ^ 2 * Fintype.card (Oracle G w) := Finset.sum_le_sum fun v _ => by
          have h := card_subset_exPostFacto_le A hq 0 {v}
          rw [eventCard_eq_card_filter] at h
          simpa [ByVert] using h
      _ = Fintype.card V * (q + 1) ^ 2 * Fintype.card (Oracle G w) := by simp [Nat.mul_assoc]
  rw [eventCard_eq_card_filter, div_le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos) (by positivity)]
  exact_mod_cast hnat

/-- Per-round cardinality tail bound for the no-lucky-guess success event. -/
private theorem card_round_pebbleCount_le (A : ParallelROAdversary G T w) {q b : ℕ}
    (hq : A.IsQueryBounded q) (hb : Fintype.card V * (q + 1) ^ 2 ≤ 2 ^ b)
    (i : Fin A.rounds) (p : ℕ) :
    (eventCard (fun H : Oracle G w => A.succeeds H ∧ noLuckyGuess A H ∧
        (exPostFactoConfig A H (i.val + 1)).card = p) : ℝ) /
        (Fintype.card (Oracle G w) : ℝ) ≤
      (2 : ℝ) ^ (A.stateBits i) * ((2 : ℝ) ^ b) ^ p / ((2 : ℝ) ^ w) ^ p := by
  classical
  let E := Finset.univ.filter fun H : Oracle G w =>
    A.succeeds H ∧ noLuckyGuess A H ∧ (exPostFactoConfig A H (i.val + 1)).card = p
  let BySet : Finset V → Finset (Oracle G w) := fun S =>
    Finset.univ.filter fun H : Oracle G w => A.succeeds H ∧ S ⊆ exPostFactoConfig A H (i.val + 1)
  have hsub : E ⊆ ((Finset.univ : Finset V).powersetCard p).biUnion BySet := by
    intro H hH
    have hH' := (Finset.mem_filter.mp hH).2
    exact Finset.mem_biUnion.mpr ⟨exPostFactoConfig A H (i.val + 1),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hH'.2.2⟩, by simp [BySet, hH'.1]⟩
  have hnat :
      E.card * (2 ^ w) ^ p ≤ 2 ^ (A.stateBits i) * (2 ^ b) ^ p * Fintype.card (Oracle G w) := by
    calc E.card * (2 ^ w) ^ p
        ≤ (∑ S ∈ (Finset.univ : Finset V).powersetCard p, (BySet S).card) * (2 ^ w) ^ p :=
          Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
      _ = ∑ S ∈ (Finset.univ : Finset V).powersetCard p, (BySet S).card * (2 ^ w) ^ p :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ _ ∈ (Finset.univ : Finset V).powersetCard p,
            2 ^ (A.stateBits i) * ((q + 1) ^ 2) ^ p * Fintype.card (Oracle G w) :=
          Finset.sum_le_sum fun S hS => by
            have hScard : S.card = p := (Finset.mem_powersetCard.mp hS).2
            have h := card_subset_exPostFacto_le A hq i.succ S
            rw [eventCard_eq_card_filter] at h
            simpa [BySet, hScard] using h
      _ = (Fintype.card V).choose p *
            (2 ^ (A.stateBits i) * ((q + 1) ^ 2) ^ p * Fintype.card (Oracle G w)) := by
          simp [Finset.card_powersetCard]
      _ ≤ (Fintype.card V) ^ p *
            (2 ^ (A.stateBits i) * ((q + 1) ^ 2) ^ p * Fintype.card (Oracle G w)) :=
          Nat.mul_le_mul_right _ (Nat.choose_le_pow (Fintype.card V) p)
      _ = 2 ^ (A.stateBits i) * (Fintype.card V * (q + 1) ^ 2) ^ p *
            Fintype.card (Oracle G w) := by
          rw [mul_pow]
          ring
      _ ≤ 2 ^ (A.stateBits i) * (2 ^ b) ^ p * Fintype.card (Oracle G w) := by gcongr
  rw [eventCard_eq_card_filter, div_le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos) (by positivity)]
  exact_mod_cast hnat

/-- Expected pebble count at round `i` on the no-lucky-guess success event. -/
private theorem round_expected_pebbles_le (A : ParallelROAdversary G T w) {q b h r : ℕ}
    (hq : A.IsQueryBounded q) (hb : Fintype.card V * (q + 1) ^ 2 ≤ 2 ^ b)
    (hw : h + r + b ≤ w) (hh : 1 ≤ h) (hr : 2 ≤ r) (i : Fin A.rounds) :
    let GoodSet :=
      open scoped Classical in
      Finset.univ.filter fun H : Oracle G w => A.succeeds H ∧ noLuckyGuess A H
    (h : ℝ) * ((∑ H ∈ GoodSet, ((exPostFactoConfig A H (i.val + 1)).card : ℝ)) /
        (Fintype.card (Oracle G w) : ℝ)) ≤
      (A.stateBits i : ℝ) * ((GoodSet.card : ℝ) / (Fintype.card (Oracle G w) : ℝ)) +
        (2 * h : ℝ) / (2 : ℝ) ^ r := by
  classical
  intro GoodSet
  let n := Fintype.card V
  let O := (Fintype.card (Oracle G w) : ℝ)
  have hO_pos : (0 : ℝ) < O := Nat.cast_pos.mpr Fintype.card_pos
  let slice : ℕ → Finset (Oracle G w) := fun p =>
    GoodSet.filter fun H => (exPostFactoConfig A H (i.val + 1)).card = p
  have hfiber :
      ∑ H ∈ GoodSet, ((exPostFactoConfig A H (i.val + 1)).card : ℝ) =
        ∑ p ∈ Finset.Icc 1 n, (p : ℝ) * ((slice p).card : ℝ) := by
    have hsum0 :
        ∑ H ∈ GoodSet, ((exPostFactoConfig A H (i.val + 1)).card : ℝ) =
          ∑ p ∈ Finset.range (n + 1),
            ∑ H ∈ slice p, ((exPostFactoConfig A H (i.val + 1)).card : ℝ) :=
      (Finset.sum_fiberwise_of_maps_to
        (fun H _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _))) _).symm
    have hzero : ∑ H ∈ slice 0, ((exPostFactoConfig A H (i.val + 1)).card : ℝ) = 0 :=
      Finset.sum_eq_zero fun H hH => by simp [(Finset.mem_filter.mp hH).2]
    rw [hsum0, Finset.sum_range_succ', hzero, add_zero]
    refine Finset.sum_nbij Nat.succ
      (fun j hj => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
      (fun _ _ _ _ heq => Nat.succ.inj heq)
      (fun p hp =>
        ⟨p - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hp; omega),
          by have := Finset.mem_Icc.mp hp; omega⟩)
      (fun j _ => by
        rw [Finset.sum_congr rfl (g := fun _ => ((j + 1 : ℕ) : ℝ))
          (fun H hH => by simp [(Finset.mem_filter.mp hH).2]),
          Finset.sum_const, nsmul_eq_mul, mul_comm])
  let k := A.stateBits i / h
  let lowSet := (Finset.Icc 1 n).filter fun p => p ≤ k
  let highSet := (Finset.Icc 1 n).filter fun p => ¬ (p ≤ k)
  have hlow :
      (h : ℝ) * (∑ p ∈ lowSet, (p : ℝ) * (((slice p).card : ℝ) / O)) ≤
        (A.stateBits i : ℝ) * ((GoodSet.card : ℝ) / O) := by
    have hdisj_sum : ∑ p ∈ lowSet, (slice p).card ≤ GoodSet.card := by
      rw [← Finset.card_biUnion (fun p₁ _ p₂ _ hne => Finset.disjoint_left.mpr fun H h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
      exact Finset.card_le_card fun H hH =>
        let ⟨_, _, hpH⟩ := Finset.mem_biUnion.mp hH
        (Finset.mem_filter.mp hpH).1
    have hhk : ((h * k : ℕ) : ℝ) ≤ (A.stateBits i : ℝ) := by
      exact_mod_cast Nat.mul_div_le (A.stateBits i) h
    calc (h : ℝ) * (∑ p ∈ lowSet, (p : ℝ) * (((slice p).card : ℝ) / O))
        ≤ (h : ℝ) * (∑ p ∈ lowSet, (k : ℝ) * (((slice p).card : ℝ) / O)) := by
          gcongr with p hp
          exact_mod_cast (Finset.mem_filter.mp hp).2
      _ = ((h * k : ℕ) : ℝ) * ((∑ p ∈ lowSet, ((slice p).card : ℝ)) / O) := by
          rw [← Finset.mul_sum, ← Finset.sum_div, Nat.cast_mul]
          ring
      _ ≤ (A.stateBits i : ℝ) * ((GoodSet.card : ℝ) / O) := by
          gcongr
          exact_mod_cast hdisj_sum
  have hhigh :
      ∑ p ∈ highSet, (p : ℝ) * (((slice p).card : ℝ) / O) ≤ 2 / (2 : ℝ) ^ r := by
    calc ∑ p ∈ highSet, (p : ℝ) * (((slice p).card : ℝ) / O)
        ≤ ∑ p ∈ highSet, (p : ℝ) / ((2 : ℝ) ^ r) ^ p := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpgt : A.stateBits i / h < p := Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2
          have hexp : A.stateBits i + b * p + r * p ≤ w * p := by
            have h1 : A.stateBits i < h * (A.stateBits i / h + 1) := by
              have := Nat.div_add_mod (A.stateBits i) h
              have := Nat.mod_lt (A.stateBits i) (by omega : 0 < h)
              have : h * (A.stateBits i / h + 1) = h * (A.stateBits i / h) + h := by ring
              omega
            have h2 : A.stateBits i < h * p := lt_of_lt_of_le h1 (Nat.mul_le_mul_left h hpgt)
            have h3 : (h + r + b) * p ≤ w * p := Nat.mul_le_mul_right p hw
            have h4 : (h + r + b) * p = h * p + r * p + b * p := by ring
            omega
          have hpow : (2 : ℝ) ^ (A.stateBits i) * ((2 : ℝ) ^ b) ^ p / ((2 : ℝ) ^ w) ^ p ≤
              1 / ((2 : ℝ) ^ r) ^ p := by
            rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
            have hnat : 2 ^ (A.stateBits i) * (2 ^ b) ^ p * (2 ^ r) ^ p ≤ (2 ^ w) ^ p := by
              rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
              exact Nat.pow_le_pow_right (by omega) hexp
            exact_mod_cast hnat
          have hslice : ((slice p).card : ℝ) / O ≤
              (2 : ℝ) ^ (A.stateBits i) * ((2 : ℝ) ^ b) ^ p / ((2 : ℝ) ^ w) ^ p := by
            have heq : (slice p).card = eventCard (fun H : Oracle G w =>
                A.succeeds H ∧ noLuckyGuess A H ∧
                  (exPostFactoConfig A H (i.val + 1)).card = p) := by
              rw [eventCard_eq_card_filter]
              exact congrArg Finset.card (by ext H; simp [slice, GoodSet, and_assoc])
            rw [heq]
            exact card_round_pebbleCount_le A hq hb i p
          calc (p : ℝ) * (((slice p).card : ℝ) / O)
              ≤ (p : ℝ) * (1 / ((2 : ℝ) ^ r) ^ p) :=
                mul_le_mul_of_nonneg_left (hslice.trans hpow) (Nat.cast_nonneg p)
            _ = (p : ℝ) / ((2 : ℝ) ^ r) ^ p := by ring
      _ ≤ ∑ p ∈ Finset.Icc 1 n, (p : ℝ) / ((2 : ℝ) ^ r) ^ p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
            positivity
      _ ≤ 2 / (2 : ℝ) ^ r := sum_Icc_mul_div_pow_le hr n
  have hrewrite :
      (∑ H ∈ GoodSet, ((exPostFactoConfig A H (i.val + 1)).card : ℝ)) / O =
        (∑ p ∈ lowSet, (p : ℝ) * (((slice p).card : ℝ) / O)) +
          ∑ p ∈ highSet, (p : ℝ) * (((slice p).card : ℝ) / O) := by
    rw [hfiber, Finset.sum_div,
      Finset.sum_congr rfl (fun _ _ => by ring : ∀ p ∈ Finset.Icc 1 n,
        (p : ℝ) * ((slice p).card : ℝ) / O = (p : ℝ) * (((slice p).card : ℝ) / O))]
    exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun p => p ≤ k) _).symm
  rw [hrewrite, mul_add]
  have hhigh' : (h : ℝ) * (∑ p ∈ highSet, (p : ℝ) * (((slice p).card : ℝ) / O)) ≤
      (2 * h : ℝ) / (2 : ℝ) ^ r := by
    calc (h : ℝ) * (∑ p ∈ highSet, (p : ℝ) * (((slice p).card : ℝ) / O))
        ≤ (h : ℝ) * (2 / (2 : ℝ) ^ r) := mul_le_mul_of_nonneg_left hhigh (Nat.cast_nonneg h)
      _ = (2 * h : ℝ) / (2 : ℝ) ^ r := by ring
  linarith

/-- Core no-lucky-guess tradeoff: summing `round_expected_pebbles_le` over all rounds `i`. -/
private theorem goodSet_tradeoff (A : ParallelROAdversary G T w) {q b h r : ℕ}
    (hq : A.IsQueryBounded q) (hb : Fintype.card V * (q + 1) ^ 2 ≤ 2 ^ b)
    (hw : h + r + b ≤ w) (hh : 1 ≤ h) (hr : 2 ≤ r) :
    ((h * graphCMC G.toDigraph T : ℕ) : ℝ) *
        ((eventCard (fun H : Oracle G w => A.succeeds H ∧ noLuckyGuess A H) : ℝ) /
          (Fintype.card (Oracle G w) : ℝ)) ≤
      (A.cumulativeState : ℝ) *
        ((eventCard (fun H : Oracle G w => A.succeeds H ∧ noLuckyGuess A H) : ℝ) /
          (Fintype.card (Oracle G w) : ℝ)) +
        (2 * A.rounds * h : ℝ) / (2 : ℝ) ^ r := by
  classical
  let GoodSet := Finset.univ.filter fun H : Oracle G w => A.succeeds H ∧ noLuckyGuess A H
  let O := (Fintype.card (Oracle G w) : ℝ)
  have hO_pos : (0 : ℝ) < O := Nat.cast_pos.mpr Fintype.card_pos
  have hcmc_pt : ∀ H ∈ GoodSet,
      (graphCMC G.toDigraph T : ℝ) ≤
        ∑ i : Fin A.rounds, ((exPostFactoConfig A H (i.val + 1)).card : ℝ) := by
    intro H hH
    have hnl : noLuckyGuess A H := (Finset.mem_filter.mp hH).2.2
    have hle := graphCMC_le_exPostFactoPebbling A H hnl
    have hsum_eq : pebblingCMC (exPostFactoPebbling A H) =
        ∑ i : Fin A.rounds, (exPostFactoConfig A H (i.val + 1)).card := by
      simp only [pebblingCMC, exPostFactoPebbling, List.map_map, Function.comp_def]
      exact (Fin.sum_univ_def _).symm
    rw [hsum_eq] at hle
    exact_mod_cast hle
  have hsum_cmc :
      ((h * graphCMC G.toDigraph T : ℕ) : ℝ) * ((GoodSet.card : ℝ) / O) ≤
        ∑ i : Fin A.rounds,
          (h : ℝ) * ((∑ H ∈ GoodSet, ((exPostFactoConfig A H (i.val + 1)).card : ℝ)) / O) := by
    rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_comm, Nat.cast_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg h)
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hO_pos.le
    calc (graphCMC G.toDigraph T : ℝ) * (GoodSet.card : ℝ)
        = ∑ _ ∈ GoodSet, (graphCMC G.toDigraph T : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ H ∈ GoodSet, ∑ i : Fin A.rounds, ((exPostFactoConfig A H (i.val + 1)).card : ℝ) :=
          Finset.sum_le_sum hcmc_pt
  rw [eventCard_eq_card_filter]
  calc ((h * graphCMC G.toDigraph T : ℕ) : ℝ) * ((GoodSet.card : ℝ) / O)
      ≤ ∑ i : Fin A.rounds,
          (h : ℝ) * ((∑ H ∈ GoodSet, ((exPostFactoConfig A H (i.val + 1)).card : ℝ)) / O) :=
        hsum_cmc
    _ ≤ ∑ i : Fin A.rounds,
          ((A.stateBits i : ℝ) * ((GoodSet.card : ℝ) / O) + (2 * h : ℝ) / (2 : ℝ) ^ r) :=
        Finset.sum_le_sum fun i _ =>
          by simpa only [GoodSet, O] using round_expected_pebbles_le A hq hb hw hh hr i
    _ = (∑ i : Fin A.rounds, (A.stateBits i : ℝ)) * ((GoodSet.card : ℝ) / O) +
          (A.rounds : ℝ) * ((2 * h : ℝ) / (2 : ℝ) ^ r) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul]
    _ = (A.cumulativeState : ℝ) * ((GoodSet.card : ℝ) / O) +
          (2 * A.rounds * h : ℝ) / (2 : ℝ) ^ r := by
        simp only [ParallelROAdversary.cumulativeState, Nat.cast_sum]
        ring

/-- Partitioning `Pr[evalGame G T w A]` into the no-lucky-guess and lucky-guess events. -/
private theorem evalGame_prob_eq_good_add_lucky (A : ParallelROAdversary G T w) :
    Pr[evalGame G T w A] =
      (eventCard (fun H : Oracle G w => A.succeeds H ∧ noLuckyGuess A H) : ℝ) /
        (Fintype.card (Oracle G w) : ℝ) +
      (eventCard (fun H : Oracle G w => A.succeeds H ∧ ¬ noLuckyGuess A H) : ℝ) /
        (Fintype.card (Oracle G w) : ℝ) := by
  classical
  rw [evalGame_prob_eq, ← add_div, ← Nat.cast_add]
  congr 2
  rw [eventCard_eq_card_filter, eventCard_eq_card_filter, eventCard_eq_card_filter]
  have hdisj : Disjoint
      (Finset.univ.filter fun H : Oracle G w => A.succeeds H ∧ noLuckyGuess A H)
      (Finset.univ.filter fun H : Oracle G w => A.succeeds H ∧ ¬ noLuckyGuess A H) := by
    rw [Finset.disjoint_left]
    intro H h1 h2
    exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext H
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
  tauto

/-- **Alwen–Serbinenko cumulative-state tradeoff (multiplicative form)**: holds unconditionally
for every `q`-query-bounded `pROM` adversary `A` whenever `|V| * (q + 1)^2 ≤ 2^b`,
`h + r + b ≤ w`, `1 ≤ h`, and `2 ≤ r`. -/
theorem prom_cumulativeState_tradeoff (A : ParallelROAdversary G T w) {q b h r : ℕ}
    (hq : A.IsQueryBounded q) (hb : Fintype.card V * (q + 1) ^ 2 ≤ 2 ^ b)
    (hw : h + r + b ≤ w) (hh : 1 ≤ h) (hr : 2 ≤ r) :
    ((h * graphCMC G.toDigraph T : ℕ) : ℝ) * Pr[evalGame G T w A] ≤
      (A.cumulativeState : ℝ) * Pr[evalGame G T w A] +
        (2 * A.rounds * h : ℝ) / (2 : ℝ) ^ r +
        ((h * graphCMC G.toDigraph T : ℕ) : ℝ) *
          ((Fintype.card V * (q + 1) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ w := by
  have hprob := evalGame_prob_eq_good_add_lucky A
  have hgood := goodSet_tradeoff A hq hb hw hh hr
  have hlucky := card_luckyGuess_le A hq
  have hst_nonneg : (0 : ℝ) ≤ (A.cumulativeState : ℝ) *
      ((eventCard (fun H : Oracle G w => A.succeeds H ∧ ¬ noLuckyGuess A H) : ℝ) /
        (Fintype.card (Oracle G w) : ℝ)) := by positivity
  have hcmc_lucky :
      ((h * graphCMC G.toDigraph T : ℕ) : ℝ) *
        ((eventCard (fun H : Oracle G w => A.succeeds H ∧ ¬ noLuckyGuess A H) : ℝ) /
          (Fintype.card (Oracle G w) : ℝ)) ≤
        ((h * graphCMC G.toDigraph T : ℕ) : ℝ) *
          ((Fintype.card V * (q + 1) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ w := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hlucky (Nat.cast_nonneg _)
  rw [hprob, mul_add, mul_add]
  linarith

/-- **Alwen–Serbinenko `pROM` Lower Bound**: any `q`-query-bounded `pROM` adversary `A` with
cumulative state strictly below `h * graphCMC G.toDigraph T` (where `|V| * (q + 1)^2 ≤ 2^b`,
`h + r + b ≤ w`, `1 ≤ h`, `2 ≤ r`) evaluates `graphFunction G T H` with probability at most
`(2 * A.rounds * h) / ((h * graphCMC G.toDigraph T - A.cumulativeState) * 2^r) +
|V| * (q + 1)^2 / 2^w`. -/
theorem prom_evalGame_prob_le (A : ParallelROAdversary G T w) {q b h r : ℕ}
    (hq : A.IsQueryBounded q) (hb : Fintype.card V * (q + 1) ^ 2 ≤ 2 ^ b)
    (hw : h + r + b ≤ w) (hh : 1 ≤ h) (hr : 2 ≤ r)
    (hst : A.cumulativeState < h * graphCMC G.toDigraph T) :
    Pr[evalGame G T w A] ≤
      (2 * A.rounds * h : ℝ) /
        (((h * graphCMC G.toDigraph T - A.cumulativeState : ℕ) : ℝ) * (2 : ℝ) ^ r) +
      ((Fintype.card V * (q + 1) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ w := by
  have hgood := goodSet_tradeoff A hq hb hw hh hr
  have hdiff_pos : (0 : ℝ) < ((h * graphCMC G.toDigraph T - A.cumulativeState : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt hst)
  let pGood : ℝ := (eventCard (fun H : Oracle G w => A.succeeds H ∧ noLuckyGuess A H) : ℝ) /
    (Fintype.card (Oracle G w) : ℝ)
  have hgood_bound : pGood ≤ (2 * A.rounds * h : ℝ) /
      (((h * graphCMC G.toDigraph T - A.cumulativeState : ℕ) : ℝ) * (2 : ℝ) ^ r) := by
    have hmul : ((h * graphCMC G.toDigraph T - A.cumulativeState : ℕ) : ℝ) * pGood ≤
        (2 * A.rounds * h : ℝ) / (2 : ℝ) ^ r := by
      rw [Nat.cast_sub hst.le, sub_mul]
      linarith
    rw [le_div_iff₀ (by positivity)]
    calc pGood * (((h * graphCMC G.toDigraph T - A.cumulativeState : ℕ) : ℝ) * (2 : ℝ) ^ r)
        = (((h * graphCMC G.toDigraph T - A.cumulativeState : ℕ) : ℝ) * pGood) * (2 : ℝ) ^ r := by
          ring
      _ ≤ ((2 * A.rounds * h : ℝ) / (2 : ℝ) ^ r) * (2 : ℝ) ^ r := by gcongr
      _ = (2 * A.rounds * h : ℝ) := div_mul_cancel₀ _ (by positivity)
  rw [evalGame_prob_eq_good_add_lucky]
  exact add_le_add hgood_bound (card_luckyGuess_le A hq)

/-- **End-to-end Depth-Robustness → `pROM` MHF Lower Bound**: combining
`graphCMC_ge_of_depthRobust` with `prom_evalGame_prob_le`, any `(e, d)`-depth-robust DAG `G`
(with every vertex reaching `T`) enforces cumulative state `Ω(e * d * w)` in the `pROM`. -/
theorem prom_evalGame_prob_le_of_depthRobust (A : ParallelROAdversary G T w) {e d q b h r : ℕ}
    (hdr : IsDepthRobust G.toDigraph e d) (hreach : ReachesTarget G.toDigraph T)
    (hq : A.IsQueryBounded q) (hb : Fintype.card V * (q + 1) ^ 2 ≤ 2 ^ b)
    (hw : h + r + b ≤ w) (hh : 1 ≤ h) (hr : 2 ≤ r)
    (hst : A.cumulativeState < h * ((e + 1) * d)) :
    Pr[evalGame G T w A] ≤
      (2 * A.rounds * h : ℝ) /
        (((h * ((e + 1) * d) - A.cumulativeState : ℕ) : ℝ) * (2 : ℝ) ^ r) +
      ((Fintype.card V * (q + 1) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ w := by
  have hcmc : (e + 1) * d ≤ graphCMC G.toDigraph T :=
    graphCMC_ge_of_depthRobust G.wf hdr hreach
  have hst' : A.cumulativeState < h * graphCMC G.toDigraph T :=
    lt_of_lt_of_le hst (Nat.mul_le_mul_left h hcmc)
  refine (prom_evalGame_prob_le A hq hb hw hh hr hst').trans (add_le_add ?_ le_rfl)
  have hdiff_pos : (0 : ℝ) < ((h * ((e + 1) * d) - A.cumulativeState : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt hst)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)

/-! ## Extension to randomized `pROM` adversaries -/

/-- A randomized `pROM` adversary with finite coin space `Coins`, represented by the deterministic
`pROM` adversary `fix c` obtained on each coin outcome `c : Coins`. -/
structure RandomizedParallelROAdversary {V : Type*} (G : OrderedDAG V) (T : Finset V) (w : ℕ)
    (Coins : Type*) where
  /-- Deterministic `pROM` adversary obtained upon fixing private coins `c`. -/
  fix : Coins → ParallelROAdversary G T w

/-- Evaluation game for a randomized `pROM` adversary: sample private coins uniformly from
`Coins` and run `evalGame` on the coin-fixed adversary. -/
noncomputable def randomizedEvalGame {Coins : Type} [Fintype Coins] [Nonempty Coins]
    (G : OrderedDAG V) (T : Finset V) (w : ℕ)
    (A : RandomizedParallelROAdversary G T w Coins) : Game := do
  let c ← PMF.uniformOfFintype Coins
  evalGame G T w (A.fix c)

/-- **Randomized Alwen–Serbinenko `pROM` Lower Bound**: if every coin-fixed execution of `A` runs
at most `R` rounds, makes at most `q` queries, and uses cumulative state at most
`Smax < h * graphCMC G.toDigraph T`, then `Pr[randomizedEvalGame G T w A]` obeys the same
upper bound. -/
theorem randomized_prom_evalGame_prob_le {Coins : Type} [Fintype Coins] [Nonempty Coins]
    (A : RandomizedParallelROAdversary G T w Coins) {R Smax q b h r : ℕ}
    (hR : ∀ c, (A.fix c).rounds ≤ R)
    (hS : ∀ c, (A.fix c).cumulativeState ≤ Smax)
    (hq : ∀ c, (A.fix c).IsQueryBounded q)
    (hb : Fintype.card V * (q + 1) ^ 2 ≤ 2 ^ b)
    (hw : h + r + b ≤ w) (hh : 1 ≤ h) (hr : 2 ≤ r)
    (hst : Smax < h * graphCMC G.toDigraph T) :
    Pr[randomizedEvalGame G T w A] ≤
      (2 * R * h : ℝ) /
        (((h * graphCMC G.toDigraph T - Smax : ℕ) : ℝ) * (2 : ℝ) ^ r) +
      ((Fintype.card V * (q + 1) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ w := by
  let B : ℝ :=
    (2 * R * h : ℝ) / (((h * graphCMC G.toDigraph T - Smax : ℕ) : ℝ) * (2 : ℝ) ^ r) +
    ((Fintype.card V * (q + 1) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ w
  have hpoint : ∀ c : Coins, Pr[evalGame G T w (A.fix c)] ≤ B := by
    intro c
    have hstc : (A.fix c).cumulativeState < h * graphCMC G.toDigraph T :=
      lt_of_le_of_lt (hS c) hst
    refine (prom_evalGame_prob_le (A.fix c) (hq c) hb hw hh hr hstc).trans (add_le_add ?_ le_rfl)
    have hdiff_pos : (0 : ℝ) < ((h * graphCMC G.toDigraph T - Smax : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.sub_pos_of_lt hst)
    have hnum_le : (2 * (A.fix c).rounds * h : ℝ) ≤ (2 * R * h : ℝ) := by
      gcongr
      exact hR c
    have hden_le :
        ((h * graphCMC G.toDigraph T - Smax : ℕ) : ℝ) * (2 : ℝ) ^ r ≤
          ((h * graphCMC G.toDigraph T - (A.fix c).cumulativeState : ℕ) : ℝ) * (2 : ℝ) ^ r := by
      gcongr
      exact hS c
    exact (div_le_div_of_nonneg_right hnum_le (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le)
  have hbind :
      Pr[randomizedEvalGame G T w A] =
        (∑ c : Coins, Pr[evalGame G T w (A.fix c)]) / (Fintype.card Coins : ℝ) := by
    unfold randomizedEvalGame
    simp only [PMF.monad_bind_eq_bind, PMF.bind_apply, tsum_fintype,
      PMF.uniformOfFintype_apply]
    rw [ENNReal.toReal_sum (fun c _ => ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _))]
    have hterm : ∀ c : Coins,
        ((Fintype.card Coins : ENNReal)⁻¹ * evalGame G T w (A.fix c) true).toReal =
          Pr[evalGame G T w (A.fix c)] / (Fintype.card Coins : ℝ) := fun c => by
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_mul_eq_div]
    simp_rw [hterm, ← Finset.sum_div]
  rw [hbind, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  calc ∑ c : Coins, Pr[evalGame G T w (A.fix c)]
      ≤ ∑ _ : Coins, B := Finset.sum_le_sum fun c _ => hpoint c
    _ = B * (Fintype.card Coins : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

end LowerBound

end Cslib.Crypto.MemoryHard
