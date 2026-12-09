/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadK
public import CslibFrontier.Computability.BranchingProgram.TimeSpace
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
import CslibFrontier.Foundations.Combinatorics.Bregman
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Intervals
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Semantic read-`k` branching programs, Savický–Žák's cliff, and Jukna's separation

This module formalizes lower bounds and exponential separations for general (non-oblivious)
semantic read-once branching programs, complementing the syntactic read-`k` theory of
`CslibFrontier.Computability.BranchingProgram.ReadK` and the time–space tradeoffs of
`CslibFrontier.Computability.BranchingProgram.TimeSpace`:

1. **Universal `|α| ^ t + 2` size lower bound for semantic read-once deterministic branching
   programs (`card_pow_add_two_le_size_of_isSemanticReadOne`):** Following Žák (1984),
   [Wegener][Wegener1987], and Simon and Szegedy (1992), any general
   (non-oblivious) deterministic `BranchingProgram (Fin m) α` (`2 ≤ |α|`, `1 ≤ t`, `2 * t ≤ m`)
   that queries each coordinate at most once along every input's evaluation path
   (`BranchingProgram.IsSemanticReadK 1`) and computes a `(2 * t)`-subfunction-mixed function
   (`IsSubfuncMixed (2 * t) f`) has at least `|α| ^ t + 2` nodes.
2. **Savický–Žák semantic read-once vs. time-`(m + 1)` semantic read-`2` exponential cliff
   (`savickyZakPointer_semanticReadOne_separation`):** Following Savický and Žák (2000) and
   [Jukna, Chapter 16][Jukna2012], for every prime `p ≥ 251` (`m = p - 1`), the explicit modular
   pointer function `savickyZakPointer p` is computed in time `p = m + 1` by a deterministic
   semantic-read-`2` branching program of exact size `p * (p - 1) + 2`, whereas every semantic
   read-once (`IsSemanticReadK 1`) deterministic branching program computing `savickyZakPointer p`
   has size at least `2 ^ ((p - 7) / 4) + 2`.
3. **Jukna's semantic-vs.-syntactic read-once separation via Brégman–Minc
   (`outDegOneHamMatrix_semantic_vs_syntactic_separation`):** Following Jukna (1988),
   Krause, Meinel, and Waack (1991), [Brégman][Bregman1973], [Schrijver][Schrijver1978], and
   [Jukna, Chapter 16][Jukna2012], the explicit `n × n` out-degree-`1` Hamiltonian path predicate
   `outDegOneHamMatrix n` is computed in time `n ^ 2` by a deterministic branching program `Q` of
   size `Q.size ≤ n ^ 4 + 2` that queries every cell at most once on every accepting input
   (`Q.IsAcceptSemanticReadK 1`), whereas every syntactic read-once nondeterministic branching
   program (`NBP.IsReadK 1`) recognizing `outDegOneHamMatrix n` requires at least `2 ^ (n / 2)`
   wires for all `n ≥ 36` and at least `2 ^ ((Real.binEntropy (1 - 1 / √2) / Real.log 2 - ε) * n)`
   wires eventually (where `Real.binEntropy` uses the natural logarithm, so dividing by
   `Real.log 2` gives the base-`2` binary entropy `H₂(1 - 1 / √2) ≈ 0.8724`).

## Main definitions

* `Cslib.BranchingPrograms.BranchingProgram.queryCount`: number of times a deterministic
  branching program queries coordinate `i` along the evaluation trajectory on input `x`.
* `Cslib.BranchingPrograms.BranchingProgram.IsSemanticReadK`: semantic read-`k` condition on
  all inputs of a deterministic branching program.
* `Cslib.BranchingPrograms.BranchingProgram.IsAcceptSemanticReadK`: semantic read-`k` condition
  on accepting inputs of a deterministic branching program.
* `Cslib.BranchingPrograms.IsSubfuncMixed`: `r`-subfunction-mixedness of `f : (Fin m → α) → Bool`.
* `Cslib.BranchingPrograms.savickyZakPointer`: explicit modular pointer Boolean function on
  `Fin (p - 1)`.
* `Cslib.BranchingPrograms.outDegOneHamMatrix`: explicit `n × n` out-degree-`1` Hamiltonian path
  Boolean predicate on `Fin (n * n)` in row-major indexing `i * n + j`.

## Main results

* `Cslib.BranchingPrograms.card_pow_add_two_le_size_of_isSemanticReadOne`: universal
  `|α| ^ t + 2` size lower bound for semantic read-once deterministic branching programs.
* `Cslib.BranchingPrograms.savickyZakPointer_semanticReadOne_separation`: `p * (p - 1) + 2`
  time-`p` semantic-read-`2` upper bound vs. `2 ^ ((p - 7) / 4) + 2` semantic-read-`1` lower bound.
* `Cslib.BranchingPrograms.outDegOneHamMatrix_semantic_vs_syntactic_separation`: `n ^ 4 + 2`
  accepting-semantic-read-`1` deterministic upper bound vs. `2 ^ (n / 2)` (`n ≥ 36`) and
  asymptotic `2 ^ ((Real.binEntropy (1 - 1 / √2) / Real.log 2 - ε) * n)` syntactic read-`1`
  `NBP` lower bounds.

## References

* [L. M. Brégman, *Some properties of nonnegative matrices and their permanents*][Bregman1973]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
* [A. Schrijver, *A short proof of Minc's conjecture*][Schrijver1978]
* [I. Wegener, *The Complexity of Boolean Functions*][Wegener1987]
-/

public section

open scoped BigOperators

namespace Cslib.BranchingPrograms

open Finset

/-! ### Semantic read-`k` predicates and `r`-subfunction-mixedness -/

open scoped Classical in
/-- Number of steps `< P.evalTime x` at which `P` queries coordinate `i` along its evaluation
trajectory on input `x`. -/
@[expose] noncomputable def BranchingProgram.queryCount {ι α : Type*}
    (P : BranchingProgram ι α) (x : ι → α) (i : ι) : ℕ :=
  ((range (P.evalTime x)).filter fun s =>
    match P.stepOf (P.iterStep x s P.start) with
    | .branch j _ => j = i
    | .sink _ => False).card

/-- A deterministic branching program is *semantically read-`k`-times* when no input's evaluation
trajectory queries any coordinate more than `k` times. -/
@[expose] def BranchingProgram.IsSemanticReadK {ι α : Type*}
    (k : ℕ) (P : BranchingProgram ι α) : Prop :=
  ∀ (x : ι → α) (i : ι), P.queryCount x i ≤ k

/-- A deterministic branching program is *semantically read-`k`-times on accepting inputs* when
every input accepted by `P` queries each coordinate at most `k` times along its evaluation
trajectory. -/
@[expose] def BranchingProgram.IsAcceptSemanticReadK {ι α : Type*}
    (k : ℕ) (P : BranchingProgram ι α) : Prop :=
  ∀ (x : ι → α), P.eval x = true → ∀ i : ι, P.queryCount x i ≤ k

/-- A function `f : (Fin m → α) → Bool` is *`r`-subfunction-mixed* when any two assignments
`β₁, β₂` differing on a coordinate set `U` of size at most `r` and agreeing outside `U` can be
separated by some completion `γ` outside `U`. -/
@[expose] def IsSubfuncMixed {m : ℕ} {α : Type*} (r : ℕ) (f : (Fin m → α) → Bool) : Prop :=
  ∀ (U : Finset (Fin m)), U.card ≤ r → ∀ β₁ β₂ : Fin m → α,
    (∃ i ∈ U, β₁ i ≠ β₂ i) → (∀ i ∉ U, β₁ i = β₂ i) →
    ∃ γ : Fin m → α,
      f (fun i => if i ∈ U then β₁ i else γ i) ≠ f (fun i => if i ∈ U then β₂ i else γ i)

/-! ### Stepping, `queryCount`, and ranked-graph compilation helpers -/

section SteppingHelpers

private theorem iterStep_eq_self_of_sink {ι α : Type*} (P : BranchingProgram ι α) (x : ι → α)
    {v : Fin P.size} {b : Bool} (h : P.stepOf v = .sink b) :
    ∀ s : ℕ, P.iterStep x s v = v
  | 0 => rfl
  | s + 1 => by
    rw [P.iterStep_succ, BranchingProgram.oneStep, h]
    exact iterStep_eq_self_of_sink P x h s

private theorem evalTime_iterStep_add {ι α : Type*} (P : BranchingProgram ι α) (x : ι → α) :
    ∀ s : ℕ, s ≤ P.evalTime x →
      P.nodes.evalTime x (P.iterStep x s P.start) + s = P.evalTime x
  | 0, _ => Nat.add_zero _
  | s + 1, hs => by
    have hs_le : s ≤ P.evalTime x := Nat.le_of_succ_le hs
    have hih := evalTime_iterStep_add P x s hs_le
    have hstep_add : P.iterStep x (s + 1) P.start =
        P.oneStep x (P.iterStep x s P.start) := by
      simpa only [BranchingProgram.iterStep, Function.iterate_one] using
        P.iterStep_add x s 1 P.start
    rw [hstep_add]
    cases hst : P.stepOf (P.iterStep x s P.start) with
    | sink b =>
      have h0 := BranchingProgram.Nodes.evalTime_eq_of_stepOf_sink P.nodes x hst
      omega
    | branch i next =>
      have hbr := BranchingProgram.Nodes.evalTime_eq_of_stepOf_branch P.nodes x hst
      simp only [BranchingProgram.oneStep, hst]
      omega

private theorem stepOf_iterStep_not_sink_of_lt_evalTime {ι α : Type*} (P : BranchingProgram ι α)
    (x : ι → α) {s : ℕ} (hs : s < P.evalTime x) (b : Bool) :
    P.stepOf (P.iterStep x s P.start) ≠ .sink b := by
  intro hsink
  have h0 := BranchingProgram.Nodes.evalTime_eq_of_stepOf_sink P.nodes x hsink
  have hsum := evalTime_iterStep_add P x s (le_of_lt hs)
  omega

private theorem mem_queriesAt_iff_exists_step {ι α : Type*} [DecidableEq ι]
    (P : BranchingProgram ι α) (v : Fin P.size) (len : ℕ) (x : ι → α) (i : ι) :
    i ∈ P.queriesAt v len x ↔
      ∃ s < len, match P.stepOf (P.iterStep x s v) with
        | .branch j _ => j = i
        | .sink _ => False := by
  induction len generalizing v with
  | zero => simp [BranchingProgram.queriesAt]
  | succ len ih =>
    unfold BranchingProgram.queriesAt
    cases hst : P.stepOf v with
    | sink b =>
      simp only [notMem_empty, false_iff, not_exists, not_and]
      intro s _
      rw [iterStep_eq_self_of_sink P x hst s, hst]
      exact False.elim
    | branch j next =>
      simp only [mem_insert, ih (next (x j))]
      constructor
      · rintro (rfl | ⟨s, hslt, hs⟩)
        · exact ⟨0, Nat.zero_lt_succ len, by simp [hst]⟩
        · refine ⟨s + 1, Nat.succ_lt_succ hslt, ?_⟩
          simpa only [P.iterStep_succ, BranchingProgram.oneStep, hst] using hs
      · rintro ⟨s, hslt, hs⟩
        cases s with
        | zero =>
          simp only [BranchingProgram.iterStep_zero, hst] at hs
          exact Or.inl hs.symm
        | succ s =>
          simp only [P.iterStep_succ, BranchingProgram.oneStep, hst] at hs
          exact Or.inr ⟨s, Nat.lt_of_succ_lt_succ hslt, hs⟩

private def graphQueryRun {ι α Node : Type*} (G : BranchingProgram.Graph ι α Node)
    (x : ι → α) : ℕ → Node → List ι
  | 0, _ => []
  | r + 1, v =>
    match G.node v with
    | .sink _ => []
    | .branch i next => i :: graphQueryRun G x r (next (x i))

private theorem graphQueryRun_eq_of_rank_le {ι α Node : Type*}
    (G : BranchingProgram.Graph ι α Node) (x : ι → α) :
    ∀ {r₁ r₂ : ℕ} (v : Node), G.rank v ≤ r₁ → G.rank v ≤ r₂ →
      graphQueryRun G x r₁ v = graphQueryRun G x r₂ v
  | 0, 0, _, _, _ => rfl
  | 0, r₂ + 1, v, h₁, _ => by
    unfold graphQueryRun
    cases h : G.node v with
    | sink _ => rfl
    | branch i next =>
      exact absurd (lt_of_lt_of_le (G.rank_lt v i next (x i) h) h₁) (Nat.not_lt_zero _)
  | r₁ + 1, 0, v, _, h₂ => by
    unfold graphQueryRun
    cases h : G.node v with
    | sink _ => rfl
    | branch i next =>
      exact absurd (lt_of_lt_of_le (G.rank_lt v i next (x i) h) h₂) (Nat.not_lt_zero _)
  | r₁ + 1, r₂ + 1, v, h₁, h₂ => by
    unfold graphQueryRun
    cases h : G.node v with
    | sink _ => rfl
    | branch i next =>
      have hn₁ : G.rank (next (x i)) ≤ r₁ :=
        Nat.le_of_lt_succ (lt_of_lt_of_le (G.rank_lt v i next (x i) h) h₁)
      have hn₂ : G.rank (next (x i)) ≤ r₂ :=
        Nat.le_of_lt_succ (lt_of_lt_of_le (G.rank_lt v i next (x i) h) h₂)
      exact congrArg (i :: ·) (graphQueryRun_eq_of_rank_le G x (next (x i)) hn₁ hn₂)

/-- Query list of a ranked graph `G` from node `v` on input `x`. -/
private def graphQueries {ι α Node : Type*} (G : BranchingProgram.Graph ι α Node)
    (x : ι → α) (v : Node) : List ι :=
  graphQueryRun G x (G.rank v) v

private theorem graphQueries_sink {ι α Node : Type*} (G : BranchingProgram.Graph ι α Node)
    (x : ι → α) {v : Node} {b : Bool} (h : G.node v = .sink b) :
    graphQueries G x v = [] := by
  unfold graphQueries
  cases G.rank v <;> simp [graphQueryRun, h]

private theorem graphQueries_branch {ι α Node : Type*} (G : BranchingProgram.Graph ι α Node)
    (x : ι → α) {v : Node} {i : ι} {next : α → Node} (h : G.node v = .branch i next) :
    graphQueries G x v = i :: graphQueries G x (next (x i)) := by
  have hlt : G.rank (next (x i)) < G.rank v := G.rank_lt v i next (x i) h
  have h1 : graphQueries G x v = graphQueryRun G x (G.rank v + 1) v :=
    graphQueryRun_eq_of_rank_le G x v le_rfl (Nat.le_succ _)
  rw [h1]
  simp only [graphQueryRun, h]
  exact congrArg (i :: ·) (graphQueryRun_eq_of_rank_le G x (next (x i)) (le_of_lt hlt) le_rfl)

private theorem graphQueries_length_le {ι α Node : Type*} (G : BranchingProgram.Graph ι α Node)
    (x : ι → α) :
    ∀ (r : ℕ) (v : Node), G.rank v ≤ r → (graphQueries G x v).length ≤ r
  | 0, v, hr => by
    cases h : G.node v with
    | sink _ => rw [graphQueries_sink G x h]; simp
    | branch i next =>
      exact absurd (lt_of_lt_of_le (G.rank_lt v i next (x i) h) hr) (Nat.not_lt_zero _)
  | r + 1, v, hr => by
    cases h : G.node v with
    | sink _ => rw [graphQueries_sink G x h]; simp
    | branch i next =>
      rw [graphQueries_branch G x h, List.length_cons]
      exact Nat.succ_le_succ (graphQueries_length_le G x r (next (x i))
        (Nat.le_of_lt_succ (lt_of_lt_of_le (G.rank_lt v i next (x i) h) hr)))

open scoped Classical in
private theorem queryCount_succ_split {ι α : Type*} [DecidableEq ι] (Q : BranchingProgram ι α)
    (x : ι → α) {v : Fin Q.size} {j : ι} {next : α → Fin Q.size}
    (hst : Q.stepOf v = .branch j next) (L : ℕ) (i : ι) :
    let pred (u : Fin Q.size) (s : ℕ) : Prop :=
      match Q.stepOf (Q.iterStep x s u) with
      | .branch j' _ => j' = i
      | .sink _ => False
    ((range (L + 1)).filter (pred v)).card =
      ((range L).filter (pred (next (x j)))).card + if j = i then 1 else 0 := by
  classical
  intro pred
  have hsucc (s : ℕ) : pred v (s + 1) ↔ pred (next (x j)) s := by
    dsimp only [pred]
    rw [Q.iterStep_succ]
    simp [BranchingProgram.oneStep, hst]
  have h0 : pred v 0 ↔ j = i := by
    dsimp only [pred]
    simp [hst]
  have hbij : ((range L).filter (pred (next (x j)))).card =
      (((range L).map ⟨Nat.succ, Nat.succ_injective⟩).filter (pred v)).card := by
    rw [filter_map, card_map]
    congr 1
    ext s
    simp [hsucc]
  have hrange : range (L + 1) = insert 0 ((range L).map ⟨Nat.succ, Nat.succ_injective⟩) := by
    ext s
    cases s <;> simp
  rw [hrange, filter_insert, hbij]
  by_cases hji : j = i
  · have hp0 : pred v 0 := h0.mpr hji
    simp only [hp0, ↓reduceIte, hji]
    rw [card_insert_of_notMem (by simp)]
  · have hp0 : ¬ pred v 0 := fun hp => hji (h0.mp hp)
    simp only [hp0, ↓reduceIte, hji, add_zero]

/-- Every finite ranked graph `G` compiles into a deterministic `BranchingProgram` of size
`Fintype.card Node` running in time `G.rank G.start` whose `queryCount` on `x` equals the list
multiplicity in `graphQueries G x G.start`. -/
private theorem exists_bp_of_graph {ι α Node : Type*} [DecidableEq ι] [Fintype Node]
    (G : BranchingProgram.Graph ι α Node) :
    ∃ Q : BranchingProgram ι α,
      Q.size = Fintype.card Node ∧
      (∀ x, Q.eval x = G.evalNode x G.start) ∧
      Q.RunsInTime (G.rank G.start) ∧
      ∀ x i, Q.queryCount x i = (graphQueries G x G.start).count i := by
  classical
  obtain ⟨Q, idx, hstart, hstepOf_sink, hstepOf_branch⟩ := G.exists_branchingProgram_stepOf
  have hspec : ∀ (r : ℕ) (v : Node), G.rank v = r → ∀ (x : ι → α),
      Q.nodes.eval x (idx v) = G.evalNode x v ∧
      Q.nodes.evalTime x (idx v) = (graphQueries G x v).length ∧
      ∀ i : ι,
        ((range (Q.nodes.evalTime x (idx v))).filter fun s =>
          match Q.stepOf (Q.iterStep x s (idx v)) with
          | .branch j _ => j = i
          | .sink _ => False).card =
          (graphQueries G x v).count i := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro v hrv x
      cases hnv : G.node v with
      | sink b =>
        have hst := hstepOf_sink hnv
        have htime := BranchingProgram.Nodes.evalTime_eq_of_stepOf_sink Q.nodes x hst
        have hq := graphQueries_sink G x hnv
        refine ⟨?_, ?_, fun i => by rw [htime, hq]; simp⟩
        · rw [BranchingProgram.Graph.evalNode_sink x hnv]
          exact Q.eval_eq_of_stepOf_iterStep_sink x 0 (idx v) hst
        · rw [htime, hq, List.length_nil]
      | branch j next =>
        have hst := hstepOf_branch hnv
        have hrank_lt : G.rank (next (x j)) < r := hrv ▸ G.rank_lt v j next (x j) hnv
        obtain ⟨heval_n, htime_n, hcnt_n⟩ := ih (G.rank (next (x j))) hrank_lt (next (x j)) rfl x
        have htime := BranchingProgram.Nodes.evalTime_eq_of_stepOf_branch Q.nodes x hst
        have hq := graphQueries_branch G x hnv
        refine ⟨?_, ?_, fun i => ?_⟩
        · rw [BranchingProgram.Graph.evalNode_branch x hnv, ← heval_n]
          have h1 : Q.iterStep x 1 (idx v) = idx (next (x j)) := by
            simp [BranchingProgram.iterStep, BranchingProgram.oneStep, hst]
          rw [← Q.nodes_eval_iterStep x 1 (idx v), h1]
        · rw [htime, htime_n, hq, List.length_cons]
        · rw [htime, hq, List.count_cons, queryCount_succ_split Q x hst _ i, hcnt_n i]
          by_cases hji : j = i
          · subst hji
            simp
          · simp [hji]
  refine ⟨Q, by simpa using (Fintype.card_congr idx).symm, fun x => ?_, fun x => ?_, fun x i => ?_⟩
  · simpa only [BranchingProgram.eval, hstart] using (hspec (G.rank G.start) G.start rfl x).1
  · rw [BranchingProgram.evalTime, hstart, (hspec (G.rank G.start) G.start rfl x).2.1]
    exact graphQueries_length_le G x (G.rank G.start) G.start le_rfl
  · rw [← (hspec (G.rank G.start) G.start rfl x).2.2 i]
    unfold BranchingProgram.queryCount BranchingProgram.evalTime
    rw [hstart]

end SteppingHelpers

/-! ### Theorem 1: Universal `|α| ^ t + 2` lower bound for semantic read-once branching programs -/

private theorem semanticReadOne_evalTime_ge_of_isSubfuncMixed {m t : ℕ} {α : Type*} [Fintype α]
    (hα : 2 ≤ Fintype.card α) (htm : 2 * t ≤ m) {f : (Fin m → α) → Bool}
    (hmix : IsSubfuncMixed (2 * t) f) (P : BranchingProgram (Fin m) α)
    (hcomp : ∀ x, P.eval x = f x) (x : Fin m → α) :
    2 * t ≤ P.evalTime x := by
  classical
  by_contra hlt
  push Not at hlt
  let I := P.queriesAt P.start (P.evalTime x) x
  have hI_card : I.card < m :=
    lt_of_le_of_lt (P.card_queriesAt_le P.start (P.evalTime x) x) (lt_of_lt_of_le hlt htm)
  obtain ⟨j, hjI⟩ : ∃ j : Fin m, j ∉ I := by
    by_contra hall
    push Not at hall
    have hcard := eq_univ_of_forall hall ▸ hI_card
    rw [card_univ, Fintype.card_fin] at hcard
    exact lt_irrefl m hcard
  obtain ⟨a, ha_ne⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card α) (x j)
  let U : Finset (Fin m) := insert j I
  have hU_card : U.card ≤ 2 * t := by
    have h1 : U.card ≤ I.card + 1 := card_insert_le j I
    have h2 : I.card ≤ P.evalTime x := P.card_queriesAt_le P.start (P.evalTime x) x
    omega
  let β₂ : Fin m → α := Function.update x j a
  have hdiff : ∃ i ∈ U, x i ≠ β₂ i :=
    ⟨j, mem_insert_self j I, by simp [β₂, ha_ne.symm]⟩
  have hout : ∀ i ∉ U, x i = β₂ i := fun i hi => by
    have hij : i ≠ j := fun h => hi (h ▸ mem_insert_self j I)
    simp [β₂, hij]
  obtain ⟨γ, hγ⟩ := hmix U hU_card x β₂ hdiff hout
  let z₁ : Fin m → α := fun i => if i ∈ U then x i else γ i
  let z₂ : Fin m → α := fun i => if i ∈ U then β₂ i else γ i
  have heval_eq : ∀ z : Fin m → α, (∀ i ∈ I, z i = x i) → P.eval z = P.eval x := fun z hz => by
    obtain ⟨hiter, _⟩ := P.iterStep_eq_of_disjoint_queriesAt (S := Iᶜ) disjoint_compl_right
      (fun i hi => hz i (by simpa using hi))
    have hsink := P.stepOf_iterStep_eq_sink_of_evalTime_le x (P.evalTime x) P.start le_rfl
    rw [← hiter] at hsink
    exact P.eval_eq_of_stepOf_iterStep_sink z (P.evalTime x) P.start hsink
  have hz₁ : P.eval z₁ = P.eval x := heval_eq z₁ fun i hi => by
    simp only [z₁, U, mem_insert_of_mem hi, ↓reduceIte]
  have hz₂ : P.eval z₂ = P.eval x := heval_eq z₂ fun i hi => by
    have hij : i ≠ j := fun h => hjI (h ▸ hi)
    simp only [z₂, U, mem_insert_of_mem hi, ↓reduceIte, β₂, Function.update_of_ne hij]
  apply hγ
  change f z₁ = f z₂
  rw [← hcomp z₁, ← hcomp z₂, hz₁, hz₂]

private theorem semanticReadOne_exists_unread_diff {m t : ℕ} {α : Type*}
    (P : BranchingProgram (Fin m) α) (hsem : P.IsSemanticReadK 1)
    {z₁ z₂ : Fin m → α} (ht_lt : t < P.evalTime z₁)
    (hiter_t : P.iterStep z₁ t P.start = P.iterStep z₂ t P.start)
    (hneq : P.eval z₁ ≠ P.eval z₂) :
    ∃ i₀ : Fin m, z₁ i₀ ≠ z₂ i₀ ∧ i₀ ∉ P.queriesAt P.start t z₁ := by
  classical
  have hex_div : ∃ s : ℕ, t + s < P.evalTime z₁ ∧
      ∃ i₀ : Fin m, z₁ i₀ ≠ z₂ i₀ ∧
        (match P.stepOf (P.iterStep z₁ (t + s) P.start) with
          | .branch j _ => j = i₀
          | .sink _ => False) := by
    by_contra hno
    push Not at hno
    have hsame : ∀ s : ℕ, t + s ≤ P.evalTime z₁ →
        P.iterStep z₂ (t + s) P.start = P.iterStep z₁ (t + s) P.start := by
      intro s
      induction s with
      | zero => intro _; simpa using hiter_t.symm
      | succ s ih =>
        intro hs
        have hlt_s : t + s < P.evalTime z₁ := by omega
        have hstep (z : Fin m → α) : P.iterStep z (t + (s + 1)) P.start =
            P.oneStep z (P.iterStep z (t + s) P.start) := by
          rw [← Nat.add_assoc]
          simpa only [BranchingProgram.iterStep, Function.iterate_one] using
            P.iterStep_add z (t + s) 1 P.start
        rw [hstep z₁, hstep z₂, ih (le_of_lt hlt_s)]
        cases hst : P.stepOf (P.iterStep z₁ (t + s) P.start) with
        | sink b => exact absurd hst (stepOf_iterStep_not_sink_of_lt_evalTime P z₁ hlt_s b)
        | branch j _ =>
          have hzj : z₁ j = z₂ j := by
            by_contra hne
            exact hno s hlt_s j hne (by simp [hst])
          simp [BranchingProgram.oneStep, hst, hzj]
    have hfin := hsame (P.evalTime z₁ - t) (by omega)
    rw [show t + (P.evalTime z₁ - t) = P.evalTime z₁ by omega] at hfin
    have hsink := P.stepOf_iterStep_eq_sink_of_evalTime_le z₁ (P.evalTime z₁) P.start le_rfl
    rw [← hfin] at hsink
    exact hneq (P.eval_eq_of_stepOf_iterStep_sink z₂ (P.evalTime z₁) P.start hsink).symm
  obtain ⟨s, hs_lt, i₀, hzi₀, hstep_s⟩ := hex_div
  refine ⟨i₀, hzi₀, fun hi₀_mem => ?_⟩
  obtain ⟨s₀, hs₀_lt, hstep_s₀⟩ := (mem_queriesAt_iff_exists_step P P.start t z₁ i₀).mp hi₀_mem
  let pred : ℕ → Prop := fun r =>
    match P.stepOf (P.iterStep z₁ r P.start) with | .branch j _ => j = i₀ | .sink _ => False
  let S := (range (P.evalTime z₁)).filter pred
  have hsub : ({s₀, t + s} : Finset ℕ) ⊆ S := by
    intro r hr
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl
    · refine mem_filter.mpr ⟨mem_range.mpr (lt_trans hs₀_lt ht_lt), ?_⟩
      dsimp only [pred]
      cases h : P.stepOf (P.iterStep z₁ r P.start) <;> simp_all
    · refine mem_filter.mpr ⟨mem_range.mpr hs_lt, ?_⟩
      dsimp only [pred]
      cases h : P.stepOf (P.iterStep z₁ (t + s) P.start) <;> simp_all
  have hle1 : S.card ≤ 1 := by
    have hS_eq : S.card = P.queryCount z₁ i₀ := by
      dsimp only [S]
      unfold BranchingProgram.queryCount
      congr 1
      ext r
      simp only [pred, mem_filter]
      cases P.stepOf (P.iterStep z₁ r P.start) <;> simp
    exact hS_eq ▸ hsem z₁ i₀
  have h2le := card_pair (by omega : s₀ ≠ t + s) ▸ card_le_card hsub
  omega

private theorem semanticReadOne_card_queriesAt_eq {m t : ℕ} {α : Type*}
    (ht1 : 1 ≤ t) (htm : 2 * t ≤ m) (P : BranchingProgram (Fin m) α)
    (hsem : P.IsSemanticReadK 1) {x : Fin m → α} (ht_lt : t < P.evalTime x) :
    (P.queriesAt P.start t x).card = t := by
  classical
  let stepVar : ℕ → Fin m := fun s =>
    match P.stepOf (P.iterStep x s P.start) with | .branch j _ => j | .sink _ => ⟨0, by omega⟩
  have himg : (range t).image stepVar = P.queriesAt P.start t x := by
    ext i
    simp only [mem_image, mem_range, mem_queriesAt_iff_exists_step]
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨s, hs, ?_⟩
      cases hst : P.stepOf (P.iterStep x s P.start) with
      | sink b =>
        exact absurd hst (stepOf_iterStep_not_sink_of_lt_evalTime P x (lt_trans hs ht_lt) b)
      | branch j _ => simp [stepVar, hst]
    · rintro ⟨s, hs, hst_eq⟩
      refine ⟨s, hs, ?_⟩
      cases hst : P.stepOf (P.iterStep x s P.start) with
      | sink _ => simp [hst] at hst_eq
      | branch j _ => simpa [stepVar, hst] using hst_eq
  have hinj : Set.InjOn stepVar (range t : Set ℕ) := by
    intro s₁ hs₁ s₂ hs₂ heq
    by_contra hne
    rw [coe_range, Set.mem_Iio] at hs₁ hs₂
    let i := stepVar s₁
    let pred : ℕ → Prop := fun r =>
      match P.stepOf (P.iterStep x r P.start) with | .branch j _ => j = i | .sink _ => False
    have hmem_s (s : ℕ) (hs : s < t) (hs_eq : stepVar s = i) : pred s := by
      dsimp only [pred]
      cases hst : P.stepOf (P.iterStep x s P.start) with
      | sink b =>
        exact absurd hst (stepOf_iterStep_not_sink_of_lt_evalTime P x (lt_trans hs ht_lt) b)
      | branch j _ =>
        have : stepVar s = j := by simp [stepVar, hst]
        exact this.symm.trans hs_eq
    let S := (range (P.evalTime x)).filter pred
    have hsub : ({s₁, s₂} : Finset ℕ) ⊆ S := by
      intro r hr
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact mem_filter.mpr ⟨mem_range.mpr (lt_trans hs₁ ht_lt), hmem_s r hs₁ rfl⟩
      · exact mem_filter.mpr ⟨mem_range.mpr (lt_trans hs₂ ht_lt), hmem_s r hs₂ heq.symm⟩
    have h2 : 2 ≤ S.card := card_pair hne ▸ card_le_card hsub
    have h1 : S.card ≤ 1 := by
      have hS_eq : S.card = P.queryCount x i := by
        dsimp only [S]
        unfold BranchingProgram.queryCount
        congr 1
        ext r
        simp only [pred, mem_filter]
        cases P.stepOf (P.iterStep x r P.start) <;> simp
      exact hS_eq ▸ hsem x i
    omega
  rw [← himg, card_image_of_injOn hinj, card_range]

private theorem semanticReadOne_subfuncMixed_diff {m t : ℕ} {α : Type*}
    {f : (Fin m → α) → Bool} (hmix : IsSubfuncMixed (2 * t) f)
    (P : BranchingProgram (Fin m) α) (hsem : P.IsSemanticReadK 1) (hcomp : ∀ x, P.eval x = f x)
    (ht_lt : ∀ x, t < P.evalTime x) {x y : Fin m → α}
    (hv : P.iterStep x t P.start = P.iterStep y t P.start)
    (hU_card : (P.queriesAt P.start t x ∪ P.queriesAt P.start t y).card ≤ 2 * t)
    (β₁ β₂ : Fin m → α)
    (hdiff : ∃ i ∈ P.queriesAt P.start t x ∪ P.queriesAt P.start t y, β₁ i ≠ β₂ i)
    (hout : ∀ i ∉ P.queriesAt P.start t x ∪ P.queriesAt P.start t y, β₁ i = β₂ i)
    (hβ₁ : ∀ i ∈ P.queriesAt P.start t x, β₁ i = x i)
    (hβ₂ : ∀ i ∈ P.queriesAt P.start t y, β₂ i = y i) :
    ∃ j : Fin m, j ∈ P.queriesAt P.start t x ∪ P.queriesAt P.start t y ∧
      β₁ j ≠ β₂ j ∧ j ∉ P.queriesAt P.start t x := by
  classical
  let Ix := P.queriesAt P.start t x
  let Iy := P.queriesAt P.start t y
  let U := Ix ∪ Iy
  obtain ⟨γ, hγ⟩ := hmix U hU_card β₁ β₂ hdiff hout
  let z₁ : Fin m → α := fun i => if i ∈ U then β₁ i else γ i
  let z₂ : Fin m → α := fun i => if i ∈ U then β₂ i else γ i
  obtain ⟨hiter₁, hq₁⟩ := P.iterStep_eq_of_disjoint_queriesAt (x := x) (y := z₁) (S := Ixᶜ)
    disjoint_compl_right (fun i hi => by
      have hiIx : i ∈ Ix := by simpa using hi
      simp only [z₁, U, mem_union_left Iy hiIx, ↓reduceIte, hβ₁ i hiIx])
  obtain ⟨hiter₂, _⟩ := P.iterStep_eq_of_disjoint_queriesAt (x := y) (y := z₂) (S := Iyᶜ)
    disjoint_compl_right (fun i hi => by
      have hiIy : i ∈ Iy := by simpa using hi
      simp only [z₂, U, mem_union_right Ix hiIy, ↓reduceIte, hβ₂ i hiIy])
  have heval_ne : P.eval z₁ ≠ P.eval z₂ := by
    rw [hcomp z₁, hcomp z₂]
    exact hγ
  obtain ⟨j, hzj_ne, hj_notMem⟩ := semanticReadOne_exists_unread_diff P hsem (ht_lt z₁)
    (hiter₁.trans (hv.trans hiter₂.symm)) heval_ne
  have hjU : j ∈ U := by
    by_contra hnotU
    exact hzj_ne (by simp [z₁, z₂, hnotU])
  exact ⟨j, hjU, by simpa [z₁, z₂, hjU] using hzj_ne, hq₁ ▸ hj_notMem⟩

private theorem semanticReadOne_inj_fiber {m t : ℕ} {α : Type*} [Fintype α]
    (hα : 2 ≤ Fintype.card α) {f : (Fin m → α) → Bool} (hmix : IsSubfuncMixed (2 * t) f)
    (P : BranchingProgram (Fin m) α) (hsem : P.IsSemanticReadK 1) (hcomp : ∀ x, P.eval x = f x)
    (ht_lt : ∀ x, t < P.evalTime x) (hcard_I : ∀ x, (P.queriesAt P.start t x).card = t)
    {x y : Fin m → α} (hv : P.iterStep x t P.start = P.iterStep y t P.start) :
    P.queriesAt P.start t x = P.queriesAt P.start t y ∧
      ∀ i ∈ P.queriesAt P.start t x, x i = y i := by
  classical
  let Ix := P.queriesAt P.start t x
  let Iy := P.queriesAt P.start t y
  let U := Ix ∪ Iy
  have hU_card : U.card ≤ 2 * t := by
    calc U.card ≤ Ix.card + Iy.card := card_union_le Ix Iy
      _ = t + t := by rw [hcard_I x, hcard_I y]
      _ = 2 * t := by ring
  have hagree_inter : ∀ i ∈ Ix ∩ Iy, x i = y i := by
    intro i₀ hi₀
    by_contra hxy_ne
    let β₁ : Fin m → α := fun i => if i ∈ Ix then x i else y i
    let β₂ : Fin m → α := fun i => if i ∈ Iy then y i else β₁ i
    obtain ⟨hi₀_Ix, hi₀_Iy⟩ := mem_inter.mp hi₀
    obtain ⟨j, hjU, hj_ne, hj_notIx⟩ := semanticReadOne_subfuncMixed_diff hmix P hsem hcomp ht_lt
      hv hU_card β₁ β₂ ⟨i₀, subset_union_left hi₀_Ix, by simp [β₁, β₂, hi₀_Ix, hi₀_Iy, hxy_ne]⟩
      (fun i hi => by simp [β₂, show i ∉ Iy from fun h => hi (subset_union_right h)])
      (fun i hi => by simp [β₁, Ix, hi]) (fun i hi => by simp [β₂, Iy, hi])
    exact hj_ne (by simp [β₁, β₂, Ix, hj_notIx])
  have hIx_eq_Iy : Ix = Iy := by
    by_contra hne
    have hnot_sub : ¬ Ix ⊆ Iy := fun hsub =>
      hne (eq_of_subset_of_card_le hsub (by rw [hcard_I x, hcard_I y]))
    obtain ⟨i₁, hi₁_Ix, hi₁_notIy⟩ := not_subset.mp hnot_sub
    obtain ⟨a, ha_ne⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card α) (x i₁)
    let β₁ : Fin m → α := fun i => if i ∈ Ix then x i else y i
    let β₂ : Fin m → α := Function.update β₁ i₁ a
    obtain ⟨j, _, hj_ne, hj_notIx⟩ := semanticReadOne_subfuncMixed_diff hmix P hsem hcomp ht_lt
      hv hU_card β₁ β₂ ⟨i₁, subset_union_left hi₁_Ix, by simp [β₁, β₂, hi₁_Ix, ha_ne.symm]⟩
      (fun i hi => by simp [β₂, show i ≠ i₁ from fun h => hi (h ▸ subset_union_left hi₁_Ix)])
      (fun i hi => by simp [β₁, Ix, hi])
      (fun i hi => by
        have hii₁ : i ≠ i₁ := fun h => hi₁_notIy (h ▸ hi)
        simp only [β₂, Function.update_of_ne hii₁, β₁]
        split_ifs with hiIx
        · exact hagree_inter i (mem_inter.mpr ⟨hiIx, hi⟩)
        · rfl)
    have hji₁ : j = i₁ := by
      by_contra hne_j
      exact hj_ne (by simp [β₂, hne_j])
    exact hj_notIx (hji₁ ▸ hi₁_Ix)
  exact ⟨hIx_eq_Iy, fun i hi => hagree_inter i (mem_inter.mpr ⟨hi, hIx_eq_Iy ▸ hi⟩)⟩

private theorem card_eq_on_subset_pow_sub {m t : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (x₀ : Fin m → α) {I₀ : Finset (Fin m)} (hcard : I₀.card = t) :
    (univ.filter fun x : Fin m → α => ∀ i ∈ I₀, x i = x₀ i).card = Fintype.card α ^ (m - t) := by
  classical
  have hbij : (univ.filter fun x : Fin m → α => ∀ i ∈ I₀, x i = x₀ i).card =
      Fintype.card (↥(I₀ᶜ) → α) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun x j => x.val j.val
        invFun := fun g =>
          ⟨fun i => if h : i ∈ I₀ then x₀ i else g ⟨i, mem_compl.mpr h⟩,
            mem_filter.mpr ⟨mem_univ _, fun i hi => by simp [hi]⟩⟩
        left_inv := fun x => by
          ext i
          by_cases hi : i ∈ I₀
          · simp [hi, (mem_filter.mp x.property).2 i hi]
          · simp [hi]
        right_inv := fun g => by
          ext j
          simp [mem_compl.mp j.property] }
  rw [hbij, Fintype.card_fun, Fintype.card_coe, card_compl, Fintype.card_fin, hcard]

/-- **Universal size lower bound for non-oblivious semantic read-once branching programs**
(Žák 1984; [Wegener][Wegener1987]; Simon and Szegedy 1992): every general
deterministic `BranchingProgram (Fin m) α` (`2 ≤ |α|`, `1 ≤ t`, `2 * t ≤ m`) satisfying
`P.IsSemanticReadK 1` and computing a `(2 * t)`-subfunction-mixed function `f` has at least
`Fintype.card α ^ t + 2` nodes. -/
theorem card_pow_add_two_le_size_of_isSemanticReadOne {m t : ℕ} {α : Type*} [Fintype α]
    (hα : 2 ≤ Fintype.card α) (ht1 : 1 ≤ t) (htm : 2 * t ≤ m) {f : (Fin m → α) → Bool}
    (hmix : IsSubfuncMixed (2 * t) f) (P : BranchingProgram (Fin m) α)
    (hsem : P.IsSemanticReadK 1) (hcomp : ∀ x, P.eval x = f x) :
    Fintype.card α ^ t + 2 ≤ P.size := by
  classical
  have ht_lt : ∀ x : Fin m → α, t < P.evalTime x := fun x => by
    have := semanticReadOne_evalTime_ge_of_isSubfuncMixed hα htm hmix P hcomp x
    omega
  have hcard_I : ∀ x : Fin m → α, (P.queriesAt P.start t x).card = t := fun x =>
    semanticReadOne_card_queriesAt_eq ht1 htm P hsem (ht_lt x)
  let V : Finset (Fin P.size) := univ.image fun x : Fin m → α => P.iterStep x t P.start
  have hnonconst : (∃ x : Fin m → α, P.eval x = true) ∧ (∃ x : Fin m → α, P.eval x = false) := by
    let i₀ : Fin m := ⟨0, by omega⟩
    let a₀ : α := (Fintype.equivFin α).symm ⟨0, by omega⟩
    obtain ⟨a₁, ha₁⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card α) a₀
    let β₁ : Fin m → α := fun _ => a₀
    let β₂ : Fin m → α := Function.update β₁ i₀ a₁
    obtain ⟨γ, hγ⟩ := hmix {i₀} (by simp; omega) β₁ β₂
      ⟨i₀, mem_singleton_self i₀, by simp [β₁, β₂, ha₁.symm]⟩
      (fun i hi => by simp only [β₂, Function.update_of_ne (fun h => hi (mem_singleton.mpr h))])
    let z₁ : Fin m → α := fun i => if i ∈ ({i₀} : Finset (Fin m)) then β₁ i else γ i
    let z₂ : Fin m → α := fun i => if i ∈ ({i₀} : Finset (Fin m)) then β₂ i else γ i
    have hne : P.eval z₁ ≠ P.eval z₂ := by
      rw [hcomp z₁, hcomp z₂]
      exact hγ
    cases he₁ : P.eval z₁ <;> cases he₂ : P.eval z₂
    · exact absurd (he₁.trans he₂.symm) hne
    · exact ⟨⟨z₂, he₂⟩, ⟨z₁, he₁⟩⟩
    · exact ⟨⟨z₁, he₁⟩, ⟨z₂, he₂⟩⟩
    · exact absurd (he₁.trans he₂.symm) hne
  obtain ⟨⟨xT, hxT⟩, ⟨xF, hxF⟩⟩ := hnonconst
  let sT := P.iterStep xT (P.evalTime xT) P.start
  let sF := P.iterStep xF (P.evalTime xF) P.start
  have hsT : P.stepOf sT = .sink true := by
    have h1 := P.stepOf_iterStep_eq_sink_of_evalTime_le xT (P.evalTime xT) P.start le_rfl
    have hxT' : P.nodes.eval xT P.start = true := hxT
    rwa [hxT'] at h1
  have hsF : P.stepOf sF = .sink false := by
    have h1 := P.stepOf_iterStep_eq_sink_of_evalTime_le xF (P.evalTime xF) P.start le_rfl
    have hxF' : P.nodes.eval xF P.start = false := hxF
    rwa [hxF'] at h1
  have hsT_ne_sF : sT ≠ sF := fun h => by
    have := hsT.symm.trans (h ▸ hsF)
    cases this
  have hsNotV : ∀ {s : Fin P.size} {b : Bool}, P.stepOf s = .sink b → s ∉ V := fun hst hmem => by
    obtain ⟨x, _, hx_eq⟩ := mem_image.mp hmem
    exact stepOf_iterStep_not_sink_of_lt_evalTime P x (ht_lt x) _ (hx_eq ▸ hst)
  have hV_add_two : V.card + 2 ≤ P.size := by
    have hc := card_le_card (subset_univ (insert sT (insert sF V)))
    rw [card_insert_of_notMem (by simp [hsT_ne_sF, hsNotV hsT]),
      card_insert_of_notMem (hsNotV hsF), card_univ, Fintype.card_fin] at hc
    omega
  have hfiber_le : ∀ v ∈ V,
      (univ.filter fun x : Fin m → α => P.iterStep x t P.start = v).card ≤
        Fintype.card α ^ (m - t) := fun v hv => by
    obtain ⟨x₀, _, rfl⟩ := mem_image.mp hv
    rw [← card_eq_on_subset_pow_sub x₀ (hcard_I x₀)]
    refine card_le_card fun x hx => mem_filter.mpr ⟨mem_univ x, fun i hi => ?_⟩
    obtain ⟨hI, hval⟩ := semanticReadOne_inj_fiber hα hmix P hsem hcomp ht_lt hcard_I
      (mem_filter.mp hx).2
    exact hval i (hI.symm ▸ hi)
  have htotal : Fintype.card α ^ m ≤ V.card * Fintype.card α ^ (m - t) := by
    calc Fintype.card α ^ m
        = Fintype.card (Fin m → α) := by simp [Fintype.card_fin]
      _ = ∑ v ∈ V, (univ.filter fun x : Fin m → α => P.iterStep x t P.start = v).card := by
            rw [← card_univ]
            exact card_eq_sum_card_image (fun x : Fin m → α => P.iterStep x t P.start) univ
      _ ≤ ∑ _v ∈ V, Fintype.card α ^ (m - t) := sum_le_sum hfiber_le
      _ = V.card * Fintype.card α ^ (m - t) := by rw [sum_const, smul_eq_mul]
  rw [show Fintype.card α ^ m = Fintype.card α ^ t * Fintype.card α ^ (m - t) by
    rw [← pow_add, show t + (m - t) = m by omega]] at htotal
  have hV_ge : Fintype.card α ^ t ≤ V.card :=
    Nat.le_of_mul_le_mul_right htotal (pow_pos (by omega) _)
  omega

/-! ### Theorem 2: Savický–Žák semantic read-once vs. time-`(m + 1)` semantic read-`2` cliff -/

/-- Explicit computable Savický–Žák modular pointer Boolean function on `Fin (p - 1)`: computes
`s = (∑ i, if x i then i + 1 else 0) mod p` and returns `x (s - 1)` when `1 ≤ s < p` (`false`
when `s = 0`). -/
@[expose] def savickyZakPointer (p : ℕ) (x : Fin (p - 1) → Bool) : Bool :=
  let s := (∑ i : Fin (p - 1), if x i then i.val + 1 else 0) % p
  if h : 1 ≤ s ∧ s < p then x ⟨s - 1, by omega⟩ else false

section SavickyZakHelpers

private inductive SZNode (p : ℕ) where
  | start0
  | scan (l : Fin (p - 2)) (r : Fin p)
  | finalRead (j : Fin (p - 1))
  | sinkNode (b : Bool)
  deriving DecidableEq

private def szNodeEquiv (p : ℕ) :
    SZNode p ≃ (Unit ⊕ (Fin (p - 2) × Fin p)) ⊕ (Fin (p - 1) ⊕ Bool) where
  toFun
    | .start0 => .inl (.inl ())
    | .scan l r => .inl (.inr (l, r))
    | .finalRead j => .inr (.inl j)
    | .sinkNode b => .inr (.inr b)
  invFun
    | .inl (.inl ()) => .start0
    | .inl (.inr (l, r)) => .scan l r
    | .inr (.inl j) => .finalRead j
    | .inr (.inr b) => .sinkNode b
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with ((⟨⟩ | ⟨l, r⟩) | (j | b)) <;> rfl

private instance (p : ℕ) : Fintype (SZNode p) :=
  Fintype.ofEquiv _ (szNodeEquiv p).symm

private theorem card_szNode {p : ℕ} (hp : 2 ≤ p) :
    Fintype.card (SZNode p) = p * (p - 1) + 2 := by
  rw [Fintype.card_congr (szNodeEquiv p)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  zify [hp, show 1 ≤ p by omega]
  ring

private def szRank {p : ℕ} : SZNode p → ℕ
  | .sinkNode _ => 0
  | .finalRead _ => 1
  | .scan l _ => p - 1 - l.val
  | .start0 => p

private def szGraph (p : ℕ) (hp : 3 ≤ p) :
    BranchingProgram.Graph (Fin (p - 1)) Bool (SZNode p) where
  start := .start0
  node
    | .sinkNode b => .sink b
    | .finalRead j => .branch j fun b => .sinkNode b
    | .start0 => .branch ⟨0, by omega⟩ fun b =>
        .scan ⟨0, by omega⟩ ⟨if b then 1 else 0, by split_ifs <;> omega⟩
    | .scan l r => .branch ⟨l.val + 1, by omega⟩ fun b =>
        let r' : Fin p := ⟨(r.val + if b then l.val + 2 else 0) % p, Nat.mod_lt _ (by omega)⟩
        if hl : l.val + 1 < p - 2 then .scan ⟨l.val + 1, hl⟩ r'
        else if hr0 : r'.val = 0 then .sinkNode false
        else .finalRead ⟨r'.val - 1, by omega⟩
  rank := szRank
  rank_lt v i next b h := by
    cases v with
    | sinkNode _ => cases h
    | finalRead j =>
      injection h with _ hnext; subst hnext
      simp [szRank]
    | start0 =>
      injection h with _ hnext; subst hnext
      simp only [szRank]
      omega
    | scan l r =>
      have hl_lt : l.val < p - 2 := l.isLt
      injection h with _ hnext; subst hnext
      dsimp only
      split_ifs with hl hr0 <;> simp only [szRank] <;> omega

private theorem szGraph_scan_ico_cons {p : ℕ} (hp : 3 ≤ p) (l : Fin (p - 2)) :
    ((List.Ico (l.val + 1) (p - 1)).attach.map fun ⟨k, hk⟩ =>
      (⟨k, (List.Ico.mem.mp hk).2⟩ : Fin (p - 1))) =
    (⟨l.val + 1, by omega⟩ : Fin (p - 1)) ::
      ((List.Ico (l.val + 2) (p - 1)).attach.map fun ⟨k, hk⟩ =>
        (⟨k, (List.Ico.mem.mp hk).2⟩ : Fin (p - 1))) := by
  have hl_lt : l.val < p - 2 := l.isLt
  apply List.ext_getElem
  · simp
    omega
  · intro k hk1 hk2
    ext
    cases k with
    | zero => simp [List.Ico]
    | succ k =>
      simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_attach, List.Ico,
        List.getElem_range']
      omega

private theorem szGraph_scan_spec {p : ℕ} (hp : 3 ≤ p) :
    ∀ (rem : ℕ) (l : Fin (p - 2)) (r : Fin p) (x : Fin (p - 1) → Bool),
      p - 2 - l.val = rem →
      let total := (r.val + ∑ i ∈ univ.filter (fun i : Fin (p - 1) => l.val + 1 ≤ i.val),
        if x i then i.val + 1 else 0) % p
      (szGraph p hp).evalNode x (.scan l r) =
        (if h : 1 ≤ total ∧ total < p then x ⟨total - 1, by omega⟩ else false) ∧
      ∃ tail : List (Fin (p - 1)), tail.length ≤ 1 ∧
        graphQueries (szGraph p hp) x (.scan l r) =
          ((List.Ico (l.val + 1) (p - 1)).attach.map fun ⟨k, hk⟩ =>
            (⟨k, (List.Ico.mem.mp hk).2⟩ : Fin (p - 1))) ++ tail
  | 0, l, _, _, hrem => absurd l.isLt (by omega)
  | rem + 1, l, r, x, hrem => by
      let G := szGraph p hp
      let idx_l : Fin (p - 1) := ⟨l.val + 1, by omega⟩
      let r' : Fin p := ⟨(r.val + if x idx_l then l.val + 2 else 0) % p, Nat.mod_lt _ (by omega)⟩
      have hnode : G.node (.scan l r) = .branch idx_l (fun b =>
          let rb : Fin p := ⟨(r.val + if b then l.val + 2 else 0) % p, Nat.mod_lt _ (by omega)⟩
          if hl : l.val + 1 < p - 2 then .scan ⟨l.val + 1, hl⟩ rb
          else if hr0 : rb.val = 0 then .sinkNode false
          else .finalRead ⟨rb.val - 1, by omega⟩) := rfl
      have hsink (b : Bool) : G.node (.sinkNode b) = .sink b := rfl
      have hfinal (j : Fin (p - 1)) : G.node (.finalRead j) = .branch j .sinkNode := rfl
      have hmod_eq :
          (r'.val + ∑ i ∈ univ.filter (fun i : Fin (p - 1) => l.val + 2 ≤ i.val),
            if x i then i.val + 1 else 0) % p =
          (r.val + ∑ i ∈ univ.filter (fun i : Fin (p - 1) => l.val + 1 ≤ i.val),
            if x i then i.val + 1 else 0) % p := by
        have hfilt : univ.filter (fun i : Fin (p - 1) => l.val + 1 ≤ i.val) =
            insert idx_l (univ.filter fun i : Fin (p - 1) => l.val + 2 ≤ i.val) := by
          ext i
          simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, idx_l]
          omega
        rw [hfilt, sum_insert (by simp [idx_l]), ← Nat.add_assoc, Nat.add_mod (r.val + _) _ p]
        simp [r', idx_l]
      have hico := szGraph_scan_ico_cons hp l
      have he_congr : ∀ a b : ℕ, a = b →
          (if h : 1 ≤ a ∧ a < p then x ⟨a - 1, by omega⟩ else false) =
            (if h : 1 ≤ b ∧ b < p then x ⟨b - 1, by omega⟩ else false) := by
        rintro a _ rfl
        rfl
      by_cases hl : l.val + 1 < p - 2
      · obtain ⟨he_ih, tail, htail_len, hq_ih⟩ :=
          szGraph_scan_spec hp rem ⟨l.val + 1, hl⟩ r' x (by dsimp only; omega)
        dsimp only at he_ih ⊢
        refine ⟨?_, tail, htail_len, ?_⟩
        · rw [BranchingProgram.Graph.evalNode_branch x hnode]
          simpa only [hl, ↓reduceDIte] using he_ih.trans (he_congr _ _ hmod_eq)
        · rw [graphQueries_branch G x hnode]
          simp only [hl, ↓reduceDIte]
          rw [hq_ih, hico, List.cons_append]
      · have hl_end : l.val + 2 = p - 1 := by
          have := l.isLt
          omega
        have hempty_sum :
            ∑ i ∈ univ.filter (fun i : Fin (p - 1) => l.val + 2 ≤ i.val),
              (if x i then i.val + 1 else 0) = 0 :=
          sum_eq_zero fun i hi => by
            have := i.isLt
            have := (mem_filter.mp hi).2
            omega
        have htot_eq :
            (r.val + ∑ i ∈ univ.filter (fun i : Fin (p - 1) => l.val + 1 ≤ i.val),
              if x i then i.val + 1 else 0) % p = r'.val := by
          rw [← hmod_eq, hempty_sum, add_zero, Nat.mod_eq_of_lt r'.isLt]
        have hico_end :
            ((List.Ico (l.val + 2) (p - 1)).attach.map fun ⟨k, hk⟩ =>
              (⟨k, (List.Ico.mem.mp hk).2⟩ : Fin (p - 1))) = [] := by
          simp [hl_end]
        dsimp only
        rw [he_congr _ _ htot_eq]
        have hnext_step :
            (let rb : Fin p :=
              ⟨(r.val + if x idx_l then l.val + 2 else 0) % p, Nat.mod_lt _ (by omega)⟩
            if hl' : l.val + 1 < p - 2 then SZNode.scan ⟨l.val + 1, hl'⟩ rb
            else if hr0' : rb.val = 0 then .sinkNode false
            else .finalRead ⟨rb.val - 1, by omega⟩) =
            (if hr0' : r'.val = 0 then .sinkNode false
              else .finalRead ⟨r'.val - 1, by have := r'.isLt; omega⟩) := by
          change (if hl' : l.val + 1 < p - 2 then _ else _) = _
          simp only [hl, ↓reduceDIte]
          rfl
        by_cases hr0 : r'.val = 0
        · refine ⟨?_, [], by simp, ?_⟩
          · rw [BranchingProgram.Graph.evalNode_branch x hnode, hnext_step]
            simp only [hr0, ↓reduceDIte, BranchingProgram.Graph.evalNode_sink x (hsink false)]
            simp
          · rw [graphQueries_branch G x hnode, hnext_step]
            simp only [hr0, ↓reduceDIte, graphQueries_sink G x (hsink false), hico, hico_end,
              List.append_nil, idx_l]
        · let j_fin : Fin (p - 1) := ⟨r'.val - 1, by have := r'.isLt; omega⟩
          have hr_bounds : 1 ≤ r'.val ∧ r'.val < p := ⟨by omega, r'.isLt⟩
          refine ⟨?_, [j_fin], by simp, ?_⟩
          · rw [BranchingProgram.Graph.evalNode_branch x hnode, hnext_step]
            simp only [hr0, ↓reduceDIte]
            rw [BranchingProgram.Graph.evalNode_branch x (hfinal j_fin),
              BranchingProgram.Graph.evalNode_sink x (hsink _)]
            split_ifs
            rfl
          · rw [graphQueries_branch G x hnode, hnext_step]
            simp only [hr0, ↓reduceDIte]
            rw [graphQueries_branch G x (hfinal j_fin), graphQueries_sink G x (hsink _),
              hico, hico_end]
            rfl

private theorem savickyZak_upper_bound {p : ℕ} (hp : 3 ≤ p) :
    ∃ Q : BranchingProgram (Fin (p - 1)) Bool,
      (∀ x, Q.eval x = savickyZakPointer p x) ∧
      Q.RunsInTime p ∧
      Q.IsSemanticReadK 2 ∧
      Q.size = p * (p - 1) + 2 := by
  let G := szGraph p hp
  obtain ⟨Q, hsize, heval, htime, hqcnt⟩ := exists_bp_of_graph G
  have hrank_start : G.rank G.start = p := rfl
  rw [hrank_start] at htime
  rw [card_szNode (by omega)] at hsize
  refine ⟨Q, fun x => ?_, htime, fun x idx => ?_, hsize⟩
  · rw [heval x]
    change G.evalNode x .start0 = savickyZakPointer p x
    have hstart : G.node .start0 = .branch ⟨0, by omega⟩ (fun b =>
        .scan ⟨0, by omega⟩ ⟨if b then 1 else 0, by split_ifs <;> omega⟩) := rfl
    rw [BranchingProgram.Graph.evalNode_branch x hstart]
    obtain ⟨he_scan, _⟩ := szGraph_scan_spec hp (p - 2) ⟨0, by omega⟩
      ⟨if x ⟨0, by omega⟩ then 1 else 0, by split_ifs <;> omega⟩ x (by simp)
    rw [he_scan]
    have hsum_all :
        ((if x ⟨0, by omega⟩ then 1 else 0) +
          ∑ i ∈ univ.filter (fun i : Fin (p - 1) => 1 ≤ i.val),
            if x i then i.val + 1 else 0) =
        ∑ i : Fin (p - 1), if x i then i.val + 1 else 0 := by
      have huniv : (univ : Finset (Fin (p - 1))) =
          insert (⟨0, by omega⟩ : Fin (p - 1))
            (univ.filter fun i : Fin (p - 1) => 1 ≤ i.val) := by
        ext i
        simp only [mem_univ, true_iff, mem_insert, mem_filter, true_and, Fin.ext_iff]
        omega
      conv_rhs => rw [huniv, sum_insert (by simp)]
    simp only [savickyZakPointer, hsum_all]
  · rw [hqcnt x idx]
    have hstart : G.node .start0 = .branch ⟨0, by omega⟩ (fun b =>
        .scan ⟨0, by omega⟩ ⟨if b then 1 else 0, by split_ifs <;> omega⟩) := rfl
    have hq0 := graphQueries_branch G x hstart
    obtain ⟨_, tail, htail_len, hq_scan⟩ := szGraph_scan_spec hp (p - 2) ⟨0, by omega⟩
      ⟨if x ⟨0, by omega⟩ then 1 else 0, by split_ifs <;> omega⟩ x (by simp)
    have hq_full : graphQueries G x G.start =
        (⟨0, by omega⟩ : Fin (p - 1)) ::
          (((List.Ico 1 (p - 1)).attach.map fun ⟨k, hk⟩ =>
            (⟨k, (List.Ico.mem.mp hk).2⟩ : Fin (p - 1))) ++ tail) :=
      hq0.trans (congrArg _ hq_scan)
    rw [hq_full, ← List.cons_append, List.count_append]
    let pref : List (Fin (p - 1)) :=
      (⟨0, by omega⟩ : Fin (p - 1)) ::
        ((List.Ico 1 (p - 1)).attach.map fun ⟨k, hk⟩ =>
          (⟨k, (List.Ico.mem.mp hk).2⟩ : Fin (p - 1)))
    have hpref_nodup : pref.Nodup := by
      have hmap : pref.map Fin.val = List.range (p - 1) := by
        apply List.ext_getElem
        · simp only [pref, List.length_map, List.length_cons, List.length_attach, List.Ico.length,
            List.length_range]
          omega
        · intro k hk1 hk2
          cases k with
          | zero => simp [pref]
          | succ k =>
            simp only [pref, List.map_cons, List.getElem_cons_succ, List.getElem_map,
              List.getElem_attach, List.Ico, List.getElem_range', List.getElem_range]
            omega
      exact List.Nodup.of_map Fin.val (hmap ▸ List.nodup_range)
    have hc1 : pref.count idx ≤ 1 := List.nodup_iff_count_le_one.mp hpref_nodup idx
    have hc2 : tail.count idx ≤ 1 := List.count_le_length.trans htail_len
    change pref.count idx + tail.count idx ≤ 2
    omega

/-! ### Character-orthogonality subset-sum surjectivity on `ZMod p` (`p ≥ 251`) -/

private theorem norm_one_add_zmodChar_sq (p : ℕ) (r : ZMod p) :
    ‖(1 : ℂ) + Matrix.zmodChar p r‖ ^ 2 =
      2 + 2 * Real.cos (2 * Real.pi * (r.val : ℝ) / (p : ℝ)) := by
  set θ : ℝ := 2 * Real.pi * (r.val : ℝ) / (p : ℝ)
  have hchar : Matrix.zmodChar p r = Complex.cos θ + Complex.sin θ * Complex.I := by
    rw [Matrix.zmodChar]
    have harg : 2 * Real.pi * Complex.I * (r.val : ℂ) / (p : ℂ) = (θ : ℂ) * Complex.I := by
      simp only [θ]; push_cast; ring
    rw [harg, Complex.exp_mul_I]
  rw [hchar, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : ((1 : ℂ) + (Complex.cos θ + Complex.sin θ * Complex.I)).re = 1 + Real.cos θ := by
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have him : ((1 : ℂ) + (Complex.cos θ + Complex.sin θ * Complex.I)).im = Real.sin θ := by
    simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  rw [hre, him]
  nlinarith [Real.cos_sq_add_sin_sq θ]

private theorem norm_one_add_zmodChar_sq_le_four (p : ℕ) (r : ZMod p) :
    ‖(1 : ℂ) + Matrix.zmodChar p r‖ ^ 2 ≤ 4 := by
  rw [norm_one_add_zmodChar_sq]
  linarith [Real.cos_le_one (2 * Real.pi * (r.val : ℝ) / (p : ℝ))]

private theorem norm_one_add_zmodChar_sq_le_three {p : ℕ} (hp : 0 < p) {r : ZMod p}
    (hlo : p ≤ 6 * r.val) (hhi : 6 * r.val ≤ 5 * p) :
    ‖(1 : ℂ) + Matrix.zmodChar p r‖ ^ 2 ≤ 3 := by
  rw [norm_one_add_zmodChar_sq]
  set θ : ℝ := 2 * Real.pi * (r.val : ℝ) / (p : ℝ)
  have hp_r : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hpi : 0 < Real.pi := Real.pi_pos
  have hθ_lo : Real.pi / 3 ≤ θ := by
    dsimp only [θ]
    rw [div_le_div_iff₀ (by norm_num) hp_r]
    cast_nlinarith [hlo, hpi]
  have hθ_hi : θ ≤ 5 * Real.pi / 3 := by
    dsimp only [θ]
    rw [div_le_div_iff₀ hp_r (by norm_num)]
    cast_nlinarith [hhi, hpi]
  have hcos : Real.cos θ ≤ 1 / 2 := by
    by_cases hle : θ ≤ Real.pi
    · rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hle hθ_lo
    · push Not at hle
      rw [← Real.cos_two_pi_sub θ, ← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  linarith

private theorem six_q_sq_mul_three_fourths_pow_lt_one :
    ∀ m : ℕ, ((6 * (m + 42) + 4 : ℕ) : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (m + 42) < 1
  | 0 => by norm_num
  | m + 1 => by
    have ih := six_q_sq_mul_three_fourths_pow_lt_one m
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hstep : ((6 * (m + 43) + 4 : ℕ) : ℝ) ^ 2 * (3 / 4 : ℝ) ≤
        ((6 * (m + 42) + 4 : ℕ) : ℝ) ^ 2 := by
      cast_nlinarith [hm0]
    calc ((6 * (m + 43) + 4 : ℕ) : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (m + 43)
        = (((6 * (m + 43) + 4 : ℕ) : ℝ) ^ 2 * (3 / 4 : ℝ)) * (3 / 4 : ℝ) ^ (m + 42) := by
            rw [show m + 43 = (m + 42) + 1 by omega, pow_succ]
            ring
      _ ≤ ((6 * (m + 42) + 4 : ℕ) : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (m + 42) :=
            mul_le_mul_of_nonneg_right hstep (by positivity)
      _ < 1 := ih

private theorem subset_sum_zmod_orth_eq {p : ℕ} [Fact p.Prime]
    (S : Finset (ZMod p)) (c : ZMod p) (hno : ¬ ∃ B ⊆ S, ∑ a ∈ B, a = c) :
    (0 : ℂ) = (2 : ℂ) ^ S.card +
      ∑ t ∈ univ.erase (0 : ZMod p),
        Matrix.zmodChar p (-(t * c)) * ∏ a ∈ S, ((1 : ℂ) + Matrix.zmodChar p (t * a)) := by
  classical
  have hgood_empty : S.powerset.filter (fun B => ∑ a ∈ B, a = c) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro B hB
    obtain ⟨hBS, hsum⟩ := mem_filter.mp hB
    exact hno ⟨B, mem_powerset.mp hBS, hsum⟩
  have hprod_sum (t : ZMod p) :
      ∏ a ∈ S, ((1 : ℂ) + Matrix.zmodChar p (t * a)) =
        ∑ B ∈ S.powerset, Matrix.zmodChar p (t * ∑ a ∈ B, a) := by
    have hprod_B (B : Finset (ZMod p)) :
        ∏ a ∈ B, Matrix.zmodChar p (t * a) = Matrix.zmodChar p (t * ∑ a ∈ B, a) := by
      induction B using Finset.cons_induction with
      | empty => simp [Matrix.zmodChar_zero]
      | cons a U ha ih => rw [prod_cons, sum_cons ha, mul_add, Matrix.zmodChar_add, ih]
    rw [prod_one_add]
    exact sum_congr rfl fun B _ => hprod_B B
  have htotal :
      ∑ t : ZMod p,
        Matrix.zmodChar p (-(t * c)) * ∏ a ∈ S, ((1 : ℂ) + Matrix.zmodChar p (t * a)) = 0 := by
    have hrewrite :
        ∑ t : ZMod p,
          Matrix.zmodChar p (-(t * c)) * ∏ a ∈ S, ((1 : ℂ) + Matrix.zmodChar p (t * a)) =
        ∑ t : ZMod p, ∑ B ∈ S.powerset,
          Matrix.zmodChar p (-(t * c)) * Matrix.zmodChar p (t * ∑ a ∈ B, a) :=
      sum_congr rfl fun t _ => by rw [hprod_sum t, Finset.mul_sum]
    rw [hrewrite, sum_comm]
    have hinner : ∀ B ∈ S.powerset,
        ∑ t : ZMod p, Matrix.zmodChar p (-(t * c)) * Matrix.zmodChar p (t * ∑ a ∈ B, a) =
          if ∑ a ∈ B, a = c then (p : ℂ) else 0 := fun B _ => by
      have h1 (t : ZMod p) :
          Matrix.zmodChar p (-(t * c)) * Matrix.zmodChar p (t * ∑ a ∈ B, a) =
            Matrix.zmodChar p (t * (∑ a ∈ B, a - c)) := by
        rw [← Matrix.zmodChar_add]
        congr 1
        ring
      simp_rw [h1, Matrix.sum_zmodChar, sub_eq_zero]
    rw [sum_congr rfl hinner, ← sum_filter, hgood_empty, sum_empty]
  rw [← sum_erase_add univ _ (mem_univ (0 : ZMod p)), add_comm] at htotal
  have ht0 : Matrix.zmodChar p (-((0 : ZMod p) * c)) *
      ∏ a ∈ S, ((1 : ℂ) + Matrix.zmodChar p ((0 : ZMod p) * a)) = (2 : ℂ) ^ S.card := by
    simp [Matrix.zmodChar_zero, one_add_one_eq_two]
  rw [ht0] at htotal
  exact htotal.symm

private theorem subset_sum_zmod_char_term_lt {p : ℕ} [Fact p.Prime] (hp : 251 ≤ p)
    (S : Finset (ZMod p)) (h0 : (0 : ZMod p) ∉ S) (hcard : (p + 1) / 2 ≤ S.card)
    (c t : ZMod p) (ht_ne : t ≠ 0) :
    ‖Matrix.zmodChar p (-(t * c)) * ∏ a ∈ S, ((1 : ℂ) + Matrix.zmodChar p (t * a))‖ <
      (2 : ℝ) ^ S.card / ((p - 1 : ℕ) : ℝ) := by
  classical
  have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left (by omega)
  let Bad : Finset (ZMod p) :=
    (Icc 1 (p / 6)).image Nat.cast ∪ (Icc (p - p / 6) (p - 1)).image Nat.cast
  have hBad_card : Bad.card ≤ 2 * (p / 6) := by
    calc Bad.card
        ≤ ((Icc 1 (p / 6)).image (Nat.cast : ℕ → ZMod p)).card +
            ((Icc (p - p / 6) (p - 1)).image (Nat.cast : ℕ → ZMod p)).card := card_union_le ..
      _ ≤ (Icc 1 (p / 6)).card + (Icc (p - p / 6) (p - 1)).card :=
            Nat.add_le_add card_image_le card_image_le
      _ ≤ p / 6 + p / 6 := by simp only [Nat.card_Icc]; omega
      _ = 2 * (p / 6) := by ring
  rw [norm_mul, Matrix.norm_zmodChar, one_mul, norm_prod]
  set M : ℝ := ∏ a ∈ S, ‖(1 : ℂ) + Matrix.zmodChar p (t * a)‖
  let mulT : ZMod p ↪ ZMod p := ⟨fun a => t * a, mul_right_injective₀ ht_ne⟩
  let T : Finset (ZMod p) := S.map mulT
  have hT_card : T.card = S.card := card_map mulT
  have h0_not_T : (0 : ZMod p) ∉ T := fun hmem => by
    obtain ⟨a, haS, hta⟩ := mem_map.mp hmem
    rcases mul_eq_zero.mp hta with rfl | rfl
    · exact ht_ne rfl
    · exact h0 haS
  have hM_sq : M ^ 2 = ∏ r ∈ T, ‖(1 : ℂ) + Matrix.zmodChar p r‖ ^ 2 := by
    dsimp only [M, T]
    rw [← prod_pow, prod_map]
    rfl
  have hgood_r : ∀ r ∈ T \ Bad, ‖(1 : ℂ) + Matrix.zmodChar p r‖ ^ 2 ≤ 3 := fun r hr => by
    obtain ⟨hrT, hrNotBad⟩ := mem_sdiff.mp hr
    have hr0 : r ≠ 0 := fun h => h0_not_T (h ▸ hrT)
    have hr_pos : 1 ≤ r.val :=
      Nat.one_le_iff_ne_zero.mpr fun h => hr0 ((ZMod.val_eq_zero r).mp h)
    have hr_lt : r.val ≤ p - 1 := by
      have := ZMod.val_lt r
      omega
    have hgt1 : p / 6 < r.val := by
      by_contra hle
      exact hrNotBad (subset_union_left (mem_image.mpr
        ⟨r.val, mem_Icc.mpr ⟨hr_pos, by omega⟩, ZMod.natCast_zmod_val r⟩))
    have hlt2 : r.val < p - p / 6 := by
      by_contra hge
      exact hrNotBad (subset_union_right (mem_image.mpr
        ⟨r.val, mem_Icc.mpr ⟨by omega, hr_lt⟩, ZMod.natCast_zmod_val r⟩))
    exact norm_one_add_zmodChar_sq_le_three (by omega) (by omega) (by omega)
  have hsplit_T : T = T \ Bad ∪ T ∩ Bad := (sdiff_union_inter T Bad).symm
  have hprod_bound : M ^ 2 ≤ (4 : ℝ) ^ S.card * (3 / 4 : ℝ) ^ ((p + 1) / 6) := by
    rw [hM_sq, hsplit_T, prod_union (disjoint_sdiff_inter T Bad)]
    have hp1 : ∏ r ∈ T \ Bad, ‖(1 : ℂ) + Matrix.zmodChar p r‖ ^ 2 ≤ (3 : ℝ) ^ (T \ Bad).card := by
      calc ∏ r ∈ T \ Bad, ‖(1 : ℂ) + Matrix.zmodChar p r‖ ^ 2
          ≤ ∏ _r ∈ T \ Bad, (3 : ℝ) := by gcongr with r hr; exact hgood_r r hr
        _ = (3 : ℝ) ^ (T \ Bad).card := by simp
    have hp2 : ∏ r ∈ T ∩ Bad, ‖(1 : ℂ) + Matrix.zmodChar p r‖ ^ 2 ≤ (4 : ℝ) ^ (T ∩ Bad).card := by
      calc ∏ r ∈ T ∩ Bad, ‖(1 : ℂ) + Matrix.zmodChar p r‖ ^ 2
          ≤ ∏ _r ∈ T ∩ Bad, (4 : ℝ) := by
            gcongr with r _
            exact norm_one_add_zmodChar_sq_le_four p r
        _ = (4 : ℝ) ^ (T ∩ Bad).card := by simp
    have hcards : (T \ Bad).card + (T ∩ Bad).card = S.card := by
      rw [← card_union_of_disjoint (disjoint_sdiff_inter T Bad), ← hsplit_T, hT_card]
    have hk_ge : (p + 1) / 6 ≤ (T \ Bad).card := by
      have hle_bad : (T ∩ Bad).card ≤ 2 * (p / 6) :=
        (card_le_card inter_subset_right).trans hBad_card
      omega
    calc (∏ r ∈ T \ Bad, ‖(1 : ℂ) + Matrix.zmodChar p r‖ ^ 2) *
          (∏ r ∈ T ∩ Bad, ‖(1 : ℂ) + Matrix.zmodChar p r‖ ^ 2)
        ≤ (3 : ℝ) ^ (T \ Bad).card * (4 : ℝ) ^ (T ∩ Bad).card :=
          mul_le_mul hp1 hp2 (prod_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = (4 : ℝ) ^ S.card * (3 / 4 : ℝ) ^ (T \ Bad).card := by
          rw [← hcards, pow_add, div_pow]
          field_simp
      _ ≤ (4 : ℝ) ^ S.card * (3 / 4 : ℝ) ^ ((p + 1) / 6) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_ge) (by positivity)
  set q := (p + 1) / 6
  have htail : ((p - 1 : ℕ) : ℝ) ^ 2 * (3 / 4 : ℝ) ^ q < 1 := by
    have hp_le : p - 1 ≤ 6 * ((q - 42) + 42) + 4 := by omega
    have hcast_le : ((p - 1 : ℕ) : ℝ) ^ 2 ≤ ((6 * ((q - 42) + 42) + 4 : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hp_le) 2
    rw [show q = (q - 42) + 42 by omega]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hcast_le (by positivity))
      (six_q_sq_mul_three_fourths_pow_lt_one (q - 42))
  have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_sq_lt : M ^ 2 < ((2 : ℝ) ^ S.card / ((p - 1 : ℕ) : ℝ)) ^ 2 := by
    have h24 : ((2 : ℝ) ^ S.card) ^ 2 = (4 : ℝ) ^ S.card := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [div_pow, h24, lt_div_iff₀ (sq_pos_of_pos hp1_pos)]
    calc M ^ 2 * ((p - 1 : ℕ) : ℝ) ^ 2
        ≤ (4 : ℝ) ^ S.card * (((p - 1 : ℕ) : ℝ) ^ 2 * (3 / 4 : ℝ) ^ q) := by
          linarith [mul_le_mul_of_nonneg_right hprod_bound (sq_nonneg ((p - 1 : ℕ) : ℝ))]
      _ < (4 : ℝ) ^ S.card * 1 := mul_lt_mul_of_pos_left htail (by positivity)
      _ = (4 : ℝ) ^ S.card := mul_one _
  have hM_nonneg : 0 ≤ M := prod_nonneg fun _ _ => norm_nonneg _
  have htarget_pos : 0 < (2 : ℝ) ^ S.card / ((p - 1 : ℕ) : ℝ) := by positivity
  nlinarith [sq_nonneg (M - (2 : ℝ) ^ S.card / ((p - 1 : ℕ) : ℝ))]

/-- Subset-sum surjectivity on `ZMod p` for prime `p ≥ 251`: every `S ⊆ ZMod p \ {0}` of size
`#S ≥ (p + 1) / 2` represents every element `c : ZMod p` as a subset sum. -/
private theorem exists_subset_sum_zmod {p : ℕ} [Fact p.Prime] (hp : 251 ≤ p)
    (S : Finset (ZMod p)) (h0 : (0 : ZMod p) ∉ S) (hcard : (p + 1) / 2 ≤ S.card)
    (c : ZMod p) : ∃ B ⊆ S, ∑ a ∈ B, a = c := by
  classical
  by_contra hno
  have horth := subset_sum_zmod_orth_eq S c hno
  have heq_neg : (2 : ℂ) ^ S.card =
      -(∑ t ∈ univ.erase (0 : ZMod p),
        Matrix.zmodChar p (-(t * c)) * ∏ a ∈ S, ((1 : ℂ) + Matrix.zmodChar p (t * a))) := by
    linear_combination -horth
  have hcard_erase : (univ.erase (0 : ZMod p)).card = p - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  have hne_erase : (univ.erase (0 : ZMod p)).Nonempty := by
    rw [← card_pos, hcard_erase]
    omega
  have hlt_sum :
      ‖∑ t ∈ univ.erase (0 : ZMod p),
        Matrix.zmodChar p (-(t * c)) * ∏ a ∈ S, ((1 : ℂ) + Matrix.zmodChar p (t * a))‖ <
      (2 : ℝ) ^ S.card := by
    calc ‖∑ t ∈ univ.erase (0 : ZMod p),
          Matrix.zmodChar p (-(t * c)) * ∏ a ∈ S, ((1 : ℂ) + Matrix.zmodChar p (t * a))‖
        ≤ ∑ t ∈ univ.erase (0 : ZMod p),
            ‖Matrix.zmodChar p (-(t * c)) * ∏ a ∈ S, ((1 : ℂ) + Matrix.zmodChar p (t * a))‖ :=
          norm_sum_le ..
      _ < ∑ _t ∈ univ.erase (0 : ZMod p), ((2 : ℝ) ^ S.card / ((p - 1 : ℕ) : ℝ)) :=
          sum_lt_sum_of_nonempty hne_erase fun t ht =>
            subset_sum_zmod_char_term_lt hp S h0 hcard c t (ne_of_mem_erase ht)
      _ = ((p - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ S.card / ((p - 1 : ℕ) : ℝ)) := by
          rw [sum_const, hcard_erase, nsmul_eq_mul]
      _ = (2 : ℝ) ^ S.card := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))
  have h1 := congrArg norm heq_neg
  simp only [norm_pow, Complex.norm_ofNat, norm_neg] at h1
  linarith

private theorem savickyZakPointer_eq_of_zmod_sum {p : ℕ} [Fact p.Prime]
    (x : Fin (p - 1) → Bool) (j : Fin (p - 1))
    (hsum : (∑ i : Fin (p - 1), if x i then ((i.val + 1 : ℕ) : ZMod p) else 0) =
      ((j.val + 1 : ℕ) : ZMod p)) :
    savickyZakPointer p x = x j := by
  have hcast : (((∑ i : Fin (p - 1), if x i then i.val + 1 else 0 : ℕ) : ZMod p)) =
      ((j.val + 1 : ℕ) : ZMod p) := by
    simpa [Nat.cast_sum] using hsum
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt (by have := j.isLt; omega : j.val + 1 < p)] at hval
  have hs_bounds : 1 ≤ j.val + 1 ∧ j.val + 1 < p := ⟨by omega, by have := j.isLt; omega⟩
  unfold savickyZakPointer
  dsimp only
  split_ifs with hb
  · congr 1
    ext
    dsimp only
    rw [hval]
    omega
  · exfalso; exact hb (hval ▸ hs_bounds)

private theorem sum_filter_map_zmod_eq {α β : Type*} [AddCommMonoid β] [DecidableEq β]
    (φ : α ↪ β) (W : Finset α) {B : Finset β} (hBW : B ⊆ W.map φ) :
    (∑ j ∈ W, if φ j ∈ B then φ j else 0) = ∑ a ∈ B, a := by
  classical
  have hmap : (W.filter fun j => φ j ∈ B).map φ = B := by
    ext a
    simp only [mem_map, mem_filter]
    constructor
    · rintro ⟨j, ⟨_, hjB⟩, rfl⟩
      exact hjB
    · intro haB
      obtain ⟨j, hjW, rfl⟩ := mem_map.mp (hBW haB)
      exact ⟨j, ⟨hjW, haB⟩, rfl⟩
  rw [← sum_filter, ← sum_map _ φ (fun a => a), hmap]

private theorem sum_ite_compl_zmod_eq {p : ℕ} (φ : Fin (p - 1) ↪ ZMod p)
    (hφ_apply : ∀ i, φ i = ((i.val + 1 : ℕ) : ZMod p))
    (U : Finset (Fin (p - 1))) (β γ : Fin (p - 1) → Bool) :
    (∑ i : Fin (p - 1),
      if (if i ∈ U then β i else γ i) then ((i.val + 1 : ℕ) : ZMod p) else 0) =
      (∑ i ∈ U, if β i then φ i else 0) + (∑ i ∈ Uᶜ, if γ i then φ i else 0) := by
  rw [← sum_add_sum_compl U]
  congr 1
  · exact sum_congr rfl fun i hi => by simp [hi, hφ_apply]
  · exact sum_congr rfl fun i hi => by simp [mem_compl.mp hi, hφ_apply]

private theorem savickyZakPointer_mixed_of_ne_sum {p : ℕ} [Fact p.Prime] (hp : 251 ≤ p)
    (φ : Fin (p - 1) ↪ ZMod p) (hφ_apply : ∀ i, φ i = ((i.val + 1 : ℕ) : ZMod p))
    (hφ_ne_zero : ∀ i, φ i ≠ 0) {U : Finset (Fin (p - 1))} (hUc_card : (p + 5) / 2 ≤ Uᶜ.card)
    {β₁ β₂ : Fin (p - 1) → Bool}
    (hs : (∑ i ∈ U, if β₁ i then φ i else 0) ≠ ∑ i ∈ U, if β₂ i then φ i else 0) :
    ∃ γ : Fin (p - 1) → Bool,
      savickyZakPointer p (fun i => if i ∈ U then β₁ i else γ i) ≠
        savickyZakPointer p (fun i => if i ∈ U then β₂ i else γ i) := by
  classical
  let s₁ : ZMod p := ∑ i ∈ U, if β₁ i then φ i else 0
  let s₂ : ZMod p := ∑ i ∈ U, if β₂ i then φ i else 0
  let Δ : ZMod p := s₂ - s₁
  have hΔ : Δ ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  let A : Finset (ZMod p) := Uᶜ.map φ
  let shiftΔ : ZMod p ↪ ZMod p := ⟨fun x => x + Δ, add_left_injective Δ⟩
  let A' : Finset (ZMod p) := A.map shiftΔ
  have hinter_pos : 0 < (A ∩ A').card := by
    have hcard_u : (A ∪ A').card ≤ p := by
      simpa [ZMod.card] using card_le_univ (A ∪ A')
    have hsum_c := card_union_add_card_inter A A'
    have hA_c : A.card = Uᶜ.card := card_map φ
    have hA'_c : A'.card = A.card := card_map shiftΔ
    omega
  obtain ⟨y, hy⟩ := card_pos.mp hinter_pos
  obtain ⟨hyA, hyA'⟩ := mem_inter.mp hy
  obtain ⟨j₂, hj₂Uc, rfl⟩ := mem_map.mp hyA
  obtain ⟨x₁, hx₁A, hx₁_eq⟩ := mem_map.mp hyA'
  obtain ⟨j₁, hj₁Uc, rfl⟩ := mem_map.mp hx₁A
  have hφ_delta : φ j₁ + Δ = φ j₂ := hx₁_eq
  have hj₁_ne_j₂ : j₁ ≠ j₂ := fun h => by
    subst h
    exact hΔ (by linear_combination hφ_delta)
  let W : Finset (Fin (p - 1)) := (Uᶜ.erase j₁).erase j₂
  have hW_card : (p + 1) / 2 ≤ W.card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hj₁_ne_j₂.symm, hj₂Uc⟩), card_erase_of_mem hj₁Uc]
    omega
  let S : Finset (ZMod p) := W.map φ
  have h0S : (0 : ZMod p) ∉ S := fun h => by
    obtain ⟨j, _, hj⟩ := mem_map.mp h
    exact hφ_ne_zero j hj
  obtain ⟨B, hBS, hBsum⟩ := exists_subset_sum_zmod hp S h0S (by rw [card_map]; exact hW_card) (-s₁)
  let γ : Fin (p - 1) → Bool := fun j =>
    if j = j₁ then true else if j = j₂ then false else decide (φ j ∈ B)
  have hW_sum : (∑ j ∈ W, if γ j then φ j else 0) = -s₁ := by
    rw [← hBsum, ← sum_filter_map_zmod_eq φ W hBS]
    refine sum_congr rfl fun j hjW => ?_
    have hj2 : j ≠ j₂ := ne_of_mem_erase hjW
    have hj1 : j ≠ j₁ := ne_of_mem_erase (mem_of_mem_erase hjW)
    simp [γ, hj1, hj2]
  have hUc_decomp : Uᶜ = insert j₁ (insert j₂ W) := by
    ext j
    simp only [W, mem_insert, mem_erase]
    constructor
    · intro hj
      by_cases h1 : j = j₁
      · exact Or.inl h1
      · by_cases h2 : j = j₂
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨h2, h1, hj⟩)
    · rintro (rfl | rfl | ⟨_, _, hj⟩)
      · exact hj₁Uc
      · exact hj₂Uc
      · exact hj
  have hγ_Uc : (∑ j ∈ Uᶜ, if γ j then φ j else 0) = φ j₁ - s₁ := by
    rw [hUc_decomp, sum_insert (by simp [W, hj₁_ne_j₂]), sum_insert (by simp [W]), hW_sum]
    simp [γ, hj₁_ne_j₂.symm, sub_eq_add_neg]
  refine ⟨γ, ?_⟩
  let z₁ : Fin (p - 1) → Bool := fun i => if i ∈ U then β₁ i else γ i
  let z₂ : Fin (p - 1) → Bool := fun i => if i ∈ U then β₂ i else γ i
  have he₁ : savickyZakPointer p z₁ = true := by
    rw [savickyZakPointer_eq_of_zmod_sum z₁ j₁ (by
      rw [← hφ_apply, sum_ite_compl_zmod_eq φ hφ_apply U β₁ γ, hγ_Uc]
      change s₁ + (φ j₁ - s₁) = φ j₁
      ring)]
    simp [z₁, mem_compl.mp hj₁Uc, γ]
  have he₂ : savickyZakPointer p z₂ = false := by
    rw [savickyZakPointer_eq_of_zmod_sum z₂ j₂ (by
      rw [← hφ_apply, sum_ite_compl_zmod_eq φ hφ_apply U β₂ γ, hγ_Uc, ← hφ_delta]
      change s₂ + (φ j₁ - s₁) = φ j₁ + (s₂ - s₁)
      ring)]
    simp [z₂, mem_compl.mp hj₂Uc, γ, hj₁_ne_j₂.symm]
  rw [he₁, he₂]
  decide

private theorem isSubfuncMixed_savickyZakPointer {p : ℕ} [Fact p.Prime] (hp : 251 ≤ p) :
    IsSubfuncMixed ((p - 7) / 2) (savickyZakPointer p) := by
  classical
  let φ : Fin (p - 1) ↪ ZMod p :=
    { toFun := fun i => ((i.val + 1 : ℕ) : ZMod p)
      inj' := fun i₁ i₂ h => by
        have hv := congrArg ZMod.val h
        have h1 : i₁.val + 1 < p := by
          have := i₁.isLt
          omega
        have h2 : i₂.val + 1 < p := by
          have := i₂.isLt
          omega
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv
        exact Fin.ext (by omega) }
  have hφ_apply : ∀ i : Fin (p - 1), φ i = ((i.val + 1 : ℕ) : ZMod p) := fun _ => rfl
  have hφ_ne_zero : ∀ i : Fin (p - 1), φ i ≠ 0 := fun i h0 => by
    rw [hφ_apply] at h0
    have hv := congrArg ZMod.val h0
    have hi : i.val + 1 < p := by
      have := i.isLt
      omega
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hi] at hv
    omega
  intro U hU β₁ β₂ ⟨i₀, hi₀U, hβ_ne⟩ _
  have hUc_card : (p + 5) / 2 ≤ (Uᶜ : Finset (Fin (p - 1))).card := by
    rw [card_compl, Fintype.card_fin]
    omega
  let s₁ : ZMod p := ∑ i ∈ U, if β₁ i then φ i else 0
  let s₂ : ZMod p := ∑ i ∈ U, if β₂ i then φ i else 0
  by_cases hs : s₁ = s₂
  · let S := Uᶜ.map φ
    have h0S : (0 : ZMod p) ∉ S := fun h => by
      obtain ⟨j, _, hj⟩ := mem_map.mp h
      exact hφ_ne_zero j hj
    have hScard : (p + 1) / 2 ≤ S.card := by
      rw [card_map]
      omega
    obtain ⟨B, hBS, hBsum⟩ := exists_subset_sum_zmod hp S h0S hScard (φ i₀ - s₁)
    let γ : Fin (p - 1) → Bool := fun j => decide (φ j ∈ B)
    have hγ_sum : (∑ j ∈ Uᶜ, if γ j then φ j else 0) = φ i₀ - s₁ := by
      rw [← hBsum, ← sum_filter_map_zmod_eq φ Uᶜ hBS]
      exact sum_congr rfl fun j _ => by simp [γ]
    refine ⟨γ, ?_⟩
    have he₁ : savickyZakPointer p (fun i => if i ∈ U then β₁ i else γ i) = β₁ i₀ := by
      rw [savickyZakPointer_eq_of_zmod_sum _ i₀ (by
        rw [← hφ_apply, sum_ite_compl_zmod_eq φ hφ_apply U β₁ γ, hγ_sum]
        exact add_sub_cancel s₁ _)]
      simp [hi₀U]
    have he₂ : savickyZakPointer p (fun i => if i ∈ U then β₂ i else γ i) = β₂ i₀ := by
      rw [savickyZakPointer_eq_of_zmod_sum _ i₀ (by
        rw [← hφ_apply, sum_ite_compl_zmod_eq φ hφ_apply U β₂ γ, hγ_sum]
        change s₂ + (φ i₀ - s₁) = φ i₀
        rw [← hs]
        exact add_sub_cancel s₁ _)]
      simp [hi₀U]
    rw [he₁, he₂]
    exact hβ_ne
  · exact savickyZakPointer_mixed_of_ne_sum hp φ hφ_apply hφ_ne_zero hUc_card hs

end SavickyZakHelpers

/-- **Savický–Žák semantic read-once vs. time-`(m + 1)` semantic read-`2` exponential cliff** for
general non-oblivious Boolean branching programs (Savický and Žák 2000;
[Jukna, Chapter 16][Jukna2012]): for every prime `p ≥ 251`, `savickyZakPointer p` on `m = p - 1`
bits is computed in time `p` by a semantic read-`2` deterministic branching program of exact size
`p * (p - 1) + 2`, whereas every semantic read-once (`IsSemanticReadK 1`) deterministic branching
program computing `savickyZakPointer p` has size at least `2 ^ ((p - 7) / 4) + 2`. -/
theorem savickyZakPointer_semanticReadOne_separation {p : ℕ} [Fact p.Prime] (hp : 251 ≤ p) :
    (∃ Q : BranchingProgram (Fin (p - 1)) Bool,
      (∀ x, Q.eval x = savickyZakPointer p x) ∧ Q.RunsInTime p ∧ Q.IsSemanticReadK 2 ∧
      Q.size = p * (p - 1) + 2) ∧
    (∀ P : BranchingProgram (Fin (p - 1)) Bool,
      P.IsSemanticReadK 1 → (∀ x, P.eval x = savickyZakPointer p x) →
      2 ^ ((p - 7) / 4) + 2 ≤ P.size) := by
  refine ⟨savickyZak_upper_bound (by omega), fun P hsem hcomp => ?_⟩
  have hmix2 := isSubfuncMixed_savickyZakPointer hp
  have hmix : IsSubfuncMixed (2 * ((p - 7) / 4)) (savickyZakPointer p) :=
    fun U hU => hmix2 U (hU.trans (by omega))
  simpa [Fintype.card_bool] using card_pow_add_two_le_size_of_isSemanticReadOne
    (α := Bool) (t := (p - 7) / 4) (m := p - 1)
    (by simp) (by omega) (by omega) hmix P hsem hcomp

/-! ### Theorem 3: Jukna's semantic-vs.-syntactic read-once separation via Brégman–Minc -/

/-- Explicit `n × n` out-degree-`1` Hamiltonian path predicate on `Fin (n * n) → Bool` in row-major
indexing `i * n + j`: checks that `2 ≤ n`, row `n - 1` is all `false`, every row `i < n - 1` has a
unique `true` entry `w_i`, and iterating `i ↦ w_i` from `0` stays below `n - 1` for `n - 2` steps
and reaches `n - 1` at step `n - 1`. -/
@[expose] def outDegOneHamMatrix (n : ℕ) (X : Fin (n * n) → Bool) : Bool :=
  if n < 2 then false
  else
    let entry (i j : ℕ) : Bool :=
      if h : i * n + j < n * n then X ⟨i * n + j, h⟩ else false
    let rowUnique (i : ℕ) : Option ℕ :=
      match (List.range n).filter (fun j => entry i j) with
      | [w] => some w
      | _ => none
    let step (acc : Option ℕ) (t : ℕ) : Option ℕ :=
      match acc with
      | none => none
      | some v =>
        match rowUnique v with
        | none => none
        | some w =>
          if t + 1 < n - 1 then (if w = n - 1 then none else some w)
          else (if w = n - 1 then some w else none)
    ((List.range (n - 1)).foldl step (some 0)).isSome &&
      (List.range n).all (fun j => !entry (n - 1) j)

section JuknaUpperBound

private def hamEntry (n : ℕ) (X : Fin (n * n) → Bool) (i j : ℕ) : Bool :=
  if h : i * n + j < n * n then X ⟨i * n + j, h⟩ else false

private def hamRowUnique (n : ℕ) (X : Fin (n * n) → Bool) (i : ℕ) : Option ℕ :=
  match (List.range n).filter (fun j => hamEntry n X i j) with
  | [w] => some w
  | _ => none

private def hamStep (n : ℕ) (X : Fin (n * n) → Bool) (acc : Option ℕ) (t : ℕ) : Option ℕ :=
  match acc with
  | none => none
  | some v =>
    match hamRowUnique n X v with
    | none => none
    | some w =>
      if t + 1 < n - 1 then (if w = n - 1 then none else some w)
      else (if w = n - 1 then some w else none)

private theorem outDegOneHamMatrix_eq_of_two_le {n : ℕ} (hn : 2 ≤ n) (X : Fin (n * n) → Bool) :
    outDegOneHamMatrix n X =
      (((List.range (n - 1)).foldl (hamStep n X) (some 0)).isSome &&
        (List.range n).all (fun j => !hamEntry n X (n - 1) j)) := by
  have hlt : ¬ n < 2 := by omega
  simp only [outDegOneHamMatrix, hlt, ↓reduceIte]
  rfl

private theorem hamRowUnique_eq_some_iff {n : ℕ} (X : Fin (n * n) → Bool) (i w : ℕ) :
    hamRowUnique n X i = some w ↔
      w < n ∧ ∀ j < n, hamEntry n X i j = decide (j = w) := by
  unfold hamRowUnique
  constructor
  · intro h
    cases hf : (List.range n).filter (fun j => hamEntry n X i j) with
    | nil => rw [hf] at h; cases h
    | cons w₀ rest =>
      cases rest with
      | nil =>
        rw [hf] at h
        injection h with hw₀; subst hw₀
        have hmem : w₀ ∈ (List.range n).filter (fun j => hamEntry n X i j) := by simp [hf]
        obtain ⟨hrng, hew⟩ := List.mem_filter.mp hmem
        refine ⟨List.mem_range.mp hrng, fun j hj => ?_⟩
        by_cases hjw : j = w₀
        · subst hjw; simpa using hew
        · simp only [hjw, decide_false, Bool.eq_false_iff]
          intro htrue
          have hj_mem : j ∈ (List.range n).filter (fun j => hamEntry n X i j) :=
            List.mem_filter.mpr ⟨List.mem_range.mpr hj, htrue⟩
          rw [hf, List.mem_singleton] at hj_mem
          exact hjw hj_mem
      | cons _ _ => rw [hf] at h; cases h
  · rintro ⟨hw, hj_eq⟩
    have hsplit : List.range n = List.Ico 0 w ++ (w :: List.Ico (w + 1) n) := by
      rw [← List.Ico.zero_bot n, ← List.Ico.eq_cons hw,
        List.Ico.append_consecutive (Nat.zero_le w) (le_of_lt hw)]
    have hf1 : (List.Ico 0 w).filter (fun j => hamEntry n X i j) = [] := by
      rw [List.filter_eq_nil_iff]
      intro j hj
      have hj_lt : j < w := (List.Ico.mem.mp hj).2
      rw [hj_eq j (lt_trans hj_lt hw)]
      simp [Nat.ne_of_lt hj_lt]
    have hf2 : (List.Ico (w + 1) n).filter (fun j => hamEntry n X i j) = [] := by
      rw [List.filter_eq_nil_iff]
      intro j hj
      have hj_b := List.Ico.mem.mp hj
      rw [hj_eq j hj_b.2]
      simp [Nat.ne_of_gt hj_b.1]
    have hfw : hamEntry n X i w = true := by simpa using hj_eq w hw
    have hfilt : (List.range n).filter (fun j => hamEntry n X i j) = [w] := by
      rw [hsplit, List.filter_append, hf1, List.nil_append, List.filter_cons_of_pos hfw, hf2]
    rw [hfilt]

private inductive JuknaNode (n : ℕ) where
  | scanRow (step : Fin (n - 1)) (cur : Fin (n - 1)) (col : Fin n) (found : Option (Fin n))
  | scanLast (col : Fin n)
  | sinkNode (b : Bool)
  deriving DecidableEq

private def juknaNodeEquiv (n : ℕ) :
    JuknaNode n ≃ ((Fin (n - 1) × Fin (n - 1) × Fin n × Option (Fin n)) ⊕ Fin n) ⊕ Bool where
  toFun
    | .scanRow s c col f => .inl (.inl (s, c, col, f))
    | .scanLast col => .inl (.inr col)
    | .sinkNode b => .inr b
  invFun
    | .inl (.inl (s, c, col, f)) => .scanRow s c col f
    | .inl (.inr col) => .scanLast col
    | .inr b => .sinkNode b
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with (⟨s, c, col, f⟩ | col) | b <;> rfl

private instance (n : ℕ) : Fintype (JuknaNode n) :=
  Fintype.ofEquiv _ (juknaNodeEquiv n).symm

private theorem card_juknaNode_le {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (JuknaNode n) ≤ n ^ 4 + 2 := by
  rw [Fintype.card_congr (juknaNodeEquiv n)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option,
    Fintype.card_bool]
  set m := n - 2
  have hn_eq : n = m + 2 := by omega
  have hn1_eq : n - 1 = m + 1 := by omega
  rw [hn1_eq, hn_eq]
  have hm2 : 0 ≤ m ^ 2 := Nat.zero_le _
  nlinarith [hm2, Nat.zero_le m]

private def juknaRank {n : ℕ} : JuknaNode n → ℕ
  | .sinkNode _ => 0
  | .scanLast col => n - col.val
  | .scanRow step _ col _ => (n - 1 - step.val) * n + (n - col.val)

private def juknaAfterRow {n : ℕ} (hn : 2 ≤ n) (step : Fin (n - 1)) :
    Option (Fin n) → JuknaNode n
  | none => .sinkNode false
  | some w =>
    if hstep : step.val + 1 < n - 1 then
      if hw : w.val < n - 1 then .scanRow ⟨step.val + 1, hstep⟩ ⟨w.val, hw⟩ ⟨0, by omega⟩ none
      else .sinkNode false
    else
      if w.val = n - 1 then .scanLast ⟨0, by omega⟩
      else .sinkNode false

private theorem juknaRank_afterRow_lt {n : ℕ} (hn : 2 ≤ n) (step : Fin (n - 1))
    (found' : Option (Fin n)) :
    juknaRank (juknaAfterRow hn step found') < (n - 1 - step.val) * n + 1 := by
  have hs_lt : step.val < n - 1 := step.isLt
  cases found' with
  | none => simp [juknaAfterRow, juknaRank]
  | some w =>
    dsimp only [juknaAfterRow]
    split_ifs with hstep hw hwn
    · simp only [juknaRank]
      have hsub : n - 1 - (step.val + 1) + 1 = n - 1 - step.val := by omega
      have hmul : (n - 1 - (step.val + 1)) * n + n = (n - 1 - step.val) * n := by
        rw [← hsub, Nat.succ_mul]
      omega
    · simp [juknaRank]
    · simp only [juknaRank]
      have hs1 : n - 1 - step.val = 1 := by omega
      rw [hs1, Nat.one_mul]
      omega
    · simp [juknaRank]

private def juknaCell {n : ℕ} (r c : ℕ) (hr : r < n) (hc : c < n) : Fin (n * n) :=
  ⟨r * n + c, by
    calc r * n + c < r * n + n := Nat.add_lt_add_left hc _
      _ = (r + 1) * n := (Nat.succ_mul r n).symm
      _ ≤ n * n := Nat.mul_le_mul_right n hr⟩

@[simp] private theorem juknaCell_div_n {n r c : ℕ} (hr : r < n) (hc : c < n) :
    (juknaCell r c hr hc).val / n = r := by
  have hn : 0 < n := Nat.zero_lt_of_lt hc
  simp only [juknaCell]
  rw [mul_comm r n, Nat.mul_add_div hn, Nat.div_eq_of_lt hc, add_zero]

@[simp] private theorem juknaCell_mod_n {n r c : ℕ} (hr : r < n) (hc : c < n) :
    (juknaCell r c hr hc).val % n = c := by
  simp only [juknaCell]
  rw [mul_comm r n, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]

private def juknaGraph (n : ℕ) (hn : 2 ≤ n) :
    BranchingProgram.Graph (Fin (n * n)) Bool (JuknaNode n) where
  start := .scanRow ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ none
  node
    | .sinkNode b => .sink b
    | .scanLast col =>
        .branch (juknaCell (n - 1) col.val (by omega) col.isLt) fun b =>
          if b then .sinkNode false
          else if hcol : col.val + 1 < n then .scanLast ⟨col.val + 1, hcol⟩
          else .sinkNode true
    | .scanRow step cur col found =>
        .branch (juknaCell cur.val col.val (lt_trans cur.isLt (by omega)) col.isLt) fun b =>
          if b then
            match found with
            | some _ => .sinkNode false
            | none =>
              if hcol : col.val + 1 < n then
                .scanRow step cur ⟨col.val + 1, hcol⟩ (some col)
              else juknaAfterRow hn step (some col)
          else
            if hcol : col.val + 1 < n then
              .scanRow step cur ⟨col.val + 1, hcol⟩ found
            else juknaAfterRow hn step found
  rank := juknaRank
  rank_lt v i next b h := by
    cases v with
    | sinkNode _ => cases h
    | scanLast col =>
      have hc_lt : col.val < n := col.isLt
      injection h with _ hnext; subst hnext
      dsimp only
      split_ifs with hb hcol <;> simp only [juknaRank] <;> omega
    | scanRow step cur col found =>
      have hc_lt : col.val < n := col.isLt
      have hs_lt : step.val < n - 1 := step.isLt
      injection h with _ hnext; subst hnext
      dsimp only
      by_cases hb : b
      · simp only [hb, ↓reduceIte]
        cases found with
        | some _ => simp only [juknaRank]; omega
        | none =>
          split_ifs with hcol
          · simp only [juknaRank]; omega
          · have hc_end : n - col.val = 1 := by omega
            simpa only [juknaRank, hc_end] using juknaRank_afterRow_lt hn step (some col)
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        split_ifs with hcol
        · simp only [juknaRank]; omega
        · have hc_end : n - col.val = 1 := by omega
          simpa only [juknaRank, hc_end] using juknaRank_afterRow_lt hn step found

private def rowCellList {n : ℕ} (r c : ℕ) (hr : r < n) : List (Fin (n * n)) :=
  (List.Ico c n).attach.map fun ⟨j, hj⟩ => juknaCell r j hr (List.Ico.mem.mp hj).2

private theorem rowCellList_cons {n : ℕ} (r c : ℕ) (hr : r < n) (hc : c < n) :
    rowCellList r c hr = juknaCell r c hr hc :: rowCellList r (c + 1) hr := by
  unfold rowCellList
  apply List.ext_getElem
  · simp; omega
  · intro k hk1 hk2
    ext
    cases k with
    | zero => simp [juknaCell, List.Ico]
    | succ k =>
      simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_attach, List.Ico,
        List.getElem_range', juknaCell]
      omega

private theorem rowCellList_eq_nil_of_ge {n : ℕ} (r c : ℕ) (hr : r < n) (hc : n ≤ c) :
    rowCellList r c hr = [] := by
  have hempty : List.Ico c n = [] := List.Ico.eq_empty_iff.mpr hc
  unfold rowCellList
  simp [hempty]

private theorem hamStep_foldl_none {n : ℕ} (X : Fin (n * n) → Bool) (l : List ℕ) :
    l.foldl (hamStep n X) none = none := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem juknaGraph_scanLast_spec {n : ℕ} (hn : 2 ≤ n) :
    ∀ (rem : ℕ) (col : Fin n) (X : Fin (n * n) → Bool),
      n - col.val = rem →
      (juknaGraph n hn).evalNode X (.scanLast col) =
        (List.Ico col.val n).all (fun j => !hamEntry n X (n - 1) j) ∧
      ((juknaGraph n hn).evalNode X (.scanLast col) = true →
        graphQueries (juknaGraph n hn) X (.scanLast col) =
          rowCellList (n - 1) col.val (by omega))
  | 0, col, _, hrem => absurd col.isLt (by omega)
  | rem + 1, col, X, hrem => by
      let G := juknaGraph n hn
      have hc_lt : col.val < n := col.isLt
      let cell := juknaCell (n - 1) col.val (by omega) hc_lt
      have hentry : X cell = hamEntry n X (n - 1) col.val := by
        have hlt_cell : (n - 1) * n + col.val < n * n := cell.isLt
        simp only [cell, juknaCell, hamEntry, hlt_cell, ↓reduceDIte]
      have hnode : G.node (.scanLast col) = .branch cell (fun b =>
          if b then .sinkNode false
          else if hcol : col.val + 1 < n then .scanLast ⟨col.val + 1, hcol⟩
          else .sinkNode true) := rfl
      rw [List.Ico.eq_cons hc_lt, List.all_cons]
      cases hx : X cell
      · simp only [← hentry, hx, Bool.not_false, Bool.true_and]
        by_cases hcol : col.val + 1 < n
        · obtain ⟨he_ih, hq_ih⟩ := juknaGraph_scanLast_spec hn rem ⟨col.val + 1, hcol⟩ X
            (by dsimp only; omega)
          refine ⟨?_, fun htrue => ?_⟩
          · rw [BranchingProgram.Graph.evalNode_branch X hnode]
            simpa only [hx, Bool.false_eq_true, ↓reduceIte, hcol, ↓reduceDIte] using he_ih
          · rw [BranchingProgram.Graph.evalNode_branch X hnode] at htrue
            simp only [hx, Bool.false_eq_true, ↓reduceIte, hcol, ↓reduceDIte] at htrue
            rw [graphQueries_branch G X hnode]
            simp only [hx, Bool.false_eq_true, ↓reduceIte, hcol, ↓reduceDIte]
            rw [hq_ih htrue, rowCellList_cons (n - 1) col.val (by omega) hc_lt]
        · have hc_end : n ≤ col.val + 1 := by omega
          have hico_nil : List.Ico (col.val + 1) n = [] := List.Ico.eq_empty_iff.mpr hc_end
          refine ⟨?_, fun _ => ?_⟩
          · rw [BranchingProgram.Graph.evalNode_branch X hnode]
            simp only [hx, Bool.false_eq_true, ↓reduceIte, hcol, ↓reduceDIte, hico_nil,
              List.all_nil]
            exact BranchingProgram.Graph.evalNode_sink X rfl
          · rw [graphQueries_branch G X hnode]
            simp only [hx, Bool.false_eq_true, ↓reduceIte, hcol, ↓reduceDIte]
            rw [graphQueries_sink G X rfl, rowCellList_cons (n - 1) col.val (by omega) hc_lt,
              rowCellList_eq_nil_of_ge _ _ _ hc_end]
      · simp only [← hentry, hx, Bool.not_true, Bool.false_and]
        have hev : G.evalNode X (.scanLast col) = false := by
          rw [BranchingProgram.Graph.evalNode_branch X hnode]
          simp only [hx, ↓reduceIte]
          exact BranchingProgram.Graph.evalNode_sink X rfl
        exact ⟨hev, fun h => absurd (hev.symm.trans h) (by decide)⟩

private theorem hamEntry_juknaCell {n : ℕ} (X : Fin (n * n) → Bool)
    {i j : ℕ} (hi : i < n) (hj : j < n) :
    hamEntry n X i j = X (juknaCell i j hi hj) := by
  have hlt : i * n + j < n * n := (juknaCell i j hi hj).isLt
  simp only [hamEntry, juknaCell, hlt, ↓reduceDIte]

private theorem juknaGraph_scanRow_step_congr {n : ℕ} (hn : 2 ≤ n)
    {X : Fin (n * n) → Bool} {u target v : JuknaNode n} {cur col : ℕ}
    (hcur : cur < n) (hcol : col < n) {next : Bool → JuknaNode n}
    (hnode : (juknaGraph n hn).node u = .branch (juknaCell cur col hcur hcol) next)
    (hnext : next (X (juknaCell cur col hcur hcol)) = v)
    (hev : (juknaGraph n hn).evalNode X v = (juknaGraph n hn).evalNode X target)
    (hq : graphQueries (juknaGraph n hn) X v =
      rowCellList cur (col + 1) hcur ++ graphQueries (juknaGraph n hn) X target) :
    (juknaGraph n hn).evalNode X u = (juknaGraph n hn).evalNode X target ∧
    graphQueries (juknaGraph n hn) X u =
      rowCellList cur col hcur ++ graphQueries (juknaGraph n hn) X target := by
  refine ⟨?_, ?_⟩
  · rw [BranchingProgram.Graph.evalNode_branch X hnode, hnext, hev]
  · rw [graphQueries_branch (juknaGraph n hn) X hnode, hnext, hq,
      rowCellList_cons cur col hcur hcol, List.cons_append]

private theorem juknaGraph_scanRow_cons_queries {n : ℕ} (hn : 2 ≤ n)
    {X : Fin (n * n) → Bool} {u v target : JuknaNode n} {cur col : ℕ}
    (hcur : cur < n) (hcol : col < n)
    (hev_s : (juknaGraph n hn).evalNode X u = (juknaGraph n hn).evalNode X v)
    (hq_s : graphQueries (juknaGraph n hn) X u =
      juknaCell cur col hcur hcol :: graphQueries (juknaGraph n hn) X v)
    (hev_ih : (juknaGraph n hn).evalNode X v = (juknaGraph n hn).evalNode X target)
    (hq_ih : graphQueries (juknaGraph n hn) X v =
      rowCellList cur (col + 1) hcur ++ graphQueries (juknaGraph n hn) X target) :
    (juknaGraph n hn).evalNode X u = (juknaGraph n hn).evalNode X target ∧
    graphQueries (juknaGraph n hn) X u =
      rowCellList cur col hcur ++ graphQueries (juknaGraph n hn) X target :=
  ⟨hev_s.trans hev_ih, by rw [hq_s, hq_ih, rowCellList_cons cur col hcur hcol, List.cons_append]⟩

private theorem juknaGraph_scanRow_neg_step {n : ℕ} (hn : 2 ≤ n)
    (step cur : Fin (n - 1)) (col : Fin n) (found : Option (Fin n)) (X : Fin (n * n) → Bool)
    (hx : X (juknaCell cur.val col.val (lt_trans cur.isLt (by omega)) col.isLt) = false) :
    let nextNode := if hcol : col.val + 1 < n then .scanRow step cur ⟨col.val + 1, hcol⟩ found
      else juknaAfterRow hn step found
    (List.Ico col.val n).filter (fun j => hamEntry n X cur.val j) =
      (List.Ico (col.val + 1) n).filter (fun j => hamEntry n X cur.val j) ∧
    (juknaGraph n hn).evalNode X (.scanRow step cur col found) =
      (juknaGraph n hn).evalNode X nextNode ∧
    graphQueries (juknaGraph n hn) X (.scanRow step cur col found) =
      juknaCell cur.val col.val (lt_trans cur.isLt (by omega)) col.isLt ::
        graphQueries (juknaGraph n hn) X nextNode := by
  have hcur_n : cur.val < n := lt_trans cur.isLt (by omega)
  have hfilt : (List.Ico col.val n).filter (fun j => hamEntry n X cur.val j) =
      (List.Ico (col.val + 1) n).filter (fun j => hamEntry n X cur.val j) := by
    rw [List.Ico.eq_cons col.isLt,
      List.filter_cons_of_neg (by rw [hamEntry_juknaCell X hcur_n col.isLt, hx]; decide)]
  refine ⟨hfilt, ?_⟩
  cases found with
  | none =>
    have hnode : (juknaGraph n hn).node (.scanRow step cur col none) =
        .branch (juknaCell cur.val col.val hcur_n col.isLt) (fun b =>
          if b then
            if h : col.val + 1 < n then .scanRow step cur ⟨col.val + 1, h⟩ (some col)
            else juknaAfterRow hn step (some col)
          else
            if h : col.val + 1 < n then .scanRow step cur ⟨col.val + 1, h⟩ none
            else juknaAfterRow hn step none) := rfl
    rw [BranchingProgram.Graph.evalNode_branch X hnode,
      graphQueries_branch (juknaGraph n hn) X hnode]
    simp [hx]
  | some w₀ =>
    have hnode : (juknaGraph n hn).node (.scanRow step cur col (some w₀)) =
        .branch (juknaCell cur.val col.val hcur_n col.isLt) (fun b =>
          if b then .sinkNode false
          else if h : col.val + 1 < n then .scanRow step cur ⟨col.val + 1, h⟩ (some w₀)
          else juknaAfterRow hn step (some w₀)) := rfl
    rw [BranchingProgram.Graph.evalNode_branch X hnode,
      graphQueries_branch (juknaGraph n hn) X hnode]
    simp [hx]

private theorem juknaGraph_scanRow_some_spec {n : ℕ} (hn : 2 ≤ n) :
    ∀ (rem : ℕ) (step cur : Fin (n - 1)) (col w₀ : Fin n) (X : Fin (n * n) → Bool),
      n - col.val = rem →
      let trues := (List.Ico col.val n).filter (fun j => hamEntry n X cur.val j)
      (trues = [] →
        (juknaGraph n hn).evalNode X (.scanRow step cur col (some w₀)) =
          (juknaGraph n hn).evalNode X (juknaAfterRow hn step (some w₀)) ∧
        graphQueries (juknaGraph n hn) X (.scanRow step cur col (some w₀)) =
          rowCellList cur.val col.val (lt_trans cur.isLt (by omega)) ++
            graphQueries (juknaGraph n hn) X (juknaAfterRow hn step (some w₀))) ∧
      (trues ≠ [] → (juknaGraph n hn).evalNode X (.scanRow step cur col (some w₀)) = false)
  | 0, _, _, col, _, _, hrem => absurd col.isLt (by omega)
  | rem + 1, step, cur, col, w₀, X, hrem => by
      have hcur_n : cur.val < n := lt_trans cur.isLt (by omega)
      dsimp only
      cases hx : X (juknaCell cur.val col.val hcur_n col.isLt)
      · obtain ⟨hfilt, hev_s, hq_s⟩ := juknaGraph_scanRow_neg_step hn step cur col (some w₀) X hx
        rw [hfilt]
        by_cases hcol : col.val + 1 < n
        · simp only [hcol, ↓reduceDIte] at hev_s hq_s
          obtain ⟨h1, h2⟩ := juknaGraph_scanRow_some_spec hn rem step cur ⟨col.val + 1, hcol⟩ w₀ X
            (by dsimp only; omega)
          dsimp only at h1 h2
          exact ⟨fun hnil =>
            juknaGraph_scanRow_cons_queries hn hcur_n col.isLt hev_s hq_s (h1 hnil).1 (h1 hnil).2,
            fun hne => hev_s.trans (h2 hne)⟩
        · simp only [hcol, ↓reduceDIte] at hev_s hq_s
          have hc_end : n ≤ col.val + 1 := by omega
          rw [List.Ico.eq_empty_iff.mpr hc_end, List.filter_nil]
          refine ⟨fun _ => juknaGraph_scanRow_cons_queries hn hcur_n col.isLt hev_s hq_s rfl ?_,
            fun hne => absurd rfl hne⟩
          rw [rowCellList_eq_nil_of_ge _ _ _ hc_end, List.nil_append]
      · rw [List.Ico.eq_cons col.isLt,
          List.filter_cons_of_pos ((hamEntry_juknaCell X hcur_n col.isLt).trans hx)]
        refine ⟨fun hnil => False.elim (by cases hnil), fun _ => ?_⟩
        have hnode : (juknaGraph n hn).node (.scanRow step cur col (some w₀)) =
            .branch (juknaCell cur.val col.val hcur_n col.isLt) (fun b =>
              if b then .sinkNode false
              else if h : col.val + 1 < n then .scanRow step cur ⟨col.val + 1, h⟩ (some w₀)
              else juknaAfterRow hn step (some w₀)) := rfl
        rw [BranchingProgram.Graph.evalNode_branch X hnode]
        simp only [hx, ↓reduceIte]
        exact BranchingProgram.Graph.evalNode_sink X rfl

private theorem juknaGraph_scanRow_none_spec {n : ℕ} (hn : 2 ≤ n) :
    ∀ (rem : ℕ) (step cur : Fin (n - 1)) (col : Fin n) (X : Fin (n * n) → Bool),
      n - col.val = rem →
      let trues := (List.Ico col.val n).filter (fun j => hamEntry n X cur.val j)
      (∀ w : ℕ, (hw : w < n) → trues = [w] →
        (juknaGraph n hn).evalNode X (.scanRow step cur col none) =
          (juknaGraph n hn).evalNode X (juknaAfterRow hn step (some ⟨w, hw⟩)) ∧
        graphQueries (juknaGraph n hn) X (.scanRow step cur col none) =
          rowCellList cur.val col.val (lt_trans cur.isLt (by omega)) ++
            graphQueries (juknaGraph n hn) X (juknaAfterRow hn step (some ⟨w, hw⟩))) ∧
      ((∀ w, trues ≠ [w]) → (juknaGraph n hn).evalNode X (.scanRow step cur col none) = false)
  | 0, _, _, col, _, hrem => absurd col.isLt (by omega)
  | rem + 1, step, cur, col, X, hrem => by
      have hcur_n : cur.val < n := lt_trans cur.isLt (by omega)
      dsimp only
      cases hx : X (juknaCell cur.val col.val hcur_n col.isLt)
      · obtain ⟨hfilt, hev_s, hq_s⟩ := juknaGraph_scanRow_neg_step hn step cur col none X hx
        rw [hfilt]
        by_cases hcol : col.val + 1 < n
        · simp only [hcol, ↓reduceDIte] at hev_s hq_s
          obtain ⟨h1, h2⟩ := juknaGraph_scanRow_none_spec hn rem step cur ⟨col.val + 1, hcol⟩ X
            (by dsimp only; omega)
          dsimp only at h1 h2
          exact ⟨fun w hw hs =>
            juknaGraph_scanRow_cons_queries hn hcur_n col.isLt hev_s hq_s (h1 w hw hs).1
              (h1 w hw hs).2,
            fun hnot => hev_s.trans (h2 hnot)⟩
        · simp only [hcol, ↓reduceDIte] at hev_s
          rw [List.Ico.eq_empty_iff.mpr (by omega), List.filter_nil]
          exact ⟨fun _ _ hsingle => False.elim (by cases hsingle),
            fun _ => hev_s.trans (BranchingProgram.Graph.evalNode_sink X rfl)⟩
      · have hnode : (juknaGraph n hn).node (.scanRow step cur col none) =
            .branch (juknaCell cur.val col.val hcur_n col.isLt) (fun b =>
              if b then
                if h : col.val + 1 < n then .scanRow step cur ⟨col.val + 1, h⟩ (some col)
                else juknaAfterRow hn step (some col)
              else
                if h : col.val + 1 < n then .scanRow step cur ⟨col.val + 1, h⟩ none
                else juknaAfterRow hn step none) := rfl
        rw [List.Ico.eq_cons col.isLt,
          List.filter_cons_of_pos ((hamEntry_juknaCell X hcur_n col.isLt).trans hx)]
        by_cases hcol : col.val + 1 < n
        · obtain ⟨hs1, hs2⟩ := juknaGraph_scanRow_some_spec hn (n - (col.val + 1)) step cur
            ⟨col.val + 1, hcol⟩ col X rfl
          dsimp only at hs1 hs2
          refine ⟨fun w hw hsingle => ?_, fun hnot => ?_⟩
          · injection hsingle with hcw hrest_nil
            rw [show (⟨w, hw⟩ : Fin n) = col from Fin.ext hcw.symm]
            obtain ⟨he_s, hq_s⟩ := hs1 hrest_nil
            exact juknaGraph_scanRow_step_congr hn hcur_n col.isLt hnode
              (by simp [hx, hcol]) he_s hq_s
          · rw [BranchingProgram.Graph.evalNode_branch X hnode]
            simpa only [hx, ↓reduceIte, hcol, ↓reduceDIte] using
              hs2 fun hnil => hnot col.val (congrArg (col.val :: ·) hnil)
        · have hc_end : n ≤ col.val + 1 := by omega
          rw [List.Ico.eq_empty_iff.mpr hc_end, List.filter_nil]
          refine ⟨fun w hw hsingle => ?_, fun hnot => absurd rfl (hnot col.val)⟩
          injection hsingle with hcw _
          rw [show (⟨w, hw⟩ : Fin n) = col from Fin.ext hcw.symm]
          exact juknaGraph_scanRow_step_congr hn hcur_n col.isLt hnode (by simp [hx, hcol]) rfl
            (by rw [rowCellList_eq_nil_of_ge _ _ _ hc_end, List.nil_append])

private theorem juknaGraph_steps_fail {n : ℕ} (hn : 2 ≤ n) (srem : ℕ) (step cur : Fin (n - 1))
    (X : Fin (n * n) → Bool) {w : Fin n}
    (hev_ok : (juknaGraph n hn).evalNode X (.scanRow step cur ⟨0, by omega⟩ none) =
      (juknaGraph n hn).evalNode X (juknaAfterRow hn step (some w)))
    (hstep_val : hamStep n X (some cur.val) step.val = none)
    (hafter : juknaAfterRow hn step (some w) = .sinkNode false) :
    (juknaGraph n hn).evalNode X (.scanRow step cur ⟨0, by omega⟩ none) =
      (((List.Ico (step.val + 1) (n - 1)).foldl (hamStep n X)
        (hamStep n X (some cur.val) step.val)).isSome &&
        (List.range n).all (fun j => !hamEntry n X (n - 1) j)) ∧
    ((juknaGraph n hn).evalNode X (.scanRow step cur ⟨0, by omega⟩ none) = true →
      ∃ (rows : List (Fin n)) (hlen : rows.length = srem + 1 + 1),
        (∀ k : ℕ, (hk : k < srem + 1) → (rows[k]'(by omega)).val < n - 1 ∧
          hamRowUnique n X (rows[k]'(by omega)).val = some (rows[k + 1]'(by omega)).val) ∧
        (rows[0]'(by omega)).val = cur.val ∧
        (rows[srem + 1]'(by omega)).val = n - 1 ∧
        graphQueries (juknaGraph n hn) X (.scanRow step cur ⟨0, by omega⟩ none) =
          rows.flatMap fun r => rowCellList r.val 0 r.isLt) := by
  have hev_f : (juknaGraph n hn).evalNode X (.scanRow step cur ⟨0, by omega⟩ none) = false := by
    rw [hev_ok, hafter]
    exact BranchingProgram.Graph.evalNode_sink X rfl
  rw [hstep_val, hamStep_foldl_none]
  exact ⟨hev_f, fun h => absurd (hev_f.symm.trans h) (by decide)⟩

private theorem juknaGraph_steps_spec {n : ℕ} (hn : 2 ≤ n) :
    ∀ (srem : ℕ) (step cur : Fin (n - 1)) (X : Fin (n * n) → Bool),
      n - 1 - step.val = srem →
      (juknaGraph n hn).evalNode X (.scanRow step cur ⟨0, by omega⟩ none) =
        (((List.Ico step.val (n - 1)).foldl (hamStep n X) (some cur.val)).isSome &&
          (List.range n).all (fun j => !hamEntry n X (n - 1) j)) ∧
      ((juknaGraph n hn).evalNode X (.scanRow step cur ⟨0, by omega⟩ none) = true →
        ∃ (rows : List (Fin n)) (hlen : rows.length = srem + 1),
          (∀ k : ℕ, (hk : k < srem) → (rows[k]'(by omega)).val < n - 1 ∧
            hamRowUnique n X (rows[k]'(by omega)).val = some (rows[k + 1]'(by omega)).val) ∧
          (rows[0]'(by omega)).val = cur.val ∧
          (rows[srem]'(by omega)).val = n - 1 ∧
          graphQueries (juknaGraph n hn) X (.scanRow step cur ⟨0, by omega⟩ none) =
            rows.flatMap fun r => rowCellList r.val 0 r.isLt)
  | 0, step, _, _, hs => absurd step.isLt (by omega)
  | srem + 1, step, cur, X, hsrem => by
      let G := juknaGraph n hn
      have hs_lt : step.val < n - 1 := step.isLt
      have hcur_n : cur.val < n := lt_trans cur.isLt (by omega)
      obtain ⟨hrn_ok, hrn_fail⟩ := juknaGraph_scanRow_none_spec hn n step cur ⟨0, by omega⟩ X
        (by simp)
      dsimp only at hrn_ok hrn_fail
      rw [List.Ico.zero_bot] at hrn_ok hrn_fail
      rw [List.Ico.eq_cons hs_lt, List.foldl_cons]
      cases hru : hamRowUnique n X cur.val with
      | none =>
        have hnot_single : ∀ w, (List.range n).filter (fun j => hamEntry n X cur.val j) ≠ [w] := by
          intro w heq
          unfold hamRowUnique at hru
          rw [heq] at hru
          cases hru
        have hev_f := hrn_fail hnot_single
        have hstep_none : hamStep n X (some cur.val) step.val = none := by simp [hamStep, hru]
        rw [hstep_none, hamStep_foldl_none]
        exact ⟨hev_f, fun h => absurd (hev_f.symm.trans h) (by decide)⟩
      | some w =>
        have hw_lt : w < n := ((hamRowUnique_eq_some_iff X cur.val w).mp hru).1
        have hsingle : (List.range n).filter (fun j => hamEntry n X cur.val j) = [w] := by
          unfold hamRowUnique at hru
          cases hfilt : (List.range n).filter (fun j => hamEntry n X cur.val j) with
          | nil => simp [hfilt] at hru
          | cons a l =>
            cases l with
            | nil =>
              simp only [hfilt, Option.some.injEq] at hru
              rw [hru]
            | cons _ _ => simp [hfilt] at hru
        obtain ⟨hev_ok, hq_ok⟩ := hrn_ok w hw_lt hsingle
        by_cases hstep : step.val + 1 < n - 1
        · by_cases hw1 : w < n - 1
          · have hstep_val : hamStep n X (some cur.val) step.val = some w := by
              simp [hamStep, hru, hstep, show w ≠ n - 1 by omega]
            have hafter : juknaAfterRow hn step (some ⟨w, hw_lt⟩) =
                .scanRow ⟨step.val + 1, hstep⟩ ⟨w, hw1⟩ ⟨0, by omega⟩ none := by
              simp [juknaAfterRow, hstep, hw1]
            obtain ⟨he_ih, hq_ih⟩ := juknaGraph_steps_spec hn srem ⟨step.val + 1, hstep⟩ ⟨w, hw1⟩ X
              (by dsimp only; omega)
            rw [hstep_val]
            refine ⟨hev_ok.trans (hafter ▸ he_ih), fun htrue => ?_⟩
            rw [hev_ok, hafter] at htrue
            obtain ⟨rows', hlen', hrel', h0', hend', hq'⟩ := hq_ih htrue
            refine ⟨⟨cur.val, hcur_n⟩ :: rows', by simp [hlen'], ?_, rfl,
              by simpa only [List.getElem_cons_succ] using hend',
              by rw [hq_ok, hafter, hq', List.flatMap_cons]⟩
            intro k hk
            cases k with
            | zero =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ, h0']
              exact ⟨cur.isLt, hru⟩
            | succ k => simpa only [List.getElem_cons_succ] using hrel' k (by omega)
          · exact juknaGraph_steps_fail hn srem step cur X hev_ok
              (by simp [hamStep, hru, hstep, show w = n - 1 by omega])
              (by simp [juknaAfterRow, hstep, hw1])
        · by_cases hwn : w = n - 1
          · have hs_end : srem = 0 := by omega
            subst hs_end
            have hico_nil : List.Ico (step.val + 1) (n - 1) = [] :=
              List.Ico.eq_empty_iff.mpr (by omega)
            have hstep_val : hamStep n X (some cur.val) step.val = some w := by
              simp [hamStep, hru, hstep, hwn]
            have hafter : juknaAfterRow hn step (some ⟨w, hw_lt⟩) = .scanLast ⟨0, by omega⟩ := by
              simp [juknaAfterRow, hstep, hwn]
            obtain ⟨he_l, hq_l⟩ := juknaGraph_scanLast_spec hn n ⟨0, by omega⟩ X (by simp)
            rw [List.Ico.zero_bot] at he_l
            rw [hstep_val, hico_nil, List.foldl_nil]
            refine ⟨by simpa using hev_ok.trans (hafter ▸ he_l), fun htrue => ?_⟩
            rw [hev_ok, hafter] at htrue
            refine ⟨[⟨cur.val, hcur_n⟩, ⟨n - 1, by omega⟩], rfl, fun k hk => ?_, rfl, rfl, ?_⟩
            · have hk0 : k = 0 := by omega
              subst hk0
              simp only [List.getElem_cons_zero, List.getElem_cons_succ]
              exact ⟨cur.isLt, hwn ▸ hru⟩
            · rw [hq_ok, hafter, hq_l htrue, List.flatMap_cons, List.flatMap_cons,
                List.flatMap_nil, List.append_nil]
          · exact juknaGraph_steps_fail hn srem step cur X hev_ok
              (by simp [hamStep, hru, hstep, hwn]) (by simp [juknaAfterRow, hstep, hwn])

private theorem juknaGraph_rows_flatMap_nodup {n : ℕ} (hn : 2 ≤ n) (X : Fin (n * n) → Bool)
    {rows : List (Fin n)} (hlen : rows.length = n - 1 + 1)
    (hrel : ∀ k : ℕ, (hk : k < n - 1) → (rows[k]'(by omega)).val < n - 1 ∧
      hamRowUnique n X (rows[k]'(by omega)).val = some (rows[k + 1]'(by omega)).val)
    (hend : (rows[n - 1]'(by omega)).val = n - 1) :
    (rows.flatMap fun r => rowCellList r.val 0 r.isLt).Nodup := by
  have hrows_nodup : rows.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    by_contra hne
    wlog hlt : i.val < j.val generalizing i j
    · exact this hij.symm (Ne.symm hne) (by omega)
    have hj_le : j.val ≤ n - 1 := by
      have := j.isLt
      omega
    have hshift : ∀ s : ℕ, (hs : j.val + s ≤ n - 1) →
        (rows[i.val + s]'(by omega)).val = (rows[j.val + s]'(by omega)).val := by
      intro s
      induction s with
      | zero =>
        intro _
        simpa [Fin.ext_iff] using hij
      | succ s ih =>
        intro hs
        have hi_rel := (hrel (i.val + s) (by omega)).2
        have hj_rel := (hrel (j.val + s) (by omega)).2
        rw [ih (by omega)] at hi_rel
        injection (hi_rel.symm.trans hj_rel)
    have hend_eq := hshift (n - 1 - j.val) (by omega)
    have h1 : (rows[j.val + (n - 1 - j.val)]'(by omega)).val = n - 1 := by
      simpa [show j.val + (n - 1 - j.val) = n - 1 by omega] using hend
    have h2 : (rows[i.val + (n - 1 - j.val)]'(by omega)).val < n - 1 :=
      (hrel (i.val + (n - 1 - j.val)) (by omega)).1
    omega
  rw [List.nodup_flatMap]
  refine ⟨fun r _ => ?_, hrows_nodup.pairwise_of_forall_ne fun r₁ _ r₂ _ hr_ne => ?_⟩
  · unfold rowCellList
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    have hval := congrArg Fin.val hab
    simp only [List.getElem_map, List.getElem_attach, List.Ico, List.getElem_range',
      juknaCell, zero_add] at hval
    exact Fin.ext (by omega)
  · dsimp only [Function.onFun]
    rw [List.disjoint_left]
    intro cell hc₁ hc₂
    unfold rowCellList at hc₁ hc₂
    rw [List.mem_map] at hc₁ hc₂
    obtain ⟨⟨j₁, hj₁⟩, _, rfl⟩ := hc₁
    obtain ⟨⟨j₂, hj₂⟩, _, hcell_eq⟩ := hc₂
    have hdiv := congrArg (fun z : Fin (n * n) => z.val / n) hcell_eq
    simp only [juknaCell_div_n] at hdiv
    exact hr_ne (Fin.ext hdiv.symm)

private theorem outDegOneHam_upper_bound {n : ℕ} (hn : 2 ≤ n) :
    ∃ Q : BranchingProgram (Fin (n * n)) Bool,
      Q.IsAcceptSemanticReadK 1 ∧
      Q.RunsInTime (n * n) ∧
      Q.size ≤ n ^ 4 + 2 ∧
      ∀ x, Q.eval x = outDegOneHamMatrix n x := by
  let G := juknaGraph n hn
  obtain ⟨Q, hsize, heval, htime, hqcnt⟩ := exists_bp_of_graph G
  have hrank_start : G.rank G.start = n * n := by
    change (n - 1 - 0) * n + (n - 0) = n * n
    have : (n - 1) * n + n = (n - 1 + 1) * n := (Nat.succ_mul (n - 1) n).symm
    rw [Nat.sub_zero, Nat.sub_zero, this, show n - 1 + 1 = n by omega]
  rw [hrank_start] at htime
  refine ⟨Q, fun X hQ_true idx => ?_, htime, hsize ▸ card_juknaNode_le hn, fun X => ?_⟩
  · rw [hqcnt X idx]
    rw [heval X] at hQ_true
    obtain ⟨_, hq_rows⟩ := juknaGraph_steps_spec hn (n - 1) ⟨0, by omega⟩ ⟨0, by omega⟩ X (by simp)
    obtain ⟨rows, hlen, hrel, _, hend, hq_eq⟩ := hq_rows hQ_true
    exact List.nodup_iff_count_le_one.mp
      (hq_eq ▸ juknaGraph_rows_flatMap_nodup hn X hlen hrel hend) idx
  · rw [heval X, outDegOneHamMatrix_eq_of_two_le hn X]
    obtain ⟨hev, _⟩ := juknaGraph_steps_spec hn (n - 1) ⟨0, by omega⟩ ⟨0, by omega⟩ X (by simp)
    change G.evalNode X (.scanRow ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ none) = _
    simpa only [List.Ico.zero_bot] using hev

end JuknaUpperBound

/-! ### Exact midpoint `(m / 2)`-rectangle cover for syntactic read-once `NBP` -/

section ReadOneExactCover

private def IsCoordRect {m : ℕ} (A : Finset (Fin m)) (R : Set (Fin m → Bool)) : Prop :=
  ∃ predA predB : (Fin m → Bool) → Prop,
    R = {x | predA x ∧ predB x} ∧
    (∀ x y, (∀ i ∈ A, x i = y i) → (predA x ↔ predA y)) ∧
    (∀ x y, (∀ i ∉ A, x i = y i) → (predB x ↔ predB y))

private def edgeVarSet {m s : ℕ} {α : Type*} {P : NBP (Fin m) α s} (e : NBP.Edge P) :
    Finset (Fin m) :=
  match e.label with
  | none => ∅
  | some (i, _) => {i}

private theorem card_edgeVarSet_le {m s : ℕ} {α : Type*} {P : NBP (Fin m) α s}
    (e : NBP.Edge P) : (edgeVarSet e).card ≤ 1 := by
  unfold edgeVarSet
  cases e.label <;> simp

private theorem nbp_walk_active_iff_of_eq_on_reachVars {m s : ℕ} {P : NBP (Fin m) Bool s}
    {u v : Fin s} (π : NBP.Walk P u v) {x y : Fin m → Bool}
    (hxy : ∀ i ∈ P.reachVars u v, x i = y i) :
    π.Active x ↔ π.Active y := by
  rw [π.active_iff_all_tests x, π.active_iff_all_tests y]
  suffices π.tests.all (fun p => decide (x p.1 = p.2)) =
      π.tests.all (fun p => decide (y p.1 = p.2)) by rw [this]
  have hall : ∀ (l : List (Fin m × Bool)),
      (∀ p ∈ l, p.1 ∈ P.reachVars u v) →
      l.all (fun p => decide (x p.1 = p.2)) = l.all (fun p => decide (y p.1 = p.2)) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a l ih =>
      intro hl
      simp only [List.all_cons, hxy a.1 (hl a (List.mem_cons_self ..)),
        ih fun p hp => hl p (List.mem_cons_of_mem a hp)]
  exact hall π.tests fun p hp => (P.mem_reachVars).mpr ⟨π, List.mem_map_of_mem hp⟩

private theorem nbp_walk_exists_last_edge {m s : ℕ} {P : NBP (Fin m) Bool s}
    {x : Fin m → Bool} :
    ∀ {u v : Fin s} (σ : NBP.Walk P u v),
      v = P.targetNode → u ≠ P.targetNode → σ.Active x →
      ∃ (e : NBP.Edge P) (σ₁ : NBP.Walk P u e.tail),
        e.head = P.targetNode ∧ σ₁.Active x ∧ e.on x = true := by
  intro u v σ
  induction σ with
  | nil _ => exact fun hv hne _ => absurd hv hne
  | cons e ht hh rest ih =>
    intro hv _ hact
    obtain ⟨he_on, hrest⟩ : e.on x = true ∧ rest.Active x := hact
    subst ht hh
    by_cases hw : e.head = P.targetNode
    · exact ⟨e, .nil e.tail, hw, trivial, he_on⟩
    · obtain ⟨e', σ₁', hh', hact', hon'⟩ := ih hv hw hrest
      exact ⟨e', .cons e rfl rfl σ₁', hh', ⟨he_on, hact'⟩, hon'⟩

private theorem nbp_walk_exists_half_cut {m s : ℕ} {P : NBP (Fin m) Bool s}
    {x : Fin m → Bool} (htot : m / 2 < (P.reachVars P.sourceNode P.targetNode).card) :
    ∀ {u v : Fin s} (σ : NBP.Walk P u v),
      v = P.targetNode → (P.reachVars P.sourceNode u).card ≤ m / 2 → σ.Active x →
      ∃ (e : NBP.Edge P) (σ₁ : NBP.Walk P u e.tail) (σ₂ : NBP.Walk P e.head P.targetNode),
        (P.reachVars P.sourceNode e.tail).card ≤ m / 2 ∧
        m / 2 < (P.reachVars P.sourceNode e.head).card ∧
        σ₁.Active x ∧ e.on x = true ∧ σ₂.Active x := by
  intro u v σ
  induction σ with
  | nil _ =>
    intro hv hle _
    subst hv
    omega
  | cons e ht hh rest ih =>
    intro hv hle hact
    obtain ⟨he_on, hrest⟩ : e.on x = true ∧ rest.Active x := hact
    subst ht hh
    by_cases hw : (P.reachVars P.sourceNode e.head).card ≤ m / 2
    · obtain ⟨e', σ₁', σ₂', hle', hgt', ha1, hon', ha2⟩ := ih hv hw hrest
      exact ⟨e', .cons e rfl rfl σ₁', σ₂', hle', hgt', ⟨he_on, ha1⟩, hon', ha2⟩
    · subst hv
      exact ⟨e, .nil e.tail, rest, hle, not_le.mp hw, trivial, he_on, hrest⟩

private theorem nbp_readOne_reachVars_disjoint {m s : ℕ} {P : NBP (Fin m) Bool s}
    (hread : P.IsReadK 1) (v : Fin s) :
    Disjoint (P.reachVars P.sourceNode v) (P.reachVars v P.targetNode) := by
  rw [disjoint_left]
  intro i hi₁ hi₂
  obtain ⟨σ₁, hσ₁⟩ := (P.mem_reachVars).mp hi₁
  obtain ⟨σ₂, hσ₂⟩ := (P.mem_reachVars).mp hi₂
  have hfull := (P.isReadK_iff_walks).mp hread (σ₁.append σ₂) i
  rw [NBP.Walk.tests_append, List.map_append, List.count_append] at hfull
  have c1 := List.count_pos_iff.mpr hσ₁
  have c2 := List.count_pos_iff.mpr hσ₂
  omega

private theorem nbp_readOne_prefix_subset_compl {m s : ℕ} {P : NBP (Fin m) Bool s}
    (hread : P.IsReadK 1) {e : NBP.Edge P} (hpre : Nonempty (NBP.Walk P P.sourceNode e.tail))
    (hsuf : Nonempty (NBP.Walk P e.head P.targetNode)) :
    P.reachVars P.sourceNode e.tail ⊆ (P.reachVars e.head P.targetNode ∪ edgeVarSet e)ᶜ := by
  have hwalk_read1 := (P.isReadK_iff_walks).mp hread
  intro i hi_pre
  obtain ⟨_⟩ := hpre
  obtain ⟨π₂⟩ := hsuf
  obtain ⟨π₁, hπ₁⟩ := (P.mem_reachVars).mp hi_pre
  rw [mem_compl, mem_union]
  rintro (hi_suf | hi_edge)
  · obtain ⟨σ₂, hσ₂⟩ := (P.mem_reachVars).mp hi_suf
    have hfull := hwalk_read1 (π₁.append (.cons e rfl rfl σ₂)) i
    rw [NBP.Walk.tests_append, NBP.Walk.tests, List.map_append, List.map_append,
      List.count_append, List.count_append] at hfull
    have c1 := List.count_pos_iff.mpr hπ₁
    have c2 := List.count_pos_iff.mpr hσ₂
    omega
  · have hfull := hwalk_read1 (π₁.append (.cons e rfl rfl π₂)) i
    rw [NBP.Walk.tests_append, NBP.Walk.tests, List.map_append, List.map_append,
      List.count_append, List.count_append] at hfull
    have c1 := List.count_pos_iff.mpr hπ₁
    have c2 : 1 ≤ (e.label.toList.map Prod.fst).count i := by
      unfold edgeVarSet at hi_edge
      cases hlab : e.label with
      | none => simp [hlab] at hi_edge
      | some p =>
        rw [hlab] at hi_edge
        rw [mem_singleton.mp hi_edge]
        simp
    omega

private theorem exists_exactHalf_rect_cover_of_isReadOne {m s : ℕ} (hm : 2 ≤ m)
    (P : NBP (Fin m) Bool s) (hread : P.IsReadK 1) (hrej : ∃ y, ¬ P.Accepts y) :
    ∃ (t : ℕ) (A : Fin t → Finset (Fin m)) (R : Fin t → Set (Fin m → Bool)),
      t ≤ P.wireCount ∧
      (∀ r, (A r).card = m / 2) ∧
      (∀ r, IsCoordRect (A r) (R r)) ∧
      (∀ r, R r ⊆ {x | P.Accepts x}) ∧
      ({x | P.Accepts x} ⊆ ⋃ r : Fin t, R r) := by
  classical
  let validPred : NBP.Edge P → Prop := fun e =>
    Nonempty (NBP.Walk P P.sourceNode e.tail) ∧
    Nonempty (NBP.Walk P e.head P.targetNode) ∧
    (P.reachVars P.sourceNode e.tail).card ≤ m / 2 ∧
    m / 2 ≤ ((P.reachVars e.head P.targetNode ∪ edgeVarSet e)ᶜ : Finset (Fin m)).card
  let E : Finset (NBP.Edge P) := univ.filter validPred
  have hex_Ae : ∀ e : ↥E, ∃ A : Finset (Fin m),
      P.reachVars P.sourceNode e.val.tail ⊆ A ∧
      A ⊆ (P.reachVars e.val.head P.targetNode ∪ edgeVarSet e.val)ᶜ ∧
      A.card = m / 2 := fun e => by
    obtain ⟨_, hpre, hsuf, h1, h2⟩ := mem_filter.mp e.property
    exact exists_subsuperset_card_eq (nbp_readOne_prefix_subset_compl hread hpre hsuf) h1 h2
  choose Ae hAe_pre hAe_compl hAe_card using hex_Ae
  let predL (e : ↥E) (x : Fin m → Bool) : Prop :=
    ∃ π₁ : NBP.Walk P P.sourceNode e.val.tail, π₁.Active x
  let predR (e : ↥E) (x : Fin m → Bool) : Prop :=
    e.val.on x = true ∧ ∃ π₂ : NBP.Walk P e.val.head P.targetNode, π₂.Active x
  let Re (e : ↥E) : Set (Fin m → Bool) := {x | predL e x ∧ predR e x}
  have hrect : ∀ e : ↥E, IsCoordRect (Ae e) (Re e) := fun e => by
    refine ⟨predL e, predR e, rfl,
      fun x y hxy => exists_congr fun π₁ =>
        nbp_walk_active_iff_of_eq_on_reachVars π₁ fun i hi => hxy i (hAe_pre e hi),
      fun x y hxy => and_congr ?_ (exists_congr fun π₂ =>
        nbp_walk_active_iff_of_eq_on_reachVars π₂ fun i hi =>
          hxy i fun hA => (mem_compl.mp (hAe_compl e hA)) (subset_union_left hi))⟩
    suffices e.val.on x = e.val.on y by rw [this]
    change e.val.wire.on x = e.val.wire.on y
    cases hlab : e.val.wire.label with
    | none => simp [NBP.Wire.on, hlab]
    | some p =>
      have hp_in : p.1 ∈ edgeVarSet e.val := by
        unfold edgeVarSet NBP.Edge.label
        simp [hlab]
      have hp_not_A : p.1 ∉ Ae e := fun hA =>
        (mem_compl.mp (hAe_compl e hA)) (subset_union_right hp_in)
      simp [NBP.Wire.on, hlab, hxy p.1 hp_not_A]
  have hcover : {x | P.Accepts x} ⊆ ⋃ e : ↥E, Re e := fun x hx => by
    obtain ⟨π, hπ⟩ := (P.accepts_iff_exists_active_walk x).mp hx
    have hsrc_ne_tgt : P.sourceNode ≠ P.targetNode := fun heq => by
      obtain ⟨y, hy⟩ := hrej
      refine hy ((P.accepts_iff_exists_active_walk y).mpr ?_)
      rw [heq]
      exact ⟨.nil _, trivial⟩
    by_cases htot : (P.reachVars P.sourceNode P.targetNode).card ≤ m / 2
    · obtain ⟨e, π₁, hh_tgt, hπ₁_act, he_on⟩ := nbp_walk_exists_last_edge π rfl hsrc_ne_tgt hπ
      have hvalid : validPred e := by
        refine ⟨⟨π₁⟩, ⟨hh_tgt ▸ .nil _⟩,
          (card_le_card (P.reachVars_subset_of_hasWalk_right ⟨.cons e rfl hh_tgt (.nil _)⟩)).trans
            htot, ?_⟩
        rw [hh_tgt, P.reachVars_self, empty_union, card_compl, Fintype.card_fin]
        have := card_edgeVarSet_le e
        omega
      refine Set.mem_iUnion.mpr ⟨⟨e, mem_filter.mpr ⟨mem_univ e, hvalid⟩⟩, ⟨π₁, hπ₁_act⟩, he_on, ?_⟩
      change ∃ π₂ : NBP.Walk P e.head P.targetNode, π₂.Active x
      rw [hh_tgt]
      exact ⟨.nil _, trivial⟩
    · obtain ⟨e, π₁, π₂, hle_tail, hgt_head, hπ₁_act, he_on, hπ₂_act⟩ :=
        nbp_walk_exists_half_cut (not_le.mp htot) π rfl (by rw [P.reachVars_self]; simp) hπ
      have hsum_le_m : (P.reachVars P.sourceNode e.head).card +
          (P.reachVars e.head P.targetNode).card ≤ m := by
        rw [← card_union_of_disjoint (nbp_readOne_reachVars_disjoint hread e.head)]
        exact (card_le_univ _).trans_eq (Fintype.card_fin m)
      have hvalid : validPred e := by
        refine ⟨⟨π₁⟩, ⟨π₂⟩, hle_tail, ?_⟩
        rw [card_compl, Fintype.card_fin]
        have hu_le := (card_union_le (P.reachVars e.head P.targetNode) (edgeVarSet e)).trans
          (Nat.add_le_add_left (card_edgeVarSet_le e) _)
        omega
      exact Set.mem_iUnion.mpr
        ⟨⟨e, mem_filter.mpr ⟨mem_univ e, hvalid⟩⟩, ⟨π₁, hπ₁_act⟩, he_on, ⟨π₂, hπ₂_act⟩⟩
  let eqv := Fintype.equivFin ↥E
  refine ⟨Fintype.card ↥E, fun r => Ae (eqv.symm r), fun r => Re (eqv.symm r),
    by calc Fintype.card ↥E = E.card := Fintype.card_coe E
         _ ≤ (univ : Finset (NBP.Edge P)).card := card_le_univ E
         _ = P.wireCount := by rw [card_univ, P.card_edge],
    fun r => hAe_card _, fun r => hrect _,
    fun r x ⟨⟨π₁, hπ₁⟩, he_on, ⟨π₂, hπ₂⟩⟩ => (P.accepts_iff_exists_active_walk x).mpr
      ⟨π₁.append (.cons (eqv.symm r).val rfl rfl π₂), (π₁.active_append x _).mpr ⟨hπ₁, he_on, hπ₂⟩⟩,
    fun x hx => by
      obtain ⟨eE, heE⟩ := Set.mem_iUnion.mp (hcover hx)
      exact Set.mem_iUnion.mpr ⟨eqv eE, by simpa using heE⟩⟩

end ReadOneExactCover

/-! ### Flip-embedding `outDegOneHamMatrix` into `Equiv.Perm (Fin n)` and `(n - 2)!` count -/

section PermFlipBridge

private def permMatrixOf {n : ℕ} (σ : Equiv.Perm (Fin n)) : Fin (n * n) → Bool :=
  fun idx => decide ((σ ⟨idx.val / n, Nat.div_lt_of_lt_mul (by linarith [idx.isLt])⟩).val =
    idx.val % n)

private theorem permMatrixOf_cell {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    permMatrixOf σ (juknaCell i.val j.val i.isLt j.isLt) = decide (σ i = j) := by
  have hdiv : (juknaCell i.val j.val i.isLt j.isLt).val / n = i.val :=
    juknaCell_div_n i.isLt j.isLt
  have hmod : (juknaCell i.val j.val i.isLt j.isLt).val % n = j.val :=
    juknaCell_mod_n i.isLt j.isLt
  unfold permMatrixOf
  have hfin : (⟨(juknaCell i.val j.val i.isLt j.isLt).val / n,
      Nat.div_lt_of_lt_mul (by linarith [(juknaCell i.val j.val i.isLt j.isLt).isLt])⟩ : Fin n) =
      i := Fin.ext hdiv
  rw [hfin, hmod]
  simp [Fin.ext_iff]

private theorem permMatrixOf_injective {n : ℕ} :
    Function.Injective (permMatrixOf (n := n)) := by
  intro σ₁ σ₂ h
  refine Equiv.ext fun i => ?_
  have h1 := congrFun h (juknaCell i.val (σ₁ i).val i.isLt (σ₁ i).isLt)
  rw [permMatrixOf_cell, permMatrixOf_cell] at h1
  have h2 : decide (σ₂ i = σ₁ i) = true := by simpa using h1.symm
  exact (of_decide_eq_true h2).symm

private def flipLastZero {n : ℕ} (hn : 2 ≤ n) (X : Fin (n * n) → Bool) : Fin (n * n) → Bool :=
  let c₀ := juknaCell (n - 1) 0 (by omega) (by omega)
  fun idx => if idx = c₀ then !X idx else X idx

private theorem flipLastZero_involutive {n : ℕ} (hn : 2 ≤ n) :
    Function.Involutive (flipLastZero hn) := by
  intro X
  ext idx
  unfold flipLastZero
  by_cases h : idx = juknaCell (n - 1) 0 (by omega) (by omega) <;> simp [h]

private theorem isCoordRect_image_flipLastZero {n : ℕ} (hn : 2 ≤ n) (A : Finset (Fin (n * n)))
    {R : Set (Fin (n * n) → Bool)} (hR : IsCoordRect A R) :
    IsCoordRect A (flipLastZero hn '' R) := by
  obtain ⟨pA, pB, rfl, hpA, hpB⟩ := hR
  refine ⟨fun y => pA (flipLastZero hn y), fun y => pB (flipLastZero hn y), ?_, ?_, ?_⟩
  · ext y
    simp only [Set.mem_image]
    exact ⟨by rintro ⟨x, hx, rfl⟩; simpa [flipLastZero_involutive hn x] using hx,
      fun hy => ⟨flipLastZero hn y, hy, flipLastZero_involutive hn y⟩⟩
  · intro x y hxy
    apply hpA
    intro i hi
    unfold flipLastZero
    rw [hxy i hi]
  · intro x y hxy
    apply hpB
    intro i hi
    unfold flipLastZero
    rw [hxy i hi]

private def shiftCyclePerm {n : ℕ} (hn : 2 ≤ n) : Equiv.Perm (Fin n) where
  toFun t := ⟨(t.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  invFun t := ⟨(t.val + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩
  left_inv t := by
    ext; dsimp only
    rw [Nat.mod_add_mod, show t.val + 1 + (n - 1) = t.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
  right_inv t := by
    ext; dsimp only
    rw [Nat.mod_add_mod, show t.val + (n - 1) + 1 = t.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]

private theorem hamFold_exists_path_chain {n : ℕ} (hn : 2 ≤ n) {X : Fin (n * n) → Bool}
    (hfold_some : ((List.range (n - 1)).foldl (hamStep n X) (some 0)).isSome = true) :
    ∀ k ≤ n - 1,
      ∃ v : Fin (k + 1) → Fin n,
        (v 0).val = 0 ∧
        (List.range k).foldl (hamStep n X) (some 0) = some (v (Fin.last k)).val ∧
        (∀ t : Fin k, (v t.castSucc).val < n - 1 ∧
          hamRowUnique n X (v t.castSucc).val = some (v t.succ).val ∧
          (t.val + 1 < n - 1 → (v t.succ).val < n - 1) ∧
          (t.val + 1 = n - 1 → (v t.succ).val = n - 1))
  | 0, _ => ⟨fun _ => ⟨0, by omega⟩, rfl, rfl, fun t => t.elim0⟩
  | k + 1, hk => by
      have hnot_none : ((List.range (k + 1)).foldl (hamStep n X) (some 0)).isSome = true := by
        by_contra hfalse
        have hnone : (List.range (k + 1)).foldl (hamStep n X) (some 0) = none :=
          Option.not_isSome_iff_eq_none.mp (by simpa using hfalse)
        have hsplit : List.range (n - 1) = List.range (k + 1) ++ List.Ico (k + 1) (n - 1) := by
          rw [← List.Ico.zero_bot, ← List.Ico.zero_bot,
            List.Ico.append_consecutive (Nat.zero_le _) hk]
        rw [hsplit, List.foldl_append, hnone, hamStep_foldl_none] at hfold_some
        simp at hfold_some
      obtain ⟨v₀, hv0, hfold_k, hstep_k⟩ := hamFold_exists_path_chain hn hfold_some k (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hfold_k] at hnot_none
      let prev := v₀ (Fin.last k)
      change (hamStep n X (some prev.val) k).isSome = true at hnot_none
      have hprev_lt : prev.val < n - 1 := by
        cases k with
        | zero =>
          have : prev = v₀ 0 := rfl
          rw [this, hv0]
          omega
        | succ k' =>
          have hlast_eq : Fin.last (k' + 1) = (Fin.last k').succ := rfl
          simpa only [prev, hlast_eq] using (hstep_k (Fin.last k')).2.2.1 (by simp; omega)
      cases hru : hamRowUnique n X prev.val with
      | none => simp [hamStep, hru] at hnot_none
      | some w =>
        have hw_lt : w < n := ((hamRowUnique_eq_some_iff X prev.val w).mp hru).1
        have hw_cond : (k + 1 < n - 1 → w < n - 1) ∧ (k + 1 = n - 1 → w = n - 1) := by
          by_cases hk1 : k + 1 < n - 1
          · refine ⟨fun _ => ?_, fun h => absurd h (Nat.ne_of_lt hk1)⟩
            by_contra hge
            simp [hamStep, hru, hk1, show w = n - 1 by omega] at hnot_none
          · have hkeq : k + 1 = n - 1 := by omega
            refine ⟨fun h => absurd hkeq (Nat.ne_of_lt h), fun _ => ?_⟩
            by_contra hwne
            simp [hamStep, hru, hk1, hwne] at hnot_none
        let v₁ : Fin (k + 2) → Fin n := Fin.lastCases ⟨w, hw_lt⟩ v₀
        have hv₁_0 : (v₁ 0).val = 0 := by
          have h0_eq : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
          rw [h0_eq]
          simpa only [v₁, Fin.lastCases_castSucc] using hv0
        refine ⟨v₁, hv₁_0, ?_, fun t => ?_⟩
        · rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hfold_k]
          change hamStep n X (some prev.val) k = some (v₁ (Fin.last (k + 1))).val
          simp only [v₁, Fin.lastCases_last, hamStep, hru]
          by_cases hk1 : k + 1 < n - 1
          · simp [hk1, Nat.ne_of_lt (hw_cond.1 hk1)]
          · simp [hk1, hw_cond.2 (by omega)]
        · induction t using Fin.lastCases with
          | last =>
            simp only [v₁, Fin.succ_last, Fin.lastCases_last, Fin.lastCases_castSucc]
            exact ⟨hprev_lt, hru, hw_cond.1, hw_cond.2⟩
          | cast u =>
            have hs1 : u.castSucc.succ = u.succ.castSucc := rfl
            simp only [v₁, hs1, Fin.lastCases_castSucc]
            exact hstep_k u

private theorem hamPath_last_val {n : ℕ} (hn : 2 ≤ n) {X : Fin (n * n) → Bool}
    {v : Fin (n - 1 + 1) → Fin n}
    (hstep_v : ∀ t : Fin (n - 1), (v t.castSucc).val < n - 1 ∧
      hamRowUnique n X (v t.castSucc).val = some (v t.succ).val ∧
      (t.val + 1 < n - 1 → (v t.succ).val < n - 1) ∧
      (t.val + 1 = n - 1 → (v t.succ).val = n - 1)) :
    (v ⟨n - 1, by omega⟩).val = n - 1 := by
  have h1 := (hstep_v ⟨n - 2, by omega⟩).2.2.2 (by dsimp only; omega)
  have hsucc_eq : (⟨n - 2, by omega⟩ : Fin (n - 1)).succ = ⟨n - 1, by omega⟩ :=
    Fin.ext (by dsimp only [Fin.val_succ]; omega)
  rwa [hsucc_eq] at h1

private theorem hamPath_injective {n : ℕ} (hn : 2 ≤ n) {X : Fin (n * n) → Bool}
    {v : Fin (n - 1 + 1) → Fin n}
    (hstep_v : ∀ t : Fin (n - 1), (v t.castSucc).val < n - 1 ∧
      hamRowUnique n X (v t.castSucc).val = some (v t.succ).val ∧
      (t.val + 1 < n - 1 → (v t.succ).val < n - 1) ∧
      (t.val + 1 = n - 1 → (v t.succ).val = n - 1)) :
    Function.Injective (fun t : Fin n => v ⟨t.val, by omega⟩) := by
  let v_ext : Fin n → Fin n := fun t => v ⟨t.val, by omega⟩
  have hv_end : (v_ext ⟨n - 1, by omega⟩).val = n - 1 := hamPath_last_val hn hstep_v
  intro i j hij
  by_contra hne
  wlog hlt : i.val < j.val generalizing i j
  · exact this hij.symm (Ne.symm hne) (by omega)
  have hj_lt_n : j.val < n := j.isLt
  have hshift : ∀ s : ℕ, (hs : j.val + s ≤ n - 1) →
      (v_ext ⟨i.val + s, by omega⟩).val = (v_ext ⟨j.val + s, by omega⟩).val := by
    intro s
    induction s with
    | zero =>
      intro _
      exact congrArg Fin.val hij
    | succ s ih =>
      intro hs
      have hprev := ih (by omega)
      have hi_r := (hstep_v ⟨i.val + s, by omega⟩).2.1
      have hj_r := (hstep_v ⟨j.val + s, by omega⟩).2.1
      have hsi : (⟨i.val + s, by omega⟩ : Fin (n - 1)).succ = ⟨i.val + (s + 1), by omega⟩ :=
        Fin.ext (by dsimp only [Fin.val_succ]; omega)
      have hsj : (⟨j.val + s, by omega⟩ : Fin (n - 1)).succ = ⟨j.val + (s + 1), by omega⟩ :=
        Fin.ext (by dsimp only [Fin.val_succ]; omega)
      rw [hsi] at hi_r
      rw [hsj] at hj_r
      dsimp only [v_ext] at hprev ⊢
      dsimp only [Fin.castSucc, Fin.castAdd, Fin.castLE] at hi_r hj_r
      rw [hprev] at hi_r
      injection (hi_r.symm.trans hj_r)
  have hend_eq := hshift (n - 1 - j.val) (by omega)
  have hj_last : (⟨j.val + (n - 1 - j.val), by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [hj_last, hv_end] at hend_eq
  have hi_lt : (v_ext ⟨i.val + (n - 1 - j.val), by omega⟩).val < n - 1 :=
    (hstep_v ⟨i.val + (n - 1 - j.val), by omega⟩).1
  omega

private theorem flipLastZero_mem_range_permMatrixOf {n : ℕ} (hn : 2 ≤ n)
    {X : Fin (n * n) → Bool} (hX : outDegOneHamMatrix n X = true) :
    flipLastZero hn X ∈ Set.range (permMatrixOf (n := n)) := by
  rw [outDegOneHamMatrix_eq_of_two_le hn, Bool.and_eq_true] at hX
  obtain ⟨hfold_some, hall_last⟩ := hX
  obtain ⟨v, hv0, _, hstep_v⟩ := hamFold_exists_path_chain hn hfold_some (n - 1) le_rfl
  let v_ext : Fin n → Fin n := fun t => v ⟨t.val, by omega⟩
  have hv_end : (v_ext ⟨n - 1, by omega⟩).val = n - 1 := hamPath_last_val hn hstep_v
  let e_v : Equiv.Perm (Fin n) :=
    Equiv.ofBijective v_ext (Finite.injective_iff_bijective.mp (hamPath_injective hn hstep_v))
  let cyc : Equiv.Perm (Fin n) := shiftCyclePerm hn
  let σ : Equiv.Perm (Fin n) := e_v.symm.trans (cyc.trans e_v)
  have hσ_apply : ∀ t : Fin n, σ (e_v t) = v_ext (cyc t) := fun t => by
    change e_v (cyc (e_v.symm (e_v t))) = e_v (cyc t)
    rw [Equiv.symm_apply_apply]
  refine ⟨σ, ?_⟩
  ext idx
  let r : Fin n := ⟨idx.val / n, Nat.div_lt_of_lt_mul (by linarith [idx.isLt])⟩
  let c : Fin n := ⟨idx.val % n, Nat.mod_lt _ (by omega)⟩
  have hidx_eq : idx = juknaCell r.val c.val r.isLt c.isLt := by
    ext
    simp only [juknaCell, r, c]
    linarith [Nat.div_add_mod idx.val n]
  rw [hidx_eq, permMatrixOf_cell]
  obtain ⟨t, ht_eq⟩ := e_v.surjective r
  have hr_eq : r = v_ext t := ht_eq.symm
  rw [← ht_eq, hσ_apply t]
  by_cases ht_last : t.val = n - 1
  · have hr_val : r.val = n - 1 := by
      rw [hr_eq, show t = ⟨n - 1, by omega⟩ from Fin.ext ht_last]
      exact hv_end
    have hcyc_t : cyc t = ⟨0, by omega⟩ :=
      Fin.ext (by simp [cyc, shiftCyclePerm, ht_last, show n - 1 + 1 = n by omega])
    have hv_next : v_ext (cyc t) = ⟨0, by omega⟩ := by
      rw [hcyc_t]
      exact Fin.ext hv0
    rw [ht_eq, hv_next]
    have hrow_false : X (juknaCell r.val c.val r.isLt c.isLt) = false := by
      have hall := List.all_eq_true.mp hall_last c.val (List.mem_range.mpr c.isLt)
      simp only [Bool.not_eq_true'] at hall
      have hcell_eq : juknaCell r.val c.val r.isLt c.isLt =
          juknaCell (n - 1) c.val (by omega) c.isLt := Fin.ext (by simp [juknaCell, hr_val])
      rw [hamEntry_juknaCell X (by omega) c.isLt] at hall
      exact hcell_eq ▸ hall
    unfold flipLastZero
    by_cases hc0 : c.val = 0
    · have hcell0 : juknaCell r.val c.val r.isLt c.isLt =
          juknaCell (n - 1) 0 (by omega) (by omega) := Fin.ext (by simp [juknaCell, hr_val, hc0])
      have hc_fin : (⟨0, by omega⟩ : Fin n) = c := Fin.ext hc0.symm
      rw [hcell0]
      simp [hc_fin, hcell0 ▸ hrow_false]
    · have hcell_ne : juknaCell r.val c.val r.isLt c.isLt ≠
          juknaCell (n - 1) 0 (by omega) (by omega) := fun h => by
        have hv := congrArg (fun z : Fin (n * n) => z.val % n) h
        simp only [juknaCell_mod_n] at hv
        exact hc0 hv
      have hc_ne : (⟨0, by omega⟩ : Fin n) ≠ c := fun h => hc0 (congrArg Fin.val h).symm
      simp [hcell_ne, hrow_false, hc_ne]
  · have ht_lt : t.val < n - 1 := by
      have := t.isLt
      omega
    have hr_lt : r.val < n - 1 := by
      rw [hr_eq]
      simpa only [v_ext, Fin.castSucc, Fin.castAdd, Fin.castLE] using (hstep_v ⟨t.val, ht_lt⟩).1
    have hcell_ne : juknaCell r.val c.val r.isLt c.isLt ≠
        juknaCell (n - 1) 0 (by omega) (by omega) := fun h => by
      have hv := congrArg (fun z : Fin (n * n) => z.val / n) h
      simp only [juknaCell_div_n] at hv
      omega
    have hcyc_t : cyc t = ⟨t.val + 1, by omega⟩ :=
      Fin.ext (by simp [cyc, shiftCyclePerm, Nat.mod_eq_of_lt (by omega : t.val + 1 < n)])
    have hru_t : hamRowUnique n X r.val = some (v_ext (cyc t)).val := by
      rw [hr_eq, hcyc_t]
      simpa only [v_ext, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ] using
        (hstep_v ⟨t.val, ht_lt⟩).2.1
    have hentry_eq := ((hamRowUnique_eq_some_iff X r.val (v_ext (cyc t)).val).mp hru_t).2
      c.val c.isLt
    rw [ht_eq]
    unfold flipLastZero
    simp only [hcell_ne, ↓reduceIte]
    have hcell_entry : X (juknaCell r.val c.val r.isLt c.isLt) = hamEntry n X r.val c.val :=
      (hamEntry_juknaCell X r.isLt c.isLt).symm
    rw [hcell_entry, hentry_eq]
    by_cases hcv : c = v_ext (cyc t)
    · rw [hcv]
      simp
    · simp [show c.val ≠ (v_ext (cyc t)).val from fun h => hcv (Fin.ext h), Ne.symm hcv]

private def hamPathVec {n : ℕ} (hn : 2 ≤ n) (τ : Equiv.Perm (Fin (n - 2))) : Fin n → Fin n :=
  fun t =>
    if h0 : t.val = 0 then ⟨0, by omega⟩
    else if ht : t.val < n - 1 then
      ⟨(τ ⟨t.val - 1, by omega⟩).val + 1, by have := (τ ⟨t.val - 1, by omega⟩).isLt; omega⟩
    else ⟨n - 1, by omega⟩

private theorem hamPathVec_injective {n : ℕ} (hn : 2 ≤ n) (τ : Equiv.Perm (Fin (n - 2))) :
    Function.Injective (hamPathVec hn τ) := by
  intro a b hab
  have hval := congrArg Fin.val hab
  have ha_lt : a.val < n := a.isLt
  have hb_lt : b.val < n := b.isLt
  by_cases ha0 : a.val = 0
  · by_cases hb0 : b.val = 0
    · exact Fin.ext (ha0.trans hb0.symm)
    · by_cases hbt : b.val < n - 1
      · simp only [hamPathVec, ha0, hb0, hbt, ↓reduceDIte] at hval
        omega
      · simp only [hamPathVec, ha0, hb0, hbt, ↓reduceDIte] at hval
        omega
  · by_cases hat : a.val < n - 1
    · by_cases hb0 : b.val = 0
      · simp only [hamPathVec, ha0, hat, hb0, ↓reduceDIte] at hval
        omega
      · by_cases hbt : b.val < n - 1
        · simp only [hamPathVec, ha0, hat, hb0, hbt, ↓reduceDIte] at hval
          have hτ : τ ⟨a.val - 1, by omega⟩ = τ ⟨b.val - 1, by omega⟩ := Fin.ext (by omega)
          have hidx := congrArg Fin.val (τ.injective hτ)
          dsimp only at hidx
          exact Fin.ext (by omega)
        · simp only [hamPathVec, ha0, hat, hb0, hbt, ↓reduceDIte] at hval
          have := (τ ⟨a.val - 1, by omega⟩).isLt
          omega
    · by_cases hb0 : b.val = 0
      · simp only [hamPathVec, ha0, hat, hb0, ↓reduceDIte] at hval
        omega
      · by_cases hbt : b.val < n - 1
        · simp only [hamPathVec, ha0, hat, hb0, hbt, ↓reduceDIte] at hval
          have := (τ ⟨b.val - 1, by omega⟩).isLt
          omega
        · exact Fin.ext (by omega)

private noncomputable def hamEmbedPath {n : ℕ} (hn : 2 ≤ n) (τ : Equiv.Perm (Fin (n - 2))) :
    Equiv.Perm (Fin n) :=
  let evOf := Equiv.ofBijective (hamPathVec hn τ)
    (Finite.injective_iff_bijective.mp (hamPathVec_injective hn τ))
  evOf.symm.trans ((shiftCyclePerm hn).trans evOf)

private theorem hamEmbedPath_apply {n : ℕ} (hn : 2 ≤ n) (τ : Equiv.Perm (Fin (n - 2)))
    (t : Fin n) :
    hamEmbedPath hn τ (hamPathVec hn τ t) = hamPathVec hn τ (shiftCyclePerm hn t) := by
  let evOf := Equiv.ofBijective (hamPathVec hn τ)
    (Finite.injective_iff_bijective.mp (hamPathVec_injective hn τ))
  change evOf (shiftCyclePerm hn (evOf.symm (evOf t))) = evOf (shiftCyclePerm hn t)
  rw [Equiv.symm_apply_apply]

private theorem hamEmbedPath_accepts {n : ℕ} (hn : 2 ≤ n) (τ : Equiv.Perm (Fin (n - 2))) :
    outDegOneHamMatrix n (flipLastZero hn (permMatrixOf (hamEmbedPath hn τ))) = true := by
  let σ := hamEmbedPath hn τ
  let X := flipLastZero hn (permMatrixOf σ)
  let v := hamPathVec hn τ
  let cyc := shiftCyclePerm hn
  have hrow_u : ∀ (i : ℕ) (hi : i < n - 1),
      hamRowUnique n X i = some (σ ⟨i, by omega⟩).val := fun i hi => by
    rw [hamRowUnique_eq_some_iff]
    refine ⟨(σ ⟨i, by omega⟩).isLt, fun j hj => ?_⟩
    have hcell_ne : juknaCell i j (by omega) hj ≠ juknaCell (n - 1) 0 (by omega) (by omega) :=
      fun h => by
        have hv := congrArg (fun z : Fin (n * n) => z.val / n) h
        simp only [juknaCell_div_n] at hv
        omega
    have hent : hamEntry n X i j = X (juknaCell i j (by omega) hj) :=
      hamEntry_juknaCell X (by omega) hj
    rw [hent]
    change flipLastZero hn (permMatrixOf σ) (juknaCell i j (by omega) hj) = _
    unfold flipLastZero
    simp only [hcell_ne, ↓reduceIte, permMatrixOf_cell σ ⟨i, by omega⟩ ⟨j, hj⟩]
    by_cases hσj : σ ⟨i, by omega⟩ = ⟨j, hj⟩
    · rw [hσj]
      simp
    · simp [hσj, show j ≠ (σ ⟨i, by omega⟩).val from fun h => hσj (Fin.ext h.symm)]
  have hσ_last : σ ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ := by
    have hv_last : hamPathVec hn τ ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
      simp [hamPathVec, show n - 1 ≠ 0 by omega]
    have hcyc_last : shiftCyclePerm hn ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ :=
      Fin.ext (by simp [shiftCyclePerm, show n - 1 + 1 = n by omega])
    have hv_0 : hamPathVec hn τ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by simp [hamPathVec]
    rw [← hv_last, hamEmbedPath_apply hn τ, hcyc_last, hv_0]
  have hlast_all : (List.range n).all (fun j => !hamEntry n X (n - 1) j) = true := by
    rw [List.all_eq_true]
    intro j hj
    have hj_lt : j < n := List.mem_range.mp hj
    have hent : hamEntry n X (n - 1) j = X (juknaCell (n - 1) j (by omega) hj_lt) :=
      hamEntry_juknaCell X (by omega) hj_lt
    rw [hent]
    change (!flipLastZero hn (permMatrixOf σ) (juknaCell (n - 1) j (by omega) hj_lt)) = true
    unfold flipLastZero
    by_cases hj0 : j = 0
    · subst hj0
      simp [permMatrixOf_cell σ ⟨n - 1, by omega⟩ ⟨0, by omega⟩, hσ_last]
    · have hne : juknaCell (n - 1) j (by omega) hj_lt ≠
          juknaCell (n - 1) 0 (by omega) (by omega) := fun h => by
        have hv := congrArg (fun z : Fin (n * n) => z.val % n) h
        simp only [juknaCell_mod_n] at hv
        exact hj0 hv
      simp only [hne, ↓reduceIte, permMatrixOf_cell σ ⟨n - 1, by omega⟩ ⟨j, hj_lt⟩, hσ_last]
      simp [show (⟨0, by omega⟩ : Fin n) ≠ ⟨j, hj_lt⟩ from fun h => hj0 (congrArg Fin.val h).symm]
  have hfold_track : ∀ k : ℕ, (hk : k ≤ n - 1) →
      (List.range k).foldl (hamStep n X) (some 0) = some (v ⟨k, by omega⟩).val := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [v, hamPathVec]
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have hvk_lt : (v ⟨k, by omega⟩).val < n - 1 := by
        by_cases hk0 : k = 0
        · simp only [v, hamPathVec, hk0, ↓reduceDIte]
          omega
        · have hkt : k < n - 1 := by omega
          simp only [v, hamPathVec, hk0, hkt, ↓reduceDIte]
          have := (τ ⟨k - 1, by omega⟩).isLt
          omega
      have hnext_eq : σ ⟨(v ⟨k, by omega⟩).val, by omega⟩ = v ⟨k + 1, by omega⟩ := by
        have hcyc_k : cyc ⟨k, by omega⟩ = ⟨k + 1, by omega⟩ :=
          Fin.ext (by simp [cyc, shiftCyclePerm, Nat.mod_eq_of_lt (by omega : k + 1 < n)])
        exact (hamEmbedPath_apply hn τ ⟨k, by omega⟩).trans (congrArg v hcyc_k)
      simp only [hamStep, hrow_u (v ⟨k, by omega⟩).val hvk_lt, hnext_eq]
      by_cases hk1 : k + 1 < n - 1
      · have hv_lt : (v ⟨k + 1, by omega⟩).val < n - 1 := by
          dsimp only [v, hamPathVec]
          simp only [Nat.succ_ne_zero, ↓reduceDIte, hk1]
          have := (τ ⟨k, by omega⟩).isLt
          omega
        simp [hk1, show (v ⟨k + 1, by omega⟩).val ≠ n - 1 by omega]
      · have hkeq : k + 1 = n - 1 := by omega
        have hv_eq : (v ⟨k + 1, by omega⟩).val = n - 1 := by
          simp [v, hamPathVec, hkeq, show n - 1 ≠ 0 by omega]
        simp [hk1, hv_eq]
  rw [outDegOneHamMatrix_eq_of_two_le hn, hfold_track (n - 1) le_rfl, hlast_all]
  simp

private theorem hamEmbedPath_mat_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (fun τ : Equiv.Perm (Fin (n - 2)) =>
      flipLastZero hn (permMatrixOf (hamEmbedPath hn τ))) := by
  intro τ₁ τ₂ hEq
  have hperm_eq : hamEmbedPath hn τ₁ = hamEmbedPath hn τ₂ :=
    permMatrixOf_injective ((flipLastZero_involutive hn).injective hEq)
  have hit_v : ∀ (τ : Equiv.Perm (Fin (n - 2))) (s : ℕ) (hs : s < n),
      (hamEmbedPath hn τ)^[s] ⟨0, by omega⟩ = hamPathVec hn τ ⟨s, hs⟩ := by
    intro τ s
    induction s with
    | zero =>
      intro _
      simp [hamPathVec]
    | succ s ih =>
      intro hs
      rw [Function.iterate_succ_apply', ih (by omega), hamEmbedPath_apply hn τ]
      congr 1
      exact Fin.ext (by simp [shiftCyclePerm, Nat.mod_eq_of_lt hs])
  refine Equiv.ext fun i => ?_
  have hi_lt : i.val + 1 < n - 1 := by
    have := i.isLt
    omega
  have hi_n : i.val + 1 < n := by omega
  have h1 := congrArg Fin.val (hit_v τ₁ (i.val + 1) hi_n)
  have h2 := congrArg Fin.val (hit_v τ₂ (i.val + 1) hi_n)
  rw [hperm_eq] at h1
  have heq_val := h1.symm.trans h2
  simp only [hamPathVec, Nat.succ_ne_zero, ↓reduceDIte, hi_lt, Nat.add_sub_cancel, Fin.eta]
    at heq_val
  exact Fin.ext (by omega)

private theorem factorial_sub_two_le_ncard_outDegOneHam {n : ℕ} (hn : 2 ≤ n) :
    (n - 2).factorial ≤ {X : Fin (n * n) → Bool | outDegOneHamMatrix n X = true}.ncard := by
  classical
  let mkMat (τ : Equiv.Perm (Fin (n - 2))) : Fin (n * n) → Bool :=
    flipLastZero hn (permMatrixOf (hamEmbedPath hn τ))
  have hsub : Set.range mkMat ⊆ {X : Fin (n * n) → Bool | outDegOneHamMatrix n X = true} := by
    rintro _ ⟨τ, rfl⟩
    exact hamEmbedPath_accepts hn τ
  calc (n - 2).factorial
      = Fintype.card (Equiv.Perm (Fin (n - 2))) := by
          rw [Fintype.card_perm, Fintype.card_fin]
    _ = (Set.univ : Set (Equiv.Perm (Fin (n - 2)))).ncard := by
          rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    _ = (mkMat '' Set.univ).ncard :=
          (Set.ncard_image_of_injective Set.univ (hamEmbedPath_mat_injective hn)).symm
    _ ≤ {X : Fin (n * n) → Bool | outDegOneHamMatrix n X = true}.ncard := by
          rw [Set.image_univ]
          exact Set.ncard_le_ncard hsub (Set.toFinite _)

end PermFlipBridge

/-! ### Brégman–Minc capacity envelope and Jukna's separation theorem -/

section BregmanMincSeparation

private noncomputable def bregmanPsi (x : ℝ) : ℝ :=
  Real.log x - 1 + (1 / 2 * Real.log x + 1) / x

private theorem log_factorial_eq_stirling {d : ℕ} (hd : 1 ≤ d) :
    Real.log (d.factorial : ℝ) =
      ((d : ℝ) + 1 / 2) * Real.log d - d + Real.log (Stirling.stirlingSeq d) +
        1 / 2 * Real.log 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hf := Stirling.log_stirlingSeq_formula d
  have hlog2d : Real.log (2 * (d : ℝ)) = Real.log 2 + Real.log d :=
    Real.log_mul two_ne_zero hd_pos.ne'
  have hlog_div : Real.log ((d : ℝ) / Real.exp 1) = Real.log d - 1 := by
    rw [Real.log_div hd_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
  rw [hlog2d, hlog_div] at hf
  linarith

private theorem log_factorial_le_stirling_one {d : ℕ} (hd : 1 ≤ d) :
    Real.log (d.factorial : ℝ) ≤ ((d : ℝ) + 1 / 2) * Real.log d - d + 1 := by
  have hant : Real.log (Stirling.stirlingSeq d) ≤ Real.log (Stirling.stirlingSeq 1) := by
    have h := Stirling.log_stirlingSeq'_antitone (Nat.zero_le (d - 1))
    simpa only [Function.comp_apply, Nat.succ_eq_add_one, show d - 1 + 1 = d by omega] using h
  have hs1 : Real.log (Stirling.stirlingSeq 1) = 1 - 1 / 2 * Real.log 2 := by
    rw [Stirling.stirlingSeq_one, Real.log_div (Real.exp_pos 1).ne' (by positivity),
      Real.log_exp, Real.log_sqrt (by norm_num)]
    ring
  linarith [log_factorial_eq_stirling hd]

private theorem log_factorial_div_le_bregmanPsi {d : ℕ} (hd : 1 ≤ d) :
    Real.log (d.factorial : ℝ) / (d : ℝ) ≤ bregmanPsi d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [div_le_iff₀ hd_pos]
  calc Real.log (d.factorial : ℝ)
      ≤ ((d : ℝ) + 1 / 2) * Real.log d - d + 1 := log_factorial_le_stirling_one hd
    _ = bregmanPsi d * d := by
        unfold bregmanPsi
        field_simp [hd_pos.ne']
        ring

private theorem hasDerivAt_bregmanPsi {x : ℝ} (hx : 0 < x) :
    HasDerivAt bregmanPsi ((2 * x - 1 - Real.log x) / (2 * x ^ 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ => Real.log t - 1) x⁻¹ x :=
    (Real.hasDerivAt_log hx.ne').sub_const 1
  have h2 : HasDerivAt (fun t : ℝ => 1 / 2 * Real.log t + 1) (1 / 2 * x⁻¹) x :=
    ((Real.hasDerivAt_log hx.ne').const_mul (1 / 2)).add_const 1
  have h3 : HasDerivAt (fun t : ℝ => (1 / 2 * Real.log t + 1) / t)
      ((1 / 2 * x⁻¹ * x - (1 / 2 * Real.log x + 1) * 1) / x ^ 2) x :=
    h2.div (hasDerivAt_id x) hx.ne'
  refine (h1.add h3).congr_deriv ?_
  field_simp [hx.ne']
  ring

private theorem continuousOn_bregmanPsi : ContinuousOn bregmanPsi (Set.Ici (1 : ℝ)) :=
  fun _ hx => (hasDerivAt_bregmanPsi (lt_of_lt_of_le one_pos hx)).continuousAt.continuousWithinAt

private theorem hasDerivWithinAt_bregmanPsi_Ioi {x : ℝ} (hx : x ∈ interior (Set.Ici (1 : ℝ))) :
    HasDerivWithinAt bregmanPsi ((2 * x - 1 - Real.log x) / (2 * x ^ 2))
      (interior (Set.Ici (1 : ℝ))) x := by
  rw [interior_Ici] at hx
  exact (hasDerivAt_bregmanPsi (lt_trans zero_lt_one hx)).hasDerivWithinAt

private theorem monotoneOn_bregmanPsi : MonotoneOn bregmanPsi (Set.Ici (1 : ℝ)) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1) continuousOn_bregmanPsi
    (fun _ hx => hasDerivWithinAt_bregmanPsi_Ioi hx) fun x hx =>
      have hx_gt : 1 < x := by rwa [interior_Ici] at hx
      div_nonneg (by linarith [Real.log_le_sub_one_of_pos (lt_trans zero_lt_one hx_gt)])
        (by positivity)

private theorem concaveOn_bregmanPsi : ConcaveOn ℝ (Set.Ici (1 : ℝ)) bregmanPsi := by
  let f' : ℝ → ℝ := fun x => (2 * x - 1 - Real.log x) / (2 * x ^ 2)
  let f'' : ℝ → ℝ := fun x => (Real.log x - x + 1 / 2) / x ^ 3
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici 1) continuousOn_bregmanPsi
    (f' := f') (f'' := f'') (fun _ hx => hasDerivWithinAt_bregmanPsi_Ioi hx)
    (fun x hx => ?_) (fun x hx => ?_)
  · rw [interior_Ici] at hx
    have hx_pos : 0 < x := lt_trans zero_lt_one hx
    have hnum : HasDerivAt (fun t : ℝ => 2 * t - 1 - Real.log t) (2 - x⁻¹) x := by
      refine ((((hasDerivAt_id x).const_mul 2).sub_const 1).sub
        (Real.hasDerivAt_log hx_pos.ne')).congr_deriv ?_
      ring
    have hden : HasDerivAt (fun t : ℝ => 2 * t ^ 2) (4 * x) x := by
      refine ((hasDerivAt_pow 2 x).const_mul 2).congr_deriv ?_
      ring
    have hdiv := hnum.div hden (by positivity)
    refine (hdiv.congr_deriv ?_).hasDerivWithinAt
    dsimp only [f'']
    field_simp [hx_pos.ne']
    ring
  · rw [interior_Ici] at hx
    have hx_pos : 0 < x := lt_trans zero_lt_one hx
    have hlog : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx_pos
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

/-- Smooth Brégman–Jensen upper bound on bipartite perfect matchings: if `α, β` have cardinality
`m ≥ 1` and `∑ a, #{b | Rel a b} ≤ E` with `m ≤ E`, then either the matching count is `0` or its
logarithm is at most `m * bregmanPsi (E / m)`. -/
private theorem card_matchings_eq_zero_or_log_le_bregmanPsi {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (Rel : α → β → Prop) [DecidableRel Rel]
    {m : ℕ} (hm_card : Fintype.card α = m) (hm_pos : 1 ≤ m)
    {E : ℝ} (hsum_le : (∑ a : α, (#{b : β | Rel a b} : ℝ)) ≤ E) :
    #{e : α ≃ β | ∀ a, Rel a (e a)} = 0 ∨
      Real.log (#{e : α ≃ β | ∀ a, Rel a (e a)} : ℝ) ≤ (m : ℝ) * bregmanPsi (E / m) := by
  rcases Nat.eq_zero_or_pos #{e : α ≃ β | ∀ a, Rel a (e a)} with h0 | hpos
  · exact Or.inl h0
  right
  obtain ⟨e₀, he₀⟩ := card_pos.mp hpos
  have he₀_rel : ∀ a, Rel a (e₀ a) := (mem_filter.mp he₀).2
  have hd_ge_one : ∀ a : α, 1 ≤ #{b : β | Rel a b} := fun a =>
    card_pos.mpr ⟨e₀ a, mem_filter.mpr ⟨mem_univ _, he₀_rel a⟩⟩
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hbreg := Equiv.log_card_filter_forall_rel_le_sum Rel
  have hterm_le : ∀ a : α,
      Real.log (#{b : β | Rel a b} : ℕ).factorial / (#{b : β | Rel a b} : ℝ) ≤
        bregmanPsi (#{b : β | Rel a b} : ℝ) :=
    fun a => log_factorial_div_le_bregmanPsi (hd_ge_one a)
  set avg : ℝ := (∑ a : α, (#{b : β | Rel a b} : ℝ)) / m
  have havg_ge_one : 1 ≤ avg := by
    dsimp only [avg]
    rw [one_le_div hm_r]
    calc (m : ℝ) = ∑ _a : α, (1 : ℝ) := by simp [hm_card]
      _ ≤ ∑ a : α, (#{b : β | Rel a b} : ℝ) :=
          sum_le_sum fun a _ => by exact_mod_cast hd_ge_one a
  have havg_le : avg ≤ E / m := div_le_div_of_nonneg_right hsum_le hm_r.le
  have hjensen : (∑ a : α, (1 / (m : ℝ)) * bregmanPsi (#{b : β | Rel a b} : ℝ)) ≤
      bregmanPsi (∑ a : α, (1 / (m : ℝ)) * (#{b : β | Rel a b} : ℝ)) := by
    refine concaveOn_bregmanPsi.le_map_sum (t := univ)
      (fun _ _ => by positivity) ?_ (fun a _ => by rw [Set.mem_Ici]; exact_mod_cast hd_ge_one a)
    simp [hm_card, hm_r.ne']
  have hsum_eq_avg : (∑ a : α, (1 / (m : ℝ)) * (#{b : β | Rel a b} : ℝ)) = avg := by
    rw [← mul_sum, one_div_mul_eq_div]
  rw [hsum_eq_avg, ← mul_sum] at hjensen
  have hsum_psi : ∑ a : α, bregmanPsi (#{b : β | Rel a b} : ℝ) ≤ (m : ℝ) * bregmanPsi avg := by
    have := mul_le_mul_of_nonneg_left hjensen hm_r.le
    rwa [← mul_assoc, mul_one_div_cancel hm_r.ne', one_mul] at this
  calc Real.log (#{e : α ≃ β | ∀ a, Rel a (e a)} : ℝ)
      ≤ ∑ a : α, Real.log (#{b : β | Rel a b} : ℕ).factorial / (#{b : β | Rel a b} : ℝ) := hbreg
    _ ≤ ∑ a : α, bregmanPsi (#{b : β | Rel a b} : ℝ) := sum_le_sum fun a _ => hterm_le a
    _ ≤ (m : ℝ) * bregmanPsi avg := hsum_psi
    _ ≤ (m : ℝ) * bregmanPsi (E / m) :=
        mul_le_mul_of_nonneg_left
          (monotoneOn_bregmanPsi havg_ge_one (havg_ge_one.trans havg_le) havg_le) hm_r.le

open scoped Classical in
private theorem ncard_coordRect_le_slice_prod {n : ℕ} (A : Finset (Fin (n * n)))
    {R' : Set (Fin (n * n) → Bool)} (hrect : IsCoordRect A R')
    {x₀ : Fin (n * n) → Bool} (hx₀R : x₀ ∈ R') :
    R'.ncard ≤
      (univ.filter fun u : Fin (n * n) → Bool => (∀ idx ∉ A, u idx = x₀ idx) ∧ u ∈ R').card *
        (univ.filter fun v : Fin (n * n) → Bool => (∀ idx ∈ A, v idx = x₀ idx) ∧ v ∈ R').card := by
  classical
  obtain ⟨pA, pB, hR_eq, hpA, hpB⟩ := hrect
  let UA := univ.filter fun u => (∀ idx ∉ A, u idx = x₀ idx) ∧ u ∈ R'
  let UB := univ.filter fun v => (∀ idx ∈ A, v idx = x₀ idx) ∧ v ∈ R'
  have hx₀_ab : pA x₀ ∧ pB x₀ := by rwa [hR_eq] at hx₀R
  let toPair : (Fin (n * n) → Bool) → (Fin (n * n) → Bool) × (Fin (n * n) → Bool) :=
    fun z => (fun i => if i ∈ A then z i else x₀ i, fun i => if i ∈ A then x₀ i else z i)
  have hmaps : ∀ z ∈ R', toPair z ∈ ((UA ×ˢ UB : Finset _) : Set _) := by
    intro z hz
    have hz_ab : pA z ∧ pB z := by rwa [hR_eq] at hz
    rw [mem_coe, mem_product]
    refine ⟨mem_filter.mpr ⟨mem_univ _, fun i hi => by simp [toPair, hi], ?_⟩,
      mem_filter.mpr ⟨mem_univ _, fun i hi => by simp [toPair, hi], ?_⟩⟩
    · rw [hR_eq]
      exact ⟨(hpA _ z fun i hi => by simp [toPair, hi]).mpr hz_ab.1,
        (hpB _ x₀ fun i hi => by simp [toPair, hi]).mpr hx₀_ab.2⟩
    · rw [hR_eq]
      exact ⟨(hpA _ x₀ fun i hi => by simp [toPair, hi]).mpr hx₀_ab.1,
        (hpB _ z fun i hi => by simp [toPair, hi]).mpr hz_ab.2⟩
  have hinj : Set.InjOn toPair R' := by
    intro z₁ _ z₂ _ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    ext i
    by_cases hi : i ∈ A
    · simpa [toPair, hi] using congrFun h1 i
    · simpa [toPair, hi] using congrFun h2 i
  calc R'.ncard = (toPair '' R').ncard := hinj.ncard_image.symm
    _ ≤ ((UA ×ˢ UB : Finset _) : Set _).ncard :=
        Set.ncard_le_ncard (by
          rintro _ ⟨z, hz, rfl⟩
          exact hmaps z hz) (Set.toFinite _)
    _ = (UA ×ˢ UB).card := Set.ncard_coe_finset _
    _ = UA.card * UB.card := card_product UA UB

private def juknaCellEmb (n : ℕ) : Fin n × Fin n ↪ Fin (n * n) where
  toFun p := juknaCell p.1.val p.2.val p.1.isLt p.2.isLt
  inj' p₁ p₂ h := by
    have hd := congrArg (fun z : Fin (n * n) => z.val / n) h
    have hm := congrArg (fun z : Fin (n * n) => z.val % n) h
    simp only [juknaCell_div_n, juknaCell_mod_n] at hd hm
    exact Prod.ext (Fin.ext hd) (Fin.ext hm)

open scoped Classical in
private theorem permRect_slice_matching_bound {n : ℕ} {R' : Set (Fin (n * n) → Bool)}
    (hsub : R' ⊆ Set.range (permMatrixOf (n := n)))
    {π₀ : Equiv.Perm (Fin n)} {x₀ : Fin (n * n) → Bool} (hx₀_eq : permMatrixOf π₀ = x₀)
    (S : Finset (Fin (n * n))) :
    let US := univ.filter fun u => (∀ idx ∉ S, u idx = x₀ idx) ∧ u ∈ R'
    let RS : Finset (Fin n) := univ.filter fun i => juknaCellEmb n (i, π₀ i) ∈ S
    let CS : Finset (Fin n) := RS.image π₀
    let RelS : ↥RS → ↥CS → Prop := fun a b => juknaCellEmb n (a.val, b.val) ∈ S
    US.card ≤ #{e : ↥RS ≃ ↥CS | ∀ a, RelS a (e a)} ∧
    (∑ a : ↥RS, (#{b : ↥CS | RelS a b} : ℝ)) ≤ S.card := by
  classical
  intro US RS CS RelS
  have hu_perm : ∀ u ∈ US, ∃ σ : Equiv.Perm (Fin n),
      u = permMatrixOf σ ∧ (∀ i ∉ RS, σ i = π₀ i) ∧
        (∀ i ∈ RS, juknaCellEmb n (i, σ i) ∈ S) := by
    intro u hu
    obtain ⟨_, hu_out, huR⟩ := mem_filter.mp hu
    obtain ⟨σ, rfl⟩ := hsub huR
    have heq_entry : ∀ i j : Fin n, juknaCellEmb n (i, j) ∉ S →
        decide (σ i = j) = decide (π₀ i = j) := fun i j hnotS => by
      have h1 := hu_out _ hnotS
      rw [← hx₀_eq] at h1
      change permMatrixOf σ (juknaCell i.val j.val i.isLt j.isLt) =
        permMatrixOf π₀ (juknaCell i.val j.val i.isLt j.isLt) at h1
      rwa [permMatrixOf_cell, permMatrixOf_cell] at h1
    refine ⟨σ, rfl, fun i hi_notRS => ?_, fun i hi_RS => ?_⟩
    · have h1 := heq_entry i (π₀ i) fun h => hi_notRS (mem_filter.mpr ⟨mem_univ i, h⟩)
      simpa using h1
    · by_contra hnotS
      have hπσ : π₀ i = σ i := by simpa using (heq_entry i (σ i) hnotS).symm
      exact hnotS (hπσ ▸ (mem_filter.mp hi_RS).2)
  choose σOf hσ_eq hσ_out hσ_in using hu_perm
  have hmaps_CS : ∀ (u : Fin (n * n) → Bool) (hu : u ∈ US) (a : ↥RS),
      σOf u hu a.val ∈ CS := by
    intro u hu a
    obtain ⟨j, hj_eq⟩ := π₀.surjective (σOf u hu a.val)
    by_cases hjRS : j ∈ RS
    · exact mem_image.mpr ⟨j, hjRS, hj_eq⟩
    · have hσj := hσ_out u hu j hjRS
      have heq_ij : j = a.val := (σOf u hu).injective (hσj.trans hj_eq)
      exact absurd (heq_ij ▸ a.property) hjRS
  let toEquiv (u : ↥US) : ↥RS ≃ ↥CS := by
    let f : ↥RS → ↥CS := fun a => ⟨σOf u.val u.property a.val, hmaps_CS u.val u.property a⟩
    have hf_inj : Function.Injective f := fun a₁ a₂ h =>
      Subtype.ext ((σOf u.val u.property).injective (congrArg Subtype.val h))
    have hcard_eq : Fintype.card ↥RS = Fintype.card ↥CS := by
      simp only [Fintype.card_coe, CS, card_image_of_injective _ π₀.injective]
    exact Equiv.ofBijective f
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩)
  have hcard_le : US.card ≤ #{e : ↥RS ≃ ↥CS | ∀ a, RelS a (e a)} := by
    rw [← Fintype.card_coe]
    have hinj : Function.Injective (fun u : ↥US =>
        (⟨toEquiv u, mem_filter.mpr ⟨mem_univ _,
          fun a => hσ_in u.val u.property a.val a.property⟩⟩ :
          ↥({e : ↥RS ≃ ↥CS | ∀ a, RelS a (e a)} : Finset _))) := by
      intro u₁ u₂ heq
      have hfeq : toEquiv u₁ = toEquiv u₂ := congrArg Subtype.val heq
      suffices σOf u₁.val u₁.property = σOf u₂.val u₂.property by
        exact Subtype.ext ((hσ_eq u₁.val u₁.property).trans
          (this ▸ (hσ_eq u₂.val u₂.property).symm))
      refine Equiv.ext fun i => ?_
      by_cases hi : i ∈ RS
      · exact congrArg Subtype.val (Equiv.congr_fun hfeq ⟨i, hi⟩)
      · exact (hσ_out u₁.val u₁.property i hi).trans (hσ_out u₂.val u₂.property i hi).symm
    exact (Fintype.card_le_of_injective _ hinj).trans_eq (Fintype.card_coe _)
  have hdeg_sum : (∑ a : ↥RS, (#{b : ↥CS | RelS a b} : ℝ)) ≤ S.card := by
    norm_cast
    let pairEmb : (Σ a : ↥RS, ↥({b : ↥CS | RelS a b} : Finset ↥CS)) ↪ Fin (n * n) :=
      { toFun := fun p => juknaCellEmb n (p.1.val, p.2.val.val)
        inj' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
          have hp := (juknaCellEmb n).injective h
          have ha : a₁ = a₂ := Subtype.ext (congrArg Prod.fst hp)
          subst ha
          exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Subtype.ext (congrArg Prod.snd hp)))) }
    have hsub_S : univ.map pairEmb ⊆ S := by
      intro x hx
      obtain ⟨⟨a, b⟩, _, rfl⟩ := mem_map.mp hx
      exact (mem_filter.mp b.property).2
    have hc := card_le_card hsub_S
    rw [card_map, card_univ, Fintype.card_sigma] at hc
    simpa only [Fintype.card_coe] using hc
  exact ⟨hcard_le, hdeg_sum⟩

private theorem card_equiv_image_perm {n : ℕ} (π₀ : Equiv.Perm (Fin n)) (R : Finset (Fin n)) :
    (univ : Finset (↥R ≃ ↥(R.image π₀))).card = R.card.factorial := by
  rw [card_univ]
  have eqv : ↥R ≃ ↥(R.image π₀) := Fintype.equivOfCardEq
    (by rw [Fintype.card_coe, Fintype.card_coe, card_image_of_injective _ π₀.injective])
  rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl ↥R) eqv.symm),
    Fintype.card_perm, Fintype.card_coe]

open scoped Classical in
private theorem permRect_of_slice_pair {n : ℕ} {R' : Set (Fin (n * n) → Bool)}
    (hR_ne : R'.Nonempty) (hsub : R' ⊆ Set.range (permMatrixOf (n := n)))
    {π₀ : Equiv.Perm (Fin n)} {x₀ : Fin (n * n) → Bool} (hx₀_eq : permMatrixOf π₀ = x₀)
    (S₁ S₂ : Finset (Fin (n * n)))
    (hprod : R'.ncard ≤
      (univ.filter fun u => (∀ idx ∉ S₁, u idx = x₀ idx) ∧ u ∈ R').card *
        (univ.filter fun v => (∀ idx ∉ S₂, v idx = x₀ idx) ∧ v ∈ R').card)
    (hk2 : 2 * (univ.filter fun i => juknaCellEmb n (i, π₀ i) ∈ S₁).card ≤ n)
    (hm_eq : (univ.filter fun i => juknaCellEmb n (i, π₀ i) ∈ S₂).card =
      n - (univ.filter fun i => juknaCellEmb n (i, π₀ i) ∈ S₁).card)
    (hS₂_le : (S₂.card : ℝ) ≤ ((n ^ 2 + 1 : ℕ) : ℝ) / 2) :
    ∃ k : ℕ, 2 * k ≤ n ∧
      ((2 * (n - k) ^ 2 ≤ n ^ 2 + 1 ∧ R'.ncard ≤ k.factorial * (n - k).factorial) ∨
       (n ^ 2 + 1 < 2 * (n - k) ^ 2 ∧
         Real.log (R'.ncard : ℝ) ≤
           Real.log (k.factorial : ℝ) +
             ((n - k : ℕ) : ℝ) * bregmanPsi (((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n - k : ℕ))))) := by
  classical
  let U₁ := univ.filter fun u => (∀ idx ∉ S₁, u idx = x₀ idx) ∧ u ∈ R'
  let U₂ := univ.filter fun v => (∀ idx ∉ S₂, v idx = x₀ idx) ∧ v ∈ R'
  let R₁ := univ.filter fun i => juknaCellEmb n (i, π₀ i) ∈ S₁
  let R₂ := univ.filter fun i => juknaCellEmb n (i, π₀ i) ∈ S₂
  set k := R₁.card
  obtain ⟨hU₁_m, _⟩ := permRect_slice_matching_bound hsub hx₀_eq S₁
  obtain ⟨hU₂_m, hdeg₂⟩ := permRect_slice_matching_bound hsub hx₀_eq S₂
  have hU₁_fact : U₁.card ≤ k.factorial :=
    hU₁_m.trans ((card_le_univ _).trans_eq (card_equiv_image_perm π₀ R₁))
  refine ⟨k, hk2, ?_⟩
  by_cases hsubcase : 2 * (n - k) ^ 2 ≤ n ^ 2 + 1
  · left
    have hU₂_fact : U₂.card ≤ (n - k).factorial :=
      hU₂_m.trans ((card_le_univ _).trans_eq (hm_eq ▸ card_equiv_image_perm π₀ R₂))
    exact ⟨hsubcase, hprod.trans (Nat.mul_le_mul hU₁_fact hU₂_fact)⟩
  · right
    push Not at hsubcase
    refine ⟨hsubcase, ?_⟩
    have hm_pos : 1 ≤ n - k := by
      by_contra hm0
      have hm_z : n - k = 0 := by omega
      rw [hm_z] at hsubcase
      norm_num at hsubcase
    have hcard_R₂ : Fintype.card ↥R₂ = n - k := by rw [Fintype.card_coe, hm_eq]
    have hsum_E : (∑ a : ↥R₂,
        (#{b : ↥(R₂.image π₀) | juknaCellEmb n (a.val, b.val) ∈ S₂} : ℝ)) ≤
          ((n ^ 2 + 1 : ℕ) : ℝ) / 2 := hdeg₂.trans hS₂_le
    have hR_ncard_pos : 0 < R'.ncard := (Set.ncard_pos (Set.toFinite R')).mpr hR_ne
    have hM_ne_zero : #{e : ↥R₂ ≃ ↥(R₂.image π₀) |
        ∀ a, juknaCellEmb n (a.val, (e a).val) ∈ S₂} ≠ 0 := by
      intro hM0
      have hU₂0 : U₂.card = 0 := Nat.eq_zero_of_le_zero (hM0 ▸ hU₂_m)
      have hR0 : R'.ncard = 0 := by
        rw [hU₂0, mul_zero] at hprod
        exact Nat.eq_zero_of_le_zero hprod
      exact hR_ncard_pos.ne' hR0
    have hlog_m := (card_matchings_eq_zero_or_log_le_bregmanPsi
      (fun (a : ↥R₂) (b : ↥(R₂.image π₀)) => juknaCellEmb n (a.val, b.val) ∈ S₂)
      hcard_R₂ hm_pos hsum_E).resolve_left hM_ne_zero
    have hdiv_eq : (((n ^ 2 + 1 : ℕ) : ℝ) / 2) / ((n - k : ℕ) : ℝ) =
        ((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n - k : ℕ)) := by ring
    rw [hdiv_eq] at hlog_m
    calc Real.log (R'.ncard : ℝ)
        ≤ Real.log ((k.factorial : ℝ) *
            (#{e : ↥R₂ ≃ ↥(R₂.image π₀) |
              ∀ a, juknaCellEmb n (a.val, (e a).val) ∈ S₂} : ℝ)) := by
          apply Real.log_le_log (Nat.cast_pos.mpr hR_ncard_pos)
          exact_mod_cast hprod.trans (Nat.mul_le_mul hU₁_fact hU₂_m)
      _ = Real.log (k.factorial : ℝ) +
          Real.log (#{e : ↥R₂ ≃ ↥(R₂.image π₀) |
            ∀ a, juknaCellEmb n (a.val, (e a).val) ∈ S₂} : ℝ) :=
          Real.log_mul (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
            (Nat.cast_ne_zero.mpr hM_ne_zero)
      _ ≤ Real.log (k.factorial : ℝ) +
          ((n - k : ℕ) : ℝ) * bregmanPsi (((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n - k : ℕ))) :=
          add_le_add le_rfl hlog_m

/-- Any `(A, Aᶜ)`-combinatorial rectangle `R'` inside `Set.range (permMatrixOf (n := n))`
(`n ≥ 2`) with `#A = n * n / 2` has either `R'.ncard = 0` or some `k ≤ n / 2` satisfying the
factorial / `bregmanPsi` bound. -/
private theorem ncard_permRect_bound {n : ℕ} (A : Finset (Fin (n * n)))
    (hA_card : A.card = n * n / 2) {R' : Set (Fin (n * n) → Bool)}
    (hrect : IsCoordRect A R') (hsub : R' ⊆ Set.range (permMatrixOf (n := n))) :
    R'.ncard = 0 ∨
      ∃ k : ℕ, 2 * k ≤ n ∧
        ((2 * (n - k) ^ 2 ≤ n ^ 2 + 1 ∧ R'.ncard ≤ k.factorial * (n - k).factorial) ∨
         (n ^ 2 + 1 < 2 * (n - k) ^ 2 ∧
           Real.log (R'.ncard : ℝ) ≤
             Real.log (k.factorial : ℝ) +
               ((n - k : ℕ) : ℝ) * bregmanPsi (((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n - k : ℕ))))) := by
  classical
  by_cases hne : R'.Nonempty
  · right
    obtain ⟨x₀, hx₀R⟩ := hne
    obtain ⟨π₀, hx₀_eq⟩ := hsub hx₀R
    have hR_le_prod := ncard_coordRect_le_slice_prod A hrect hx₀R
    let RA : Finset (Fin n) := univ.filter fun i => juknaCellEmb n (i, π₀ i) ∈ A
    have hcompl_R : (univ.filter fun i => juknaCellEmb n (i, π₀ i) ∈ Aᶜ) = RAᶜ := by
      ext i
      simp [RA]
    have hA_le : (A.card : ℝ) ≤ ((n ^ 2 + 1 : ℕ) : ℝ) / 2 := by
      have h2 : 2 * A.card ≤ n ^ 2 + 1 := by
        rw [hA_card, sq]
        omega
      cast_linarith [h2]
    have hAc_le : ((Aᶜ : Finset (Fin (n * n))).card : ℝ) ≤ ((n ^ 2 + 1 : ℕ) : ℝ) / 2 := by
      have h2 : 2 * (Aᶜ : Finset (Fin (n * n))).card ≤ n ^ 2 + 1 := by
        rw [card_compl, Fintype.card_fin, hA_card, sq]
        omega
      cast_linarith [h2]
    have hUB_eq :
        (univ.filter fun v => (∀ idx ∈ A, v idx = x₀ idx) ∧ v ∈ R') =
          (univ.filter fun v => (∀ idx ∉ Aᶜ, v idx = x₀ idx) ∧ v ∈ R') := by
      ext v
      simp
    rw [hUB_eq] at hR_le_prod
    by_cases hkA : 2 * RA.card ≤ n
    · exact permRect_of_slice_pair ⟨x₀, hx₀R⟩ hsub hx₀_eq A Aᶜ hR_le_prod hkA
        (by rw [hcompl_R, card_compl, Fintype.card_fin]) hAc_le
    · have hkAc : 2 * (RAᶜ : Finset (Fin n)).card ≤ n := by
        rw [card_compl, Fintype.card_fin]
        omega
      refine permRect_of_slice_pair ⟨x₀, hx₀R⟩ hsub hx₀_eq Aᶜ A
        (hR_le_prod.trans_eq (Nat.mul_comm _ _)) (by rwa [hcompl_R]) ?_ hA_le
      have hRA_le : RA.card ≤ n := (card_le_univ RA).trans_eq (Fintype.card_fin n)
      rw [hcompl_R, card_compl, Fintype.card_fin]
      change RA.card = n - (n - RA.card)
      omega
  · left
    rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]

/-! ### Convexity on `[0, 1 / 2]` and rational numerical certificates for `n ≥ 36` -/

private theorem convexOn_entropy_diff :
    ConvexOn ℝ (Set.Icc (0 : ℝ) (1 / 2))
      (fun α => -Real.negMulLog α + Real.negMulLog (1 - α)) := by
  have hcont : ContinuousOn (fun α => -Real.negMulLog α + Real.negMulLog (1 - α))
      (Set.Icc 0 (1 / 2)) := by
    have hc1 : Continuous (fun α : ℝ => -Real.negMulLog α) := Real.continuous_negMulLog.neg
    have hc2 : Continuous (fun α : ℝ => Real.negMulLog (1 - α)) :=
      Real.continuous_negMulLog.comp ((continuous_const (y := (1 : ℝ))).sub continuous_id)
    exact (hc1.add hc2).continuousOn
  let f' : ℝ → ℝ := fun α => Real.log α + Real.log (1 - α) + 2
  let f'' : ℝ → ℝ := fun α => α⁻¹ - (1 - α)⁻¹
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 (1 / 2)) hcont
    (f' := f') (f'' := f'') (fun α hα => ?_) (fun α hα => ?_) (fun α hα => ?_)
  · rw [interior_Icc] at hα
    obtain ⟨h0, h12⟩ := hα
    have hd1 := (Real.hasDerivAt_negMulLog h0.ne').neg
    have hd2 := (Real.hasDerivAt_negMulLog (by linarith : 1 - α ≠ 0)).comp α
      ((hasDerivAt_id α).const_sub 1)
    refine ((hd1.add hd2).congr_deriv ?_).hasDerivWithinAt
    dsimp only [f']; ring
  · rw [interior_Icc] at hα
    obtain ⟨h0, h12⟩ := hα
    have hd1 := Real.hasDerivAt_log h0.ne'
    have hd2 := (Real.hasDerivAt_log (by linarith : 1 - α ≠ 0)).comp α
      ((hasDerivAt_id α).const_sub 1)
    refine (((hd1.add hd2).add_const 2).congr_deriv ?_).hasDerivWithinAt
    dsimp only [f'']; ring
  · rw [interior_Icc] at hα
    obtain ⟨h0, h12⟩ := hα
    dsimp only [f'']
    have hlt : α < 1 - α := by linarith
    have hinv : (1 - α)⁻¹ ≤ α⁻¹ := (inv_le_inv₀ (by linarith) h0).mpr hlt.le
    linarith

private theorem convex_endpoint_max {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hconv : ConvexOn ℝ (Set.Icc 0 b) f) {x : ℝ} (hx0 : 0 ≤ x) (hxb : x ≤ b) :
    f x ≤ max (f 0) (f b) := by
  let t : ℝ := x / b
  have ht0 : 0 ≤ t := div_nonneg hx0 hb.le
  have ht1 : t ≤ 1 := (div_le_one hb).mpr hxb
  have hcomb : (1 - t) • (0 : ℝ) + t • b = x := by
    simp only [smul_eq_mul, mul_zero, zero_add, t]
    exact div_mul_cancel₀ x hb.ne'
  have ha : 0 ≤ 1 - t := by linarith
  have hle := hconv.2 (Set.left_mem_Icc.mpr hb.le) (Set.right_mem_Icc.mpr hb.le)
    ha ht0 (by ring)
  rw [hcomb] at hle
  simp only [smul_eq_mul] at hle
  calc f x ≤ (1 - t) * f 0 + t * f b := hle
    _ ≤ (1 - t) * max (f 0) (f b) + t * max (f 0) (f b) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)
    _ = max (f 0) (f b) := by ring

-- Rational numerical certificates R1–R9 for the finite `n ≥ 36` threshold.
private theorem cert_log_lt_div {x : ℝ} (hx : 0 < x) {p q : ℕ} (hq : 0 < q) (hp : 0 < p)
    (hnum : x ^ q < (271828 / 100000 : ℝ) ^ p) : Real.log x < (p : ℝ) / q := by
  have he : (271828 / 100000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : x ^ q < Real.exp p := by
    calc x ^ q < (271828 / 100000 : ℝ) ^ p := hnum
      _ < (Real.exp 1) ^ p := pow_lt_pow_left₀ he (by norm_num) hp.ne'
      _ = Real.exp p := by
        rw [← Real.exp_natCast_mul]
        norm_num
  have hlog := Real.log_lt_log (pow_pos hx q) hpow
  rw [Real.log_pow, Real.log_exp] at hlog
  exact (lt_div_iff₀ (Nat.cast_pos.mpr hq)).mpr (by linarith)

private theorem cert_log_div_lt_neg_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {p q : ℕ}
    (hq : 0 < q) (hp : 0 < p) (hnum : (2719 / 1000 : ℝ) ^ p < (b / a) ^ q) :
    Real.log (a / b) < -(p : ℝ) / q := by
  have he : Real.exp 1 < 2719 / 1000 := by linarith [Real.exp_one_lt_d9]
  have hpow : Real.exp p < (b / a) ^ q := by
    calc Real.exp p = (Real.exp 1) ^ p := by
          rw [← Real.exp_natCast_mul]
          norm_num
      _ < (2719 / 1000 : ℝ) ^ p := pow_lt_pow_left₀ he (Real.exp_pos 1).le hp.ne'
      _ < (b / a) ^ q := hnum
  have hlog := Real.log_lt_log (Real.exp_pos p) hpow
  rw [Real.log_exp, Real.log_pow, Real.log_div hb.ne' ha.ne'] at hlog
  rw [Real.log_div ha.ne' hb.ne', lt_div_iff₀ (Nat.cast_pos.mpr hq)]
  linarith

private theorem cert_half_log_two_pi : (11 / 12 : ℝ) < 1 / 2 * Real.log (2 * Real.pi) := by
  have he : Real.exp 1 < 2719 / 1000 := by linarith [Real.exp_one_lt_d9]
  have hpi : (6283 / 1000 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_d4]
  have hpow : Real.exp 11 < (2 * Real.pi) ^ 6 := by
    calc Real.exp 11 = (Real.exp 1) ^ 11 := by
          rw [← Real.exp_natCast_mul]
          norm_num
      _ < (2719 / 1000 : ℝ) ^ 11 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by decide)
      _ < (6283 / 1000 : ℝ) ^ 6 := by norm_num
      _ < (2 * Real.pi) ^ 6 := pow_lt_pow_left₀ hpi (by norm_num) (by decide)
  have hlog := Real.log_lt_log (Real.exp_pos 11) hpow
  rw [Real.log_exp, Real.log_pow] at hlog
  cast_linarith [hlog]

private theorem cert_log_36_lt : Real.log 36 < 115 / 32 := by
  simpa using cert_log_lt_div (x := 36) (p := 115) (q := 32) (by norm_num) (by decide) (by decide)
    (by norm_num)

private theorem cert_log_two_bounds : (11 / 16 : ℝ) < Real.log 2 ∧ Real.log 2 < 52 / 75 := by
  refine ⟨?_, ?_⟩
  · have h := cert_log_div_lt_neg_div (a := 1) (b := 2) (p := 11) (q := 16)
      (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num)
    rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at h
    cast_linarith [h]
  · simpa using cert_log_lt_div (x := 2) (p := 52) (q := 75) (by norm_num) (by decide) (by decide)
      (by norm_num)

private theorem cert_log_three_tenths_lt : Real.log (3 / 10 : ℝ) < -6 / 5 := by
  simpa using cert_log_div_lt_neg_div (a := 3) (b := 10) (p := 6) (q := 5)
    (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num)

private theorem cert_log_17_24_lt : Real.log (17 / 24 : ℝ) < -11 / 32 := by
  simpa using cert_log_div_lt_neg_div (a := 17) (b := 24) (p := 11) (q := 32)
    (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num)

private theorem cert_binEntropy_19_65_gt : (157 / 260 : ℝ) < Real.binEntropy (19 / 65) := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
    show (1 : ℝ) - 19 / 65 = 46 / 65 by norm_num]
  have he : Real.exp 1 < 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
  have hpow : Real.exp 157 < ((65 : ℝ) ^ 65 / ((19 : ℝ) ^ 19 * (46 : ℝ) ^ 46)) ^ 4 := by
    calc Real.exp 157 = (Real.exp 1) ^ 157 := by
          rw [← Real.exp_natCast_mul]
          norm_num
      _ < (27183 / 10000 : ℝ) ^ 157 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by decide)
      _ < ((65 : ℝ) ^ 65 / ((19 : ℝ) ^ 19 * (46 : ℝ) ^ 46)) ^ 4 := by norm_num
  have hlog := Real.log_lt_log (Real.exp_pos 157) hpow
  rw [Real.log_exp, Real.log_pow, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have h1 := Real.log_div (by norm_num : (19 : ℝ) ≠ 0) (by norm_num : (65 : ℝ) ≠ 0)
  have h2 := Real.log_div (by norm_num : (46 : ℝ) ≠ 0) (by norm_num : (65 : ℝ) ≠ 0)
  cast_linarith [hlog, h1, h2]

private theorem cert_stirling_ub_of_base {k m ePow kPow : ℕ} {c : ℝ}
    (hk : 1 ≤ k) (hm : 0 < m) (hePow : 0 < ePow)
    (heq : (m : ℝ) * (k : ℝ) - (m : ℝ) * c = ePow)
    (hpowEq : (m : ℝ) * ((k : ℝ) + 1 / 2) = kPow)
    (hnum : (k.factorial : ℝ) ^ m * (2719 / 1000 : ℝ) ^ ePow < (k : ℝ) ^ kPow)
    {d : ℕ} (hd : k ≤ d) :
    Real.log (d.factorial : ℝ) ≤ ((d : ℝ) + 1 / 2) * Real.log d - d + c := by
  have hant : Real.log (Stirling.stirlingSeq d) ≤ Real.log (Stirling.stirlingSeq k) := by
    have h := Stirling.log_stirlingSeq'_antitone (by omega : k - 1 ≤ d - 1)
    simpa only [Function.comp_apply, Nat.succ_eq_add_one, show d - 1 + 1 = d by omega,
      show k - 1 + 1 = k by omega] using h
  have hd_eq := log_factorial_eq_stirling (by omega : 1 ≤ d)
  have hk_eq := log_factorial_eq_stirling hk
  have he : Real.exp 1 < 2719 / 1000 := by linarith [Real.exp_one_lt_d9]
  have hpow : (k.factorial : ℝ) ^ m * Real.exp ePow < (k : ℝ) ^ kPow := by
    have hexp : Real.exp ePow < (2719 / 1000 : ℝ) ^ ePow := by
      calc Real.exp ePow = (Real.exp 1) ^ ePow := by
            rw [← Real.exp_natCast_mul]
            norm_num
        _ < (2719 / 1000 : ℝ) ^ ePow := pow_lt_pow_left₀ he (Real.exp_pos 1).le hePow.ne'
    exact (mul_lt_mul_of_pos_left hexp (by positivity)).trans hnum
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp,
    Real.log_pow] at hlog
  have hbase : Real.log (k.factorial : ℝ) - ((k : ℝ) + 1 / 2) * Real.log k + k < c := by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    rw [← heq, ← hpowEq] at hlog
    nlinarith
  linarith

private theorem cert_stirling_ub_10 {d : ℕ} (hd : 10 ≤ d) :
    Real.log (d.factorial : ℝ) ≤ ((d : ℝ) + 1 / 2) * Real.log d - d + 15 / 16 :=
  cert_stirling_ub_of_base (k := 10) (m := 16) (ePow := 145) (kPow := 168) (c := 15 / 16)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by rw [show ((10 : ℕ).factorial : ℝ) = 3628800 by norm_num]; norm_num) hd

private theorem cert_stirling_ub_3 {d : ℕ} (hd : 3 ≤ d) :
    Real.log (d.factorial : ℝ) ≤ ((d : ℝ) + 1 / 2) * Real.log d - d + 19 / 20 :=
  cert_stirling_ub_of_base (k := 3) (m := 20) (ePow := 41) (kPow := 70) (c := 19 / 20)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by rw [show ((3 : ℕ).factorial : ℝ) = 6 by norm_num]; norm_num) hd

private theorem log_factorial_sub_two_lb {n : ℕ} (hn : 36 ≤ n) :
    (n : ℝ) * Real.log n - n +
      (-3 / 2 * Real.log n + (1 / 2 * Real.log (2 * Real.pi) - 1 / 2380)) ≤
      Real.log ((n - 2).factorial : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by cast_linarith [hn]
  have hn1_pos_sub : (0 : ℝ) < (n : ℝ) - 1 := by cast_linarith [hn]
  have hn2_pos_sub : (0 : ℝ) < (n : ℝ) - 2 := by cast_linarith [hn]
  have hst := Stirling.le_log_factorial_stirling (n := n - 2) (by omega)
  have hcast_n2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hl1 : Real.log ((n : ℝ) / ((n : ℝ) - 1)) ≤ 1 / ((n : ℝ) - 1) := by
    refine (Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos_sub)).trans_eq ?_
    field_simp [hn1_pos_sub.ne']
    ring
  have hl2 : Real.log (((n : ℝ) - 1) / ((n : ℝ) - 2)) ≤ 1 / ((n : ℝ) - 2) := by
    refine (Real.log_le_sub_one_of_pos (div_pos hn1_pos_sub hn2_pos_sub)).trans_eq ?_
    field_simp [hn2_pos_sub.ne']
    ring
  have hlog_diff : Real.log n - Real.log ((n - 2 : ℕ) : ℝ) ≤
      1 / ((n : ℝ) - 1) + 1 / ((n : ℝ) - 2) := by
    rw [hcast_n2, ← Real.log_div hn_pos.ne' hn2_pos_sub.ne']
    have hprod : (n : ℝ) / ((n : ℝ) - 2) =
        ((n : ℝ) / ((n : ℝ) - 1)) * (((n : ℝ) - 1) / ((n : ℝ) - 2)) := by
      field_simp [hn1_pos_sub.ne', hn2_pos_sub.ne']
    rw [hprod, Real.log_mul (div_pos hn_pos hn1_pos_sub).ne'
      (div_pos hn1_pos_sub hn2_pos_sub).ne']
    linarith
  have hrem_prod : ((n : ℝ) - 3 / 2) * (1 / ((n : ℝ) - 1) + 1 / ((n : ℝ) - 2)) ≤
      2 + 1 / 2380 := by
    have hid : ((n : ℝ) - 3 / 2) * (1 / ((n : ℝ) - 1) + 1 / ((n : ℝ) - 2)) =
        2 + 1 / (2 * ((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
      field_simp [hn1_pos_sub.ne', hn2_pos_sub.ne']
      ring
    rw [hid]
    have hden : (2380 : ℝ) ≤ 2 * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by cast_nlinarith [hn]
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2380) hden]
  have hmul_le : ((n : ℝ) - 3 / 2) * (Real.log n - Real.log ((n - 2 : ℕ) : ℝ)) ≤
      2 + 1 / 2380 :=
    (mul_le_mul_of_nonneg_left hlog_diff (by cast_linarith [hn])).trans hrem_prod
  rw [hcast_n2] at hst hmul_le
  linarith

private theorem sqrt_half_plus_inv_sq_bounds {n : ℕ} (hn : 36 ≤ n) :
    let rn : ℝ := ((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2)
    1 / 2 < Real.sqrt rn ∧ Real.sqrt rn ≤ 17 / 24 ∧
      7 / 24 ≤ 1 - Real.sqrt rn ∧ 1 - Real.sqrt rn < 1 / 2 := by
  intro rn
  have hn_pos : (0 : ℝ) < n := by cast_linarith [hn]
  have hsqrt_le : Real.sqrt rn ≤ 17 / 24 := by
    refine (Real.sqrt_le_iff).mpr ⟨by norm_num, ?_⟩
    dsimp only [rn]
    rw [div_le_iff₀ (by positivity)]
    cast_nlinarith [hn]
  have hsqrt_gt_half : 1 / 2 < Real.sqrt rn := by
    refine (Real.lt_sqrt (by norm_num)).mpr ?_
    dsimp only [rn]
    rw [lt_div_iff₀ (by positivity)]
    cast_nlinarith [hn]
  exact ⟨hsqrt_gt_half, hsqrt_le, by linarith, by linarith⟩

private theorem permRect_subcase_2a {n k rcard : ℕ} (hn : 36 ≤ n) (hk2 : 2 * k ≤ n)
    (hsub2a : 2 * (n - k) ^ 2 ≤ n ^ 2 + 1) (hne : 0 < rcard)
    (hR_fact : rcard ≤ k.factorial * (n - k).factorial) :
    let αn : ℝ := 1 - Real.sqrt (((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2))
    Real.log (rcard : ℝ) ≤
      (n : ℝ) * Real.log n - n +
        (-(n : ℝ) * Real.binEntropy αn + Real.log (n / 2 : ℝ) + 15 / 8) := by
  intro αn
  have hn_pos : (0 : ℝ) < n := by cast_linarith [hn]
  set rn : ℝ := ((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2)
  obtain ⟨_, _, hαn_lo, hαn_hi⟩ := sqrt_half_plus_inv_sq_bounds hn
  set m := n - k
  have hsum_km : (k : ℝ) + m = n := by
    dsimp only [m]
    exact_mod_cast Nat.add_sub_of_le (by omega)
  let α : ℝ := (k : ℝ) / n
  have h1_sub_α : 1 - α = (m : ℝ) / n := by
    dsimp only [α]
    field_simp [hn_pos.ne']
    linarith
  have hα_le_half : α ≤ 1 / 2 := by
    dsimp only [α]
    rw [div_le_div_iff₀ hn_pos (by norm_num)]
    cast_linarith [hk2]
  have hk_ge_10 : 10 ≤ k := by
    by_contra hlt10
    have h1 : 2 * (n - 9) ^ 2 ≤ 2 * m ^ 2 :=
      Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 2)
    have h2 : 2 * (n - 9) ^ 2 ≤ n ^ 2 + 1 := h1.trans hsub2a
    zify [show 9 ≤ n by omega] at h2
    have hn_z : (36 : ℤ) ≤ n := by omega
    nlinarith
  have hα_ge_αn : αn ≤ α := by
    have hsq : (1 - α) ^ 2 ≤ rn := by
      rw [h1_sub_α, div_pow]
      dsimp only [rn]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      cast_nlinarith [hsub2a]
    have hle_sqrt : 1 - α ≤ Real.sqrt rn := Real.le_sqrt_of_sq_le hsq
    dsimp only [αn]
    linarith
  have hH_mono : Real.binEntropy αn ≤ Real.binEntropy α :=
    Real.binEntropy_strictMonoOn.monotoneOn
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hα_ge_αn
  have hk_ub := cert_stirling_ub_10 hk_ge_10
  have hm_ub := cert_stirling_ub_10 (by omega : 10 ≤ m)
  have hkm_prod : (k : ℝ) * m ≤ (n : ℝ) ^ 2 / 4 := by
    nlinarith [sq_nonneg ((k : ℝ) - m)]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hhalf_logs : 1 / 2 * Real.log k + 1 / 2 * Real.log m ≤ Real.log (n / 2 : ℝ) := by
    have h1 : 1 / 2 * (Real.log k + Real.log m) = 1 / 2 * Real.log ((k : ℝ) * m) := by
      rw [Real.log_mul hk_pos.ne' hm_pos.ne']
    have h2 : Real.log ((k : ℝ) * m) ≤ Real.log ((n / 2 : ℝ) ^ 2) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_pow] at h2
    cast_linarith [h1, h2]
  have hmain_ent : (k : ℝ) * Real.log k + (m : ℝ) * Real.log m =
      (n : ℝ) * Real.log n - (n : ℝ) * Real.binEntropy α := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
      Real.log_div hk_pos.ne' hn_pos.ne', h1_sub_α, Real.log_div hm_pos.ne' hn_pos.ne']
    dsimp only [α]
    field_simp [hn_pos.ne']
    rw [← hsum_km]
    ring
  have hlog_R : Real.log (rcard : ℝ) ≤
      Real.log (k.factorial : ℝ) + Real.log (m.factorial : ℝ) := by
    rw [← Real.log_mul (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]
    exact Real.log_le_log (Nat.cast_pos.mpr hne) (by exact_mod_cast hR_fact)
  have hnH : (n : ℝ) * Real.binEntropy αn ≤ (n : ℝ) * Real.binEntropy α :=
    mul_le_mul_of_nonneg_left hH_mono hn_pos.le
  linarith

private theorem permRect_subcase_2b_convex {n : ℕ} (hn : 36 ≤ n) {α : ℝ}
    (hα_nonneg : 0 ≤ α)
    (hα_le_αn : α ≤ 1 - Real.sqrt (((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2))) :
    let rn : ℝ := ((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2)
    let αn : ℝ := 1 - Real.sqrt rn
    let bErr : ℝ := Real.log n - 11 / 32 + 2
    (n : ℝ) * (-Real.negMulLog α + Real.negMulLog (1 - α) + (1 - α) * Real.log rn) +
      bErr * (1 - α) ^ 2 ≤
      max ((n : ℝ) * Real.log rn + bErr) (-(n : ℝ) * Real.binEntropy αn + rn * bErr) := by
  intro rn αn bErr
  have hn_pos : (0 : ℝ) < n := by cast_linarith [hn]
  have hrn_pos : 0 < rn := by positivity
  obtain ⟨_, _, hαn_lo, hαn_hi⟩ := sqrt_half_plus_inv_sq_bounds hn
  have h1_sub_αn_sq : (1 - αn) ^ 2 = rn := by
    have h1 : 1 - αn = Real.sqrt rn := by
      dsimp only [αn]
      ring
    rw [h1, Real.sq_sqrt hrn_pos.le]
  have hbErr_nonneg : 0 ≤ bErr := by
    dsimp only [bErr]
    have h2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by cast_linarith [hn])
    linarith [cert_log_two_bounds.1]
  let g : ℝ → ℝ := fun t =>
    (n : ℝ) * (-Real.negMulLog t + Real.negMulLog (1 - t) + (1 - t) * Real.log rn) +
      bErr * (1 - t) ^ 2
  have hg_conv : ConvexOn ℝ (Set.Icc 0 αn) g := by
    have hc_ent := convexOn_entropy_diff.subset (Set.Icc_subset_Icc_right hαn_hi.le)
      (convex_Icc 0 αn)
    have hc_lin : ConvexOn ℝ (Set.Icc 0 αn) (fun t => (1 - t) * Real.log rn) := by
      refine ⟨convex_Icc 0 αn, fun x _ y _ a b _ _ hab => ?_⟩
      simp only [smul_eq_mul]
      linear_combination -Real.log rn * hab
    have hc_sq : ConvexOn ℝ (Set.Icc 0 αn) (fun t => (1 - t) ^ 2) := by
      refine ⟨convex_Icc 0 αn, fun x _ y _ a b ha hb hab => ?_⟩
      simp only [smul_eq_mul]
      have hid : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by linear_combination -hab
      rw [hid]
      have hb_eq : b = 1 - a := by linarith
      have hdiff : a * (1 - x) ^ 2 + b * (1 - y) ^ 2 - (a * (1 - x) + b * (1 - y)) ^ 2 =
          a * b * (x - y) ^ 2 := by
        rw [hb_eq]
        ring
      linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
    exact ((hc_ent.add hc_lin).smul hn_pos.le).add (hc_sq.smul hbErr_nonneg)
  have hg_le := convex_endpoint_max (by linarith) hg_conv hα_nonneg hα_le_αn
  have hg0 : g 0 = (n : ℝ) * Real.log rn + bErr := by
    dsimp only [g]
    simp [Real.negMulLog]
  have hgan : g αn = -(n : ℝ) * Real.binEntropy αn + rn * bErr := by
    dsimp only [g]
    have hlog_rn : Real.log rn = 2 * Real.log (1 - αn) := by
      rw [← h1_sub_αn_sq, Real.log_pow]
      norm_num
    have hent : -Real.negMulLog αn + Real.negMulLog (1 - αn) +
        (1 - αn) * (2 * Real.log (1 - αn)) = -Real.binEntropy αn := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
      ring
    rw [hlog_rn, hent, h1_sub_αn_sq]
    ring
  rw [hg0, hgan] at hg_le
  exact hg_le

private theorem permRect_subcase_2b_k_fac_ub {n k : ℕ} (hn : 36 ≤ n) (hk2 : 2 * k ≤ n)
    (hsub2b : n ^ 2 + 1 < 2 * (n - k) ^ 2) :
    Real.log (k.factorial : ℝ) ≤
      (k : ℝ) * Real.log k - k + (1 / 2 * Real.log n - 3 / 5 + 19 / 20) := by
  have hn_pos : (0 : ℝ) < n := by cast_linarith [hn]
  set m := n - k
  have hsum_km : (k : ℝ) + m = n := by
    dsimp only [m]
    exact_mod_cast Nat.add_sub_of_le (by omega)
  have hk_le_310 : (k : ℝ) ≤ (3 / 10 : ℝ) * n := by
    by_contra hgt
    have hm_lt : (m : ℝ) < (7 / 10 : ℝ) * n := by linarith
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    cast_nlinarith [hsub2b, hm_lt, hm_nn]
  have hkErr_ge : (39 / 20 : ℝ) < 1 / 2 * Real.log n - 3 / 5 + 19 / 20 := by
    have hl2 := cert_log_two_bounds.1
    have h32 : (2 : ℝ) ^ 5 ≤ n := by
      norm_num
      cast_linarith [hn]
    have hl32 : Real.log ((2 : ℝ) ^ 5) ≤ Real.log n := Real.log_le_log (by positivity) h32
    rw [Real.log_pow] at hl32
    cast_linarith [hl2, hl32]
  rcases k with _ | _ | _ | k'
  · simp only [Nat.factorial_zero, Nat.cast_one, Real.log_one, Nat.cast_zero, zero_mul, sub_zero]
    linarith
  · norm_num
    linarith
  · have hf2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
    rw [hf2]
    cast_linarith [cert_log_two_bounds.1, hkErr_ge]
  · have hub3 := cert_stirling_ub_3 (by omega : 3 ≤ k' + 3)
    have hk_pos : (0 : ℝ) < (k' + 3 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hlog_k_le : Real.log (k' + 3 : ℕ) ≤ Real.log n - 6 / 5 := by
      calc Real.log (k' + 3 : ℕ) ≤ Real.log ((3 / 10 : ℝ) * n) :=
            Real.log_le_log hk_pos hk_le_310
        _ = Real.log (3 / 10 : ℝ) + Real.log n := Real.log_mul (by norm_num) hn_pos.ne'
        _ ≤ -6 / 5 + Real.log n := by linarith [cert_log_three_tenths_lt]
        _ = Real.log n - 6 / 5 := by ring
    linarith

private theorem permRect_subcase_2b_main_id {n k : ℕ} (hn : 36 ≤ n) (hk2 : 2 * k ≤ n) :
    let m := n - k
    let α : ℝ := (k : ℝ) / n
    let rn : ℝ := ((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2)
    let X : ℝ := ((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (m : ℝ))
    (k : ℝ) * Real.log k - k + (m : ℝ) * (Real.log X - 1) =
      (n : ℝ) * Real.log n - n +
        (n : ℝ) * (-Real.negMulLog α + Real.negMulLog (1 - α) + (1 - α) * Real.log rn) := by
  intro m α rn X
  have hn_pos : (0 : ℝ) < n := by cast_linarith [hn]
  have hrn_pos : 0 < rn := by positivity
  have hsum_km : (k : ℝ) + m = n := by
    dsimp only [m]
    exact_mod_cast Nat.add_sub_of_le (by omega)
  have h1_sub_α : 1 - α = (m : ℝ) / n := by
    dsimp only [α]
    field_simp [hn_pos.ne']
    linarith
  have hm_eq : (m : ℝ) = (1 - α) * n := by rw [h1_sub_α, div_mul_cancel₀ _ hn_pos.ne']
  have hk_eq : (k : ℝ) = α * n := by
    dsimp only [α]
    rw [div_mul_cancel₀ _ hn_pos.ne']
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h1α_pos : 0 < 1 - α := by
    rw [h1_sub_α]
    positivity
  have hlog_X : Real.log X = Real.log rn + Real.log n - Real.log (1 - α) := by
    have hX_eq : X = rn * n / (1 - α) := by
      dsimp only [X, rn]
      rw [hm_eq]
      field_simp [hn_pos.ne', h1α_pos.ne']
    rw [hX_eq, Real.log_div (by positivity) h1α_pos.ne', Real.log_mul hrn_pos.ne' hn_pos.ne']
  rw [Real.negMulLog, Real.negMulLog, hlog_X]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.cast_zero, zero_mul, sub_zero, α, zero_div, neg_zero, zero_add]
    dsimp only [m]
    rw [Nat.sub_zero]
    ring
  · have hα_pos : 0 < α := by
      dsimp only [α]
      have : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      positivity
    have hlog_k : Real.log k = Real.log α + Real.log n := by
      rw [hk_eq, Real.log_mul hα_pos.ne' hn_pos.ne']
    rw [hlog_k, hk_eq, hm_eq]
    ring

private theorem permRect_subcase_2b {n k rcard : ℕ} (hn : 36 ≤ n) (hk2 : 2 * k ≤ n)
    (hsub2b : n ^ 2 + 1 < 2 * (n - k) ^ 2)
    (hR_psi : Real.log (rcard : ℝ) ≤
      Real.log (k.factorial : ℝ) +
        ((n - k : ℕ) : ℝ) * bregmanPsi (((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n - k : ℕ)))) :
    let αn : ℝ := 1 - Real.sqrt (((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2))
    let bErr : ℝ := Real.log n - 11 / 32 + 2
    let kErr : ℝ := 1 / 2 * Real.log n - 3 / 5 + 19 / 20
    let F0 : ℝ := (n : ℝ) * Real.log (((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2)) + bErr
    let Fan : ℝ := -(n : ℝ) * Real.binEntropy αn +
      (((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2)) * bErr
    Real.log (rcard : ℝ) ≤ (n : ℝ) * Real.log n - n + (max F0 Fan + kErr) := by
  intro αn bErr kErr F0 Fan
  have hn_pos : (0 : ℝ) < n := by cast_linarith [hn]
  set rn : ℝ := ((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2)
  have hrn_pos : 0 < rn := by positivity
  obtain ⟨_, hsqrt_le, _, _⟩ := sqrt_half_plus_inv_sq_bounds hn
  set m := n - k
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hsum_km : (k : ℝ) + m = n := by
    dsimp only [m]
    exact_mod_cast Nat.add_sub_of_le (by omega)
  let α : ℝ := (k : ℝ) / n
  have h1_sub_α : 1 - α = (m : ℝ) / n := by
    dsimp only [α]
    field_simp [hn_pos.ne']
    linarith
  have hα_le_αn : α ≤ αn := by
    have hsq : rn ≤ (1 - α) ^ 2 := by
      rw [h1_sub_α, div_pow]
      dsimp only [rn]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      cast_nlinarith [hsub2b]
    have hsqrt_le_1α : Real.sqrt rn ≤ 1 - α :=
      (Real.sqrt_le_iff).mpr ⟨by rw [h1_sub_α]; positivity, hsq⟩
    dsimp only [αn]
    linarith
  have hk_fac_ub := permRect_subcase_2b_k_fac_ub hn hk2 hsub2b
  set X : ℝ := ((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (m : ℝ))
  have hX_pos : 0 < X := by positivity
  have hX_le_17_24 : X ≤ (17 / 24 : ℝ) * n := by
    have hsq : X ^ 2 ≤ ((n ^ 2 + 1 : ℕ) : ℝ) / 2 := by
      dsimp only [X]
      rw [div_pow, div_le_div_iff₀ (by positivity) (by norm_num)]
      have hc_pos : (0 : ℝ) < (n ^ 2 + 1 : ℕ) := by positivity
      cast_nlinarith [hsub2b, hc_pos]
    have h1 : Real.sqrt (((n ^ 2 + 1 : ℕ) : ℝ) / 2) = Real.sqrt rn * n := by
      have hid : ((n ^ 2 + 1 : ℕ) : ℝ) / 2 = rn * (n : ℝ) ^ 2 := by
        dsimp only [rn]
        field_simp [hn_pos.ne']
      rw [hid, Real.sqrt_mul hrn_pos.le, Real.sqrt_sq hn_pos.le]
    exact (Real.le_sqrt_of_sq_le hsq).trans (h1 ▸ mul_le_mul_of_nonneg_right hsqrt_le hn_pos.le)
  have hlog_X_le : Real.log X ≤ Real.log n - 11 / 32 := by
    calc Real.log X ≤ Real.log ((17 / 24 : ℝ) * n) := Real.log_le_log hX_pos hX_le_17_24
      _ = Real.log (17 / 24 : ℝ) + Real.log n := Real.log_mul (by norm_num) hn_pos.ne'
      _ ≤ -11 / 32 + Real.log n := by linarith [cert_log_17_24_lt]
      _ = Real.log n - 11 / 32 := by ring
  have hbErr_nonneg : 0 ≤ bErr := by
    dsimp only [bErr]
    have h2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by cast_linarith [hn])
    linarith [cert_log_two_bounds.1]
  have hm_div_X : (m : ℝ) / X ≤ 2 * (1 - α) ^ 2 := by
    dsimp only [X]
    rw [h1_sub_α, div_pow, div_div_eq_mul_div,
      show (2 : ℝ) * ((m : ℝ) ^ 2 / (n : ℝ) ^ 2) = (2 * (m : ℝ) ^ 2) / (n : ℝ) ^ 2 by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    cast_nlinarith [sq_nonneg (m : ℝ)]
  have hpsi_err : (m : ℝ) * ((1 / 2 * Real.log X + 1) / X) ≤ bErr * (1 - α) ^ 2 := by
    have hnum_le : 1 / 2 * Real.log X + 1 ≤ 1 / 2 * bErr := by
      dsimp only [bErr]
      linarith
    by_cases hnum_pos : 0 ≤ 1 / 2 * Real.log X + 1
    · calc (m : ℝ) * ((1 / 2 * Real.log X + 1) / X)
          = ((m : ℝ) / X) * (1 / 2 * Real.log X + 1) := by ring
        _ ≤ (2 * (1 - α) ^ 2) * (1 / 2 * bErr) :=
            mul_le_mul hm_div_X hnum_le hnum_pos (by positivity)
        _ = bErr * (1 - α) ^ 2 := by ring
    · have hneg : (m : ℝ) * ((1 / 2 * Real.log X + 1) / X) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hm_pos.le
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hX_pos.le)
      exact hneg.trans (mul_nonneg hbErr_nonneg (sq_nonneg _))
  have hconv := permRect_subcase_2b_convex hn (by dsimp only [α]; positivity) hα_le_αn
  have hmain_id := permRect_subcase_2b_main_id hn hk2
  have hpsi_split : (m : ℝ) * bregmanPsi X =
      (m : ℝ) * (Real.log X - 1) + (m : ℝ) * ((1 / 2 * Real.log X + 1) / X) := by
    unfold bregmanPsi
    ring
  have hX_def : ((n - k : ℕ) : ℝ) * bregmanPsi (((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n - k : ℕ))) =
      (m : ℝ) * bregmanPsi X := rfl
  rw [hX_def, hpsi_split] at hR_psi
  dsimp only [F0, Fan, αn, bErr, kErr, rn] at hconv hmain_id hk_fac_ub hpsi_err ⊢
  linarith

/-- Unified logarithmic gap between `(n - 2)!` and any `(n * n / 2)`-rectangle inside
`Set.range (permMatrixOf (n := n))` for all `n ≥ 36`. -/
private theorem log_factorial_sub_two_sub_log_permRect {n : ℕ} (hn : 36 ≤ n)
    (A : Finset (Fin (n * n))) (hA : A.card = n * n / 2) {R' : Set (Fin (n * n) → Bool)}
    (hrect : IsCoordRect A R') (hsub : R' ⊆ Set.range (permMatrixOf (n := n)))
    (hne : 0 < R'.ncard) :
    let αn : ℝ := 1 - Real.sqrt (((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2))
    let bErr : ℝ := Real.log n - 11 / 32 + 2
    let kErr : ℝ := 1 / 2 * Real.log n - 3 / 5 + 19 / 20
    let ub2a : ℝ := -(n : ℝ) * Real.binEntropy αn + Real.log (n / 2 : ℝ) + 15 / 8
    let F0 : ℝ := (n : ℝ) * Real.log (((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2)) + bErr
    let Fan : ℝ := -(n : ℝ) * Real.binEntropy αn +
      (((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2)) * bErr
    let ub2b : ℝ := max F0 Fan + kErr
    Real.log ((n - 2).factorial : ℝ) - Real.log (R'.ncard : ℝ) ≥
      (-3 / 2 * Real.log n + (1 / 2 * Real.log (2 * Real.pi) - 1 / 2380)) - max ub2a ub2b := by
  intro αn bErr kErr ub2a F0 Fan ub2b
  have hW_lb := log_factorial_sub_two_lb hn
  obtain ⟨k, hk2, hcases⟩ := (ncard_permRect_bound A hA hrect hsub).resolve_left hne.ne'
  have hR_ub : Real.log (R'.ncard : ℝ) ≤ (n : ℝ) * Real.log n - n + max ub2a ub2b := by
    rcases hcases with ⟨hsub2a, hR_fact⟩ | ⟨hsub2b, hR_psi⟩
    · have h2a := permRect_subcase_2a hn hk2 hsub2a hne hR_fact
      have hle := le_max_left ub2a ub2b
      dsimp only [ub2a, ub2b, F0, Fan, αn, bErr, kErr] at h2a hle ⊢
      linarith
    · have h2b := permRect_subcase_2b hn hk2 hsub2b hR_psi
      have hle := le_max_right ub2a ub2b
      dsimp only [ub2a, ub2b, F0, Fan, αn, bErr, kErr] at h2b hle ⊢
      linarith
  linarith

private theorem ncard_le_sum_of_subset_iUnion {M t : ℕ} {W : Set (Fin M → Bool)}
    {R : Fin t → Set (Fin M → Bool)} (hcover : W ⊆ ⋃ r, R r) :
    W.ncard ≤ ∑ r : Fin t, (R r).ncard := by
  classical
  have hsub : W.toFinset ⊆ univ.biUnion fun r : Fin t => (R r).toFinset := by
    intro x hx
    rw [Set.mem_toFinset] at hx
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp (hcover hx)
    exact mem_biUnion.mpr ⟨r, mem_univ r, Set.mem_toFinset.mpr hr⟩
  calc W.ncard = W.toFinset.card := Set.ncard_eq_toFinset_card' W
    _ ≤ (univ.biUnion fun r : Fin t => (R r).toFinset).card := card_le_card hsub
    _ ≤ ∑ r : Fin t, (R r).toFinset.card := card_biUnion_le
    _ = ∑ r : Fin t, (R r).ncard :=
        sum_congr rfl fun r _ => (Set.ncard_eq_toFinset_card' (R r)).symm

private theorem exists_not_accepts_of_outDegOneHam {n s : ℕ} (hn : 2 ≤ n)
    {P : NBP (Fin (n * n)) Bool s}
    (hcomp : ∀ x, P.Accepts x ↔ outDegOneHamMatrix n x = true) :
    ∃ y, ¬ P.Accepts y := by
  refine ⟨fun _ => false, ?_⟩
  rw [hcomp, outDegOneHamMatrix_eq_of_two_le hn]
  have hru0 : hamRowUnique n (fun _ => false) 0 = none := by
    unfold hamRowUnique
    have hf : (List.range n).filter (fun j => hamEntry n (fun _ => false) 0 j) = [] := by
      rw [List.filter_eq_nil_iff]
      intro j _
      simp [hamEntry]
    rw [hf]
  have hsplit : List.range (n - 1) = 0 :: List.Ico 1 (n - 1) := by
    rw [← List.Ico.zero_bot, List.Ico.eq_cons (by omega)]
  rw [hsplit, List.foldl_cons]
  simp only [hamStep, hru0]
  have hfn : ∀ l : List ℕ, l.foldl (hamStep n (fun _ => false)) none = none := fun l => by
    induction l with
    | nil => rfl
    | cons _ _ ih => exact ih
  rw [hfn]
  simp

private theorem log_half_plus_inv_sq_le {n : ℕ} (hn : 1 ≤ n) :
    Real.log (((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2)) ≤ -Real.log 2 + 1 / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hid : ((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2) =
      (2 : ℝ)⁻¹ * (1 + 1 / (n : ℝ) ^ 2) := by
    push_cast
    field_simp [hn_pos.ne']
  rw [hid, Real.log_mul (by norm_num) (by positivity), Real.log_inv]
  have h1 : Real.log (1 + 1 / (n : ℝ) ^ 2) ≤ 1 / (n : ℝ) ^ 2 := by
    simpa using Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (n : ℝ) ^ 2)
  linarith

private theorem two_pow_half_gap_gt {n : ℕ} (hn : 36 ≤ n) (A : Finset (Fin (n * n)))
    (hA : A.card = n * n / 2) {R' : Set (Fin (n * n) → Bool)}
    (hrect : IsCoordRect A R') (hsub : R' ⊆ Set.range (permMatrixOf (n := n)))
    (hne : 0 < R'.ncard) :
    ((n / 2 : ℕ) : ℝ) * Real.log 2 <
      Real.log ((n - 2).factorial : ℝ) - Real.log (R'.ncard : ℝ) := by
  have hgap := log_factorial_sub_two_sub_log_permRect hn A hA hrect hsub hne
  dsimp only at hgap
  set αn : ℝ := 1 - Real.sqrt (((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2))
  have hn_pos : (0 : ℝ) < n := by cast_linarith [hn]
  have hαn_ge : (19 / 65 : ℝ) ≤ αn := by
    have hsq : ((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2) ≤ (46 / 65 : ℝ) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      cast_nlinarith [hn]
    have hle_s : Real.sqrt (((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2)) ≤ 46 / 65 :=
      (Real.sqrt_le_iff).mpr ⟨by norm_num, hsq⟩
    dsimp only [αn]
    linarith
  obtain ⟨_, _, _, hαn_hi⟩ := sqrt_half_plus_inv_sq_bounds hn
  have hH_gt : (157 / 260 : ℝ) < Real.binEntropy αn :=
    lt_of_lt_of_le cert_binEntropy_19_65_gt
      (Real.binEntropy_strictMonoOn.monotoneOn ⟨by norm_num, by norm_num⟩
        ⟨by linarith, by linarith⟩ hαn_ge)
  have hlog_n_lt : Real.log n < 83 / 32 + (n : ℝ) / 36 := by
    have hdiv : Real.log ((n : ℝ) / 36) ≤ (n : ℝ) / 36 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hn_pos.ne' (by norm_num)] at hdiv
    linarith [cert_log_36_lt]
  have hlog_n2 : Real.log (n / 2 : ℝ) = Real.log n - Real.log 2 :=
    Real.log_div hn_pos.ne' two_ne_zero
  have hrn_le_36 : ((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2) ≤ 1297 / 2592 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    cast_nlinarith [hn]
  have hlog_rn_le : Real.log (((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2)) ≤
      -11 / 16 + 1 / 1296 := by
    have h1 := log_half_plus_inv_sq_le (by omega : 1 ≤ n)
    have h2 : 1 / (n : ℝ) ^ 2 ≤ 1 / 1296 :=
      one_div_le_one_div_of_le (by norm_num) (by cast_nlinarith [hn])
    linarith [cert_log_two_bounds.1]
  have hbErr_nonneg : 0 ≤ Real.log n - 11 / 32 + 2 := by
    have h2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by cast_linarith [hn])
    linarith [cert_log_two_bounds.1]
  set logHi : ℝ := 83 / 32 + (n : ℝ) / 36
  have hn_H : (157 / 260 : ℝ) * n < (n : ℝ) * Real.binEntropy αn := by
    have := mul_lt_mul_of_pos_left hH_gt hn_pos
    linarith
  have hub2a_lin : -(n : ℝ) * Real.binEntropy αn + Real.log (n / 2 : ℝ) + 15 / 8 <
      -(157 / 260) * n + logHi - 11 / 16 + 15 / 8 := by
    rw [hlog_n2]
    linarith [cert_log_two_bounds.1]
  have hF0_lin : (n : ℝ) * Real.log (((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2)) +
      (Real.log n - 11 / 32 + 2) <
      (-11 / 16 + 1 / 1296) * n + (logHi + 53 / 32) := by
    have := mul_le_mul_of_nonneg_left hlog_rn_le hn_pos.le
    linarith
  have hFan_lin : -(n : ℝ) * Real.binEntropy αn +
      (((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2)) * (Real.log n - 11 / 32 + 2) <
      -(157 / 260) * n + (1297 / 2592) * (logHi + 53 / 32) := by
    have hp1 : (((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2)) * (Real.log n - 11 / 32 + 2) ≤
        (1297 / 2592) * (logHi + 53 / 32) :=
      mul_le_mul hrn_le_36 (by linarith) hbErr_nonneg (by norm_num)
    linarith
  have hmax_lt : max (-(n : ℝ) * Real.binEntropy αn + Real.log (n / 2 : ℝ) + 15 / 8)
      (max ((n : ℝ) * Real.log (((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2)) +
          (Real.log n - 11 / 32 + 2))
        (-(n : ℝ) * Real.binEntropy αn +
          (((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2)) * (Real.log n - 11 / 32 + 2)) +
        (1 / 2 * Real.log n - 3 / 5 + 19 / 20)) <
      -3 / 2 * logHi + (11 / 12 - 1 / 2380) - ((n : ℝ) / 2) * (52 / 75) := by
    apply max_lt
    · refine hub2a_lin.trans_le ?_
      dsimp only [logHi]
      cast_linarith [hn]
    · have hm2 : max ((n : ℝ) * Real.log (((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2)) +
            (Real.log n - 11 / 32 + 2))
          (-(n : ℝ) * Real.binEntropy αn +
            (((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2)) * (Real.log n - 11 / 32 + 2)) <
          -(157 / 260) * n + (1297 / 2592) * (logHi + 53 / 32) := by
        apply max_lt _ hFan_lin
        refine hF0_lin.trans_le ?_
        dsimp only [logHi]
        cast_linarith [hn]
      have hk_hi : 1 / 2 * Real.log n - 3 / 5 + 19 / 20 < 1 / 2 * logHi + 7 / 20 := by
        linarith
      dsimp only [logHi] at hm2 hk_hi ⊢
      cast_linarith [hn, hm2, hk_hi]
  have hfloor_le : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
    have h2 : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
    cast_linarith [h2]
  have hprod_le : ((n / 2 : ℕ) : ℝ) * Real.log 2 ≤ ((n : ℝ) / 2) * (52 / 75) :=
    mul_le_mul hfloor_le cert_log_two_bounds.2.le (Real.log_nonneg (by norm_num)) (by positivity)
  linarith [cert_half_log_two_pi]

private theorem exists_permMatrix_rect_cover_of_outDegOneHam {n s : ℕ} (hn : 2 ≤ n)
    (P : NBP (Fin (n * n)) Bool s) (hread : P.IsReadK 1)
    (hcomp : ∀ x, P.Accepts x ↔ outDegOneHamMatrix n x = true) :
    ∃ (t : ℕ) (A : Fin t → Finset (Fin (n * n))) (R' : Fin t → Set (Fin (n * n) → Bool)),
      t ≤ P.wireCount ∧
      (∀ r, (A r).card = n * n / 2) ∧
      (∀ r, IsCoordRect (A r) (R' r)) ∧
      (∀ r, R' r ⊆ Set.range (permMatrixOf (n := n))) ∧
      {x | outDegOneHamMatrix n x = true}.ncard ≤ ∑ r : Fin t, (R' r).ncard := by
  have hrej := exists_not_accepts_of_outDegOneHam hn hcomp
  obtain ⟨t, A, R, ht_le, hA_card, hrect, hsub_P, hcover⟩ :=
    exists_exactHalf_rect_cover_of_isReadOne (by nlinarith : 2 ≤ n * n) P hread hrej
  have hW_eq : {x | P.Accepts x} = {x | outDegOneHamMatrix n x = true} := Set.ext hcomp
  rw [hW_eq] at hsub_P hcover
  refine ⟨t, A, fun r => flipLastZero hn '' R r, ht_le, hA_card,
    fun r => isCoordRect_image_flipLastZero hn (A r) (hrect r),
    fun r _ ⟨_, hx, h⟩ => h ▸ flipLastZero_mem_range_permMatrixOf hn (hsub_P r hx), ?_⟩
  have hncard : ∀ r : Fin t, (flipLastZero hn '' R r).ncard = (R r).ncard := fun r =>
    Set.ncard_image_of_injective (R r) (flipLastZero_involutive hn).injective
  simpa only [hncard] using ncard_le_sum_of_subset_iUnion hcover

/-- Concrete finite-`n` syntactic read-once `NBP` lower bound `2 ^ (n / 2) ≤ P.wireCount` for all
`n ≥ 36`. -/
private theorem two_pow_half_le_wireCount_outDegOneHam {n s : ℕ} (hn : 36 ≤ n)
    (P : NBP (Fin (n * n)) Bool s) (hread : P.IsReadK 1)
    (hcomp : ∀ x, P.Accepts x ↔ outDegOneHamMatrix n x = true) :
    2 ^ (n / 2) ≤ P.wireCount := by
  obtain ⟨t, A, R', ht_le, hA_card, hrect, hsub, hW_union⟩ :=
    exists_permMatrix_rect_cover_of_outDegOneHam (by omega) P hread hcomp
  let W : Set (Fin (n * n) → Bool) := {x | outDegOneHamMatrix n x = true}
  have hrect_small : ∀ r : Fin t, 2 ^ (n / 2) * (R' r).ncard ≤ W.ncard := by
    intro r
    rcases Nat.eq_zero_or_pos (R' r).ncard with h0 | hpos
    · rw [h0, mul_zero]
      exact Nat.zero_le _
    have hgap_gt := two_pow_half_gap_gt hn (A r) (hA_card r) (hrect r) (hsub r) hpos
    have hexp := Real.exp_lt_exp.mpr hgap_gt
    have hpow2 : Real.exp (((n / 2 : ℕ) : ℝ) * Real.log 2) = (2 : ℝ) ^ (n / 2) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log two_pos, Real.rpow_natCast]
    have hdiv_exp : Real.exp (Real.log ((n - 2).factorial : ℝ) - Real.log ((R' r).ncard : ℝ)) =
        ((n - 2).factorial : ℝ) / ((R' r).ncard : ℝ) := by
      rw [Real.exp_sub, Real.exp_log (Nat.cast_pos.mpr (Nat.factorial_pos _)),
        Real.exp_log (Nat.cast_pos.mpr hpos)]
    rw [hpow2, hdiv_exp, lt_div_iff₀ (Nat.cast_pos.mpr hpos)] at hexp
    have hnat : 2 ^ (n / 2) * (R' r).ncard < (n - 2).factorial := by exact_mod_cast hexp
    exact (le_of_lt hnat).trans (factorial_sub_two_le_ncard_outDegOneHam (by omega))
  have hsum_mul : 2 ^ (n / 2) * W.ncard ≤ t * W.ncard := by
    calc 2 ^ (n / 2) * W.ncard
        ≤ 2 ^ (n / 2) * ∑ r : Fin t, (R' r).ncard := Nat.mul_le_mul_left _ hW_union
      _ = ∑ r : Fin t, 2 ^ (n / 2) * (R' r).ncard := mul_sum ..
      _ ≤ ∑ _r : Fin t, W.ncard := sum_le_sum fun r _ => hrect_small r
      _ = t * W.ncard := by simp
  have hW_pos : 0 < W.ncard :=
    lt_of_lt_of_le (Nat.factorial_pos (n - 2)) (factorial_sub_two_le_ncard_outDegOneHam (by omega))
  exact (Nat.le_of_mul_le_mul_right hsum_mul hW_pos).trans ht_le

private theorem bregman_asymp_dist_alpha {n : ℕ} (hn : 1 ≤ n) :
    |(1 - Real.sqrt (((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2))) -
      (1 - 1 / Real.sqrt 2)| ≤ 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs_eq : 1 / Real.sqrt 2 = Real.sqrt (1 / 2) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hdiff_eq : (1 - 1 / Real.sqrt 2) -
      (1 - Real.sqrt (((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2))) =
      Real.sqrt (1 / 2 + 1 / (2 * (n : ℝ) ^ 2)) - Real.sqrt (1 / 2) := by
    rw [hs_eq]
    have hsplit : ((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2) = 1 / 2 + 1 / (2 * (n : ℝ) ^ 2) := by
      push_cast
      field_simp [hn_pos.ne']
    rw [hsplit]
    ring
  have hnonneg : 0 ≤ (1 - 1 / Real.sqrt 2) -
      (1 - Real.sqrt (((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2))) := by
    rw [hdiff_eq]
    have hpos_term : (0 : ℝ) ≤ 1 / (2 * (n : ℝ) ^ 2) := by positivity
    exact sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
  rw [abs_sub_comm, abs_of_nonneg hnonneg, hdiff_eq]
  have hsq : 1 / 2 + 1 / (2 * (n : ℝ) ^ 2) ≤ (Real.sqrt (1 / 2) + 1 / (n : ℝ)) ^ 2 := by
    have hs2 : (Real.sqrt (1 / 2)) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    have hpos_s : 0 ≤ 2 * Real.sqrt (1 / 2) * (1 / (n : ℝ)) := by positivity
    have hexpand : (Real.sqrt (1 / 2) + 1 / (n : ℝ)) ^ 2 =
        (Real.sqrt (1 / 2)) ^ 2 + 2 * Real.sqrt (1 / 2) * (1 / (n : ℝ)) +
          1 / (n : ℝ) ^ 2 := by ring
    have hhalf_le : 1 / (2 * (n : ℝ) ^ 2) ≤ 1 / (n : ℝ) ^ 2 := by
      have : (0 : ℝ) ≤ 1 / (2 * (n : ℝ) ^ 2) := by positivity
      have hid2 : 1 / (n : ℝ) ^ 2 = 2 * (1 / (2 * (n : ℝ) ^ 2)) := by ring
      linarith
    rw [hexpand, hs2]
    linarith
  have h1 : Real.sqrt (1 / 2 + 1 / (2 * (n : ℝ) ^ 2)) ≤ Real.sqrt (1 / 2) + 1 / (n : ℝ) :=
    (Real.sqrt_le_iff).mpr ⟨by positivity, hsq⟩
  linarith

private theorem bregman_asymp_gap_ge {n : ℕ} {η : ℝ} (hn : 36 ≤ n) (hη_pos : 0 < η)
    (hη_ub : η ≤ (Real.log 2 - Real.binEntropy (1 - 1 / Real.sqrt 2)) / 2)
    (hH_close : Real.binEntropy (1 - 1 / Real.sqrt 2) - η <
      Real.binEntropy (1 - Real.sqrt (((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2))))
    (hsqrt_small : 60 * Real.sqrt n < η * n)
    (A : Finset (Fin (n * n))) (hA : A.card = n * n / 2) {R' : Set (Fin (n * n) → Bool)}
    (hrect : IsCoordRect A R') (hsub : R' ⊆ Set.range (permMatrixOf (n := n)))
    (hne : 0 < R'.ncard) :
    (Real.binEntropy (1 - 1 / Real.sqrt 2) - 2 * η) * n ≤
      Real.log ((n - 2).factorial : ℝ) - Real.log (R'.ncard : ℝ) := by
  set αs : ℝ := 1 - 1 / Real.sqrt 2
  set αn : ℝ := 1 - Real.sqrt (((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2))
  have hgap := log_factorial_sub_two_sub_log_permRect hn A hA hrect hsub hne
  dsimp only at hgap
  have hn_pos : (0 : ℝ) < n := by cast_linarith [hn]
  have hlog_le_sqrt : Real.log n ≤ 2 * Real.sqrt n := by
    have h1 : Real.log (Real.sqrt n) ≤ Real.sqrt n - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)
    rw [Real.log_sqrt hn_pos.le] at h1
    linarith
  have h1_le_sqrt : (6 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) hn_pos.le]
    cast_linarith [hn]
  have hlog_rn_ub := log_half_plus_inv_sq_le (by omega : 1 ≤ n)
  have hrn_le_1 : ((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    cast_nlinarith [hn]
  have hlog_n_nonneg : 0 ≤ Real.log n := Real.log_nonneg (by cast_linarith [hn])
  have hbErr_pos : 0 ≤ Real.log n - 11 / 32 + 2 := by linarith
  have hlog_n2 : Real.log (n / 2 : ℝ) = Real.log n - Real.log 2 :=
    Real.log_div hn_pos.ne' two_ne_zero
  have h1n_le : (n : ℝ) * (1 / (n : ℝ) ^ 2) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    cast_nlinarith [hn]
  have hn_Hclose : (n : ℝ) * (Real.binEntropy αs - η) < (n : ℝ) * Real.binEntropy αn :=
    mul_lt_mul_of_pos_left hH_close hn_pos
  have hn_logrn : (n : ℝ) * Real.log (((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2)) ≤
      -(n : ℝ) * Real.log 2 + 1 := by
    have hm := mul_le_mul_of_nonneg_left hlog_rn_ub hn_pos.le
    linarith
  have hn_eta_gap : -(n : ℝ) * Real.log 2 ≤ -(n : ℝ) * (Real.binEntropy αs - η) := by
    have : Real.binEntropy αs - η ≤ Real.log 2 := by linarith
    have hm := mul_le_mul_of_nonneg_left this hn_pos.le
    linarith
  have hm_ub : max (-(n : ℝ) * Real.binEntropy αn + Real.log (n / 2 : ℝ) + 15 / 8)
      (max ((n : ℝ) * Real.log (((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2)) +
          (Real.log n - 11 / 32 + 2))
        (-(n : ℝ) * Real.binEntropy αn +
          (((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2)) * (Real.log n - 11 / 32 + 2)) +
        (1 / 2 * Real.log n - 3 / 5 + 19 / 20)) ≤
      -(n : ℝ) * (Real.binEntropy αs - η) + 4 * Real.log n + 6 := by
    apply max_le
    · rw [hlog_n2]
      linarith [Real.log_pos one_lt_two]
    · have hm_inner : max ((n : ℝ) * Real.log (((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2)) +
            (Real.log n - 11 / 32 + 2))
          (-(n : ℝ) * Real.binEntropy αn +
            (((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2)) * (Real.log n - 11 / 32 + 2)) ≤
          -(n : ℝ) * (Real.binEntropy αs - η) + Real.log n + 3 := by
        apply max_le
        · linarith
        · have hp := mul_le_of_le_one_left hbErr_pos hrn_le_1
          linarith
      linarith
  linarith [cert_half_log_two_pi]

private theorem exists_bregman_asymp_threshold {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (N₀ : ℕ), 0 < η ∧ 2 * η ≤ ε * Real.log 2 ∧
      η ≤ (Real.log 2 - Real.binEntropy (1 - 1 / Real.sqrt 2)) / 2 ∧
      ∀ n : ℕ, N₀ ≤ n → 36 ≤ n ∧
        Real.binEntropy (1 - 1 / Real.sqrt 2) - η <
          Real.binEntropy (1 - Real.sqrt (((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2))) ∧
        60 * Real.sqrt n < η * n := by
  set αs : ℝ := 1 - 1 / Real.sqrt 2
  have hαs_ne_half : αs ≠ 2⁻¹ := by
    intro h
    have h1 : 1 / Real.sqrt 2 = (1 / 2 : ℝ) := by
      dsimp only [αs] at h
      linarith
    have h2 : Real.sqrt 2 = 2 := by
      field_simp at h1
      linarith
    have h3 : (Real.sqrt 2) ^ 2 = 4 := by
      rw [h2]
      norm_num
    rw [Real.sq_sqrt (by norm_num)] at h3
    norm_num at h3
  have hH_lt_log2 : Real.binEntropy αs < Real.log 2 :=
    Real.binEntropy_lt_log_two.mpr hαs_ne_half
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set η : ℝ := min (ε * Real.log 2 / 2) ((Real.log 2 - Real.binEntropy αs) / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by linarith)
  obtain ⟨δ, hδ_pos, hδ_cont⟩ :=
    Metric.continuousAt_iff.mp (Real.binEntropy_continuous.continuousAt (x := αs)) η hη_pos
  refine ⟨η, max 36 (max (Nat.ceil (1 / δ) + 1) (Nat.ceil ((60 / η) ^ 2) + 1)), hη_pos, ?_,
    min_le_right _ _, fun n hn => ?_⟩
  · have hmin := min_le_left (ε * Real.log 2 / 2) ((Real.log 2 - Real.binEntropy αs) / 2)
    linarith
  have hn36 : 36 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  refine ⟨hn36, ?_, ?_⟩
  · have h1 : Nat.ceil (1 / δ) + 1 ≤ n :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
    have hn_gt_δ : 1 / δ < n := by cast_linarith [h1, Nat.le_ceil (1 / δ)]
    have hinv_lt : 1 / (n : ℝ) < δ := (div_lt_iff₀ hn_pos).mpr
      (by
        have := (div_lt_iff₀ hδ_pos).mp hn_gt_δ
        linarith)
    have hd := hδ_cont ((bregman_asymp_dist_alpha (by omega)).trans_lt hinv_lt)
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  · have h1 : Nat.ceil ((60 / η) ^ 2) + 1 ≤ n :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
    have h2 : (60 / η) ^ 2 < n := by cast_linarith [h1, Nat.le_ceil ((60 / η) ^ 2)]
    have h4 := (div_lt_iff₀ hη_pos).mp ((Real.lt_sqrt (by positivity)).mpr h2)
    have h5 := mul_lt_mul_of_pos_right h4 (Real.sqrt_pos.mpr hn_pos)
    have hrhs : (Real.sqrt n * η) * Real.sqrt n = η * n := by
      calc (Real.sqrt n * η) * Real.sqrt n = η * (Real.sqrt n * Real.sqrt n) := by ring
        _ = η * n := by rw [Real.mul_self_sqrt hn_pos.le]
    rwa [hrhs] at h5

/-- Asymptotic unit-sharp Brégman–Minc syntactic read-once `NBP` lower bound
`(2 : ℝ) ^ ((Real.binEntropy (1 - 1 / √2) / Real.log 2 - ε) * n) ≤ P.wireCount` eventually as
`n → ∞`. -/
private theorem eventually_bregman_wireCount_outDegOneHam {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ {s : ℕ} (P : NBP (Fin (n * n)) Bool s),
      P.IsReadK 1 → (∀ x, P.Accepts x ↔ outDegOneHamMatrix n x = true) →
      (2 : ℝ) ^ ((Real.binEntropy (1 - 1 / Real.sqrt 2) / Real.log 2 - ε) * n) ≤ P.wireCount := by
  obtain ⟨η, N₀, hη_pos, hη_eps, hη_ub, hN₀⟩ := exists_bregman_asymp_threshold hε
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun n hn s P hread hcomp => ?_⟩
  obtain ⟨hn36, hH_close, hsqrt_small⟩ := hN₀ n hn
  obtain ⟨t, A, R', ht_le, hA_card, hrect, hsub, hW_union⟩ :=
    exists_permMatrix_rect_cover_of_outDegOneHam (by omega) P hread hcomp
  let W : Set (Fin (n * n) → Bool) := {x | outDegOneHamMatrix n x = true}
  have hW_pos : 0 < W.ncard :=
    lt_of_lt_of_le (Nat.factorial_pos (n - 2)) (factorial_sub_two_le_ncard_outDegOneHam (by omega))
  have hex_r : ∃ r : Fin t, 0 < (R' r).ncard := by
    by_contra hall0
    push Not at hall0
    have hW0 : W.ncard ≤ 0 :=
      hW_union.trans_eq (sum_eq_zero fun r _ => Nat.eq_zero_of_le_zero (hall0 r))
    omega
  obtain ⟨r₀, hr₀_pos⟩ := hex_r
  obtain ⟨r_max, _, hrmax⟩ :=
    exists_max_image univ (fun r : Fin t => (R' r).ncard) ⟨r₀, mem_univ r₀⟩
  have hrmax_pos : 0 < (R' r_max).ncard := lt_of_lt_of_le hr₀_pos (hrmax r₀ (mem_univ r₀))
  have hW_le_mul : W.ncard ≤ t * (R' r_max).ncard := by
    calc W.ncard ≤ ∑ r : Fin t, (R' r).ncard := hW_union
      _ ≤ ∑ _r : Fin t, (R' r_max).ncard := sum_le_sum fun r hr => hrmax r hr
      _ = t * (R' r_max).ncard := by simp
  have hgap_asymp := bregman_asymp_gap_ge hn36 hη_pos hη_ub hH_close hsqrt_small
    (A r_max) (hA_card r_max) (hrect r_max) (hsub r_max) hrmax_pos
  have ht_pos : 0 < t := by
    by_contra ht0
    have h0 : t = 0 := by omega
    rw [h0, zero_mul] at hW_le_mul
    omega
  have hpw_pos : (0 : ℝ) < P.wireCount := Nat.cast_pos.mpr (lt_of_lt_of_le ht_pos ht_le)
  have hexp_bound : ((Real.binEntropy (1 - 1 / Real.sqrt 2) / Real.log 2 - ε) * n) * Real.log 2 ≤
      Real.log (P.wireCount : ℝ) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hid : (Real.binEntropy (1 - 1 / Real.sqrt 2) / Real.log 2 - ε) * Real.log 2 =
        Real.binEntropy (1 - 1 / Real.sqrt 2) - ε * Real.log 2 := by
      rw [sub_mul, div_mul_cancel₀ _ hlog2_pos.ne']
    have h1 : ((n - 2).factorial : ℝ) ≤ (W.ncard : ℝ) := by
      exact_mod_cast factorial_sub_two_le_ncard_outDegOneHam (by omega)
    have h2 : (W.ncard : ℝ) ≤ (P.wireCount : ℝ) * ((R' r_max).ncard : ℝ) := by
      exact_mod_cast hW_le_mul.trans (Nat.mul_le_mul_right _ ht_le)
    have hlog_mul := Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos _)) (h1.trans h2)
    rw [Real.log_mul hpw_pos.ne' (Nat.cast_ne_zero.mpr hrmax_pos.ne')] at hlog_mul
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  rw [Real.rpow_def_of_pos two_pos, ← Real.exp_log hpw_pos, mul_comm (Real.log 2)]
  exact Real.exp_le_exp.mpr hexp_bound

end BregmanMincSeparation

/-- **Jukna's semantic-vs.-syntactic read-once separation** via Brégman–Minc (Jukna 1988;
Krause, Meinel, and Waack 1991; [Brégman][Bregman1973]; [Jukna, Chapter 16][Jukna2012]):
* for every `n ≥ 36`, `outDegOneHamMatrix n` is computed in time `n ^ 2` by a deterministic
  branching program `Q` of size `Q.size ≤ n ^ 4 + 2` that queries every coordinate at most once on
  every accepting input (`Q.IsAcceptSemanticReadK 1`), while every syntactic read-once `NBP`
  recognizing `outDegOneHamMatrix n` has at least `2 ^ (n / 2)` wires;
* for every `ε > 0`, eventually every syntactic read-once `NBP` recognizing `outDegOneHamMatrix n`
  has at least `(2 : ℝ) ^ ((Real.binEntropy (1 - 1 / √2) / Real.log 2 - ε) * n)` wires. -/
theorem outDegOneHamMatrix_semantic_vs_syntactic_separation :
    (∀ n : ℕ, 36 ≤ n →
      (∃ Q : BranchingProgram (Fin (n * n)) Bool,
        Q.IsAcceptSemanticReadK 1 ∧ Q.RunsInTime (n * n) ∧ Q.size ≤ n ^ 4 + 2 ∧
        ∀ x, Q.eval x = outDegOneHamMatrix n x) ∧
      (∀ {s : ℕ} (P : NBP (Fin (n * n)) Bool s), P.IsReadK 1 →
        (∀ x, P.Accepts x ↔ outDegOneHamMatrix n x = true) → 2 ^ (n / 2) ≤ P.wireCount)) ∧
    (∀ {ε : ℝ}, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, ∀ {s : ℕ} (P : NBP (Fin (n * n)) Bool s),
      P.IsReadK 1 → (∀ x, P.Accepts x ↔ outDegOneHamMatrix n x = true) →
      (2 : ℝ) ^ ((Real.binEntropy (1 - 1 / Real.sqrt 2) / Real.log 2 - ε) * n) ≤ P.wireCount) :=
  ⟨fun n hn => ⟨outDegOneHam_upper_bound (by omega),
      fun P hread hcomp => two_pow_half_le_wireCount_outDegOneHam hn P hread hcomp⟩,
    fun hε => eventually_bregman_wireCount_outDegOneHam hε⟩

end Cslib.BranchingPrograms

end
