/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadK
public import CslibFrontier.Computability.BranchingProgram.SavickyZakAndJuknaSemanticRead
public import CslibFrontier.Computability.BranchingProgram.TimeSpace
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.BranchingProgram.PaddedEpochColoring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Count
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Semantic vs. syntactic read-`k` branching programs: read-`1` collapse and all-`k` explosion

Formalizes the deterministic and nondeterministic semantic-vs.-syntactic read-`k` pincer:

1. **Exact deterministic `k = 1` collapse vs. `k = 2` break** (after I. Wegener, *Branching Programs
   and Binary Decision Diagrams*, SIAM 2000): computable `BranchingProgram.queryTrace` and
   `Decidable` all-input `BranchingProgram.IsSemanticReadK k`, proving the unconditional equivalence
   `P.IsSemanticReadK 1 ↔ P.IsReadK 1` over arbitrary `ι, α` (no finiteness, nonemptiness, or
   dead-node-pruning hypothesis), contrasted with a concrete `5`-node counterexample at `k = 2`.
2. **Pure-`ℕ` permutation-matrix (`isPermMatrix n`) read-`1` vs. read-`2` separation** (after
   M. Krause, C. Meinel, and S. Waack, *Theor. Comput. Sci.* 1991; S. Jukna, 1988): linear-size
   (`≤ 4 * n ^ 2 + 2`) oblivious syntactic `IsReadK 2` deterministic `BP` vs.
   `9 ^ (n / 12) ≤ 8 ^ (n / 12) * P.wireCount` (`2 ^ (n / 72) ≤ P.wireCount`, `∀ n ≥ 16`) for every
   syntactic read-`1` `NBP` computing `isPermMatrix n` and every all-input semantic read-`1`
   deterministic `BP` computing `isPermMatrix n` or `!isPermMatrix n` (note `!isPermMatrix n`
   admits an `O(n ^ 2)` syntactic read-`1` `NBP`, so the negated bound is deterministic-`BP` only).
3. **All-`k` exponential separation (`matchingIP m` and `hamPathIP m`)** (after A. Borodin,
   A. Razborov, and R. Smolensky, *Comput. Complexity* 1993; S. Jukna, *RAIRO Theor. Inform. Appl.*
   1995; P. Savický and S. Žák, *Theor. Comput. Sci.* 2000):
   a single `k`-independent Boolean function `matchingIP m` computable in linear size
   `≤ 12 * m * (2 * m - 1) + 2` and linear time `≤ 4 * m ^ 2` by an all-input deterministic
   `IsSemanticReadK 2` program (reading payload bits at most once), yet forcing
   `2 ^ (m / (2176 * 4 ^ k) - 1) ≤ (P.wireCount + 1) ^ (4 * k ^ 2)` on every syntactic `IsReadK k`
   `NBP` computing either `matchingIP m` or `!matchingIP m` for all `k ≥ 1`, alongside the analogous
   `NBP.IsSemanticReadK 1` (`≤ 96 * m ^ 4 + 7`) vs. all-`k` syntactic `IsReadK k` `NBP ∪ coNBP`
   separation for `hamPathIP m`.

## Main definitions

* `Cslib.BranchingPrograms.BranchingProgram.Nodes.queryTrace`,
  `Cslib.BranchingPrograms.BranchingProgram.queryTrace`: computable query trace bridging to
  `BranchingProgram.queryCount` and giving a `Decidable` instance for
  `BranchingProgram.IsSemanticReadK` on finite types.
* `Cslib.BranchingPrograms.NBP.IsSemanticReadK`: universal consistent-route semantic read-`k`
  predicate for `NBP`, with lifts `NBP.IsReadK.isSemanticReadK`,
  `BranchingProgram.IsAcceptSemanticReadK.toNBP`, and `BranchingProgram.IsSemanticReadK.toNBP`.
* `Cslib.BranchingPrograms.isPermMatrix`, `Cslib.BranchingPrograms.matchingEdgeIdx`,
  `Cslib.BranchingPrograms.matchingIP`, `Cslib.BranchingPrograms.hamPathIP`: explicit Boolean
  witnesses for the read-`1`/read-`2` and all-`k` separations.

## Main results

* `Cslib.BranchingPrograms.BranchingProgram.isSemanticReadK_one_iff_isReadK_one`,
  `Cslib.BranchingPrograms.BranchingProgram.exists_isSemanticReadK_two_not_isReadK_two`:
  unconditional deterministic read-once collapse and `k = 2` separation.
* `Cslib.BranchingPrograms.permCount_le_pow_mul_factorial`,
  `Cslib.BranchingPrograms.exists_oblivious_readTwo_bp_isPermMatrix`,
  `Cslib.BranchingPrograms.isPermMatrix_readOne_nbp_lower_bound`,
  `Cslib.BranchingPrograms.isPermMatrix_semanticReadOne_bp_lower_bound`: pure-`ℕ` `isPermMatrix`
  pincer.
* `Cslib.BranchingPrograms.exists_semanticReadTwo_bp_matchingIP`,
  `Cslib.BranchingPrograms.NBP.exists_right_balancedRectangle_cover_of_isReadK_two_pow`,
  `Cslib.BranchingPrograms.exists_perfectMatching_crossEdges_ge`,
  `Cslib.BranchingPrograms.matchingIP_readK_nbp_coNbp_lower_bound`,
  `Cslib.BranchingPrograms.matchingIP_readK_nbp_coNbp_log_lower_bound`,
  `Cslib.BranchingPrograms.hamPathIP_semanticReadOne_nbp_vs_readK_nbp`: all-`k` semantic-vs.-
  syntactic exponential separations.
-/

public section

namespace Cslib.BranchingPrograms

open Finset

/-! ### Part 1: Computable `IsSemanticReadK` and unconditional deterministic `k = 1` collapse -/

namespace BranchingProgram

variable {ι α : Type*}

/-- Exact ordered list of coordinates queried from node `v` to the reached sink on input `x`. -/
@[expose]
def Nodes.queryTrace (x : ι → α) : {n : ℕ} → Nodes ι α n → Fin n → List ι
  | 0, .empty, v => v.elim0
  | _ + 1, .node Q step, v =>
      Fin.lastCases
        (match step with
          | .sink _ => []
          | .branch i next => i :: Nodes.queryTrace x Q (next (x i)))
        (Nodes.queryTrace x Q) v

/-- Exact ordered list of coordinates queried along the execution path of `P` on input `x`. -/
@[expose]
def queryTrace (P : BranchingProgram ι α) (x : ι → α) : List ι :=
  Nodes.queryTrace x P.nodes P.start

@[simp]
private theorem Nodes.queryTrace_node_castSucc (x : ι → α) {n : ℕ} (Q : Nodes ι α n)
    (step : Step ι α (Fin n)) (u : Fin n) :
    Nodes.queryTrace x (.node Q step) u.castSucc = Nodes.queryTrace x Q u := by
  rw [Nodes.queryTrace.eq_def]
  exact Fin.lastCases_castSucc u

@[simp]
private theorem Nodes.queryTrace_node_last_sink (x : ι → α) {n : ℕ} (Q : Nodes ι α n) (b : Bool) :
    Nodes.queryTrace x (.node Q (.sink b)) (Fin.last n) = [] := by
  simp [Nodes.queryTrace]

@[simp]
private theorem Nodes.queryTrace_node_last_branch (x : ι → α) {n : ℕ} (Q : Nodes ι α n)
    (i : ι) (next : α → Fin n) :
    Nodes.queryTrace x (.node Q (.branch i next)) (Fin.last n) =
      i :: Nodes.queryTrace x Q (next (x i)) := by
  simp [Nodes.queryTrace]

private theorem Nodes.length_queryTrace (x : ι → α) :
    ∀ {n : ℕ} (Q : Nodes ι α n) (v : Fin n),
      (Nodes.queryTrace x Q v).length = Q.evalTime x v
  | 0, .empty, v => v.elim0
  | _ + 1, .node Q step, v => by
    induction v using Fin.lastCases with
    | last =>
      cases step with
      | sink b => simp [Nodes.evalTime]
      | branch i next =>
        simp only [Nodes.queryTrace_node_last_branch, Nodes.evalTime_node_last_branch,
          List.length_cons]
        exact congrArg (· + 1) (Nodes.length_queryTrace x Q (next (x i)))
    | cast u =>
      rw [Nodes.queryTrace_node_castSucc, Nodes.evalTime_node_castSucc]
      exact Nodes.length_queryTrace x Q u

@[simp]
theorem length_queryTrace (P : BranchingProgram ι α) (x : ι → α) :
    (P.queryTrace x).length = P.evalTime x :=
  Nodes.length_queryTrace x P.nodes P.start

private theorem Nodes.queryTrace_eq_of_stepOf_sink {n : ℕ} (Q : Nodes ι α n) (x : ι → α)
    {v : Fin n} {b : Bool} (h : Q.stepOf v = .sink b) : Nodes.queryTrace x Q v = [] := by
  induction Q with
  | empty => exact v.elim0
  | node Q step ih =>
    induction v using Fin.lastCases with
    | last =>
      simp only [Nodes.stepOf, Fin.lastCases_last] at h
      cases step with
      | sink b' => simp
      | branch i next => cases h
    | cast u =>
      simp only [Nodes.stepOf, Fin.lastCases_castSucc] at h
      cases hsu : Q.stepOf u with
      | sink b' =>
        rw [hsu] at h
        cases h
        rw [Nodes.queryTrace_node_castSucc]
        exact ih hsu
      | branch i next => rw [hsu] at h; cases h

private theorem Nodes.queryTrace_eq_of_stepOf_branch {n : ℕ} (Q : Nodes ι α n) (x : ι → α)
    {v : Fin n} {i : ι} {next : α → Fin n} (h : Q.stepOf v = .branch i next) :
    Nodes.queryTrace x Q v = i :: Nodes.queryTrace x Q (next (x i)) := by
  induction Q with
  | empty => exact v.elim0
  | node Q step ih =>
    induction v using Fin.lastCases with
    | last =>
      simp only [Nodes.stepOf, Fin.lastCases_last] at h
      cases step with
      | sink b => cases h
      | branch i' next' =>
        cases h
        rw [Nodes.queryTrace_node_last_branch, Nodes.queryTrace_node_castSucc]
    | cast u =>
      simp only [Nodes.stepOf, Fin.lastCases_castSucc] at h
      cases hsu : Q.stepOf u with
      | sink b => rw [hsu] at h; cases h
      | branch i' next' =>
        rw [hsu] at h
        cases h
        rw [Nodes.queryTrace_node_castSucc, Nodes.queryTrace_node_castSucc]
        exact ih hsu

open scoped Classical in
private theorem Nodes.count_queryTrace_eq_card_filter [DecidableEq ι]
    (P : BranchingProgram ι α) (x : ι → α) (i : ι) :
    ∀ (t : ℕ) (v : Fin P.size), P.nodes.evalTime x v = t →
      (Nodes.queryTrace x P.nodes v).count i =
        ((range t).filter fun s =>
          match P.stepOf (P.iterStep x s v) with
          | .branch j _ => j = i
          | .sink _ => False).card := by
  intro t
  induction t with
  | zero =>
    intro v ht
    cases hst : P.stepOf v with
    | sink b =>
      rw [Nodes.queryTrace_eq_of_stepOf_sink P.nodes x hst]
      simp
    | branch j next =>
      have hbr := Nodes.evalTime_eq_of_stepOf_branch P.nodes x hst
      omega
  | succ t ih =>
    intro v ht
    cases hst : P.stepOf v with
    | sink b =>
      have h0 := Nodes.evalTime_eq_of_stepOf_sink P.nodes x hst
      omega
    | branch j next =>
      have hbr := Nodes.evalTime_eq_of_stepOf_branch P.nodes x hst
      have ht' : P.nodes.evalTime x (next (x j)) = t := by omega
      rw [Nodes.queryTrace_eq_of_stepOf_branch P.nodes x hst, List.count_cons,
        ih (next (x j)) ht']
      have hrange : range (t + 1) = insert 0 ((range t).image Nat.succ) := by
        ext s
        simp only [mem_range, mem_insert, mem_image]
        cases s with
        | zero => simp
        | succ k => simp
      have h0_not : (0 : ℕ) ∉ (range t).image Nat.succ := by simp
      rw [hrange, filter_insert]
      have h0_step : P.iterStep x 0 v = v := P.iterStep_zero x v
      have himg : ((range t).image Nat.succ).filter (fun s =>
          match P.stepOf (P.iterStep x s v) with
          | .branch j' _ => j' = i
          | .sink _ => False) =
          ((range t).filter fun s =>
            match P.stepOf (P.iterStep x s (next (x j))) with
            | .branch j' _ => j' = i
            | .sink _ => False).image Nat.succ := by
        ext s
        simp only [mem_filter, mem_image]
        constructor
        · rintro ⟨⟨k, hk, rfl⟩, hs⟩
          refine ⟨k, ⟨hk, ?_⟩, rfl⟩
          simpa only [P.iterStep_succ, BranchingProgram.oneStep, hst] using hs
        · rintro ⟨k, ⟨hk, hs⟩, rfl⟩
          refine ⟨⟨k, hk, rfl⟩, ?_⟩
          simpa only [P.iterStep_succ, BranchingProgram.oneStep, hst] using hs
      rw [himg]
      simp only [h0_step, hst]
      by_cases hji : j = i
      · subst hji
        rw [ite_eq_left rfl, card_insert_of_notMem (fun h => h0_not (by
          rcases mem_image.mp h with ⟨k, _, hk⟩; exact absurd hk (Nat.succ_ne_zero k))),
          card_image_of_injective _ Nat.succ_injective]
        simp [add_comm]
      · have hbeq : (j == i) = false := beq_false_of_ne hji
        rw [ite_eq_right hji, hbeq, card_image_of_injective _ Nat.succ_injective]
        simp

/-- Multiplicity of coordinate `i` in the computable query trace equals `P.queryCount x i`. -/
@[simp]
theorem count_queryTrace [DecidableEq ι] (P : BranchingProgram ι α) (x : ι → α) (i : ι) :
    (P.queryTrace x).count i = P.queryCount x i :=
  Nodes.count_queryTrace_eq_card_filter P x i (P.evalTime x) P.start rfl

/-- Computable characterization of `BranchingProgram.IsSemanticReadK` via `queryTrace`. -/
theorem isSemanticReadK_iff_count_queryTrace [DecidableEq ι] (k : ℕ) (P : BranchingProgram ι α) :
    P.IsSemanticReadK k ↔ ∀ (x : ι → α) (i : ι), (P.queryTrace x).count i ≤ k := by
  simp only [IsSemanticReadK, count_queryTrace]

instance [DecidableEq ι] [Fintype ι] [Fintype α] {k : ℕ} (P : BranchingProgram ι α) :
    Decidable (P.IsSemanticReadK k) :=
  decidable_of_iff (∀ (x : ι → α) (i : ι), (P.queryTrace x).count i ≤ k)
    (isSemanticReadK_iff_count_queryTrace k P).symm

theorem IsSemanticReadK.mono {k₁ k₂ : ℕ} {P : BranchingProgram ι α}
    (hk : k₁ ≤ k₂) (h : P.IsSemanticReadK k₁) : P.IsSemanticReadK k₂ :=
  fun x i => (h x i).trans hk

private theorem Nodes.queryTrace_compl (x : ι → α) :
    ∀ {n : ℕ} (Q : Nodes ι α n) (v : Fin n),
      Nodes.queryTrace x Q.compl v = Nodes.queryTrace x Q v
  | 0, .empty, v => v.elim0
  | _ + 1, .node Q step, v => by
    induction v using Fin.lastCases with
    | last =>
      cases step with
      | sink b => simp [Nodes.compl, Step.compl]
      | branch i next =>
        simp only [Nodes.compl, Step.compl, Nodes.queryTrace, Fin.lastCases_last]
        exact congrArg (i :: ·) (Nodes.queryTrace_compl x Q (next (x i)))
    | cast u =>
      rw [Nodes.compl, Nodes.queryTrace_node_castSucc, Nodes.queryTrace_node_castSucc]
      exact Nodes.queryTrace_compl x Q u

@[simp]
theorem isSemanticReadK_compl_iff (k : ℕ) (P : BranchingProgram ι α) :
    P.compl.IsSemanticReadK k ↔ P.IsSemanticReadK k := by
  classical
  simp only [isSemanticReadK_iff_count_queryTrace, queryTrace, compl, Nodes.queryTrace_compl]

private theorem Nodes.hasSinkWalk_queryTrace (x : ι → α) :
    ∀ {n : ℕ} (Q : Nodes ι α n) (v : Fin n),
      Nodes.HasSinkWalk Q v ((Nodes.queryTrace x Q v).map fun i => (i, x i))
  | 0, .empty, v => v.elim0
  | _ + 1, .node Q step, v => by
    induction v using Fin.lastCases with
    | last =>
      cases step with
      | sink b => simp [Nodes.HasSinkWalk]
      | branch i next =>
        simp only [Nodes.queryTrace, Nodes.HasSinkWalk, Fin.lastCases_last, List.map_cons]
        exact ⟨x i, _, rfl, Nodes.hasSinkWalk_queryTrace x Q (next (x i))⟩
    | cast u =>
      cases step <;>
        simpa [Nodes.queryTrace, Nodes.HasSinkWalk] using Nodes.hasSinkWalk_queryTrace x Q u

/-- Every syntactic read-`k` deterministic program is semantically read-`k`. -/
theorem IsReadK.isSemanticReadK [DecidableEq ι] {k : ℕ} {P : BranchingProgram ι α}
    (h : P.IsReadK k) : P.IsSemanticReadK k := by
  rw [isSemanticReadK_iff_count_queryTrace]
  intro x i
  have hw := Nodes.hasSinkWalk_queryTrace x P.nodes P.start
  have hc := h _ hw i
  have hmap : (((Nodes.queryTrace x P.nodes P.start).map fun j => (j, x j)).map Prod.fst) =
      Nodes.queryTrace x P.nodes P.start := by
    simp [List.map_map, Function.comp_def]
  rw [hmap] at hc
  exact hc

private theorem list_length_eq_sum_count [DecidableEq ι] [Fintype ι] (l : List ι) :
    l.length = ∑ i : ι, l.count i := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, ih]
    have hstep : ∀ i : ι, (a :: t).count i = t.count i + if a = i then 1 else 0 := fun i => by
      by_cases h : a = i
      · subst h; simp [List.count_cons_self]
      · simp [h]
    simp only [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Every semantic read-`k` program on a finite index set `ι` runs in time `≤ k * |ι|`. -/
theorem IsSemanticReadK.runsInTime [Fintype ι] {k : ℕ}
    {P : BranchingProgram ι α} (h : P.IsSemanticReadK k) :
    P.RunsInTime (k * Fintype.card ι) := by
  classical
  have h' := (isSemanticReadK_iff_count_queryTrace k P).mp h
  intro x
  rw [← length_queryTrace, list_length_eq_sum_count]
  calc ∑ i : ι, (P.queryTrace x).count i
      ≤ ∑ _i : ι, k := Finset.sum_le_sum fun i _ => h' x i
    _ = k * Fintype.card ι := by simp [Nat.mul_comm]

private theorem Nodes.hasSinkWalk_iff_stepOf :
    ∀ {n : ℕ} (Q : Nodes ι α n) (v : Fin n) (l : List (ι × α)),
      Nodes.HasSinkWalk Q v l ↔
        match Q.stepOf v with
        | .sink _ => l = []
        | .branch i next => ∃ a l', l = (i, a) :: l' ∧ Nodes.HasSinkWalk Q (next a) l'
  | 0, .empty, v, _ => v.elim0
  | _ + 1, .node Q step, v, l => by
    induction v using Fin.lastCases with
    | last =>
      cases step <;> simp [Nodes.HasSinkWalk, Nodes.stepOf]
    | cast u =>
      have ih := Nodes.hasSinkWalk_iff_stepOf Q u l
      cases step with
      | sink b =>
        simp only [Nodes.HasSinkWalk, Nodes.stepOf, Fin.lastCases_castSucc]
        rw [ih]
        cases Q.stepOf u <;> simp
      | branch i next =>
        simp only [Nodes.HasSinkWalk, Nodes.stepOf, Fin.lastCases_castSucc]
        rw [ih]
        cases Q.stepOf u <;> simp

private inductive HasPrefixWalk (P : BranchingProgram ι α) :
    Fin P.size → Fin P.size → List (ι × α) → Prop
  | nil (u : Fin P.size) : HasPrefixWalk P u u []
  | cons {u w v : Fin P.size} {i : ι} {next : α → Fin P.size} (a : α) {l : List (ι × α)} :
      P.stepOf u = .branch i next → next a = w → HasPrefixWalk P w v l →
        HasPrefixWalk P u v ((i, a) :: l)

private theorem HasPrefixWalk.snoc {P : BranchingProgram ι α} {u v w : Fin P.size}
    {l : List (ι × α)} {i : ι} {next : α → Fin P.size} (a : α)
    (hpref : HasPrefixWalk P u v l) (hstep : P.stepOf v = .branch i next) (hnext : next a = w) :
    HasPrefixWalk P u w (l ++ [(i, a)]) := by
  induction hpref with
  | nil u =>
    exact HasPrefixWalk.cons a hstep hnext (HasPrefixWalk.nil w)
  | cons b hst hnx _ ih =>
    exact HasPrefixWalk.cons b hst hnx (ih hstep)

private theorem exists_prefixWalk_of_hasSinkWalk (P : BranchingProgram ι α) :
    ∀ {l : List (ι × α)} {u : Fin P.size},
      Nodes.HasSinkWalk P.nodes u l → ∃ v, HasPrefixWalk P u v l
  | [], u, _ => ⟨u, HasPrefixWalk.nil u⟩
  | (i, a) :: l', u, h => by
    have hst := (Nodes.hasSinkWalk_iff_stepOf P.nodes u ((i, a) :: l')).mp h
    cases hu : P.nodes.stepOf u with
    | sink b => rw [hu] at hst; cases hst
    | branch i' next =>
      rw [hu] at hst
      rcases hst with ⟨a', l'', heq, hrest⟩
      cases heq
      obtain ⟨v, hv⟩ := exists_prefixWalk_of_hasSinkWalk P hrest
      exact ⟨v, HasPrefixWalk.cons a hu rfl hv⟩

private theorem hasPrefixWalk_append_iff {P : BranchingProgram ι α} {u w : Fin P.size}
    {l : List (ι × α)} {p : ι × α} :
    HasPrefixWalk P u w (l ++ [p]) ↔
      ∃ (v : Fin P.size) (next : α → Fin P.size),
        HasPrefixWalk P u v l ∧ P.stepOf v = .branch p.fst next ∧ next p.snd = w := by
  constructor
  · intro h
    induction l generalizing u with
    | nil =>
      cases h with
      | cons a hst hnx hrest =>
        cases hrest
        exact ⟨u, _, HasPrefixWalk.nil u, hst, hnx⟩
    | cons q l ih =>
      cases h with
      | cons a hst hnx hrest =>
        obtain ⟨v, next, hpref, hstv, hnxv⟩ := ih hrest
        exact ⟨v, next, HasPrefixWalk.cons a hst hnx hpref, hstv, hnxv⟩
  · rintro ⟨v, next, hpref, hstv, hnxv⟩
    exact hpref.snoc p.snd hstv hnxv

private theorem queryTrace_eq_prefix_append {P : BranchingProgram ι α} {u v : Fin P.size}
    {l : List (ι × α)} (x : ι → α) (hpref : HasPrefixWalk P u v l)
    (hmatch : ∀ p ∈ l, x p.fst = p.snd) :
    Nodes.queryTrace x P.nodes u = l.map Prod.fst ++ Nodes.queryTrace x P.nodes v := by
  induction hpref with
  | nil u => simp
  | @cons u w v i next a l hst hnx _ ih =>
    have hxi : x i = a := hmatch (i, a) (List.mem_cons_self ..)
    have htr := Nodes.queryTrace_eq_of_stepOf_branch P.nodes x hst
    rw [htr, hxi, hnx, List.map_cons, List.cons_append]
    exact congrArg (i :: ·) (ih fun p hp => hmatch p (List.mem_cons_of_mem _ hp))

/-- **Unconditional deterministic read-once collapse** (after Wegener 2000): for arbitrary index
type `ι` (`[DecidableEq ι]`) and arbitrary alphabet `α`, a deterministic branching program is
semantically read-once on all inputs if and only if it is syntactically read-once on every
directed walk from `P.start` to any sink. -/
theorem isSemanticReadK_one_iff_isReadK_one [DecidableEq ι] (P : BranchingProgram ι α) :
    P.IsSemanticReadK 1 ↔ P.IsReadK 1 := by
  refine ⟨fun hsem => ?_, fun hread => hread.isSemanticReadK⟩
  intro l hl
  cases l with
  | nil => intro i; simp
  | cons p₀ l₀ =>
    have hnodup_tr : ∀ x : ι → α, (P.queryTrace x).Nodup := fun x =>
      List.nodup_iff_count_le_one.mpr ((isSemanticReadK_iff_count_queryTrace 1 P).mp hsem x)
    have hmain : ∀ (pref : List (ι × α)) (v : Fin P.size),
        HasPrefixWalk P P.start v pref →
        (pref.map Prod.fst).Nodup ∧
        ∃ x : ι → α, ∀ p ∈ pref, x p.fst = p.snd := by
      intro pref
      induction pref using List.reverseRecOn with
      | nil =>
        intro v _
        exact ⟨List.nodup_nil, fun _ => p₀.snd, fun _ hp => (List.not_mem_nil hp).elim⟩
      | append_singleton pref' q ih =>
        intro w hwalk
        obtain ⟨v, next, hpref', hstv, hnxv⟩ := hasPrefixWalk_append_iff.mp hwalk
        obtain ⟨hnodup', x, hx⟩ := ih v hpref'
        have htr : P.queryTrace x = pref'.map Prod.fst ++ Nodes.queryTrace x P.nodes v :=
          queryTrace_eq_prefix_append x hpref' hx
        have htrv : Nodes.queryTrace x P.nodes v =
            q.fst :: Nodes.queryTrace x P.nodes (next (x q.fst)) :=
          Nodes.queryTrace_eq_of_stepOf_branch P.nodes x hstv
        have hsub : pref'.map Prod.fst ++ [q.fst] <+: P.queryTrace x := by
          rw [htr, htrv]
          exact ⟨Nodes.queryTrace x P.nodes (next (x q.fst)), by simp⟩
        have hnd : (pref'.map Prod.fst ++ [q.fst]).Nodup :=
          (hnodup_tr x).sublist hsub.sublist
        have hnotmem : q.fst ∉ pref'.map Prod.fst := by
          rw [List.nodup_append] at hnd
          intro hmem
          exact hnd.right.right q.fst hmem q.fst (List.mem_singleton_self _) rfl
        refine ⟨by simpa [List.map_append] using hnd, Function.update x q.fst q.snd, ?_⟩
        intro p hp
        rcases List.mem_append.mp hp with hp' | hq
        · have hne : p.fst ≠ q.fst := fun heq =>
            hnotmem (heq ▸ List.mem_map_of_mem (f := Prod.fst) hp')
          rw [Function.update_of_ne hne]
          exact hx p hp'
        · rw [List.mem_singleton.mp hq, Function.update_self]
    obtain ⟨v, hwalk⟩ := exists_prefixWalk_of_hasSinkWalk P hl
    have hnd := (hmain (p₀ :: l₀) v hwalk).left
    exact fun i => List.nodup_iff_count_le_one.mp hnd i

/-- Sharpness of `k = 1` in `isSemanticReadK_one_iff_isReadK_one`: a `5`-node Boolean program on
`Fin 1` is semantically read-twice on all inputs yet violates syntactic `IsReadK 2`. -/
theorem exists_isSemanticReadK_two_not_isReadK_two :
    ∃ P : BranchingProgram (Fin 1) Bool,
      P.size = 5 ∧ P.IsSemanticReadK 2 ∧ ¬ P.IsReadK 2 ∧ P.IsReadK 3 := by
  let q0 : Nodes (Fin 1) Bool 0 := .empty
  let q1 : Nodes (Fin 1) Bool 1 := .node q0 (.sink false)
  let q2 : Nodes (Fin 1) Bool 2 := .node q1 (.sink true)
  let q3 : Nodes (Fin 1) Bool 3 :=
    .node q2 (.branch 0 fun b => if b then ⟨1, by omega⟩ else ⟨0, by omega⟩)
  let q4 : Nodes (Fin 1) Bool 4 :=
    .node q3 (.branch 0 fun b => if b then ⟨1, by omega⟩ else ⟨2, by omega⟩)
  let q5 : Nodes (Fin 1) Bool 5 :=
    .node q4 (.branch 0 fun b => if b then ⟨3, by omega⟩ else ⟨0, by omega⟩)
  let P : BranchingProgram (Fin 1) Bool := ⟨q5, ⟨4, by omega⟩⟩
  refine ⟨P, rfl, ?_, ?_, ?_⟩
  · rw [isSemanticReadK_iff_count_queryTrace]
    intro x i
    fin_cases i
    cases hx : x 0
    · have htr : P.queryTrace x = [0] := by
        change 0 :: Nodes.queryTrace x q4 (if x 0 then ⟨3, by omega⟩ else ⟨0, by omega⟩) = [0]
        rw [hx]; rfl
      rw [htr]; decide
    · have htr : P.queryTrace x = [0, 0] := by
        change 0 :: Nodes.queryTrace x q4 (if x 0 then ⟨3, by omega⟩ else ⟨0, by omega⟩) = [0, 0]
        rw [hx]
        change 0 :: 0 :: Nodes.queryTrace x q3 (if x 0 then ⟨1, by omega⟩ else ⟨2, by omega⟩) =
          [0, 0]
        rw [hx]; rfl
      rw [htr]; decide
  · intro hread
    have hw : P.HasSinkWalk [(0, true), (0, false), (0, false)] := by
      refine ⟨true, [(0, false), (0, false)], rfl, ?_⟩
      refine ⟨false, [(0, false)], rfl, ?_⟩
      refine ⟨false, [], rfl, rfl⟩
    have hc := hread _ hw 0
    simp at hc
  · intro l hl i
    fin_cases i
    rcases hl with ⟨a1, l1, rfl, h1⟩
    cases a1
    · change l1 = [] at h1; subst h1; simp
    · rcases h1 with ⟨a2, l2, rfl, h2⟩
      cases a2
      · rcases h2 with ⟨a3, l3, rfl, h3⟩
        cases a3
        · change l3 = [] at h3; subst h3; simp
        · change l3 = [] at h3; subst h3; simp
      · change l2 = [] at h2; subst h2; simp

end BranchingProgram

/-- A nondeterministic branching program is *semantically read-`k`-times* when every consistent
source-to-target route queries each coordinate at most `k` times (after Jukna 1995, 2012). -/
@[expose]
def NBP.IsSemanticReadK {ι α : Type*} [DecidableEq ι] (k : ℕ) {n : ℕ}
    (P : NBP ι α n) : Prop :=
  ∀ (x : ι → α) (l : List (ι × α)), l ∈ P.routes →
    (∀ p ∈ l, x p.fst = p.snd) → ∀ i : ι, (l.map Prod.fst).count i ≤ k

theorem NBP.IsReadK.isSemanticReadK {ι α : Type*} [DecidableEq ι] {k n : ℕ}
    {P : NBP ι α n} (h : P.IsReadK k) : P.IsSemanticReadK k :=
  fun _ l hl _ => h l hl

private theorem eval_and_eq_queryTrace_of_mem_tests_toNBP {ι α : Type*} [Fintype α] :
    ∀ {n : ℕ} (Q : BranchingProgram.Nodes ι α n) (x : ι → α) (v : Fin n)
      {l : List (ι × α)}, l ∈ Q.toNBP.tests v.succ → (∀ p ∈ l, x p.fst = p.snd) →
        Q.eval x v = true ∧
          l = (BranchingProgram.Nodes.queryTrace x Q v).map fun i => (i, x i)
  | 0, .empty, _, v, _, _, _ => v.elim0
  | n + 1, .node Q step, x, v, l, hl, hcons => by
      induction v using Fin.lastCases with
      | last =>
        have hlast : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
        rw [BranchingProgram.Nodes.toNBP, hlast, NBP.tests_node_last, List.mem_flatMap] at hl
        rcases hl with ⟨w, hw_mem, hl_mem⟩
        cases step with
        | sink b =>
          cases b with
          | false => simp [BranchingProgram.Step.wires] at hw_mem
          | true =>
            simp only [BranchingProgram.Step.wires, List.mem_singleton] at hw_mem
            subst hw_mem
            have hzero : ∀ {m : ℕ} (R : BranchingProgram.Nodes ι α m), R.toNBP.tests 0 = [[]] := by
              intro m R
              induction R with
              | empty => rfl
              | node R _ ih => exact (NBP.tests_node_castSucc R.toNBP _ 0).trans ih
            simp only [Option.toList, List.nil_append, hzero Q, List.map_cons, List.map_nil,
              List.mem_singleton] at hl_mem
            subst hl_mem
            simp [BranchingProgram.Nodes.eval]
        | branch i next =>
          simp only [BranchingProgram.Step.wires, List.mem_map] at hw_mem
          rcases hw_mem with ⟨a, _, rfl⟩
          simp only [Option.toList, List.singleton_append, List.mem_map] at hl_mem
          rcases hl_mem with ⟨t, ht_mem, rfl⟩
          have hax : x i = a := hcons (i, a) (List.mem_cons_self ..)
          subst hax
          have hcons_t : ∀ p ∈ t, x p.fst = p.snd := fun p hp =>
            hcons p (List.mem_cons_of_mem _ hp)
          obtain ⟨hev, ht_eq⟩ :=
            eval_and_eq_queryTrace_of_mem_tests_toNBP Q x (next (x i)) ht_mem hcons_t
          simp only [BranchingProgram.Nodes.eval, BranchingProgram.Nodes.queryTrace,
            Fin.lastCases_last, List.map_cons]
          exact ⟨hev, congrArg ((i, x i) :: ·) ht_eq⟩
      | cast u =>
        rw [BranchingProgram.Nodes.toNBP, Fin.succ_castSucc, NBP.tests_node_castSucc] at hl
        obtain ⟨hev, hl_eq⟩ := eval_and_eq_queryTrace_of_mem_tests_toNBP Q x u hl hcons
        simp only [BranchingProgram.Nodes.eval, Fin.lastCases_castSucc,
          BranchingProgram.Nodes.queryTrace_node_castSucc]
        exact ⟨hev, hl_eq⟩

private theorem toNBP_isSemanticReadK_of_accepting {ι α : Type*} [DecidableEq ι] [Fintype α]
    {k : ℕ} {P : BranchingProgram ι α}
    (h : ∀ x : ι → α, P.eval x = true → ∀ i : ι, (P.queryTrace x).count i ≤ k) :
    P.toNBP.IsSemanticReadK k := by
  intro x l hl hcons i
  simp only [BranchingProgram.toNBP, NBP.routes, List.flatMap_singleton, Option.toList,
    List.nil_append, List.map_id'] at hl
  obtain ⟨hev, rfl⟩ := eval_and_eq_queryTrace_of_mem_tests_toNBP P.nodes x P.start hl hcons
  have hmap : (((BranchingProgram.Nodes.queryTrace x P.nodes P.start).map
      fun j => (j, x j)).map Prod.fst) = P.queryTrace x := by
    simp [BranchingProgram.queryTrace, List.map_map, Function.comp_def]
  rw [hmap]
  exact h x hev i

theorem BranchingProgram.IsAcceptSemanticReadK.toNBP {ι α : Type*} [DecidableEq ι] [Fintype α]
    {k : ℕ} {P : BranchingProgram ι α} (h : P.IsAcceptSemanticReadK k) :
    P.toNBP.IsSemanticReadK k :=
  toNBP_isSemanticReadK_of_accepting fun x hx i => by
    rw [P.count_queryTrace x i]
    exact h x hx i

theorem BranchingProgram.IsSemanticReadK.toNBP {ι α : Type*} [DecidableEq ι] [Fintype α]
    {k : ℕ} {P : BranchingProgram ι α} (h : P.IsSemanticReadK k) :
    P.toNBP.IsSemanticReadK k :=
  toNBP_isSemanticReadK_of_accepting fun x _ i =>
    (BranchingProgram.isSemanticReadK_iff_count_queryTrace k P).mp h x i

/-! ### Internal ranked-graph compiler exposing node indices and walk/trace semantics -/

private theorem Nodes.stepOf_ofFn {ι α : Type*} {n : ℕ}
    (f : (k : ℕ) → k < n → BranchingProgram.Step ι α (Fin k)) :
    ∀ (k : ℕ) (hk : k < n),
      (BranchingProgram.Nodes.ofFn f).stepOf ⟨k, hk⟩ =
        match f k hk with
        | .sink b => .sink b
        | .branch i next => .branch i fun a => (next a).castLE hk.le := by
  induction n with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · have hcast : (⟨k, hk⟩ : Fin (n + 1)) = (⟨k, hlt⟩ : Fin n).castSucc := rfl
      rw [hcast, BranchingProgram.Nodes.ofFn]
      simp only [BranchingProgram.Nodes.stepOf, Fin.lastCases_castSucc]
      have hih := ih (fun j hj => f j (Nat.lt_succ_of_lt hj)) k hlt
      rw [hih]
      cases f k hk with
      | sink b => rfl
      | branch i next => rfl
    · have hlast : (⟨k, hk⟩ : Fin (k + 1)) = Fin.last k := rfl
      rw [hlast, BranchingProgram.Nodes.ofFn]
      simp only [BranchingProgram.Nodes.stepOf, Fin.lastCases_last]
      cases f k hk with
      | sink b => rfl
      | branch i next => rfl

private noncomputable def compileGraphEquiv {ι α Node : Type*} [Fintype Node]
    (G : BranchingProgram.Graph ι α Node) : Node ≃ Fin (Fintype.card Node) := by
  letI : LinearOrder Node :=
    LinearOrder.lift' (fun v => toLex (G.rank v, Fintype.equivFin Node v)) fun _ _ h =>
      (Fintype.equivFin Node).injective (congrArg (fun p => (ofLex p).snd) h)
  exact (monoEquivOfFin Node rfl).symm.toEquiv

private theorem compileGraphEquiv_lt {ι α Node : Type*} [Fintype Node]
    (G : BranchingProgram.Graph ι α Node) {u v : Node} (h : G.rank u < G.rank v) :
    compileGraphEquiv G u < compileGraphEquiv G v := by
  let _ : LinearOrder Node :=
    LinearOrder.lift' (fun w => toLex (G.rank w, Fintype.equivFin Node w)) fun _ _ h' =>
      (Fintype.equivFin Node).injective (congrArg (fun p => (ofLex p).snd) h')
  exact (monoEquivOfFin Node rfl).symm.strictMono (Prod.Lex.toLex_lt_toLex.mpr (Or.inl h))

private theorem exists_compiled_graph {ι α Node : Type*} [Fintype Node]
    (G : BranchingProgram.Graph ι α Node) :
    ∃ (P : BranchingProgram ι α) (idx : Node ≃ Fin P.size),
      P.size = Fintype.card Node ∧
      P.start = idx G.start ∧
      (∀ v b, G.node v = .sink b → P.stepOf (idx v) = .sink b) ∧
      (∀ v i next, G.node v = .branch i next →
        P.stepOf (idx v) = .branch i fun a => idx (next a)) := by
  let idx := compileGraphEquiv G
  let stepAt : (k : ℕ) → k < Fintype.card Node → BranchingProgram.Step ι α (Fin k) := fun k hk =>
    match h : G.node (idx.symm ⟨k, hk⟩) with
    | .sink b => .sink b
    | .branch i next => .branch i fun a =>
      ⟨(idx (next a)).val, by
        have hlt : idx (next a) < idx (idx.symm ⟨k, hk⟩) :=
          compileGraphEquiv_lt G (G.rank_lt _ i next a h)
        rwa [Equiv.apply_symm_apply] at hlt⟩
  let P : BranchingProgram ι α := ⟨BranchingProgram.Nodes.ofFn stepAt, idx G.start⟩
  refine ⟨P, idx, rfl, rfl, fun v b hv => ?_, fun v i next hv => ?_⟩
  · have hst := Nodes.stepOf_ofFn stepAt (idx v).val (idx v).isLt
    have hkv : idx.symm ⟨(idx v).val, (idx v).isLt⟩ = v := by simp
    have hstep : stepAt (idx v).val (idx v).isLt = .sink b := by
      dsimp only [stepAt]
      split
      · rename_i b' heq; rw [hkv, hv] at heq; cases heq; rfl
      · rename_i i' next' heq; rw [hkv, hv] at heq; cases heq
    simpa only [P, BranchingProgram.stepOf, Fin.eta, hstep] using hst
  · have hst := Nodes.stepOf_ofFn stepAt (idx v).val (idx v).isLt
    have hkv : idx.symm ⟨(idx v).val, (idx v).isLt⟩ = v := by simp
    have hstep : ∃ hlt : ∀ a, (idx (next a)).val < (idx v).val,
        stepAt (idx v).val (idx v).isLt = .branch i fun a => ⟨(idx (next a)).val, hlt a⟩ := by
      dsimp only [stepAt]
      split
      · rename_i b' heq; rw [hkv, hv] at heq; cases heq
      · rename_i i' next' heq
        rw [hkv, hv] at heq
        cases heq
        exact ⟨fun a => compileGraphEquiv_lt G (G.rank_lt v i next a hv), rfl⟩
    obtain ⟨hlt, hstep⟩ := hstep
    rw [hstep] at hst
    have hfun : (fun a => (⟨(idx (next a)).val, hlt a⟩ : Fin (idx v).val).castLE (idx v).isLt.le) =
        fun a => idx (next a) := funext fun a => Fin.ext rfl
    simpa only [P, BranchingProgram.stepOf, Fin.eta, hfun] using hst

/-! ### Part 2: Permutation matrices — pure-`ℕ` read-`1` exponential LB vs. oblivious read-`2` UB -/

/-- Boolean predicate recognizing `n × n` permutation matrices in row-major encoding on
`Fin (n * n)`: every row and every column contains a unique `true` entry. -/
@[expose]
def isPermMatrix (n : ℕ) (x : Fin (n * n) → Bool) : Bool :=
  let cell (i j : Fin n) : Fin (n * n) :=
    ⟨i.val * n + j.val,
      lt_of_lt_of_le (Nat.add_lt_add_left j.isLt (i.val * n))
        ((Nat.succ_mul i.val n).symm ▸ Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt))⟩
  (List.finRange n).all (fun i => ((List.finRange n).countP fun j => x (cell i j)) == 1) &&
  (List.finRange n).all (fun j => ((List.finRange n).countP fun i => x (cell i j)) == 1)

/-- Elementary `ℕ` sparse-permanent upper bound (zero `Real`, zero Brégman): for any relation
`adj : Fin b → Fin b → Bool` with at least `t` rows having at most `r` true entries (`t ≤ b`),
at most `r ^ t * (b - t).factorial` permutations `σ : Equiv.Perm (Fin b)` satisfy
`∀ i, adj i (σ i) = true`. -/
theorem permCount_le_pow_mul_factorial {b r t : ℕ} (htb : t ≤ b) (adj : Fin b → Fin b → Bool)
    (hlight : t ≤ #(univ.filter fun i : Fin b => #{j : Fin b | adj i j = true} ≤ r)) :
    #{σ : Equiv.Perm (Fin b) | ∀ i : Fin b, adj i (σ i) = true} ≤
      r ^ t * (b - t).factorial := by
  classical
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hlight
  let Good : Finset (Equiv.Perm (Fin b)) := univ.filter fun σ => ∀ i : Fin b, adj i (σ i) = true
  let restrict (σ : Equiv.Perm (Fin b)) : S → Fin b := fun i => σ i.val
  let Valid : Finset (S → Fin b) := univ.filter fun f => ∀ i : S, adj i.val (f i) = true
  have him_sub : Good.image restrict ⊆ Valid := by
    intro f hf
    rcases Finset.mem_image.mp hf with ⟨σ, hσ, rfl⟩
    exact Finset.mem_filter.mpr ⟨mem_univ _, fun i => (Finset.mem_filter.mp hσ).right i.val⟩
  have hcard_Valid : #Valid ≤ r ^ t := by
    let eV : {f : S → Fin b // f ∈ Valid} ≃ (∀ i : S, {j : Fin b // adj i.val j = true}) :=
      { toFun := fun f i => ⟨f.val i, (Finset.mem_filter.mp f.property).right i⟩
        invFun := fun g =>
          ⟨fun i => (g i).val, Finset.mem_filter.mpr ⟨mem_univ _, fun i => (g i).property⟩⟩
        left_inv := fun _ => Subtype.ext (funext fun _ => rfl)
        right_inv := fun _ => funext fun _ => Subtype.ext rfl }
    have heq : #Valid = ∏ i : S, #{j : Fin b | adj i.val j = true} := by
      rw [← Fintype.card_coe, Fintype.card_congr eV, Fintype.card_pi]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun j => by simp)
    rw [heq]
    calc ∏ i : S, #{j : Fin b | adj i.val j = true}
        ≤ ∏ _i : S, r := Finset.prod_le_prod fun i _ =>
            (Finset.mem_filter.mp (hSsub i.property)).right
      _ = r ^ t := by simp [hScard]
  have hfib_le : ∀ f ∈ Good.image restrict,
      #(Good.filter fun σ => restrict σ = f) ≤ (b - t).factorial := by
    intro f hf
    rcases Finset.mem_image.mp hf with ⟨σ₀, _, rfl⟩
    let toSubPerm (σ : Equiv.Perm (Fin b)) (hσ : restrict σ = restrict σ₀) :
        Equiv.Perm ↥(Sᶜ : Finset (Fin b)) :=
      { toFun := fun x =>
          ⟨(σ₀.symm * σ) x.val, Finset.mem_compl.mpr fun hmem => by
            have h1 : σ x.val = σ₀ ((σ₀.symm * σ) x.val) := by simp
            have h2 : σ ((σ₀.symm * σ) x.val) = σ₀ ((σ₀.symm * σ) x.val) :=
              congrFun hσ ⟨_, hmem⟩
            have h3 : x.val = (σ₀.symm * σ) x.val := σ.injective (h1.trans h2.symm)
            exact Finset.mem_compl.mp x.property (h3 ▸ hmem)⟩
        invFun := fun y =>
          ⟨(σ.symm * σ₀) y.val, Finset.mem_compl.mpr fun hmem => by
            have h1 : σ₀ y.val = σ ((σ.symm * σ₀) y.val) := by simp
            have h2 : σ ((σ.symm * σ₀) y.val) = σ₀ ((σ.symm * σ₀) y.val) :=
              congrFun hσ ⟨_, hmem⟩
            have h3 : y.val = (σ.symm * σ₀) y.val := σ₀.injective (h1.trans h2)
            exact Finset.mem_compl.mp y.property (h3 ▸ hmem)⟩
        left_inv := fun x => Subtype.ext (by simp)
        right_inv := fun y => Subtype.ext (by simp) }
    let F := Good.filter fun σ => restrict σ = restrict σ₀
    have hinj : Function.Injective (fun σ : F =>
        toSubPerm σ.val (Finset.mem_filter.mp σ.property).right) := by
      intro σ₁ σ₂ heq
      apply Subtype.ext
      apply Equiv.ext
      intro i
      by_cases hi : i ∈ S
      · have h1 := congrFun (Finset.mem_filter.mp σ₁.property).right ⟨i, hi⟩
        have h2 := congrFun (Finset.mem_filter.mp σ₂.property).right ⟨i, hi⟩
        exact h1.trans h2.symm
      · have hv := congrArg (fun τ : Equiv.Perm ↥(Sᶜ : Finset (Fin b)) =>
            (τ ⟨i, Finset.mem_compl.mpr hi⟩).val) heq
        exact σ₀.symm.injective hv
    have hcard_c : Fintype.card ↥(Sᶜ : Finset (Fin b)) = b - t := by
      have h1 : #(Sᶜ : Finset (Fin b)) + #S = b := by
        rw [Finset.card_compl_add_card, Fintype.card_fin]
      rw [hScard] at h1
      have h2 := Nat.sub_add_cancel htb
      rw [Fintype.card_coe]
      omega
    calc #F = Fintype.card F := (Fintype.card_coe F).symm
      _ ≤ Fintype.card (Equiv.Perm ↥(Sᶜ : Finset (Fin b))) := Fintype.card_le_of_injective _ hinj
      _ = (Fintype.card ↥(Sᶜ : Finset (Fin b))).factorial := Fintype.card_perm
      _ = (b - t).factorial := by rw [hcard_c]
  have hpart : #Good = ∑ f ∈ Good.image restrict, #(Good.filter fun σ => restrict σ = f) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := restrict) (t := Good.image restrict)
      (fun σ hσ => Finset.mem_image_of_mem restrict hσ)]
  calc #Good = ∑ f ∈ Good.image restrict, #(Good.filter fun σ => restrict σ = f) := hpart
    _ ≤ ∑ _f ∈ Good.image restrict, (b - t).factorial := Finset.sum_le_sum hfib_le
    _ = #(Good.image restrict) * (b - t).factorial := by simp
    _ ≤ #Valid * (b - t).factorial := Nat.mul_le_mul_right _ (Finset.card_le_card him_sub)
    _ ≤ r ^ t * (b - t).factorial := Nat.mul_le_mul_right _ hcard_Valid

private def pmCell (n : ℕ) (i j : Fin n) : Fin (n * n) :=
  ⟨i.val * n + j.val,
    lt_of_lt_of_le (Nat.add_lt_add_left j.isLt (i.val * n))
      ((Nat.succ_mul i.val n).symm ▸ Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt))⟩

private theorem pmCell_injective (n : ℕ) (i₁ j₁ i₂ j₂ : Fin n)
    (h : pmCell n i₁ j₁ = pmCell n i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hv : i₁.val * n + j₁.val = i₂.val * n + j₂.val := congrArg Fin.val h
  have hdiv : i₁.val = i₂.val := by
    have h1 : (i₁.val * n + j₁.val) / n = i₁.val := by
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.pos_of_ne_zero (by omega)),
        Nat.div_eq_of_lt j₁.isLt, Nat.add_zero]
    have h2 : (i₂.val * n + j₂.val) / n = i₂.val := by
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.pos_of_ne_zero (by omega)),
        Nat.div_eq_of_lt j₂.isLt, Nat.add_zero]
    rw [← h1, ← h2, hv]
  exact ⟨Fin.ext hdiv, Fin.ext (by rw [hdiv] at hv; omega)⟩

/-- Helper counting `true` entries in `List.finRange n` from index `k` onward. -/
private theorem countP_drop_finRange_eq_one_iff (n : ℕ) (f : Fin n → Bool) :
    ∀ (k : ℕ) (_hk : k ≤ n) (seen : Bool),
      (if seen then ((List.finRange n).drop k).countP f = 0
       else ((List.finRange n).drop k).countP f = 1) ↔
      (if hlt : k < n then
        match f ⟨k, hlt⟩, seen with
        | true, true => False
        | true, false => ((List.finRange n).drop (k + 1)).countP f = 0
        | false, true => ((List.finRange n).drop (k + 1)).countP f = 0
        | false, false => ((List.finRange n).drop (k + 1)).countP f = 1
       else seen = true) := by
  intro k hk seen
  by_cases hlt : k < n
  · have hdrop : (List.finRange n).drop k = ⟨k, hlt⟩ :: (List.finRange n).drop (k + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [hlt])]
      simp
    simp only [hlt, ↓reduceDIte, hdrop, List.countP_cons]
    cases hf : f ⟨k, hlt⟩ <;> cases seen <;> simp
  · have hkeq : k = n := by omega
    subst hkeq
    have hdrop : (List.finRange k).drop k = [] := by simp
    simp only [hlt, ↓reduceDIte, hdrop, List.countP_nil]
    cases seen <;> simp

/-- **Linear-size oblivious syntactic read-`2` upper bound for `isPermMatrix n`**: row-major then
column-major width-`2` verification computes `isPermMatrix n` in size `≤ 4 * n ^ 2 + 2` and
oblivious time `≤ 2 * n ^ 2` while querying every entry at most twice syntactically. -/
theorem exists_oblivious_readTwo_bp_isPermMatrix (n : ℕ) :
    ∃ Q : BranchingProgram (Fin (n * n)) Bool,
      Q.IsReadK 2 ∧ Q.IsSemanticReadK 2 ∧
      Q.RunsInTime (2 * n ^ 2) ∧ Q.IsOblivious (2 * n ^ 2) ∧
      Q.size ≤ 4 * n ^ 2 + 2 ∧
      ∀ x : Fin (n * n) → Bool, Q.eval x = isPermMatrix n x := by
  cases n with
  | zero =>
    refine ⟨BranchingProgram.const (Fin 0) Bool true, ?_, ?_, ?_, ?_, by decide, fun x => rfl⟩
    · intro l hl i; exact i.elim0
    · intro x i; exact i.elim0
    · intro x
      change BranchingProgram.Nodes.evalTime x
        (BranchingProgram.Nodes.node .empty (.sink true)) 0 ≤ 0
      rfl
    · exact ⟨fun s => Fin.elim0 s, fun _ _ ht => absurd ht (Nat.not_lt_zero _)⟩
  | succ m =>
    set n := m + 1
    let Node := Bool ⊕ (Bool × Fin n × Fin n × Bool)
    let coordOf (pass : Bool) (outer inner : Fin n) : Fin (n * n) :=
      if pass then pmCell n inner outer else pmCell n outer inner
    let stepNum (pass : Bool) (outer inner : Fin n) : ℕ :=
      (if pass then n * n else 0) + outer.val * n + inner.val
    have hstep_lt : ∀ pass outer inner, stepNum pass outer inner < 2 * n ^ 2 := by
      intro pass outer inner
      dsimp only [stepNum]
      have h1 : outer.val * n + inner.val < n * n := (pmCell n outer inner).isLt
      have hsq : n ^ 2 = n * n := sq n
      cases pass <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    let rankOf : Node → ℕ
      | .inl _ => 0
      | .inr (pass, outer, inner, _) => 2 * n ^ 2 - stepNum pass outer inner
    let nextOf (pass : Bool) (outer inner : Fin n) (seen b : Bool) : Node :=
      if seen && b then .inl false
      else
        let seen' := seen || b
        if hi : inner.val + 1 < n then
          .inr (pass, outer, ⟨inner.val + 1, hi⟩, seen')
        else if !seen' then .inl false
        else if ho : outer.val + 1 < n then
          .inr (pass, ⟨outer.val + 1, ho⟩, ⟨0, Nat.succ_pos m⟩, false)
        else if !pass then
          .inr (true, ⟨0, Nat.succ_pos m⟩, ⟨0, Nat.succ_pos m⟩, false)
        else .inl true
    have hrank_lt : ∀ pass outer inner seen b,
        rankOf (nextOf pass outer inner seen b) < rankOf (.inr (pass, outer, inner, seen)) := by
      intro pass outer inner seen b
      have hlt := hstep_lt pass outer inner
      have hsq : n ^ 2 = n * n := sq n
      dsimp only [nextOf]
      split_ifs with h1 hi h2 ho h3
      · dsimp only [rankOf]; omega
      · dsimp only [rankOf, stepNum] at hlt ⊢
        cases pass <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hlt ⊢ <;> omega
      · dsimp only [rankOf]; omega
      · dsimp only [rankOf, stepNum] at hlt ⊢
        have hi_eq : inner.val = m := by omega
        have hmul : (outer.val + 1) * n = outer.val * n + n := Nat.succ_mul outer.val n
        cases pass <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hlt ⊢ <;> omega
      · dsimp only [rankOf, stepNum] at hlt ⊢
        cases pass
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hlt ⊢
          have : outer.val * n + inner.val < n * n := (pmCell n outer inner).isLt
          omega
        · simp at h3
      · dsimp only [rankOf]; omega
    let G : BranchingProgram.Graph (Fin (n * n)) Bool Node :=
      { start := .inr (false, ⟨0, Nat.succ_pos m⟩, ⟨0, Nat.succ_pos m⟩, false)
        node := fun v => match v with
          | .inl b => .sink b
          | .inr (pass, outer, inner, seen) =>
            .branch (coordOf pass outer inner) (nextOf pass outer inner seen)
        rank := rankOf
        rank_lt := fun v i next a hv => by
          cases v with
          | inl b => simp at hv
          | inr st =>
            rcases st with ⟨pass, outer, inner, seen⟩
            cases hv
            exact hrank_lt pass outer inner seen a }
    obtain ⟨Q, idx, hQsz, hQstart, hQsink, hQbranch⟩ := exists_compiled_graph G
    have hcard : Q.size = 4 * n ^ 2 + 2 := by
      rw [hQsz]
      simp only [Node, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      ring
    -- Every sink walk from a state with `stepNum = s` visits strictly larger `stepNum`s,
    -- and each coordinate `c` appears at `t0 c` (pass 0) and `t1 c` (pass 1).
    let t0 (c : Fin (n * n)) : ℕ := c.val
    let t1 (c : Fin (n * n)) : ℕ := n * n + (c.val % n) * n + c.val / n
    have hstep_match : ∀ pass outer inner,
        stepNum pass outer inner =
          if pass then t1 (coordOf pass outer inner) else t0 (coordOf pass outer inner) := by
      intro pass outer inner
      cases pass
      · simp [stepNum, t0, coordOf, pmCell]
      · simp only [stepNum, t1, coordOf, ↓reduceIte, pmCell]
        have hdiv : (inner.val * n + outer.val) / n = inner.val := by
          rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos m),
            Nat.div_eq_of_lt outer.isLt, Nat.add_zero]
        have hmod : (inner.val * n + outer.val) % n = outer.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt outer.isLt]
        rw [hdiv, hmod]
    have hwalk_cnt : ∀ (r : ℕ) (v : Node), rankOf v = r →
        ∀ (l : List (Fin (n * n) × Bool)),
          BranchingProgram.Nodes.HasSinkWalk Q.nodes (idx v) l →
          ∀ c : Fin (n * n),
            (l.map Prod.fst).count c ≤
              match v with
              | .inl _ => 0
              | .inr (pass, outer, inner, _) =>
                (if stepNum pass outer inner ≤ t0 c then 1 else 0) +
                (if stepNum pass outer inner ≤ t1 c then 1 else 0) := by
      intro r
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        intro v hr l hl c
        cases v with
        | inl b =>
          have hst := (BranchingProgram.Nodes.hasSinkWalk_iff_stepOf Q.nodes (idx (.inl b)) l).mp hl
          have hst' : Q.nodes.stepOf (idx (.inl b)) = .sink b := hQsink (.inl b) b rfl
          rw [hst'] at hst
          subst hst; simp
        | inr st =>
          rcases st with ⟨pass, outer, inner, seen⟩
          have hst := (BranchingProgram.Nodes.hasSinkWalk_iff_stepOf Q.nodes
            (idx (.inr (pass, outer, inner, seen))) l).mp hl
          have hst' : Q.nodes.stepOf (idx (.inr (pass, outer, inner, seen))) =
              .branch (coordOf pass outer inner) (fun a => idx (nextOf pass outer inner seen a)) :=
            hQbranch (.inr (pass, outer, inner, seen)) (coordOf pass outer inner)
              (nextOf pass outer inner seen) rfl
          rw [hst'] at hst
          rcases hst with ⟨a, l', rfl, hl'⟩
          have hnxt_r : rankOf (nextOf pass outer inner seen a) < r :=
            hr ▸ hrank_lt pass outer inner seen a
          have hih := ih _ hnxt_r _ rfl l' hl' c
          rw [List.map_cons, List.count_cons]
          have hbound_nxt : (l'.map Prod.fst).count c ≤
              (if stepNum pass outer inner + 1 ≤ t0 c then 1 else 0) +
              (if stepNum pass outer inner + 1 ≤ t1 c then 1 else 0) := by
            cases hnv : nextOf pass outer inner seen a with
            | inl b => rw [hnv] at hih; dsimp only at hih; omega
            | inr st' =>
              rcases st' with ⟨p', o', i', s'⟩
              rw [hnv] at hih
              dsimp only at hih
              have hrlt : rankOf (.inr (p', o', i', s')) <
                  rankOf (.inr (pass, outer, inner, seen)) :=
                hnv ▸ hrank_lt pass outer inner seen a
              have hlt1 := hstep_lt pass outer inner
              have hlt2 := hstep_lt p' o' i'
              have hstep_gt : stepNum pass outer inner < stepNum p' o' i' := by
                dsimp only [rankOf] at hrlt; omega
              split_ifs at hih ⊢ <;> omega
          by_cases hceq : coordOf pass outer inner = c
          · subst hceq
            have hm := hstep_match pass outer inner
            simp only [beq_self_eq_true, ↓reduceIte]
            cases pass <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm <;>
              split_ifs at hbound_nxt ⊢ <;> omega
          · have hbeq : (coordOf pass outer inner == c) = false := beq_false_of_ne hceq
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte, add_zero]
            split_ifs at hbound_nxt ⊢ <;> omega
    have hread2 : Q.IsReadK 2 := by
      intro l hl c
      have hl' : BranchingProgram.Nodes.HasSinkWalk Q.nodes (idx G.start) l := hQstart ▸ hl
      have h := hwalk_cnt _ G.start rfl l hl' c
      dsimp only [G] at h
      split_ifs at h <;> omega
    have hsem2 : Q.IsSemanticReadK 2 := hread2.isSemanticReadK
    have htime : Q.RunsInTime (2 * n ^ 2) := by
      have hr := hsem2.runsInTime
      simpa only [Fintype.card_fin, sq] using hr
    -- Obliviousness: after `t` steps from `G.start`, either we are at a sink or at a state with
    -- `stepNum = t`.
    let sched : Fin (2 * n ^ 2) → Fin (n * n) := fun s =>
      if h : s.val < n * n then ⟨s.val, h⟩
      else
        let r := s.val - n * n
        pmCell n ⟨r % n, Nat.mod_lt r (Nat.succ_pos m)⟩
          ⟨r / n, (Nat.div_lt_iff_lt_mul (Nat.succ_pos m)).mpr (by
            have h1 : s.val < 2 * n ^ 2 := s.isLt
            have hsq : 2 * n ^ 2 = 2 * (n * n) := by rw [sq]
            have hnm : n * m.succ = n * n := rfl
            rw [hnm]
            dsimp only [r]
            omega)⟩
    have hiter : ∀ (x : Fin (n * n) → Bool) (t : ℕ),
        (∃ b, Q.iterStep x t Q.start = idx (.inl b)) ∨
        (∃ pass outer inner seen,
          Q.iterStep x t Q.start = idx (.inr (pass, outer, inner, seen)) ∧
          stepNum pass outer inner = t) := by
      intro x t
      induction t with
      | zero =>
        right
        exact ⟨false, ⟨0, Nat.succ_pos m⟩, ⟨0, Nat.succ_pos m⟩, false, hQstart, by simp [stepNum]⟩
      | succ t ih =>
        rw [BranchingProgram.iterStep_add, BranchingProgram.iterStep_succ,
          BranchingProgram.iterStep_zero]
        rcases ih with ⟨b, hb⟩ | ⟨pass, outer, inner, seen, hst, hnum⟩
        · left
          refine ⟨b, ?_⟩
          rw [hb, BranchingProgram.oneStep, hQsink (.inl b) b rfl]
        · rw [hst, BranchingProgram.oneStep, hQbranch (.inr (pass, outer, inner, seen))
            (coordOf pass outer inner) (nextOf pass outer inner seen) rfl]
          dsimp only [nextOf]
          split_ifs with h1 hi h2 ho h3
          · exact Or.inl ⟨false, rfl⟩
          · exact Or.inr ⟨pass, outer, ⟨inner.val + 1, hi⟩, seen || x (coordOf pass outer inner),
              rfl, by dsimp only [stepNum] at hnum ⊢; cases pass <;> simp at hnum ⊢ <;> omega⟩
          · exact Or.inl ⟨false, rfl⟩
          · refine Or.inr ⟨pass, ⟨outer.val + 1, ho⟩, ⟨0, Nat.succ_pos m⟩, false, rfl, ?_⟩
            have hi_eq : inner.val = m := by omega
            have hmul : (outer.val + 1) * n = outer.val * n + n := Nat.succ_mul outer.val n
            dsimp only [stepNum] at hnum ⊢
            cases pass <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hnum ⊢ <;> omega
          · cases pass
            · refine Or.inr ⟨true, ⟨0, Nat.succ_pos m⟩, ⟨0, Nat.succ_pos m⟩, false, rfl, ?_⟩
              have hi_eq : inner.val = m := by omega
              have ho_eq : outer.val = m := by omega
              have hmul : m * n + n = n * n := by
                have := Nat.succ_mul m n; simpa [n] using this.symm
              dsimp only [stepNum] at hnum ⊢
              simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hnum
              rw [ho_eq, hi_eq] at hnum
              simp only [↓reduceIte, zero_mul, add_zero]
              omega
            · simp at h3
          · exact Or.inl ⟨true, rfl⟩
    have hobl : Q.IsOblivious (2 * n ^ 2) := by
      refine ⟨sched, fun x t ht i next hbr => ?_⟩
      rcases hiter x t with ⟨b, hb⟩ | ⟨pass, outer, inner, seen, hst, hnum⟩
      · rw [hb, hQsink (.inl b) b rfl] at hbr; cases hbr
      · rw [hst, hQbranch (.inr (pass, outer, inner, seen))
          (coordOf pass outer inner) (nextOf pass outer inner seen) rfl] at hbr
        cases hbr
        dsimp only [sched, coordOf]
        cases pass
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hlt : t < n * n := by
            rw [← hnum]
            dsimp only [stepNum]
            simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
            exact (pmCell n outer inner).isLt
          rw [dite_eq_left hlt]
          apply Fin.ext
          dsimp only [pmCell]
          dsimp only [stepNum] at hnum
          simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hnum
          omega
        · simp only [↓reduceIte]
          dsimp only [stepNum] at hnum
          simp only [↓reduceIte] at hnum
          have hge : ¬ t < n * n := by omega
          rw [dite_eq_right hge]
          have hr : t - n * n = outer.val * n + inner.val := by omega
          have hdiv : (t - n * n) / n = outer.val := by
            rw [hr, Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos m),
              Nat.div_eq_of_lt inner.isLt, Nat.add_zero]
          have hmod : (t - n * n) % n = inner.val := by
            rw [hr, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt inner.isLt]
          congr 1 <;> exact Fin.ext (by simp [hdiv, hmod])
    -- Evaluation correctness by strong induction on `rankOf`.
    have heval : ∀ (x : Fin (n * n) → Bool) (r : ℕ) (v : Node), rankOf v = r →
        (Q.nodes.eval x (idx v) = true ↔
          match v with
          | .inl b => b = true
          | .inr (pass, outer, inner, seen) =>
            let tailCheck (p : Bool) (o : Fin n) (k : ℕ) (sn : Bool) : Prop :=
              let line (j : Fin n) := if p then x (pmCell n j o) else x (pmCell n o j)
              (if sn then ((List.finRange n).drop k).countP line = 0
               else ((List.finRange n).drop k).countP line = 1)
            let restOuters (p : Bool) (o0 : ℕ) : Prop :=
              ∀ o : Fin n, o0 ≤ o.val →
                ((List.finRange n).countP fun j =>
                  if p then x (pmCell n j o) else x (pmCell n o j)) = 1
            tailCheck pass outer inner.val seen ∧
            restOuters pass (outer.val + 1) ∧
            (pass = false → restOuters true 0)) := by
      intro x r
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        intro v hr
        cases v with
        | inl b =>
          rw [BranchingProgram.Nodes.eval_eq_of_stepOf_sink Q.nodes x (hQsink (.inl b) b rfl)]
        | inr st =>
          rcases st with ⟨pass, outer, inner, seen⟩
          rw [BranchingProgram.Nodes.eval_eq_of_stepOf_branch Q.nodes x
            (hQbranch (.inr (pass, outer, inner, seen)) (coordOf pass outer inner)
              (nextOf pass outer inner seen) rfl)]
          have hih := ih _ (hr ▸ hrank_lt pass outer inner seen (x (coordOf pass outer inner)))
            _ rfl
          rw [hih]
          set b := x (coordOf pass outer inner)
          have hb_eq : b = (if pass then x (pmCell n inner outer) else x (pmCell n outer inner)) :=
            by cases pass <;> rfl
          have hstep_tail := countP_drop_finRange_eq_one_iff n
            (fun j => if pass then x (pmCell n j outer) else x (pmCell n outer j))
            inner.val inner.isLt.le seen
          simp only [inner.isLt, ↓reduceDIte, ← hb_eq] at hstep_tail
          dsimp only [nextOf]
          by_cases hsb : (seen && b) = true
          · rw [ite_eq_left hsb]
            have hs : seen = true := (Bool.and_eq_true _ _).mp hsb |>.left
            have hb : b = true := (Bool.and_eq_true _ _).mp hsb |>.right
            rw [hs, hb] at hstep_tail
            constructor
            · intro h; cases h
            · intro h
              rw [hs] at h
              exact False.elim (hstep_tail.mp h.left)
          · rw [ite_eq_right hsb]
            by_cases hi : inner.val + 1 < n
            · rw [dite_eq_left hi]
              dsimp only
              refine and_congr_left fun _ => ?_
              rw [hstep_tail]
              cases hb : b <;> cases hs : seen <;> simp_all
            · rw [dite_eq_right hi]
              have hi_eq : inner.val + 1 = n := by omega
              have hdrop_nil : (List.finRange n).drop (inner.val + 1) = [] := by
                rw [hi_eq]; simp
              have htail_iff :
                  (if seen then
                      ((List.finRange n).drop inner.val).countP
                        (fun j => if pass then x (pmCell n j outer) else x (pmCell n outer j)) = 0
                    else
                      ((List.finRange n).drop inner.val).countP
                        (fun j =>
                          if pass then x (pmCell n j outer) else x (pmCell n outer j)) = 1) ↔
                  (seen || b) = true := by
                rw [hstep_tail, hdrop_nil, List.countP_nil]
                cases hb : b <;> cases hs : seen <;> simp_all
              by_cases hsn : (!(seen || b)) = true
              · rw [ite_eq_left hsn]
                have hf : (seen || b) = false := by
                  cases hor : (seen || b)
                  · rfl
                  · rw [hor] at hsn; cases hsn
                constructor
                · intro h; cases h
                · intro h
                  have h1 := htail_iff.mp h.left
                  rw [hf] at h1; cases h1
              · rw [ite_eq_right hsn]
                have ht : (seen || b) = true := by
                  cases hor : (seen || b)
                  · exact absurd (by simp [hor]) hsn
                  · rfl
                rw [htail_iff, ht]
                simp only [true_and]
                by_cases ho : outer.val + 1 < n
                · rw [dite_eq_left ho]
                  dsimp only
                  have hsplit : (∀ o : Fin n, outer.val + 1 ≤ o.val →
                        ((List.finRange n).countP fun j =>
                          if pass then x (pmCell n j o) else x (pmCell n o j)) = 1) ↔
                      (((List.finRange n).countP fun j =>
                          if pass then x (pmCell n j ⟨outer.val + 1, ho⟩)
                          else x (pmCell n ⟨outer.val + 1, ho⟩ j)) = 1 ∧
                        ∀ o : Fin n, outer.val + 2 ≤ o.val →
                          ((List.finRange n).countP fun j =>
                            if pass then x (pmCell n j o) else x (pmCell n o j)) = 1) := by
                    constructor
                    · intro h; exact ⟨h ⟨outer.val + 1, ho⟩ le_rfl,
                        fun o hle => h o (by omega)⟩
                    · rintro ⟨h1, h2⟩ o hle
                      by_cases heq : o.val = outer.val + 1
                      · have : o = ⟨outer.val + 1, ho⟩ := Fin.ext heq
                        subst this; exact h1
                      · exact h2 o (by omega)
                  simpa only [List.drop_zero, Bool.false_eq_true, ↓reduceIte, hsplit] using
                    and_assoc.symm
                · rw [dite_eq_right ho]
                  have hrest_empty : ∀ o : Fin n, outer.val + 1 ≤ o.val →
                      ((List.finRange n).countP fun j =>
                        if pass then x (pmCell n j o) else x (pmCell n o j)) = 1 :=
                    fun o hle => absurd (lt_of_le_of_lt hle o.isLt) ho
                  cases pass
                  · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, true_implies,
                      List.drop_zero]
                    constructor
                    · rintro ⟨h0, h1, _⟩
                      refine ⟨fun o hle => hrest_empty o hle, fun o _ => ?_⟩
                      by_cases ho0 : o.val = 0
                      · have : o = ⟨0, Nat.succ_pos m⟩ := Fin.ext ho0
                        subst this; exact h0
                      · exact h1 o (by omega)
                    · rintro ⟨_, hc⟩
                      exact ⟨hc ⟨0, Nat.succ_pos m⟩ (Nat.zero_le _),
                        fun o _ => hc o (Nat.zero_le _), fun hc' => by cases hc'⟩
                  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_iff]
                    exact ⟨fun o hle => hrest_empty o hle, fun hc => by cases hc⟩
    refine ⟨Q, hread2, hsem2, htime, hobl, hcard.le, fun x => ?_⟩
    rw [Bool.eq_iff_iff]
    have h0 := heval x (rankOf G.start) G.start rfl
    have hstart_ev : Q.eval x = Q.nodes.eval x (idx G.start) := by
      rw [BranchingProgram.eval, hQstart]
    rw [hstart_ev, h0]
    simp only [G, Bool.false_eq_true, ↓reduceIte, List.drop_zero, true_implies]
    simp only [isPermMatrix, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      beq_iff_eq]
    constructor
    · rintro ⟨hr0, hr1, hc⟩
      refine ⟨fun i => ?_, fun j => hc j (Nat.zero_le _)⟩
      by_cases hi0 : i.val = 0
      · have : i = ⟨0, Nat.succ_pos m⟩ := Fin.ext hi0
        subst this; exact hr0
      · exact hr1 i (by omega)
    · rintro ⟨hr, hc⟩
      exact ⟨hr ⟨0, Nat.succ_pos m⟩, fun o _ => hr o, fun o _ => hc o⟩

private def permMat {n : ℕ} (π : Equiv.Perm (Fin n)) : Fin (n * n) → Bool :=
  fun c =>
    if h : 0 < n then
      decide (π ⟨c.val / n, (Nat.div_lt_iff_lt_mul h).mpr c.isLt⟩ =
        ⟨c.val % n, Nat.mod_lt c.val h⟩)
    else false

private theorem permMat_cell {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    permMat π (pmCell n i j) = decide (π i = j) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 i)
  simp only [permMat, hn, ↓reduceDIte, pmCell]
  have hdiv : (i.val * n + j.val) / n = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (i.val * n + j.val) % n = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  simp [Fin.ext_iff, hdiv, hmod]

private theorem filter_finRange_eq_singleton {n : ℕ} (a : Fin n) :
    (List.finRange n).filter (fun x => decide (x = a)) = [a] := by
  have hnd : ((List.finRange n).filter (fun x => decide (x = a))).Nodup :=
    (List.nodup_finRange n).filter _
  have hmem : ∀ x, x ∈ (List.finRange n).filter (fun x => decide (x = a)) ↔ x = a := by
    intro x; simp
  cases hl : (List.finRange n).filter (fun x => decide (x = a)) with
  | nil => exact absurd ((hmem a).mpr rfl) (by rw [hl]; simp)
  | cons b t =>
    have hb : b = a := (hmem b).mp (by rw [hl]; simp)
    rw [hb] at hl ⊢
    cases t with
    | nil => rfl
    | cons c t' =>
      have hc : c = a := (hmem c).mp (by rw [hl]; simp)
      rw [hc] at hl
      rw [hl] at hnd
      simp at hnd

private theorem isPermMatrix_permMat {n : ℕ} (π : Equiv.Perm (Fin n)) :
    isPermMatrix n (permMat π) = true := by
  simp only [isPermMatrix, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    beq_iff_eq]
  constructor
  · intro i
    have heq : (fun j : Fin n => permMat π (pmCell n i j)) = fun j => decide (j = π i) :=
      funext fun j => by rw [permMat_cell, decide_eq_decide, eq_comm]
    change ((List.finRange n).countP fun j => permMat π (pmCell n i j)) = 1
    rw [heq, List.countP_eq_length_filter, filter_finRange_eq_singleton]; rfl
  · intro j
    have heq : (fun i : Fin n => permMat π (pmCell n i j)) = fun i => decide (i = π.symm j) :=
      funext fun i => by
        rw [permMat_cell, decide_eq_decide]
        exact Equiv.eq_symm_apply π |>.symm
    change ((List.finRange n).countP fun i => permMat π (pmCell n i j)) = 1
    rw [heq, List.countP_eq_length_filter, filter_finRange_eq_singleton]; rfl

private theorem isPermMatrix_iff_finset {n : ℕ} (x : Fin (n * n) → Bool) :
    isPermMatrix n x = true ↔
      (∀ i : Fin n, #{j : Fin n | x (pmCell n i j) = true} = 1) ∧
      (∀ j : Fin n, #{i : Fin n | x (pmCell n i j) = true} = 1) := by
  have hcount : ∀ f : Fin n → Bool, (List.finRange n).countP f = #{j : Fin n | f j = true} := by
    intro f
    rw [List.countP_eq_length_filter]
    have hnd : ((List.finRange n).filter f).Nodup := (List.nodup_finRange n).filter f
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext j
    simp
  simp only [isPermMatrix, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    beq_iff_eq]
  exact and_congr
    (forall_congr' fun i => by rw [hcount]; rfl)
    (forall_congr' fun j => by rw [hcount]; rfl)

private theorem isPermMatrix_update_flip_false {n : ℕ} (π : Equiv.Perm (Fin n)) (c : Fin (n * n)) :
    isPermMatrix n (Function.update (permMat π) c (!(permMat π c))) = false := by
  rw [Bool.eq_false_iff]
  intro htrue
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 c
  let i : Fin n := ⟨c.val / n, (Nat.div_lt_iff_lt_mul hn).mpr c.isLt⟩
  let j₀ : Fin n := ⟨c.val % n, Nat.mod_lt c.val hn⟩
  have hceq : pmCell n i j₀ = c := Fin.ext (Nat.div_add_mod' c.val n)
  have hrow := ((isPermMatrix_iff_finset _).mp htrue).left i
  by_cases hp : π i = j₀
  · have hemp : (univ.filter fun j : Fin n =>
        Function.update (permMat π) c (!(permMat π c)) (pmCell n i j) = true) = ∅ := by
      ext j
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      by_cases hjj : j = j₀
      · subst hjj
        rw [hceq, Function.update_self, ← hceq, permMat_cell, hp]
        simp
      · have hne : pmCell n i j ≠ c := fun heq =>
          hjj (pmCell_injective n i j i j₀ (heq.trans hceq.symm)).right
        rw [Function.update_of_ne hne, permMat_cell, hp]
        simp [Ne.symm hjj]
    rw [hemp, Finset.card_empty] at hrow
    omega
  · have htwo : ({j₀, π i} : Finset (Fin n)) ⊆ univ.filter fun j : Fin n =>
        Function.update (permMat π) c (!(permMat π c)) (pmCell n i j) = true := by
      intro j hj
      rw [mem_filter]
      refine ⟨mem_univ j, ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · rw [hceq, Function.update_self, ← hceq, permMat_cell]
        simp [hp]
      · rw [Finset.mem_singleton.mp hj']
        have hne : pmCell n i (π i) ≠ c := fun heq =>
          hp (pmCell_injective n i (π i) i j₀ (heq.trans hceq.symm)).right
        rw [Function.update_of_ne hne, permMat_cell]
        simp
    have hcard2 : ({j₀, π i} : Finset (Fin n)).card = 2 := Finset.card_pair (Ne.symm hp)
    have hle := Finset.card_le_card htwo
    omega

private theorem walk_active_of_eq_on {ι α : Type*} [DecidableEq α] {n : ℕ}
    {P : NBP ι α n} {u v : Fin n} (π : NBP.Walk P u v) {x y : ι → α}
    (heq : ∀ i ∈ π.tests.map Prod.fst, x i = y i) (hact : π.Active x) : π.Active y := by
  rw [NBP.Walk.active_iff_all_tests] at hact ⊢
  rw [List.all_eq_true] at hact ⊢
  intro p hp
  have hpx := hact p hp
  have hmem : p.fst ∈ π.tests.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hp
  rw [← heq p.fst hmem]
  exact hpx

private theorem exists_cut_edge_of_source_walk {m V : ℕ} {α : Type*} [DecidableEq α]
    (P : NBP (Fin m) α V) (thr : ℕ) {v : Fin V} (π : NBP.Walk P P.sourceNode v) {x : Fin m → α}
    (hact : π.Active x) (hhi : thr < (P.reachVars P.sourceNode v).card) :
    ∃ (e : NBP.Edge P) (π₁ : NBP.Walk P P.sourceNode e.tail)
      (π₂ : NBP.Walk P e.head v),
      π₁.Active x ∧ e.on x = true ∧ π₂.Active x ∧
      (P.reachVars P.sourceNode e.tail).card ≤ thr ∧
      thr < (P.reachVars P.sourceNode e.head).card := by
  have hrec : ∀ {u v : Fin V} (π : NBP.Walk P u v) (π₀ : NBP.Walk P P.sourceNode u),
      π₀.Active x → π.Active x →
      (P.reachVars P.sourceNode u).card ≤ thr →
      thr < (P.reachVars P.sourceNode v).card →
      ∃ (e : NBP.Edge P) (π₁ : NBP.Walk P P.sourceNode e.tail)
        (π₂ : NBP.Walk P e.head v),
        π₁.Active x ∧ e.on x = true ∧ π₂.Active x ∧
        (P.reachVars P.sourceNode e.tail).card ≤ thr ∧
        thr < (P.reachVars P.sourceNode e.head).card := by
    intro u v π
    induction π with
    | nil u => intro _ _ _ h1 h2; omega
    | @cons u w v e ht hh rest ih =>
      intro π₀ hπ₀ hact h1 h2
      rcases hact with ⟨he_on, hrest_on⟩
      by_cases hw : thr < (P.reachVars P.sourceNode w).card
      · subst ht hh
        exact ⟨e, π₀, rest, hπ₀, he_on, hrest_on, h1, hw⟩
      · have hw_le : (P.reachVars P.sourceNode w).card ≤ thr := by omega
        let hstep : NBP.Walk P u w := NBP.Walk.cons e ht hh (.nil w)
        have hstep_on : hstep.Active x := by simp [hstep, NBP.Walk.Active, he_on]
        exact ih (π₀.append hstep) ((NBP.Walk.active_append x π₀ hstep).mpr ⟨hπ₀, hstep_on⟩)
          hrest_on hw_le h2
  have hlo : (P.reachVars P.sourceNode P.sourceNode).card ≤ thr := by
    rw [NBP.reachVars_self, Finset.card_empty]
    exact Nat.zero_le thr
  exact hrec π (.nil P.sourceNode) trivial hact hlo hhi

private theorem pow_seven_le_choose_div_eight {n : ℕ} :
    7 ^ (n / 8) ≤ n.choose (n / 8) := by
  set k := n / 8
  have h8k : 8 * k ≤ n := Nat.mul_div_le n 8
  have hfact : ∀ j : ℕ, j ≤ k → 7 ^ j * j.factorial ≤ n.descFactorial j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hih := ih (Nat.le_of_succ_le hj)
      rw [Nat.descFactorial_succ, pow_succ, Nat.factorial_succ]
      have hfac : 7 * (j + 1) ≤ n - j := by omega
      calc 7 ^ j * 7 * ((j + 1) * j.factorial)
          = (7 * (j + 1)) * (7 ^ j * j.factorial) := by ring
        _ ≤ (n - j) * n.descFactorial j := Nat.mul_le_mul hfac hih
  have hdesc := hfact k le_rfl
  have hch : n.choose k * k.factorial = n.descFactorial k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm]
  rw [← hch] at hdesc
  exact Nat.le_of_mul_le_mul_right hdesc (Nat.factorial_pos k)

private theorem choose_mono_le_half {n : ℕ} :
    ∀ {k a : ℕ}, k ≤ a → a ≤ n / 2 → n.choose k ≤ n.choose a := by
  intro k a hka ha
  induction hka with
  | refl => exact le_rfl
  | @step j hkj ih =>
    have hprev := ih (Nat.le_of_succ_le ha)
    have hstep : n.choose j * (j + 1) ≤ n.choose (j + 1) * (j + 1) := by
      have hle : j + 1 ≤ n - j := by omega
      have hrec : n.choose j * (n - j) = (j + 1) * n.choose (j + 1) := by
        have h1 := Nat.descFactorial_eq_factorial_mul_choose n j
        have h2 := Nat.descFactorial_eq_factorial_mul_choose n (j + 1)
        rw [Nat.descFactorial_succ, h1, Nat.factorial_succ] at h2
        have h3 : j.factorial * (n.choose j * (n - j)) =
            j.factorial * ((j + 1) * n.choose (j + 1)) := by
          linarith
        exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos j) h3
      calc n.choose j * (j + 1) ≤ n.choose j * (n - j) := Nat.mul_le_mul_left _ hle
        _ = (j + 1) * n.choose (j + 1) := hrec
        _ = n.choose (j + 1) * (j + 1) := Nat.mul_comm _ _
    exact hprev.trans (Nat.le_of_mul_le_mul_right hstep (Nat.succ_pos j))

private theorem card_perm_filter_le_factorial {k : ℕ} (adj : Fin k → Fin k → Bool) :
    #{σ : Equiv.Perm (Fin k) | ∀ i, adj i (σ i) = true} ≤ k.factorial := by
  calc _ ≤ Fintype.card (Equiv.Perm (Fin k)) := Finset.card_le_univ _
    _ = k.factorial := by rw [Fintype.card_perm, Fintype.card_fin]

private theorem nine_pow_le_eight_pow_mul_perm_fiber {n a : ℕ} (hn : 16 ≤ n) (ha : a ≤ n)
    (adjA : Fin a → Fin a → Bool) (adjC : Fin (n - a) → Fin (n - a) → Bool)
    (hcntA : ∑ i : Fin a, #{j : Fin a | adjA i j = true} ≤ (n * n + 1) / 2)
    (hcntC : ∑ i : Fin (n - a), #{j : Fin (n - a) | adjC i j = true} ≤ (n * n + 1) / 2) :
    9 ^ (n / 12) *
      (#{σ : Equiv.Perm (Fin a) | ∀ i, adjA i (σ i) = true} *
        #{τ : Equiv.Perm (Fin (n - a)) | ∀ i, adjC i (τ i) = true}) ≤
      8 ^ (n / 12) * n.factorial := by
  by_cases hbal : n / 8 ≤ a ∧ n / 8 ≤ n - a
  · have hA_le := card_perm_filter_le_factorial adjA
    have hC_le := card_perm_filter_le_factorial adjC
    have hchoose_ge : n.choose (n / 8) ≤ n.choose a := by
      rcases le_or_gt a (n / 2) with hle | hgt
      · exact choose_mono_le_half hbal.left hle
      · have hsym : n.choose a = n.choose (n - a) := (Nat.choose_symm ha).symm
        rw [hsym]
        exact choose_mono_le_half hbal.right (by omega)
    have h7 : 7 ^ (n / 8) ≤ n.choose a := pow_seven_le_choose_div_eight.trans hchoose_ge
    have h9le : 9 ^ (n / 12) ≤ 8 ^ (n / 12) * n.choose a := by
      calc 9 ^ (n / 12) ≤ (8 * 7) ^ (n / 12) := Nat.pow_le_pow_left (by decide) _
        _ = 8 ^ (n / 12) * 7 ^ (n / 12) := Nat.mul_pow 8 7 _
        _ ≤ 8 ^ (n / 12) * 7 ^ (n / 8) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
        _ ≤ 8 ^ (n / 12) * n.choose a := Nat.mul_le_mul_left _ h7
    calc 9 ^ (n / 12) * (#{σ : Equiv.Perm (Fin a) | ∀ i, adjA i (σ i) = true} *
            #{τ : Equiv.Perm (Fin (n - a)) | ∀ i, adjC i (τ i) = true})
        ≤ (8 ^ (n / 12) * n.choose a) * (a.factorial * (n - a).factorial) :=
          Nat.mul_le_mul h9le (Nat.mul_le_mul hA_le hC_le)
      _ = 8 ^ (n / 12) * (n.choose a * a.factorial * (n - a).factorial) := by ring
      _ = 8 ^ (n / 12) * n.factorial := by
          rw [Nat.choose_mul_factorial_mul_factorial ha]
  · have hskew : ∀ {b : ℕ} (hb_le : b ≤ n) (hb_ge : n - n / 8 < b)
        (adj : Fin b → Fin b → Bool)
        (hcnt : ∑ i : Fin b, #{j : Fin b | adj i j = true} ≤ (n * n + 1) / 2),
        9 ^ (n / 12) * #{σ : Equiv.Perm (Fin b) | ∀ i, adj i (σ i) = true} *
          (n - b).factorial ≤ 8 ^ (n / 12) * n.factorial := by
      intro b hb_le hb_ge adj hcnt
      set r := 4 * b / 5
      set t := b / 10
      have htb : t ≤ b := Nat.div_le_self b 10
      let Heavy : Finset (Fin b) := univ.filter fun i : Fin b => r < #{j : Fin b | adj i j = true}
      have hheavy_mul : (r + 1) * #Heavy ≤ (n * n + 1) / 2 := by
        calc (r + 1) * #Heavy = ∑ _i ∈ Heavy, (r + 1) := by simp [Nat.mul_comm]
          _ ≤ ∑ i ∈ Heavy, #{j : Fin b | adj i j = true} :=
              Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).right
          _ ≤ ∑ i : Fin b, #{j : Fin b | adj i j = true} :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ ≤ (n * n + 1) / 2 := hcnt
      have hheavy_le : #Heavy ≤ b - t := by
        by_contra hgt
        push Not at hgt
        have hbt1 : b - t + 1 ≤ #Heavy := hgt
        have h1 : 10 * (b - t + 1) ≥ 9 * b := by omega
        have h2 : 5 * (r + 1) ≥ 4 * b := by omega
        have h3 : 8 * b ≥ 7 * n + 1 := by omega
        have hdiv : 2 * ((n * n + 1) / 2) ≤ n * n + 1 := Nat.mul_div_le (n * n + 1) 2
        have hmul_lt : (n * n + 1) / 2 < (r + 1) * (b - t + 1) := by nlinarith
        have hmul_le : (r + 1) * (b - t + 1) ≤ (r + 1) * #Heavy := Nat.mul_le_mul_left _ hbt1
        omega
      have hlight : t ≤ #(univ.filter fun i : Fin b => #{j : Fin b | adj i j = true} ≤ r) := by
        have hcompl : Heavyᶜ = univ.filter fun i : Fin b => #{j : Fin b | adj i j = true} ≤ r := by
          ext i; simp [Heavy]
        rw [← hcompl, Finset.card_compl, Fintype.card_fin]
        omega
      have hperm := permCount_le_pow_mul_factorial htb adj hlight
      have hratio : ∀ j : ℕ, j ≤ t → 9 ^ j * r ^ j * (b - j).factorial ≤ 8 ^ j * b.factorial := by
        intro j
        induction j with
        | zero => intro _; simp
        | succ j ih =>
          intro hj
          have hih := ih (Nat.le_of_succ_le hj)
          have hstep : 9 * r ≤ 8 * (b - j) := by omega
          have hbj : b - j = (b - (j + 1)) + 1 := by omega
          have hfact_step : (b - j).factorial = (b - j) * (b - (j + 1)).factorial := by
            conv_lhs => rw [hbj, Nat.factorial_succ, ← hbj]
          calc 9 ^ (j + 1) * r ^ (j + 1) * (b - (j + 1)).factorial
              = (9 * r) * (9 ^ j * r ^ j * (b - (j + 1)).factorial) := by ring
            _ ≤ (8 * (b - j)) * (9 ^ j * r ^ j * (b - (j + 1)).factorial) :=
                Nat.mul_le_mul_right _ hstep
            _ = 8 * (9 ^ j * r ^ j * ((b - j) * (b - (j + 1)).factorial)) := by ring
            _ = 8 * (9 ^ j * r ^ j * (b - j).factorial) := by rw [← hfact_step]
            _ ≤ 8 * (8 ^ j * b.factorial) := Nat.mul_le_mul_left 8 hih
            _ = 8 ^ (j + 1) * b.factorial := by ring
      have ht_ge : n / 12 ≤ t := by omega
      have h9t := hratio t le_rfl
      have hmono : 9 ^ (n / 12) * (r ^ t * (b - t).factorial) ≤ 8 ^ (n / 12) * b.factorial := by
        have hmul8 : 8 ^ (t - n / 12) * (9 ^ (n / 12) * (r ^ t * (b - t).factorial)) ≤
            8 ^ (t - n / 12) * (8 ^ (n / 12) * b.factorial) := by
          have hpow8 : 8 ^ (t - n / 12) * 8 ^ (n / 12) = 8 ^ t := by
            rw [← pow_add, Nat.sub_add_cancel ht_ge]
          have hpow9 : 8 ^ (t - n / 12) * 9 ^ (n / 12) ≤ 9 ^ t := by
            calc 8 ^ (t - n / 12) * 9 ^ (n / 12)
                ≤ 9 ^ (t - n / 12) * 9 ^ (n / 12) :=
                  Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
              _ = 9 ^ t := by rw [← pow_add, Nat.sub_add_cancel ht_ge]
          calc 8 ^ (t - n / 12) * (9 ^ (n / 12) * (r ^ t * (b - t).factorial))
              = (8 ^ (t - n / 12) * 9 ^ (n / 12)) * (r ^ t * (b - t).factorial) := by ring
            _ ≤ 9 ^ t * (r ^ t * (b - t).factorial) := Nat.mul_le_mul_right _ hpow9
            _ = 9 ^ t * r ^ t * (b - t).factorial := by ring
            _ ≤ 8 ^ t * b.factorial := h9t
            _ = 8 ^ (t - n / 12) * (8 ^ (n / 12) * b.factorial) := by rw [← hpow8]; ring
        exact Nat.le_of_mul_le_mul_left hmul8 (Nat.pow_pos (by decide))
      have hfact_mul : b.factorial * (n - b).factorial ≤ n.factorial := by
        have hch := Nat.choose_mul_factorial_mul_factorial hb_le
        have h1 : 1 ≤ n.choose b := Nat.choose_pos hb_le
        calc b.factorial * (n - b).factorial = 1 * (b.factorial * (n - b).factorial) := by ring
          _ ≤ n.choose b * (b.factorial * (n - b).factorial) := Nat.mul_le_mul_right _ h1
          _ = n.factorial := by rw [← Nat.mul_assoc, hch]
      calc 9 ^ (n / 12) * #{σ : Equiv.Perm (Fin b) | ∀ i, adj i (σ i) = true} * (n - b).factorial
          ≤ (9 ^ (n / 12) * (r ^ t * (b - t).factorial)) * (n - b).factorial :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hperm)
        _ ≤ (8 ^ (n / 12) * b.factorial) * (n - b).factorial := Nat.mul_le_mul_right _ hmono
        _ = 8 ^ (n / 12) * (b.factorial * (n - b).factorial) := by ring
        _ ≤ 8 ^ (n / 12) * n.factorial := Nat.mul_le_mul_left _ hfact_mul
    by_cases ha_lt : a < n / 8
    · have hc_ge : n - n / 8 < n - a := by omega
      have hA_le : #{σ : Equiv.Perm (Fin a) | ∀ i, adjA i (σ i) = true} ≤
          (n - (n - a)).factorial := by
        have haeq : a = n - (n - a) := by omega
        rw [← haeq]
        exact card_perm_filter_le_factorial adjA
      calc 9 ^ (n / 12) * (#{σ : Equiv.Perm (Fin a) | ∀ i, adjA i (σ i) = true} *
              #{τ : Equiv.Perm (Fin (n - a)) | ∀ i, adjC i (τ i) = true})
          = 9 ^ (n / 12) * #{τ : Equiv.Perm (Fin (n - a)) | ∀ i, adjC i (τ i) = true} *
              #{σ : Equiv.Perm (Fin a) | ∀ i, adjA i (σ i) = true} := by ring
        _ ≤ 9 ^ (n / 12) * #{τ : Equiv.Perm (Fin (n - a)) | ∀ i, adjC i (τ i) = true} *
              (n - (n - a)).factorial := Nat.mul_le_mul_left _ hA_le
        _ ≤ 8 ^ (n / 12) * n.factorial := hskew (Nat.sub_le n a) hc_ge adjC hcntC
    · have hc_lt : n - a < n / 8 := by omega
      have ha_ge : n - n / 8 < a := by omega
      have hC_le := card_perm_filter_le_factorial adjC
      calc 9 ^ (n / 12) * (#{σ : Equiv.Perm (Fin a) | ∀ i, adjA i (σ i) = true} *
              #{τ : Equiv.Perm (Fin (n - a)) | ∀ i, adjC i (τ i) = true})
          = 9 ^ (n / 12) * #{σ : Equiv.Perm (Fin a) | ∀ i, adjA i (σ i) = true} *
              #{τ : Equiv.Perm (Fin (n - a)) | ∀ i, adjC i (τ i) = true} := by ring
        _ ≤ 9 ^ (n / 12) * #{σ : Equiv.Perm (Fin a) | ∀ i, adjA i (σ i) = true} *
              (n - a).factorial := Nat.mul_le_mul_left _ hC_le
        _ ≤ 8 ^ (n / 12) * n.factorial := hskew ha ha_ge adjA hcntA

private theorem hybrid_cell_mem_iff {n : ℕ} {Ae : Finset (Fin (n * n))}
    (cellOf : Fin n → Fin (n * n)) (x₁ x₂ : Fin n)
    (hcard : #{k : Fin n | (if cellOf k ∈ Ae then decide (k = x₁) else decide (k = x₂)) = true} =
      1) :
    cellOf x₁ ∈ Ae ↔ cellOf x₂ ∈ Ae := by
  constructor
  · intro h1
    by_contra h2
    have hne : x₁ ≠ x₂ := fun heq => h2 (heq ▸ h1)
    have hsub : ({x₁, x₂} : Finset (Fin n)) ⊆ univ.filter fun k : Fin n =>
        (if cellOf k ∈ Ae then decide (k = x₁) else decide (k = x₂)) = true := by
      intro k hk
      rw [mem_filter]
      refine ⟨mem_univ k, ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · simp [h1]
      · rw [Finset.mem_singleton.mp hk']; simp [h2]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hle
    omega
  · intro h2
    by_contra h1
    have hemp : (univ.filter fun k : Fin n =>
        (if cellOf k ∈ Ae then decide (k = x₁) else decide (k = x₂)) = true) = ∅ := by
      ext k
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      by_cases hk : cellOf k ∈ Ae
      · have hne : k ≠ x₁ := fun heq => h1 (heq ▸ hk)
        simp [hk, hne]
      · have hne : k ≠ x₂ := fun heq => hk (heq ▸ h2)
        simp [hk, hne]
    rw [hemp, Finset.card_empty] at hcard
    omega

/-- **Pure-`ℕ` exponential syntactic read-once `NBP` lower bound for `isPermMatrix n`** (after
Krause, Meinel, and Waack 1991; Jukna 1988): for all `n ≥ 16`, every syntactic read-once `NBP`
recognizing `isPermMatrix n` satisfies `9 ^ (n / 12) ≤ 8 ^ (n / 12) * P.wireCount` and
`2 ^ (n / 72) ≤ P.wireCount`. -/
theorem isPermMatrix_readOne_nbp_lower_bound {n V : ℕ} (hn : 16 ≤ n)
    (P : NBP (Fin (n * n)) Bool V) (hread : P.IsReadK 1)
    (hcomp : ∀ x, P.Accepts x ↔ isPermMatrix n x = true) :
    9 ^ (n / 12) ≤ 8 ^ (n / 12) * P.wireCount ∧ 2 ^ (n / 72) ≤ P.wireCount := by
  classical
  have hreadW := (NBP.isReadK_iff_walks P).mp hread
  -- Every accepting walk on `permMat π` tests every coordinate `c : Fin (n * n)`.
  have hfull_reach : (P.reachVars P.sourceNode P.targetNode).card = n * n := by
    have hacc : P.Accepts (permMat (Equiv.refl (Fin n))) :=
      (hcomp _).mpr (isPermMatrix_permMat _)
    obtain ⟨πw, hπw⟩ := (NBP.accepts_iff_exists_active_walk P _).mp hacc
    have hall : ∀ c : Fin (n * n), c ∈ P.reachVars P.sourceNode P.targetNode := fun c => by
      by_contra hnot
      have hnot_in : c ∉ πw.tests.map Prod.fst := fun hmem =>
        hnot ((NBP.mem_reachVars P).mpr ⟨πw, hmem⟩)
      let y := Function.update (permMat (Equiv.refl (Fin n))) c
        (!(permMat (Equiv.refl (Fin n)) c))
      have hact_y : πw.Active y := walk_active_of_eq_on πw (fun d hd => by
        have hne : d ≠ c := fun heq => hnot_in (heq ▸ hd)
        exact (Function.update_of_ne hne _ _).symm) hπw
      have htrue : isPermMatrix n y = true :=
        (hcomp y).mp ((NBP.accepts_iff_exists_active_walk P y).mpr ⟨πw, hact_y⟩)
      have hfalse := isPermMatrix_update_flip_false (Equiv.refl (Fin n)) c
      rw [hfalse] at htrue; cases htrue
    have huniv : P.reachVars P.sourceNode P.targetNode = univ :=
      Finset.eq_univ_iff_forall.mpr hall
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  -- Define the cut fiber for each edge `e : NBP.Edge P`.
  let Fiber (e : NBP.Edge P) : Finset (Equiv.Perm (Fin n)) :=
    univ.filter fun π =>
      (P.reachVars P.sourceNode e.tail).card ≤ n * n / 2 ∧
      n * n / 2 < (P.reachVars P.sourceNode e.head).card ∧
      (∃ π₁ : NBP.Walk P P.sourceNode e.tail, π₁.Active (permMat π)) ∧
      e.on (permMat π) = true ∧
      (∃ π₂ : NBP.Walk P e.head P.targetNode, π₂.Active (permMat π))
  have hcover : ∀ π : Equiv.Perm (Fin n), ∃ e : NBP.Edge P, π ∈ Fiber e := fun π => by
    have hacc : P.Accepts (permMat π) := (hcomp _).mpr (isPermMatrix_permMat π)
    obtain ⟨πw, hπw⟩ := (NBP.accepts_iff_exists_active_walk P _).mp hacc
    have hhi : n * n / 2 < (P.reachVars P.sourceNode P.targetNode).card := by
      rw [hfull_reach]
      have hnn : 2 ≤ n * n := by nlinarith
      omega
    obtain ⟨e, π₁, π₂, h1, he, h2, hlo, hhi'⟩ :=
      exists_cut_edge_of_source_walk P (n * n / 2) πw hπw hhi
    exact ⟨e, Finset.mem_filter.mpr ⟨mem_univ π, hlo, hhi', ⟨π₁, h1⟩, he, ⟨π₂, h2⟩⟩⟩
  have hfib_bound : ∀ e : NBP.Edge P, 9 ^ (n / 12) * #(Fiber e) ≤ 8 ^ (n / 12) * n.factorial := by
    intro e
    by_cases hemp : (Fiber e).Nonempty
    · obtain ⟨π₀, hπ₀⟩ := hemp
      rcases Finset.mem_filter.mp hπ₀ with ⟨_, hlo, hhi, ⟨π₁₀, _⟩, _, ⟨π₂₀, _⟩⟩
      let eSet : Finset (Fin (n * n)) := e.label.elim ∅ fun p => {p.fst}
      have heSet_card : #eSet ≤ 1 := by
        dsimp only [eSet]; cases e.label <;> simp
      have hdisj_head : Disjoint (P.reachVars P.sourceNode e.head)
          (P.reachVars e.head P.targetNode) := by
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        obtain ⟨w₁, hw₁⟩ := (NBP.mem_reachVars P).mp hc1
        obtain ⟨w₂, hw₂⟩ := (NBP.mem_reachVars P).mp hc2
        have hcnt := hreadW (w₁.append w₂) c
        rw [NBP.Walk.tests_append, List.map_append, List.count_append] at hcnt
        have h1 := List.count_pos_iff.mpr hw₁
        have h2 := List.count_pos_iff.mpr hw₂
        omega
      have heSet_sub : eSet ⊆ P.reachVars P.sourceNode e.head := by
        intro c hc
        dsimp only [eSet] at hc
        cases hlab : e.label with
        | none => rw [hlab] at hc; simp at hc
        | some p =>
          rw [hlab] at hc
          simp only [Option.elim, Finset.mem_singleton] at hc
          subst hc
          refine (NBP.mem_reachVars P).mpr ⟨π₁₀.append (.cons e rfl rfl (.nil e.head)), ?_⟩
          rw [NBP.Walk.tests_append, List.map_append]
          refine List.mem_append_right _ ?_
          simp [NBP.Walk.tests, hlab]
      have hdisj_tail_eSet : Disjoint (P.reachVars P.sourceNode e.tail) eSet := by
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        obtain ⟨w₁, hw₁⟩ := (NBP.mem_reachVars P).mp hc1
        dsimp only [eSet] at hc2
        cases hlab : e.label with
        | none => rw [hlab] at hc2; simp at hc2
        | some p =>
          rw [hlab] at hc2
          simp only [Option.elim, Finset.mem_singleton] at hc2
          subst hc2
          have hcnt := hreadW (w₁.append (.cons e rfl rfl π₂₀)) p.fst
          rw [NBP.Walk.tests_append, List.map_append, List.count_append] at hcnt
          have h1 := List.count_pos_iff.mpr hw₁
          have h2 : 1 ≤ ((NBP.Walk.cons e rfl rfl π₂₀).tests.map Prod.fst).count p.fst :=
            List.count_pos_iff.mpr (by simp [NBP.Walk.tests, hlab])
          omega
      have htail_sub_head : P.reachVars P.sourceNode e.tail ⊆ P.reachVars P.sourceNode e.head :=
        NBP.reachVars_subset_of_hasWalk_right P ⟨.cons e rfl rfl (.nil e.head)⟩
      have htail_sub_compl : P.reachVars P.sourceNode e.tail ⊆
          (P.reachVars e.head P.targetNode ∪ eSet)ᶜ := by
        intro c hc
        rw [Finset.mem_compl, Finset.mem_union]
        rintro (h1 | h2)
        · exact Finset.disjoint_left.mp hdisj_head (htail_sub_head hc) h1
        · exact Finset.disjoint_left.mp hdisj_tail_eSet hc h2
      have hcompl_ge : n * n / 2 ≤ #(P.reachVars e.head P.targetNode ∪ eSet)ᶜ := by
        have hdisj_union : Disjoint (P.reachVars e.head P.targetNode) eSet :=
          (Finset.disjoint_of_subset_left heSet_sub hdisj_head).symm
        have hhead_le : #(P.reachVars e.head P.targetNode) ≤
            n * n - #(P.reachVars P.sourceNode e.head) := by
          have hsum := Finset.card_union_of_disjoint hdisj_head
          have hle := Finset.card_le_univ (P.reachVars P.sourceNode e.head ∪
            P.reachVars e.head P.targetNode)
          rw [Fintype.card_fin] at hle
          omega
        rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hdisj_union]
        omega
      obtain ⟨Ae, htail_sub_Ae, hAe_sub_compl, hAe_card⟩ :=
        Finset.exists_subsuperset_card_eq htail_sub_compl hlo hcompl_ge
      let Be : Finset (Fin (n * n)) := Aeᶜ
      have hBe_card : #Be = (n * n + 1) / 2 := by
        rw [Finset.card_compl, Fintype.card_fin, hAe_card]; omega
      have hAe_disj_suf : Disjoint Ae (P.reachVars e.head P.targetNode) :=
        Finset.disjoint_of_subset_left hAe_sub_compl
          (Finset.disjoint_of_subset_right Finset.subset_union_left disjoint_compl_left)
      have hAe_disj_eSet : Disjoint Ae eSet :=
        Finset.disjoint_of_subset_left hAe_sub_compl
          (Finset.disjoint_of_subset_right Finset.subset_union_right disjoint_compl_left)
      -- Hybrid rectangle property: for any `π ∈ Fiber e`, gluing `permMat π` on `Ae` with
      -- `permMat π₀` on `Be` yields a permutation matrix!
      have hhybrid : ∀ π ∈ Fiber e,
          isPermMatrix n (fun c => if c ∈ Ae then permMat π c else permMat π₀ c) = true := by
        intro π hπ
        rcases Finset.mem_filter.mp hπ with ⟨_, _, _, ⟨π₁, hπ₁⟩, _, _⟩
        rcases Finset.mem_filter.mp hπ₀ with ⟨_, _, _, _, he₀, ⟨π₂, hπ₂⟩⟩
        let h : Fin (n * n) → Bool := fun c => if c ∈ Ae then permMat π c else permMat π₀ c
        have h1 : π₁.Active h := walk_active_of_eq_on π₁ (fun c hc => by
          have hcAe : c ∈ Ae := htail_sub_Ae ((NBP.mem_reachVars P).mpr ⟨π₁, hc⟩)
          simp [h, hcAe]) hπ₁
        have he_on : e.on h = true := by
          change e.wire.on h = true
          cases hlab : e.wire.label with
          | none => simp [NBP.Wire.on, hlab]
          | some p =>
            have hp_notAe : p.fst ∉ Ae := Finset.disjoint_right.mp hAe_disj_eSet (by
              simp [eSet, NBP.Edge.label, hlab])
            have he₀' : e.wire.on (permMat π₀) = true := he₀
            simpa [NBP.Wire.on, hlab, h, hp_notAe] using he₀'
        have h2 : π₂.Active h := walk_active_of_eq_on π₂ (fun c hc => by
          have hc_notAe : c ∉ Ae :=
            Finset.disjoint_right.mp hAe_disj_suf ((NBP.mem_reachVars P).mpr ⟨π₂, hc⟩)
          simp [h, hc_notAe]) hπ₂
        have hfull : (π₁.append (.cons e rfl rfl π₂)).Active h :=
          (NBP.Walk.active_append h π₁ (.cons e rfl rfl π₂)).mpr ⟨h1, he_on, h2⟩
        exact (hcomp h).mp ((NBP.accepts_iff_exists_active_walk P h).mpr ⟨_, hfull⟩)
      -- Fixed row/col partition from `π₀`.
      let SA : Finset (Fin n) := univ.filter fun i => pmCell n i (π₀ i) ∈ Ae
      let TA : Finset (Fin n) := SA.image π₀
      have hTA_mem : ∀ j : Fin n, j ∈ TA ↔ pmCell n (π₀.symm j) j ∈ Ae := fun j => by
        simp only [TA, Finset.mem_image, SA, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; simpa using hi
        · intro h; exact ⟨π₀.symm j, by simpa using h, by simp⟩
      have hTA_card : #TA = #SA := Finset.card_image_of_injective SA π₀.injective
      set a := #SA
      have ha_le : a ≤ n := (Finset.card_le_univ SA).trans (by simp)
      have hSC_card : #(SAᶜ : Finset (Fin n)) = n - a := by
        rw [Finset.card_compl, Fintype.card_fin]
      have hTC_card : #(TAᶜ : Finset (Fin n)) = n - a := by
        rw [Finset.card_compl, Fintype.card_fin, hTA_card]
      -- Every `π ∈ Fiber e` respects the block partition (`SA → TA` in `Ae`, `SAᶜ → TAᶜ` in `Be`).
      have hblock : ∀ π ∈ Fiber e,
          (∀ i ∈ SA, π i ∈ TA ∧ pmCell n i (π i) ∈ Ae) ∧
          (∀ i ∉ SA, π i ∉ TA ∧ pmCell n i (π i) ∈ Be) := by
        intro π hπ
        have hpm := (isPermMatrix_iff_finset _).mp (hhybrid π hπ)
        let h : Fin (n * n) → Bool := fun c => if c ∈ Ae then permMat π c else permMat π₀ c
        have hrow_iff : ∀ i : Fin n, pmCell n i (π i) ∈ Ae ↔ i ∈ SA := fun i => by
          have hr : #{j : Fin n | (if pmCell n i j ∈ Ae then decide (j = π i)
              else decide (j = π₀ i)) = true} = 1 := by
            convert hpm.left i using 2
            ext j
            simp only [mem_filter, mem_univ, true_and]
            split_ifs <;> simp [permMat_cell, eq_comm]
          simpa [SA] using hybrid_cell_mem_iff (pmCell n i) (π i) (π₀ i) hr
        have hcol_iff : ∀ j : Fin n, pmCell n (π.symm j) j ∈ Ae ↔ j ∈ TA := fun j => by
          have hc : #{i : Fin n | (if pmCell n i j ∈ Ae then decide (i = π.symm j)
              else decide (i = π₀.symm j)) = true} = 1 := by
            convert hpm.right j using 2
            ext i
            simp only [mem_filter, mem_univ, true_and]
            split_ifs <;> simp [permMat_cell, Equiv.eq_symm_apply]
          exact (hybrid_cell_mem_iff (fun i => pmCell n i j) (π.symm j) (π₀.symm j) hc).trans
            (hTA_mem j).symm
        refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · have hAe := (hrow_iff i).mpr hi
          exact ⟨(hcol_iff (π i)).mp (by simpa using hAe), hAe⟩
        · have hnotAe : pmCell n i (π i) ∉ Ae := fun h' => hi ((hrow_iff i).mp h')
          refine ⟨fun hTA => hnotAe (by simpa using (hcol_iff (π i)).mpr hTA),
            Finset.mem_compl.mpr hnotAe⟩
      -- Map `Fiber e` injectively into valid block permutations on `Fin a × Fin (n - a)`.
      let eSA : Fin a ≃ SA := (Fintype.equivFinOfCardEq (by simp [a])).symm
      let eTA : Fin a ≃ TA := (Fintype.equivFinOfCardEq (by simp [hTA_card, a])).symm
      let eSC : Fin (n - a) ≃ (SAᶜ : Finset (Fin n)) :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hSC_card)).symm
      let eTC : Fin (n - a) ≃ (TAᶜ : Finset (Fin n)) :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hTC_card)).symm
      let adjA (u v : Fin a) : Bool := decide (pmCell n (eSA u).val (eTA v).val ∈ Ae)
      let adjC (u v : Fin (n - a)) : Bool := decide (pmCell n (eSC u).val (eTC v).val ∈ Be)
      let GoodA := univ.filter fun σ : Equiv.Perm (Fin a) => ∀ u, adjA u (σ u) = true
      let GoodC := univ.filter fun τ : Equiv.Perm (Fin (n - a)) => ∀ u, adjC u (τ u) = true
      have hfib_le_prod : #(Fiber e) ≤ #GoodA * #GoodC := by
        let mapA (π : Equiv.Perm (Fin n)) (hπ : π ∈ Fiber e) : Equiv.Perm (Fin a) :=
          { toFun := fun u => eTA.symm ⟨π (eSA u).val, ((hblock π hπ).left _ (eSA u).property).left⟩
            invFun := fun v => eSA.symm ⟨π.symm (eTA v).val, by
              by_contra hnot
              have hnotTA := ((hblock π hπ).right _ hnot).left
              have hmem : π (π.symm (eTA v).val) ∈ TA := by simp
              exact hnotTA hmem⟩
            left_inv := fun u => by
              apply eSA.injective
              apply Subtype.ext
              simp
            right_inv := fun v => by
              apply eTA.injective
              apply Subtype.ext
              simp }
        let mapC (π : Equiv.Perm (Fin n)) (hπ : π ∈ Fiber e) : Equiv.Perm (Fin (n - a)) :=
          { toFun := fun u =>
              eTC.symm ⟨π (eSC u).val,
                Finset.mem_compl.mpr
                  ((hblock π hπ).right _ (Finset.mem_compl.mp (eSC u).property)).left⟩
            invFun := fun v => eSC.symm ⟨π.symm (eTC v).val, Finset.mem_compl.mpr fun hmem => by
              have hTA := ((hblock π hπ).left _ hmem).left
              have hnotTA := Finset.mem_compl.mp (eTC v).property
              rw [Equiv.apply_symm_apply] at hTA
              exact hnotTA hTA⟩
            left_inv := fun u => by
              apply eSC.injective
              apply Subtype.ext
              simp
            right_inv := fun v => by
              apply eTC.injective
              apply Subtype.ext
              simp }
        have hinj : Function.Injective (fun π : Fiber e =>
            ((⟨mapA π.val π.property, Finset.mem_filter.mpr ⟨mem_univ _, fun u => by
                simp only [adjA, mapA, Equiv.coe_fn_mk, Equiv.apply_symm_apply, decide_eq_true_eq]
                exact ((hblock π.val π.property).left _ (eSA u).property).right⟩⟩ : GoodA),
             (⟨mapC π.val π.property, Finset.mem_filter.mpr ⟨mem_univ _, fun u => by
                simp only [adjC, mapC, Equiv.coe_fn_mk, Equiv.apply_symm_apply, decide_eq_true_eq]
                exact ((hblock π.val π.property).right _
                  (Finset.mem_compl.mp (eSC u).property)).right⟩⟩ : GoodC))) := by
          intro π₁ π₂ heq
          have hA := congrArg (fun p => p.fst.val) heq
          have hC := congrArg (fun p => p.snd.val) heq
          apply Subtype.ext
          apply Equiv.ext
          intro i
          by_cases hi : i ∈ SA
          · have hu := congrArg (fun σ : Equiv.Perm (Fin a) => (eTA (σ (eSA.symm ⟨i, hi⟩))).val) hA
            simpa [mapA] using hu
          · have hu := congrArg (fun τ : Equiv.Perm (Fin (n - a)) =>
                (eTC (τ (eSC.symm ⟨i, Finset.mem_compl.mpr hi⟩))).val) hC
            simpa [mapC] using hu
        calc #(Fiber e) = Fintype.card (Fiber e) := (Fintype.card_coe _).symm
          _ ≤ Fintype.card (GoodA × GoodC) := Fintype.card_le_of_injective _ hinj
          _ = #GoodA * #GoodC := by rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
      have hcntA : ∑ u : Fin a, #{v : Fin a | adjA u v = true} ≤ (n * n + 1) / 2 := by
        have hsum_eq : (∑ u : Fin a, #{v : Fin a | adjA u v = true}) =
            #(univ.filter fun uv : Fin a × Fin a => adjA uv.fst uv.snd = true) := by
          rw [Finset.card_filter, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.card_filter]
        rw [hsum_eq]
        have hinj : Set.InjOn (fun uv : Fin a × Fin a => pmCell n (eSA uv.fst).val (eTA uv.snd).val)
            (univ.filter fun uv : Fin a × Fin a => adjA uv.fst uv.snd = true) := by
          intro p₁ _ p₂ _ h
          have ⟨h1, h2⟩ := pmCell_injective n _ _ _ _ h
          exact Prod.ext (eSA.injective (Subtype.ext h1)) (eTA.injective (Subtype.ext h2))
        have hsub : (univ.filter fun uv : Fin a × Fin a => adjA uv.fst uv.snd = true).image
            (fun uv => pmCell n (eSA uv.fst).val (eTA uv.snd).val) ⊆ Ae := by
          intro c hc
          rcases Finset.mem_image.mp hc with ⟨uv, huv, rfl⟩
          exact of_decide_eq_true (Finset.mem_filter.mp huv).right
        calc #(univ.filter fun uv : Fin a × Fin a => adjA uv.fst uv.snd = true)
            = #((univ.filter fun uv : Fin a × Fin a => adjA uv.fst uv.snd = true).image
                (fun uv => pmCell n (eSA uv.fst).val (eTA uv.snd).val)) :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ #Ae := Finset.card_le_card hsub
          _ ≤ (n * n + 1) / 2 := by rw [hAe_card]; omega
      have hcntC : ∑ u : Fin (n - a), #{v : Fin (n - a) | adjC u v = true} ≤ (n * n + 1) / 2 := by
        have hsum_eq : (∑ u : Fin (n - a), #{v : Fin (n - a) | adjC u v = true}) =
            #(univ.filter fun uv : Fin (n - a) × Fin (n - a) => adjC uv.fst uv.snd = true) := by
          rw [Finset.card_filter, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.card_filter]
        rw [hsum_eq]
        have hinj : Set.InjOn
            (fun uv : Fin (n - a) × Fin (n - a) => pmCell n (eSC uv.fst).val (eTC uv.snd).val)
            (univ.filter fun uv : Fin (n - a) × Fin (n - a) => adjC uv.fst uv.snd = true) := by
          intro p₁ _ p₂ _ h
          have ⟨h1, h2⟩ := pmCell_injective n _ _ _ _ h
          exact Prod.ext (eSC.injective (Subtype.ext h1)) (eTC.injective (Subtype.ext h2))
        have hsub : (univ.filter fun uv : Fin (n - a) × Fin (n - a) =>
            adjC uv.fst uv.snd = true).image
            (fun uv => pmCell n (eSC uv.fst).val (eTC uv.snd).val) ⊆ Be := by
          intro c hc
          rcases Finset.mem_image.mp hc with ⟨uv, huv, rfl⟩
          exact of_decide_eq_true (Finset.mem_filter.mp huv).right
        calc #(univ.filter fun uv : Fin (n - a) × Fin (n - a) => adjC uv.fst uv.snd = true)
            = #((univ.filter fun uv : Fin (n - a) × Fin (n - a) => adjC uv.fst uv.snd = true).image
                (fun uv => pmCell n (eSC uv.fst).val (eTC uv.snd).val)) :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ #Be := Finset.card_le_card hsub
          _ = (n * n + 1) / 2 := hBe_card
      exact (Nat.mul_le_mul_left _ hfib_le_prod).trans
        (nine_pow_le_eight_pow_mul_perm_fiber hn ha_le adjA adjC hcntA hcntC)
    · have h0 : #(Fiber e) = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hemp)
      rw [h0, mul_zero]; exact Nat.zero_le _
  have htotal : n.factorial ≤ ∑ e : NBP.Edge P, #(Fiber e) := by
    have hsub : (univ : Finset (Equiv.Perm (Fin n))) ⊆ univ.biUnion Fiber := by
      intro π _
      obtain ⟨e, he⟩ := hcover π
      exact Finset.mem_biUnion.mpr ⟨e, mem_univ e, he⟩
    calc n.factorial = Fintype.card (Equiv.Perm (Fin n)) := by
          rw [Fintype.card_perm, Fintype.card_fin]
      _ = #(univ : Finset (Equiv.Perm (Fin n))) := (Finset.card_univ).symm
      _ ≤ #(univ.biUnion Fiber) := Finset.card_le_card hsub
      _ ≤ ∑ e : NBP.Edge P, #(Fiber e) := Finset.card_biUnion_le
  have h9mul : 9 ^ (n / 12) * n.factorial ≤ (8 ^ (n / 12) * P.wireCount) * n.factorial := by
    calc 9 ^ (n / 12) * n.factorial
        ≤ 9 ^ (n / 12) * ∑ e : NBP.Edge P, #(Fiber e) := Nat.mul_le_mul_left _ htotal
      _ = ∑ e : NBP.Edge P, 9 ^ (n / 12) * #(Fiber e) := Finset.mul_sum _ _ _
      _ ≤ ∑ _e : NBP.Edge P, (8 ^ (n / 12) * n.factorial) :=
          Finset.sum_le_sum fun e _ => hfib_bound e
      _ = Fintype.card (NBP.Edge P) * (8 ^ (n / 12) * n.factorial) := by simp
      _ = (8 ^ (n / 12) * P.wireCount) * n.factorial := by rw [NBP.card_edge]; ring
  have h9 : 9 ^ (n / 12) ≤ 8 ^ (n / 12) * P.wireCount :=
    Nat.le_of_mul_le_mul_right h9mul (Nat.factorial_pos n)
  have h2 : 2 ^ (n / 72) ≤ P.wireCount := by
    set q := n / 72
    have h6q : 6 * q ≤ n / 12 := by omega
    have hmul : 8 ^ (n / 12) * 2 ^ q ≤ 8 ^ (n / 12) * P.wireCount := by
      calc 8 ^ (n / 12) * 2 ^ q
          = 8 ^ (n / 12 - 6 * q) * (8 ^ (6 * q) * 2 ^ q) := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h6q]
        _ = 8 ^ (n / 12 - 6 * q) * ((8 ^ 6 * 2) ^ q) := by
            rw [pow_mul, ← Nat.mul_pow]
        _ ≤ 9 ^ (n / 12 - 6 * q) * ((9 ^ 6) ^ q) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _)
              (Nat.pow_le_pow_left (by decide : 8 ^ 6 * 2 ≤ 9 ^ 6) q)
        _ = 9 ^ (n / 12) := by rw [← pow_mul, ← pow_add, Nat.sub_add_cancel h6q]
        _ ≤ 8 ^ (n / 12) * P.wireCount := h9
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide))
  exact ⟨h9, h2⟩

/-- **Semantic read-once deterministic `BP` lower bound for `isPermMatrix n`**: combining
`isSemanticReadK_one_iff_isReadK_one` with `isPermMatrix_readOne_nbp_lower_bound` transfers the
identical exponential bound to every all-input semantic read-once deterministic program (and its
negation, by `isSemanticReadK_compl_iff`). -/
theorem isPermMatrix_semanticReadOne_bp_lower_bound {n : ℕ} (hn : 16 ≤ n) (b : Bool)
    (P : BranchingProgram (Fin (n * n)) Bool) (hsem : P.IsSemanticReadK 1)
    (hcomp : ∀ x, P.eval x = (isPermMatrix n x == b)) :
    9 ^ (n / 12) ≤ 8 ^ (n / 12) * (3 * P.size + 1) ∧ 2 ^ (n / 72) ≤ 3 * P.size + 1 := by
  let Q : BranchingProgram (Fin (n * n)) Bool := if b then P else P.compl
  have hQ_sem : Q.IsSemanticReadK 1 := by
    dsimp only [Q]; cases b
    · simpa only [Bool.false_eq_true, ↓reduceIte, BranchingProgram.isSemanticReadK_compl_iff]
        using hsem
    · simpa only [↓reduceIte] using hsem
  have hQ_read : Q.IsReadK 1 :=
    (BranchingProgram.isSemanticReadK_one_iff_isReadK_one Q).mp hQ_sem
  have hQ_sz : Q.size = P.size := by dsimp only [Q]; cases b <;> rfl
  have hQ_eval : ∀ x, Q.eval x = isPermMatrix n x := fun x => by
    dsimp only [Q]; cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, BranchingProgram.eval_compl, hcomp x]
      cases isPermMatrix n x <;> rfl
    · simp only [↓reduceIte, hcomp x]
      cases isPermMatrix n x <;> rfl
  have hcomp_nbp : ∀ x, Q.toNBP.Accepts x ↔ isPermMatrix n x = true := fun x => by
    rw [BranchingProgram.accepts_toNBP_iff, hQ_eval]
  obtain ⟨h9, h2⟩ := isPermMatrix_readOne_nbp_lower_bound hn Q.toNBP hQ_read.toNBP hcomp_nbp
  have hw : Q.toNBP.wireCount ≤ 3 * P.size + 1 := by
    have h := BranchingProgram.wireCount_toNBP_le_card_add_one Q
    simpa only [Fintype.card_bool, hQ_sz] using h
  exact ⟨h9.trans (Nat.mul_le_mul_left _ hw), h2.trans hw⟩

/-! ### Part 3: All-`k` explosion — semantic read-`2` / read-`1` vs. syntactic read-`k` `NBP` -/

/-- Triangular index `(max u v) * (max u v - 1) / 2 + min u v` mapping distinct vertices
`u ≠ v` of `Fin (2 * m)` symmetrically into `Fin (m * (2 * m - 1))`. -/
@[expose]
def matchingEdgeIdx {m : ℕ} (u v : Fin (2 * m)) (hne : u ≠ v) : Fin (m * (2 * m - 1)) :=
  let a := min u.val v.val
  let b := max u.val v.val
  ⟨b * (b - 1) / 2 + a, by
    have hab : a < b := by
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      · simp only [a, b, Nat.min_eq_left h.le, Nat.max_eq_right h.le]; exact h
      · simp only [a, b, Nat.min_eq_right h.le, Nat.max_eq_left h.le]; exact h
    have hb : b < 2 * m := max_lt u.isLt v.isLt
    have htri : b * (b - 1) / 2 + b ≤ (2 * m - 1) * (2 * m - 2) / 2 + (2 * m - 1) := by
      have hb1 : b ≤ 2 * m - 1 := by omega
      exact Nat.add_le_add (Nat.div_le_div_right (Nat.mul_le_mul hb1 (by omega))) hb1
    have htop : (2 * m - 1) * (2 * m - 2) / 2 + (2 * m - 1) = m * (2 * m - 1) := by
      have heven : 2 * (m - 1) = 2 * m - 2 := by omega
      rw [← heven, Nat.mul_left_comm, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
      cases m with
      | zero => omega
      | succ k => rw [Nat.add_sub_cancel, ← Nat.mul_succ, Nat.mul_comm]
    omega⟩

private theorem matchingEdgeIdx_symm {m : ℕ} (u v : Fin (2 * m)) (hne : u ≠ v) :
    matchingEdgeIdx u v hne = matchingEdgeIdx v u hne.symm := by
  apply Fin.ext
  dsimp only [matchingEdgeIdx]
  rw [Nat.min_comm, Nat.max_comm]

private theorem tri_div_two_add (b : ℕ) (hb : 1 ≤ b) :
    b * (b - 1) / 2 + b = (b + 1) * b / 2 := by
  have heven : 2 ∣ b * (b - 1) := by
    rcases Nat.even_or_odd b with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨k * (b - 1), ?_⟩; subst hk; ring
    · refine ⟨b * k, ?_⟩; have : b - 1 = 2 * k := by omega
      rw [this]; ring
  have h1 : 2 * (b * (b - 1) / 2 + b) = 2 * ((b + 1) * b / 2) := by
    have he2 : 2 ∣ (b + 1) * b := by
      rcases Nat.even_or_odd b with ⟨k, hk⟩ | ⟨k, hk⟩
      · refine ⟨(b + 1) * k, ?_⟩; subst hk; ring
      · refine ⟨(k + 1) * b, ?_⟩; have : b + 1 = 2 * (k + 1) := by omega
        rw [this]; ring
    rw [Nat.mul_add, Nat.mul_div_cancel' heven, Nat.mul_div_cancel' he2]
    cases b with
    | zero => omega
    | succ b' => simp only [Nat.add_sub_cancel]; ring
  omega

private theorem matchingEdgeIdx_eq_iff {m : ℕ} {u₁ v₁ u₂ v₂ : Fin (2 * m)}
    (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) :
    matchingEdgeIdx u₁ v₁ h₁ = matchingEdgeIdx u₂ v₂ h₂ ↔
      (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
  constructor
  · intro heq
    have hv := congrArg Fin.val heq
    dsimp only [matchingEdgeIdx] at hv
    set a₁ := min u₁.val v₁.val
    set b₁ := max u₁.val v₁.val
    set a₂ := min u₂.val v₂.val
    set b₂ := max u₂.val v₂.val
    have hab₁ : a₁ < b₁ := by
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne h₁) with h | h
      · simp only [a₁, b₁, Nat.min_eq_left h.le, Nat.max_eq_right h.le]; exact h
      · simp only [a₁, b₁, Nat.min_eq_right h.le, Nat.max_eq_left h.le]; exact h
    have hab₂ : a₂ < b₂ := by
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne h₂) with h | h
      · simp only [a₂, b₂, Nat.min_eq_left h.le, Nat.max_eq_right h.le]; exact h
      · simp only [a₂, b₂, Nat.min_eq_right h.le, Nat.max_eq_left h.le]; exact h
    have hb_eq : b₁ = b₂ := by
      have htri_lt : ∀ {a x y : ℕ}, a < x → x < y →
          x * (x - 1) / 2 + a < y * (y - 1) / 2 := fun {a x y} hax hxy => by
        have h1 : x * (x - 1) / 2 + a < (x + 1) * x / 2 := by
          rw [← tri_div_two_add x (by omega)]; omega
        have h2 : (x + 1) * x / 2 ≤ y * (y - 1) / 2 :=
          Nat.div_le_div_right (Nat.mul_le_mul hxy (by omega))
        omega
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have := htri_lt hab₁ hlt; omega
      · have := htri_lt hab₂ hgt; omega
    have ha_eq : a₁ = a₂ := by rw [hb_eq] at hv; omega
    rcases le_or_gt u₁.val v₁.val with h1 | h1 <;> rcases le_or_gt u₂.val v₂.val with h2 | h2
    · left
      simp only [a₁, b₁, a₂, b₂, Nat.min_eq_left h1, Nat.max_eq_right h1,
        Nat.min_eq_left h2, Nat.max_eq_right h2] at ha_eq hb_eq
      exact ⟨Fin.ext ha_eq, Fin.ext hb_eq⟩
    · right
      simp only [a₁, b₁, a₂, b₂, Nat.min_eq_left h1, Nat.max_eq_right h1,
        Nat.min_eq_right h2.le, Nat.max_eq_left h2.le] at ha_eq hb_eq
      exact ⟨Fin.ext ha_eq, Fin.ext hb_eq⟩
    · right
      simp only [a₁, b₁, a₂, b₂, Nat.min_eq_right h1.le, Nat.max_eq_left h1.le,
        Nat.min_eq_left h2, Nat.max_eq_right h2] at ha_eq hb_eq
      exact ⟨Fin.ext hb_eq, Fin.ext ha_eq⟩
    · left
      simp only [a₁, b₁, a₂, b₂, Nat.min_eq_right h1.le, Nat.max_eq_left h1.le,
        Nat.min_eq_right h2.le, Nat.max_eq_left h2.le] at ha_eq hb_eq
      exact ⟨Fin.ext hb_eq, Fin.ext ha_eq⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact matchingEdgeIdx_symm u₁ v₁ h₁

/-- **Perfect-matching inner product (`matchingIP m`)** on `m * (2 * m - 1)` undirected edge bits
and `2 * m` vertex payload bits (`N = m * (2 * m + 1)` bits total): evaluates to `true` iff the
edge bits form a `1`-regular simple graph (perfect matching) on `Fin (2 * m)` and the `𝔽₂` sum
of `y u && y v` over all matched edges `{u, v}` equals `1`. -/
@[expose]
def matchingIP (m : ℕ) (w : Fin (m * (2 * m - 1)) ⊕ Fin (2 * m) → Bool) : Bool :=
  let oneReg := (List.finRange (2 * m)).all fun u =>
    (((List.finRange (2 * m)).filter fun v =>
      if h : u ≠ v then w (Sum.inl (matchingEdgeIdx u v h)) else false).length) == 1
  let ip := (List.finRange (2 * m)).foldl (fun acc v =>
    (List.finRange (2 * m)).foldl (fun a u =>
      if h : u < v then
        if w (Sum.inl (matchingEdgeIdx u v (Fin.ne_of_lt h))) &&
            w (Sum.inr u) && w (Sum.inr v) then !a else a
      else a) acc) false
  oneReg && ip

private inductive MatchingNode (m : ℕ) : Type
  | sink (b : Bool)
  | edgeStep (u : Fin (2 * m)) (j : Fin (2 * m - 1)) (acc seen : Bool)
  | yFirst (p : {p : Fin (2 * m) × Fin (2 * m) // p.snd < p.fst}) (acc : Bool)
  | ySecond (p : {p : Fin (2 * m) × Fin (2 * m) // p.snd < p.fst}) (acc : Bool)

private def matchingNodeEquiv (m : ℕ) :
    MatchingNode m ≃
      Bool ⊕
      (Fin (2 * m) × Fin (2 * m - 1) × Bool × Bool) ⊕
      ({p : Fin (2 * m) × Fin (2 * m) // p.snd < p.fst} × Bool) ⊕
      ({p : Fin (2 * m) × Fin (2 * m) // p.snd < p.fst} × Bool) where
  toFun
    | .sink b => .inl b
    | .edgeStep u j acc seen => .inr (.inl (u, j, acc, seen))
    | .yFirst p acc => .inr (.inr (.inl (p, acc)))
    | .ySecond p acc => .inr (.inr (.inr (p, acc)))
  invFun
    | .inl b => .sink b
    | .inr (.inl (u, j, acc, seen)) => .edgeStep u j acc seen
    | .inr (.inr (.inl (p, acc))) => .yFirst p acc
    | .inr (.inr (.inr (p, acc))) => .ySecond p acc
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | ⟨_, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

private theorem card_lt_pairs_fin (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.snd < p.fst} = n * (n - 1) / 2 := by
  classical
  have h1 : Fintype.card {p : Fin n × Fin n // p.snd < p.fst} =
      #(univ.filter fun p : Fin n × Fin n => p.snd < p.fst) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun p => by simp)
  rw [h1]
  have h2 : 2 * #(univ.filter fun p : Fin n × Fin n => p.snd < p.fst) = n * (n - 1) := by
    let Slt := univ.filter fun p : Fin n × Fin n => p.snd < p.fst
    let Sgt := univ.filter fun p : Fin n × Fin n => p.fst < p.snd
    let Seq := univ.filter fun p : Fin n × Fin n => p.fst = p.snd
    have hcard_gt : #Sgt = #Slt := by
      refine Finset.card_bij (fun p _ => (p.snd, p.fst)) (fun p hp => ?_)
        (fun p₁ _ p₂ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun q hq => ⟨(q.snd, q.fst), by simpa [Sgt, Slt] using hq, rfl⟩)
      simpa [Sgt, Slt] using hp
    have hcard_eq : #Seq = n := by
      refine (Finset.card_bij (fun p _ => p.fst) (fun _ _ => mem_univ _)
        (fun p₁ hp₁ p₂ hp₂ h => Prod.ext h
          (((Finset.mem_filter.mp hp₁).right.symm.trans h).trans (Finset.mem_filter.mp hp₂).right))
        (fun i _ => ⟨(i, i), by simp [Seq], rfl⟩)).trans (by simp)
    have hdisj1 : Disjoint Slt Sgt := Finset.disjoint_left.mpr fun p h1 h2 =>
      lt_asymm (Finset.mem_filter.mp h1).right (Finset.mem_filter.mp h2).right
    have hdisj2 : Disjoint (Slt ∪ Sgt) Seq := Finset.disjoint_left.mpr fun p h1 h2 => by
      have heq := (Finset.mem_filter.mp h2).right
      rcases Finset.mem_union.mp h1 with hlt | hgt
      · exact ne_of_lt (Finset.mem_filter.mp hlt).right heq.symm
      · exact ne_of_lt (Finset.mem_filter.mp hgt).right heq
    have huniv : Slt ∪ Sgt ∪ Seq = univ := by
      ext p
      simp only [Finset.mem_union, Slt, Sgt, Seq, mem_filter, mem_univ, true_and, iff_true]
      rcases lt_trichotomy p.snd p.fst with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h.symm
      · exact Or.inl (Or.inr h)
    have hsum : #Slt + #Sgt + #Seq = n * n := by
      rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2, huniv,
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    cases n with
    | zero => simp
    | succ n' =>
      have hmul : (n' + 1) * (n' + 1) = (n' + 1) * n' + (n' + 1) := by rw [Nat.mul_succ]
      simp only [Nat.add_sub_cancel]
      change 2 * #Slt = (n' + 1) * n'
      omega
  omega

private theorem foldl_xor_bool {α : Type*} (l : List α) (f : α → Bool) (init : Bool) :
    l.foldl (fun a x => if f x then !a else a) init =
      xor init (l.foldl (fun a x => if f x then !a else a) false) := by
  induction l generalizing init with
  | nil => simp
  | cons x t ih =>
    simp only [List.foldl_cons]
    rw [ih (if f x then !init else init), ih (if f x then !false else false)]
    cases init <;> cases f x <;> simp

private theorem foldl_xor_eq_decide_countP {α : Type*} (l : List α) (f : α → Bool) :
    l.foldl (fun a q => if f q then !a else a) false = decide (l.countP f % 2 = 1) := by
  induction l with
  | nil => rfl
  | cons q rest ih =>
    rw [List.foldl_cons, foldl_xor_bool, ih, List.countP_cons]
    cases f q
    · simp
    · simp only [↓reduceIte]
      rcases Nat.mod_two_eq_zero_or_one (rest.countP f) with h | h <;> simp [Nat.add_mod, h]

private def matchingOther {m : ℕ} (u : Fin (2 * m)) (j : Fin (2 * m - 1)) : Fin (2 * m) :=
  if h : j.val < u.val then ⟨j.val, by have := u.isLt; omega⟩
  else ⟨j.val + 1, by have := j.isLt; omega⟩

private theorem matchingOther_ne {m : ℕ} (u : Fin (2 * m)) (j : Fin (2 * m - 1)) :
    u ≠ matchingOther u j := by
  dsimp only [matchingOther]
  split_ifs with h
  · intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; omega
  · intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; omega

private theorem matchingOther_lt_iff {m : ℕ} (u : Fin (2 * m)) (j : Fin (2 * m - 1)) :
    matchingOther u j < u ↔ j.val < u.val := by
  dsimp only [matchingOther]
  split_ifs with h
  · simp [Fin.lt_def, h]
  · simp only [Fin.lt_def, h, iff_false]; omega

private theorem matchingOther_injective {m : ℕ} (u : Fin (2 * m)) :
    Function.Injective (matchingOther u) := by
  intro j₁ j₂ h
  have hv := congrArg Fin.val h
  dsimp only [matchingOther] at hv
  split_ifs at hv <;> exact Fin.ext (by dsimp only at hv; omega)

private def matchingStepPos {m : ℕ} (u : Fin (2 * m)) (j : Fin (2 * m - 1)) : ℕ :=
  u.val * (2 * m - 1) + j.val

private theorem matchingStepPos_lt {m : ℕ} (u : Fin (2 * m)) (j : Fin (2 * m - 1)) :
    matchingStepPos u j < 2 * m * (2 * m - 1) := by
  dsimp only [matchingStepPos]
  have h1 : u.val + 1 ≤ 2 * m := u.isLt
  have h2 : (u.val + 1) * (2 * m - 1) ≤ 2 * m * (2 * m - 1) := Nat.mul_le_mul_right _ h1
  rw [Nat.add_mul, one_mul] at h2
  have := j.isLt
  omega

private def matchingAfterEdge {m : ℕ} (_hm : 1 ≤ m) (u : Fin (2 * m)) (j : Fin (2 * m - 1))
    (acc seen' : Bool) : MatchingNode m :=
  if hj : j.val + 1 < 2 * m - 1 then .edgeStep u ⟨j.val + 1, hj⟩ acc seen'
  else if !seen' then .sink false
  else if hu : u.val + 1 < 2 * m then .edgeStep ⟨u.val + 1, hu⟩ ⟨0, by omega⟩ acc false
  else .sink acc

private def matchingRank {m : ℕ} : MatchingNode m → ℕ
  | .sink _ => 0
  | .edgeStep u j _ _ => 3 * (2 * m * (2 * m - 1) - 1 - matchingStepPos u j) + 3
  | .yFirst p _ => 3 * (2 * m * (2 * m - 1) - 1 -
      matchingStepPos p.val.fst
        ⟨p.val.snd.val, by have := p.property; have := p.val.fst.isLt; omega⟩) + 2
  | .ySecond p _ => 3 * (2 * m * (2 * m - 1) - 1 -
      matchingStepPos p.val.fst
        ⟨p.val.snd.val, by have := p.property; have := p.val.fst.isLt; omega⟩) + 1

private theorem matchingRank_afterEdge_lt {m : ℕ} (hm : 1 ≤ m) (u : Fin (2 * m))
    (j : Fin (2 * m - 1)) (acc seen' : Bool) {ph : ℕ} (hph : 1 ≤ ph) :
    matchingRank (matchingAfterEdge hm u j acc seen') <
      3 * (2 * m * (2 * m - 1) - 1 - matchingStepPos u j) + ph := by
  have hlt := matchingStepPos_lt u j
  dsimp only [matchingAfterEdge]
  by_cases hj : j.val + 1 < 2 * m - 1
  · rw [dite_eq_left hj]
    have hlt2 := matchingStepPos_lt u ⟨j.val + 1, hj⟩
    dsimp only [matchingRank, matchingStepPos] at hlt hlt2 ⊢
    omega
  · rw [dite_eq_right hj]
    by_cases hs : (!seen') = true
    · rw [ite_eq_left hs]; dsimp only [matchingRank]; omega
    · rw [ite_eq_right hs]
      by_cases hu : u.val + 1 < 2 * m
      · rw [dite_eq_left hu]
        dsimp only [matchingRank, matchingStepPos] at hlt ⊢
        have hj_eq : j.val + 1 = 2 * m - 1 := by have := j.isLt; omega
        have hmul : (u.val + 1) * (2 * m - 1) = u.val * (2 * m - 1) + (2 * m - 1) :=
          Nat.succ_mul u.val (2 * m - 1)
        have hlt_u : (u.val + 1) * (2 * m - 1) + 0 < 2 * m * (2 * m - 1) :=
          matchingStepPos_lt ⟨u.val + 1, hu⟩ ⟨0, by omega⟩
        simp only [Nat.add_zero] at hlt_u ⊢
        omega
      · rw [dite_eq_right hu]; dsimp only [matchingRank]; omega

private def matchingStepFn {m : ℕ} (hm : 1 ≤ m) :
    MatchingNode m →
      BranchingProgram.Step (Fin (m * (2 * m - 1)) ⊕ Fin (2 * m)) Bool (MatchingNode m)
  | .sink b => .sink b
  | .edgeStep u j acc seen =>
    .branch (Sum.inl (matchingEdgeIdx u (matchingOther u j) (matchingOther_ne u j))) fun b =>
      if !b then matchingAfterEdge hm u j acc seen
      else if seen then .sink false
      else if hlt : matchingOther u j < u then .yFirst ⟨(u, matchingOther u j), hlt⟩ acc
      else matchingAfterEdge hm u j acc true
  | .yFirst p acc =>
    let j : Fin (2 * m - 1) := ⟨p.val.snd.val, by have := p.property; have := p.val.fst.isLt; omega⟩
    .branch (Sum.inr p.val.fst) fun yu =>
      if yu then .ySecond p acc else matchingAfterEdge hm p.val.fst j acc true
  | .ySecond p acc =>
    let j : Fin (2 * m - 1) := ⟨p.val.snd.val, by have := p.property; have := p.val.fst.isLt; omega⟩
    .branch (Sum.inr p.val.snd) fun yv =>
      matchingAfterEdge hm p.val.fst j (if yv then !acc else acc) true

private def matchingGraph {m : ℕ} (hm : 1 ≤ m) :
    BranchingProgram.Graph (Fin (m * (2 * m - 1)) ⊕ Fin (2 * m)) Bool (MatchingNode m) where
  start := .edgeStep ⟨0, by omega⟩ ⟨0, by omega⟩ false false
  node := matchingStepFn hm
  rank := matchingRank
  rank_lt := fun v i next a hv => by
    cases v with
    | sink b => simp [matchingStepFn] at hv
    | edgeStep u j acc seen =>
      simp only [matchingStepFn, BranchingProgram.Step.branch.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩
      dsimp only
      split_ifs with h1 h2 hlt
      · exact matchingRank_afterEdge_lt hm u j acc seen (by decide)
      · dsimp only [matchingRank]; omega
      · have hjeq : (matchingOther u j).val = j.val := by
          have hlt' := (matchingOther_lt_iff u j).mp hlt
          simp [matchingOther, hlt']
        dsimp only [matchingRank, matchingStepPos]
        rw [hjeq]; omega
      · exact matchingRank_afterEdge_lt hm u j acc true (by decide)
    | yFirst p acc =>
      simp only [matchingStepFn, BranchingProgram.Step.branch.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩
      dsimp only
      split_ifs
      · dsimp only [matchingRank]; omega
      · exact matchingRank_afterEdge_lt hm p.val.fst
          ⟨p.val.snd.val, by have := p.property; have := p.val.fst.isLt; omega⟩ acc true (by decide)
    | ySecond p acc =>
      simp only [matchingStepFn, BranchingProgram.Step.branch.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩
      exact matchingRank_afterEdge_lt hm p.val.fst
        ⟨p.val.snd.val, by have := p.property; have := p.val.fst.isLt; omega⟩ _ true (by decide)

private def matchingHasEdge {m : ℕ} (w : Fin (m * (2 * m - 1)) ⊕ Fin (2 * m) → Bool)
    (u v : Fin (2 * m)) : Bool :=
  if h : u ≠ v then w (Sum.inl (matchingEdgeIdx u v h)) else false

private theorem matchingHasEdge_symm {m : ℕ} (w : Fin (m * (2 * m - 1)) ⊕ Fin (2 * m) → Bool)
    (u v : Fin (2 * m)) : matchingHasEdge w u v = matchingHasEdge w v u := by
  dsimp only [matchingHasEdge]
  by_cases h : u ≠ v
  · rw [dite_eq_left h, dite_eq_left h.symm, matchingEdgeIdx_symm u v h]
  · rw [dite_eq_right h, dite_eq_right (fun h' => h h'.symm)]

private def matchingDegFrom {m : ℕ} (w : Fin (m * (2 * m - 1)) ⊕ Fin (2 * m) → Bool)
    (u : Fin (2 * m)) (k : ℕ) : ℕ :=
  ((List.finRange (2 * m - 1)).drop k).countP fun j => matchingHasEdge w u (matchingOther u j)

private def matchingDegAll {m : ℕ} (w : Fin (m * (2 * m - 1)) ⊕ Fin (2 * m) → Bool)
    (u : Fin (2 * m)) : ℕ :=
  ((List.finRange (2 * m)).filter fun v => matchingHasEdge w u v).length

private theorem matchingDegAll_eq_degFrom {m : ℕ} (w : Fin (m * (2 * m - 1)) ⊕ Fin (2 * m) → Bool)
    (u : Fin (2 * m)) : matchingDegAll w u = matchingDegFrom w u 0 := by
  dsimp only [matchingDegAll, matchingDegFrom]
  rw [List.drop_zero, List.countP_eq_length_filter]
  have hnd1 : ((List.finRange (2 * m)).filter fun v => matchingHasEdge w u v).Nodup :=
    (List.nodup_finRange _).filter _
  have hnd2 : ((List.finRange (2 * m - 1)).filter fun j =>
      matchingHasEdge w u (matchingOther u j)).Nodup := (List.nodup_finRange _).filter _
  rw [← List.toFinset_card_of_nodup hnd1, ← List.toFinset_card_of_nodup hnd2]
  refine Finset.card_bij (fun v hv =>
      have hv_ne : v ≠ u := fun heq => by
        have hmem := (List.mem_filter.mp (List.mem_toFinset.mp hv)).right
        subst heq; simp [matchingHasEdge] at hmem
      if hlt : v.val < u.val then ⟨v.val, by have := u.isLt; omega⟩
      else ⟨v.val - 1, by have := Fin.val_ne_of_ne hv_ne; have := v.isLt; omega⟩)
    (fun v hv => ?_) (fun v₁ hv₁ v₂ hv₂ h => ?_) (fun j hj => ?_)
  · have hmem := (List.mem_filter.mp (List.mem_toFinset.mp hv)).right
    have hv_ne : v ≠ u := fun heq => by subst heq; simp [matchingHasEdge] at hmem
    have hoth : matchingOther u (if hlt : v.val < u.val then ⟨v.val, by have := u.isLt; omega⟩
        else ⟨v.val - 1, by have := Fin.val_ne_of_ne hv_ne; have := v.isLt; omega⟩) = v := by
      by_cases hlt : v.val < u.val
      · rw [dite_eq_left hlt]; simp [matchingOther, hlt]
      · rw [dite_eq_right hlt]
        have hgt : ¬ v.val - 1 < u.val := by have := Fin.val_ne_of_ne hv_ne; omega
        simp only [matchingOther, hgt, ↓reduceDIte]
        exact Fin.ext (by
          dsimp only
          have := Fin.val_ne_of_ne hv_ne; omega)
    rw [List.mem_toFinset, List.mem_filter]
    exact ⟨List.mem_finRange _, by rw [hoth]; exact hmem⟩
  · have hne1 : v₁ ≠ u := fun heq => by
      have := (List.mem_filter.mp (List.mem_toFinset.mp hv₁)).right
      subst heq; simp [matchingHasEdge] at this
    have hne2 : v₂ ≠ u := fun heq => by
      have := (List.mem_filter.mp (List.mem_toFinset.mp hv₂)).right
      subst heq; simp [matchingHasEdge] at this
    have hv_eq := congrArg Fin.val h
    split_ifs at hv_eq <;>
      exact Fin.ext (by
        dsimp only at hv_eq
        have := Fin.val_ne_of_ne hne1
        have := Fin.val_ne_of_ne hne2
        omega)
  · have hmem := (List.mem_filter.mp (List.mem_toFinset.mp hj)).right
    refine ⟨matchingOther u j,
      List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange _, hmem⟩), ?_⟩
    by_cases hlt : j.val < u.val
    · have hoth : matchingOther u j = ⟨j.val, by have := u.isLt; omega⟩ := by
        simp [matchingOther, hlt]
      simp only [hoth, hlt, ↓reduceDIte]
    · have hoth : matchingOther u j = ⟨j.val + 1, by have := j.isLt; omega⟩ := by
        simp [matchingOther, hlt]
      have hnot : ¬ j.val + 1 < u.val := by omega
      simp only [hoth, hnot, ↓reduceDIte]
      exact Fin.ext (by dsimp only; omega)

private theorem matchingStepPos_afterEdge_gt {m : ℕ} (hm : 1 ≤ m) {u : Fin (2 * m)}
    {j : Fin (2 * m - 1)} {acc seen' : Bool} {u' : Fin (2 * m)} {j' : Fin (2 * m - 1)}
    {acc' seen'' : Bool} (heq : matchingAfterEdge hm u j acc seen' = .edgeStep u' j' acc' seen'') :
    matchingStepPos u j < matchingStepPos u' j' := by
  dsimp only [matchingAfterEdge] at heq
  by_cases hj : j.val + 1 < 2 * m - 1
  · rw [dite_eq_left hj] at heq; cases heq; dsimp only [matchingStepPos]; omega
  · rw [dite_eq_right hj] at heq
    by_cases hs : (!seen') = true
    · rw [ite_eq_left hs] at heq; cases heq
    · rw [ite_eq_right hs] at heq
      by_cases hu : u.val + 1 < 2 * m
      · rw [dite_eq_left hu] at heq
        cases heq
        have hj_eq : j.val + 1 = 2 * m - 1 := by have := j.isLt; omega
        have hmul : (u.val + 1) * (2 * m - 1) = u.val * (2 * m - 1) + (2 * m - 1) :=
          Nat.succ_mul u.val (2 * m - 1)
        dsimp only [matchingStepPos]; omega
      · rw [dite_eq_right hu] at heq; cases heq

private def matchingCurPos {m : ℕ} : MatchingNode m → ℕ
  | .sink _ => 2 * m * (2 * m - 1)
  | .edgeStep u j _ _ => matchingStepPos u j
  | .yFirst p _ =>
      matchingStepPos p.val.fst
        ⟨p.val.snd.val, by have := p.property; have := p.val.fst.isLt; omega⟩ + 1
  | .ySecond p _ =>
      matchingStepPos p.val.fst
        ⟨p.val.snd.val, by have := p.property; have := p.val.fst.isLt; omega⟩ + 1

private theorem matchingGraph_edge_count {m : ℕ} (hm : 1 ≤ m)
    (Q : BranchingProgram (Fin (m * (2 * m - 1)) ⊕ Fin (2 * m)) Bool)
    (idx : MatchingNode m ≃ Fin Q.size)
    (hQsink : ∀ v b, (matchingGraph hm).node v = .sink b → Q.stepOf (idx v) = .sink b)
    (hQbranch : ∀ v i next, (matchingGraph hm).node v = .branch i next →
      Q.stepOf (idx v) = .branch i fun a => idx (next a))
    (w : Fin (m * (2 * m - 1)) ⊕ Fin (2 * m) → Bool) (e : Fin (m * (2 * m - 1))) :
    ∀ (r : ℕ) (v : MatchingNode m), matchingRank v = r →
      (BranchingProgram.Nodes.queryTrace w Q.nodes (idx v)).count (Sum.inl e) ≤
        #{uj : Fin (2 * m) × Fin (2 * m - 1) |
          matchingEdgeIdx uj.fst (matchingOther uj.fst uj.snd)
            (matchingOther_ne uj.fst uj.snd) = e ∧
          matchingCurPos v ≤ matchingStepPos uj.fst uj.snd} := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro v hr
    have hafter_pos : ∀ u j acc seen',
        matchingStepPos u j + 1 ≤ matchingCurPos (matchingAfterEdge hm u j acc seen') := by
      intro u j acc seen'
      cases h : matchingAfterEdge hm u j acc seen' with
      | sink b =>
        dsimp only [matchingCurPos]; exact matchingStepPos_lt u j
      | edgeStep u' j' acc' seen'' =>
        dsimp only [matchingCurPos]
        exact matchingStepPos_afterEdge_gt hm h
      | yFirst _ _ => dsimp only [matchingAfterEdge] at h; split_ifs at h
      | ySecond _ _ => dsimp only [matchingAfterEdge] at h; split_ifs at h
    have hyStep : ∀ (v' : MatchingNode m) (i : Fin (2 * m)) (nxt : Bool → MatchingNode m),
        (matchingGraph hm).node v' = .branch (Sum.inr i) nxt →
        matchingRank v' = r →
        matchingCurPos v' ≤ matchingCurPos (nxt (w (Sum.inr i))) →
        (BranchingProgram.Nodes.queryTrace w Q.nodes (idx v')).count (Sum.inl e) ≤
          #{uj : Fin (2 * m) × Fin (2 * m - 1) |
            matchingEdgeIdx uj.fst (matchingOther uj.fst uj.snd)
              (matchingOther_ne uj.fst uj.snd) = e ∧
            matchingCurPos v' ≤ matchingStepPos uj.fst uj.snd} := fun v' i nxt hnode hrv hpos => by
      rw [BranchingProgram.Nodes.queryTrace_eq_of_stepOf_branch Q.nodes w
        (hQbranch v' _ _ hnode), List.count_cons]
      have hr' : matchingRank (nxt (w (Sum.inr i))) < r :=
        hrv ▸ (matchingGraph hm).rank_lt v' _ _ (w (Sum.inr i)) hnode
      have hih := ih _ hr' _ rfl
      have hbeq : ((Sum.inr i : Fin (m * (2 * m - 1)) ⊕ Fin (2 * m)) == Sum.inl e) = false := rfl
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact hih.trans (Finset.card_le_card fun uj huj => by
        simp only [mem_filter, mem_univ, true_and] at huj ⊢
        exact ⟨huj.left, hpos.trans huj.right⟩)
    cases v with
    | sink b =>
      rw [BranchingProgram.Nodes.queryTrace_eq_of_stepOf_sink Q.nodes w (hQsink (.sink b) b rfl)]
      simp
    | edgeStep u j acc seen =>
      rw [BranchingProgram.Nodes.queryTrace_eq_of_stepOf_branch Q.nodes w
        (hQbranch (.edgeStep u j acc seen) _ _ rfl)]
      have hr' : matchingRank _ < matchingRank (.edgeStep u j acc seen) :=
        (matchingGraph hm).rank_lt (.edgeStep u j acc seen) _ _
          (w (Sum.inl (matchingEdgeIdx u (matchingOther u j) (matchingOther_ne u j)))) rfl
      have hih := ih _ (hr ▸ hr') _ rfl
      rw [List.count_cons]
      have hnxt_pos : matchingStepPos u j + 1 ≤
          matchingCurPos (if !w (Sum.inl (matchingEdgeIdx u (matchingOther u j)
              (matchingOther_ne u j))) then matchingAfterEdge hm u j acc seen
            else if seen then .sink false
            else if hlt : matchingOther u j < u then .yFirst ⟨(u, matchingOther u j), hlt⟩ acc
            else matchingAfterEdge hm u j acc true) := by
        split_ifs with h1 h2 hlt
        · exact hafter_pos u j acc seen
        · dsimp only [matchingCurPos]; exact matchingStepPos_lt u j
        · have hjeq : (matchingOther u j).val = j.val := by
            simp [matchingOther, (matchingOther_lt_iff u j).mp hlt]
          dsimp only [matchingCurPos, matchingStepPos]; rw [hjeq]
        · exact hafter_pos u j acc true
      have hih' : _ ≤ #{uj : Fin (2 * m) × Fin (2 * m - 1) |
          matchingEdgeIdx uj.fst (matchingOther uj.fst uj.snd)
            (matchingOther_ne uj.fst uj.snd) = e ∧
          matchingStepPos u j < matchingStepPos uj.fst uj.snd} :=
        hih.trans (Finset.card_le_card fun uj huj => by
          simp only [mem_filter, mem_univ, true_and] at huj ⊢
          exact ⟨huj.left, by omega⟩)
      by_cases heq : matchingEdgeIdx u (matchingOther u j) (matchingOther_ne u j) = e
      · have hbeq : ((Sum.inl (matchingEdgeIdx u (matchingOther u j) (matchingOther_ne u j)) :
            Fin (m * (2 * m - 1)) ⊕ Fin (2 * m)) == Sum.inl e) = true := by
          rw [heq]; exact beq_self_eq_true _
        simp only [hbeq, ↓reduceIte]
        have hsub : insert (u, j)
            (univ.filter fun uj : Fin (2 * m) × Fin (2 * m - 1) =>
              matchingEdgeIdx uj.fst (matchingOther uj.fst uj.snd)
                (matchingOther_ne uj.fst uj.snd) = e ∧
              matchingStepPos u j < matchingStepPos uj.fst uj.snd) ⊆
            univ.filter fun uj : Fin (2 * m) × Fin (2 * m - 1) =>
              matchingEdgeIdx uj.fst (matchingOther uj.fst uj.snd)
                (matchingOther_ne uj.fst uj.snd) = e ∧
              matchingCurPos (.edgeStep u j acc seen) ≤ matchingStepPos uj.fst uj.snd := by
          intro uj huj
          rw [mem_filter]
          refine ⟨mem_univ uj, ?_⟩
          rcases Finset.mem_insert.mp huj with rfl | huj'
          · exact ⟨heq, le_rfl⟩
          · have hf := (mem_filter.mp huj').right
            exact ⟨hf.left, hf.right.le⟩
        have hnot : (u, j) ∉ univ.filter fun uj : Fin (2 * m) × Fin (2 * m - 1) =>
            matchingEdgeIdx uj.fst (matchingOther uj.fst uj.snd)
              (matchingOther_ne uj.fst uj.snd) = e ∧
            matchingStepPos u j < matchingStepPos uj.fst uj.snd := by simp
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot] at hle
        exact (Nat.add_le_add_right hih' 1).trans hle
      · have hbeq : (Sum.inl (matchingEdgeIdx u (matchingOther u j) (matchingOther_ne u j)) ==
            (Sum.inl e : Fin (m * (2 * m - 1)) ⊕ Fin (2 * m))) = false :=
          beq_false_of_ne fun h => heq (Sum.inl.inj h)
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, add_zero]
        exact hih'.trans (Finset.card_le_card fun uj huj => by
          rw [mem_filter] at huj ⊢
          exact ⟨mem_univ uj, huj.right.left, le_of_lt huj.right.right⟩)
    | yFirst p acc =>
      exact hyStep (.yFirst p acc) p.val.fst _ rfl hr (by
        split_ifs
        · rfl
        · exact hafter_pos p.val.fst
            ⟨p.val.snd.val, by have := p.property; have := p.val.fst.isLt; omega⟩ acc true)
    | ySecond p acc =>
      exact hyStep (.ySecond p acc) p.val.snd _ rfl hr (hafter_pos p.val.fst
        ⟨p.val.snd.val, by have := p.property; have := p.val.fst.isLt; omega⟩ _ true)

private def matchingInv {m : ℕ} (w : Fin (m * (2 * m - 1)) ⊕ Fin (2 * m) → Bool) :
    MatchingNode m → Prop
  | .sink _ => True
  | .edgeStep u j _ seen =>
    (∀ a : Fin (2 * m), a < u → matchingDegAll w a = 1) ∧
    (if seen then
      ((List.finRange (2 * m - 1)).take j.val).countP
        (fun j' => matchingHasEdge w u (matchingOther u j')) = 1
     else
      ((List.finRange (2 * m - 1)).take j.val).countP
        (fun j' => matchingHasEdge w u (matchingOther u j')) = 0)
  | .yFirst p _ =>
    (∀ a : Fin (2 * m), a < p.val.fst → matchingDegAll w a = 1) ∧
    matchingHasEdge w p.val.fst p.val.snd = true ∧
    ((List.finRange (2 * m - 1)).take p.val.snd.val).countP
      (fun j' => matchingHasEdge w p.val.fst (matchingOther p.val.fst j')) = 0
  | .ySecond p _ =>
    (∀ a : Fin (2 * m), a < p.val.fst → matchingDegAll w a = 1) ∧
    matchingHasEdge w p.val.fst p.val.snd = true ∧
    ((List.finRange (2 * m - 1)).take p.val.snd.val).countP
      (fun j' => matchingHasEdge w p.val.fst (matchingOther p.val.fst j')) = 0

private def matchingYBudget {m : ℕ} (w : Fin (m * (2 * m - 1)) ⊕ Fin (2 * m) → Bool)
    (x : Fin (2 * m)) : MatchingNode m → ℕ
  | .sink _ => 0
  | .edgeStep u j _ seen =>
    if x < u then
      if ∃ (u' : Fin (2 * m)) (hxu' : x < u'), matchingHasEdge w x u' = true ∧
          matchingStepPos u j ≤
            matchingStepPos u' ⟨x.val, by have : x.val < u'.val := hxu'; have := u'.isLt; omega⟩
        then 1 else 0
    else if x = u then
      if (!seen ∧ ∃ v : Fin (2 * m), v < x ∧ j.val ≤ v.val ∧ matchingHasEdge w x v = true) ∨
          (∀ v : Fin (2 * m), v < x → matchingHasEdge w x v = false) then 1 else 0
    else 1
  | .yFirst p _ =>
    if x = p.val.fst then 1
    else if x = p.val.snd then 1
    else if p.val.fst < x then 1
    else if ∃ (u' : Fin (2 * m)) (hxu' : x < u'), matchingHasEdge w x u' = true ∧
        matchingStepPos p.val.fst
          ⟨p.val.snd.val, by have := p.property; have := p.val.fst.isLt; omega⟩ <
          matchingStepPos u' ⟨x.val, by have : x.val < u'.val := hxu'; have := u'.isLt; omega⟩
      then 1
    else 0
  | .ySecond p _ =>
    if x = p.val.fst then 0
    else if x = p.val.snd then 1
    else if p.val.fst < x then 1
    else if ∃ (u' : Fin (2 * m)) (hxu' : x < u'), matchingHasEdge w x u' = true ∧
        matchingStepPos p.val.fst
          ⟨p.val.snd.val, by have := p.property; have := p.val.fst.isLt; omega⟩ <
          matchingStepPos u' ⟨x.val, by have : x.val < u'.val := hxu'; have := u'.isLt; omega⟩
      then 1
    else 0

private theorem countP_take_succ_finRange (n : ℕ) (f : Fin n → Bool) (k : ℕ) (hk : k < n) :
    ((List.finRange n).take (k + 1)).countP f =
      ((List.finRange n).take k).countP f + if f ⟨k, hk⟩ then 1 else 0 := by
  have htake : (List.finRange n).take (k + 1) = (List.finRange n).take k ++ [⟨k, hk⟩] := by
    rw [List.take_succ_eq_append_getElem (by simp [hk])]
    simp
  rw [htake, List.countP_append, List.countP_cons, List.countP_nil]
  cases f ⟨k, hk⟩ <;> simp

private theorem matchingHasEdge_unique_of_degAll {m : ℕ}
    (w : Fin (m * (2 * m - 1)) ⊕ Fin (2 * m) → Bool) {a b₁ b₂ : Fin (2 * m)}
    (hdeg : matchingDegAll w a = 1) (h1 : matchingHasEdge w a b₁ = true)
    (h2 : matchingHasEdge w a b₂ = true) : b₁ = b₂ := by
  by_contra hne
  have hnd : ((List.finRange (2 * m)).filter fun v => matchingHasEdge w a v).Nodup :=
    (List.nodup_finRange _).filter _
  have hcard : #(((List.finRange (2 * m)).filter fun v => matchingHasEdge w a v).toFinset) = 1 := by
    rw [List.toFinset_card_of_nodup hnd]; exact hdeg
  have hsub : ({b₁, b₂} : Finset (Fin (2 * m))) ⊆
      ((List.finRange (2 * m)).filter fun v => matchingHasEdge w a v).toFinset := by
    intro v hv
    rw [List.mem_toFinset, List.mem_filter]
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact ⟨List.mem_finRange _, h1⟩
    · rw [Finset.mem_singleton.mp hv']; exact ⟨List.mem_finRange _, h2⟩
  have h2le := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at h2le
  omega

private theorem matchingAfterEdge_inv_budget {m : ℕ} (hm : 1 ≤ m)
    (w : Fin (m * (2 * m - 1)) ⊕ Fin (2 * m) → Bool) (x u : Fin (2 * m))
    (j : Fin (2 * m - 1)) (acc seen' : Bool)
    (hprev : ∀ a : Fin (2 * m), a < u → matchingDegAll w a = 1)
    (htake : if seen' then
        ((List.finRange (2 * m - 1)).take (j.val + 1)).countP
          (fun j' => matchingHasEdge w u (matchingOther u j')) = 1
      else
        ((List.finRange (2 * m - 1)).take (j.val + 1)).countP
          (fun j' => matchingHasEdge w u (matchingOther u j')) = 0) :
    matchingInv w (matchingAfterEdge hm u j acc seen') ∧
    matchingYBudget w x (matchingAfterEdge hm u j acc seen') ≤
      (if x < u then
        if ∃ (u' : Fin (2 * m)) (hxu' : x < u'), matchingHasEdge w x u' = true ∧
            matchingStepPos u j <
              matchingStepPos u' ⟨x.val, by have : x.val < u'.val := hxu'; have := u'.isLt; omega⟩
          then 1 else 0
       else if x = u then
        if (!seen' ∧ ∃ v : Fin (2 * m), v < x ∧ j.val + 1 ≤ v.val ∧
              matchingHasEdge w x v = true) ∨
            (∀ v : Fin (2 * m), v < x → matchingHasEdge w x v = false) then 1 else 0
       else 1) := by
  dsimp only [matchingAfterEdge]
  by_cases hj : j.val + 1 < 2 * m - 1
  · rw [dite_eq_left hj]
    refine ⟨⟨hprev, htake⟩, ?_⟩
    dsimp only [matchingYBudget]
    by_cases hxu : x < u
    · simp only [hxu, ↓reduceIte]
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2
        rcases h1 with ⟨u', hu', he, hsp⟩
        exact ⟨u', hu', he, by dsimp only [matchingStepPos] at hsp ⊢; omega⟩
      · omega
      · exact le_rfl
    · by_cases hxe : x = u
      · simp only [hxe, ↓reduceIte]; exact le_rfl
      · simp only [hxu, hxe, ↓reduceIte]; exact le_rfl
  · rw [dite_eq_right hj]
    by_cases hs : (!seen') = true
    · rw [ite_eq_left hs]
      exact ⟨trivial, by dsimp only [matchingYBudget]; exact Nat.zero_le _⟩
    · rw [ite_eq_right hs]
      by_cases hu : u.val + 1 < 2 * m
      · rw [dite_eq_left hu]
        have hj_eq : j.val + 1 = 2 * m - 1 := by have := j.isLt; omega
        have hst : seen' = true := by
          cases h' : seen'
          · rw [h'] at hs; simp at hs
          · rfl
        have hdeg_u : matchingDegAll w u = 1 := by
          rw [matchingDegAll_eq_degFrom]
          dsimp only [matchingDegFrom]
          rw [List.drop_zero]
          rw [hst, hj_eq] at htake
          simp only [↓reduceIte] at htake
          rwa [List.take_of_length_le (by simp)] at htake
        have hprev' : ∀ a : Fin (2 * m), a < ⟨u.val + 1, hu⟩ → matchingDegAll w a = 1 := by
          intro a ha
          by_cases hau : a < u
          · exact hprev a hau
          · have : a = u := Fin.ext (by simp only [Fin.lt_def] at ha hau; omega)
            subst this; exact hdeg_u
        refine ⟨⟨hprev', by simp⟩, ?_⟩
        dsimp only [matchingYBudget]
        have hstep_next : ∀ (u' : Fin (2 * m)) (j' : Fin (2 * m - 1)),
            matchingStepPos ⟨u.val + 1, hu⟩ ⟨0, by omega⟩ ≤ matchingStepPos u' j' ↔
              matchingStepPos u j < matchingStepPos u' j' := fun u' j' => by
          dsimp only [matchingStepPos]
          have hmul : (u.val + 1) * (2 * m - 1) = u.val * (2 * m - 1) + (2 * m - 1) :=
            Nat.succ_mul u.val (2 * m - 1)
          omega
        by_cases hxu : x < u
        · have hxu' : x < ⟨u.val + 1, hu⟩ := lt_trans hxu (by simp [Fin.lt_def])
          simp only [hxu, hxu', ↓reduceIte]
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; apply h2
            rcases h1 with ⟨u', hu', he, hsp⟩
            exact ⟨u', hu', he, (hstep_next u' _).mp hsp⟩
          · omega
          · exact le_rfl
        · by_cases hxe : x = u
          · subst hxe
            have hxu' : x < ⟨x.val + 1, hu⟩ := by simp [Fin.lt_def]
            simp only [lt_irrefl, hxu', ↓reduceIte]
            split_ifs with h1 h2
            · exact le_rfl
            · exfalso; apply h2
              right
              rcases h1 with ⟨u', hu', he, _⟩
              intro v hv
              by_contra hve
              have hve' : matchingHasEdge w x v = true := by
                cases h' : matchingHasEdge w x v <;> simp_all
              have heq := matchingHasEdge_unique_of_degAll w hdeg_u he hve'
              exact lt_asymm hu' (heq ▸ hv)
            · omega
            · exact le_rfl
          · simp only [hxu, hxe, ↓reduceIte]
            split_ifs <;> omega
      · rw [dite_eq_right hu]
        exact ⟨trivial, by dsimp only [matchingYBudget]; exact Nat.zero_le _⟩

private theorem matchingGraph_y_count {m : ℕ} (hm : 1 ≤ m)
    (Q : BranchingProgram (Fin (m * (2 * m - 1)) ⊕ Fin (2 * m)) Bool)
    (idx : MatchingNode m ≃ Fin Q.size)
    (hQsink : ∀ v b, (matchingGraph hm).node v = .sink b → Q.stepOf (idx v) = .sink b)
    (hQbranch : ∀ v i next, (matchingGraph hm).node v = .branch i next →
      Q.stepOf (idx v) = .branch i fun a => idx (next a))
    (w : Fin (m * (2 * m - 1)) ⊕ Fin (2 * m) → Bool) (x : Fin (2 * m)) :
    ∀ (r : ℕ) (v : MatchingNode m), matchingRank v = r → matchingInv w v →
      (BranchingProgram.Nodes.queryTrace w Q.nodes (idx v)).count (Sum.inr x) ≤
        matchingYBudget w x v := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro v hr hinv
    cases v with
    | sink b =>
      rw [BranchingProgram.Nodes.queryTrace_eq_of_stepOf_sink Q.nodes w (hQsink (.sink b) b rfl)]
      simp
    | edgeStep u j acc seen =>
      rw [BranchingProgram.Nodes.queryTrace_eq_of_stepOf_branch Q.nodes w
        (hQbranch (.edgeStep u j acc seen) _ _ rfl)]
      rw [List.count_cons]
      have hbeq : ((Sum.inl (matchingEdgeIdx u (matchingOther u j) (matchingOther_ne u j)) :
          Fin (m * (2 * m - 1)) ⊕ Fin (2 * m)) == Sum.inr x) = false := rfl
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, add_zero]
      set b := w (Sum.inl (matchingEdgeIdx u (matchingOther u j) (matchingOther_ne u j)))
      have hb_edge : matchingHasEdge w u (matchingOther u j) = b := by
        simp [matchingHasEdge, matchingOther_ne u j, b]
      have htake_succ := countP_take_succ_finRange (2 * m - 1)
        (fun j' => matchingHasEdge w u (matchingOther u j')) j.val j.isLt
      have hprev := hinv.left
      have htake_cur := hinv.right
      by_cases hb0 : (!b) = true
      · have hbf : b = false := by cases h' : b <;> simp_all
        rw [ite_eq_left hb0]
        have htake' : if seen then
            ((List.finRange (2 * m - 1)).take (j.val + 1)).countP
              (fun j' => matchingHasEdge w u (matchingOther u j')) = 1
          else
            ((List.finRange (2 * m - 1)).take (j.val + 1)).countP
              (fun j' => matchingHasEdge w u (matchingOther u j')) = 0 := by
          rw [htake_succ, hb_edge, hbf]; simpa using htake_cur
        obtain ⟨hinv', hbud'⟩ := matchingAfterEdge_inv_budget hm w x u j acc seen hprev htake'
        have hih := ih _ (hr ▸ matchingRank_afterEdge_lt hm u j acc seen (by decide)) _ rfl hinv'
        refine (hih.trans hbud').trans ?_
        dsimp only [matchingYBudget]
        by_cases hxu : x < u
        · simp only [hxu, ↓reduceIte]
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; apply h2
            rcases h1 with ⟨u', hu', he, hsp⟩; exact ⟨u', hu', he, hsp.le⟩
          · omega
          · exact le_rfl
        · by_cases hxe : x = u
          · subst hxe
            simp only [lt_irrefl, ↓reduceIte]
            split_ifs with h1 h2
            · exact le_rfl
            · exfalso; apply h2
              rcases h1 with ⟨hs, v, hv, hjv, hve⟩ | hall
              · exact Or.inl ⟨hs, v, hv, by omega, hve⟩
              · exact Or.inr hall
            · omega
            · exact le_rfl
          · simp only [hxu, hxe, ↓reduceIte]; exact le_rfl
      · have hbt : b = true := by cases h' : b <;> simp_all
        rw [ite_eq_right hb0]
        by_cases hseen : seen = true
        · rw [ite_eq_left hseen,
            BranchingProgram.Nodes.queryTrace_eq_of_stepOf_sink Q.nodes w
              (hQsink (.sink false) false rfl)]
          simp
        · rw [ite_eq_right hseen]
          have hsf : seen = false := by cases h' : seen <;> simp_all
          rw [hsf] at htake_cur
          simp only [Bool.false_eq_true, ↓reduceIte] at htake_cur
          by_cases hlt : matchingOther u j < u
          · rw [dite_eq_left hlt]
            have hjeq : (matchingOther u j).val = j.val := by
              simp [matchingOther, (matchingOther_lt_iff u j).mp hlt]
            have hinv' : matchingInv w (.yFirst ⟨(u, matchingOther u j), hlt⟩ acc) :=
              ⟨hprev, hb_edge.trans hbt, hjeq ▸ htake_cur⟩
            have hr' : matchingRank (.yFirst ⟨(u, matchingOther u j), hlt⟩ acc) < r := by
              rw [← hr]; dsimp only [matchingRank, matchingStepPos]; rw [hjeq]; omega
            have hih := ih _ hr' _ rfl hinv'
            refine hih.trans ?_
            dsimp only [matchingYBudget]
            by_cases hxu : x < u
            · have hne1 : x ≠ u := ne_of_lt hxu
              have hnotgt : ¬ u < x := not_lt.mpr hxu.le
              simp only [hxu, hne1, hnotgt, ↓reduceIte]
              by_cases hxv : x = matchingOther u j
              · subst hxv
                simp only [↓reduceIte]
                have hex : ∃ (u' : Fin (2 * m)) (hxu' : matchingOther u j < u'),
                    matchingHasEdge w (matchingOther u j) u' = true ∧
                    matchingStepPos u j ≤ matchingStepPos u'
                      ⟨(matchingOther u j).val, by
                        have : (matchingOther u j).val < u'.val := hxu'
                        have := u'.isLt; omega⟩ := by
                  refine ⟨u, hlt, ?_, ?_⟩
                  · rw [matchingHasEdge_symm]; exact hb_edge.trans hbt
                  · dsimp only [matchingStepPos]; omega
                rw [ite_eq_left hex]
              · simp only [hxv, ↓reduceIte]
                split_ifs with h1 h2
                · exact le_rfl
                · exfalso; apply h2
                  rcases h1 with ⟨u', hu', he, hsp⟩
                  refine ⟨u', hu', he, ?_⟩
                  dsimp only [matchingStepPos] at hsp ⊢; rw [hjeq] at hsp; omega
                · omega
                · exact le_rfl
            · by_cases hxe : x = u
              · subst hxe
                simp only [lt_irrefl, hsf, Bool.not_false, true_and, ↓reduceIte]
                have hex : (∃ v : Fin (2 * m), v < x ∧ j.val ≤ v.val ∧
                    matchingHasEdge w x v = true) ∨
                    (∀ v : Fin (2 * m), v < x → matchingHasEdge w x v = false) :=
                  Or.inl ⟨matchingOther x j, hlt, hjeq.symm.le, hb_edge.trans hbt⟩
                rw [ite_eq_left hex]
              · have hugtx : u < x := lt_of_le_of_ne (not_lt.mp hxu) (Ne.symm hxe)
                have hne2 : x ≠ matchingOther u j := ne_of_gt (lt_trans hlt hugtx)
                simp only [hxu, hxe, hne2, hugtx, ↓reduceIte]
                exact le_rfl
          · rw [dite_eq_right hlt]
            have htake' : if true then
                ((List.finRange (2 * m - 1)).take (j.val + 1)).countP
                  (fun j' => matchingHasEdge w u (matchingOther u j')) = 1
              else
                ((List.finRange (2 * m - 1)).take (j.val + 1)).countP
                  (fun j' => matchingHasEdge w u (matchingOther u j')) = 0 := by
              simp only [↓reduceIte, htake_succ, hb_edge, hbt, htake_cur]
            obtain ⟨hinv', hbud'⟩ := matchingAfterEdge_inv_budget hm w x u j acc true hprev htake'
            have hih := ih _
              (hr ▸ matchingRank_afterEdge_lt hm u j acc true (by decide)) _ rfl hinv'
            refine (hih.trans hbud').trans ?_
            dsimp only [matchingYBudget]
            by_cases hxu : x < u
            · simp only [hxu, ↓reduceIte]
              split_ifs with h1 h2
              · exact le_rfl
              · exfalso; apply h2
                rcases h1 with ⟨u', hu', he, hsp⟩; exact ⟨u', hu', he, hsp.le⟩
              · omega
              · exact le_rfl
            · by_cases hxe : x = u
              · subst hxe
                simp only [lt_irrefl, Bool.not_true, Bool.false_eq_true, false_and,
                  false_or, ↓reduceIte]
                split_ifs with h1 h2
                · exact le_rfl
                · exfalso; exact h2 (Or.inr h1)
                · omega
                · exact le_rfl
              · simp only [hxu, hxe, ↓reduceIte]; exact le_rfl
    | yFirst p acc =>
      rw [BranchingProgram.Nodes.queryTrace_eq_of_stepOf_branch Q.nodes w
        (hQbranch (.yFirst p acc) _ _ rfl), List.count_cons]
      have hv0_lt : p.val.snd < p.val.fst := p.property
      let j : Fin (2 * m - 1) := ⟨p.val.snd.val, by have := p.val.fst.isLt; omega⟩
      have htake_after : (if true then
          ((List.finRange (2 * m - 1)).take (j.val + 1)).countP
            (fun j' => matchingHasEdge w p.val.fst (matchingOther p.val.fst j')) = 1
        else
          ((List.finRange (2 * m - 1)).take (j.val + 1)).countP
            (fun j' => matchingHasEdge w p.val.fst (matchingOther p.val.fst j')) = 0) := by
        have hoth_j : matchingOther p.val.fst j = p.val.snd := by
          simp [matchingOther, j, show j.val < p.val.fst.val from hv0_lt]
        simp only [↓reduceIte]
        rw [countP_take_succ_finRange (2 * m - 1) _ j.val j.isLt, hoth_j, hinv.right.left]
        simpa [j] using hinv.right.right
      by_cases hyu : w (Sum.inr p.val.fst) = true
      · rw [ite_eq_left hyu]
        have hih := ih _ (by rw [← hr]; dsimp only [matchingRank]; omega) (.ySecond p acc) rfl hinv
        by_cases hxu : x = p.val.fst
        · subst hxu
          simp only [beq_self_eq_true, ↓reduceIte]
          dsimp only [matchingYBudget] at hih ⊢
          simp only [↓reduceIte] at hih ⊢
          omega
        · have hbeq : ((Sum.inr p.val.fst : Fin (m * (2 * m - 1)) ⊕ Fin (2 * m)) == Sum.inr x) =
              false := beq_false_of_ne fun h => hxu (Sum.inr.inj h).symm
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, add_zero]
          refine hih.trans ?_
          dsimp only [matchingYBudget]
          simp only [hxu, ↓reduceIte]; exact le_rfl
      · rw [ite_eq_right hyu]
        obtain ⟨hinv', hbud'⟩ :=
          matchingAfterEdge_inv_budget hm w x p.val.fst j acc true hinv.left htake_after
        have hih := ih _ (hr ▸ matchingRank_afterEdge_lt hm p.val.fst j acc true (by decide)) _ rfl
          hinv'
        by_cases hxu : x = p.val.fst
        · subst hxu
          have hnotall : ¬ (∀ v : Fin (2 * m), v < p.val.fst →
              matchingHasEdge w p.val.fst v = false) := by
            intro hall
            have := hall p.val.snd hv0_lt
            rw [hinv.right.left] at this
            cases this
          simp only [beq_self_eq_true, ↓reduceIte]
          simp only [lt_irrefl, Bool.not_true, Bool.false_eq_true, false_and, false_or,
            hnotall, ↓reduceIte] at hbud'
          have hle0 : (BranchingProgram.Nodes.queryTrace w Q.nodes
              (idx (matchingAfterEdge hm p.val.fst j acc true))).count (Sum.inr p.val.fst) ≤ 0 :=
            hih.trans hbud'
          dsimp only [matchingYBudget]
          simp only [↓reduceIte]
          have h1 := Nat.add_le_add_right hle0 1
          simpa using h1
        · have hbeq : ((Sum.inr p.val.fst : Fin (m * (2 * m - 1)) ⊕ Fin (2 * m)) == Sum.inr x) =
              false := beq_false_of_ne fun h => hxu (Sum.inr.inj h).symm
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, add_zero]
          refine (hih.trans hbud').trans ?_
          dsimp only [matchingYBudget]
          by_cases hxv0 : x = p.val.snd
          · simp only [hxv0, ↓reduceIte]
            split_ifs <;> omega
          · by_cases hlt : x < p.val.fst
            · have hnotgt : ¬ p.val.fst < x := not_lt.mpr hlt.le
              simp only [hxu, hxv0, hlt, hnotgt, ↓reduceIte]; exact le_rfl
            · have hgt : p.val.fst < x := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hxu)
              simp only [hxu, hxv0, hlt, hgt, ↓reduceIte]; exact le_rfl
    | ySecond p acc =>
      rw [BranchingProgram.Nodes.queryTrace_eq_of_stepOf_branch Q.nodes w
        (hQbranch (.ySecond p acc) _ _ rfl), List.count_cons]
      have hv0_lt : p.val.snd < p.val.fst := p.property
      let j : Fin (2 * m - 1) := ⟨p.val.snd.val, by have := p.val.fst.isLt; omega⟩
      have htake_after : (if true then
          ((List.finRange (2 * m - 1)).take (j.val + 1)).countP
            (fun j' => matchingHasEdge w p.val.fst (matchingOther p.val.fst j')) = 1
        else
          ((List.finRange (2 * m - 1)).take (j.val + 1)).countP
            (fun j' => matchingHasEdge w p.val.fst (matchingOther p.val.fst j')) = 0) := by
        have hoth_j : matchingOther p.val.fst j = p.val.snd := by
          simp [matchingOther, j, show j.val < p.val.fst.val from hv0_lt]
        simp only [↓reduceIte]
        rw [countP_take_succ_finRange (2 * m - 1) _ j.val j.isLt, hoth_j, hinv.right.left]
        simpa [j] using hinv.right.right
      obtain ⟨hinv', hbud'⟩ := matchingAfterEdge_inv_budget hm w x p.val.fst j
        (if w (Sum.inr p.val.snd) then !acc else acc) true hinv.left htake_after
      have hih := ih _
        (hr ▸ matchingRank_afterEdge_lt hm p.val.fst j _ true (by decide)) _ rfl hinv'
      by_cases hxv0 : x = p.val.snd
      · subst hxv0
        have hxu : p.val.snd ≠ p.val.fst := ne_of_lt hv0_lt
        simp only [beq_self_eq_true, ↓reduceIte]
        have hdeg_x : matchingDegAll w p.val.snd = 1 := hinv.left p.val.snd hv0_lt
        have hno_u' : ¬ ∃ (u' : Fin (2 * m)) (hxu' : p.val.snd < u'),
            matchingHasEdge w p.val.snd u' = true ∧
            matchingStepPos p.val.fst j <
              matchingStepPos u' ⟨p.val.snd.val, by
                have : p.val.snd.val < u'.val := hxu'; have := u'.isLt; omega⟩ := by
          rintro ⟨u', _, he, hsp⟩
          have he_u : matchingHasEdge w p.val.snd p.val.fst = true := by
            rw [matchingHasEdge_symm]; exact hinv.right.left
          have heq : u' = p.val.fst := matchingHasEdge_unique_of_degAll w hdeg_x he he_u
          subst heq
          exact lt_irrefl _ hsp
        simp only [hv0_lt, hno_u', ↓reduceIte] at hbud'
        have hle0 : (BranchingProgram.Nodes.queryTrace w Q.nodes
            (idx (matchingAfterEdge hm p.val.fst j (if w (Sum.inr p.val.snd) then !acc else acc)
              true))).count (Sum.inr p.val.snd) ≤ 0 :=
          hih.trans hbud'
        dsimp only [matchingYBudget]
        simp only [hxu, ↓reduceIte]
        have h1 := Nat.add_le_add_right hle0 1
        simpa using h1
      · have hbeq : ((Sum.inr p.val.snd : Fin (m * (2 * m - 1)) ⊕ Fin (2 * m)) == Sum.inr x) =
            false := beq_false_of_ne fun h => hxv0 (Sum.inr.inj h).symm
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, add_zero]
        refine (hih.trans hbud').trans ?_
        dsimp only [matchingYBudget]
        by_cases hxu : x = p.val.fst
        · have hnotall : ¬ (∀ v : Fin (2 * m), v < p.val.fst →
              matchingHasEdge w p.val.fst v = false) := fun hall => by
            have := hall p.val.snd hv0_lt; rw [hinv.right.left] at this; cases this
          rw [hxu]
          simp only [lt_irrefl, Bool.not_true, Bool.false_eq_true, false_and, false_or,
            hnotall, ↓reduceIte]; exact le_rfl
        · by_cases hlt : x < p.val.fst
          · have hnotgt : ¬ p.val.fst < x := not_lt.mpr hlt.le
            simp only [hxu, hxv0, hlt, hnotgt, ↓reduceIte]; exact le_rfl
          · have hgt : p.val.fst < x := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hxu)
            simp only [hxu, hxv0, hlt, hgt, ↓reduceIte]; exact le_rfl

private def matchingRowParity {m : ℕ} (w : Fin (m * (2 * m - 1)) ⊕ Fin (2 * m) → Bool)
    (u : Fin (2 * m)) (k : ℕ) : Bool :=
  ((List.finRange (2 * m)).drop k).foldl (fun a v =>
    if h : v < u then
      if w (Sum.inl (matchingEdgeIdx v u (Fin.ne_of_lt h))) &&
          w (Sum.inr v) && w (Sum.inr u) then !a else a
    else a) false

private def matchingTailParity {m : ℕ} (w : Fin (m * (2 * m - 1)) ⊕ Fin (2 * m) → Bool)
    (u0 : ℕ) : Bool :=
  ((List.finRange (2 * m)).drop u0).foldl (fun acc v =>
    (List.finRange (2 * m)).foldl (fun a u =>
      if h : u < v then
        if w (Sum.inl (matchingEdgeIdx u v (Fin.ne_of_lt h))) &&
            w (Sum.inr u) && w (Sum.inr v) then !a else a
      else a) acc) false

private theorem matchingRowParity_step {m : ℕ} (w : Fin (m * (2 * m - 1)) ⊕ Fin (2 * m) → Bool)
    (u : Fin (2 * m)) (k : ℕ) (hk : k < 2 * m) :
    matchingRowParity w u k =
      xor (if h : (⟨k, hk⟩ : Fin (2 * m)) < u then
          w (Sum.inl (matchingEdgeIdx ⟨k, hk⟩ u (Fin.ne_of_lt h))) &&
            w (Sum.inr ⟨k, hk⟩) && w (Sum.inr u)
        else false) (matchingRowParity w u (k + 1)) := by
  dsimp only [matchingRowParity]
  have hdrop : (List.finRange (2 * m)).drop k =
      ⟨k, hk⟩ :: (List.finRange (2 * m)).drop (k + 1) := by
    rw [List.drop_eq_getElem_cons (by simp [hk])]; simp
  rw [hdrop, List.foldl_cons]
  have hxf := foldl_xor_bool ((List.finRange (2 * m)).drop (k + 1))
    (fun v => if h : v < u then
        w (Sum.inl (matchingEdgeIdx v u (Fin.ne_of_lt h))) && w (Sum.inr v) && w (Sum.inr u)
      else false)
  have hfn : (fun a v => if h : v < u then
      if w (Sum.inl (matchingEdgeIdx v u (Fin.ne_of_lt h))) &&
          w (Sum.inr v) && w (Sum.inr u) then !a else a
      else a) = fun a v => if (if h : v < u then
        w (Sum.inl (matchingEdgeIdx v u (Fin.ne_of_lt h))) && w (Sum.inr v) && w (Sum.inr u)
      else false) then !a else a := by
    funext a v; by_cases h : v < u <;> simp [h]
  rw [hfn, hxf]
  by_cases h : (⟨k, hk⟩ : Fin (2 * m)) < u
  · simp only [h, ↓reduceDIte]
    cases (w (Sum.inl (matchingEdgeIdx ⟨k, hk⟩ u (Fin.ne_of_lt h))) &&
        w (Sum.inr ⟨k, hk⟩) && w (Sum.inr u)) <;> simp
  · simp [h]

private theorem matchingRowParity_eq_false_of_ge {m : ℕ}
    (w : Fin (m * (2 * m - 1)) ⊕ Fin (2 * m) → Bool) (u : Fin (2 * m)) {k : ℕ} (hk : u.val ≤ k) :
    matchingRowParity w u k = false := by
  have hrec : ∀ l : List (Fin (2 * m)), (∀ v ∈ l, u.val ≤ v.val) →
      l.foldl (fun a v =>
        if h : v < u then
          if w (Sum.inl (matchingEdgeIdx v u (Fin.ne_of_lt h))) &&
              w (Sum.inr v) && w (Sum.inr u) then !a else a
        else a) false = false := by
    intro l hl
    induction l with
    | nil => rfl
    | cons v t ih =>
      simp only [List.foldl_cons]
      have hnot : ¬ v < u := by
        have := hl v (List.mem_cons_self ..); simp only [Fin.lt_def]; omega
      rw [dite_eq_right hnot]
      exact ih fun v' hv' => hl v' (List.mem_cons_of_mem _ hv')
  refine hrec _ fun v hv => ?_
  rcases List.getElem_of_mem hv with ⟨idx, hidx, rfl⟩
  simp only [List.getElem_drop, List.getElem_finRange]
  change u.val ≤ k + idx
  omega

private theorem matchingRowParity_eq_false_of_degFrom_zero {m : ℕ}
    (w : Fin (m * (2 * m - 1)) ⊕ Fin (2 * m) → Bool) (u : Fin (2 * m)) (k : ℕ)
    (hdeg0 : matchingDegFrom w u k = 0) :
    (if k < u.val then matchingRowParity w u k else false) = false := by
  by_cases h1 : k < u.val
  · rw [ite_eq_left h1]
    have hno_edge : ∀ v : Fin (2 * m), k ≤ v.val → v < u → matchingHasEdge w u v = false := by
      intro v hv hvu
      let jv : Fin (2 * m - 1) := ⟨v.val, by have := u.isLt; omega⟩
      have hjv_mem : jv ∈ (List.finRange (2 * m - 1)).drop k := by
        rw [List.mem_iff_getElem]
        refine ⟨v.val - k, by
          simp only [List.length_drop, List.length_finRange]; have := u.isLt; omega, ?_⟩
        simp only [List.getElem_drop, List.getElem_finRange]
        apply Fin.ext
        change k + (v.val - k) = v.val
        omega
      have hall0 := List.countP_eq_zero.mp hdeg0 jv hjv_mem
      have hothv : matchingOther u jv = v := by
        have : jv.val < u.val := hvu
        simp [matchingOther, jv, this]
      rw [hothv] at hall0
      cases h' : matchingHasEdge w u v <;> simp_all
    have hrec : ∀ l : List (Fin (2 * m)), (∀ v ∈ l, k ≤ v.val) →
        l.foldl (fun a v =>
          if h : v < u then
            if w (Sum.inl (matchingEdgeIdx v u (Fin.ne_of_lt h))) &&
                w (Sum.inr v) && w (Sum.inr u) then !a else a
          else a) false = false := by
      intro l hl
      induction l with
      | nil => rfl
      | cons v t ih =>
        simp only [List.foldl_cons]
        by_cases hv : v < u
        · have hno := hno_edge v (hl v (List.mem_cons_self ..)) hv
          have heq_e : w (Sum.inl (matchingEdgeIdx v u (Fin.ne_of_lt hv))) = false := by
            have h1' : matchingHasEdge w u v =
                w (Sum.inl (matchingEdgeIdx v u (Fin.ne_of_lt hv))) := by
              rw [matchingHasEdge, dite_eq_left (Fin.ne_of_lt hv).symm, matchingEdgeIdx_symm]
            rw [← h1', hno]
          simp only [hv, ↓reduceDIte, heq_e, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact ih fun v' hv' => hl v' (List.mem_cons_of_mem _ hv')
        · rw [dite_eq_right hv]
          exact ih fun v' hv' => hl v' (List.mem_cons_of_mem _ hv')
    refine hrec _ fun v hv => ?_
    rcases List.getElem_of_mem hv with ⟨idx, hidx, rfl⟩
    simp only [List.getElem_drop, List.getElem_finRange]
    change k ≤ k + idx
    omega
  · rw [ite_eq_right h1]

private theorem matchingTailParity_step {m : ℕ} (w : Fin (m * (2 * m - 1)) ⊕ Fin (2 * m) → Bool)
    (u0 : ℕ) (hu0 : u0 < 2 * m) :
    matchingTailParity w u0 =
      xor (matchingRowParity w ⟨u0, hu0⟩ 0) (matchingTailParity w (u0 + 1)) := by
  dsimp only [matchingTailParity, matchingRowParity]
  have hdrop : (List.finRange (2 * m)).drop u0 =
      ⟨u0, hu0⟩ :: (List.finRange (2 * m)).drop (u0 + 1) := by
    rw [List.drop_eq_getElem_cons (by simp [hu0])]; simp
  rw [hdrop, List.foldl_cons, List.drop_zero]
  have hinner : ∀ (v : Fin (2 * m)) (init : Bool),
      (List.finRange (2 * m)).foldl (fun a u =>
        if h : u < v then
          if w (Sum.inl (matchingEdgeIdx u v (Fin.ne_of_lt h))) &&
              w (Sum.inr u) && w (Sum.inr v) then !a else a
        else a) init =
      xor init ((List.finRange (2 * m)).foldl (fun a u =>
        if h : u < v then
          if w (Sum.inl (matchingEdgeIdx u v (Fin.ne_of_lt h))) &&
              w (Sum.inr u) && w (Sum.inr v) then !a else a
        else a) false) := fun v init => by
    have hfn : (fun a u => if h : u < v then
        if w (Sum.inl (matchingEdgeIdx u v (Fin.ne_of_lt h))) &&
            w (Sum.inr u) && w (Sum.inr v) then !a else a
        else a) = fun a u => if (if h : u < v then
          w (Sum.inl (matchingEdgeIdx u v (Fin.ne_of_lt h))) && w (Sum.inr u) && w (Sum.inr v)
        else false) then !a else a := by
      funext a u; by_cases h : u < v <;> simp [h]
    rw [hfn, foldl_xor_bool]
  have houter : ∀ (l : List (Fin (2 * m))) (init : Bool),
      l.foldl (fun acc v =>
        (List.finRange (2 * m)).foldl (fun a u =>
          if h : u < v then
            if w (Sum.inl (matchingEdgeIdx u v (Fin.ne_of_lt h))) &&
                w (Sum.inr u) && w (Sum.inr v) then !a else a
          else a) acc) init =
      xor init (l.foldl (fun acc v =>
        (List.finRange (2 * m)).foldl (fun a u =>
          if h : u < v then
            if w (Sum.inl (matchingEdgeIdx u v (Fin.ne_of_lt h))) &&
                w (Sum.inr u) && w (Sum.inr v) then !a else a
          else a) acc) false) := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons v t ih =>
      intro init
      simp only [List.foldl_cons]
      rw [ih, ih (List.foldl _ false _), hinner v init, Bool.xor_assoc]
  rw [houter]

private def matchingEvalSpec {m : ℕ} (w : Fin (m * (2 * m - 1)) ⊕ Fin (2 * m) → Bool) :
    MatchingNode m → Prop
  | .sink b => b = true
  | .edgeStep u j acc seen =>
    (if seen then matchingDegFrom w u j.val = 0 else matchingDegFrom w u j.val = 1) ∧
    (∀ u' : Fin (2 * m), u.val + 1 ≤ u'.val → matchingDegAll w u' = 1) ∧
    xor acc (xor (if j.val < u.val then matchingRowParity w u j.val else false)
      (matchingTailParity w (u.val + 1))) = true
  | .yFirst p acc =>
    matchingDegFrom w p.val.fst (p.val.snd.val + 1) = 0 ∧
    (∀ u' : Fin (2 * m), p.val.fst.val + 1 ≤ u'.val → matchingDegAll w u' = 1) ∧
    xor (xor acc (w (Sum.inr p.val.fst) && w (Sum.inr p.val.snd)))
      (matchingTailParity w (p.val.fst.val + 1)) = true
  | .ySecond p acc =>
    matchingDegFrom w p.val.fst (p.val.snd.val + 1) = 0 ∧
    (∀ u' : Fin (2 * m), p.val.fst.val + 1 ≤ u'.val → matchingDegAll w u' = 1) ∧
    xor (xor acc (w (Sum.inr p.val.snd)))
      (matchingTailParity w (p.val.fst.val + 1)) = true

private theorem matchingEvalSpec_afterEdge {m : ℕ} (hm : 1 ≤ m)
    (w : Fin (m * (2 * m - 1)) ⊕ Fin (2 * m) → Bool) (u : Fin (2 * m)) (j : Fin (2 * m - 1))
    (acc seen' : Bool) :
    matchingEvalSpec w (matchingAfterEdge hm u j acc seen') ↔
      (if seen' then matchingDegFrom w u (j.val + 1) = 0
       else matchingDegFrom w u (j.val + 1) = 1) ∧
      (∀ u' : Fin (2 * m), u.val + 1 ≤ u'.val → matchingDegAll w u' = 1) ∧
      xor acc (xor (if j.val + 1 < u.val then matchingRowParity w u (j.val + 1) else false)
        (matchingTailParity w (u.val + 1))) = true := by
  dsimp only [matchingAfterEdge]
  by_cases hj : j.val + 1 < 2 * m - 1
  · rw [dite_eq_left hj]; rfl
  · rw [dite_eq_right hj]
    have hjeq : j.val + 1 = 2 * m - 1 := by have := j.isLt; omega
    have hdeg0 : matchingDegFrom w u (j.val + 1) = 0 := by
      dsimp only [matchingDegFrom]
      rw [List.drop_eq_nil_of_le (by simp; omega), List.countP_nil]
    have hnotlt : ¬ j.val + 1 < u.val := by have := u.isLt; omega
    by_cases hs : (!seen') = true
    · rw [ite_eq_left hs]
      have hsf : seen' = false := by cases h' : seen' <;> simp_all
      simp [matchingEvalSpec, hsf, hdeg0]
    · rw [ite_eq_right hs]
      have hst : seen' = true := by cases h' : seen' <;> simp_all
      by_cases hu : u.val + 1 < 2 * m
      · rw [dite_eq_left hu]
        have hsplit_u : (∀ u' : Fin (2 * m), u.val + 1 ≤ u'.val → matchingDegAll w u' = 1) ↔
            (matchingDegFrom w ⟨u.val + 1, hu⟩ 0 = 1 ∧
              ∀ u' : Fin (2 * m), u.val + 2 ≤ u'.val → matchingDegAll w u' = 1) := by
          rw [← matchingDegAll_eq_degFrom]
          constructor
          · intro h; exact ⟨h ⟨u.val + 1, hu⟩ le_rfl, fun u' h' => h u' (by omega)⟩
          · rintro ⟨h1, h2⟩ u' h'
            by_cases heq : u'.val = u.val + 1
            · have : u' = ⟨u.val + 1, hu⟩ := Fin.ext heq; subst this; exact h1
            · exact h2 u' (by omega)
        have hpar : matchingTailParity w (u.val + 1) =
            xor (matchingRowParity w ⟨u.val + 1, hu⟩ 0)
              (matchingTailParity w (u.val + 1 + 1)) :=
          matchingTailParity_step w (u.val + 1) hu
        dsimp only [matchingEvalSpec]
        simp only [hst, hdeg0, hnotlt, Bool.false_eq_true, ↓reduceIte, Bool.false_xor,
          Nat.zero_lt_succ, true_and, hsplit_u, hpar, and_assoc]
      · rw [dite_eq_right hu]
        have hueq : u.val + 1 = 2 * m := by have := u.isLt; omega
        have hrest : ∀ u' : Fin (2 * m), u.val + 1 ≤ u'.val → matchingDegAll w u' = 1 :=
          fun u' h' => by have := u'.isLt; omega
        have htp : matchingTailParity w (u.val + 1) = false := by
          dsimp only [matchingTailParity]
          rw [List.drop_eq_nil_of_le (by simp; omega), List.foldl_nil]
        simp only [matchingEvalSpec, hst, hdeg0, hnotlt, htp, ↓reduceIte,
          Bool.xor_false, true_and]
        exact ⟨fun h => ⟨fun u' hu' => hrest u' hu', h⟩, fun h => h.right⟩

private theorem matchingGraph_eval {m : ℕ} (hm : 1 ≤ m)
    (Q : BranchingProgram (Fin (m * (2 * m - 1)) ⊕ Fin (2 * m)) Bool)
    (idx : MatchingNode m ≃ Fin Q.size)
    (hQsink : ∀ v b, (matchingGraph hm).node v = .sink b → Q.stepOf (idx v) = .sink b)
    (hQbranch : ∀ v i next, (matchingGraph hm).node v = .branch i next →
      Q.stepOf (idx v) = .branch i fun a => idx (next a))
    (w : Fin (m * (2 * m - 1)) ⊕ Fin (2 * m) → Bool) :
    ∀ (r : ℕ) (v : MatchingNode m), matchingRank v = r →
      (Q.nodes.eval w (idx v) = true ↔ matchingEvalSpec w v) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro v hr
    cases v with
    | sink b =>
      rw [BranchingProgram.Nodes.eval_eq_of_stepOf_sink Q.nodes w (hQsink (.sink b) b rfl)]
      rfl
    | edgeStep u j acc seen =>
      rw [BranchingProgram.Nodes.eval_eq_of_stepOf_branch Q.nodes w
        (hQbranch (.edgeStep u j acc seen) _ _ rfl)]
      set b := w (Sum.inl (matchingEdgeIdx u (matchingOther u j) (matchingOther_ne u j)))
      have hb_edge : matchingHasEdge w u (matchingOther u j) = b := by
        simp [matchingHasEdge, matchingOther_ne u j, b]
      have hdeg_step := countP_drop_finRange_eq_one_iff (2 * m - 1)
        (fun j' => matchingHasEdge w u (matchingOther u j')) j.val j.isLt.le seen
      simp only [j.isLt, ↓reduceDIte, hb_edge] at hdeg_step
      have hrow_rel : (if j.val < u.val then matchingRowParity w u j.val else false) =
          xor (if j.val < u.val then b && w (Sum.inr (matchingOther u j)) && w (Sum.inr u)
            else false)
          (if j.val + 1 < u.val then matchingRowParity w u (j.val + 1) else false) := by
        by_cases hlt : j.val < u.val
        · have hlt2 : j.val < 2 * m := by have := u.isLt; omega
          have hoth : matchingOther u j = ⟨j.val, hlt2⟩ := by simp [matchingOther, hlt]
          have hr1 := matchingRowParity_step w u j.val hlt2
          have hltF : (⟨j.val, hlt2⟩ : Fin (2 * m)) < u := hlt
          simp only [hlt, hltF, ↓reduceIte, ↓reduceDIte] at hr1 ⊢
          rw [hr1]
          have hidx_eq : matchingEdgeIdx ⟨j.val, hlt2⟩ u (Fin.ne_of_lt hltF) =
              matchingEdgeIdx u (matchingOther u j) (matchingOther_ne u j) := by
            rw [matchingEdgeIdx_symm]
            congr 1; exact hoth.symm
          rw [hidx_eq, ← hoth]
          by_cases hlt' : j.val + 1 < u.val
          · simp [hlt', b]
          · simp [hlt', matchingRowParity_eq_false_of_ge w u (by omega : u.val ≤ j.val + 1), b]
        · have hlt' : ¬ j.val + 1 < u.val := by omega
          simp [hlt, hlt']
      by_cases hb0 : (!b) = true
      · have hbf : b = false := by cases h' : b <;> simp_all
        rw [ite_eq_left hb0,
          ih _ (hr ▸ matchingRank_afterEdge_lt hm u j acc seen (by decide)) _ rfl,
          matchingEvalSpec_afterEdge]
        dsimp only [matchingEvalSpec]
        rw [hrow_rel, hbf]
        simp only [Bool.false_and, ite_self, Bool.false_xor]
        refine and_congr_left fun _ => ?_
        dsimp only [matchingDegFrom]
        rw [hdeg_step, hbf]
        cases seen <;> simp
      · have hbt : b = true := by cases h' : b <;> simp_all
        rw [ite_eq_right hb0]
        by_cases hseen : seen = true
        · rw [ite_eq_left hseen,
            BranchingProgram.Nodes.eval_eq_of_stepOf_sink Q.nodes w
              (hQsink (.sink false) false rfl)]
          dsimp only [matchingEvalSpec]
          rw [hseen, hbt] at hdeg_step
          constructor
          · intro h; cases h
          · intro h; rw [hseen] at h; exact False.elim (hdeg_step.mp h.left)
        · have hsf : seen = false := by cases h' : seen <;> simp_all
          rw [ite_eq_right hseen]
          by_cases hlt : matchingOther u j < u
          · rw [dite_eq_left hlt]
            have hlt' : j.val < u.val := (matchingOther_lt_iff u j).mp hlt
            have hjeq : (matchingOther u j).val = j.val := by simp [matchingOther, hlt']
            have hr' : matchingRank (.yFirst ⟨(u, matchingOther u j), hlt⟩ acc) < r := by
              rw [← hr]; dsimp only [matchingRank, matchingStepPos]; rw [hjeq]; omega
            rw [ih _ hr' _ rfl]
            dsimp only [matchingEvalSpec]
            rw [hjeq]
            have hdeg_iff : matchingDegFrom w u (j.val + 1) = 0 ↔
                (if seen then matchingDegFrom w u j.val = 0
                 else matchingDegFrom w u j.val = 1) := by
              dsimp only [matchingDegFrom]
              rw [hsf, hbt] at hdeg_step
              rw [hsf]
              exact hdeg_step.symm
            constructor
            · rintro ⟨h1, h2, h3⟩
              refine ⟨hdeg_iff.mp h1, h2, ?_⟩
              have hzero_tail := matchingRowParity_eq_false_of_degFrom_zero w u (j.val + 1) h1
              rw [hrow_rel, ite_eq_left hlt', hbt, hzero_tail]
              simpa only [Bool.true_and, Bool.xor_false, Bool.and_comm, Bool.xor_assoc] using h3
            · rintro ⟨h1, h2, h3⟩
              have hdeg0 := hdeg_iff.mpr h1
              refine ⟨hdeg0, h2, ?_⟩
              have hzero_tail := matchingRowParity_eq_false_of_degFrom_zero w u (j.val + 1) hdeg0
              rw [hrow_rel, ite_eq_left hlt', hbt, hzero_tail] at h3
              simpa only [Bool.true_and, Bool.xor_false, Bool.and_comm, Bool.xor_assoc] using h3
          · rw [dite_eq_right hlt]
            have hnotlt : ¬ j.val < u.val := fun h => hlt ((matchingOther_lt_iff u j).mpr h)
            rw [ih _ (hr ▸ matchingRank_afterEdge_lt hm u j acc true (by decide)) _ rfl,
              matchingEvalSpec_afterEdge]
            dsimp only [matchingEvalSpec]
            have hdeg_iff : (if true then matchingDegFrom w u (j.val + 1) = 0
                else matchingDegFrom w u (j.val + 1) = 1) ↔
                (if seen then matchingDegFrom w u j.val = 0
                 else matchingDegFrom w u j.val = 1) := by
              dsimp only [matchingDegFrom]
              rw [hsf, hbt] at hdeg_step
              rw [hsf]
              exact hdeg_step.symm
            refine and_congr hdeg_iff (and_congr_right fun _ => ?_)
            rw [hrow_rel, ite_eq_right hnotlt, Bool.false_xor]
    | yFirst p acc =>
      rw [BranchingProgram.Nodes.eval_eq_of_stepOf_branch Q.nodes w
        (hQbranch (.yFirst p acc) _ _ rfl)]
      let j : Fin (2 * m - 1) :=
        ⟨p.val.snd.val, by have := p.property; have := p.val.fst.isLt; omega⟩
      by_cases hyu : w (Sum.inr p.val.fst) = true
      · rw [ite_eq_left hyu,
          ih _ (by rw [← hr]; dsimp only [matchingRank]; omega) (.ySecond p acc) rfl]
        simp [matchingEvalSpec, hyu]
      · have hyuf : w (Sum.inr p.val.fst) = false := by
          cases h' : w (Sum.inr p.val.fst) <;> simp_all
        rw [ite_eq_right hyu,
          ih _ (hr ▸ matchingRank_afterEdge_lt hm p.val.fst j acc true (by decide)) _ rfl,
          matchingEvalSpec_afterEdge]
        dsimp only [matchingEvalSpec]
        simp only [↓reduceIte, hyuf, Bool.false_and, Bool.xor_false]
        refine and_congr_right fun h1 => and_congr_right fun _ => ?_
        rw [matchingRowParity_eq_false_of_degFrom_zero w p.val.fst (j.val + 1) h1, Bool.false_xor]
    | ySecond p acc =>
      rw [BranchingProgram.Nodes.eval_eq_of_stepOf_branch Q.nodes w
        (hQbranch (.ySecond p acc) _ _ rfl)]
      let j : Fin (2 * m - 1) :=
        ⟨p.val.snd.val, by have := p.property; have := p.val.fst.isLt; omega⟩
      rw [ih _ (hr ▸ matchingRank_afterEdge_lt hm p.val.fst j _ true (by decide)) _ rfl,
        matchingEvalSpec_afterEdge]
      dsimp only [matchingEvalSpec]
      simp only [↓reduceIte]
      refine and_congr_right fun h1 => and_congr_right fun _ => ?_
      rw [matchingRowParity_eq_false_of_degFrom_zero w p.val.fst (j.val + 1) h1, Bool.false_xor]
      cases w (Sum.inr p.val.snd) <;> cases acc <;> simp

/-- **Linear-size, linear-time, all-input deterministic `IsSemanticReadK 2` upper bound for
`matchingIP m`**: scanning each vertex `u : Fin (2 * m)` in order and querying `y u, y v` only on
the first true edge `{v, u}` with `v < u` (short-circuiting on `y u = false`) ensures every edge
bit is queried `≤ 2` times and every vertex payload bit `Sum.inr i` is queried `≤ 1` time on
every input (accepting or rejecting). -/
theorem exists_semanticReadTwo_bp_matchingIP (m : ℕ) :
    ∃ Q : BranchingProgram (Fin (m * (2 * m - 1)) ⊕ Fin (2 * m)) Bool,
      Q.IsSemanticReadK 2 ∧
      (∀ w i, (Q.queryTrace w).count (Sum.inr i) ≤ 1) ∧
      Q.RunsInTime (4 * m ^ 2) ∧
      Q.size ≤ 12 * m * (2 * m - 1) + 2 ∧
      ∀ w, Q.eval w = matchingIP m w := by
  cases m with
  | zero =>
    refine ⟨BranchingProgram.const _ Bool false, ?_, ?_, ?_, by decide, fun w => by
      simp [matchingIP]⟩
    · intro w i
      cases i with
      | inl e => exact e.elim0
      | inr v => exact v.elim0
    · intro w i; exact i.elim0
    · intro w
      change BranchingProgram.Nodes.evalTime w
        (BranchingProgram.Nodes.node .empty (.sink false)) 0 ≤ 0
      rfl
  | succ m' =>
    have hm : 1 ≤ m' + 1 := Nat.succ_pos m'
    let : Fintype (MatchingNode (m' + 1)) := Fintype.ofEquiv _ (matchingNodeEquiv (m' + 1)).symm
    obtain ⟨Q, idx, hQsz, hQstart, hQsink, hQbranch⟩ := exists_compiled_graph (matchingGraph hm)
    have hcard : Q.size = 12 * (m' + 1) * (2 * (m' + 1) - 1) + 2 := by
      rw [hQsz, Fintype.card_congr (matchingNodeEquiv (m' + 1))]
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
        card_lt_pairs_fin]
      have hdiv : 2 * (m' + 1) * (2 * (m' + 1) - 1) / 2 = (m' + 1) * (2 * (m' + 1) - 1) := by
        rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ two_pos]
      rw [hdiv]
      ring
    have hcard_edge_pre : ∀ e : Fin ((m' + 1) * (2 * (m' + 1) - 1)),
        #{uj : Fin (2 * (m' + 1)) × Fin (2 * (m' + 1) - 1) |
          matchingEdgeIdx uj.fst (matchingOther uj.fst uj.snd)
            (matchingOther_ne uj.fst uj.snd) = e} ≤ 2 := by
      intro e
      set S := univ.filter fun uj : Fin (2 * (m' + 1)) × Fin (2 * (m' + 1) - 1) =>
        matchingEdgeIdx uj.fst (matchingOther uj.fst uj.snd) (matchingOther_ne uj.fst uj.snd) = e
      by_cases hne : S.Nonempty
      · obtain ⟨⟨u₀, j₀⟩, h₀⟩ := hne
        have he0 := (Finset.mem_filter.mp h₀).right
        let v₀ := matchingOther u₀ j₀
        let j₀' : Fin (2 * (m' + 1) - 1) :=
          if hlt : u₀.val < v₀.val then ⟨u₀.val, by have := v₀.isLt; omega⟩
          else ⟨u₀.val - 1, by
            have := Fin.val_ne_of_ne (matchingOther_ne u₀ j₀); have := u₀.isLt; omega⟩
        have hsub : S ⊆ {(u₀, j₀), (v₀, j₀')} := by
          intro ⟨u, j⟩ huj
          have he1 := (Finset.mem_filter.mp huj).right
          have hpair := (matchingEdgeIdx_eq_iff (matchingOther_ne u j)
            (matchingOther_ne u₀ j₀)).mp (he1.trans he0.symm)
          rcases hpair with ⟨rfl, hv⟩ | ⟨rfl, hv⟩
          · have hj := matchingOther_injective u hv
            subst hj; exact Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Prod.ext rfl ?_))
            apply matchingOther_injective v₀
            rw [hv]
            by_cases hlt : u₀.val < v₀.val
            · have hj0 : j₀' = ⟨u₀.val, by have := v₀.isLt; omega⟩ := dite_eq_left hlt
              rw [hj0]; simp [matchingOther, hlt]
            · have hj0 : j₀' = ⟨u₀.val - 1, by
                  have := Fin.val_ne_of_ne (matchingOther_ne u₀ j₀); have := u₀.isLt; omega⟩ :=
                dite_eq_right hlt
              rw [hj0]
              have hne_val : u₀.val ≠ v₀.val := Fin.val_ne_of_ne (matchingOther_ne u₀ j₀)
              have hnot : ¬ u₀.val - 1 < v₀.val := by omega
              simp only [matchingOther, hnot, ↓reduceDIte]
              exact Fin.ext (by dsimp only; omega)
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
    have hy_le1 : ∀ w i, (Q.queryTrace w).count (Sum.inr i) ≤ 1 := fun w i => by
      have hstart_inv : matchingInv w (matchingGraph hm).start :=
        ⟨fun a ha => by exact absurd ha (Nat.not_lt_zero _), by simp⟩
      have h := matchingGraph_y_count hm Q idx hQsink hQbranch w i _ _ rfl hstart_inv
      have htr : Q.queryTrace w =
          BranchingProgram.Nodes.queryTrace w Q.nodes (idx (matchingGraph hm).start) := by
        rw [BranchingProgram.queryTrace, hQstart]
      rw [htr]
      refine h.trans ?_
      dsimp only [matchingYBudget, matchingGraph]
      split_ifs <;> omega
    have hsem2 : Q.IsSemanticReadK 2 := by
      rw [BranchingProgram.isSemanticReadK_iff_count_queryTrace]
      intro w coord
      cases coord with
      | inl e =>
        have h := matchingGraph_edge_count hm Q idx hQsink hQbranch w e
          (matchingRank (matchingGraph hm).start) (matchingGraph hm).start rfl
        have htr : Q.queryTrace w =
            BranchingProgram.Nodes.queryTrace w Q.nodes (idx (matchingGraph hm).start) := by
          rw [BranchingProgram.queryTrace, hQstart]
        have hle : (Q.queryTrace w).count (Sum.inl e) ≤ 2 := by
          rw [htr]
          refine h.trans ((Finset.card_le_card fun uj huj => ?_).trans (hcard_edge_pre e))
          simp only [mem_filter, mem_univ, true_and] at huj ⊢
          exact huj.left
        convert hle
      | inr i => convert (hy_le1 w i).trans (by decide : 1 ≤ 2)
    have htime : Q.RunsInTime (4 * (m' + 1) ^ 2) := by
      intro w
      rw [← BranchingProgram.length_queryTrace, BranchingProgram.list_length_eq_sum_count,
        Fintype.sum_sum_type]
      have hL : (∑ e : Fin ((m' + 1) * (2 * (m' + 1) - 1)),
          @List.count _ instBEqOfDecidableEq (Sum.inl e) (Q.queryTrace w)) ≤
          2 * ((m' + 1) * (2 * (m' + 1) - 1)) := by
        calc _ ≤ ∑ _e : Fin ((m' + 1) * (2 * (m' + 1) - 1)), 2 :=
              Finset.sum_le_sum fun e _ => by
                convert (BranchingProgram.isSemanticReadK_iff_count_queryTrace 2 Q).mp
                  hsem2 w (Sum.inl e)
          _ = 2 * ((m' + 1) * (2 * (m' + 1) - 1)) := by simp [Nat.mul_comm]
      have hR : (∑ i : Fin (2 * (m' + 1)),
          @List.count _ instBEqOfDecidableEq (Sum.inr i) (Q.queryTrace w)) ≤ 2 * (m' + 1) := by
        calc _ ≤ ∑ _i : Fin (2 * (m' + 1)), 1 :=
              Finset.sum_le_sum fun i _ => by convert hy_le1 w i
          _ = 2 * (m' + 1) := by simp
      have hsub : 2 * (m' + 1) - 1 = 2 * m' + 1 := by omega
      have hsq : 2 * ((m' + 1) * (2 * (m' + 1) - 1)) + 2 * (m' + 1) = 4 * (m' + 1) ^ 2 := by
        rw [hsub]; ring
      omega
    refine ⟨Q, hsem2, hy_le1, htime, hcard.le, fun w => ?_⟩
    rw [Bool.eq_iff_iff]
    have h0 := matchingGraph_eval hm Q idx hQsink hQbranch w
      (matchingRank (matchingGraph hm).start) (matchingGraph hm).start rfl
    have hstart_ev : Q.eval w = Q.nodes.eval w (idx (matchingGraph hm).start) := by
      rw [BranchingProgram.eval, hQstart]
    rw [hstart_ev, h0]
    dsimp only [matchingEvalSpec, matchingGraph]
    simp only [Bool.false_eq_true, ↓reduceIte, lt_irrefl, Bool.false_xor]
    have htp0 : matchingTailParity w 0 = matchingTailParity w 1 := by
      rw [matchingTailParity_step w 0 (by omega),
        matchingRowParity_eq_false_of_ge w ⟨0, by omega⟩ le_rfl, Bool.false_xor]
    have hmip : matchingIP (m' + 1) w = true ↔
        (∀ u : Fin (2 * (m' + 1)), matchingDegAll w u = 1) ∧ matchingTailParity w 0 = true := by
      simp only [matchingIP, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
        beq_iff_eq, matchingDegAll, matchingHasEdge, matchingTailParity, List.drop_zero]
    rw [hmip, htp0, ← matchingDegAll_eq_degFrom]
    constructor
    · rintro ⟨h0', hrest, htp⟩
      refine ⟨fun u => ?_, htp⟩
      by_cases hu0 : u.val = 0
      · have heq : u = ⟨0, by omega⟩ := Fin.ext hu0
        rw [heq]; exact h0'
      · exact hrest u (by omega)
    · rintro ⟨hall, htp⟩
      exact ⟨hall ⟨0, by omega⟩, fun u _ => hall u, htp⟩

/-! ### Part 3B: Right-projected base-`2^k` balanced-rectangle cover (`xL`-independent feet) -/

private noncomputable def reachRight {κ α : Type*} {m V : ℕ}
    (P : NBP (κ ⊕ Fin m) α V) (u v : Fin V) : Finset (Fin m) := by
  classical
  exact univ.filter fun i : Fin m => ∃ π : NBP.Walk P u v, Sum.inr i ∈ π.tests.map Prod.fst

private theorem mem_reachRight {κ α : Type*} {m V : ℕ} (P : NBP (κ ⊕ Fin m) α V)
    {u v : Fin V} {i : Fin m} :
    i ∈ reachRight P u v ↔ ∃ π : NBP.Walk P u v, Sum.inr i ∈ π.tests.map Prod.fst := by
  classical
  simp [reachRight]

private theorem reachRight_self {κ α : Type*} {m V : ℕ} (P : NBP (κ ⊕ Fin m) α V) (u : Fin V) :
    reachRight P u u = ∅ := by
  ext i
  simp only [mem_reachRight, notMem_empty, iff_false, not_exists]
  intro π
  rw [π.tests_eq_nil_of_eq]; simp

private theorem reachRight_subset_of_hasWalk_right {κ α : Type*} {m V : ℕ}
    (P : NBP (κ ⊕ Fin m) α V) {u w v : Fin V} (hwv : P.HasWalk w v) :
    reachRight P u w ⊆ reachRight P u v := by
  obtain ⟨π₂⟩ := hwv
  intro i hi
  obtain ⟨π₁, hπ₁⟩ := (mem_reachRight P).mp hi
  refine (mem_reachRight P).mpr ⟨π₁.append π₂, ?_⟩
  rw [NBP.Walk.tests_append, List.map_append]
  exact List.mem_append_left _ hπ₁

private def segStartR {ι α : Type*} {n : ℕ} {P : NBP ι α n} (u : Fin n)
    (edges : List (NBP.Edge P)) (a : Fin (edges.length + 1)) : Fin n :=
  if h : a.val = 0 then u else (edges[a.val - 1]'(by have := a.isLt; omega)).head

private def segEndR {ι α : Type*} {n : ℕ} {P : NBP ι α n} (v : Fin n)
    (edges : List (NBP.Edge P)) (a : Fin (edges.length + 1)) : Fin n :=
  if h : a.val < edges.length then (edges[a.val]'h).tail else v

private def cutNodeR {ι α : Type*} {n : ℕ} {P : NBP ι α n} (u v : Fin n)
    (edges : List (NBP.Edge P)) (a : Fin (edges.length + 2)) : Fin n :=
  if h0 : a.val = 0 then u
  else if h1 : a.val ≤ edges.length then (edges[a.val - 1]'(by omega)).head
  else v

private theorem segStartR_cons_zero {ι α : Type*} {n : ℕ} {P : NBP ι α n} (u : Fin n)
    (e : NBP.Edge P) (edges : List (NBP.Edge P)) : segStartR u (e :: edges) 0 = u := by
  simp [segStartR]

private theorem segStartR_cons_succ {ι α : Type*} {n : ℕ} {P : NBP ι α n} (u : Fin n)
    (e : NBP.Edge P) (edges : List (NBP.Edge P)) (a : Fin (edges.length + 1)) :
    segStartR u (e :: edges) a.succ = segStartR e.head edges a := by
  cases a using Fin.cases with
  | zero => simp [segStartR]
  | succ b => simp [segStartR]

private theorem segEndR_cons_zero {ι α : Type*} {n : ℕ} {P : NBP ι α n} (v : Fin n)
    (e : NBP.Edge P) (edges : List (NBP.Edge P)) : segEndR v (e :: edges) 0 = e.tail := by
  simp [segEndR]

private theorem segEndR_cons_succ {ι α : Type*} {n : ℕ} {P : NBP ι α n} (v : Fin n)
    (e : NBP.Edge P) (edges : List (NBP.Edge P)) (a : Fin (edges.length + 1)) :
    segEndR v (e :: edges) a.succ = segEndR v edges a := by
  simp only [segEndR, Fin.val_succ, List.length_cons, Nat.add_lt_add_iff_right]
  split_ifs <;> rfl

private theorem exists_first_right_cut_edge {κ α : Type*} [DecidableEq α] {m V : ℕ}
    (P : NBP (κ ⊕ Fin m) α V) (d : ℕ) {u₀ : Fin V} :
    ∀ {u v : Fin V} (π : NBP.Walk P u v),
      P.HasWalk u₀ u → #(reachRight P u₀ u) ≤ d → d < #(reachRight P u₀ v) →
      ∃ (e : NBP.Edge P) (π₁ : NBP.Walk P u e.tail) (π₂ : NBP.Walk P e.head v),
        π₂.length < π.length ∧
        #(reachRight P u₀ e.tail) ≤ d ∧
        d < #(reachRight P u₀ e.head) ∧
        ∀ x : κ ⊕ Fin m → α, π.Active x → π₁.Active x ∧ e.on x = true ∧ π₂.Active x
  | u, _, .nil _, _, h1, h2 => by omega
  | u, v, .cons e ht hh rest, hu₀, h1, h2 => by
    by_cases hw : d < #(reachRight P u₀ e.head)
    · subst ht hh
      refine ⟨e, .nil e.tail, rest, Nat.lt_succ_self _, h1, hw, fun x hx => ?_⟩
      rcases hx with ⟨he, hrest⟩
      exact ⟨trivial, he, hrest⟩
    · have hw_le : #(reachRight P u₀ e.head) ≤ d := not_lt.mp hw
      have hu₀w : P.HasWalk u₀ e.head := by
        obtain ⟨π₀⟩ := hu₀
        exact ⟨π₀.append (.cons e ht rfl (.nil e.head))⟩
      obtain ⟨e', π₁', π₂', hlen, hle', hgt', hact'⟩ :=
        exists_first_right_cut_edge P d (hh ▸ rest) hu₀w hw_le h2
      subst ht hh
      refine ⟨e', .cons e rfl rfl π₁', π₂', Nat.lt_trans hlen (Nat.lt_succ_self _), hle', hgt',
        fun x hx => ?_⟩
      rcases hx with ⟨he, hrest⟩
      obtain ⟨h1', he', h2'⟩ := hact' x hrest
      exact ⟨⟨he, h1'⟩, he', h2'⟩

private theorem exists_greedyRightCut {κ α : Type*} [DecidableEq α] {m V : ℕ}
    (P : NBP (κ ⊕ Fin m) α V) (d : ℕ) :
    ∀ (L : ℕ) {u v : Fin V} (π : NBP.Walk P u v), π.length ≤ L →
      ∃ edges : List (NBP.Edge P),
        (∀ a : Fin (edges.length + 1),
          #(reachRight P (segStartR u edges a) (segEndR v edges a)) ≤ d) ∧
        (∀ a : Fin edges.length,
          d < #(reachRight P (segStartR u edges a.castSucc) (edges[a.val]).head)) ∧
        (∀ a : Fin (edges.length + 1),
          P.HasWalk (segStartR u edges a) (segEndR v edges a)) ∧
        (∀ x : κ ⊕ Fin m → α, π.Active x →
          (∀ e ∈ edges, e.on x = true) ∧
          (∀ a : Fin (edges.length + 1),
            ∃ σ : NBP.Walk P (segStartR u edges a) (segEndR v edges a), σ.Active x)) := by
  intro L
  induction L with
  | zero =>
    intro u v π hL
    cases π with
    | nil u =>
      have hzero : ∀ a : Fin (([] : List (NBP.Edge P)).length + 1), a = 0 := fun a =>
        Fin.ext (by have h := a.isLt; simp only [List.length_nil] at h; change a.val = 0; omega)
      refine ⟨[], ?_, fun a => a.elim0, ?_, ?_⟩
      · intro a; rw [hzero a]; simp [segStartR, segEndR, reachRight_self]
      · intro a; rw [hzero a]; exact ⟨.nil u⟩
      · intro x _; refine ⟨by simp, fun a => ?_⟩; rw [hzero a]; exact ⟨.nil u, trivial⟩
    | cons _ _ _ _ => simp [NBP.Walk.length] at hL
  | succ L ih =>
    intro u v π hL
    by_cases huv : #(reachRight P u v) ≤ d
    · have hzero : ∀ a : Fin (([] : List (NBP.Edge P)).length + 1), a = 0 := fun a =>
        Fin.ext (by have h := a.isLt; simp only [List.length_nil] at h; change a.val = 0; omega)
      refine ⟨[], ?_, fun a => a.elim0, ?_, ?_⟩
      · intro a; rw [hzero a]; simpa [segStartR, segEndR] using huv
      · intro a; rw [hzero a]; exact ⟨π⟩
      · intro x hx; refine ⟨by simp, fun a => ?_⟩; rw [hzero a]; exact ⟨π, hx⟩
    · obtain ⟨e, π₁, π₂, hlen, hle, hgt, hact⟩ :=
        exists_first_right_cut_edge P d π ⟨.nil u⟩ (by rw [reachRight_self]; simp) (not_le.mp huv)
      obtain ⟨edges, hseg, hcross, hwalk, hactive⟩ := ih π₂ (by omega)
      refine ⟨e :: edges, ?_, ?_, ?_, ?_⟩
      · intro a
        cases a using Fin.cases with
        | zero => simpa [segStartR_cons_zero, segEndR_cons_zero] using hle
        | succ b => simpa [segStartR_cons_succ, segEndR_cons_succ] using hseg b
      · intro a
        cases a using Fin.cases with
        | zero => simpa [segStartR_cons_zero] using hgt
        | succ b => simpa [segStartR_cons_succ] using hcross b
      · intro a
        cases a using Fin.cases with
        | zero => simpa [segStartR_cons_zero, segEndR_cons_zero] using ⟨π₁⟩
        | succ b => simpa [segStartR_cons_succ, segEndR_cons_succ] using hwalk b
      · intro x hx
        obtain ⟨h1, he, h2⟩ := hact x hx
        obtain ⟨hedges, hsegs⟩ := hactive x h2
        refine ⟨fun e' he' => ?_, fun a => ?_⟩
        · rcases List.mem_cons.mp he' with rfl | he'
          · exact he
          · exact hedges e' he'
        · cases a using Fin.cases with
          | zero => rw [segStartR_cons_zero, segEndR_cons_zero]; exact ⟨π₁, h1⟩
          | succ b => rw [segStartR_cons_succ, segEndR_cons_succ]; exact hsegs b

private theorem exists_active_walk_of_segmentsR {ι α : Type*} [DecidableEq α] {n : ℕ}
    (P : NBP ι α n) (x : ι → α) :
    ∀ (edges : List (NBP.Edge P)) (u v : Fin n),
      (∀ e ∈ edges, e.on x = true) →
      (∀ a : Fin (edges.length + 1),
        ∃ σ : NBP.Walk P (segStartR u edges a) (segEndR v edges a), σ.Active x) →
      ∃ π : NBP.Walk P u v, π.Active x
  | [], u, v, _, hseg => by simpa [segStartR, segEndR] using hseg 0
  | e :: edges, u, v, hedges, hseg => by
    have h0 := hseg 0
    rw [segStartR_cons_zero, segEndR_cons_zero] at h0
    obtain ⟨σ₀, hσ₀⟩ := h0
    obtain ⟨πrest, hrest⟩ := exists_active_walk_of_segmentsR P x edges e.head v
      (fun e' he' => hedges e' (List.mem_cons_of_mem e he')) fun b => by
        have hb := hseg b.succ
        rwa [segStartR_cons_succ, segEndR_cons_succ] at hb
    refine ⟨σ₀.append (.cons e rfl rfl πrest), ?_⟩
    exact (NBP.Walk.active_append x σ₀ (.cons e rfl rfl πrest)).mpr
      ⟨hσ₀, hedges e (List.mem_cons_self ..), hrest⟩

private theorem card_filter_mem_reachRight_le {κ α : Type*} [DecidableEq κ] {m V k q : ℕ}
    (P : NBP (κ ⊕ Fin m) α V)
    (hreadR : ∀ l ∈ P.routes, ∀ i : Fin m, (l.map Prod.fst).count (Sum.inr i) ≤ k)
    (v : Fin (q + 1) → Fin V)
    (hsrc : P.HasWalk P.sourceNode (v 0))
    (htgt : P.HasWalk (v (Fin.last q)) P.targetNode)
    (hstep : ∀ a : Fin q, P.HasWalk (v a.castSucc) (v a.succ)) (i : Fin m) :
    #{a : Fin q | i ∈ reachRight P (v a.castSucc) (v a.succ)} ≤ k := by
  classical
  have hchain : ∀ r : ℕ, (hr : r ≤ q) →
      ∃ π : NBP.Walk P (v 0) (v ⟨r, Nat.lt_succ_of_le hr⟩),
        #{a : Fin q | a.val < r ∧ i ∈ reachRight P (v a.castSucc) (v a.succ)} ≤
          (π.tests.map Prod.fst).count (Sum.inr i) := by
    intro r
    induction r with
    | zero => intro _; exact ⟨.nil _, by simp⟩
    | succ r ih =>
      intro hr
      obtain ⟨π₁, hπ₁⟩ := ih (Nat.le_of_succ_le hr)
      let a₀ : Fin q := ⟨r, hr⟩
      have hseg : ∃ π₂ : NBP.Walk P (v a₀.castSucc) (v a₀.succ),
          (if i ∈ reachRight P (v a₀.castSucc) (v a₀.succ) then 1 else 0) ≤
            (π₂.tests.map Prod.fst).count (Sum.inr i) := by
        by_cases hi : i ∈ reachRight P (v a₀.castSucc) (v a₀.succ)
        · obtain ⟨π₂, hπ₂⟩ := (mem_reachRight P).mp hi
          refine ⟨π₂, ?_⟩
          rw [ite_eq_left hi]
          exact List.count_pos_iff.mpr hπ₂
        · obtain ⟨π₂⟩ := hstep a₀
          exact ⟨π₂, by rw [ite_eq_right hi]; exact Nat.zero_le _⟩
      obtain ⟨π₂, hπ₂⟩ := hseg
      refine ⟨π₁.append π₂, ?_⟩
      rw [NBP.Walk.tests_append, List.map_append, List.count_append]
      have hcard_step :
          #{a : Fin q | a.val < r + 1 ∧ i ∈ reachRight P (v a.castSucc) (v a.succ)} =
            #{a : Fin q | a.val < r ∧ i ∈ reachRight P (v a.castSucc) (v a.succ)} +
              if i ∈ reachRight P (v a₀.castSucc) (v a₀.succ) then 1 else 0 := by
        by_cases hi : i ∈ reachRight P (v a₀.castSucc) (v a₀.succ)
        · rw [ite_eq_left hi]
          have hins :
              (univ.filter fun a : Fin q =>
                a.val < r + 1 ∧ i ∈ reachRight P (v a.castSucc) (v a.succ)) =
              insert a₀ (univ.filter fun a : Fin q =>
                a.val < r ∧ i ∈ reachRight P (v a.castSucc) (v a.succ)) := by
            ext a
            simp only [mem_filter, mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro ⟨hlt, hmem⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
              · exact Or.inr ⟨h1, hmem⟩
              · exact Or.inl (Fin.ext (by exact h2))
            · rintro (rfl | ⟨hlt, hmem⟩)
              · exact ⟨Nat.lt_succ_self r, hi⟩
              · exact ⟨Nat.lt_succ_of_lt hlt, hmem⟩
          rw [hins, Finset.card_insert_of_notMem (by simp [a₀])]
        · rw [ite_eq_right hi, add_zero]
          congr 1; ext a
          simp only [mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨hlt, hmem⟩
            refine ⟨?_, hmem⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
            · exact h1
            · exact absurd ((Fin.ext (by exact h2) : a = a₀) ▸ hmem) hi
          · rintro ⟨hlt, hmem⟩; exact ⟨Nat.lt_succ_of_lt hlt, hmem⟩
      rw [hcard_step]
      exact Nat.add_le_add hπ₁ hπ₂
  obtain ⟨πmid, hmid⟩ := hchain q le_rfl
  obtain ⟨πsrc⟩ := hsrc
  obtain ⟨πtgt⟩ := htgt
  let πfull : NBP.Walk P P.sourceNode P.targetNode := πsrc.append (πmid.append πtgt)
  have hcnt : (πfull.tests.map Prod.fst).count (Sum.inr i) ≤ k := by
    have hmem := (NBP.mem_routes_iff_exists_walk P πfull.tests).mpr ⟨πfull, rfl⟩
    convert hreadR πfull.tests hmem i
  have hmid_le : (πmid.tests.map Prod.fst).count (Sum.inr i) ≤
      (πfull.tests.map Prod.fst).count (Sum.inr i) := by
    dsimp only [πfull]
    simp only [NBP.Walk.tests_append, List.map_append, List.count_append]
    omega
  have hfilter_eq : (univ.filter fun a : Fin q => i ∈ reachRight P (v a.castSucc) (v a.succ)) =
      univ.filter fun a : Fin q => a.val < q ∧ i ∈ reachRight P (v a.castSucc) (v a.succ) := by
    ext a; simp
  rw [hfilter_eq]
  exact hmid.trans (hmid_le.trans hcnt)

private theorem greedyRightCut_length_and_freq {κ α : Type*} [DecidableEq κ] {m V k : ℕ}
    (P : NBP (κ ⊕ Fin m) α V) (hk : 1 ≤ k)
    (hreadR : ∀ l ∈ P.routes, ∀ i : Fin m, (l.map Prod.fst).count (Sum.inr i) ≤ k)
    (edges : List (NBP.Edge P))
    (hcross : ∀ a : Fin edges.length,
      m / (4 * k) < #(reachRight P (segStartR P.sourceNode edges a.castSucc) (edges[a.val]).head))
    (hwalk : ∀ a : Fin (edges.length + 1),
      P.HasWalk (segStartR P.sourceNode edges a) (segEndR P.targetNode edges a)) :
    edges.length < 4 * k ^ 2 ∧
    (∀ i : Fin m,
      #{a : Fin (edges.length + 1) |
        i ∈ reachRight P (segStartR P.sourceNode edges a) (segEndR P.targetNode edges a)} ≤ k) := by
  classical
  let cn := cutNodeR P.sourceNode P.targetNode edges
  have hstart : ∀ a : Fin (edges.length + 1),
      cn a.castSucc = segStartR P.sourceNode edges a := fun a => by
    dsimp only [cn, cutNodeR, segStartR]
    by_cases h0 : a.val = 0
    · simp [h0]
    · have hle : a.val ≤ edges.length := by have := a.isLt; omega
      simp [h0, hle]
  have hc0 : cn 0 = P.sourceNode := by simp [cn, cutNodeR]
  have hclast : cn (Fin.last (edges.length + 1)) = P.targetNode := by
    simp [cn, cutNodeR]
  have hcstep : ∀ a : Fin (edges.length + 1), P.HasWalk (cn a.castSucc) (cn a.succ) := fun a => by
    rw [hstart a]
    obtain ⟨σ⟩ := hwalk a
    by_cases ha : a.val < edges.length
    · have hsucc : cn a.succ = (edges[a.val]'ha).head := by
        simp only [cn, cutNodeR, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
        rw [dite_eq_left (by omega)]
        simp
      have hend : segEndR P.targetNode edges a = (edges[a.val]'ha).tail := by simp [segEndR, ha]
      rw [hsucc]
      exact ⟨(hend ▸ σ).append (.cons (edges[a.val]'ha) rfl rfl (.nil _))⟩
    · have hsucc : cn a.succ = P.targetNode := by
        simp only [cn, cutNodeR, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
        rw [dite_eq_right (by omega)]
      have hend : segEndR P.targetNode edges a = P.targetNode := by simp [segEndR, ha]
      rw [hsucc]
      exact ⟨hend ▸ σ⟩
  have hsub : ∀ a : Fin (edges.length + 1),
      reachRight P (segStartR P.sourceNode edges a) (segEndR P.targetNode edges a) ⊆
        reachRight P (cn a.castSucc) (cn a.succ) := fun a => by
    rw [hstart a]
    by_cases ha : a.val < edges.length
    · have hsucc : cn a.succ = (edges[a.val]'ha).head := by
        simp only [cn, cutNodeR, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
        rw [dite_eq_left (by omega)]; simp
      have hend : segEndR P.targetNode edges a = (edges[a.val]'ha).tail := by simp [segEndR, ha]
      rw [hsucc, hend]
      exact reachRight_subset_of_hasWalk_right P ⟨.cons (edges[a.val]'ha) rfl rfl (.nil _)⟩
    · have hsucc : cn a.succ = P.targetNode := by
        simp only [cn, cutNodeR, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
        rw [dite_eq_right (by omega)]
      have hend : segEndR P.targetNode edges a = P.targetNode := by simp [segEndR, ha]
      rw [hsucc, hend]
  have hfreq_all : ∀ i : Fin m,
      #{a : Fin (edges.length + 1) | i ∈ reachRight P (cn a.castSucc) (cn a.succ)} ≤ k :=
    card_filter_mem_reachRight_le P hreadR cn (by rw [hc0]; exact ⟨.nil _⟩)
      (by rw [hclast]; exact ⟨.nil _⟩) hcstep
  have hfreq_seg : ∀ i : Fin m,
      #{a : Fin (edges.length + 1) |
        i ∈ reachRight P (segStartR P.sourceNode edges a) (segEndR P.targetNode edges a)} ≤ k :=
    fun i => (Finset.card_le_card fun a ha => by
      simp only [mem_filter, mem_univ, true_and] at ha ⊢
      exact hsub a ha).trans (hfreq_all i)
  refine ⟨?_, hfreq_seg⟩
  set d := m / (4 * k)
  have hsum_lo : edges.length * (d + 1) ≤
      ∑ a : Fin edges.length, #(reachRight P (cn a.castSucc.castSucc) (cn a.castSucc.succ)) := by
    calc edges.length * (d + 1) = ∑ _a : Fin edges.length, (d + 1) := by simp
      _ ≤ _ := Finset.sum_le_sum fun a _ => by
          have h1 : cn a.castSucc.castSucc = segStartR P.sourceNode edges a.castSucc :=
            hstart a.castSucc
          have h2 : cn a.castSucc.succ = (edges[a.val]'a.isLt).head := by
            simp only [cn, cutNodeR, Fin.val_succ, Fin.val_castSucc, Nat.succ_ne_zero, ↓reduceDIte]
            rw [dite_eq_left (by omega)]; simp
          rw [h1, h2]
          exact hcross a
  have hsum_hi :
      ∑ a : Fin edges.length, #(reachRight P (cn a.castSucc.castSucc) (cn a.castSucc.succ)) ≤
        m * k := by
    have hdouble :
        ∑ a : Fin (edges.length + 1), #(reachRight P (cn a.castSucc) (cn a.succ)) =
          ∑ i : Fin m,
            #{a : Fin (edges.length + 1) | i ∈ reachRight P (cn a.castSucc) (cn a.succ)} := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.card_filter]
      congr 1; ext i; simp
    calc ∑ a : Fin edges.length, #(reachRight P (cn a.castSucc.castSucc) (cn a.castSucc.succ))
        ≤ ∑ a : Fin (edges.length + 1), #(reachRight P (cn a.castSucc) (cn a.succ)) := by
          rw [Fin.sum_univ_castSucc]; exact Nat.le_add_right _ _
      _ = ∑ i : Fin m,
            #{a : Fin (edges.length + 1) | i ∈ reachRight P (cn a.castSucc) (cn a.succ)} :=
          hdouble
      _ ≤ ∑ _i : Fin m, k := Finset.sum_le_sum fun i _ => hfreq_all i
      _ = m * k := by simp
  have hlt_mk : m * k < 4 * k ^ 2 * (d + 1) := by
    have hlt : m * k < 4 * k * (d + 1) * k :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_mul_div_succ m (by omega : 0 < 4 * k))
        (by omega : 0 < k)
    nlinarith [sq k]
  exact Nat.lt_of_mul_lt_mul_right ((hsum_lo.trans hsum_hi).trans_lt hlt_mk)

/-- **Right-coordinate projected base-`2^k` BRS balanced-rectangle cover**: if an `NBP` over
`κ ⊕ Fin m` tests every right coordinate `Sum.inr i` at most `k` times along every route (`1 ≤ k`,
`64 * k ^ 2 * 2 ^ k ≤ m`), there exists an `xL`-independent list `feet` of at most
`(P.wireCount + 1) ^ (4 * k ^ 2)` disjoint pairs `(A, B)` of cardinality `≥ m / (16 * 2 ^ k)`
such that for every left fixing `xL : κ → α`, `{xR | P.Accepts (Sum.elim xL xR)}` is covered by
balanced rectangles on the exact pairs `(A, B) ∈ feet`. -/
theorem NBP.exists_right_balancedRectangle_cover_of_isReadK_two_pow
    {κ α : Type*} [DecidableEq κ] [DecidableEq α] {m V k : ℕ}
    (P : NBP (κ ⊕ Fin m) α V) (hk : 1 ≤ k)
    (hreadR : ∀ l ∈ P.routes, ∀ i : Fin m, (l.map Prod.fst).count (Sum.inr i) ≤ k)
    (hm : 64 * k ^ 2 * 2 ^ k ≤ m) :
    let s := m / (16 * 2 ^ k)
    ∃ feet : List (Finset (Fin m) × Finset (Fin m)),
      feet.length ≤ (P.wireCount + 1) ^ (4 * k ^ 2) ∧
      (∀ p ∈ feet, Disjoint p.fst p.snd ∧ s ≤ p.fst.card ∧ s ≤ p.snd.card) ∧
      ∀ xL : κ → α, ∃ cover : List (BalancedRectangle m α s),
        cover.length = feet.length ∧
        (∀ idx (h : idx < cover.length) (h' : idx < feet.length),
          (cover[idx]).left = (feet[idx]).fst ∧
          (cover[idx]).right = (feet[idx]).snd) ∧
        (∀ R ∈ cover, R.toSet ⊆ {xR | P.Accepts (Sum.elim xL xR)}) ∧
        (∀ xR, P.Accepts (Sum.elim xL xR) → ∃ R ∈ cover, xR ∈ R.toSet) := by
  classical
  set s := m / (16 * 2 ^ k)
  let enc (edges : List (NBP.Edge P)) : Fin (4 * k ^ 2) → Option (NBP.Edge P) :=
    fun i => edges[i.val]?
  let Code := Fin (4 * k ^ 2) → Option (NBP.Edge P)
  let GoodCut (edges : List (NBP.Edge P)) : Prop :=
    edges.length < 4 * k ^ 2 ∧
    (∀ a : Fin (edges.length + 1),
      (reachRight P (segStartR P.sourceNode edges a) (segEndR P.targetNode edges a)).card ≤
        m / (4 * k)) ∧
    (∀ i : Fin m,
      #{a : Fin (edges.length + 1) |
        i ∈ reachRight P (segStartR P.sourceNode edges a) (segEndR P.targetNode edges a)} ≤ k)
  let HasCut (c : Code) : Prop := ∃ edges : List (NBP.Edge P), GoodCut edges ∧ enc edges = c
  let cutRightVars (edges : List (NBP.Edge P)) : Finset (Fin m) :=
    (edges.filterMap fun e =>
      match e.label with | some (Sum.inr i, _) => some i | _ => none).toFinset
  have hcutRight_card : ∀ edges : List (NBP.Edge P), edges.length < 4 * k ^ 2 →
      (cutRightVars edges).card ≤ 4 * k ^ 2 := fun edges hlen =>
    calc (cutRightVars edges).card
        ≤ (edges.filterMap fun e => match e.label with
            | some (Sum.inr i, _) => some i | _ => none).length := List.toFinset_card_le _
      _ ≤ edges.length := List.length_filterMap_le _ _
      _ ≤ 4 * k ^ 2 := hlen.le
  -- Choose `xL`-independent `(S, A, B)` for every good cut `edges`.
  have hcut_split : ∀ (c : Code) (hc : HasCut c),
      let edges := hc.choose
      ∃ (S : Finset (Fin (edges.length + 1))) (A B : Finset (Fin m)),
        Disjoint A B ∧ Disjoint A (cutRightVars edges) ∧ Disjoint B (cutRightVars edges) ∧
        (∀ a ∈ S, Disjoint (reachRight P (segStartR P.sourceNode edges a)
          (segEndR P.targetNode edges a)) B) ∧
        (∀ a ∉ S, Disjoint (reachRight P (segStartR P.sourceNode edges a)
          (segEndR P.targetNode edges a)) A) ∧
        s ≤ A.card ∧ s ≤ B.card := fun c hc =>
    exists_balanced_disjoint_sets_of_bounded_freq_two_pow hk hm
      (fun a => reachRight P (segStartR P.sourceNode hc.choose a)
        (segEndR P.targetNode hc.choose a))
      hc.choose_spec.left.right.left hc.choose_spec.left.right.right
      (cutRightVars hc.choose) (hcutRight_card hc.choose hc.choose_spec.left.left)
  let goodCodes : Finset Code := univ.filter HasCut
  let codeList := goodCodes.attach.toList
  let footOf (c : {c : Code // c ∈ goodCodes}) : Finset (Fin m) × Finset (Fin m) :=
    let hc : HasCut c.val := (mem_filter.mp c.property).right
    let hsp := hcut_split c.val hc
    (hsp.choose_spec.choose, hsp.choose_spec.choose_spec.choose)
  let feet : List (Finset (Fin m) × Finset (Fin m)) := codeList.map footOf
  refine ⟨feet, ?_, ?_, ?_⟩
  · calc feet.length = codeList.length := List.length_map _
      _ = goodCodes.card := by simp [codeList]
      _ ≤ Fintype.card Code := Finset.card_le_univ goodCodes
      _ = (P.wireCount + 1) ^ (4 * k ^ 2) := by
          simp only [Code, Fintype.card_fun, Fintype.card_option, Fintype.card_fin, NBP.card_edge]
  · intro p hp
    rcases List.mem_map.mp hp with ⟨c, _, rfl⟩
    let hc : HasCut c.val := (mem_filter.mp c.property).right
    have hspec := (hcut_split c.val hc).choose_spec.choose_spec.choose_spec
    exact ⟨hspec.left, hspec.right.right.right.right.right.left,
      hspec.right.right.right.right.right.right⟩
  · intro xL
    let rectOf (c : {c : Code // c ∈ goodCodes}) : BalancedRectangle m α s :=
      let hc : HasCut c.val := (mem_filter.mp c.property).right
      let edges := hc.choose
      let hsp := hcut_split c.val hc
      let S := hsp.choose
      let A := hsp.choose_spec.choose
      let B := hsp.choose_spec.choose_spec.choose
      have hspec := hsp.choose_spec.choose_spec.choose_spec
      have hwalk_indep : ∀ (a : Fin (edges.length + 1)) (D : Finset (Fin m)),
          Disjoint (reachRight P (segStartR P.sourceNode edges a)
            (segEndR P.targetNode edges a)) D →
          ∀ (σ : NBP.Walk P (segStartR P.sourceNode edges a) (segEndR P.targetNode edges a))
            (xR yR : Fin m → α), (∀ i ∉ D, xR i = yR i) →
            (σ.Active (Sum.elim xL xR) ↔ σ.Active (Sum.elim xL yR)) := by
        intro a D hdisj σ xR yR hxy
        constructor
        · refine walk_active_of_eq_on σ fun coord hcoord => ?_
          cases coord with
          | inl u => rfl
          | inr i =>
            have hi : i ∈ reachRight P (segStartR P.sourceNode edges a)
                (segEndR P.targetNode edges a) := (mem_reachRight P).mpr ⟨σ, hcoord⟩
            exact hxy i (Finset.disjoint_left.mp hdisj hi)
        · refine walk_active_of_eq_on σ fun coord hcoord => ?_
          cases coord with
          | inl u => rfl
          | inr i =>
            have hi : i ∈ reachRight P (segStartR P.sourceNode edges a)
                (segEndR P.targetNode edges a) := (mem_reachRight P).mpr ⟨σ, hcoord⟩
            exact (hxy i (Finset.disjoint_left.mp hdisj hi)).symm
      { left := A
        right := B
        disjoint := hspec.left
        card_left := hspec.right.right.right.right.right.left
        card_right := hspec.right.right.right.right.right.right
        predLeft := fun xR => (∀ e ∈ edges, e.on (Sum.elim xL xR) = true) ∧
          ∀ a ∈ S, ∃ σ : NBP.Walk P (segStartR P.sourceNode edges a)
            (segEndR P.targetNode edges a), σ.Active (Sum.elim xL xR)
        predRight := fun xR =>
          ∀ a ∉ S, ∃ σ : NBP.Walk P (segStartR P.sourceNode edges a)
            (segEndR P.targetNode edges a), σ.Active (Sum.elim xL xR)
        indepLeft := fun xR yR hxy => by
          refine and_congr (forall₂_congr fun e he => ?_)
            (forall₂_congr fun a ha => exists_congr fun σ =>
              hwalk_indep a B (hspec.right.right.right.left a ha) σ xR yR hxy)
          change e.wire.on (Sum.elim xL xR) = true ↔ e.wire.on (Sum.elim xL yR) = true
          cases hl : e.wire.label with
          | none => simp [NBP.Wire.on, hl]
          | some p =>
            rcases p with ⟨coord, val⟩
            cases coord with
            | inl u =>
              dsimp only [NBP.Wire.on]; rw [hl]; rfl
            | inr i =>
              have hiW : i ∈ cutRightVars edges := by
                rw [List.mem_toFinset, List.mem_filterMap]
                exact ⟨e, he, by simp [NBP.Edge.label, hl]⟩
              dsimp only [NBP.Wire.on]
              rw [hl, Option.all_some, Option.all_some, Sum.elim_inr, Sum.elim_inr,
                hxy i (Finset.disjoint_right.mp hspec.right.right.left hiW)]
        indepRight := fun xR yR hxy =>
          forall₂_congr fun a ha => exists_congr fun σ =>
            hwalk_indep a A (hspec.right.right.right.right.left a ha) σ xR yR hxy }
    let cover : List (BalancedRectangle m α s) := codeList.map rectOf
    refine ⟨cover, by simp [cover, feet], fun idx h h' => ?_, fun R hR => ?_, fun xR hxR => ?_⟩
    · simp only [cover, feet, List.getElem_map]
      exact ⟨rfl, rfl⟩
    · rcases List.mem_map.mp hR with ⟨c, _, rfl⟩
      rintro xR ⟨⟨hedges, hS⟩, hSc⟩
      refine (NBP.accepts_iff_exists_active_walk P (Sum.elim xL xR)).mpr
        (exists_active_walk_of_segmentsR P (Sum.elim xL xR) _ P.sourceNode P.targetNode hedges
          fun a => ?_)
      by_cases ha : a ∈ (hcut_split c.val (mem_filter.mp c.property).right).choose
      · exact hS a ha
      · exact hSc a ha
    · obtain ⟨π, hπ⟩ := (NBP.accepts_iff_exists_active_walk P (Sum.elim xL xR)).mp hxR
      obtain ⟨edges, hcard, hcross, hwalk, hact⟩ :=
        exists_greedyRightCut P (m / (4 * k)) π.length π le_rfl
      obtain ⟨hlen, hfreq⟩ := greedyRightCut_length_and_freq P hk hreadR edges hcross hwalk
      let c : Code := enc edges
      have hc : HasCut c := ⟨edges, ⟨hlen, hcard, hfreq⟩, rfl⟩
      have hchoose_eq : hc.choose = edges := by
        refine List.ext_getElem? fun i => ?_
        by_cases hi : i < 4 * k ^ 2
        · have heq := congrFun hc.choose_spec.right ⟨i, hi⟩
          simpa only [enc, c] using heq
        · have h1 : hc.choose.length ≤ i := by have := hc.choose_spec.left.left; omega
          have h2 : edges.length ≤ i := by omega
          rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]
      have hcmem : c ∈ goodCodes := mem_filter.mpr ⟨mem_univ c, hc⟩
      have hcmem_list : ⟨c, hcmem⟩ ∈ codeList := Finset.mem_toList.mpr (Finset.mem_attach _ _)
      refine ⟨rectOf ⟨c, hcmem⟩, List.mem_map_of_mem hcmem_list, ?_⟩
      obtain ⟨hedges, hsegs⟩ := hact (Sum.elim xL xR) hπ
      have hmem_of_eq : ∀ {e₁ e₂ : List (NBP.Edge P)} (heq : e₁ = e₂)
          (S₁ : Finset (Fin (e₁.length + 1))),
          (∀ e ∈ e₂, e.on (Sum.elim xL xR) = true) →
          (∀ a : Fin (e₂.length + 1),
            ∃ σ : NBP.Walk P (segStartR P.sourceNode e₂ a) (segEndR P.targetNode e₂ a),
              σ.Active (Sum.elim xL xR)) →
          ((∀ e ∈ e₁, e.on (Sum.elim xL xR) = true) ∧
            ∀ a ∈ S₁, ∃ σ : NBP.Walk P (segStartR P.sourceNode e₁ a) (segEndR P.targetNode e₁ a),
              σ.Active (Sum.elim xL xR)) ∧
          ∀ a ∉ S₁, ∃ σ : NBP.Walk P (segStartR P.sourceNode e₁ a) (segEndR P.targetNode e₁ a),
            σ.Active (Sum.elim xL xR) := by
        rintro e₁ _ rfl S₁ he hs
        exact ⟨⟨he, fun a _ => hs a⟩, fun a _ => hs a⟩
      exact hmem_of_eq hchoose_eq _ hedges hsegs

/-! ### Part 3C: Perfect-matching cross-edge existence, pure-`ℤ` Lindsey, & `matchingIP` LB -/

private abbrev PerfMatch (m : ℕ) :=
  {μ : Equiv.Perm (Fin (2 * m)) // ∀ u, μ (μ u) = u ∧ μ u ≠ u}

private theorem perfMatch_nonempty (m : ℕ) : Nonempty (PerfMatch m) := by
  let f : Fin (2 * m) → Fin (2 * m) := fun u =>
    if h : u.val % 2 = 0 then ⟨u.val + 1, by have := u.isLt; omega⟩
    else ⟨u.val - 1, by have := u.isLt; omega⟩
  have hinv : Function.Involutive f := fun u => by
    dsimp only [f]
    by_cases h : u.val % 2 = 0
    · rw [dite_eq_left h]
      have h2 : ¬ (u.val + 1) % 2 = 0 := by omega
      rw [dite_eq_right h2]
      exact Fin.ext (by dsimp only; omega)
    · rw [dite_eq_right h]
      have h2 : (u.val - 1) % 2 = 0 := by omega
      rw [dite_eq_left h2]
      exact Fin.ext (by dsimp only; omega)
  have hne : ∀ u, f u ≠ u := fun u => by
    dsimp only [f]
    by_cases h : u.val % 2 = 0
    · rw [dite_eq_left h]; intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; omega
    · rw [dite_eq_right h]; intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; omega
  exact ⟨⟨hinv.toPerm f, fun u => ⟨hinv u, hne u⟩⟩⟩

private noncomputable def greedyCrossFrom {m : ℕ} (A B : Finset (Fin (2 * m))) :
    ℕ → Finset (Fin (2 * m)) → PerfMatch m → ℕ
  | 0, _, _ => 0
  | d + 1, V, μ =>
    if h : (A \ V).Nonempty then
      let a := (A \ V).min' h
      (if μ.val a ∈ B then 1 else 0) + greedyCrossFrom A B d (V ∪ {a, μ.val a}) μ
    else 0

private theorem greedyCrossFrom_le_steps {m : ℕ} (A B : Finset (Fin (2 * m))) :
    ∀ (d : ℕ) (V : Finset (Fin (2 * m))) (μ : PerfMatch m),
      greedyCrossFrom A B d V μ ≤ d
  | 0, _, _ => le_rfl
  | d + 1, V, μ => by
    dsimp only [greedyCrossFrom]
    by_cases h : (A \ V).Nonempty
    · rw [dite_eq_left h]
      have ih := greedyCrossFrom_le_steps A B d (V ∪ {(A \ V).min' h, μ.val ((A \ V).min' h)}) μ
      split_ifs <;> omega
    · rw [dite_eq_right h]; exact Nat.zero_le _

private theorem greedyCrossFrom_le_cross_outside {m : ℕ} (A B : Finset (Fin (2 * m))) :
    ∀ (d : ℕ) (V : Finset (Fin (2 * m))) (μ : PerfMatch m),
      greedyCrossFrom A B d V μ ≤ #((A \ V).filter fun u => μ.val u ∈ B)
  | 0, _, _ => Nat.zero_le _
  | d + 1, V, μ => by
    dsimp only [greedyCrossFrom]
    by_cases h : (A \ V).Nonempty
    · rw [dite_eq_left h]
      set a := (A \ V).min' h
      have ha_mem : a ∈ A \ V := Finset.min'_mem (A \ V) h
      have ih := greedyCrossFrom_le_cross_outside A B d (V ∪ {a, μ.val a}) μ
      have hsub : ((A \ (V ∪ {a, μ.val a})).filter fun u => μ.val u ∈ B) ⊆
          ((A \ V).filter fun u => μ.val u ∈ B).erase a := by
        intro u hu
        simp only [Finset.mem_erase, mem_filter, Finset.mem_sdiff, Finset.mem_union,
          Finset.mem_insert, Finset.mem_singleton, not_or] at hu ⊢
        exact ⟨hu.left.right.right.left, ⟨hu.left.left, hu.left.right.left⟩, hu.right⟩
      by_cases hB : μ.val a ∈ B
      · rw [ite_eq_left hB]
        have ha_in : a ∈ (A \ V).filter fun u => μ.val u ∈ B := mem_filter.mpr ⟨ha_mem, hB⟩
        have hle1 := Finset.card_le_card hsub
        have hle2 := Finset.card_erase_add_one ha_in
        omega
      · rw [ite_eq_right hB, zero_add]
        exact ih.trans ((Finset.card_le_card hsub).trans (Finset.card_erase_le))
    · rw [dite_eq_right h]; exact Nat.zero_le _

private theorem card_perfMatch_ext_fiber_eq {m : ℕ} (V : Finset (Fin (2 * m)))
    (φ : Fin (2 * m) → Fin (2 * m)) (hVclosed : ∀ u ∈ V, φ u ∈ V)
    (a : Fin (2 * m)) {v₁ v₂ : Fin (2 * m)} (hv₁ : v₁ ∉ V ∪ {a}) (hv₂ : v₂ ∉ V ∪ {a}) :
    #(univ.filter fun μ : PerfMatch m => (∀ u ∈ V, μ.val u = φ u) ∧ μ.val a = v₁) =
      #(univ.filter fun μ : PerfMatch m => (∀ u ∈ V, μ.val u = φ u) ∧ μ.val a = v₂) := by
  classical
  let τ : Equiv.Perm (Fin (2 * m)) := Equiv.swap v₁ v₂
  have hτ_inv : ∀ u, τ (τ u) = u := fun u => Equiv.swap_apply_self v₁ v₂ u
  have hτ_fix_V : ∀ u ∈ V, τ u = u := fun u hu =>
    Equiv.swap_apply_of_ne_of_ne (fun h => hv₁ (Finset.mem_union_left _ (h ▸ hu)))
      (fun h => hv₂ (Finset.mem_union_left _ (h ▸ hu)))
  have hτ_fix_a : τ a = a :=
    Equiv.swap_apply_of_ne_of_ne (fun h => hv₁ (Finset.mem_union_right _ (by simp [h])))
      (fun h => hv₂ (Finset.mem_union_right _ (by simp [h])))
  have hconj_pm : ∀ μ : PerfMatch m, ∀ u, (τ * μ.val * τ) ((τ * μ.val * τ) u) = u ∧
      (τ * μ.val * τ) u ≠ u := fun μ u => by
    refine ⟨?_, ?_⟩
    · change τ (μ.val (τ (τ (μ.val (τ u))))) = u
      rw [hτ_inv, (μ.property (τ u)).left, hτ_inv]
    · intro heq
      have h1 : τ (μ.val (τ u)) = u := heq
      have h2 : μ.val (τ u) = τ u := by
        have := congrArg τ h1
        rwa [hτ_inv] at this
      exact (μ.property (τ u)).right h2
  let conj (μ : PerfMatch m) : PerfMatch m := ⟨τ * μ.val * τ, hconj_pm μ⟩
  have hconj_invol : ∀ μ : PerfMatch m, conj (conj μ) = μ := fun μ => by
    apply Subtype.ext; apply Equiv.ext; intro u
    change τ (τ (μ.val (τ (τ u)))) = μ.val u
    rw [hτ_inv, hτ_inv]
  refine Finset.card_bij (fun μ _ => conj μ) (fun μ hμ => ?_)
    (fun μ₁ _ μ₂ _ heq => by rw [← hconj_invol μ₁, ← hconj_invol μ₂, heq])
    (fun μ hμ => ⟨conj μ, ?_, hconj_invol μ⟩)
  · rcases (mem_filter.mp hμ).right with ⟨hV, ha1⟩
    rw [mem_filter]
    refine ⟨mem_univ _, fun u hu => ?_, ?_⟩
    · change τ (μ.val (τ u)) = φ u
      rw [hτ_fix_V u hu, hV u hu, hτ_fix_V (φ u) (hVclosed u hu)]
    · change τ (μ.val (τ a)) = v₂
      rw [hτ_fix_a, ha1]
      exact Equiv.swap_apply_left v₁ v₂
  · rcases (mem_filter.mp hμ).right with ⟨hV, ha2⟩
    rw [mem_filter]
    refine ⟨mem_univ _, fun u hu => ?_, ?_⟩
    · change τ (μ.val (τ u)) = φ u
      rw [hτ_fix_V u hu, hV u hu, hτ_fix_V (φ u) (hVclosed u hu)]
    · change τ (μ.val (τ a)) = v₁
      rw [hτ_fix_a, ha2]
      exact Equiv.swap_apply_right v₁ v₂

private theorem greedyCross_exp_bound {m s : ℕ} (hs1 : 1 ≤ s) (hsm : s ≤ m)
    (A B : Finset (Fin (2 * m))) (hAB : Disjoint A B) (hA : s ≤ A.card) (hB : s ≤ B.card) :
    ∀ (d t c : ℕ), t + d = (s + 1) / 2 →
      ∀ (V : Finset (Fin (2 * m))) (φ : Fin (2 * m) → Fin (2 * m)),
        V.card = 2 * t → (∀ u ∈ V, φ u ∈ V) → (B ∩ V).card = c → c ≤ t →
        let Ext := univ.filter fun μ : PerfMatch m => ∀ u ∈ V, μ.val u = φ u
        (4 * m) ^ d * ∑ μ ∈ Ext, 2 ^ (d - greedyCrossFrom A B d V μ) ≤
          (8 * m - s) ^ d * Ext.card := by
  classical
  intro d
  induction d with
  | zero =>
    intro t c _ V φ _ _ _ _
    simp [greedyCrossFrom]
  | succ d ih =>
    intro t c htd V φ hVcard hVcl hBVcard hct
    set Ext : Finset (PerfMatch m) := univ.filter fun μ : PerfMatch m => ∀ u ∈ V, μ.val u = φ u
    have h2t_lt_s : 2 * t < s := by omega
    have hAV_ne : (A \ V).Nonempty := by
      have hcard : 0 < (A \ V).card := by
        have h1 := Finset.le_card_sdiff V A
        omega
      exact Finset.card_pos.mp hcard
    set a := (A \ V).min' hAV_ne
    have ha_mem : a ∈ A \ V := Finset.min'_mem (A \ V) hAV_ne
    have haA : a ∈ A := (Finset.mem_sdiff.mp ha_mem).left
    have haV : a ∉ V := (Finset.mem_sdiff.mp ha_mem).right
    have haB : a ∉ B := Finset.disjoint_left.mp hAB haA
    set Rem : Finset (Fin (2 * m)) := (V ∪ {a})ᶜ
    have hRem_card : Rem.card = 2 * m - 2 * t - 1 := by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint
        (Finset.disjoint_singleton_right.mpr haV), hVcard, Finset.card_singleton]
      omega
    have hRem_ne : Rem.Nonempty := by
      have hpos : 0 < Rem.card := by
        rw [hRem_card, Nat.sub_sub]
        exact Nat.sub_pos_of_lt (lt_of_le_of_lt (Nat.le_trans h2t_lt_s hsm)
          (by rw [two_mul]; exact Nat.lt_add_of_pos_left (hs1.trans hsm)))
      exact Finset.card_pos.mp hpos
    -- Partition `Ext` by `μ.val a ∈ Rem`.
    let Fib (v : Fin (2 * m)) : Finset (PerfMatch m) :=
      univ.filter fun μ : PerfMatch m => (∀ u ∈ V, μ.val u = φ u) ∧ μ.val a = v
    have hmap_mem : ∀ μ ∈ Ext, μ.val a ∈ Rem := fun μ hμ => by
      have hV := (mem_filter.mp hμ).right
      rw [Finset.mem_compl, Finset.mem_union, Finset.mem_singleton]
      rintro (hmemV | heq)
      · have h1 : μ.val (μ.val a) = a := (μ.property a).left
        have h2 : μ.val (μ.val a) = φ (μ.val a) := hV (μ.val a) hmemV
        exact haV (h1 ▸ h2 ▸ hVcl (μ.val a) hmemV)
      · exact (μ.property a).right heq
    have hFib_eq : ∀ v ∈ Rem, Fib v = Ext.filter fun μ => μ.val a = v := fun v _ => by
      ext μ; simp [Fib, Ext]
    obtain ⟨v₀, hv₀⟩ := hRem_ne
    set K := (Fib v₀).card
    have hFib_card : ∀ v ∈ Rem, (Fib v).card = K := fun v hv =>
      card_perfMatch_ext_fiber_eq V φ hVcl a (Finset.mem_compl.mp hv) (Finset.mem_compl.mp hv₀)
    have hExt_card : Ext.card = Rem.card * K := by
      have hpart := Finset.card_eq_sum_card_fiberwise (f := fun μ : PerfMatch m => μ.val a)
        (s := Ext) (t := Rem) hmap_mem
      rw [hpart]
      calc ∑ v ∈ Rem, #(Ext.filter fun μ => μ.val a = v)
          = ∑ v ∈ Rem, #(Fib v) := Finset.sum_congr rfl fun v hv => by rw [← hFib_eq v hv]
        _ = ∑ _v ∈ Rem, K := Finset.sum_congr rfl fun v hv => hFib_card v hv
        _ = Rem.card * K := by simp
    -- Step bound for each `v ∈ Rem`.
    have hstep_v : ∀ v ∈ Rem,
        (4 * m) ^ d * ∑ μ ∈ Fib v, 2 ^ (d + 1 - greedyCrossFrom A B (d + 1) V μ) ≤
          (if v ∈ B then 1 else 2) * (8 * m - s) ^ d * K := by
      intro v hv
      have hv_not : v ∉ V ∪ {a} := Finset.mem_compl.mp hv
      have hvV : v ∉ V := fun h => hv_not (Finset.mem_union_left _ h)
      have hva : v ≠ a := fun h => hv_not (Finset.mem_union_right _ (by simp [h]))
      let V' : Finset (Fin (2 * m)) := V ∪ {a, v}
      let φ' : Fin (2 * m) → Fin (2 * m) := Function.update (Function.update φ a v) v a
      have hV'_card : V'.card = 2 * (t + 1) := by
        have hdisj : Disjoint V ({a, v} : Finset (Fin (2 * m))) :=
          Finset.disjoint_right.mpr fun u hu => by
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact haV
            · rw [Finset.mem_singleton.mp hu']; exact hvV
        rw [Finset.card_union_of_disjoint hdisj, hVcard, Finset.card_pair hva.symm]; omega
      have hV'_cl : ∀ u ∈ V', φ' u ∈ V' := fun u hu => by
        rcases Finset.mem_union.mp hu with huV | huav
        · have hne1 : u ≠ v := fun h => hvV (h ▸ huV)
          have hne2 : u ≠ a := fun h => haV (h ▸ huV)
          dsimp only [φ']
          rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
          exact Finset.mem_union_left _ (hVcl u huV)
        · rcases Finset.mem_insert.mp huav with rfl | huv
          · dsimp only [φ']
            rw [Function.update_of_ne hva.symm, Function.update_self]
            exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          · rw [Finset.mem_singleton.mp huv]
            dsimp only [φ']
            rw [Function.update_self]
            exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      have hFib_eq_Ext' : Fib v = univ.filter fun μ : PerfMatch m => ∀ u ∈ V', μ.val u = φ' u := by
        ext μ
        simp only [Fib, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨hV, hav⟩ u hu
          rcases Finset.mem_union.mp hu with huV | huav
          · have hne1 : u ≠ v := fun h => hvV (h ▸ huV)
            have hne2 : u ≠ a := fun h => haV (h ▸ huV)
            dsimp only [φ']; rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
            exact hV u huV
          · rcases Finset.mem_insert.mp huav with rfl | huv
            · dsimp only [φ']; rw [Function.update_of_ne hva.symm, Function.update_self]; exact hav
            · rw [Finset.mem_singleton.mp huv]
              dsimp only [φ']; rw [Function.update_self]
              rw [← hav]; exact (μ.property a).left
        · intro hV'
          refine ⟨fun u hu => ?_, ?_⟩
          · have h1 := hV' u (Finset.mem_union_left _ hu)
            have hne1 : u ≠ v := fun h => hvV (h ▸ hu)
            have hne2 : u ≠ a := fun h => haV (h ▸ hu)
            dsimp only [φ'] at h1
            rwa [Function.update_of_ne hne1, Function.update_of_ne hne2] at h1
          · have h1 := hV' a (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
            dsimp only [φ'] at h1
            rwa [Function.update_of_ne hva.symm, Function.update_self] at h1
      have hBV'_card : (B ∩ V').card = c + if v ∈ B then 1 else 0 := by
        have hdisj : Disjoint (B ∩ V) (B ∩ {a, v}) :=
          Finset.disjoint_of_subset_left Finset.inter_subset_right
            (Finset.disjoint_of_subset_right Finset.inter_subset_right
              (Finset.disjoint_right.mpr fun u hu => by
                rcases Finset.mem_insert.mp hu with rfl | hu'
                · exact haV
                · rw [Finset.mem_singleton.mp hu']; exact hvV))
        rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint hdisj, hBVcard]
        congr 1
        by_cases hvB : v ∈ B
        · have heq : B ∩ {a, v} = {v} := by
            ext u
            simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨huB, rfl | rfl⟩
              · exact absurd huB haB
              · rfl
            · rintro rfl; exact ⟨hvB, Or.inr rfl⟩
          rw [ite_eq_left hvB, heq, Finset.card_singleton]
        · have heq : B ∩ {a, v} = ∅ := by
            ext u
            simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, notMem_empty,
              iff_false, not_and, not_or]
            intro huB
            exact ⟨fun h => haB (h ▸ huB), fun h => hvB (h ▸ huB)⟩
          rw [ite_eq_right hvB, heq, Finset.card_empty]
      have hih := ih (t + 1) (c + if v ∈ B then 1 else 0) (by omega) V' φ'
        hV'_card hV'_cl hBV'_card (by split_ifs <;> omega)
      dsimp only at hih
      rw [← hFib_eq_Ext', hFib_card v hv] at hih
      have hterm : ∀ μ ∈ Fib v,
          2 ^ (d + 1 - greedyCrossFrom A B (d + 1) V μ) =
            (if v ∈ B then 1 else 2) * 2 ^ (d - greedyCrossFrom A B d V' μ) := by
        intro μ hμ
        have hav : μ.val a = v := (mem_filter.mp hμ).right.right
        have hgc : greedyCrossFrom A B (d + 1) V μ =
            (if v ∈ B then 1 else 0) + greedyCrossFrom A B d V' μ := by
          dsimp only [greedyCrossFrom]
          rw [dite_eq_left hAV_ne]
          simp only [a, hav, V']
        have hle_d : greedyCrossFrom A B d V' μ ≤ d := greedyCrossFrom_le_steps A B d V' μ
        rw [hgc]
        by_cases hvB : v ∈ B
        · simp only [hvB, ↓reduceIte, one_mul]
          congr 1; omega
        · simp only [hvB, ↓reduceIte, zero_add]
          have hsub : d + 1 - greedyCrossFrom A B d V' μ = (d - greedyCrossFrom A B d V' μ) + 1 :=
            by omega
          rw [hsub, pow_succ']
      calc (4 * m) ^ d * ∑ μ ∈ Fib v, 2 ^ (d + 1 - greedyCrossFrom A B (d + 1) V μ)
          = (4 * m) ^ d * ∑ μ ∈ Fib v,
              (if v ∈ B then 1 else 2) * 2 ^ (d - greedyCrossFrom A B d V' μ) := by
            congr 1; exact Finset.sum_congr rfl hterm
        _ = (if v ∈ B then 1 else 2) *
              ((4 * m) ^ d * ∑ μ ∈ Fib v, 2 ^ (d - greedyCrossFrom A B d V' μ)) := by
            rw [← Finset.mul_sum]; ring
        _ ≤ (if v ∈ B then 1 else 2) * ((8 * m - s) ^ d * K) := Nat.mul_le_mul_left _ hih
        _ = (if v ∈ B then 1 else 2) * (8 * m - s) ^ d * K := by ring
    -- Sum over `v ∈ Rem` and combine with `h := #(Rem ∩ B) ≥ s - c ≥ s / 2`.
    have hsplit_sum : ∑ μ ∈ Ext, 2 ^ (d + 1 - greedyCrossFrom A B (d + 1) V μ) =
        ∑ v ∈ Rem, ∑ μ ∈ Fib v, 2 ^ (d + 1 - greedyCrossFrom A B (d + 1) V μ) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmap_mem]
      exact Finset.sum_congr rfl fun v hv => by rw [← hFib_eq v hv]
    set h := (Rem ∩ B).card
    have hh_ge : s - c ≤ h := by
      have h1 : B \ V ⊆ Rem ∩ B := by
        intro u hu
        rw [Finset.mem_sdiff] at hu
        rw [Finset.mem_inter, Finset.mem_compl, Finset.mem_union, Finset.mem_singleton]
        refine ⟨?_, hu.left⟩
        rintro (huV | rfl)
        · exact hu.right huV
        · exact haB hu.left
      have h2 : (B \ V).card = B.card - (B ∩ V).card := by
        have := Finset.card_sdiff_add_card_inter B V; omega
      have h3 := Finset.card_le_card h1
      omega
    have h2h : s ≤ 2 * h := by omega
    have hwt_sum : ∑ v ∈ Rem, (if v ∈ B then (1 : ℕ) else 2) = 2 * Rem.card - h := by
      have h1 : ∑ v ∈ Rem, (if v ∈ B then (1 : ℕ) else 2) + h = 2 * Rem.card := by
        have h2 : h = ∑ v ∈ Rem, if v ∈ B then (1 : ℕ) else 0 := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
            Finset.filter_mem_eq_inter]
        rw [h2, ← Finset.sum_add_distrib]
        calc ∑ v ∈ Rem, ((if v ∈ B then (1 : ℕ) else 2) + if v ∈ B then 1 else 0)
            = ∑ _v ∈ Rem, 2 := Finset.sum_congr rfl fun v _ => by split_ifs <;> rfl
          _ = 2 * Rem.card := by simp [Nat.mul_comm]
      omega
    have hRem_le_2m : Rem.card ≤ 2 * m := by
      have := Finset.card_le_univ Rem; simpa using this
    have hlin : 4 * m * (2 * Rem.card - h) ≤ (8 * m - s) * Rem.card := by
      have hh_le_Rem : h ≤ Rem.card := Finset.card_le_card Finset.inter_subset_left
      have h1 : s * Rem.card ≤ 4 * m * h := by
        calc s * Rem.card ≤ (2 * h) * (2 * m) := Nat.mul_le_mul h2h hRem_le_2m
          _ = 4 * m * h := by ring
      have h2 : 4 * m * (2 * Rem.card - h) + 4 * m * h = 8 * m * Rem.card := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]; ring
      have h3 : (8 * m - s) * Rem.card + s * Rem.card = 8 * m * Rem.card := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      omega
    calc (4 * m) ^ (d + 1) * ∑ μ ∈ Ext, 2 ^ (d + 1 - greedyCrossFrom A B (d + 1) V μ)
        = 4 * m * ∑ v ∈ Rem,
            ((4 * m) ^ d * ∑ μ ∈ Fib v, 2 ^ (d + 1 - greedyCrossFrom A B (d + 1) V μ)) := by
          rw [hsplit_sum, pow_succ', mul_assoc, Finset.mul_sum]
      _ ≤ 4 * m * ∑ v ∈ Rem, ((if v ∈ B then 1 else 2) * (8 * m - s) ^ d * K) :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum hstep_v)
      _ = 4 * m * ((∑ v ∈ Rem, if v ∈ B then (1 : ℕ) else 2) * ((8 * m - s) ^ d * K)) := by
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ => by ring
      _ = (4 * m * (2 * Rem.card - h)) * ((8 * m - s) ^ d * K) := by rw [hwt_sum]; ring
      _ ≤ ((8 * m - s) * Rem.card) * ((8 * m - s) ^ d * K) := Nat.mul_le_mul_right _ hlin
      _ = (8 * m - s) ^ (d + 1) * Ext.card := by rw [hExt_card, pow_succ']; ring

/-- **Pure-`ℕ` simultaneous cross-edge existence for fixed-point-free involutions**: for any list
`feet` of disjoint pairs `(A, B)` of cardinality `≥ s` in `Fin (2 * m)` (`1 ≤ s ≤ m`, `1 ≤ r ≤
(s + 1) / 2`), if `feet.length * 2 ^ (r - 1) * (8 * m - s) ^ ((s + 1) / 2) <
(8 * m) ^ ((s + 1) / 2)`, there exists a fixed-point-free involution `μ : Equiv.Perm (Fin (2 * m))`
(`∀ u, μ (μ u) = u ∧ μ u ≠ u`) satisfying `r ≤ #{u ∈ p.fst | μ u ∈ p.snd}` for every
`p ∈ feet`. -/
theorem exists_perfectMatching_crossEdges_ge {m s r : ℕ}
    (hs1 : 1 ≤ s) (hsm : s ≤ m) (hr1 : 1 ≤ r) (hrs : r ≤ (s + 1) / 2)
    (feet : List (Finset (Fin (2 * m)) × Finset (Fin (2 * m))))
    (hfeet : ∀ p ∈ feet, Disjoint p.fst p.snd ∧ s ≤ p.fst.card ∧ s ≤ p.snd.card)
    (hlen : feet.length * 2 ^ (r - 1) * (8 * m - s) ^ ((s + 1) / 2) <
      (8 * m) ^ ((s + 1) / 2)) :
    ∃ μ : Equiv.Perm (Fin (2 * m)),
      (∀ u, μ (μ u) = u ∧ μ u ≠ u) ∧
      ∀ p ∈ feet, r ≤ #(p.fst.filter fun u => μ u ∈ p.snd) := by
  classical
  set T := (s + 1) / 2
  have hPM_pos : 0 < Fintype.card (PerfMatch m) := by
    let := perfMatch_nonempty m
    exact Fintype.card_pos
  let Bad (p : Finset (Fin (2 * m)) × Finset (Fin (2 * m))) : Finset (PerfMatch m) :=
    univ.filter fun μ => #(p.fst.filter fun u => μ.val u ∈ p.snd) < r
  have hbad_bound : ∀ p ∈ feet,
      (8 * m) ^ T * #(Bad p) ≤ 2 ^ (r - 1) * (8 * m - s) ^ T * Fintype.card (PerfMatch m) := by
    intro p hp
    obtain ⟨hdisj, hA, hB⟩ := hfeet p hp
    have hexp := greedyCross_exp_bound hs1 hsm p.fst p.snd hdisj hA hB T 0 0 (by omega)
      ∅ id rfl (fun _ hu => absurd hu (notMem_empty _)) (by simp) le_rfl
    dsimp only at hexp
    have hExt_univ : (univ.filter fun μ : PerfMatch m => ∀ u ∈ (∅ : Finset (Fin (2 * m))),
        μ.val u = id u) = univ := by ext μ; simp
    rw [hExt_univ, Finset.card_univ] at hexp
    have hbad_sum : 2 ^ (T - (r - 1)) * #(Bad p) ≤
        ∑ μ : PerfMatch m, 2 ^ (T - greedyCrossFrom p.fst p.snd T ∅ μ) := by
      calc 2 ^ (T - (r - 1)) * #(Bad p)
          = ∑ _μ ∈ Bad p, 2 ^ (T - (r - 1)) := by simp [Nat.mul_comm]
        _ ≤ ∑ μ ∈ Bad p, 2 ^ (T - greedyCrossFrom p.fst p.snd T ∅ μ) := by
            refine Finset.sum_le_sum fun μ hμ => Nat.pow_le_pow_right two_pos ?_
            have hlt : #(p.fst.filter fun u => μ.val u ∈ p.snd) < r := (mem_filter.mp hμ).right
            have hgc := greedyCrossFrom_le_cross_outside p.fst p.snd T ∅ μ
            rw [Finset.sdiff_empty] at hgc
            omega
        _ ≤ ∑ μ : PerfMatch m, 2 ^ (T - greedyCrossFrom p.fst p.snd T ∅ μ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have h8pow : (8 * m) ^ T = 2 ^ (r - 1) * (2 ^ (T - (r - 1)) * (4 * m) ^ T) := by
      have h1 : 2 ^ (r - 1) * 2 ^ (T - (r - 1)) = 2 ^ T := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      calc (8 * m) ^ T = (2 * (4 * m)) ^ T := by ring
        _ = 2 ^ T * (4 * m) ^ T := Nat.mul_pow 2 (4 * m) T
        _ = 2 ^ (r - 1) * (2 ^ (T - (r - 1)) * (4 * m) ^ T) := by rw [← h1, mul_assoc]
    calc (8 * m) ^ T * #(Bad p)
        = 2 ^ (r - 1) * ((4 * m) ^ T * (2 ^ (T - (r - 1)) * #(Bad p))) := by rw [h8pow]; ring
      _ ≤ 2 ^ (r - 1) * ((4 * m) ^ T * ∑ μ : PerfMatch m,
            2 ^ (T - greedyCrossFrom p.fst p.snd T ∅ μ)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hbad_sum)
      _ ≤ 2 ^ (r - 1) * ((8 * m - s) ^ T * Fintype.card (PerfMatch m)) :=
          Nat.mul_le_mul_left _ hexp
      _ = 2 ^ (r - 1) * (8 * m - s) ^ T * Fintype.card (PerfMatch m) := by ring
  let AllBad : Finset (PerfMatch m) := feet.toFinset.biUnion Bad
  have hAllBad_lt : AllBad.card < Fintype.card (PerfMatch m) := by
    have hmul_lt : (8 * m) ^ T * AllBad.card < (8 * m) ^ T * Fintype.card (PerfMatch m) := by
      calc (8 * m) ^ T * AllBad.card
          ≤ (8 * m) ^ T * ∑ p ∈ feet.toFinset, #(Bad p) :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ p ∈ feet.toFinset, (8 * m) ^ T * #(Bad p) := Finset.mul_sum _ _ _
        _ ≤ ∑ _p ∈ feet.toFinset, (2 ^ (r - 1) * (8 * m - s) ^ T * Fintype.card (PerfMatch m)) :=
            Finset.sum_le_sum fun p hp => hbad_bound p (List.mem_toFinset.mp hp)
        _ = feet.toFinset.card * (2 ^ (r - 1) * (8 * m - s) ^ T * Fintype.card (PerfMatch m)) := by
            simp
        _ ≤ feet.length * (2 ^ (r - 1) * (8 * m - s) ^ T * Fintype.card (PerfMatch m)) :=
            Nat.mul_le_mul_right _ (List.toFinset_card_le feet)
        _ = (feet.length * 2 ^ (r - 1) * (8 * m - s) ^ T) * Fintype.card (PerfMatch m) := by ring
        _ < (8 * m) ^ T * Fintype.card (PerfMatch m) := Nat.mul_lt_mul_of_pos_right hlen hPM_pos
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  have hex_good : ∃ μ : PerfMatch m, μ ∉ AllBad := by
    by_contra hall
    push Not at hall
    have huniv : AllBad = univ := Finset.eq_univ_iff_forall.mpr hall
    rw [huniv, Finset.card_univ] at hAllBad_lt
    exact lt_irrefl _ hAllBad_lt
  obtain ⟨μ, hμ⟩ := hex_good
  refine ⟨μ.val, μ.property, fun p hp => ?_⟩
  by_contra hlt
  push Not at hlt
  exact hμ (Finset.mem_biUnion.mpr ⟨p, List.mem_toFinset.mpr hp, mem_filter.mpr ⟨mem_univ μ, hlt⟩⟩)

/-! ### Pure-`ℤ` two-sided matching inner-product Lindsey bound & involution density -/

private def boolChi (b : Bool) : ℤ := if b then -1 else 1

private theorem boolChi_xor (a b : Bool) : boolChi (xor a b) = boolChi a * boolChi b := by
  cases a <;> cases b <;> rfl

private theorem boolChi_sq (b : Bool) : boolChi b ^ 2 = 1 := by
  cases b <;> rfl

private def boolIP {r : ℕ} (x y : Fin r → Bool) : Bool :=
  (List.finRange r).foldl (fun a i => if x i && y i then !a else a) false

private theorem boolIP_xor_right {r : ℕ} (x y₁ y₂ : Fin r → Bool) :
    boolIP x (fun i => xor (y₁ i) (y₂ i)) = xor (boolIP x y₁) (boolIP x y₂) := by
  have hrec : ∀ l : List (Fin r),
      l.foldl (fun a i => if x i && xor (y₁ i) (y₂ i) then !a else a) false =
        xor (l.foldl (fun a i => if x i && y₁ i then !a else a) false)
          (l.foldl (fun a i => if x i && y₂ i then !a else a) false) := by
    intro l
    induction l with
    | nil => rfl
    | cons i t ih =>
      simp only [List.foldl_cons]
      rw [foldl_xor_bool t (fun j => x j && xor (y₁ j) (y₂ j)),
        foldl_xor_bool t (fun j => x j && y₁ j),
        foldl_xor_bool t (fun j => x j && y₂ j), ih]
      cases x i <;> cases y₁ i <;> cases y₂ i <;>
        cases t.foldl (fun a j => if x j && y₁ j then !a else a) false <;>
        cases t.foldl (fun a j => if x j && y₂ j then !a else a) false <;> rfl
  exact hrec (List.finRange r)

private theorem boolIP_update_true {r : ℕ} (x y : Fin r → Bool) (i₀ : Fin r) (hy : y i₀ = true) :
    boolIP (Function.update x i₀ (!x i₀)) y = !(boolIP x y) := by
  have hrec : ∀ l : List (Fin r), l.Nodup →
      l.foldl (fun a i => if Function.update x i₀ (!x i₀) i && y i then !a else a) false =
        if i₀ ∈ l then !(l.foldl (fun a i => if x i && y i then !a else a) false)
        else l.foldl (fun a i => if x i && y i then !a else a) false := by
    intro l hnd
    induction l with
    | nil => rfl
    | cons i t ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.foldl_cons, List.mem_cons]
      rw [foldl_xor_bool t (fun j => Function.update x i₀ (!x i₀) j && y j),
        foldl_xor_bool t (fun j => x j && y j), ih hnd.right]
      by_cases hi : i = i₀
      · subst hi
        have hnot : i ∉ t := hnd.left
        simp only [true_or, hnot, ↓reduceIte, Function.update_self, hy, Bool.and_true]
        cases x i <;> cases t.foldl (fun a j => if x j && y j then !a else a) false <;> rfl
      · have hne : i₀ ≠ i := Ne.symm hi
        simp only [hne, false_or, Function.update_of_ne hi]
        by_cases hmem : i₀ ∈ t
        · simp only [hmem, ↓reduceIte]
          cases x i <;> cases y i <;>
            cases t.foldl (fun a j => if x j && y j then !a else a) false <;> rfl
        · simp only [hmem, ↓reduceIte]
  simpa only [boolIP, List.mem_finRange, ↓reduceIte] using
    hrec (List.finRange r) (List.nodup_finRange r)

private theorem sum_boolChi_boolIP {r : ℕ} (d : Fin r → Bool) :
    (∑ x : Fin r → Bool, boolChi (boolIP x d)) = if d = fun _ => false then (2 ^ r : ℤ) else 0 := by
  by_cases hd : d = fun _ => false
  · subst hd
    rw [ite_eq_left rfl]
    have h0 : ∀ x : Fin r → Bool, boolIP x (fun _ => false) = false := fun x => by
      have hrec : ∀ l : List (Fin r), l.foldl (fun a i => if x i && false then !a else a) false =
          false := fun l => by
        induction l with
        | nil => rfl
        | cons _ t ih =>
          rw [List.foldl_cons, Bool.and_false]
          exact ih
      exact hrec (List.finRange r)
    calc (∑ x : Fin r → Bool, boolChi (boolIP x (fun _ => false)))
        = ∑ _x : Fin r → Bool, (1 : ℤ) := Finset.sum_congr rfl fun x _ => by rw [h0 x]; rfl
      _ = (Fintype.card (Fin r → Bool) : ℤ) := by simp
      _ = (2 ^ r : ℤ) := by simp
  · rw [ite_eq_right hd]
    have hex : ∃ i₀ : Fin r, d i₀ = true := by
      by_contra hall; push Not at hall
      apply hd; funext i; cases h' : d i <;> simp_all
    obtain ⟨i₀, hi₀⟩ := hex
    let flip (x : Fin r → Bool) : Fin r → Bool := Function.update x i₀ (!x i₀)
    have hflip_invol : Function.Involutive flip := fun x => by
      funext i; by_cases h : i = i₀ <;> simp [flip, h]
    have hneg : ∑ x : Fin r → Bool, boolChi (boolIP x d) =
        -(∑ x : Fin r → Bool, boolChi (boolIP x d)) := by
      calc ∑ x : Fin r → Bool, boolChi (boolIP x d)
          = ∑ x : Fin r → Bool, boolChi (boolIP (flip x) d) :=
            (Equiv.sum_comp (hflip_invol.toPerm flip) fun x => boolChi (boolIP x d)).symm
        _ = ∑ x : Fin r → Bool, -boolChi (boolIP x d) :=
            Finset.sum_congr rfl fun x _ => by
              rw [boolIP_update_true x d i₀ hi₀]; cases boolIP x d <;> rfl
        _ = -(∑ x : Fin r → Bool, boolChi (boolIP x d)) :=
            Finset.sum_neg_distrib (f := fun x => boolChi (boolIP x d))
    omega

private theorem sq_sum_le_card_mul_sum_sq_int {ι : Type*} (S : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ S, f i) ^ 2 ≤ (S.card : ℤ) * ∑ i ∈ S, (f i) ^ 2 := by
  have hnonneg : (0 : ℤ) ≤ ∑ i ∈ S, ∑ j ∈ S, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i ∈ S, ∑ j ∈ S, (f i - f j) ^ 2 =
      2 * ((S.card : ℤ) * (∑ i ∈ S, (f i) ^ 2) - (∑ i ∈ S, f i) ^ 2) := by
    have h1 : ∀ i ∈ S, ∑ j ∈ S, (f i - f j) ^ 2 =
        (S.card : ℤ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ S, f j) + ∑ j ∈ S, (f j) ^ 2 := fun i _ => by
      have hsq : ∀ j ∈ S, (f i - f j) ^ 2 = (f i) ^ 2 + (-(2 * f i * f j) + (f j) ^ 2) :=
        fun j _ => by ring
      rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, nsmul_eq_mul]
      have hmid : ∑ j ∈ S, -(2 * f i * f j) = -(2 * f i * ∑ j ∈ S, f j) := by
        rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
      rw [hmid]; ring
    rw [Finset.sum_congr rfl h1]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

private theorem boolIP_mono_rect_bound {r : ℕ} (P Q : Finset (Fin r → Bool))
    (f g : (Fin r → Bool) → Bool) (b : Bool)
    (hmono : ∀ x ∈ P, ∀ y ∈ Q, xor (f x) (xor (g y) (boolIP x y)) = b) :
    P.card * Q.card ≤ 2 ^ r := by
  let S : ℤ := ∑ x ∈ P, ∑ y ∈ Q, boolChi (f x) * (boolChi (g y) * boolChi (boolIP x y))
  have hS_eq : S = boolChi b * ((P.card : ℤ) * (Q.card : ℤ)) := by
    calc S = ∑ _x ∈ P, ∑ _y ∈ Q, boolChi b :=
          Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by
            rw [← boolChi_xor, ← boolChi_xor, hmono x hx y hy]
      _ = boolChi b * ((P.card : ℤ) * (Q.card : ℤ)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
  have hS_sq : S ^ 2 = ((P.card : ℤ) * (Q.card : ℤ)) ^ 2 := by
    rw [hS_eq, mul_pow, boolChi_sq, one_mul]
  have hcs : S ^ 2 ≤ (P.card : ℤ) * ∑ x ∈ P,
      (∑ y ∈ Q, boolChi (g y) * boolChi (boolIP x y)) ^ 2 := by
    have h1 := sq_sum_le_card_mul_sum_sq_int P
      (fun x => ∑ y ∈ Q, boolChi (f x) * (boolChi (g y) * boolChi (boolIP x y)))
    refine h1.trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) (Nat.cast_nonneg _))
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum, mul_pow, boolChi_sq, one_mul]
  have hsum_all : ∑ x ∈ P, (∑ y ∈ Q, boolChi (g y) * boolChi (boolIP x y)) ^ 2 ≤
      ∑ x : Fin r → Bool, (∑ y ∈ Q, boolChi (g y) * boolChi (boolIP x y)) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hparseval : ∑ x : Fin r → Bool, (∑ y ∈ Q, boolChi (g y) * boolChi (boolIP x y)) ^ 2 =
      (Q.card : ℤ) * (2 ^ r : ℤ) := by
    have hexp : ∀ x : Fin r → Bool,
        (∑ y ∈ Q, boolChi (g y) * boolChi (boolIP x y)) ^ 2 =
          ∑ y₁ ∈ Q, ∑ y₂ ∈ Q,
            boolChi (g y₁) * boolChi (g y₂) * boolChi (boolIP x (fun i => xor (y₁ i) (y₂ i))) := by
      intro x
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₂ _ => ?_
      rw [boolIP_xor_right, boolChi_xor]; ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap : ∀ y₁ ∈ Q, ∑ x : Fin r → Bool, ∑ y₂ ∈ Q,
        boolChi (g y₁) * boolChi (g y₂) * boolChi (boolIP x (fun i => xor (y₁ i) (y₂ i))) =
        ∑ y₂ ∈ Q, boolChi (g y₁) * boolChi (g y₂) *
          ∑ x : Fin r → Bool, boolChi (boolIP x (fun i => xor (y₁ i) (y₂ i))) := fun y₁ _ => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y₂ _ => (Finset.mul_sum _ _ _).symm
    rw [Finset.sum_congr rfl hswap]
    have hdiag : ∀ y₁ ∈ Q, ∑ y₂ ∈ Q, boolChi (g y₁) * boolChi (g y₂) *
        (∑ x : Fin r → Bool, boolChi (boolIP x (fun i => xor (y₁ i) (y₂ i)))) = (2 ^ r : ℤ) := by
      intro y₁ hy₁
      rw [Finset.sum_eq_single y₁]
      · have h0 : (fun i => xor (y₁ i) (y₁ i)) = fun _ => false := funext fun i => Bool.xor_self _
        rw [h0, sum_boolChi_boolIP, ite_eq_left rfl, ← sq, boolChi_sq, one_mul]
      · intro y₂ _ hne
        have hne0 : (fun i => xor (y₁ i) (y₂ i)) ≠ fun _ => false := fun h => by
          apply hne; funext i
          have hi := congrFun h i
          cases h1 : y₁ i <;> cases h2 : y₂ i <;> simp_all
        rw [sum_boolChi_boolIP, ite_eq_right hne0, mul_zero]
      · intro hnot; exact absurd hy₁ hnot
    rw [Finset.sum_congr rfl hdiag, Finset.sum_const, nsmul_eq_mul]
  have hsq_le : ((P.card : ℤ) * (Q.card : ℤ)) ^ 2 ≤
      ((P.card : ℤ) * (Q.card : ℤ)) * (2 ^ r : ℤ) := by
    calc ((P.card : ℤ) * (Q.card : ℤ)) ^ 2 = S ^ 2 := hS_sq.symm
      _ ≤ (P.card : ℤ) * ∑ x ∈ P, (∑ y ∈ Q, boolChi (g y) * boolChi (boolIP x y)) ^ 2 := hcs
      _ ≤ (P.card : ℤ) * ∑ x : Fin r → Bool, (∑ y ∈ Q, boolChi (g y) * boolChi (boolIP x y)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_all (Nat.cast_nonneg _)
      _ = ((P.card : ℤ) * (Q.card : ℤ)) * (2 ^ r : ℤ) := by rw [hparseval]; ring
  rcases Nat.eq_zero_or_pos (P.card * Q.card) with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  · have hposZ : (0 : ℤ) < (P.card : ℤ) * (Q.card : ℤ) := by exact_mod_cast hpos
    have hleZ : (P.card : ℤ) * (Q.card : ℤ) ≤ (2 ^ r : ℤ) := by
      have : ((P.card : ℤ) * (Q.card : ℤ)) * ((P.card : ℤ) * (Q.card : ℤ)) ≤
          ((P.card : ℤ) * (Q.card : ℤ)) * (2 ^ r : ℤ) := by rwa [← sq]
      exact le_of_mul_le_mul_left this hposZ
    exact_mod_cast hleZ

private def permIP {m : ℕ} (μ : Equiv.Perm (Fin (2 * m))) (y : Fin (2 * m) → Bool) : Bool :=
  (List.finRange (2 * m)).foldl (fun acc v =>
    (List.finRange (2 * m)).foldl (fun a u =>
      if u < v then
        if decide (μ u = v) && y u && y v then !a else a
      else a) acc) false

private theorem card_permIP_eq_ge {m : ℕ} (hm : 1 ≤ m) (μ : PerfMatch m) (b : Bool) :
    2 ^ (2 * m - 2) ≤ #{y : Fin (2 * m) → Bool | permIP μ.val y = b} := by
  classical
  let a₀ : Fin (2 * m) := ⟨0, by omega⟩
  let b₀ : Fin (2 * m) := μ.val a₀
  have hab_ne : a₀ ≠ b₀ := (μ.property a₀).right.symm
  have hab_lt : a₀ < b₀ := Fin.lt_def.mpr (lt_of_le_of_ne (Nat.zero_le _) (Fin.val_ne_of_ne hab_ne))
  let H : Finset (Fin (2 * m) → Bool) := univ.filter fun y => y a₀ = true
  have hH_card : H.card = 2 ^ (2 * m - 1) := by
    let eH : {y : Fin (2 * m) → Bool // y ∈ H} ≃ ({i : Fin (2 * m) // i ≠ a₀} → Bool) :=
      { toFun := fun y i => y.val i.val
        invFun := fun g => ⟨fun i => if h : i = a₀ then true else g ⟨i, h⟩,
          mem_filter.mpr ⟨mem_univ _, by simp⟩⟩
        left_inv := fun y => Subtype.ext (funext fun i => by
          by_cases h : i = a₀
          · subst h; simp [(mem_filter.mp y.property).right]
          · simp [h])
        right_inv := fun g => funext fun i => by simp [i.property] }
    rw [← Fintype.card_coe, Fintype.card_congr eH, Fintype.card_fun, Fintype.card_bool]
    have hc : Fintype.card {i : Fin (2 * m) // i ≠ a₀} = 2 * m - 1 := by
      have h1 : Fintype.card {i : Fin (2 * m) // i ≠ a₀} = #(univ.erase a₀) := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp)
      rw [h1, Finset.card_erase_of_mem (mem_univ a₀), Finset.card_univ, Fintype.card_fin]
    rw [hc]
  let flip (y : Fin (2 * m) → Bool) : Fin (2 * m) → Bool := Function.update y b₀ (!y b₀)
  have hflip_invol : Function.Involutive flip := fun y => by
    funext i; by_cases h : i = b₀ <;> simp [flip, h]
  have hflip_H : ∀ y ∈ H, flip y ∈ H := fun y hy =>
    mem_filter.mpr ⟨mem_univ _, by simp [flip, hab_ne, (mem_filter.mp hy).right]⟩
  have hflip_ip : ∀ y ∈ H, permIP μ.val (flip y) = !(permIP μ.val y) := by
    intro y hy
    have hya : y a₀ = true := (mem_filter.mp hy).right
    -- Only pair `(a₀, b₀)` toggles among all `u < v` with `μ u = v`.
    have hinner : ∀ (v : Fin (2 * m)) (l : List (Fin (2 * m))), l.Nodup →
        l.foldl (fun a u => if u < v then
          if decide (μ.val u = v) && flip y u && flip y v then !a else a else a) false =
        if v = b₀ ∧ a₀ ∈ l then
          !(l.foldl (fun a u => if u < v then
            if decide (μ.val u = v) && y u && y v then !a else a else a) false)
        else l.foldl (fun a u => if u < v then
          if decide (μ.val u = v) && y u && y v then !a else a else a) false := by
      intro v l hnd
      induction l with
      | nil => simp
      | cons u t ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.foldl_cons, List.mem_cons]
        have hfn : ∀ (y' : Fin (2 * m) → Bool),
            (fun a u' => if u' < v then
              if decide (μ.val u' = v) && y' u' && y' v then !a else a else a) =
            fun a u' => if (if u' < v then decide (μ.val u' = v) && y' u' && y' v
              else false) then !a else a := by
          intro y'; funext a u'; by_cases h : u' < v <;> simp [h]
        rw [hfn (flip y), hfn y,
          foldl_xor_bool t _ (if u < v then
            if decide (μ.val u = v) && flip y u && flip y v then !false else false else false),
          foldl_xor_bool t _ (if u < v then
            if decide (μ.val u = v) && y u && y v then !false else false else false),
          ← hfn (flip y), ← hfn y, ih hnd.right]
        by_cases hvb : v = b₀
        · subst hvb
          by_cases hua : u = a₀
          · subst hua
            have hnot : a₀ ∉ t := hnd.left
            have hmu_eq : μ.val a₀ = b₀ := rfl
            simp only [true_and, true_or, hnot, ↓reduceIte, hab_lt, hmu_eq, decide_true,
              Bool.true_and, flip, Function.update_of_ne hab_ne, Function.update_self, hya]
            generalize t.foldl (fun a u' => if u' < b₀ then
              if decide (μ.val u' = b₀) && y u' && y b₀ then !a else a else a) false = rest
            cases y b₀ <;> cases rest <;> rfl
          · have hmu_ne : μ.val u ≠ b₀ := fun heq => hua (μ.val.injective heq)
            simp only [true_and, Ne.symm hua, false_or, hmu_ne, decide_false, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte, ite_self, Bool.false_xor]
        · have huv_same : ∀ u' : Fin (2 * m), u' < v →
              (decide (μ.val u' = v) && flip y u' && flip y v) =
                (decide (μ.val u' = v) && y u' && y v) := fun u' hlt' => by
            by_cases hmu : μ.val u' = v
            · have hu'ne : u' ≠ b₀ := fun h => by
                have : v = a₀ := hmu.symm.trans (h ▸ (μ.property a₀).left)
                exact absurd (this ▸ hlt') (Nat.not_lt_zero _)
              simp [hmu, flip, Function.update_of_ne hu'ne, Function.update_of_ne hvb]
            · simp [hmu]
          simp only [hvb, false_and, ↓reduceIte]
          by_cases hlt : u < v
          · simp only [hlt, ↓reduceIte, huv_same u hlt]
          · simp only [hlt, ↓reduceIte, Bool.false_xor]
    have houter : ∀ (l : List (Fin (2 * m))), l.Nodup →
        l.foldl (fun acc v => (List.finRange (2 * m)).foldl (fun a u =>
          if u < v then if decide (μ.val u = v) && flip y u && flip y v then !a else a
          else a) acc) false =
        if b₀ ∈ l then
          !(l.foldl (fun acc v => (List.finRange (2 * m)).foldl (fun a u =>
            if u < v then if decide (μ.val u = v) && y u && y v then !a else a
            else a) acc) false)
        else
          l.foldl (fun acc v => (List.finRange (2 * m)).foldl (fun a u =>
            if u < v then if decide (μ.val u = v) && y u && y v then !a else a
            else a) acc) false := by
      intro l hnd
      have hshift : ∀ (y' : Fin (2 * m) → Bool) (l' : List (Fin (2 * m))) (init : Bool),
          l'.foldl (fun acc v => (List.finRange (2 * m)).foldl (fun a u =>
            if u < v then if decide (μ.val u = v) && y' u && y' v then !a else a
            else a) acc) init =
          xor init (l'.foldl (fun acc v => (List.finRange (2 * m)).foldl (fun a u =>
            if u < v then if decide (μ.val u = v) && y' u && y' v then !a else a
            else a) acc) false) := by
        intro y' l'
        induction l' with
        | nil => intro init; simp
        | cons v t ih' =>
          intro init
          simp only [List.foldl_cons]
          have hfn : (fun a u => if u < v then
              if decide (μ.val u = v) && y' u && y' v then !a else a else a) =
            fun a u => if (if u < v then decide (μ.val u = v) && y' u && y' v
              else false) then !a else a := by
            funext a u; by_cases h : u < v <;> simp [h]
          rw [ih', ih' (List.foldl _ false _), hfn, foldl_xor_bool _ _ init, Bool.xor_assoc]
      induction l with
      | nil => simp
      | cons v t ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.foldl_cons, List.mem_cons]
        rw [hshift (flip y) t, hshift y t, ih hnd.right,
          hinner v (List.finRange (2 * m)) (List.nodup_finRange _)]
        simp only [List.mem_finRange, and_true]
        by_cases hvb : v = b₀
        · subst hvb
          have hnot : b₀ ∉ t := hnd.left
          simp only [true_or, hnot, ↓reduceIte]
          cases (List.finRange (2 * m)).foldl (fun a u => if u < b₀ then
              if decide (μ.val u = b₀) && y u && y b₀ then !a else a else a) false <;>
            cases t.foldl (fun acc v' => (List.finRange (2 * m)).foldl (fun a u =>
              if u < v' then if decide (μ.val u = v') && y u && y v' then !a else a
              else a) acc) false <;> simp
        · have hne : b₀ ≠ v := Ne.symm hvb
          simp only [hvb, hne, false_or, ↓reduceIte]
          by_cases hmem : b₀ ∈ t
          · simp only [hmem, ↓reduceIte]
            cases (List.finRange (2 * m)).foldl (fun a u => if u < v then
                if decide (μ.val u = v) && y u && y v then !a else a else a) false <;>
              cases t.foldl (fun acc v' => (List.finRange (2 * m)).foldl (fun a u =>
                if u < v' then if decide (μ.val u = v') && y u && y v' then !a else a
                else a) acc) false <;> simp
          · simp only [hmem, ↓reduceIte]
    simpa only [permIP, List.mem_finRange, ↓reduceIte] using
      houter (List.finRange (2 * m)) (List.nodup_finRange _)
  let Hb := H.filter fun y => permIP μ.val y = b
  let Hnb := H.filter fun y => permIP μ.val y = !b
  have hbij : Hb.card = Hnb.card := by
    refine Finset.card_bij (fun y _ => flip y) (fun y hy => ?_)
      (fun y₁ _ y₂ _ h => by rw [← hflip_invol y₁, ← hflip_invol y₂, h])
      (fun y hy => ⟨flip y, ?_, hflip_invol y⟩)
    · rcases mem_filter.mp hy with ⟨hyH, hyb⟩
      exact mem_filter.mpr ⟨hflip_H y hyH, by rw [hflip_ip y hyH, hyb]⟩
    · rcases mem_filter.mp hy with ⟨hyH, hynb⟩
      exact mem_filter.mpr ⟨hflip_H y hyH, by rw [hflip_ip y hyH, hynb, Bool.not_not]⟩
  have hsum : Hb.card + Hnb.card = H.card := by
    have hdisj : Disjoint Hb Hnb := Finset.disjoint_left.mpr fun y h1 h2 => by
      have e1 := (mem_filter.mp h1).right
      have e2 := (mem_filter.mp h2).right
      rw [e1] at e2; cases b <;> cases e2
    have hunion : Hb ∪ Hnb = H := by
      ext y
      simp only [Finset.mem_union, Hb, Hnb, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hyH; cases h : permIP μ.val y <;> cases b <;> simp [hyH]
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsub : Hb ⊆ univ.filter fun y : Fin (2 * m) → Bool => permIP μ.val y = b :=
    fun y hy => mem_filter.mpr ⟨mem_univ y, (mem_filter.mp hy).right⟩
  have hpow : 2 ^ (2 * m - 1) = 2 * 2 ^ (2 * m - 2) := by
    have hsub1 : 2 * m - 1 = (2 * m - 2) + 1 := by omega
    rw [hsub1, pow_succ']
  have hle := Finset.card_le_card hsub
  omega

private def glueSplit {m r : ℕ} {U V : Finset (Fin (2 * m))} (eU : Fin r ≃ U) (eV : Fin r ≃ V)
    (z : ↥((U ∪ V)ᶜ : Finset (Fin (2 * m))) → Bool) (x y : Fin r → Bool) :
    Fin (2 * m) → Bool := fun i =>
  if hU : i ∈ U then x (eU.symm ⟨i, hU⟩)
  else if hV : i ∈ V then y (eV.symm ⟨i, hV⟩)
  else z ⟨i, Finset.mem_compl.mpr (by rw [Finset.mem_union]; push Not; exact ⟨hU, hV⟩)⟩

private theorem nodup_finRange_pairs (n : ℕ) :
    ((List.finRange n).flatMap fun v => (List.finRange n).map fun u => (u, v)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun v _ => (List.nodup_finRange _).map (fun _ _ h => (Prod.mk.inj h).left), ?_⟩
  refine (List.nodup_finRange _).imp_of_mem fun {_ _} _ _ hne p hp1 hp2 => ?_
  rcases List.mem_map.mp hp1 with ⟨_, _, rfl⟩
  rcases List.mem_map.mp hp2 with ⟨_, _, h⟩
  exact hne (Prod.mk.inj h).right.symm

private theorem permIP_glueSplit {m r : ℕ} (μ : PerfMatch m)
    {U V : Finset (Fin (2 * m))} (hUV : Disjoint U V) (eU : Fin r ≃ U) (eV : Fin r ≃ V)
    (heV : ∀ i : Fin r, (eV i).val = μ.val (eU i).val)
    (hVeq : V = U.image μ.val)
    (z : ↥((U ∪ V)ᶜ : Finset (Fin (2 * m))) → Bool) :
    ∃ (fz gz : (Fin r → Bool) → Bool),
      ∀ x y : Fin r → Bool,
        permIP μ.val (glueSplit eU eV z x y) = xor (fz x) (xor (gz y) (boolIP x y)) := by
  classical
  let fz (x : Fin r → Bool) : Bool := permIP μ.val (glueSplit eU eV z x (fun _ => false))
  let gz (y : Fin r → Bool) : Bool :=
    xor (permIP μ.val (glueSplit eU eV z (fun _ => false) y))
      (permIP μ.val (glueSplit eU eV z (fun _ => false) (fun _ => false)))
  refine ⟨fz, gz, fun x y => ?_⟩
  have heV_symm : ∀ (u : Fin (2 * m)) (hU : u ∈ U) (hV : μ.val u ∈ V),
      eV.symm ⟨μ.val u, hV⟩ = eU.symm ⟨u, hU⟩ := fun u hU hV => by
    apply eV.injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    rw [heV]
    simp [Equiv.apply_symm_apply]
  have heU_symm : ∀ (v : Fin (2 * m)) (hV : v ∈ V) (hU : μ.val v ∈ U),
      eU.symm ⟨μ.val v, hU⟩ = eV.symm ⟨v, hV⟩ := fun v hV hU => by
    have h1 := heV_symm (μ.val v) hU (by rwa [(μ.property v).left])
    simpa [(μ.property v).left] using h1.symm
  have hpair_xor : ∀ u v : Fin (2 * m), μ.val u = v →
      (glueSplit eU eV z x y u && glueSplit eU eV z x y v) =
        xor (glueSplit eU eV z x (fun _ => false) u && glueSplit eU eV z x (fun _ => false) v)
          (xor (xor (glueSplit eU eV z (fun _ => false) y u &&
                  glueSplit eU eV z (fun _ => false) y v)
                (glueSplit eU eV z (fun _ => false) (fun _ => false) u &&
                  glueSplit eU eV z (fun _ => false) (fun _ => false) v))
            (if hU : u ∈ U then x (eU.symm ⟨u, hU⟩) && y (eU.symm ⟨u, hU⟩)
             else if hV : u ∈ V then x (eV.symm ⟨u, hV⟩) && y (eV.symm ⟨u, hV⟩)
             else false)) := by
    intro u v huv
    by_cases huU : u ∈ U
    · have hvV : v ∈ V := by rw [hVeq, ← huv]; exact Finset.mem_image_of_mem μ.val huU
      have hvnotU : v ∉ U := Finset.disjoint_right.mp hUV hvV
      have heq_idx : eV.symm ⟨v, hvV⟩ = eU.symm ⟨u, huU⟩ := by
        subst huv; exact heV_symm u huU hvV
      simp only [glueSplit, huU, hvV, hvnotU, ↓reduceDIte, heq_idx, Bool.and_false,
        Bool.false_and, Bool.false_xor]
    · by_cases huV : u ∈ V
      · have hvU : v ∈ U := by
          rw [hVeq] at huV
          rcases Finset.mem_image.mp huV with ⟨u', hu'U, hequ⟩
          have : v = u' := huv.symm.trans (hequ ▸ (μ.property u').left)
          rwa [this]
        have heq_idx : eU.symm ⟨v, hvU⟩ = eV.symm ⟨u, huV⟩ := by
          subst huv; exact heU_symm u huV hvU
        simp only [glueSplit, huU, huV, hvU, ↓reduceDIte, heq_idx, Bool.and_false, Bool.false_and,
          Bool.false_xor, Bool.and_comm]
      · have hvnotU : v ∉ U := fun hvU => huV (by
          have : u = μ.val v := by rw [← huv]; exact (μ.property u).left.symm
          rw [hVeq, this]; exact Finset.mem_image_of_mem μ.val hvU)
        have hvnotV : v ∉ V := fun hvV => huU (by
          rw [hVeq] at hvV
          rcases Finset.mem_image.mp hvV with ⟨u', hu'U, heqv⟩
          have : u = u' := μ.val.injective (huv.trans heqv.symm)
          rwa [this])
        simp only [glueSplit, huU, huV, hvnotU, hvnotV, ↓reduceDIte, Bool.xor_self,
          Bool.xor_false]
  let term (y' : Fin (2 * m) → Bool) (p : Fin (2 * m) × Fin (2 * m)) : Bool :=
    if p.fst < p.snd then decide (μ.val p.fst = p.snd) && y' p.fst && y' p.snd else false
  let crossTerm (p : Fin (2 * m) × Fin (2 * m)) : Bool :=
    if p.fst < p.snd then
      decide (μ.val p.fst = p.snd) &&
        (if hU : p.fst ∈ U then x (eU.symm ⟨p.fst, hU⟩) && y (eU.symm ⟨p.fst, hU⟩)
         else if hV : p.fst ∈ V then x (eV.symm ⟨p.fst, hV⟩) && y (eV.symm ⟨p.fst, hV⟩)
         else false)
    else false
  let allPairs : List (Fin (2 * m) × Fin (2 * m)) :=
    (List.finRange (2 * m)).flatMap fun v => (List.finRange (2 * m)).map fun u => (u, v)
  have hperm_eq_flat : ∀ y', permIP μ.val y' =
      allPairs.foldl (fun a p => if term y' p then !a else a) false := by
    intro y'
    dsimp only [permIP, allPairs]
    rw [List.foldl_flatMap]
    congr 1; funext acc v
    rw [List.foldl_map]
    congr 1; funext a u
    dsimp only [term]
    by_cases h : u < v <;> simp [h]
  have hfold_xor_add : ∀ (l : List (Fin (2 * m) × Fin (2 * m)))
      (t1 t2 : Fin (2 * m) × Fin (2 * m) → Bool),
      l.foldl (fun a p => if xor (t1 p) (t2 p) then !a else a) false =
        xor (l.foldl (fun a p => if t1 p then !a else a) false)
          (l.foldl (fun a p => if t2 p then !a else a) false) := by
    intro l t1 t2
    induction l with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.foldl_cons]
      rw [foldl_xor_bool rest (fun q => xor (t1 q) (t2 q)),
        foldl_xor_bool rest t1, foldl_xor_bool rest t2, ih]
      cases t1 p <;> cases t2 p <;>
        cases rest.foldl (fun a q => if t1 q then !a else a) false <;>
        cases rest.foldl (fun a q => if t2 q then !a else a) false <;> rfl
  have hterm_eq : ∀ p : Fin (2 * m) × Fin (2 * m),
      term (glueSplit eU eV z x y) p =
        xor (term (glueSplit eU eV z x (fun _ => false)) p)
          (xor (xor (term (glueSplit eU eV z (fun _ => false) y) p)
                (term (glueSplit eU eV z (fun _ => false) (fun _ => false)) p))
            (crossTerm p)) := by
    rintro ⟨u, v⟩
    dsimp only [term, crossTerm]
    by_cases hlt : u < v
    · simp only [hlt, ↓reduceIte]
      by_cases huv : μ.val u = v
      · simp only [huv, decide_true, Bool.true_and]
        exact hpair_xor u v huv
      · simp [huv]
    · simp [hlt]
  have hcross_eq_ip : allPairs.foldl (fun a p => if crossTerm p then !a else a) false =
      boolIP x y := by
    rw [foldl_xor_eq_decide_countP allPairs crossTerm, boolIP,
      foldl_xor_eq_decide_countP (List.finRange r) (fun i => x i && y i)]
    congr 1; congr 1; congr 1
    have hnd1 : allPairs.Nodup := nodup_finRange_pairs (2 * m)
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (hnd1.filter _),
      ← List.toFinset_card_of_nodup ((List.nodup_finRange r).filter _)]
    -- Map each `i : Fin r` with `x i && y i = true` bijectively to `(min (eU i) (eV i), max ...)`.
    let pairOf (i : Fin r) : Fin (2 * m) × Fin (2 * m) :=
      if (eU i).val < (eV i).val then ((eU i).val, (eV i).val) else ((eV i).val, (eU i).val)
    refine (Finset.card_bij (fun i _ => pairOf i) (fun i hi => ?_)
      (fun i₁ _ i₂ _ heq => ?_) (fun p hp => ?_)).symm
    · have hxy := (List.mem_filter.mp (List.mem_toFinset.mp hi)).right
      rw [List.mem_toFinset, List.mem_filter]
      refine ⟨by simp [allPairs], ?_⟩
      have hne : (eU i).val ≠ (eV i).val := by rw [heV]; exact (μ.property (eU i).val).right.symm
      dsimp only [pairOf, crossTerm]
      by_cases hlt : (eU i).val < (eV i).val
      · rw [ite_eq_left hlt]; dsimp only
        simp only [hlt, ↓reduceIte, (eU i).property, ↓reduceDIte, Subtype.eta,
          Equiv.symm_apply_apply, (heV i).symm, decide_true, Bool.true_and, hxy]
      · have hgt : (eV i).val < (eU i).val := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
        have hnotU : (eV i).val ∉ U := Finset.disjoint_right.mp hUV (eV i).property
        have hmu : μ.val (eV i).val = (eU i).val := by rw [heV]; exact (μ.property _).left
        rw [ite_eq_right hlt]; dsimp only
        simp only [hgt, ↓reduceIte, hnotU, (eV i).property, ↓reduceDIte, Subtype.eta,
          Equiv.symm_apply_apply, hmu, decide_true, Bool.true_and, hxy]
    · have hinj_pair : ∀ (i₁ i₂ : Fin r), pairOf i₁ = pairOf i₂ → i₁ = i₂ := fun i₁ i₂ h => by
        dsimp only [pairOf] at h
        split_ifs at h with h1 h2 h2
        · exact eU.injective (Subtype.ext (Prod.mk.inj h).left)
        · exact absurd ((Prod.mk.inj h).left ▸ (eU i₁).property)
            (Finset.disjoint_right.mp hUV (eV i₂).property)
        · exact absurd ((Prod.mk.inj h).left.symm ▸ (eU i₂).property)
            (Finset.disjoint_right.mp hUV (eV i₁).property)
        · exact eV.injective (Subtype.ext (Prod.mk.inj h).left)
      exact hinj_pair i₁ i₂ heq
    · have hc := (List.mem_filter.mp (List.mem_toFinset.mp hp)).right
      dsimp only [crossTerm] at hc
      by_cases hlt : p.fst < p.snd
      · simp only [hlt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hc
        rcases hc with ⟨huv, hrest⟩
        by_cases hU : p.fst ∈ U
        · simp only [hU, ↓reduceDIte] at hrest
          refine ⟨eU.symm ⟨p.fst, hU⟩,
            List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange _, hrest⟩), ?_⟩
          have heV_eq : (eV (eU.symm ⟨p.fst, hU⟩)).val = p.snd := by
            rw [heV, Equiv.apply_symm_apply]; exact huv
          dsimp only [pairOf]
          rw [Equiv.apply_symm_apply, heV_eq, ite_eq_left hlt]
        · by_cases hV : p.fst ∈ V
          · simp only [hU, hV, ↓reduceDIte] at hrest
            refine ⟨eV.symm ⟨p.fst, hV⟩,
              List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange _, hrest⟩), ?_⟩
            have heU_eq : (eU (eV.symm ⟨p.fst, hV⟩)).val = p.snd := by
              have h1 := heV (eV.symm ⟨p.fst, hV⟩)
              rw [Equiv.apply_symm_apply] at h1
              have h2 := congrArg μ.val h1
              rw [(μ.property _).left, huv] at h2
              exact h2.symm
            have hnotlt : ¬ (eU (eV.symm ⟨p.fst, hV⟩)).val < (eV (eV.symm ⟨p.fst, hV⟩)).val := by
              rw [heU_eq, Equiv.apply_symm_apply]; exact not_lt.mpr hlt.le
            dsimp only [pairOf]
            rw [ite_eq_right hnotlt, heU_eq, Equiv.apply_symm_apply]
          · simp [hU, hV] at hrest
      · simp [hlt] at hc
  rw [hperm_eq_flat (glueSplit eU eV z x y)]
  dsimp only [fz, gz]
  rw [hperm_eq_flat, hperm_eq_flat, hperm_eq_flat]
  have hcongr : allPairs.foldl (fun a p => if term (glueSplit eU eV z x y) p then !a else a) false =
      allPairs.foldl (fun a p => if xor (term (glueSplit eU eV z x (fun _ => false)) p)
        (xor (xor (term (glueSplit eU eV z (fun _ => false) y) p)
              (term (glueSplit eU eV z (fun _ => false) (fun _ => false)) p))
          (crossTerm p)) then !a else a) false := by
    congr 1; funext a p; rw [hterm_eq p]
  rw [hcongr, hfold_xor_add, hfold_xor_add, hfold_xor_add, hcross_eq_ip]

private theorem balancedRectangle_card_mul_two_pow_le_of_permIP {m s r : ℕ}
    (R : BalancedRectangle (2 * m) Bool s) [DecidablePred (· ∈ R.toSet)]
    (μ : PerfMatch m) (b : Bool)
    (hcross : r ≤ #(R.left.filter fun u => μ.val u ∈ R.right))
    (hsub : R.toSet ⊆ {y | permIP μ.val y = b}) :
    #(univ.filter fun y => y ∈ R.toSet) * 2 ^ r ≤ 2 ^ (2 * m) := by
  classical
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hcross
  let V : Finset (Fin (2 * m)) := U.image μ.val
  have hU_sub_L : U ⊆ R.left := fun u hu => (mem_filter.mp (hUsub hu)).left
  have hV_sub_R : V ⊆ R.right := fun v hv => by
    rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
    exact (mem_filter.mp (hUsub hu)).right
  have hUV_disj : Disjoint U V :=
    Finset.disjoint_of_subset_left hU_sub_L (Finset.disjoint_of_subset_right hV_sub_R R.disjoint)
  have hVcard : V.card = r := by
    rw [Finset.card_image_of_injective U μ.val.injective, hUcard]
  let eU : Fin r ≃ U := (Fintype.equivFinOfCardEq (by simp [hUcard])).symm
  let eV : Fin r ≃ V :=
    { toFun := fun i => ⟨μ.val (eU i).val, Finset.mem_image_of_mem μ.val (eU i).property⟩
      invFun := fun v => eU.symm ⟨μ.val v.val, by
        rcases Finset.mem_image.mp v.property with ⟨u, hu, heq⟩
        have : μ.val v.val = u := by rw [← heq]; exact (μ.property u).left
        rwa [this]⟩
      left_inv := fun i => by
        apply eU.injective
        apply Subtype.ext
        change (eU (eU.symm ⟨μ.val (μ.val (eU i).val), _⟩)).val = (eU i).val
        rw [Equiv.apply_symm_apply]
        exact (μ.property _).left
      right_inv := fun v => by
        apply Subtype.ext
        change μ.val (eU (eU.symm ⟨μ.val v.val, _⟩)).val = v.val
        rw [Equiv.apply_symm_apply]
        exact (μ.property v.val).left }
  let Z : Finset (Fin (2 * m)) := (U ∪ V)ᶜ
  have hZcard : Z.card + r + r = 2 * m := by
    have h1 := Finset.card_compl_add_card (U ∪ V)
    rw [Finset.card_union_of_disjoint hUV_disj, hUcard, hVcard, Fintype.card_fin] at h1
    change Z.card + (r + r) = 2 * m at h1
    omega
  let splitEquiv : (Fin (2 * m) → Bool) ≃ (Z → Bool) × (Fin r → Bool) × (Fin r → Bool) :=
    { toFun := fun w => (fun k => w k.val, fun i => w (eU i).val, fun i => w (eV i).val)
      invFun := fun p => glueSplit eU eV p.fst p.snd.fst p.snd.snd
      left_inv := fun w => funext fun i => by
        dsimp only [glueSplit]
        by_cases hU : i ∈ U
        · simp [hU]
        · by_cases hV : i ∈ V
          · simp [hU, hV]
          · simp [hU, hV]
      right_inv := fun ⟨z, x, y⟩ => by
        refine Prod.ext (funext fun k => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
        · have hk := Finset.mem_compl.mp k.property
          rw [Finset.mem_union, not_or] at hk
          simp [glueSplit, hk.left, hk.right]
        · simp [glueSplit, (eU i).property]
        · have hnotU : (eV i).val ∉ U := Finset.disjoint_right.mp hUV_disj (eV i).property
          simp [glueSplit, hnotU, (eV i).property] }
  let Pz (z : Z → Bool) : Finset (Fin r → Bool) :=
    univ.filter fun x => R.predLeft (glueSplit eU eV z x (fun _ => false))
  let Qz (z : Z → Bool) : Finset (Fin r → Bool) :=
    univ.filter fun y => R.predRight (glueSplit eU eV z (fun _ => false) y)
  have hmem_slice : ∀ z x y,
      glueSplit eU eV z x y ∈ R.toSet ↔ x ∈ Pz z ∧ y ∈ Qz z := fun z x y => by
    simp only [BalancedRectangle.toSet, Set.mem_ofPred_eq, Pz, Qz, mem_filter, mem_univ, true_and]
    refine and_congr ?_ ?_
    · exact R.indepLeft _ _ fun i hiR => by
        have hiV : i ∉ V := fun h => hiR (hV_sub_R h)
        dsimp only [glueSplit]
        by_cases hU : i ∈ U
        · simp [hU]
        · simp [hU, hiV]
    · exact R.indepRight _ _ fun i hiL => by
        have hiU : i ∉ U := fun h => hiL (hU_sub_L h)
        dsimp only [glueSplit]
        simp [hiU]
  have hcard_R : #(univ.filter fun y => y ∈ R.toSet) =
      ∑ z : Z → Bool, (Pz z).card * (Qz z).card := by
    let T := univ.filter fun p : (Z → Bool) × (Fin r → Bool) × (Fin r → Bool) =>
      p.snd.fst ∈ Pz p.fst ∧ p.snd.snd ∈ Qz p.fst
    have h1 : #(univ.filter fun y => y ∈ R.toSet) = #T := by
      refine Finset.card_bij (fun w _ => splitEquiv w) (fun w hw => ?_)
        (fun w₁ _ w₂ _ h => splitEquiv.injective h)
        (fun p hp => ⟨splitEquiv.symm p, ?_, splitEquiv.apply_symm_apply p⟩)
      · have hwR : w ∈ R.toSet := (mem_filter.mp hw).right
        have hgl : glueSplit eU eV (splitEquiv w).fst (splitEquiv w).snd.fst
            (splitEquiv w).snd.snd = w := splitEquiv.symm_apply_apply w
        exact mem_filter.mpr ⟨mem_univ _, (hmem_slice _ _ _).mp (hgl.symm ▸ hwR)⟩
      · exact mem_filter.mpr ⟨mem_univ _, (hmem_slice _ _ _).mpr (mem_filter.mp hp).right⟩
    rw [h1, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Fintype.sum_prod_type]
    calc ∑ x : Fin r → Bool, ∑ y : Fin r → Bool, (if x ∈ Pz z ∧ y ∈ Qz z then 1 else 0)
        = ∑ x : Fin r → Bool, if x ∈ Pz z then (Qz z).card else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x ∈ Pz z
          · simp [hx]
          · simp [hx]
      _ = (Pz z).card * (Qz z).card := by simp
  have hslice_le : ∀ z : Z → Bool, (Pz z).card * (Qz z).card ≤ 2 ^ r := fun z => by
    obtain ⟨fz, gz, hsp⟩ := permIP_glueSplit μ hUV_disj eU eV (fun _ => rfl) rfl z
    refine boolIP_mono_rect_bound (Pz z) (Qz z) fz gz b fun x hx y hy => ?_
    rw [← hsp x y]
    exact hsub ((hmem_slice z x y).mpr ⟨hx, hy⟩)
  calc #(univ.filter fun y => y ∈ R.toSet) * 2 ^ r
      = (∑ z : Z → Bool, (Pz z).card * (Qz z).card) * 2 ^ r := by rw [hcard_R]
    _ ≤ (∑ _z : Z → Bool, 2 ^ r) * 2 ^ r :=
        Nat.mul_le_mul_right _ (Finset.sum_le_sum fun z _ => hslice_le z)
    _ = 2 ^ Z.card * 2 ^ r * 2 ^ r := by simp
    _ = 2 ^ (Z.card + r + r) := by rw [pow_add, pow_add]
    _ = 2 ^ (2 * m) := by rw [hZcard]

private theorem pow_add_one_ge_two_mul {K : ℕ} (hK : 2 ≤ K) :
    2 * (K - 1) ^ K ≤ K ^ K := by
  have haux : ∀ n a : ℕ, a ^ n + n * a ^ (n - 1) ≤ (a + 1) ^ n := by
    intro n a
    induction n with
    | zero => simp
    | succ n ih =>
      cases n with
      | zero => simp
      | succ n' =>
        have h1 : (a + 1) ^ (n' + 2) = (a + 1) * (a + 1) ^ (n' + 1) := pow_succ' (a + 1) (n' + 1)
        have h2 : (a + 1) * (a ^ (n' + 1) + (n' + 1) * a ^ n') ≤ (a + 1) * (a + 1) ^ (n' + 1) := by
          have := Nat.mul_le_mul_left (a + 1) ih
          simpa only [Nat.add_sub_cancel] using this
        have h3 : (a + 1) * (a ^ (n' + 1) + (n' + 1) * a ^ n') =
            a ^ (n' + 2) + (n' + 2) * a ^ (n' + 1) + (n' + 1) * a ^ n' := by
          rw [pow_succ' a (n' + 1), pow_succ' a n']; ring
        have h4 : a ^ (n' + 2) + (n' + 2) * a ^ (n' + 1) ≤ (a + 1) ^ (n' + 2) := by
          rw [h1]
          have h2' := h2
          rw [h3] at h2'
          omega
        simpa only [Nat.add_sub_cancel] using h4
  have h := haux K (K - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ K)] at h
  have hpow : (K - 1) * (K - 1) ^ (K - 1) = (K - 1) ^ K := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ K)]
  have hle : (K - 1) * (K - 1) ^ (K - 1) ≤ K * (K - 1) ^ (K - 1) :=
    Nat.mul_le_mul_right _ (Nat.sub_le K 1)
  omega

private theorem two_pow_mul_sub_pow_le {m s K g T : ℕ} (hK : 2 ≤ K)
    (hKs : 8 * m ≤ K * s) (hgK : g * K ≤ T) :
    2 ^ g * (8 * m - s) ^ T ≤ (8 * m) ^ T := by
  have hstep : 2 * (8 * m - s) ^ K ≤ (8 * m) ^ K := by
    have hlin : K * (8 * m - s) ≤ (K - 1) * (8 * m) := by
      by_cases hs : s ≤ 8 * m
      · have h1 : K * (8 * m - s) + K * s = K * (8 * m) := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hs]
        have h2 : (K - 1) * (8 * m) + 8 * m = K * (8 * m) := by
          rw [show (K - 1) * (8 * m) + 8 * m = (K - 1 + 1) * (8 * m) by ring,
            Nat.sub_add_cancel (by omega : 1 ≤ K)]
        omega
      · rw [Nat.sub_eq_zero_of_le (by omega), mul_zero]; exact Nat.zero_le _
    have hpow := Nat.pow_le_pow_left hlin K
    rw [Nat.mul_pow, Nat.mul_pow] at hpow
    have h2K : 2 * (K ^ K * (8 * m - s) ^ K) ≤ K ^ K * (8 * m) ^ K := by
      calc 2 * (K ^ K * (8 * m - s) ^ K)
          ≤ 2 * ((K - 1) ^ K * (8 * m) ^ K) := Nat.mul_le_mul_left 2 hpow
        _ = (2 * (K - 1) ^ K) * (8 * m) ^ K := by ring
        _ ≤ K ^ K * (8 * m) ^ K := Nat.mul_le_mul_right _ (pow_add_one_ge_two_mul hK)
    have hKpos : 0 < K ^ K := Nat.pow_pos (by omega)
    exact Nat.le_of_mul_le_mul_left (by linarith) hKpos
  have hpowg : 2 ^ g * (8 * m - s) ^ (g * K) ≤ (8 * m) ^ (g * K) := by
    calc 2 ^ g * (8 * m - s) ^ (g * K)
        = (2 * (8 * m - s) ^ K) ^ g := by rw [Nat.mul_pow, ← pow_mul, mul_comm K g]
      _ ≤ ((8 * m) ^ K) ^ g := Nat.pow_le_pow_left hstep g
      _ = (8 * m) ^ (g * K) := by rw [← pow_mul, mul_comm K g]
  calc 2 ^ g * (8 * m - s) ^ T
      = (2 ^ g * (8 * m - s) ^ (g * K)) * (8 * m - s) ^ (T - g * K) := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hgK]
    _ ≤ (8 * m) ^ (g * K) * (8 * m) ^ (T - g * K) :=
        Nat.mul_le_mul hpowg (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
    _ = (8 * m) ^ T := by rw [← pow_add, Nat.add_sub_of_le hgK]

private theorem sq_le_two_mul_two_pow (k : ℕ) : k ^ 2 ≤ 2 * 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases le_or_gt k 2 with hk | hk
    · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> decide
    · have h1 : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
      calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := h1
        _ ≤ 2 * (2 * 2 ^ k) := Nat.mul_le_mul_left 2 ih
        _ = 2 * 2 ^ (k + 1) := by rw [pow_succ']

private theorem matchingIP_of_perfMatch {m : ℕ} (μ : PerfMatch m) (y : Fin (2 * m) → Bool) :
    let xL : Fin (m * (2 * m - 1)) → Bool := fun e =>
      decide (∃ (u : Fin (2 * m)), matchingEdgeIdx u (μ.val u) (μ.property u).right.symm = e)
    matchingIP m (Sum.elim xL y) = permIP μ.val y := by
  classical
  intro xL
  have hxL_edge : ∀ (u v : Fin (2 * m)) (hne : u ≠ v),
      xL (matchingEdgeIdx u v hne) = decide (μ.val u = v) := by
    intro u v hne
    dsimp only [xL]
    rw [decide_eq_decide]
    constructor
    · rintro ⟨w, hw⟩
      rcases (matchingEdgeIdx_eq_iff (μ.property w).right.symm hne).mp hw with ⟨rfl, rfl⟩ | ⟨h1, h2⟩
      · rfl
      · rw [← h2, ← h1]; exact (μ.property w).left
    · intro huv
      exact ⟨u, by subst huv; rfl⟩
  have honeReg : ((List.finRange (2 * m)).all fun u =>
      (((List.finRange (2 * m)).filter fun v =>
        if h : u ≠ v then Sum.elim xL y (Sum.inl (matchingEdgeIdx u v h)) else false).length) ==
          1) = true := by
    rw [List.all_eq_true]
    intro u _
    rw [beq_iff_eq]
    have hfilt : (List.finRange (2 * m)).filter (fun v =>
        if h : u ≠ v then Sum.elim xL y (Sum.inl (matchingEdgeIdx u v h)) else false) =
          [μ.val u] := by
      have hfn : (fun v =>
          if h : u ≠ v then Sum.elim xL y (Sum.inl (matchingEdgeIdx u v h)) else false) =
          fun v => decide (v = μ.val u) := funext fun v => by
        by_cases h : u ≠ v
        · rw [dite_eq_left h, Sum.elim_inl, hxL_edge u v h, decide_eq_decide, eq_comm]
        · rw [dite_eq_right h]; push Not at h; subst h; simp [Ne.symm (μ.property u).right]
      rw [hfn, filter_finRange_eq_singleton]
    rw [hfilt]; rfl
  dsimp only [matchingIP, permIP]
  rw [honeReg, Bool.true_and]
  congr 1; funext acc v
  congr 1; funext a u
  by_cases h : u < v
  · rw [dite_eq_left h, ite_eq_left h]
    simp only [Sum.elim_inl, Sum.elim_inr, hxL_edge u v (Fin.ne_of_lt h)]
  · rw [dite_eq_right h, ite_eq_right h]

private theorem two_pow_sub_one_le_feet_of_permIP_cover {κ : Type*} {m V s r q : ℕ}
    (hm1 : 1 ≤ m) (hq1 : 1 ≤ q) (hqr : q + 1 ≤ r) (b : Bool)
    (f : (κ ⊕ Fin (2 * m) → Bool) → Bool)
    (P : NBP (κ ⊕ Fin (2 * m)) Bool V) (hcomp : ∀ w, P.Accepts w ↔ f w = b)
    (feet : List (Finset (Fin (2 * m)) × Finset (Fin (2 * m))))
    (μP : PerfMatch m) (xL : κ → Bool) (hxL : ∀ y, f (Sum.elim xL y) = permIP μP.val y)
    (hcross : ∀ idx (h : idx < feet.length),
      r ≤ #((feet[idx]).fst.filter fun u => μP.val u ∈ (feet[idx]).snd))
    (cover : List (BalancedRectangle (2 * m) Bool s))
    (hcov_len : cover.length = feet.length)
    (hcov_feet : ∀ idx (h : idx < cover.length) (h' : idx < feet.length),
      (cover[idx]).left = (feet[idx]).fst ∧ (cover[idx]).right = (feet[idx]).snd)
    (hcov_sub : ∀ R ∈ cover, R.toSet ⊆ {xR | P.Accepts (Sum.elim xL xR)})
    (hcov_all : ∀ xR, P.Accepts (Sum.elim xL xR) → ∃ R ∈ cover, xR ∈ R.toSet) :
    2 ^ (q - 1) ≤ feet.length := by
  classical
  have hcard_target : 2 ^ (2 * m - 2) ≤ #{y : Fin (2 * m) → Bool | permIP μP.val y = b} :=
    card_permIP_eq_ge hm1 μP b
  have hcov_card : #{y : Fin (2 * m) → Bool | permIP μP.val y = b} ≤
      ∑ idx : Fin cover.length,
        #(univ.filter fun y => y ∈ (cover[idx.val]'idx.isLt).toSet) := by
    have hsub_u : (univ.filter fun y : Fin (2 * m) → Bool => permIP μP.val y = b) ⊆
        univ.biUnion fun idx : Fin cover.length =>
          univ.filter fun y => y ∈ (cover[idx.val]'idx.isLt).toSet := by
      intro y hy
      have hy_ip : f (Sum.elim xL y) = b := by
        rw [hxL y]; exact (mem_filter.mp hy).right
      obtain ⟨R, hRmem, hyR⟩ := hcov_all y ((hcomp _).mpr hy_ip)
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hRmem
      exact Finset.mem_biUnion.mpr ⟨⟨idx, hidx⟩, mem_univ _, mem_filter.mpr ⟨mem_univ _, hyR⟩⟩
    exact (Finset.card_le_card hsub_u).trans Finset.card_biUnion_le
  have hrect_le : ∀ idx : Fin cover.length,
      #(univ.filter fun y => y ∈ (cover[idx.val]'idx.isLt).toSet) * 2 ^ r ≤ 2 ^ (2 * m) := by
    intro idx
    have hidx' : idx.val < feet.length := hcov_len ▸ idx.isLt
    obtain ⟨hL, hR⟩ := hcov_feet idx.val idx.isLt hidx'
    have hcr : r ≤ #((cover[idx.val]'idx.isLt).left.filter fun u =>
        μP.val u ∈ (cover[idx.val]'idx.isLt).right) := by
      rw [hL, hR]; exact hcross idx.val hidx'
    have hsub_R : (cover[idx.val]'idx.isLt).toSet ⊆ {y | permIP μP.val y = b} := fun y hy => by
      have hacc := hcov_sub _ (List.getElem_mem idx.isLt) hy
      change permIP μP.val y = b
      rw [← hxL y]
      exact (hcomp _).mp hacc
    exact balancedRectangle_card_mul_two_pow_le_of_permIP _ μP b hcr hsub_R
  have hmul_le : 2 ^ (2 * m - 2) * 2 ^ r ≤ feet.length * 2 ^ (2 * m) := by
    calc 2 ^ (2 * m - 2) * 2 ^ r
        ≤ #{y : Fin (2 * m) → Bool | permIP μP.val y = b} * 2 ^ r :=
          Nat.mul_le_mul_right _ hcard_target
      _ ≤ (∑ idx : Fin cover.length,
            #(univ.filter fun y => y ∈ (cover[idx.val]'idx.isLt).toSet)) * 2 ^ r :=
          Nat.mul_le_mul_right _ hcov_card
      _ = ∑ idx : Fin cover.length,
            #(univ.filter fun y => y ∈ (cover[idx.val]'idx.isLt).toSet) * 2 ^ r :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ _idx : Fin cover.length, 2 ^ (2 * m) :=
          Finset.sum_le_sum fun idx _ => hrect_le idx
      _ = cover.length * 2 ^ (2 * m) := by simp
      _ = feet.length * 2 ^ (2 * m) := by rw [hcov_len]
  have h4 : 2 ^ (2 * m) = 2 ^ (2 * m - 2) * 4 := by
    have : 2 * m = (2 * m - 2) + 2 := by omega
    rw [this, pow_add]; rfl
  rw [h4, ← mul_assoc, mul_comm feet.length, mul_assoc] at hmul_le
  have h2r : 2 ^ r ≤ 4 * feet.length := by
    have := Nat.le_of_mul_le_mul_left hmul_le (Nat.pow_pos two_pos)
    linarith
  have h1 : 4 * 2 ^ (q - 1) ≤ 4 * feet.length := by
    calc 4 * 2 ^ (q - 1) = 2 ^ (q + 1) := by
          have : q + 1 = (q - 1) + 2 := by omega
          rw [this, pow_add]; ring
      _ ≤ 2 ^ r := Nat.pow_le_pow_right two_pos hqr
      _ ≤ 4 * feet.length := h2r
  omega

private theorem feet_mul_sub_pow_lt {L g M s T : ℕ} (hsm : s < 8 * M)
    (hL : L < 2 ^ (g / 2)) (h2g : 2 ^ g * (8 * M - s) ^ T ≤ (8 * M) ^ T) :
    L * 2 ^ (g / 2 + 1 - 1) * (8 * M - s) ^ T < (8 * M) ^ T := by
  have hsub1 : g / 2 + 1 - 1 = g / 2 := Nat.add_sub_cancel _ 1
  have hpos : 0 < (8 * M - s) ^ T := Nat.pow_pos (by omega)
  calc L * 2 ^ (g / 2 + 1 - 1) * (8 * M - s) ^ T
      < 2 ^ (g / 2) * 2 ^ (g / 2) * (8 * M - s) ^ T := by
        rw [hsub1]
        exact Nat.mul_lt_mul_of_pos_right
          (Nat.mul_lt_mul_of_pos_right hL (Nat.pow_pos two_pos)) hpos
    _ = 2 ^ (g / 2 + g / 2) * (8 * M - s) ^ T := by rw [← pow_add]
    _ ≤ 2 ^ g * (8 * M - s) ^ T :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (by omega))
    _ ≤ (8 * M) ^ T := h2g

private theorem div_sixteen_mul_two_pow (m k : ℕ) :
    2 * m / (16 * 2 ^ k) = m / (8 * 2 ^ k) := by
  rw [show 16 * 2 ^ k = 2 * (8 * 2 ^ k) by ring]
  exact Nat.mul_div_mul_left m (8 * 2 ^ k) two_pos

private theorem readK_two_pow_setup {m k c : ℕ} (hk : 1 ≤ k) (hc : 8 ≤ c)
    (hm : 8 * c * 4 ^ k ≤ m) :
    2 ≤ 2 ^ k ∧ 4 ^ k = 2 ^ k * 2 ^ k ∧ 64 * k ^ 2 * 2 ^ k ≤ 2 * m ∧
      c * 2 ^ k ≤ 2 * m / (16 * 2 ^ k) := by
  have h2k : 2 ≤ 2 ^ k := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk; simpa using this
  have h4k : 4 ^ k = 2 ^ k * 2 ^ k := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, Nat.mul_pow]
  have h2m : 64 * k ^ 2 * 2 ^ k ≤ 2 * m := by
    have hsq := sq_le_two_mul_two_pow k
    calc 64 * k ^ 2 * 2 ^ k ≤ 64 * (2 * 2 ^ k) * 2 ^ k := by gcongr
      _ = 128 * 4 ^ k := by rw [h4k]; ring
      _ ≤ 2 * (8 * c * 4 ^ k) := by
          rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_right (4 ^ k) (by omega)
      _ ≤ 2 * m := Nat.mul_le_mul_left 2 hm
  have hs : c * 2 ^ k ≤ 2 * m / (16 * 2 ^ k) := by
    rw [div_sixteen_mul_two_pow]
    refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
    calc c * 2 ^ k * (8 * 2 ^ k) = 8 * c * 4 ^ k := by rw [h4k]; ring
      _ ≤ m := hm
  exact ⟨h2k, h4k, h2m, hs⟩

private theorem readK_matching_params {K T q : ℕ} (hK2 : 2 ≤ K) (hq : 1 ≤ q)
    (hTK : 2 * K * q ≤ T) :
    q ≤ (T / K) / 2 ∧ (T / K) / 2 + 1 ≤ T := by
  have hgq : 2 * q ≤ T / K := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
  have hg_le : T / K ≤ T / 2 := Nat.div_le_div_left hK2 two_pos
  have hT_ge : 2 ≤ T := by nlinarith
  exact ⟨by omega, by omega⟩

/-- **All-`k` exponential separation between linear-size deterministic semantic read-`2` and
syntactic read-`k` `NBP ∪ coNBP`** (after Borodin, Razborov, and Smolensky 1993; Jukna 1995;
Savický and Žák 2000): for every `k ≥ 1`, every `m ≥ 2176 * 4 ^ k`, and both output
polarities `b : Bool`, every syntactic read-`k` `NBP` recognizing `{w | matchingIP m w = b}`
satisfies `2 ^ (m / (2176 * 4 ^ k) - 1) ≤ (P.wireCount + 1) ^ (4 * k ^ 2)`. -/
theorem matchingIP_readK_nbp_coNbp_lower_bound {m V k : ℕ} (hk : 1 ≤ k)
    (hm : 2176 * 4 ^ k ≤ m) (b : Bool)
    (P : NBP (Fin (m * (2 * m - 1)) ⊕ Fin (2 * m)) Bool V) (hread : P.IsReadK k)
    (hcomp : ∀ w, P.Accepts w ↔ matchingIP m w = b) :
    2 ^ (m / (2176 * 4 ^ k) - 1) ≤ (P.wireCount + 1) ^ (4 * k ^ 2) := by
  classical
  obtain ⟨h2k_pos, h4k_eq, h2m_ge, hs_ge⟩ :=
    readK_two_pow_setup (c := 272) hk (by decide) hm
  obtain ⟨feet, hfeet_len, hfeet_spec, hcover⟩ :=
    NBP.exists_right_balancedRectangle_cover_of_isReadK_two_pow P hk
      (fun l hl i => by convert hread l hl (Sum.inr i)) h2m_ge
  set s := (2 * m) / (16 * 2 ^ k)
  have hs_eq : s = m / (8 * 2 ^ k) := div_sixteen_mul_two_pow m k
  have hs1 : 1 ≤ s := by omega
  have hsm : s ≤ m := by rw [hs_eq]; exact Nat.div_le_self m _
  set T := (s + 1) / 2
  set K := 68 * 2 ^ k
  set g := T / K
  have hK2 : 2 ≤ K := by omega
  have hKs : 8 * m ≤ K * s := by
    have hlt : m < 8 * 2 ^ k * (s + 1) := by rw [hs_eq]; exact Nat.lt_mul_div_succ m (by positivity)
    have h1 : 8 * m < 64 * 2 ^ k * (s + 1) := by
      have : 8 * (8 * 2 ^ k * (s + 1)) = 64 * 2 ^ k * (s + 1) := by ring
      omega
    have h2 : 64 * 2 ^ k * (s + 1) ≤ 68 * 2 ^ k * s := by
      have : 64 * 2 ^ k ≤ 4 * 2 ^ k * s := by
        calc 64 * 2 ^ k = 4 * 2 ^ k * 16 := by ring
          _ ≤ 4 * 2 ^ k * s := Nat.mul_le_mul_left _ (by omega)
      linarith
    dsimp only [K]; omega
  have h2g : 2 ^ g * (8 * m - s) ^ T ≤ (8 * m) ^ T :=
    two_pow_mul_sub_pow_le hK2 hKs (Nat.div_mul_le_self T K)
  set q := m / (2176 * 4 ^ k)
  have hq_ge1 : 1 ≤ q := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hm)
  have hTq : 2 * K * q ≤ T := by
    have hmq : 2176 * 4 ^ k * q ≤ m := Nat.mul_div_le m _
    have hsq : 272 * 2 ^ k * q ≤ s := by
      rw [hs_eq]
      refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
      calc 272 * 2 ^ k * q * (8 * 2 ^ k) = 2176 * 4 ^ k * q := by rw [h4k_eq]; ring
        _ ≤ m := hmq
    have h2K : 2 * (2 * K * q) = 272 * 2 ^ k * q := by dsimp only [K]; ring
    dsimp only [T]; omega
  obtain ⟨hq_le_g2, hrs⟩ := readK_matching_params hK2 hq_ge1 hTq
  by_cases hbig : 2 ^ (g / 2) ≤ feet.length
  · calc 2 ^ (q - 1) ≤ 2 ^ (g / 2) := Nat.pow_le_pow_right two_pos (by omega)
      _ ≤ feet.length := hbig
      _ ≤ (P.wireCount + 1) ^ (4 * k ^ 2) := hfeet_len
  · push Not at hbig
    set r := g / 2 + 1
    have hlen : feet.length * 2 ^ (r - 1) * (8 * m - s) ^ T < (8 * m) ^ T :=
      feet_mul_sub_pow_lt (by omega) hbig h2g
    obtain ⟨μ, hμ_prop, hμ_cross⟩ :=
      exists_perfectMatching_crossEdges_ge hs1 hsm (Nat.succ_pos _) hrs feet hfeet_spec hlen
    let μP : PerfMatch m := ⟨μ, hμ_prop⟩
    let xL : Fin (m * (2 * m - 1)) → Bool := fun e =>
      decide (∃ (u : Fin (2 * m)), matchingEdgeIdx u (μ u) (hμ_prop u).right.symm = e)
    obtain ⟨cover, hcov_len, hcov_feet, hcov_sub, hcov_all⟩ := hcover xL
    have hm1 : 1 ≤ m := by
      have : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by decide)
      omega
    exact (two_pow_sub_one_le_feet_of_permIP_cover hm1 hq_ge1 (by omega) b (matchingIP m) P hcomp
      feet μP xL (matchingIP_of_perfMatch μP) (fun idx hidx => hμ_cross _ (List.getElem_mem hidx))
      cover hcov_len hcov_feet hcov_sub hcov_all).trans hfeet_len

/-- Fixed-family logarithmic form of `matchingIP_readK_nbp_coNbp_lower_bound`, remaining
superpolynomial for every growing `k ≤ (1 / 2 - ε) * log₂ m`. -/
theorem matchingIP_readK_nbp_coNbp_log_lower_bound {m V k S : ℕ} (hk : 1 ≤ k) (b : Bool)
    (P : NBP (Fin (m * (2 * m - 1)) ⊕ Fin (2 * m)) Bool V) (hread : P.IsReadK k)
    (hS : P.wireCount + 1 ≤ 2 ^ S)
    (hcomp : ∀ w, P.Accepts w ↔ matchingIP m w = b) :
    Nat.log 2 (m / (S + 1)) ≤ 2 * k + 2 * Nat.log 2 k + 15 := by
  by_contra hgt
  push Not at hgt
  set ℓ := Nat.log 2 k
  have hge16 : 2 * k + 2 * ℓ + 16 ≤ Nat.log 2 (m / (S + 1)) := hgt
  have hdiv_ne : m / (S + 1) ≠ 0 := by
    intro h0; rw [h0, Nat.log_zero_right] at hge16; omega
  have hpow_le_div : 2 ^ (2 * k + 2 * ℓ + 16) ≤ m / (S + 1) :=
    (Nat.pow_le_pow_right two_pos hge16).trans (Nat.pow_log_le_self 2 hdiv_ne)
  have hmul_le_m : (S + 1) * 2 ^ (2 * k + 2 * ℓ + 16) ≤ m := by
    have := (Nat.le_div_iff_mul_le (Nat.succ_pos S)).mp hpow_le_div
    linarith
  have hk_lt : k < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self one_lt_two k
  have hk_sq : k ^ 2 ≤ 2 ^ (2 * ℓ + 2) := by
    calc k ^ 2 ≤ (2 ^ (ℓ + 1)) ^ 2 := Nat.pow_le_pow_left hk_lt.le 2
      _ = 2 ^ (2 * ℓ + 2) := by rw [← pow_mul]; congr 1; ring
  have h4k : 4 ^ k = 2 ^ (2 * k) := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
  have hbig_pow : 16384 * k ^ 2 * 4 ^ k ≤ 2 ^ (2 * k + 2 * ℓ + 16) := by
    calc 16384 * k ^ 2 * 4 ^ k
        = 2 ^ 14 * k ^ 2 * 2 ^ (2 * k) := by rw [h4k]; rfl
      _ ≤ 2 ^ 14 * 2 ^ (2 * ℓ + 2) * 2 ^ (2 * k) := by gcongr
      _ = 2 ^ (2 * k + 2 * ℓ + 16) := by rw [← pow_add, ← pow_add]; congr 1; ring
  have hm_ge_big : (S + 1) * (16384 * k ^ 2 * 4 ^ k) ≤ m :=
    (Nat.mul_le_mul_left (S + 1) hbig_pow).trans hmul_le_m
  have hm_ge : 2176 * 4 ^ k ≤ m := by
    have hk2 : 1 ≤ k ^ 2 := by nlinarith
    have h1 : 2176 * 4 ^ k ≤ 16384 * k ^ 2 * 4 ^ k := by
      have : 2176 ≤ 16384 * k ^ 2 := by nlinarith
      exact Nat.mul_le_mul_right _ this
    calc 2176 * 4 ^ k ≤ 1 * (16384 * k ^ 2 * 4 ^ k) := by simpa using h1
      _ ≤ (S + 1) * (16384 * k ^ 2 * 4 ^ k) := Nat.mul_le_mul_right _ (Nat.succ_pos S)
      _ ≤ m := hm_ge_big
  have hlb := matchingIP_readK_nbp_coNbp_lower_bound hk hm_ge b P hread hcomp
  have hpow_ub : 2 ^ (m / (2176 * 4 ^ k) - 1) ≤ 2 ^ (4 * k ^ 2 * S) := by
    calc 2 ^ (m / (2176 * 4 ^ k) - 1)
        ≤ (P.wireCount + 1) ^ (4 * k ^ 2) := hlb
      _ ≤ (2 ^ S) ^ (4 * k ^ 2) := Nat.pow_le_pow_left hS _
      _ = 2 ^ (4 * k ^ 2 * S) := by rw [← pow_mul, mul_comm]
  have hexp_le : m / (2176 * 4 ^ k) - 1 ≤ 4 * k ^ 2 * S :=
    (Nat.pow_le_pow_iff_right one_lt_two).mp hpow_ub
  have hdiv_le : m / (2176 * 4 ^ k) ≤ 4 * k ^ 2 * S + 1 := by omega
  have hm_lt : m < (4 * k ^ 2 * S + 2) * (2176 * 4 ^ k) := by
    have h1 := Nat.lt_mul_div_succ m (by positivity : 0 < 2176 * 4 ^ k)
    have h2 : 2176 * 4 ^ k * (m / (2176 * 4 ^ k) + 1) ≤
        2176 * 4 ^ k * (4 * k ^ 2 * S + 2) := Nat.mul_le_mul_left _ (by omega)
    linarith
  have hk2 : 1 ≤ k ^ 2 := by nlinarith
  have hcontra : (4 * k ^ 2 * S + 2) * (2176 * 4 ^ k) ≤ (S + 1) * (16384 * k ^ 2 * 4 ^ k) := by
    have h4k_pos : 0 < 4 ^ k := by positivity
    have hcoef : (4 * k ^ 2 * S + 2) * 2176 ≤ (S + 1) * (16384 * k ^ 2) := by nlinarith
    calc (4 * k ^ 2 * S + 2) * (2176 * 4 ^ k)
        = ((4 * k ^ 2 * S + 2) * 2176) * 4 ^ k := by ring
      _ ≤ ((S + 1) * (16384 * k ^ 2)) * 4 ^ k := Nat.mul_le_mul_right _ hcoef
      _ = (S + 1) * (16384 * k ^ 2 * 4 ^ k) := by ring
  omega

/-! ### Part 3D: `hamPathIP` — semantic read-once `NBP` vs. all-`k` syntactic `NBP ∪ coNBP` -/

/-- **Hamiltonian-path inner product (`hamPathIP m`)** on `(2 * m) × (2 * m)` directed edge bits
and `2 * m` vertex payload bits: evaluates to `true` iff rows `0 .. 2m - 2` each have a unique `1`
tracing a Hamiltonian path `0 = v₀ → v₁ → ⋯ → v_{2m-1} = 2m - 1`, row `2m - 1` is all-`0`, and
`⨁_{t < m} (y(v_{2t}) && y(v_{2t+1})) = true`. -/
@[expose]
def hamPathIP (m : ℕ) (w : Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m) → Bool) : Bool :=
  if hm : m = 0 then false
  else
    let n := 2 * m
    let cell (u v : Fin n) : Fin (n * n) :=
      ⟨u.val * n + v.val,
        lt_of_lt_of_le (Nat.add_lt_add_left v.isLt (u.val * n))
          ((Nat.succ_mul u.val n).symm ▸ Nat.mul_le_mul_right n (Nat.succ_le_of_lt u.isLt))⟩
    let lastNode : Fin n := ⟨n - 1, by omega⟩
    let rowUnique (u : Fin n) : Option (Fin n) :=
      match (List.finRange n).filter (fun v => w (Sum.inl (cell u v))) with
      | [v] => some v
      | _ => none
    let zeroLast := (List.finRange n).all fun v => !w (Sum.inl (cell lastNode v))
    let init : Option (Fin n × Bool × Bool) := some (⟨0, by omega⟩, false, false)
    let fin := (List.range (n - 1)).foldl (fun st step =>
      match st with
      | none => none
      | some (cur, acc, prev) =>
        let yc := w (Sum.inr cur)
        let acc' := if step % 2 == 1 && prev && yc then !acc else acc
        let prev' := if step % 2 == 0 then yc else prev
        match rowUnique cur with
        | none => none
        | some nxt =>
          if step + 1 < n - 1 then
            if nxt.val == n - 1 then none else some (nxt, acc', prev')
          else
            if nxt.val == n - 1 then some (nxt, acc', prev') else none) init
    match fin with
    | none => false
    | some (last, acc, prev) =>
      zeroLast && (if prev && w (Sum.inr last) then !acc else acc)

private inductive HamNode (m : ℕ) : Type
  | sink (b : Bool)
  | scanLast (v : Fin (2 * m)) (acc : Bool)
  | readYLast (acc prev : Bool)
  | readY (step : Fin (2 * m - 1)) (cur : Fin (2 * m - 1)) (acc prev : Bool)
  | scanRow (step : Fin (2 * m - 1)) (cur : Fin (2 * m - 1))
      (vf : Σ v : Fin (2 * m), Option (Fin v.val)) (acc prev : Bool)

private def hamNodeEquiv (m : ℕ) :
    HamNode m ≃
      Bool ⊕
      (Fin (2 * m) × Bool) ⊕
      (Bool × Bool) ⊕
      (Fin (2 * m - 1) × Fin (2 * m - 1) × Bool × Bool) ⊕
      (Fin (2 * m - 1) × Fin (2 * m - 1) ×
        (Σ v : Fin (2 * m), Option (Fin v.val)) × Bool × Bool) where
  toFun
    | .sink b => .inl b
    | .scanLast v acc => .inr (.inl (v, acc))
    | .readYLast acc prev => .inr (.inr (.inl (acc, prev)))
    | .readY st cur acc prev => .inr (.inr (.inr (.inl (st, cur, acc, prev))))
    | .scanRow st cur vf acc prev => .inr (.inr (.inr (.inr (st, cur, vf, acc, prev))))
  invFun
    | .inl b => .sink b
    | .inr (.inl (v, acc)) => .scanLast v acc
    | .inr (.inr (.inl (acc, prev))) => .readYLast acc prev
    | .inr (.inr (.inr (.inl (st, cur, acc, prev)))) => .readY st cur acc prev
    | .inr (.inr (.inr (.inr (st, cur, vf, acc, prev)))) => .scanRow st cur vf acc prev
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> rfl

private theorem sum_fin_succ (n : ℕ) :
    2 * ∑ v : Fin n, (v.val + 1) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

private def hamRank {m : ℕ} : HamNode m → ℕ
  | .sink _ => 0
  | .scanLast v _ => 2 * m - v.val
  | .readYLast _ _ => 2 * m + 1
  | .scanRow st _ vf _ _ =>
    (2 * m + 2) + (2 * m - 2 - st.val) * (2 * m + 1) + (2 * m - 1 - vf.fst.val)
  | .readY st _ _ _ =>
    (2 * m + 2) + (2 * m - 2 - st.val) * (2 * m + 1) + 2 * m

private def hamStepFn {m : ℕ} (hm : 1 ≤ m) :
    HamNode m →
      BranchingProgram.Step (Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m)) Bool (HamNode m)
  | .sink b => .sink b
  | .scanLast v acc =>
    .branch (Sum.inl (pmCell (2 * m) ⟨2 * m - 1, by omega⟩ v)) fun b =>
      if b then .sink false
      else if hv : v.val + 1 < 2 * m then .scanLast ⟨v.val + 1, hv⟩ acc
      else .sink acc
  | .readYLast acc prev =>
    .branch (Sum.inr ⟨2 * m - 1, by omega⟩) fun yl =>
      .scanLast ⟨0, by omega⟩ (if prev && yl then !acc else acc)
  | .readY st cur acc prev =>
    .branch (Sum.inr ⟨cur.val, by have := cur.isLt; omega⟩) fun yc =>
      let acc' := if st.val % 2 == 1 && prev && yc then !acc else acc
      let prev' := if st.val % 2 == 0 then yc else prev
      .scanRow st cur ⟨⟨0, by omega⟩, none⟩ acc' prev'
  | .scanRow st cur ⟨v, found⟩ acc prev =>
    .branch (Sum.inl (pmCell (2 * m) ⟨cur.val, by have := cur.isLt; omega⟩ v)) fun b =>
      if b && found.isSome then .sink false
      else
        let found' : Option (Fin (v.val + 1)) :=
          if b then some ⟨v.val, Nat.lt_succ_self v.val⟩
          else found.map Fin.castSucc
        if hv : v.val + 1 < 2 * m then
          .scanRow st cur ⟨⟨v.val + 1, hv⟩, found'⟩ acc prev
        else
          match found' with
          | none => .sink false
          | some nxt =>
            if hst : st.val + 1 < 2 * m - 1 then
              if hnxt : nxt.val < 2 * m - 1 then
                .readY ⟨st.val + 1, hst⟩ ⟨nxt.val, hnxt⟩ acc prev
              else .sink false
            else if nxt.val == 2 * m - 1 then .readYLast acc prev
            else .sink false

private def hamGraph {m : ℕ} (hm : 1 ≤ m) :
    BranchingProgram.Graph (Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m)) Bool (HamNode m) where
  start := .readY ⟨0, by omega⟩ ⟨0, by omega⟩ false false
  node := hamStepFn hm
  rank := hamRank
  rank_lt := fun v i next a hv => by
    cases v with
    | sink b => simp [hamStepFn] at hv
    | scanLast v acc =>
      simp only [hamStepFn, BranchingProgram.Step.branch.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩
      dsimp only
      by_cases ha : a = true
      · rw [ite_eq_left ha]; dsimp only [hamRank]; have := v.isLt; omega
      · rw [ite_eq_right ha]
        by_cases hv' : v.val + 1 < 2 * m
        · rw [dite_eq_left hv']; dsimp only [hamRank]; have := v.isLt; omega
        · rw [dite_eq_right hv']; dsimp only [hamRank]; have := v.isLt; omega
    | readYLast acc prev =>
      simp only [hamStepFn, BranchingProgram.Step.branch.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩
      dsimp only [hamRank]; omega
    | readY st cur acc prev =>
      simp only [hamStepFn, BranchingProgram.Step.branch.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩
      dsimp only [hamRank]; omega
    | scanRow st cur vf acc prev =>
      rcases vf with ⟨v, found⟩
      simp only [hamStepFn, BranchingProgram.Step.branch.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩
      dsimp only
      by_cases h1 : (a && found.isSome) = true
      · rw [ite_eq_left h1]; dsimp only [hamRank]; omega
      · rw [ite_eq_right h1]
        by_cases hv' : v.val + 1 < 2 * m
        · rw [dite_eq_left hv']; dsimp only [hamRank]; have := v.isLt; omega
        · rw [dite_eq_right hv']
          cases (if a = true then some ⟨v.val, Nat.lt_succ_self v.val⟩
              else found.map Fin.castSucc) with
          | none => dsimp only [hamRank]; omega
          | some nxt =>
            dsimp only
            by_cases hst : st.val + 1 < 2 * m - 1
            · rw [dite_eq_left hst]
              by_cases hnxt : nxt.val < 2 * m - 1
              · rw [dite_eq_left hnxt]
                dsimp only [hamRank]
                have hst_le : st.val + 1 ≤ 2 * m - 2 := by omega
                have hsub : 2 * m - 2 - st.val = (2 * m - 2 - (st.val + 1)) + 1 := by omega
                rw [hsub, Nat.add_mul, one_mul]
                omega
              · rw [dite_eq_right hnxt]; dsimp only [hamRank]; omega
            · rw [dite_eq_right hst]
              by_cases hlast : (nxt.val == 2 * m - 1) = true
              · rw [ite_eq_left hlast]; dsimp only [hamRank]; omega
              · rw [ite_eq_right hlast]; dsimp only [hamRank]; omega

private def hamRowUnique {m : ℕ} (w : Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m) → Bool)
    (u : Fin (2 * m)) : Option (Fin (2 * m)) :=
  match (List.finRange (2 * m)).filter fun v => w (Sum.inl (pmCell (2 * m) u v)) with
  | [v] => some v
  | _ => none

private def hamStepState {m : ℕ} (w : Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m) → Bool)
    (st : Option (Fin (2 * m) × Bool × Bool)) (step : ℕ) : Option (Fin (2 * m) × Bool × Bool) :=
  match st with
  | none => none
  | some (cur, acc, prev) =>
    let yc := w (Sum.inr cur)
    let acc' := if step % 2 == 1 && prev && yc then !acc else acc
    let prev' := if step % 2 == 0 then yc else prev
    match hamRowUnique w cur with
    | none => none
    | some nxt =>
      if step + 1 < 2 * m - 1 then
        if nxt.val == 2 * m - 1 then none else some (nxt, acc', prev')
      else
        if nxt.val == 2 * m - 1 then some (nxt, acc', prev') else none

private theorem hamPathIP_eq_stepState {m : ℕ} (hm : m ≠ 0)
    (w : Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m) → Bool) :
    hamPathIP m w =
      match (List.range (2 * m - 1)).foldl (hamStepState w)
          (some (⟨0, by omega⟩, false, false)) with
      | none => false
      | some (last, acc, prev) =>
        ((List.finRange (2 * m)).all fun v =>
          !w (Sum.inl (pmCell (2 * m) ⟨2 * m - 1, by omega⟩ v))) &&
          (if prev && w (Sum.inr last) then !acc else acc) := by
  dsimp only [hamPathIP]
  rw [dite_eq_right hm]
  have hfold_eq : ∀ (f : Option (Fin (2 * m) × Bool × Bool) → ℕ →
        Option (Fin (2 * m) × Bool × Bool)) (r : Option (Fin (2 * m) × Bool × Bool)),
      (∀ st step, f st step = hamStepState w st step) →
      (List.range (2 * m - 1)).foldl f (some (⟨0, by omega⟩, false, false)) = r →
      (List.range (2 * m - 1)).foldl (hamStepState w) (some (⟨0, by omega⟩, false, false)) = r := by
    intro f r hfeq hr
    rwa [show f = hamStepState w from funext fun st => funext fun step => hfeq st step] at hr
  split
  · rename_i heq
    have hR := hfold_eq _ _ (fun st step => by
      cases st with
      | none => rfl
      | some p =>
        rcases p with ⟨cur, acc, prev⟩
        dsimp only [hamStepState, hamRowUnique, pmCell]
        set fl := (List.finRange (2 * m)).filter fun v =>
          w (Sum.inl ⟨cur.val * (2 * m) + v.val,
            lt_of_lt_of_le (Nat.add_lt_add_left v.isLt (cur.val * (2 * m)))
              ((Nat.succ_mul cur.val (2 * m)).symm ▸
                Nat.mul_le_mul_right (2 * m) (Nat.succ_le_of_lt cur.isLt))⟩)
        cases fl with
        | nil => rfl
        | cons v t => cases t with | nil => rfl | cons _ _ => rfl) heq
    rw [hR]
  · rename_i last acc prev heq
    have hR := hfold_eq _ _ (fun st step => by
      cases st with
      | none => rfl
      | some p =>
        rcases p with ⟨cur, acc, prev⟩
        dsimp only [hamStepState, hamRowUnique, pmCell]
        set fl := (List.finRange (2 * m)).filter fun v =>
          w (Sum.inl ⟨cur.val * (2 * m) + v.val,
            lt_of_lt_of_le (Nat.add_lt_add_left v.isLt (cur.val * (2 * m)))
              ((Nat.succ_mul cur.val (2 * m)).symm ▸
                Nat.mul_le_mul_right (2 * m) (Nat.succ_le_of_lt cur.isLt))⟩)
        cases fl with
        | nil => rfl
        | cons v t => cases t with | nil => rfl | cons _ _ => rfl) heq
    rw [hR]
    rfl

private theorem hamScanRow_eval_trace {m : ℕ} (hm : 1 ≤ m)
    (B : BranchingProgram (Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m)) Bool)
    (idx : HamNode m ≃ Fin B.size)
    (hBbranch : ∀ v i next, (hamGraph hm).node v = .branch i next →
      B.stepOf (idx v) = .branch i fun a => idx (next a))
    (w : Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m) → Bool)
    (st : Fin (2 * m - 1)) (cur : Fin (2 * m - 1)) (acc prev : Bool) :
    let curF : Fin (2 * m) := ⟨cur.val, by have := cur.isLt; omega⟩
    let rowWires := (List.finRange (2 * m)).map fun v => Sum.inl (pmCell (2 * m) curF v)
    let targetNode : HamNode m :=
      match hamRowUnique w curF with
      | none => .sink false
      | some nxt =>
        if hst : st.val + 1 < 2 * m - 1 then
          if hnxt : nxt.val < 2 * m - 1 then
            .readY ⟨st.val + 1, hst⟩ ⟨nxt.val, hnxt⟩ acc prev
          else .sink false
        else if nxt.val == 2 * m - 1 then .readYLast acc prev
        else .sink false
    B.nodes.eval w (idx (.scanRow st cur ⟨⟨0, by omega⟩, none⟩ acc prev)) =
      B.nodes.eval w (idx targetNode) ∧
    (hamRowUnique w curF ≠ none →
      BranchingProgram.Nodes.queryTrace w B.nodes
        (idx (.scanRow st cur ⟨⟨0, by omega⟩, none⟩ acc prev)) =
        rowWires ++ BranchingProgram.Nodes.queryTrace w B.nodes (idx targetNode)) := by
  intro curF rowWires targetNode
  -- Induction on remaining columns `2 * m - v.val`!
  have hrec : ∀ (rem : ℕ) (v : Fin (2 * m)), 2 * m - v.val = rem →
      ∀ (found : Option (Fin v.val)),
        (found = none ∧
          ((List.finRange (2 * m)).take v.val).filter
            (fun j => w (Sum.inl (pmCell (2 * m) curF j))) = []) ∨
        (∃ (j₀ : Fin v.val), found = some j₀ ∧
          ((List.finRange (2 * m)).take v.val).filter
            (fun j => w (Sum.inl (pmCell (2 * m) curF j))) =
            [⟨j₀.val, lt_trans j₀.isLt v.isLt⟩]) →
        B.nodes.eval w (idx (.scanRow st cur ⟨v, found⟩ acc prev)) =
          B.nodes.eval w (idx targetNode) ∧
        (hamRowUnique w curF ≠ none →
          BranchingProgram.Nodes.queryTrace w B.nodes
            (idx (.scanRow st cur ⟨v, found⟩ acc prev)) =
            (((List.finRange (2 * m)).drop v.val).map fun j => Sum.inl (pmCell (2 * m) curF j)) ++
              BranchingProgram.Nodes.queryTrace w B.nodes (idx targetNode)) := by
    intro rem
    induction rem with
    | zero => intro v hv; have := v.isLt; omega
    | succ rem ih =>
      intro v hrem found hpref
      rw [BranchingProgram.Nodes.eval_eq_of_stepOf_branch B.nodes w
        (hBbranch (.scanRow st cur ⟨v, found⟩ acc prev) _ _ rfl),
        BranchingProgram.Nodes.queryTrace_eq_of_stepOf_branch B.nodes w
        (hBbranch (.scanRow st cur ⟨v, found⟩ acc prev) _ _ rfl)]
      have htake_succ : ((List.finRange (2 * m)).take (v.val + 1)).filter
          (fun j => w (Sum.inl (pmCell (2 * m) curF j))) =
          (((List.finRange (2 * m)).take v.val).filter
            (fun j => w (Sum.inl (pmCell (2 * m) curF j)))) ++
          if w (Sum.inl (pmCell (2 * m) curF v)) then [v] else [] := by
        rw [List.take_succ_eq_append_getElem (by simp [v.isLt]), List.filter_append]
        have hget : (List.finRange (2 * m))[v.val]'(by simp [v.isLt]) = v := by
          simp
        rw [hget, List.filter_cons, List.filter_nil]
      set b := w (Sum.inl (pmCell (2 * m) curF v))
      have hdrop_v : (List.finRange (2 * m)).drop v.val =
          v :: (List.finRange (2 * m)).drop (v.val + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [v.isLt])]; simp
      by_cases htwo : (b && found.isSome) = true
      · rw [ite_eq_left htwo]
        have hbt : b = true := (Bool.and_eq_true _ _).mp htwo |>.left
        have hfs : found.isSome = true := (Bool.and_eq_true _ _).mp htwo |>.right
        rcases hpref with ⟨rfl, _⟩ | ⟨j₀, rfl, hpf⟩
        · simp at hfs
        · have huniq_none : hamRowUnique w curF = none := by
            dsimp only [hamRowUnique]
            have hsplit : (List.finRange (2 * m)).filter
                (fun j => w (Sum.inl (pmCell (2 * m) curF j))) =
                (((List.finRange (2 * m)).take (v.val + 1)).filter
                  (fun j => w (Sum.inl (pmCell (2 * m) curF j)))) ++
                (((List.finRange (2 * m)).drop (v.val + 1)).filter
                  (fun j => w (Sum.inl (pmCell (2 * m) curF j)))) := by
              rw [← List.filter_append, List.take_append_drop]
            rw [hsplit, htake_succ, hpf, hbt]
            simp
          refine ⟨?_, fun hne => absurd huniq_none hne⟩
          have htarg : targetNode = .sink false := by simp [targetNode, huniq_none]
          rw [htarg]
      · rw [ite_eq_right htwo]
        let found' : Option (Fin (v.val + 1)) :=
          if b then some ⟨v.val, Nat.lt_succ_self v.val⟩ else found.map Fin.castSucc
        have hpref' : (found' = none ∧
              ((List.finRange (2 * m)).take (v.val + 1)).filter
                (fun j => w (Sum.inl (pmCell (2 * m) curF j))) = []) ∨
            (∃ j₁ : Fin (v.val + 1), found' = some j₁ ∧
              ((List.finRange (2 * m)).take (v.val + 1)).filter
                (fun j => w (Sum.inl (pmCell (2 * m) curF j))) =
                [⟨j₁.val, by have := j₁.isLt; have := v.isLt; omega⟩]) := by
          rw [htake_succ]
          rcases hpref with ⟨rfl, hpf⟩ | ⟨j₀, rfl, hpf⟩
          · rw [hpf]
            cases hb : b
            · left; exact ⟨by simp [found', hb], by simp⟩
            · right
              refine ⟨⟨v.val, Nat.lt_succ_self _⟩, by simp [found', hb], by simp⟩
          · have hbf : b = false := by cases hb : b <;> simp_all
            rw [hpf, hbf]
            right
            refine ⟨j₀.castSucc, by simp [found', hbf], by simp⟩
        by_cases hv' : v.val + 1 < 2 * m
        · rw [dite_eq_left hv']
          obtain ⟨hev, htr⟩ := ih ⟨v.val + 1, hv'⟩ (by dsimp only; omega) found' hpref'
          refine ⟨hev, fun hne => ?_⟩
          rw [hdrop_v, List.map_cons, List.cons_append]
          exact congrArg (_ :: ·) (htr hne)
        · rw [dite_eq_right hv']
          have hveq : v.val + 1 = 2 * m := by have := v.isLt; omega
          have htake_all : (List.finRange (2 * m)).take (v.val + 1) = List.finRange (2 * m) :=
            List.take_of_length_le (by simp; omega)
          have hdrop_nil : (List.finRange (2 * m)).drop (v.val + 1) = [] :=
            List.drop_eq_nil_of_le (by simp; omega)
          rw [htake_all] at hpref'
          rcases hpref' with ⟨hfn, hfilt⟩ | ⟨j₁, hfs, hfilt⟩
          · have huniq_none : hamRowUnique w curF = none := by simp [hamRowUnique, hfilt]
            have htarg : targetNode = .sink false := by simp [targetNode, huniq_none]
            have hfn' : (if b = true then some ⟨v.val, Nat.lt_succ_self v.val⟩
                else found.map Fin.castSucc) = none := hfn
            rw [hfn']; dsimp only; rw [htarg]
            exact ⟨rfl, fun hne => absurd huniq_none hne⟩
          · have huniq_some : hamRowUnique w curF =
                some ⟨j₁.val, by have := j₁.isLt; omega⟩ := by
              simp [hamRowUnique, hfilt]
            have htarg_eq : targetNode =
                if hst : st.val + 1 < 2 * m - 1 then
                  if hnxt : j₁.val < 2 * m - 1 then
                    .readY ⟨st.val + 1, hst⟩ ⟨j₁.val, hnxt⟩ acc prev
                  else .sink false
                else if j₁.val == 2 * m - 1 then .readYLast acc prev
                else .sink false := by
              simp [targetNode, huniq_some]
            have hfs' : (if b = true then some ⟨v.val, Nat.lt_succ_self v.val⟩
                else found.map Fin.castSucc) = some j₁ := hfs
            rw [hfs']; dsimp only; rw [← htarg_eq]
            refine ⟨rfl, fun _ => ?_⟩
            rw [hdrop_v, hdrop_nil, List.map_cons, List.map_nil, List.singleton_append]
  have h0 := hrec (2 * m) ⟨0, by omega⟩ (by simp) none (Or.inl ⟨rfl, by simp⟩)
  simpa only [List.drop_zero] using h0

private theorem hamScanLast_eval_trace {m : ℕ} (hm : 1 ≤ m)
    (B : BranchingProgram (Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m)) Bool)
    (idx : HamNode m ≃ Fin B.size)
    (hBsink : ∀ v b, (hamGraph hm).node v = .sink b → B.stepOf (idx v) = .sink b)
    (hBbranch : ∀ v i next, (hamGraph hm).node v = .branch i next →
      B.stepOf (idx v) = .branch i fun a => idx (next a))
    (w : Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m) → Bool) (acc : Bool) :
    let lastF : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
    let zeroLast := (List.finRange (2 * m)).all fun v => !w (Sum.inl (pmCell (2 * m) lastF v))
    B.nodes.eval w (idx (.scanLast ⟨0, by omega⟩ acc)) = (zeroLast && acc) ∧
    (zeroLast = true →
      BranchingProgram.Nodes.queryTrace w B.nodes (idx (.scanLast ⟨0, by omega⟩ acc)) =
        (List.finRange (2 * m)).map fun v => Sum.inl (pmCell (2 * m) lastF v)) := by
  intro lastF zeroLast
  have hrec : ∀ (rem : ℕ) (v : Fin (2 * m)), 2 * m - v.val = rem →
      let tailZero := ((List.finRange (2 * m)).drop v.val).all fun j =>
        !w (Sum.inl (pmCell (2 * m) lastF j))
      B.nodes.eval w (idx (.scanLast v acc)) = (tailZero && acc) ∧
      (tailZero = true →
        BranchingProgram.Nodes.queryTrace w B.nodes (idx (.scanLast v acc)) =
          ((List.finRange (2 * m)).drop v.val).map fun j => Sum.inl (pmCell (2 * m) lastF j)) := by
    intro rem
    induction rem with
    | zero => intro v hv; have := v.isLt; omega
    | succ rem ih =>
      intro v hrem
      rw [BranchingProgram.Nodes.eval_eq_of_stepOf_branch B.nodes w
        (hBbranch (.scanLast v acc) _ _ rfl),
        BranchingProgram.Nodes.queryTrace_eq_of_stepOf_branch B.nodes w
        (hBbranch (.scanLast v acc) _ _ rfl)]
      have hdrop_v : (List.finRange (2 * m)).drop v.val =
          v :: (List.finRange (2 * m)).drop (v.val + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [v.isLt])]; simp
      by_cases hb : w (Sum.inl (pmCell (2 * m) lastF v)) = true
      · rw [ite_eq_left hb,
          BranchingProgram.Nodes.eval_eq_of_stepOf_sink B.nodes w (hBsink (.sink false) false rfl)]
        simp [hdrop_v, hb]
      · have hbf : w (Sum.inl (pmCell (2 * m) lastF v)) = false := by
          cases h' : w (Sum.inl (pmCell (2 * m) lastF v)) <;> simp_all
        rw [ite_eq_right hb]
        by_cases hv' : v.val + 1 < 2 * m
        · rw [dite_eq_left hv']
          obtain ⟨hev, htr⟩ := ih ⟨v.val + 1, hv'⟩ (by dsimp only; omega)
          refine ⟨?_, fun hz => ?_⟩
          · rw [hev, hdrop_v, List.all_cons, hbf]; simp
          · rw [hdrop_v, List.all_cons, hbf] at hz
            simp only [Bool.not_false, Bool.true_and] at hz
            rw [hdrop_v, List.map_cons]
            exact congrArg (_ :: ·) (htr hz)
        · rw [dite_eq_right hv',
            BranchingProgram.Nodes.eval_eq_of_stepOf_sink B.nodes w (hBsink (.sink acc) acc rfl),
            BranchingProgram.Nodes.queryTrace_eq_of_stepOf_sink B.nodes w
              (hBsink (.sink acc) acc rfl)]
          have hdrop_nil : (List.finRange (2 * m)).drop (v.val + 1) = [] :=
            List.drop_eq_nil_of_le (by simp only [List.length_finRange]; have := v.isLt; omega)
          refine ⟨by simp [hdrop_v, hdrop_nil, hbf], fun _ => by simp [hdrop_v, hdrop_nil, lastF]⟩
  have h0 := hrec (2 * m) ⟨0, by omega⟩ (by simp)
  simpa only [List.drop_zero] using h0

private theorem hamPathIP_upper_bound (m : ℕ) :
    ∃ (W : ℕ) (Q : NBP (Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m)) Bool W),
      Q.IsSemanticReadK 1 ∧ Q.wireCount ≤ 96 * m ^ 4 + 7 ∧
      ∀ w, Q.Accepts w ↔ hamPathIP m w = true := by
  cases m with
  | zero =>
    refine ⟨2, NBP.node .target [], ?_, by decide, fun w => ?_⟩
    · intro _ _ hl
      simp [NBP.routes] at hl
    · simp [NBP.Accepts, NBP.pathCount, NBP.paths, hamPathIP]
  | succ m' =>
    set m := m' + 1
    have hm : 1 ≤ m := Nat.succ_pos m'
    let : Fintype (HamNode m) := Fintype.ofEquiv _ (hamNodeEquiv m).symm
    obtain ⟨B, idx, hBsz, hBstart, hBsink, hBbranch⟩ := exists_compiled_graph (hamGraph hm)
    have hB_card : B.size ≤ 32 * m ^ 4 + 2 := by
      rw [hBsz, Fintype.card_congr (hamNodeEquiv m)]
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
        Fintype.card_sigma, Fintype.card_option]
      have hsum : ∑ v : Fin (2 * m), (v.val + 1) = m * (2 * m + 1) := by
        have h2 := sum_fin_succ (2 * m)
        have hmul : 2 * m * (2 * m + 1) = 2 * (m * (2 * m + 1)) := by ring
        omega
      rw [hsum]
      have hsub : 2 * m - 1 = 2 * m' + 1 := by omega
      have hmeq : m = m' + 1 := rfl
      rw [hsub, hmeq]
      nlinarith [sq_nonneg m']
    -- Step-by-step evaluation & trace equivalence with `hamPathIP m`.
    let nodeBlock (u : Fin (2 * m)) :
        List (Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m)) :=
      Sum.inr u :: (List.finRange (2 * m)).map fun v => Sum.inl (pmCell (2 * m) u v)
    have hloop : ∀ (w : Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m) → Bool)
        (rem : ℕ) (st : Fin (2 * m - 1)), 2 * m - 1 - st.val = rem →
        ∀ (cur : Fin (2 * m - 1)) (acc prev : Bool),
          let curF : Fin (2 * m) := ⟨cur.val, by have := cur.isLt; omega⟩
          let fin := ((List.range (2 * m - 1)).drop st.val).foldl (hamStepState w)
            (some (curF, acc, prev))
          let zeroLast := (List.finRange (2 * m)).all fun v =>
            !w (Sum.inl (pmCell (2 * m) ⟨2 * m - 1, by omega⟩ v))
          B.nodes.eval w (idx (.readY st cur acc prev)) =
            (match fin with
             | none => false
             | some (last, accf, prevf) =>
               zeroLast && (if prevf && w (Sum.inr last) then !accf else accf)) ∧
          (∀ (last : Fin (2 * m)) (accf prevf : Bool),
            fin = some (last, accf, prevf) → zeroLast = true →
            ∃ (vis : List (Fin (2 * m))) (hlen : vis.length = rem + 1),
              vis[0]'(by omega) = curF ∧
              (∀ i : Fin rem,
                hamRowUnique w (vis[i.val]'(by omega)) = some (vis[i.val + 1]'(by omega))) ∧
              (∀ i : Fin rem, (vis[i.val]'(by omega)).val < 2 * m - 1) ∧
              vis[rem]'(by omega) = ⟨2 * m - 1, by omega⟩ ∧
              BranchingProgram.Nodes.queryTrace w B.nodes (idx (.readY st cur acc prev)) =
                vis.flatMap nodeBlock) := by
      intro w rem
      induction rem with
      | zero => intro st hst; have := st.isLt; omega
      | succ rem ih =>
        intro st hrem cur acc prev
        let curF : Fin (2 * m) := ⟨cur.val, by have := cur.isLt; omega⟩
        have hdrop_st : (List.range (2 * m - 1)).drop st.val =
            st.val :: (List.range (2 * m - 1)).drop (st.val + 1) := by
          rw [List.drop_eq_getElem_cons (by simp [st.isLt])]; simp
        rw [BranchingProgram.Nodes.eval_eq_of_stepOf_branch B.nodes w
          (hBbranch (.readY st cur acc prev) _ _ rfl),
          BranchingProgram.Nodes.queryTrace_eq_of_stepOf_branch B.nodes w
          (hBbranch (.readY st cur acc prev) _ _ rfl)]
        set yc := w (Sum.inr curF)
        set acc' := if st.val % 2 == 1 && prev && yc then !acc else acc
        set prev' := if st.val % 2 == 0 then yc else prev
        obtain ⟨hscan_ev, hscan_tr⟩ := hamScanRow_eval_trace hm B idx hBbranch w st cur
          acc' prev'
        rw [hscan_ev]
        have hfold_none : ∀ l : List ℕ, l.foldl (hamStepState w) none = none := fun l => by
          induction l with
          | nil => rfl
          | cons _ t ih' => exact ih'
        cases hru : hamRowUnique w ⟨cur.val, by have := cur.isLt; omega⟩ with
        | none =>
          have hfin_none : ((List.range (2 * m - 1)).drop st.val).foldl (hamStepState w)
              (some (curF, acc, prev)) = none := by
            rw [hdrop_st, List.foldl_cons]
            simp only [hamStepState, curF, hru]
            exact hfold_none _
          refine ⟨?_, fun _ _ _ hfin _ => by rw [hfin_none] at hfin; cases hfin⟩
          rw [hfin_none]; dsimp only
          exact BranchingProgram.Nodes.eval_eq_of_stepOf_sink B.nodes w
            (hBsink (.sink false) false rfl)
        | some nxt =>
          have hru_ne : hamRowUnique w curF ≠ none := by dsimp only [curF]; rw [hru]; simp
          by_cases hst' : st.val + 1 < 2 * m - 1
          · by_cases hnxt : nxt.val < 2 * m - 1
            · have hnxt_ne : (nxt.val == 2 * m - 1) = false :=
                beq_false_of_ne (by omega)
              have hfin_eq : ((List.range (2 * m - 1)).drop st.val).foldl (hamStepState w)
                  (some (curF, acc, prev)) =
                  ((List.range (2 * m - 1)).drop (st.val + 1)).foldl (hamStepState w)
                    (some (nxt, acc', prev')) := by
                rw [hdrop_st, List.foldl_cons]
                simp [hamStepState, curF, hru, hst', hnxt_ne, yc, acc', prev']
              obtain ⟨hev_ih, htr_ih⟩ :=
                ih ⟨st.val + 1, hst'⟩ (by dsimp only; have := st.isLt; omega)
                  ⟨nxt.val, hnxt⟩ acc' prev'
              refine ⟨?_, fun last accf prevf hfin hzl => ?_⟩
              · rw [hfin_eq]
                simp only [hst', hnxt, ↓reduceDIte]
                exact hev_ih
              · rw [hfin_eq] at hfin
                obtain ⟨vis', hlen', hv0', hstep', hlt', hlast', htr'⟩ :=
                  htr_ih last accf prevf hfin hzl
                refine ⟨curF :: vis', by simp [hlen'], rfl, fun i => ?_, fun i => ?_, ?_, ?_⟩
                · cases i using Fin.cases with
                  | zero =>
                    simp only [Fin.val_zero, zero_add, List.getElem_cons_zero,
                      List.getElem_cons_succ, curF, hru, hv0']
                  | succ j => exact hstep' j
                · cases i using Fin.cases with
                  | zero => exact cur.isLt
                  | succ j => exact hlt' j
                · simpa using hlast'
                · have htr1 := hscan_tr hru_ne
                  simp only [hru, hst', hnxt, ↓reduceDIte] at htr1
                  rw [htr1, htr']
                  simp [nodeBlock, curF]
            · have hnxt_eq : nxt.val = 2 * m - 1 := by have := nxt.isLt; omega
              have hfin_none : ((List.range (2 * m - 1)).drop st.val).foldl (hamStepState w)
                  (some (curF, acc, prev)) = none := by
                rw [hdrop_st, List.foldl_cons]
                simp only [hamStepState, curF, hru, hst', ↓reduceIte, hnxt_eq, beq_self_eq_true]
                exact hfold_none _
              exact ⟨by
                  rw [hfin_none]; simp only [hst', hnxt, ↓reduceDIte]
                  exact BranchingProgram.Nodes.eval_eq_of_stepOf_sink B.nodes w
                    (hBsink (.sink false) false rfl),
                fun _ _ _ hfin _ => by rw [hfin_none] at hfin; cases hfin⟩
          · have hdrop_nil : (List.range (2 * m - 1)).drop (st.val + 1) = [] :=
              List.drop_eq_nil_of_le (by simp only [List.length_range]; have := st.isLt; omega)
            by_cases hlast_eq : (nxt.val == 2 * m - 1) = true
            · have hnxt_val : nxt.val = 2 * m - 1 := beq_iff_eq.mp hlast_eq
              have hnxt_eq : nxt = ⟨2 * m - 1, by omega⟩ := Fin.ext hnxt_val
              have hfin_some : ((List.range (2 * m - 1)).drop st.val).foldl (hamStepState w)
                  (some (curF, acc, prev)) = some (nxt, acc', prev') := by
                rw [hdrop_st, hdrop_nil, List.foldl_cons, List.foldl_nil]
                simp [hamStepState, curF, hru, hst', hlast_eq, yc, acc', prev']
              have hrem0 : rem = 0 := by have := st.isLt; omega
              obtain ⟨hsl_ev, hsl_tr⟩ := hamScanLast_eval_trace hm B idx hBsink hBbranch w
                (if prev' && w (Sum.inr ⟨2 * m - 1, by omega⟩) then !acc' else acc')
              refine ⟨?_, fun last accf prevf hfin hzl => ?_⟩
              · rw [hfin_some]; dsimp only
                simp only [hst', hlast_eq, ↓reduceDIte, ↓reduceIte]
                have hwnxt : w (Sum.inr nxt) = w (Sum.inr ⟨2 * m - 1, by omega⟩) :=
                  congrArg (fun x => w (Sum.inr x)) hnxt_eq
                rw [BranchingProgram.Nodes.eval_eq_of_stepOf_branch B.nodes w
                  (hBbranch (.readYLast acc' prev') _ _ rfl), hsl_ev, hwnxt]
              · rw [hfin_some] at hfin
                cases hfin
                refine ⟨[curF, ⟨2 * m - 1, by omega⟩], by simp [hrem0], rfl, fun i => ?_,
                  fun i => ?_, by simp [hrem0], ?_⟩
                · have hi0 : i.val = 0 := by omega
                  simp only [hi0, List.getElem_cons_zero, List.getElem_cons_succ, curF, hru,
                    hnxt_eq]
                · have hi0 : i.val = 0 := by omega
                  simp only [hi0, List.getElem_cons_zero]; exact cur.isLt
                · have htr1 := hscan_tr hru_ne
                  simp only [hru, hst', hlast_eq, ↓reduceDIte, ↓reduceIte] at htr1
                  rw [htr1, BranchingProgram.Nodes.queryTrace_eq_of_stepOf_branch B.nodes w
                    (hBbranch (.readYLast acc' prev') _ _ rfl), hsl_tr hzl]
                  simp [nodeBlock, curF]
            · have hfin_none : ((List.range (2 * m - 1)).drop st.val).foldl (hamStepState w)
                  (some (curF, acc, prev)) = none := by
                rw [hdrop_st, hdrop_nil, List.foldl_cons, List.foldl_nil]
                simp [hamStepState, curF, hru, hst', hlast_eq]
              refine ⟨?_, fun _ _ _ hfin _ => by rw [hfin_none] at hfin; cases hfin⟩
              rw [hfin_none]; dsimp only
              simp only [hst', hlast_eq, ↓reduceDIte]
              exact BranchingProgram.Nodes.eval_eq_of_stepOf_sink B.nodes w
                (hBsink (.sink false) false rfl)
    have hB_eval : ∀ w, B.eval w = hamPathIP m w := fun w => by
      have hm0 : m ≠ 0 := by omega
      obtain ⟨hev, _⟩ := hloop w (2 * m - 1) ⟨0, by omega⟩ (by simp) ⟨0, by omega⟩ false false
      have hstart_ev : B.eval w = B.nodes.eval w (idx (hamGraph hm).start) := by
        rw [BranchingProgram.eval, hBstart]
      rw [hstart_ev]
      dsimp only [hamGraph]
      rw [hev, hamPathIP_eq_stepState hm0]
      simp only [List.drop_zero]
    have hB_acc_nodup : ∀ w, B.eval w = true →
        ∀ coord, @List.count _ instBEqOfDecidableEq coord (B.queryTrace w) ≤ 1 := by
      intro w hacc
      obtain ⟨hev, htr⟩ := hloop w (2 * m - 1) ⟨0, by omega⟩ (by simp) ⟨0, by omega⟩ false false
      have hstart_ev : B.eval w = B.nodes.eval w (idx (hamGraph hm).start) := by
        rw [BranchingProgram.eval, hBstart]
      rw [hstart_ev] at hacc
      dsimp only [hamGraph] at hacc
      rw [hev] at hacc
      cases hfin : ((List.range (2 * m - 1)).drop 0).foldl (hamStepState w)
          (some (⟨0, by omega⟩, false, false)) with
      | none => rw [hfin] at hacc; cases hacc
      | some triple =>
        rcases triple with ⟨last, accf, prevf⟩
        rw [hfin] at hacc
        have hzl : ((List.finRange (2 * m)).all fun v =>
            !w (Sum.inl (pmCell (2 * m) ⟨2 * m - 1, by omega⟩ v))) = true :=
          (Bool.and_eq_true _ _).mp hacc |>.left
        obtain ⟨vis, hlen, _, hstep, hlt, hlast, htrace⟩ := htr last accf prevf hfin hzl
        have hvis_nd : vis.Nodup := by
          rw [List.nodup_iff_injective_getElem]
          intro i j hij
          by_contra hne
          have haux : ∀ (a b : ℕ) (ha : a < vis.length) (hb : b < vis.length),
              a < b → vis[a]'ha = vis[b]'hb → False := by
            intro a b ha hb hab heq
            have hblt : b < 2 * m - 1 := by
              by_contra hge
              have hbeq : b = 2 * m - 1 := by omega
              have hvis_b : vis[b]'hb = vis[2 * m - 1]'(by omega) := by congr 1
              have hval_b : (vis[b]'hb).val = 2 * m - 1 := by
                rw [hvis_b, hlast]
              have hval_a := hlt ⟨a, by omega⟩
              rw [heq, hval_b] at hval_a
              omega
            have hshift : ∀ (k : ℕ) (hk : b + k ≤ 2 * m - 1),
                vis[a + k]'(by omega) = vis[b + k]'(by omega) := by
              intro k
              induction k with
              | zero => intro _; exact heq
              | succ k ihk =>
                intro hle
                have heq_prev := ihk (by omega)
                have h1 := hstep ⟨a + k, by omega⟩
                have h2 := hstep ⟨b + k, by omega⟩
                rw [heq_prev] at h1
                exact Option.some.inj (h1.symm.trans h2)
            have hfinal := hshift (2 * m - 1 - b) (by omega)
            have hidx_b : b + (2 * m - 1 - b) = 2 * m - 1 := by omega
            have hval_r : (vis[b + (2 * m - 1 - b)]'(by omega)).val = 2 * m - 1 := by
              simp only [hidx_b, hlast]
            have hval_l := hlt ⟨a + (2 * m - 1 - b), by omega⟩
            rw [hfinal, hval_r] at hval_l
            omega
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h1 | h2
          · exact haux i.val j.val i.isLt j.isLt h1 hij
          · exact haux j.val i.val j.isLt i.isLt h2 hij.symm
        have hblock_nd : ∀ u : Fin (2 * m), (nodeBlock u).Nodup := fun u => by
          dsimp only [nodeBlock]
          rw [List.nodup_cons]
          refine ⟨fun h => (by rcases List.mem_map.mp h with ⟨_, _, h'⟩; cases h'),
            (List.nodup_finRange _).map fun v₁ v₂ h =>
              (pmCell_injective (2 * m) u v₁ u v₂ (Sum.inl.inj h)).right⟩
        have htr_nd : (vis.flatMap nodeBlock).Nodup := by
          rw [List.nodup_flatMap]
          constructor
          · exact fun u _ => hblock_nd u
          · refine hvis_nd.imp_of_mem fun {u₁ u₂} _ _ hne c hc₁ hc₂ => ?_
            rcases List.mem_cons.mp hc₁ with rfl | hc₁'
            · rcases List.mem_cons.mp hc₂ with h' | hc₂'
              · exact hne (Sum.inr.inj h')
              · rcases List.mem_map.mp hc₂' with ⟨_, _, h'⟩; cases h'
            · rcases List.mem_map.mp hc₁' with ⟨v₁, _, rfl⟩
              rcases List.mem_cons.mp hc₂ with h' | hc₂'
              · cases h'
              · rcases List.mem_map.mp hc₂' with ⟨v₂, _, h'⟩
                exact hne (pmCell_injective (2 * m) u₂ v₂ u₁ v₁ (Sum.inl.inj h')).left.symm
        have htr_eq : B.queryTrace w = vis.flatMap nodeBlock := by
          rw [BranchingProgram.queryTrace, hBstart]
          dsimp only [hamGraph]
          exact htrace
        intro coord
        rw [htr_eq]
        convert List.nodup_iff_count_le_one.mp htr_nd coord
    refine ⟨_, B.toNBP, toNBP_isSemanticReadK_of_accepting hB_acc_nodup, ?_, fun w => ?_⟩
    · have hw := BranchingProgram.wireCount_toNBP_le_card_add_one B
      simp only [Fintype.card_bool] at hw
      omega
    · rw [BranchingProgram.accepts_toNBP_iff, hB_eval]

private theorem finRange_filter_eq_singleton {n : ℕ} (a : Fin n) :
    (List.finRange n).filter (fun v => decide (a = v)) = [a] := by
  have hnd : ((List.finRange n).filter fun v => decide (a = v)).Nodup :=
    (List.nodup_finRange n).filter _
  have hmem : ∀ v, v ∈ (List.finRange n).filter (fun v => decide (a = v)) ↔ v = a :=
    fun v => by simp [eq_comm]
  cases hl : (List.finRange n).filter fun v => decide (a = v) with
  | nil => exact absurd ((hmem a).mpr rfl) (by rw [hl]; simp)
  | cons x t =>
    have hx := (hmem x).mp (by rw [hl]; simp)
    subst hx
    cases t with
    | nil => rfl
    | cons y t' =>
      have hy := (hmem y).mp (by rw [hl]; simp)
      subst hy; rw [hl] at hnd; simp at hnd

private theorem hamPathIP_of_path_perm {m : ℕ} (hm : 2 ≤ m) (μ : PerfMatch m)
    (h01 : μ.val ⟨0, by omega⟩ = ⟨1, by omega⟩)
    (hlast : μ.val ⟨2 * m - 2, by omega⟩ = ⟨2 * m - 1, by omega⟩) :
    ∃ xL : Fin ((2 * m) * (2 * m)) → Bool,
      ∀ y : Fin (2 * m) → Bool, hamPathIP m (Sum.elim xL y) = permIP μ.val y := by
  classical
  set n := 2 * m
  -- Build an explicit Hamiltonian ordering `seq : Fin n → Fin n` with `seq 0 = 0`,
  -- `seq (2t + 1) = μ (seq (2t))`, and `seq (n - 1) = n - 1`!
  let Small : Finset (Fin n) := univ.filter fun u => u < μ.val u
  have hSmall_card : Small.card = m := by
    let Big : Finset (Fin n) := univ.filter fun u => μ.val u < u
    have hbij : Big.card = Small.card := by
      refine Finset.card_bij (fun u _ => μ.val u) (fun u hu => ?_)
        (fun u₁ _ u₂ _ h => μ.val.injective h)
        (fun u hu => ⟨μ.val u, mem_filter.mpr ⟨mem_univ _, by
          rw [(μ.property u).left]; exact (mem_filter.mp hu).right⟩, (μ.property u).left⟩)
      exact mem_filter.mpr ⟨mem_univ _, by rw [(μ.property u).left]; exact (mem_filter.mp hu).right⟩
    have hdisj : Disjoint Small Big := Finset.disjoint_left.mpr fun u h1 h2 =>
      lt_asymm (mem_filter.mp h1).right (mem_filter.mp h2).right
    have huniv : Small ∪ Big = univ := by
      ext u
      simp only [Finset.mem_union, Small, Big, mem_filter, mem_univ, true_and, iff_true]
      exact lt_or_gt_of_ne (μ.property u).right.symm
    have hsum : Small.card + Big.card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ, Fintype.card_fin]
    omega
  have h0_mem : (⟨0, by omega⟩ : Fin n) ∈ Small := mem_filter.mpr ⟨mem_univ _, by
    change (⟨0, by omega⟩ : Fin (2 * m)) < μ.val ⟨0, by omega⟩
    rw [h01]; simp [Fin.lt_def]⟩
  have hlast_mem : (⟨n - 2, by omega⟩ : Fin n) ∈ Small := mem_filter.mpr ⟨mem_univ _, by
    change (⟨2 * m - 2, by omega⟩ : Fin (2 * m)) < μ.val ⟨2 * m - 2, by omega⟩
    rw [hlast]; simp [Fin.lt_def]; omega⟩
  have h0_ne_last : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 2, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp only at this; omega
  let Mid : Finset (Fin n) := (Small.erase ⟨0, by omega⟩).erase ⟨n - 2, by omega⟩
  have hMid_card : Mid.card = m - 2 := by
    have hmem1 : (⟨n - 2, by omega⟩ : Fin n) ∈ Small.erase ⟨0, by omega⟩ :=
      Finset.mem_erase.mpr ⟨h0_ne_last.symm, hlast_mem⟩
    rw [Finset.card_erase_of_mem hmem1, Finset.card_erase_of_mem h0_mem, hSmall_card]; omega
  let eMid : Fin (m - 2) ≃ Mid := (Fintype.equivFinOfCardEq (by simp [hMid_card])).symm
  let pairA (t : Fin m) : Fin n :=
    if h0 : t.val = 0 then ⟨0, by omega⟩
    else if hl : t.val = m - 1 then ⟨n - 2, by omega⟩
    else (eMid ⟨t.val - 1, by have := t.isLt; omega⟩).val
  have hpairA_mem : ∀ t : Fin m, pairA t ∈ Small := fun t => by
    dsimp only [pairA]
    split_ifs with h0 hl
    · exact h0_mem
    · exact hlast_mem
    · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (eMid _).property)
  have hpairA_inj : Function.Injective pairA := by
    intro t₁ t₂ heq
    dsimp only [pairA] at heq
    split_ifs at heq
    · exact Fin.ext (by omega)
    · exact absurd heq h0_ne_last
    · exact absurd heq (Finset.mem_erase.mp (Finset.mem_of_mem_erase (eMid _).property)).left.symm
    · exact absurd heq.symm h0_ne_last
    · exact Fin.ext (by omega)
    · exact absurd heq (Finset.mem_erase.mp (eMid _).property).left.symm
    · exact absurd heq.symm
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase (eMid _).property)).left.symm
    · exact absurd heq.symm (Finset.mem_erase.mp (eMid _).property).left.symm
    · have hsub := eMid.injective (Subtype.ext heq)
      have hv := congrArg Fin.val hsub
      dsimp only at hv
      exact Fin.ext (by omega)
  let seq (k : Fin n) : Fin n :=
    if k.val % 2 = 0 then pairA ⟨k.val / 2, by have := k.isLt; omega⟩
    else μ.val (pairA ⟨k.val / 2, by have := k.isLt; omega⟩)
  have hseq_inj : Function.Injective seq := by
    intro k₁ k₂ heq
    dsimp only [seq] at heq
    split_ifs at heq with h1 h2 h2
    · have ht := congrArg Fin.val (hpairA_inj heq); dsimp only at ht; exact Fin.ext (by omega)
    · have hA := (mem_filter.mp (hpairA_mem ⟨k₁.val / 2, by have := k₁.isLt; omega⟩)).right
      have hB := (mem_filter.mp (hpairA_mem ⟨k₂.val / 2, by have := k₂.isLt; omega⟩)).right
      rw [heq, (μ.property _).left] at hA
      exact absurd (lt_trans hA hB) (lt_irrefl _)
    · have hA := (mem_filter.mp (hpairA_mem ⟨k₂.val / 2, by have := k₂.isLt; omega⟩)).right
      have hB := (mem_filter.mp (hpairA_mem ⟨k₁.val / 2, by have := k₁.isLt; omega⟩)).right
      rw [← heq, (μ.property _).left] at hA
      exact absurd (lt_trans hA hB) (lt_irrefl _)
    · have ht := congrArg Fin.val (hpairA_inj (μ.val.injective heq))
      dsimp only at ht; exact Fin.ext (by omega)
  let seqEquiv : Fin n ≃ Fin n := Equiv.ofBijective seq (Finite.injective_iff_bijective.mp hseq_inj)
  have hseq0 : seq ⟨0, by omega⟩ = ⟨0, by omega⟩ := by simp [seq, pairA]
  have hseq_last : seq ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
    have hmod : (n - 1) % 2 ≠ 0 := by omega
    have hdiv : (n - 1) / 2 = m - 1 := by omega
    simp only [seq, hmod, ↓reduceIte, pairA, hdiv]
    have hne0 : m - 1 ≠ 0 := by omega
    simp only [hne0, ↓reduceDIte]
    exact hlast
  -- Adjacency matrix `xL` of the directed path `seq 0 → seq 1 → ⋯ → seq (n - 1)`.
  let xL : Fin (n * n) → Bool := fun c =>
    let u : Fin n := ⟨c.val / n, (Nat.div_lt_iff_lt_mul (by omega)).mpr c.isLt⟩
    let v : Fin n := ⟨c.val % n, Nat.mod_lt c.val (by omega)⟩
    let k := seqEquiv.symm u
    if hk : k.val + 1 < n then decide (seq ⟨k.val + 1, hk⟩ = v) else false
  have hxL_cell : ∀ u v : Fin n, xL (pmCell n u v) =
      if hk : (seqEquiv.symm u).val + 1 < n then
        decide (seq ⟨(seqEquiv.symm u).val + 1, hk⟩ = v) else false := fun u v => by
    dsimp only [xL, pmCell]
    have hdiv : (u.val * n + v.val) / n = u.val := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt v.isLt, Nat.add_zero]
    have hmod : (u.val * n + v.val) % n = v.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
    have hu : (⟨(u.val * n + v.val) / n, (Nat.div_lt_iff_lt_mul (by omega)).mpr
        (pmCell n u v).isLt⟩ : Fin n) = u := Fin.ext hdiv
    have hv : (⟨(u.val * n + v.val) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = v := Fin.ext hmod
    rw [hu, hv]
  refine ⟨xL, fun y => ?_⟩
  have hru_seq : ∀ (k : Fin n) (hk : k.val + 1 < n),
      hamRowUnique (Sum.elim xL y) (seq k) = some (seq ⟨k.val + 1, hk⟩) := by
    intro k hk
    dsimp only [hamRowUnique]
    have hsym : seqEquiv.symm (seq k) = k := seqEquiv.symm_apply_apply k
    have hfn : (fun v => Sum.elim xL y (Sum.inl (pmCell n (seq k) v))) =
        fun v => decide (seq ⟨k.val + 1, hk⟩ = v) := funext fun v => by
      simp only [Sum.elim_inl, hxL_cell, hsym, hk, ↓reduceDIte]
    rw [hfn, finRange_filter_eq_singleton]
  have hzeroLast : ((List.finRange n).all fun v =>
      !Sum.elim xL y (Sum.inl (pmCell n ⟨n - 1, by omega⟩ v))) = true := by
    rw [List.all_eq_true]
    intro v _
    rw [Sum.elim_inl, hxL_cell]
    have hsym : seqEquiv.symm ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
      conv_lhs => rw [← hseq_last]
      exact seqEquiv.symm_apply_apply ⟨n - 1, by omega⟩
    have hnot : ¬ (seqEquiv.symm ⟨n - 1, by omega⟩).val + 1 < n := by rw [hsym]; dsimp only; omega
    simp [hnot]
  -- Track the `foldl` across `0, 1, ..., n - 2`.
  have hfold_step : ∀ (t : ℕ) (ht : t ≤ n - 1),
      ((List.range t).foldl (hamStepState (Sum.elim xL y))
        (some (⟨0, by omega⟩, false, false))) =
      some (seq ⟨t, by omega⟩,
        (List.finRange (t / 2)).foldl (fun a j =>
          if y (pairA ⟨j.val, by have := j.isLt; omega⟩) &&
              y (μ.val (pairA ⟨j.val, by have := j.isLt; omega⟩)) then !a else a) false,
        if t = 0 then false else y (pairA ⟨(t - 1) / 2, by omega⟩)) := by
    intro t
    induction t with
    | zero => intro _; simp [hseq0]
    | succ t ih =>
      intro ht
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      dsimp only [hamStepState]
      rw [hru_seq ⟨t, by omega⟩ (by dsimp only; omega)]
      have hne_last : ∀ (k : Fin n), k.val < n - 1 → (seq k).val ≠ n - 1 := fun k hk heq => by
        have h1 : seq k = seq ⟨n - 1, by omega⟩ := (Fin.ext heq).trans hseq_last.symm
        have h2 := congrArg Fin.val (hseq_inj h1)
        dsimp only at h2; omega
      have hstep_branch : ∀ (acc1 prev1 : Bool),
          (if t + 1 < n - 1 then
            if ((seq ⟨t + 1, by omega⟩).val == n - 1) = true then none
            else some (seq ⟨t + 1, by omega⟩, acc1, prev1)
          else if ((seq ⟨t + 1, by omega⟩).val == n - 1) = true then
            some (seq ⟨t + 1, by omega⟩, acc1, prev1) else none) =
          some (seq ⟨t + 1, by omega⟩, acc1, prev1) := fun acc1 prev1 => by
        by_cases hlt : t + 1 < n - 1
        · have hne := beq_false_of_ne (hne_last ⟨t + 1, by omega⟩ hlt)
          simp [hlt, hne]
        · have heq : t + 1 = n - 1 := by omega
          have hseqe : (seq ⟨t + 1, by omega⟩).val = n - 1 := by
            have : (⟨t + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext heq
            rw [this, hseq_last]
          simp [hlt, hseqe]
      dsimp only [Sum.elim_inr]
      rw [hstep_branch]
      congr 1; refine Prod.ext rfl (Prod.ext ?_ ?_)
      · by_cases hmod : t % 2 = 0
        · have hne1 : (t % 2 == 1) = false := beq_false_of_ne (by omega)
          have hdiv : (t + 1) / 2 = t / 2 := by omega
          simp only [hne1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          have hfr : List.finRange ((t + 1) / 2) =
              (List.finRange (t / 2)).map (Fin.cast hdiv.symm) := by
            rw [List.ext_getElem_iff]
            refine ⟨by simp [hdiv], fun i hi1 hi2 => by simp⟩
          rw [hfr, List.foldl_map]
          rfl
        · have heq1 : (t % 2 == 1) = true := beq_iff_eq.mpr (by omega)
          have htne : t ≠ 0 := by omega
          have hdiv : (t + 1) / 2 = t / 2 + 1 := by omega
          have hdiv2 : (t - 1) / 2 = t / 2 := by omega
          have hseqt : seq ⟨t, by omega⟩ = μ.val (pairA ⟨t / 2, by omega⟩) := by
            simp [seq, hmod]
          simp only [heq1, htne, ↓reduceIte, Bool.true_and, hseqt, hdiv2]
          have hfr : List.finRange ((t + 1) / 2) =
              ((List.finRange (t / 2)).map (Fin.castLE (by omega))) ++ [⟨t / 2, by omega⟩] := by
            rw [List.ext_getElem_iff]
            refine ⟨by simp [hdiv], fun i hi1 hi2 => ?_⟩
            by_cases hi : i < t / 2
            · simp [List.getElem_append_left, hi]
            · have hieq : i = t / 2 := by simp [hdiv] at hi1; omega
              subst hieq; simp [List.getElem_append_right]
          rw [hfr, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
          rfl
      · by_cases hmod : t % 2 = 0
        · have hmod_b : (t % 2 == 0) = true := beq_iff_eq.mpr hmod
          have hseqt : seq ⟨t, by omega⟩ = pairA ⟨t / 2, by omega⟩ := by simp [seq, hmod]
          simp [hmod_b, hseqt]
        · have hmod_b : (t % 2 == 0) = false := beq_false_of_ne hmod
          have htne : t ≠ 0 := by omega
          have hdiv : t / 2 = (t - 1) / 2 := by omega
          simp [hmod_b, htne, hdiv]
  have hm0 : m ≠ 0 := by omega
  rw [hamPathIP_eq_stepState hm0]
  have hfin := hfold_step (n - 1) le_rfl
  change (match (List.range (n - 1)).foldl (hamStepState (Sum.elim xL y))
      (some (⟨0, by omega⟩, false, false)) with
    | none => false
    | some (last, acc, prev) =>
      ((List.finRange n).all fun v => !Sum.elim xL y (Sum.inl (pmCell n ⟨n - 1, by omega⟩ v))) &&
        (if prev && y last then !acc else acc)) = permIP μ.val y
  rw [hfin]; dsimp only
  rw [hzeroLast, Bool.true_and, hseq_last]
  have hdiv : (n - 1) / 2 = m - 1 := by omega
  have hdiv2 : (n - 1 - 1) / 2 = m - 1 := by omega
  have hne0 : n - 1 ≠ 0 := by omega
  have hpair_last : pairA ⟨m - 1, by omega⟩ = ⟨n - 2, by omega⟩ := by
    have hne : m - 1 ≠ 0 := by omega
    simp [pairA, hne]
  have hlast_eq : (⟨n - 1, by omega⟩ : Fin n) = μ.val (pairA ⟨m - 1, by omega⟩) := by
    rw [hpair_last]; exact hlast.symm
  -- Final XOR equals `⨁_{t : Fin m} (y (pairA t) && y (μ (pairA t))) = permIP μ y`!
  have hstep_m :
      (if (if n - 1 = 0 then false else y (pairA ⟨(n - 1 - 1) / 2, by omega⟩)) &&
          y ⟨n - 1, by omega⟩ then
        !((List.finRange ((n - 1) / 2)).foldl (fun a j =>
          if y (pairA ⟨j.val, by have := j.isLt; omega⟩) &&
              y (μ.val (pairA ⟨j.val, by have := j.isLt; omega⟩)) then !a else a) false)
       else (List.finRange ((n - 1) / 2)).foldl (fun a j =>
          if y (pairA ⟨j.val, by have := j.isLt; omega⟩) &&
              y (μ.val (pairA ⟨j.val, by have := j.isLt; omega⟩)) then !a else a) false) =
      (List.finRange m).foldl (fun a t => if y (pairA t) && y (μ.val (pairA t)) then !a else a)
        false := by
    simp only [hne0, ↓reduceIte, hdiv2, hlast_eq]
    have hfr : List.finRange m =
        ((List.finRange ((n - 1) / 2)).map (Fin.castLE (by omega))) ++ [⟨m - 1, by omega⟩] := by
      rw [List.ext_getElem_iff]
      refine ⟨by simp [hdiv]; omega, fun i hi1 hi2 => ?_⟩
      by_cases hi : i < m - 1
      · simp [List.getElem_append_left, hdiv, hi]
      · have hieq : i = m - 1 := by simp at hi1; omega
        subst hieq; simp [List.getElem_append_right, hdiv]
    rw [hfr, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
    rfl
  rw [hstep_m]
  -- Show `(List.finRange m).foldl ... = permIP μ y` via parity of `countP` over `pairA`.
  let allPairs : List (Fin n × Fin n) :=
    (List.finRange n).flatMap fun v => (List.finRange n).map fun u => (u, v)
  let pTerm (p : Fin n × Fin n) : Bool :=
    if p.fst < p.snd then decide (μ.val p.fst = p.snd) && y p.fst && y p.snd else false
  have hperm_flat : permIP μ.val y =
      allPairs.foldl (fun a p => if pTerm p then !a else a) false := by
    dsimp only [permIP, allPairs]
    rw [List.foldl_flatMap]
    congr 1; funext acc v
    rw [List.foldl_map]
    congr 1; funext a u
    dsimp only [pTerm]
    by_cases h : u < v <;> simp [h]
  rw [hperm_flat, foldl_xor_eq_decide_countP, foldl_xor_eq_decide_countP]
  congr 1; congr 1; congr 1
  have hnd1 : allPairs.Nodup := nodup_finRange_pairs n
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _),
    ← List.toFinset_card_of_nodup (hnd1.filter _)]
  have hpairA_surj : ∀ u ∈ Small, ∃ t : Fin m, pairA t = u := by
    have hcard_im : (univ.image pairA).card = Small.card := by
      rw [Finset.card_image_of_injective univ hpairA_inj, Finset.card_univ, Fintype.card_fin,
        hSmall_card]
    have hsub : univ.image pairA ⊆ Small := fun u hu => by
      rcases Finset.mem_image.mp hu with ⟨t, _, rfl⟩; exact hpairA_mem t
    have heq : univ.image pairA = Small := Finset.eq_of_subset_of_card_le hsub hcard_im.ge
    intro u hu; rw [← heq] at hu; rcases Finset.mem_image.mp hu with ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
  refine Finset.card_bij (fun t _ => (pairA t, μ.val (pairA t))) (fun t ht => ?_)
    (fun t₁ _ t₂ _ h => hpairA_inj (Prod.mk.inj h).left) (fun p hp => ?_)
  · have hyy := (List.mem_filter.mp (List.mem_toFinset.mp ht)).right
    rw [List.mem_toFinset, List.mem_filter]
    refine ⟨by simp [allPairs], ?_⟩
    have hlt := (mem_filter.mp (hpairA_mem t)).right
    simp [pTerm, hlt, hyy]
  · have hc := (List.mem_filter.mp (List.mem_toFinset.mp hp)).right
    dsimp only [pTerm] at hc
    by_cases hlt : p.fst < p.snd
    · simp only [hlt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with ⟨⟨huv, hy1⟩, hy2⟩
      obtain ⟨t, ht⟩ := hpairA_surj p.fst (mem_filter.mpr ⟨mem_univ _, huv ▸ hlt⟩)
      refine ⟨t, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange _, by
        simp [ht, huv, hy1, hy2]⟩), Prod.ext ht (by rw [ht, huv])⟩
    · simp [hlt] at hc

/-- **All-`k` exponential separation between semantic read-once `NBP` (`NBP.IsSemanticReadK 1`) and
syntactic read-`k` `NBP ∪ coNBP`** (after Jukna 1995): `hamPathIP m` admits a polynomial-size
`NBP` with `IsSemanticReadK 1` (`wireCount ≤ 96 * m ^ 4 + 7`) while forcing
`2 ^ (m / (2600 * 4 ^ k) - 1) ≤ (P.wireCount + 1) ^ (4 * k ^ 2)` on every syntactic read-`k`
`NBP` computing either `hamPathIP m` or `!hamPathIP m` for all `k ≥ 1` and `m ≥ 2600 * 4 ^ k`. -/
theorem hamPathIP_semanticReadOne_nbp_vs_readK_nbp (m : ℕ) :
    (∃ (W : ℕ) (Q : NBP (Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m)) Bool W),
      Q.IsSemanticReadK 1 ∧ Q.wireCount ≤ 96 * m ^ 4 + 7 ∧
      ∀ w, Q.Accepts w ↔ hamPathIP m w = true) ∧
    (∀ {k V : ℕ} (b : Bool), 1 ≤ k → 2600 * 4 ^ k ≤ m →
      ∀ P : NBP (Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m)) Bool V,
        P.IsReadK k → (∀ w, P.Accepts w ↔ hamPathIP m w = b) →
        2 ^ (m / (2600 * 4 ^ k) - 1) ≤ (P.wireCount + 1) ^ (4 * k ^ 2)) := by
  refine ⟨hamPathIP_upper_bound m, fun {k V} b hk hm P hread hcomp => ?_⟩
  classical
  obtain ⟨h2k_pos, h4k_eq, h2m_ge, hs_ge⟩ :=
    readK_two_pow_setup (c := 325) hk (by decide) hm
  have hm2 : 2 ≤ m := by
    have : 4 ≤ 4 ^ k := by rw [h4k_eq]; nlinarith
    omega
  obtain ⟨feet, hfeet_len, hfeet_spec, hcover⟩ :=
    NBP.exists_right_balancedRectangle_cover_of_isReadK_two_pow P hk
      (fun l hl i => by convert hread l hl (Sum.inr i)) h2m_ge
  set s := (2 * m) / (16 * 2 ^ k)
  have hs_eq : s = m / (8 * 2 ^ k) := div_sixteen_mul_two_pow m k
  set m' := m - 2
  set s' := s - 4
  have hs'1 : 1 ≤ s' := by omega
  have hs'm' : s' ≤ m' := by
    have : s ≤ m / 16 := by
      rw [hs_eq]; exact Nat.div_le_div_left (by omega : 16 ≤ 8 * 2 ^ k) (by omega)
    omega
  -- Restrict each pair in `feet` to the inner `2 * m'` vertices `{2, …, 2 * m - 3}`.
  let shift (u : Fin (2 * m')) : Fin (2 * m) := ⟨u.val + 2, by have := u.isLt; omega⟩
  have hshift_inj : Function.Injective shift := fun u₁ u₂ h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp only [shift] at this; omega)
  let restrictSet (A : Finset (Fin (2 * m))) : Finset (Fin (2 * m')) :=
    univ.filter fun u => shift u ∈ A
  have hrestrict_card : ∀ A : Finset (Fin (2 * m)), A.card - 4 ≤ (restrictSet A).card := by
    intro A
    let e0 : Fin (2 * m) := ⟨0, by omega⟩
    let e1 : Fin (2 * m) := ⟨1, by omega⟩
    let e2 : Fin (2 * m) := ⟨2 * m - 2, by omega⟩
    let e3 : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
    let ends : Finset (Fin (2 * m)) := {e0, e1, e2, e3}
    have hends_card : ends.card ≤ 4 := by
      change ({e0, e1, e2, e3} : Finset (Fin (2 * m))).card ≤ 4
      have h1 := Finset.card_insert_le e0 ({e1, e2, e3} : Finset (Fin (2 * m)))
      have h2 := Finset.card_insert_le e1 ({e2, e3} : Finset (Fin (2 * m)))
      have h3 := Finset.card_insert_le e2 ({e3} : Finset (Fin (2 * m)))
      simp only [Finset.card_singleton] at h3; omega
    have hm'_eq : 2 * m' = 2 * m - 4 := by dsimp only [m']; omega
    have hsub : A \ ends ⊆ (restrictSet A).image shift := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      have hne0 : x.val ≠ 0 := fun h => hx.right (by simp [ends, e0, Fin.ext_iff, h])
      have hne1 : x.val ≠ 1 := fun h => hx.right (by simp [ends, e1, Fin.ext_iff, h])
      have hne2 : x.val ≠ 2 * m - 2 := fun h => hx.right (by simp [ends, e2, Fin.ext_iff, h])
      have hne3 : x.val ≠ 2 * m - 1 := fun h => hx.right (by simp [ends, e3, Fin.ext_iff, h])
      have hlt := x.isLt
      refine Finset.mem_image.mpr ⟨⟨x.val - 2, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · have : shift ⟨x.val - 2, by omega⟩ = x := Fin.ext (by dsimp only [shift]; omega)
        rw [this]; exact hx.left
      · exact Fin.ext (by dsimp only [shift]; omega)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hshift_inj] at hle
    have hsdiff := Finset.le_card_sdiff ends A
    omega
  let feet' : List (Finset (Fin (2 * m')) × Finset (Fin (2 * m'))) :=
    feet.map fun p => (restrictSet p.fst, restrictSet p.snd)
  have hfeet'_spec :
      ∀ p' ∈ feet', Disjoint p'.fst p'.snd ∧ s' ≤ p'.fst.card ∧ s' ≤ p'.snd.card := by
    intro p' hp'
    rcases List.mem_map.mp hp' with ⟨p, hp, rfl⟩
    obtain ⟨hdisj, hA, hB⟩ := hfeet_spec p hp
    refine ⟨Finset.disjoint_left.mpr fun u h1 h2 =>
      Finset.disjoint_left.mp hdisj (mem_filter.mp h1).right (mem_filter.mp h2).right,
      ?_, ?_⟩
    · have := hrestrict_card p.fst; dsimp only [s']; omega
    · have := hrestrict_card p.snd; dsimp only [s']; omega
  set T' := (s' + 1) / 2
  set K' := 76 * 2 ^ k
  set g' := T' / K'
  have hK'2 : 2 ≤ K' := by omega
  have hK's' : 8 * m' ≤ K' * s' := by
    have hlt : m < 8 * 2 ^ k * (s + 1) := by rw [hs_eq]; exact Nat.lt_mul_div_succ m (by positivity)
    have h1 : 8 * m' < 64 * 2 ^ k * (s + 1) := by
      have : 8 * (8 * 2 ^ k * (s + 1)) = 64 * 2 ^ k * (s + 1) := by ring
      omega
    have h2 : 64 * 2 ^ k * (s + 1) ≤ 76 * 2 ^ k * s' := by
      have hsub : 76 * 2 ^ k * s' + 76 * 2 ^ k * 4 = 76 * 2 ^ k * s := by
        dsimp only [s']; rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have h3 : 64 * 2 ^ k + 76 * 2 ^ k * 4 ≤ 12 * 2 ^ k * s := by
        calc 64 * 2 ^ k + 76 * 2 ^ k * 4 = 12 * 2 ^ k * 30 + 8 * 2 ^ k := by ring
          _ ≤ 12 * 2 ^ k * 31 := by omega
          _ ≤ 12 * 2 ^ k * s := Nat.mul_le_mul_left _ (by omega)
      have h4 : 64 * 2 ^ k * (s + 1) + 12 * 2 ^ k * s = 76 * 2 ^ k * s + 64 * 2 ^ k := by ring
      linarith
    dsimp only [K']; omega
  have h2g' : 2 ^ g' * (8 * m' - s') ^ T' ≤ (8 * m') ^ T' :=
    two_pow_mul_sub_pow_le hK'2 hK's' (Nat.div_mul_le_self T' K')
  set q := m / (2600 * 4 ^ k)
  have hq_ge1 : 1 ≤ q := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hm)
  have hT'q : 2 * K' * q ≤ T' := by
    have hmq : 2600 * 4 ^ k * q ≤ m := Nat.mul_div_le m _
    have hsq : 325 * 2 ^ k * q ≤ s := by
      rw [hs_eq]
      refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
      calc 325 * 2 ^ k * q * (8 * 2 ^ k) = 2600 * 4 ^ k * q := by rw [h4k_eq]; ring
        _ ≤ m := hmq
    have hs'q : 304 * 2 ^ k * q ≤ s' := by
      have : 4 ≤ 21 * 2 ^ k * q := by nlinarith
      have h325 : 304 * 2 ^ k * q + 21 * 2 ^ k * q = 325 * 2 ^ k * q := by ring
      dsimp only [s']; omega
    have h2K : 2 * (2 * K' * q) = 304 * 2 ^ k * q := by dsimp only [K']; ring
    dsimp only [T']; omega
  obtain ⟨hq_le_g'2, hrs'⟩ := readK_matching_params hK'2 hq_ge1 hT'q
  by_cases hbig : 2 ^ (g' / 2) ≤ feet.length
  · calc 2 ^ (q - 1) ≤ 2 ^ (g' / 2) := Nat.pow_le_pow_right two_pos (by omega)
      _ ≤ feet.length := hbig
      _ ≤ (P.wireCount + 1) ^ (4 * k ^ 2) := hfeet_len
  · push Not at hbig
    set r := g' / 2 + 1
    have hlen' : feet'.length * 2 ^ (r - 1) * (8 * m' - s') ^ T' < (8 * m') ^ T' := by
      rw [show feet'.length = feet.length from List.length_map _]
      exact feet_mul_sub_pow_lt (by omega) hbig h2g'
    obtain ⟨μ', hμ'_prop, hμ'_cross⟩ :=
      exists_perfectMatching_crossEdges_ge hs'1 hs'm' (Nat.succ_pos _) hrs' feet' hfeet'_spec hlen'
    -- Extend `μ'` on `Fin (2 * m')` to `μ : PerfMatch m` fixing `0 ↔ 1` and `(2m-2) ↔ (2m-1)`.
    have hm'_eq : 2 * m' = 2 * m - 4 := by dsimp only [m']; omega
    let extFn (u : Fin (2 * m)) : Fin (2 * m) :=
      if h0 : u.val = 0 then ⟨1, by omega⟩
      else if h1 : u.val = 1 then ⟨0, by omega⟩
      else if h2 : u.val = 2 * m - 2 then ⟨2 * m - 1, by omega⟩
      else if h3 : u.val = 2 * m - 1 then ⟨2 * m - 2, by omega⟩
      else shift (μ' ⟨u.val - 2, by have := u.isLt; omega⟩)
    have hext_invol : Function.Involutive extFn := fun u => by
      by_cases h0 : u.val = 0
      · have hu : extFn u = ⟨1, by omega⟩ := by dsimp only [extFn]; rw [dite_eq_left h0]
        rw [hu]; apply Fin.ext; dsimp only [extFn]; simp [h0]
      · by_cases h1 : u.val = 1
        · have hu : extFn u = ⟨0, by omega⟩ := by
            dsimp only [extFn]; rw [dite_eq_right h0, dite_eq_left h1]
          rw [hu]; apply Fin.ext; dsimp only [extFn]; simp [h1]
        · by_cases h2 : u.val = 2 * m - 2
          · have hu : extFn u = ⟨2 * m - 1, by omega⟩ := by
              dsimp only [extFn]; rw [dite_eq_right h0, dite_eq_right h1, dite_eq_left h2]
            rw [hu]
            have hne0 : 2 * m - 1 ≠ 0 := by omega
            have hne1 : 2 * m - 1 ≠ 1 := by omega
            have hne2 : 2 * m - 1 ≠ 2 * m - 2 := by omega
            apply Fin.ext; dsimp only [extFn]; simp [hne0, hne1, hne2, h2]
          · by_cases h3 : u.val = 2 * m - 1
            · have hu : extFn u = ⟨2 * m - 2, by omega⟩ := by
                dsimp only [extFn]
                rw [dite_eq_right h0, dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
              rw [hu]
              have hne0 : 2 * m - 2 ≠ 0 := by omega
              have hne1 : 2 * m - 2 ≠ 1 := by omega
              apply Fin.ext; dsimp only [extFn]; simp [hne0, hne1, h3]
            · have hu : extFn u = shift (μ' ⟨u.val - 2, by have := u.isLt; omega⟩) := by
                dsimp only [extFn]
                rw [dite_eq_right h0, dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]
              rw [hu]
              have hlt := (μ' ⟨u.val - 2, by have := u.isLt; omega⟩).isLt
              have hs0 : (shift (μ' ⟨u.val - 2, by have := u.isLt; omega⟩)).val ≠ 0 := by
                dsimp only [shift]; omega
              have hs1 : (shift (μ' ⟨u.val - 2, by have := u.isLt; omega⟩)).val ≠ 1 := by
                dsimp only [shift]; omega
              have hs2 : (shift (μ' ⟨u.val - 2, by have := u.isLt; omega⟩)).val ≠ 2 * m - 2 := by
                dsimp only [shift]; omega
              have hs3 : (shift (μ' ⟨u.val - 2, by have := u.isLt; omega⟩)).val ≠ 2 * m - 1 := by
                dsimp only [shift]; omega
              dsimp only [extFn]
              rw [dite_eq_right hs0, dite_eq_right hs1, dite_eq_right hs2, dite_eq_right hs3]
              have hsub : (⟨(shift (μ' ⟨u.val - 2, by have := u.isLt; omega⟩)).val - 2,
                  by dsimp only [shift]; omega⟩ : Fin (2 * m')) =
                  μ' ⟨u.val - 2, by have := u.isLt; omega⟩ := Fin.ext (by dsimp only [shift]; omega)
              rw [hsub, (hμ'_prop _).left]
              exact Fin.ext (by dsimp only [shift]; omega)
    have hext_ne : ∀ u, extFn u ≠ u := fun u => by
      dsimp only [extFn]
      split_ifs with h0 h1 h2 h3
      · intro h; have := congrArg Fin.val h; dsimp only at this; omega
      · intro h; have := congrArg Fin.val h; dsimp only at this; omega
      · intro h; have := congrArg Fin.val h; dsimp only at this; omega
      · intro h; have := congrArg Fin.val h; dsimp only at this; omega
      · intro h
        have hv := congrArg Fin.val h
        dsimp only [shift] at hv
        have heq : μ' ⟨u.val - 2, by have := u.isLt; omega⟩ =
            ⟨u.val - 2, by have := u.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
        exact (hμ'_prop _).right heq
    let μP : PerfMatch m := ⟨hext_invol.toPerm extFn, fun u => ⟨hext_invol u, hext_ne u⟩⟩
    have hμ01 : μP.val ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
      change extFn ⟨0, by omega⟩ = ⟨1, by omega⟩; simp [extFn]
    have hμlast : μP.val ⟨2 * m - 2, by omega⟩ = ⟨2 * m - 1, by omega⟩ := by
      change extFn ⟨2 * m - 2, by omega⟩ = ⟨2 * m - 1, by omega⟩
      have hne0 : 2 * m - 2 ≠ 0 := by omega
      have hne1 : 2 * m - 2 ≠ 1 := by omega
      simp [extFn, hne0, hne1]
    have hμ_shift : ∀ u : Fin (2 * m'), μP.val (shift u) = shift (μ' u) := fun u => by
      change extFn (shift u) = shift (μ' u)
      have hlt := u.isLt
      have hs0 : (shift u).val ≠ 0 := by dsimp only [shift]; omega
      have hs1 : (shift u).val ≠ 1 := by dsimp only [shift]; omega
      have hs2 : (shift u).val ≠ 2 * m - 2 := by dsimp only [shift]; omega
      have hs3 : (shift u).val ≠ 2 * m - 1 := by dsimp only [shift]; omega
      simp only [extFn, hs0, hs1, hs2, hs3, ↓reduceDIte]
      have hsub : (⟨(shift u).val - 2, by dsimp only [shift]; omega⟩ : Fin (2 * m')) = u :=
        Fin.ext (by dsimp only [shift]; omega)
      rw [hsub]
    obtain ⟨xL, hxL_eq⟩ := hamPathIP_of_path_perm hm2 μP hμ01 hμlast
    obtain ⟨cover, hcov_len, hcov_feet, hcov_sub, hcov_all⟩ := hcover xL
    have hcross_full : ∀ idx (hidx' : idx < feet.length),
        r ≤ #((feet[idx]).fst.filter fun u => μP.val u ∈ (feet[idx]).snd) := fun idx hidx' => by
      have hcr' := hμ'_cross (restrictSet (feet[idx]).fst, restrictSet (feet[idx]).snd)
        (List.mem_map.mpr ⟨feet[idx], List.getElem_mem hidx', rfl⟩)
      refine hcr'.trans ?_
      have hsub : ((restrictSet (feet[idx]).fst).filter fun u =>
          μ' u ∈ restrictSet (feet[idx]).snd).image shift ⊆
          (feet[idx]).fst.filter fun u => μP.val u ∈ (feet[idx]).snd := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
        rcases mem_filter.mp hu with ⟨huL, huR⟩
        rw [mem_filter]
        refine ⟨(mem_filter.mp huL).right, ?_⟩
        rw [hμ_shift u]
        exact (mem_filter.mp huR).right
      rw [← Finset.card_image_of_injective _ hshift_inj]
      exact Finset.card_le_card hsub
    exact (two_pow_sub_one_le_feet_of_permIP_cover (by omega) hq_ge1 (by omega) b (hamPathIP m) P
      hcomp feet μP xL hxL_eq hcross_full cover hcov_len hcov_feet hcov_sub hcov_all).trans
      hfeet_len

end Cslib.BranchingPrograms
