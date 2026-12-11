/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.Basic
public import CslibFrontier.Computability.BranchingProgram.ReadK
public import CslibFrontier.Computability.BranchingProgram.ReadOnce
public import CslibFrontier.Computability.Circuit.Boolean.BarringtonClass
public import CslibFrontier.Computability.Circuit.Boolean.Formula.Andreev
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment.RandomRestriction
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Combinatorics.Hoeffding
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random-Restriction Shrinkage and Average-Case Quadratic Andreev Bounds for Branching Programs

This module develops arbitrary partial-assignment restriction, exact random-restriction shrinkage
(`Γ_BP = 1`), Shannon counting, worst-case and average-case `Ω(N² / log² N)` Andreev lower bounds
for deterministic and read-once branching programs (`BranchingProgram`, `ReadOnceProgram`), and
exact compilation and depth bridges to De Morgan formulas and `NC¹`:

1. **Exact partial-assignment restriction with sink compression (`BranchingProgram.restrict`,
   `BranchingProgram.IsReadK.restrict`):** every query node reading a coordinate fixed by
   `ρ : PartialAssignment ι` is bypassed and removed, while all sinks merge into two canonical
   sinks (`false`, `true`). Hence `(P.restrict ρ).eval x = P.eval (ρ.fill x)`,
   `(P.restrict ρ).branchCount = P.branchCountIn ρ.free`,
   `(P.restrict ρ).size = P.branchCountIn ρ.free + 2`, and `BranchingProgram.IsReadK k` (including
   syntactic read-once `k = 1`) is closed under arbitrary restrictions. For oblivious layered
   read-once programs (`ReadOnceProgram L S Bool`), `ReadOnceProgram.restrict` compresses fixed
   layers into a program of identical state space `S` and reduced length `#ρ.free`.
2. **Exact De Morgan formula compilation (`Formula.toBranchingProgram`) and `FormulaDepth` / `NC¹`
   bridge:** polarity push-down compiles any De Morgan formula `F : Formula Boolean.signature n`
   into a deterministic branching program with exact query count `= F.leafSize`, exact size
   `= F.leafSize + 2`, and read-once preservation (`IsReadK 1`). This yields
   `bpQuerySize f ≤ formulaSize f ≤ 2 ^ formulaDepth f`, `FormulaPoly ⊆ BPPoly`, and
   `NC 1 ⊆ BPPoly`.
3. **Random-restriction shrinkage (`Γ_BP = 1`) and `parity` sharpness:**
   * Product `R_p` shrinkage (`rpExpect_branchCount_restrict`, `rpExpect_bpQuerySize_le`) and
     uniform fixed-`k` extension shrinkage (`sum_extensions_branchCount_restrict`,
     `exists_withFree_bpQuerySize_mul_le`).
   * Exact sharpness on `parity n` (`n ≤ bpQuerySize (parity n) ≤ 2 * n`,
     `mul_le_rpExpect_bpQuerySize_parity`), pinning `Γ_BP = 1`.
4. **Shannon counting and worst-case & average-case `Ω(ε² N² / log² N)` Andreev bounds:**
   * Sink-canonical counting (`card_bpQuerySize_le`) gives a pure-`ℕ` Shannon hard function
     (`exists_hard_function_bpQuerySize`: for `b ≥ 5`, `∃ h, 2 ^ b < 4 * b * bpQuerySize h`).
   * Under `1`-free-variable-per-block parity restriction, `blockQueryCount P t`
     depends only on `t` (independent of `h` and `z`). Selecting the minimum-query `t₀` gives:
     - **Worst-case** (`pow_two_le_mul_bpQuerySize_andreev_div`): for `b ≥ 5`, `m = 2 ^ b / b`,
       `N = 2 ^ b + b * m`, `N ^ 2 ≤ 32 * b ^ 2 * bpQuerySize (andreev b m)`.
     - **Average-case** (`sq_mul_two_pow_le_of_agree_andreev_bp`,
       `branchCount_ge_mul_sq_div_log_sq_of_agree_andreev`): avoiding any Markov `1 / ε` penalty
       yields quadratic `ε²` dependence, `ε ^ 2 * N ^ 2 / (96 * b ^ 2) ≤ P.branchCount` whenever
       `8 * (Real.log (2 / ε) + b) ≤ ε ^ 2 * 2 ^ b`.

## Main definitions

* `Cslib.BranchingPrograms.BranchingProgram.branchCount`,
  `Cslib.BranchingPrograms.BranchingProgram.branchCountIn`: query-node counts of a branching
  program.
* `Cslib.BranchingPrograms.BranchingProgram.restrict`,
  `Cslib.BranchingPrograms.BranchingProgram.flipCoords`: arbitrary partial-assignment restriction
  and coordinate-polarity flipping on deterministic branching programs.
* `Cslib.BranchingPrograms.ReadOnceProgram.restrict`: length-reducing partial-assignment
  restriction of an oblivious layered read-once branching program.
* `Cslib.Circuits.Formula.toBranchingProgram`: exact leaf-size-preserving compilation of De Morgan
  formulas to deterministic branching programs.
* `Cslib.BranchingPrograms.bpQuerySize`, `Cslib.BranchingPrograms.BPPoly`: semantic
  branching-program query complexity and the nonuniform polynomial-size class.
* `Cslib.BranchingPrograms.blockQueryCount`: number of query nodes reading the `b` selected
  Andreev block coordinates `andreevBlockVar b m j (t j)`.

## Main results

* `Cslib.BranchingPrograms.BranchingProgram.eval_restrict`,
  `Cslib.BranchingPrograms.BranchingProgram.branchCount_restrict`,
  `Cslib.BranchingPrograms.BranchingProgram.size_restrict`,
  `Cslib.BranchingPrograms.BranchingProgram.IsReadK.restrict`
* `Cslib.BranchingPrograms.ReadOnceProgram.eval_restrict`
* `Cslib.Circuits.Formula.eval_toBranchingProgram`,
  `Cslib.Circuits.Formula.branchCount_toBranchingProgram`,
  `Cslib.Circuits.Formula.isReadK_one_toBranchingProgram`
* `Cslib.BranchingPrograms.bpQuerySize_le_formulaSize`,
  `Cslib.BranchingPrograms.clog_bpQuerySize_le_formulaDepth`,
  `Cslib.BranchingPrograms.NC_one_subset_BPPoly`
* `Cslib.BranchingPrograms.rpExpect_branchCount_restrict`,
  `Cslib.BranchingPrograms.rpExpect_bpQuerySize_le`,
  `Cslib.BranchingPrograms.sum_extensions_branchCount_restrict`,
  `Cslib.BranchingPrograms.exists_withFree_bpQuerySize_mul_le`,
  `Cslib.BranchingPrograms.mul_le_rpExpect_bpQuerySize_parity`
* `Cslib.BranchingPrograms.card_bpQuerySize_le`,
  `Cslib.BranchingPrograms.exists_hard_function_bpQuerySize`,
  `Cslib.BranchingPrograms.bpQuerySize_mul_le_bpQuerySize_andreev`,
  `Cslib.BranchingPrograms.pow_two_le_mul_bpQuerySize_andreev_div`,
  `Cslib.BranchingPrograms.sq_mul_two_pow_le_of_agree_andreev_bp`,
  `Cslib.BranchingPrograms.branchCount_ge_mul_sq_div_log_sq_of_agree_andreev`

## References

* [A. E. Andreev, *On a Method for Obtaining More Than Quadratic Effective Lower Bounds for the
  Complexity of π-Schemes*][Andreev1987]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Ch. 6 & 15][Jukna2012]
* [B. A. Subbotovskaya, *Realizations of linear functions by formulas*][Subbotovskaya1961]
* [P. M. Spira, *On time-hardware complexity tradeoffs for Boolean functions*][Spira1971]
* [W. Hoeffding, *Probability inequalities for sums of bounded random variables*][Hoeffding1963]
-/

public section

namespace Cslib.BranchingPrograms

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Finset Function

/-! ### Section 1: Query-Node Counting and Arbitrary Partial-Assignment Restriction -/

namespace BranchingProgram

variable {ι κ α : Type*}

namespace Nodes

/-- Number of query (`.branch`) nodes in a topological branching-program node table. -/
@[expose] def branchCount : {k : ℕ} → Nodes ι α k → ℕ
  | _, .empty => 0
  | _, .node P (.sink _) => P.branchCount
  | _, .node P (.branch _ _) => P.branchCount + 1

/-- Number of query (`.branch`) nodes reading a coordinate in `S`. -/
@[expose] def branchCountIn [DecidableEq ι] (S : Finset ι) : {k : ℕ} → Nodes ι α k → ℕ
  | _, .empty => 0
  | _, .node P (.sink _) => P.branchCountIn S
  | _, .node P (.branch i _) => P.branchCountIn S + if i ∈ S then 1 else 0

theorem branchCount_le_size : ∀ {k : ℕ} (P : Nodes ι α k), P.branchCount ≤ k
  | _, .empty => le_rfl
  | _, .node P (.sink _) => (branchCount_le_size P).trans (Nat.le_succ _)
  | _, .node P (.branch _ _) => Nat.succ_le_succ (branchCount_le_size P)

theorem branchCountIn_le_branchCount [DecidableEq ι] (S : Finset ι) :
    ∀ {k : ℕ} (P : Nodes ι α k), P.branchCountIn S ≤ P.branchCount
  | _, .empty => le_rfl
  | _, .node P (.sink _) => branchCountIn_le_branchCount S P
  | _, .node P (.branch _ _) => by
    simp only [branchCountIn, branchCount]
    have ih := branchCountIn_le_branchCount S P
    split_ifs <;> omega

theorem branchCountIn_univ [DecidableEq ι] [Fintype ι] :
    ∀ {k : ℕ} (P : Nodes ι α k), P.branchCountIn univ = P.branchCount
  | _, .empty => rfl
  | _, .node P (.sink _) => branchCountIn_univ P
  | _, .node P (.branch _ _) => by simp [branchCountIn, branchCount, branchCountIn_univ P]

theorem branchCountIn_eq_sum [DecidableEq ι] (S : Finset ι) :
    ∀ {k : ℕ} (P : Nodes ι α k), P.branchCountIn S = ∑ i ∈ S, P.branchCountIn {i}
  | _, .empty => by simp [branchCountIn]
  | _, .node P (.sink _) => branchCountIn_eq_sum S P
  | _, .node P (.branch j _) => by
    simp only [branchCountIn, branchCountIn_eq_sum S P, Finset.sum_add_distrib, mem_singleton]
    congr 1
    by_cases hj : j ∈ S
    · simp [hj]
    · simp [hj]

theorem branchCount_eq_sum [DecidableEq ι] [Fintype ι] {k : ℕ} (P : Nodes ι α k) :
    P.branchCount = ∑ i : ι, P.branchCountIn {i} := by
  rw [← branchCountIn_univ, branchCountIn_eq_sum]

@[simp] theorem branchCount_rename (f : ι → κ) :
    ∀ {k : ℕ} (P : Nodes ι α k), (P.rename f).branchCount = P.branchCount
  | _, .empty => rfl
  | _, .node P (.sink _) => branchCount_rename f P
  | _, .node P (.branch _ _) => by
    simp [Nodes.rename, Step.rename, branchCount, branchCount_rename f P]

/-- Every coordinate appears along any syntactic sink walk at most as many times as its query-node
count in the topological table. -/
theorem count_le_branchCountIn_of_hasSinkWalk [DecidableEq ι] :
    ∀ {k : ℕ} (P : Nodes ι α k) (v : Fin k) (l : List (ι × α)),
      P.HasSinkWalk v l → ∀ i : ι, (l.map Prod.fst).count i ≤ P.branchCountIn {i}
  | _, .empty, v, _, _, _ => v.elim0
  | _, .node P (.sink _), v, l, hwalk, i => by
    induction v using Fin.lastCases with
    | last =>
      simp only [HasSinkWalk, Fin.lastCases_last] at hwalk
      subst hwalk
      simp [branchCountIn]
    | cast u =>
      simp only [HasSinkWalk, Fin.lastCases_castSucc] at hwalk
      exact count_le_branchCountIn_of_hasSinkWalk P u l hwalk i
  | _, .node P (.branch j next), v, l, hwalk, i => by
    induction v using Fin.lastCases with
    | last =>
      simp only [HasSinkWalk, Fin.lastCases_last] at hwalk
      obtain ⟨a, l', rfl, hwalk'⟩ := hwalk
      have ih := count_le_branchCountIn_of_hasSinkWalk P (next a) l' hwalk' i
      simp only [List.map_cons, List.count_cons, branchCountIn, mem_singleton, beq_iff_eq]
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte]; omega
      · simp only [hji, ↓reduceIte, add_zero]; exact ih
    | cast u =>
      simp only [HasSinkWalk, Fin.lastCases_castSucc] at hwalk
      have ih := count_le_branchCountIn_of_hasSinkWalk P u l hwalk i
      simp only [branchCountIn]
      omega

/-- Flipping coordinate polarities `s : ι → Bool` in a Boolean branching-program table. -/
@[expose] def flipCoords (s : ι → Bool) : {k : ℕ} → Nodes ι Bool k → Nodes ι Bool k
  | _, .empty => .empty
  | _, .node P (.sink b) => .node (P.flipCoords s) (.sink b)
  | _, .node P (.branch i next) => .node (P.flipCoords s) (.branch i fun a => next (a ^^ s i))

@[simp] theorem eval_flipCoords (s : ι → Bool) (x : ι → Bool) :
    ∀ {k : ℕ} (P : Nodes ι Bool k) (v : Fin k),
      (P.flipCoords s).eval x v = P.eval (fun i => x i ^^ s i) v
  | _, .empty, v => v.elim0
  | _, .node P (.sink _), v => by
    induction v using Fin.lastCases with
    | last => simp [flipCoords]
    | cast u => simp [flipCoords, eval_flipCoords s x P u]
  | _, .node P (.branch _ _), v => by
    induction v using Fin.lastCases with
    | last => simp [flipCoords, eval_flipCoords s x P]
    | cast u => simp [flipCoords, eval_flipCoords s x P u]

@[simp] theorem branchCount_flipCoords (s : ι → Bool) :
    ∀ {k : ℕ} (P : Nodes ι Bool k), (P.flipCoords s).branchCount = P.branchCount
  | _, .empty => rfl
  | _, .node P (.sink _) => branchCount_flipCoords s P
  | _, .node P (.branch _ _) => by simp [flipCoords, branchCount, branchCount_flipCoords s P]

/-- Canonical two-sink base table: node `0` returns `false` and node `1` returns `true`. -/
private def sinkBase (ι : Type*) : Nodes ι Bool 2 :=
  .node (.node .empty (.sink false)) (.sink true)

private theorem branchCount_sinkBase : (sinkBase ι).branchCount = 0 := rfl

private theorem branchCountIn_sinkBase [DecidableEq ι] (S : Finset ι) :
    (sinkBase ι).branchCountIn S = 0 := rfl

/-- The index of the canonical sink for `b : Bool` inside any table of length `m + 2`. -/
private def sinkIdx {m : ℕ} (b : Bool) : Fin (m + 2) :=
  if b then ⟨1, by omega⟩ else ⟨0, by omega⟩

private theorem eval_sinkBase_sinkIdx (x : ι → Bool) (b : Bool) :
    (sinkBase ι).eval x (sinkIdx b) = b := by
  cases b <;> rfl

/-- Recursive partial-assignment restriction on `Nodes ι Bool k` with simultaneous two-sink
compression: every node querying a fixed coordinate (`ρ i = some b`) is bypassed and removed,
leaving a table of exact size `m + 2` (with `m = P.branchCountIn ρ.free` when `ι` is finite). -/
private def restrictAux (ρ : PartialAssignment ι) :
    {k : ℕ} → Nodes ι Bool k → (m : ℕ) × Nodes ι Bool (m + 2) × (Fin k → Fin (m + 2))
  | _, .empty => ⟨0, sinkBase ι, Fin.elim0⟩
  | _, .node P (.sink b) =>
    let ⟨m, Q, idx⟩ := P.restrictAux ρ
    ⟨m, Q, Fin.lastCases (sinkIdx b) idx⟩
  | _, .node P (.branch i next) =>
    let ⟨m, Q, idx⟩ := P.restrictAux ρ
    match ρ i with
    | some b => ⟨m, Q, Fin.lastCases (idx (next b)) idx⟩
    | none =>
      ⟨m + 1, Q.node (.branch i fun a => idx (next a)),
        Fin.lastCases (Fin.last (m + 2)) fun u => (idx u).castSucc⟩

private theorem restrictAux_spec (ρ : PartialAssignment ι) :
    ∀ {k : ℕ} (P : Nodes ι Bool k),
      let r := P.restrictAux ρ
      r.2.1.branchCount = r.1 ∧
      (∀ x b, r.2.1.eval x (sinkIdx b) = b) ∧
      (∀ x v, r.2.1.eval x (r.2.2 v) = P.eval (ρ.fill x) v)
  | _, .empty => ⟨rfl, fun x b => eval_sinkBase_sinkIdx x b, fun _ v => v.elim0⟩
  | _, .node P (.sink b) => by
    have ih := restrictAux_spec ρ P
    dsimp only [restrictAux]
    refine ⟨ih.1, ih.2.1, fun x v => ?_⟩
    induction v using Fin.lastCases with
    | last => simp [ih.2.1]
    | cast u => simp [ih.2.2]
  | _, .node P (.branch i next) => by
    have ih := restrictAux_spec ρ P
    dsimp only [restrictAux]
    cases hρ : ρ i with
    | some b =>
      refine ⟨ih.1, ih.2.1, fun x v => ?_⟩
      induction v using Fin.lastCases with
      | last => simp [PartialAssignment.fill_of_eq_some hρ, ih.2.2]
      | cast u => simp [ih.2.2]
    | none =>
      refine ⟨by simp [branchCount, ih.1], fun x b => ?_, fun x v => ?_⟩
      · have hs : (sinkIdx (m := (P.restrictAux ρ).1 + 1) b) =
            (sinkIdx (m := (P.restrictAux ρ).1) b).castSucc := by
          cases b <;> rfl
        rw [hs, eval_node_castSucc]
        exact ih.2.1 x b
      · induction v using Fin.lastCases with
        | last =>
          simp only [Fin.lastCases_last, eval_node_last_branch,
            PartialAssignment.fill_of_eq_none hρ]
          exact ih.2.2 x (next (x i))
        | cast u =>
          simp only [Fin.lastCases_castSucc, eval_node_castSucc]
          exact ih.2.2 x u

private theorem restrictAux_fst_eq_branchCountIn [DecidableEq ι] [Fintype ι]
    (ρ : PartialAssignment ι) :
    ∀ {k : ℕ} (P : Nodes ι Bool k), (P.restrictAux ρ).1 = P.branchCountIn ρ.free
  | _, .empty => rfl
  | _, .node P (.sink _) => restrictAux_fst_eq_branchCountIn ρ P
  | _, .node P (.branch i _) => by
    have ih := restrictAux_fst_eq_branchCountIn ρ P
    dsimp only [restrictAux, branchCountIn]
    cases hρ : ρ i with
    | some b =>
      have hi : i ∉ ρ.free := by simp [PartialAssignment.mem_free, hρ]
      simp [hi, ih]
    | none =>
      have hi : i ∈ ρ.free := by simp [PartialAssignment.mem_free, hρ]
      simp [hi, ih]

private theorem restrictAux_hasSinkWalk_sublist (ρ : PartialAssignment ι) :
    ∀ {k : ℕ} (P : Nodes ι Bool k),
      let r := P.restrictAux ρ
      (∀ b l, r.2.1.HasSinkWalk (sinkIdx b) l → l = []) ∧
      (∀ v l, r.2.1.HasSinkWalk (r.2.2 v) l → ∃ l₀, P.HasSinkWalk v l₀ ∧ l.Sublist l₀)
  | _, .empty => by
    refine ⟨fun b l h => ?_, fun v => v.elim0⟩
    cases b
    · exact h
    · exact h
  | _, .node P (.sink b) => by
    have ih := restrictAux_hasSinkWalk_sublist ρ P
    dsimp only [restrictAux]
    refine ⟨ih.1, fun v l h => ?_⟩
    induction v using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last] at h
      obtain rfl := ih.1 b l h
      exact ⟨[], by simp [HasSinkWalk], List.Sublist.slnil⟩
    | cast u =>
      simp only [Fin.lastCases_castSucc] at h
      obtain ⟨l₀, hw, hsub⟩ := ih.2 u l h
      exact ⟨l₀, by simpa [HasSinkWalk] using hw, hsub⟩
  | _, .node P (.branch i next) => by
    have ih := restrictAux_hasSinkWalk_sublist ρ P
    dsimp only [restrictAux]
    cases hρ : ρ i with
    | some b =>
      refine ⟨ih.1, fun v l h => ?_⟩
      induction v using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last] at h
        obtain ⟨l₀, hw, hsub⟩ := ih.2 (next b) l h
        exact ⟨(i, b) :: l₀, by simp only [HasSinkWalk, Fin.lastCases_last]; exact ⟨b, l₀, rfl, hw⟩,
          hsub.cons (i, b)⟩
      | cast u =>
        simp only [Fin.lastCases_castSucc] at h
        obtain ⟨l₀, hw, hsub⟩ := ih.2 u l h
        exact ⟨l₀, by simpa [HasSinkWalk] using hw, hsub⟩
    | none =>
      refine ⟨fun b l h => ?_, fun v l h => ?_⟩
      · have hs : (sinkIdx (m := (P.restrictAux ρ).1 + 1) b) =
            (sinkIdx (m := (P.restrictAux ρ).1) b).castSucc := by
          cases b <;> rfl
        rw [hs] at h
        simp only [HasSinkWalk, Fin.lastCases_castSucc] at h
        exact ih.1 b l h
      · induction v using Fin.lastCases with
        | last =>
          simp only [Fin.lastCases_last, HasSinkWalk] at h
          obtain ⟨a, l', rfl, hw'⟩ := h
          obtain ⟨l₀, hw₀, hsub⟩ := ih.2 (next a) l' hw'
          exact ⟨(i, a) :: l₀,
            by simp only [HasSinkWalk, Fin.lastCases_last]; exact ⟨a, l₀, rfl, hw₀⟩,
            hsub.cons_cons (i, a)⟩
        | cast u =>
          simp only [Fin.lastCases_castSucc, HasSinkWalk] at h
          obtain ⟨l₀, hw₀, hsub⟩ := ih.2 u l h
          exact ⟨l₀, by simpa [HasSinkWalk] using hw₀, hsub⟩

end Nodes

/-- Number of query (`.branch`) nodes in `P`. -/
@[expose] def branchCount (P : BranchingProgram ι α) : ℕ := P.nodes.branchCount

/-- Number of query (`.branch`) nodes in `P` reading a coordinate in `S`. -/
@[expose] def branchCountIn [DecidableEq ι] (S : Finset ι) (P : BranchingProgram ι α) : ℕ :=
  P.nodes.branchCountIn S

theorem branchCount_le_size (P : BranchingProgram ι α) : P.branchCount ≤ P.size :=
  P.nodes.branchCount_le_size

theorem branchCountIn_le_branchCount [DecidableEq ι] (S : Finset ι) (P : BranchingProgram ι α) :
    P.branchCountIn S ≤ P.branchCount :=
  P.nodes.branchCountIn_le_branchCount S

theorem branchCountIn_eq_sum [DecidableEq ι] (S : Finset ι) (P : BranchingProgram ι α) :
    P.branchCountIn S = ∑ i ∈ S, P.branchCountIn {i} :=
  P.nodes.branchCountIn_eq_sum S

theorem branchCount_eq_sum [DecidableEq ι] [Fintype ι] (P : BranchingProgram ι α) :
    P.branchCount = ∑ i : ι, P.branchCountIn {i} :=
  P.nodes.branchCount_eq_sum

@[simp] theorem branchCount_rename (f : ι → κ) (P : BranchingProgram ι α) :
    (P.rename f).branchCount = P.branchCount :=
  P.nodes.branchCount_rename f

/-- Flipping coordinate polarities `s : ι → Bool` in `P`. -/
@[expose] def flipCoords (s : ι → Bool) (P : BranchingProgram ι Bool) :
    BranchingProgram ι Bool where
  nodes := P.nodes.flipCoords s
  start := P.start

@[simp] theorem eval_flipCoords (s : ι → Bool) (P : BranchingProgram ι Bool) (x : ι → Bool) :
    (P.flipCoords s).eval x = P.eval (fun i => x i ^^ s i) :=
  P.nodes.eval_flipCoords s x P.start

@[simp] theorem branchCount_flipCoords (s : ι → Bool) (P : BranchingProgram ι Bool) :
    (P.flipCoords s).branchCount = P.branchCount :=
  P.nodes.branchCount_flipCoords s

/-- Restricting a Boolean branching program `P` by an arbitrary partial assignment `ρ`, eliminating
every query node whose coordinate is fixed by `ρ` and merging all sinks into two canonical sinks. -/
def restrict (P : BranchingProgram ι Bool) (ρ : PartialAssignment ι) : BranchingProgram ι Bool :=
  let ⟨_, nodes, idx⟩ := P.nodes.restrictAux ρ
  { nodes := nodes, start := idx P.start }

/-- Restricting `P` by `ρ` evaluates on `ρ.fill x`. -/
@[simp] theorem eval_restrict (P : BranchingProgram ι Bool) (ρ : PartialAssignment ι)
    (x : ι → Bool) : (P.restrict ρ).eval x = P.eval (ρ.fill x) :=
  (P.nodes.restrictAux_spec ρ).2.2 x P.start

/-- Exact query-node elimination: only query nodes on free coordinates of `ρ` survive. -/
@[simp] theorem branchCount_restrict [DecidableEq ι] [Fintype ι]
    (P : BranchingProgram ι Bool) (ρ : PartialAssignment ι) :
    (P.restrict ρ).branchCount = P.branchCountIn ρ.free := by
  change (P.nodes.restrictAux ρ).2.1.branchCount = P.nodes.branchCountIn ρ.free
  rw [(P.nodes.restrictAux_spec ρ).1, P.nodes.restrictAux_fst_eq_branchCountIn ρ]

/-- Exact size after restriction: surviving query nodes plus the two canonical sinks. -/
@[simp] theorem size_restrict [DecidableEq ι] [Fintype ι]
    (P : BranchingProgram ι Bool) (ρ : PartialAssignment ι) :
    (P.restrict ρ).size = P.branchCountIn ρ.free + 2 := by
  change (P.nodes.restrictAux ρ).1 + 2 = P.nodes.branchCountIn ρ.free + 2
  rw [P.nodes.restrictAux_fst_eq_branchCountIn ρ]

/-- Syntactic read-`k`-times branching programs (in particular read-once, `k = 1`) are closed
under arbitrary partial-assignment restriction. -/
theorem IsReadK.restrict [DecidableEq ι] {k : ℕ} {P : BranchingProgram ι Bool}
    (hP : P.IsReadK k) (ρ : PartialAssignment ι) : (P.restrict ρ).IsReadK k := by
  intro l hwalk i
  obtain ⟨l₀, hwalk₀, hsub⟩ := (P.nodes.restrictAux_hasSinkWalk_sublist ρ).2 P.start l hwalk
  exact ((hsub.map Prod.fst).count_le i).trans (hP l₀ hwalk₀ i)

/-- Every coordinate appearing at most `k` times in `P` guarantees `P.IsReadK k`. -/
theorem isReadK_of_branchCountIn_le [DecidableEq ι] {k : ℕ} (P : BranchingProgram ι α)
    (h : ∀ i : ι, P.branchCountIn {i} ≤ k) : P.IsReadK k :=
  fun l hwalk i => (P.nodes.count_le_branchCountIn_of_hasSinkWalk P.start l hwalk i).trans (h i)

end BranchingProgram

/-! ### Section 2: Length-Reducing Restriction of Oblivious Read-Once Branching Programs -/

namespace ReadOnceProgram

/-- Fold a transition schedule over a half-open interval of layers `[a, b)`, executing fixed steps
according to `ρ`. -/
private def runFixed {L : ℕ} {S : Type*} (P : ReadOnceProgram L S Bool)
    (ρ : PartialAssignment (Fin L)) (a b : ℕ) (s : S) : S :=
  (List.range (b - a)).foldl
    (fun st d =>
      if h : a + d < L then
        match ρ ⟨a + d, h⟩ with
        | some bit => P.step ⟨a + d, h⟩ st bit
        | none => st
      else st)
    s

private theorem runFixed_eq_foldl {L : ℕ} {S : Type*} (P : ReadOnceProgram L S Bool)
    (ρ : PartialAssignment (Fin L)) (x : Fin L → Bool) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ L)
    (hfixed : ∀ k : Fin L, a ≤ k.val → k.val < b → ρ k ≠ none) (s : S) :
    runFixed P ρ a b s =
      (List.range (b - a)).foldl
        (fun st d =>
          if h : a + d < L then P.step ⟨a + d, h⟩ st (ρ.fill x ⟨a + d, h⟩) else st)
        s := by
  unfold runFixed
  have hcongr : ∀ d ∈ List.range (b - a), ∀ st,
      (if h : a + d < L then
        match ρ ⟨a + d, h⟩ with
        | some bit => P.step ⟨a + d, h⟩ st bit
        | none => st
      else st) =
      (if h : a + d < L then P.step ⟨a + d, h⟩ st (ρ.fill x ⟨a + d, h⟩) else st) := by
    intro d hd st
    rw [List.mem_range] at hd
    have hlt : a + d < L := by omega
    simp only [hlt, ↓reduceDIte]
    cases hρ : ρ ⟨a + d, hlt⟩ with
    | none =>
      exact absurd hρ (hfixed ⟨a + d, hlt⟩ (Nat.le_add_right a d) (by dsimp; omega))
    | some bit => simp [PartialAssignment.fill_of_eq_some hρ]
  generalize List.range (b - a) = l at hcongr ⊢
  induction l generalizing s with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.foldl_cons]
    rw [hcongr d (List.mem_cons_self ..) s]
    exact ih _ (fun d' hd' => hcongr d' (List.mem_cons_of_mem _ hd'))

/-- Restricting an oblivious layered read-once branching program `P : ReadOnceProgram L S Bool` by
`ρ : PartialAssignment (Fin L)` collapses every fixed layer into the surrounding transitions,
yielding a `ReadOnceProgram (#ρ.free) S Bool` of identical state space `S` and reduced length
`#ρ.free`. -/
def restrict {L : ℕ} {S : Type*} (P : ReadOnceProgram L S Bool)
    (ρ : PartialAssignment (Fin L)) : ReadOnceProgram (#ρ.free) S Bool :=
  let emb : Fin (#ρ.free) ↪o Fin L := ρ.free.orderEmbOfFin rfl
  if h0 : #ρ.free = 0 then
    { start := runFixed P ρ 0 L P.start
      step := fun i => absurd i.isLt (by omega)
      accept := P.accept }
  else
    { start := runFixed P ρ 0 (emb ⟨0, Nat.pos_of_ne_zero h0⟩).val P.start
      step := fun i s bit =>
        let cur := emb i
        let s' := P.step cur s bit
        if hlast : i.val + 1 < #ρ.free then
          runFixed P ρ (cur.val + 1) (emb ⟨i.val + 1, hlast⟩).val s'
        else
          runFixed P ρ (cur.val + 1) L s'
      accept := P.accept }

/-- Evaluating `P.restrict ρ` on the free-coordinate projection `x ∘ ρ.free.orderEmbOfFin rfl`
agrees identically with evaluating `P` on `ρ.fill x`. -/
theorem eval_restrict {L : ℕ} {S : Type*} (P : ReadOnceProgram L S Bool)
    (ρ : PartialAssignment (Fin L)) (x : Fin L → Bool) :
    (P.restrict ρ).eval (fun i => x (ρ.free.orderEmbOfFin rfl i)) = P.eval (ρ.fill x) := by
  set emb : Fin (#ρ.free) ↪o Fin L := ρ.free.orderEmbOfFin rfl
  let runTo (m : ℕ) : S :=
    (List.range m).foldl
      (fun st d => if h : d < L then P.step ⟨d, h⟩ st (ρ.fill x ⟨d, h⟩) else st) P.start
  have hfinal_eq : ∀ (m : ℕ) (hm : m ≤ L),
      runTo m = Fin.foldl m (fun st i => P.step ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ st
        (ρ.fill x ⟨i.val, lt_of_lt_of_le i.isLt hm⟩)) P.start := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      dsimp only [runTo] at ih ⊢
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Fin.foldl_succ_last, ih (Nat.le_of_succ_le hm)]
      have hm' : m < L := hm
      simp only [hm', ↓reduceDIte, Fin.val_last, Fin.val_castSucc]
  have hfixed_between : ∀ a b, (∀ j : Fin (#ρ.free), ¬ (a ≤ (emb j).val ∧ (emb j).val < b)) →
      ∀ k : Fin L, a ≤ k.val → k.val < b → ρ k ≠ none := by
    intro a b hno k hak hkb hnone
    have hkmem : k ∈ ρ.free := by simp [PartialAssignment.mem_free, hnone]
    have hrange : k ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hkmem
    obtain ⟨j, hj⟩ := hrange
    exact hno j ⟨hj ▸ hak, hj ▸ hkb⟩
  have haccept : (P.restrict ρ).accept = P.accept := by
    unfold restrict; split_ifs <;> rfl
  unfold ReadOnceProgram.eval
  rw [haccept]
  congr 1
  by_cases h0 : #ρ.free = 0
  · have hempty : ρ.free = ∅ := Finset.card_eq_zero.mp h0
    have hnone_all : ∀ k : Fin L, 0 ≤ k.val → k.val < L → ρ k ≠ none := by
      intro k _ _ hnone
      have : k ∈ ρ.free := by simp [PartialAssignment.mem_free, hnone]
      simp [hempty] at this
    have hstart : (P.restrict ρ).start = runFixed P ρ 0 L P.start := by
      simp [restrict, h0]
    have hfold0 : ∀ (n : ℕ) (_ : n = 0) (f : S → Fin n → S) (s : S), Fin.foldl n f s = s := by
      rintro _ rfl _ _; rfl
    unfold ReadOnceProgram.finalState
    rw [hfold0 (#ρ.free) h0, hstart, runFixed_eq_foldl P ρ x (Nat.zero_le L) le_rfl hnone_all]
    simpa [runTo, Nat.sub_zero] using hfinal_eq L le_rfl
  · have hkpos : 0 < #ρ.free := Nat.pos_of_ne_zero h0
    have hinv : ∀ (r : ℕ) (hr : r ≤ #ρ.free),
        Fin.foldl r
          (fun s (i : Fin r) =>
            (P.restrict ρ).step ⟨i.val, lt_of_lt_of_le i.isLt hr⟩ s
              (x (emb ⟨i.val, lt_of_lt_of_le i.isLt hr⟩)))
          (P.restrict ρ).start =
        if hlt : r < #ρ.free then runTo (emb ⟨r, hlt⟩).val else runTo L := by
      intro r hr
      induction r with
      | zero =>
        simp only [Fin.foldl_zero, hkpos, ↓reduceDIte]
        have hstart : (P.restrict ρ).start = runFixed P ρ 0 (emb ⟨0, hkpos⟩).val P.start := by
          unfold restrict; simp only [h0, ↓reduceDIte]; rfl
        have hno : ∀ j : Fin (#ρ.free),
            ¬ (0 ≤ (emb j).val ∧ (emb j).val < (emb ⟨0, hkpos⟩).val) := by
          intro j ⟨_, hlt⟩
          have hle : (⟨0, hkpos⟩ : Fin (#ρ.free)) ≤ j := Nat.zero_le j.val
          have hmono := emb.monotone hle
          change (emb ⟨0, hkpos⟩).val ≤ (emb j).val at hmono
          omega
        rw [hstart, runFixed_eq_foldl P ρ x (Nat.zero_le _) (emb ⟨0, hkpos⟩).isLt.le
          (hfixed_between _ _ hno)]
        simp [runTo]
      | succ r ih =>
        have hr_lt : r < #ρ.free := lt_of_lt_of_le (Nat.lt_succ_self r) hr
        rw [Fin.foldl_succ_last]
        have ih' := ih (Nat.le_of_succ_le hr)
        simp only [hr_lt, ↓reduceDIte] at ih'
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih']
        set cur := emb ⟨r, hr_lt⟩
        have hcur_free : ρ cur = none := by
          have : cur ∈ ρ.free := Finset.orderEmbOfFin_mem ρ.free rfl ⟨r, hr_lt⟩
          simpa [PartialAssignment.mem_free] using this
        have hstep_cur : P.step cur (runTo cur.val) (x cur) = runTo (cur.val + 1) := by
          dsimp only [runTo]
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          simp only [cur.isLt, ↓reduceDIte, PartialAssignment.fill_of_eq_none hcur_free]
        have hstep_def : ∀ s bit, (P.restrict ρ).step ⟨r, hr_lt⟩ s bit =
            if hlast : r + 1 < #ρ.free then
              runFixed P ρ (cur.val + 1) (emb ⟨r + 1, hlast⟩).val (P.step cur s bit)
            else
              runFixed P ρ (cur.val + 1) L (P.step cur s bit) := by
          intro s bit; unfold restrict; simp only [h0, ↓reduceDIte]; rfl
        rw [hstep_def, hstep_cur]
        by_cases hr1 : r + 1 < #ρ.free
        · simp only [hr1, ↓reduceDIte]
          set nxt := emb ⟨r + 1, hr1⟩
          have hlt_cur_nxt : cur.val < nxt.val :=
            emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r))
          have hno : ∀ j : Fin (#ρ.free),
              ¬ (cur.val + 1 ≤ (emb j).val ∧ (emb j).val < nxt.val) := by
            intro j ⟨h1, h2⟩
            have hj1 : r < j.val := by
              by_contra hle
              have hfin : j ≤ (⟨r, hr_lt⟩ : Fin (#ρ.free)) := Nat.le_of_not_lt hle
              have hmono := emb.monotone hfin
              change (emb j).val ≤ cur.val at hmono; omega
            have hj2 : j.val < r + 1 := by
              by_contra hge
              have hfin : (⟨r + 1, hr1⟩ : Fin (#ρ.free)) ≤ j := Nat.le_of_not_lt hge
              have hmono := emb.monotone hfin
              change nxt.val ≤ (emb j).val at hmono; omega
            omega
          rw [runFixed_eq_foldl P ρ x hlt_cur_nxt nxt.isLt.le (hfixed_between _ _ hno)]
          dsimp only [runTo]
          have hsub : nxt.val = (cur.val + 1) + (nxt.val - (cur.val + 1)) := by omega
          conv_rhs => rw [hsub, List.range_add, List.foldl_append, List.foldl_map]
        · simp only [hr1, ↓reduceDIte]
          have hno : ∀ j : Fin (#ρ.free), ¬ (cur.val + 1 ≤ (emb j).val ∧ (emb j).val < L) := by
            intro j ⟨h1, _⟩
            have hfin : j ≤ (⟨r, hr_lt⟩ : Fin (#ρ.free)) := by
              change j.val ≤ r; omega
            have hmono := emb.monotone hfin
            change (emb j).val ≤ cur.val at hmono; omega
          rw [runFixed_eq_foldl P ρ x cur.isLt le_rfl (hfixed_between _ _ hno)]
          dsimp only [runTo]
          have hsub : L = (cur.val + 1) + (L - (cur.val + 1)) := by omega
          have hrange_eq : List.range L = List.range ((cur.val + 1) + (L - (cur.val + 1))) :=
            congrArg List.range hsub
          conv_rhs => rw [hrange_eq, List.range_add, List.foldl_append, List.foldl_map]
    have hfinal := hinv (#ρ.free) le_rfl
    simp only [lt_irrefl, ↓reduceDIte] at hfinal
    exact hfinal.trans (hfinal_eq L le_rfl)

end ReadOnceProgram

/-! ### Section 3: Exact De Morgan Formula-to-Branching-Program Compilation -/

section FormulaToBP

open Cslib.Circuits.Formula

/-- Cast a node table along a length equality. -/
private theorem eval_cast_nodes {ι α : Type*} {a b : ℕ} (h : a = b)
    (Q : BranchingProgram.Nodes ι α a) (x : ι → α) (v : Fin a) :
    (h ▸ Q).eval x (h ▸ v) = Q.eval x v := by
  subst h; rfl

private theorem branchCount_cast_nodes {ι α : Type*} {a b : ℕ} (h : a = b)
    (Q : BranchingProgram.Nodes ι α a) : (h ▸ Q).branchCount = Q.branchCount := by
  subst h; rfl

private theorem branchCountIn_cast_nodes {ι α : Type*} [DecidableEq ι] {a b : ℕ} (h : a = b)
    (S : Finset ι) (Q : BranchingProgram.Nodes ι α a) :
    (h ▸ Q).branchCountIn S = Q.branchCountIn S := by
  subst h; rfl

private theorem fin_castAdd_cast {a b c : ℕ} (v : Fin a) :
    ((Nat.add_assoc a b c).symm ▸ ((v.castAdd b).castAdd c) : Fin (a + (b + c))) =
      v.castAdd (b + c) := by
  apply Fin.ext
  have hval : ∀ {d : ℕ} (hd : a + b + c = d) (u : Fin (a + b + c)),
      (hd ▸ u : Fin d).val = u.val := by
    rintro d rfl u; rfl
  rw [hval]
  rfl

/-- Append a De Morgan formula `F` (negated iff `pol = true`) onto an existing branching-program
table `Q`, jumping to `tFalse` on `false` and `tTrue` on `true`, adding exactly `F.leafSize` query
nodes. -/
private def compileFormulaAux {n : ℕ} :
    Formula Boolean.signature n → Bool →
      {k : ℕ} → (Q : BranchingProgram.Nodes (Fin n) Bool k) → (tFalse tTrue : Fin k) →
      (m : ℕ) × BranchingProgram.Nodes (Fin n) Bool (k + m) × Fin (k + m)
  | .input i, pol, _, Q, tFalse, tTrue =>
    ⟨1, Q.node (.branch i fun a => if a ^^ pol then tTrue else tFalse), Fin.last _⟩
  | .gate op args, pol, _, Q, tFalse, tTrue =>
    match op, args with
    | Boolean.Op.const b, _ => ⟨0, Q, if b ^^ pol then tTrue else tFalse⟩
    | Boolean.Op.not, args => compileFormulaAux (args 0) (!pol) Q tFalse tTrue
    | Boolean.Op.and, args =>
      let ⟨m₁, Q₁, e₁⟩ := compileFormulaAux (args 1) pol Q tFalse tTrue
      let ⟨m₀, Q₀, e₀⟩ :=
        if pol then compileFormulaAux (args 0) true Q₁ e₁ (tTrue.castAdd m₁)
        else compileFormulaAux (args 0) false Q₁ (tFalse.castAdd m₁) e₁
      ⟨m₁ + m₀, (Nat.add_assoc _ m₁ m₀).symm ▸ Q₀, (Nat.add_assoc _ m₁ m₀).symm ▸ e₀⟩
    | Boolean.Op.or, args =>
      let ⟨m₁, Q₁, e₁⟩ := compileFormulaAux (args 1) pol Q tFalse tTrue
      let ⟨m₀, Q₀, e₀⟩ :=
        if pol then compileFormulaAux (args 0) true Q₁ (tFalse.castAdd m₁) e₁
        else compileFormulaAux (args 0) false Q₁ e₁ (tTrue.castAdd m₁)
      ⟨m₁ + m₀, (Nat.add_assoc _ m₁ m₀).symm ▸ Q₀, (Nat.add_assoc _ m₁ m₀).symm ▸ e₀⟩

/-- Shared specification combiner for short-circuiting binary gates (`.and`/`.or`, both polarities)
in `compileFormulaAux_spec`. -/
private theorem compileBin_spec {n k : ℕ}
    {F F₀ F₁ : Formula Boolean.signature n} {pol : Bool}
    {Q : BranchingProgram.Nodes (Fin n) Bool k} {tFalse tTrue : Fin k}
    (hleaf : F.leafSize = F₀.leafSize + F₁.leafSize)
    (hleafIn : ∀ S, F.leafSizeIn S = F₀.leafSizeIn S + F₁.leafSizeIn S)
    {r₁ : (m : ℕ) × BranchingProgram.Nodes (Fin n) Bool (k + m) × Fin (k + m)}
    (h1 : r₁.1 = F₁.leafSize ∧
      r₁.2.1.branchCount = Q.branchCount + F₁.leafSize ∧
      (∀ S : Finset (Fin n), r₁.2.1.branchCountIn S = Q.branchCountIn S + F₁.leafSizeIn S) ∧
      (∀ x (u : Fin k), r₁.2.1.eval x (u.castAdd r₁.1) = Q.eval x u) ∧
      (∀ x, r₁.2.1.eval x r₁.2.2 =
        if F₁.eval Boolean.interpretation x ^^ pol then Q.eval x tTrue else Q.eval x tFalse))
    {tF₀ tT₀ : Fin (k + r₁.1)}
    {r₀ : (m : ℕ) × BranchingProgram.Nodes (Fin n) Bool (k + r₁.1 + m) × Fin (k + r₁.1 + m)}
    (h0 : r₀.1 = F₀.leafSize ∧
      r₀.2.1.branchCount = r₁.2.1.branchCount + F₀.leafSize ∧
      (∀ S : Finset (Fin n),
        r₀.2.1.branchCountIn S = r₁.2.1.branchCountIn S + F₀.leafSizeIn S) ∧
      (∀ x (u : Fin (k + r₁.1)), r₀.2.1.eval x (u.castAdd r₀.1) = r₁.2.1.eval x u) ∧
      (∀ x, r₀.2.1.eval x r₀.2.2 =
        if F₀.eval Boolean.interpretation x ^^ pol then r₁.2.1.eval x tT₀
        else r₁.2.1.eval x tF₀))
    (heval : ∀ x,
      (if F₀.eval Boolean.interpretation x ^^ pol then r₁.2.1.eval x tT₀
        else r₁.2.1.eval x tF₀) =
      if F.eval Boolean.interpretation x ^^ pol then Q.eval x tTrue else Q.eval x tFalse) :
    let r : (m : ℕ) × BranchingProgram.Nodes (Fin n) Bool (k + m) × Fin (k + m) :=
      ⟨r₁.1 + r₀.1, (Nat.add_assoc k r₁.1 r₀.1).symm ▸ r₀.2.1,
        (Nat.add_assoc k r₁.1 r₀.1).symm ▸ r₀.2.2⟩
    r.1 = F.leafSize ∧
    r.2.1.branchCount = Q.branchCount + F.leafSize ∧
    (∀ S : Finset (Fin n), r.2.1.branchCountIn S = Q.branchCountIn S + F.leafSizeIn S) ∧
    (∀ x (u : Fin k), r.2.1.eval x (u.castAdd r.1) = Q.eval x u) ∧
    (∀ x, r.2.1.eval x r.2.2 =
      if F.eval Boolean.interpretation x ^^ pol then Q.eval x tTrue else Q.eval x tFalse) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change r₁.1 + r₀.1 = F.leafSize; omega
  · change ((Nat.add_assoc k r₁.1 r₀.1).symm ▸ r₀.2.1).branchCount = Q.branchCount + F.leafSize
    rw [branchCount_cast_nodes, h0.2.1, h1.2.1, hleaf]; omega
  · intro S
    change ((Nat.add_assoc k r₁.1 r₀.1).symm ▸ r₀.2.1).branchCountIn S =
      Q.branchCountIn S + F.leafSizeIn S
    rw [branchCountIn_cast_nodes, h0.2.2.1, h1.2.2.1, hleafIn]; omega
  · intro x u
    change ((Nat.add_assoc k r₁.1 r₀.1).symm ▸ r₀.2.1).eval x (u.castAdd (r₁.1 + r₀.1)) = Q.eval x u
    rw [← fin_castAdd_cast (b := r₁.1) (c := r₀.1) u, eval_cast_nodes, h0.2.2.2.1, h1.2.2.2.1]
  · intro x
    change ((Nat.add_assoc k r₁.1 r₀.1).symm ▸ r₀.2.1).eval x
      ((Nat.add_assoc k r₁.1 r₀.1).symm ▸ r₀.2.2) = _
    rw [eval_cast_nodes, h0.2.2.2.2, heval]

private theorem compileFormulaAux_spec {n : ℕ} (F : Formula Boolean.signature n) :
    ∀ (pol : Bool) {k : ℕ} (Q : BranchingProgram.Nodes (Fin n) Bool k) (tFalse tTrue : Fin k),
      let r := compileFormulaAux F pol Q tFalse tTrue
      r.1 = F.leafSize ∧
      r.2.1.branchCount = Q.branchCount + F.leafSize ∧
      (∀ S : Finset (Fin n), r.2.1.branchCountIn S = Q.branchCountIn S + F.leafSizeIn S) ∧
      (∀ x (u : Fin k), r.2.1.eval x (u.castAdd r.1) = Q.eval x u) ∧
      (∀ x, r.2.1.eval x r.2.2 =
        if F.eval Boolean.interpretation x ^^ pol then Q.eval x tTrue else Q.eval x tFalse) := by
  induction F with
  | input i =>
    intro pol k Q tFalse tTrue
    refine ⟨rfl, by simp [compileFormulaAux, BranchingProgram.Nodes.branchCount],
      fun S => by simp [compileFormulaAux, BranchingProgram.Nodes.branchCountIn, leafSizeIn],
      fun x u => by
        change (Q.node _).eval x u.castSucc = Q.eval x u
        exact BranchingProgram.Nodes.eval_node_castSucc Q _ x u,
      fun x => ?_⟩
    simp only [compileFormulaAux, BranchingProgram.Nodes.eval_node_last_branch, eval_input]
    by_cases hcond : (x i ^^ pol) = true <;> simp [hcond]
  | gate op args ih =>
    cases op with
    | const b =>
      intro pol k Q tFalse tTrue
      have hleaf :
          (Formula.gate (σ := Boolean.signature) (Boolean.Op.const b) args).leafSize = 0 := by
        simp [leafSize]
      have hleafIn : ∀ S,
          (Formula.gate (σ := Boolean.signature) (Boolean.Op.const b) args).leafSizeIn S = 0 :=
        fun S => by simp [leafSizeIn]
      refine ⟨by simp [compileFormulaAux, hleaf],
        by simp [compileFormulaAux, hleaf],
        fun S => by simp [compileFormulaAux, hleafIn],
        fun x u => rfl,
        fun x => by
          have hev : (Formula.gate (σ := Boolean.signature) (Boolean.Op.const b) args).eval
              Boolean.interpretation x = b := rfl
          rw [hev]
          dsimp only [compileFormulaAux]
          by_cases hcond : (b ^^ pol) = true <;> simp [hcond]⟩
    | not =>
      intro pol k Q tFalse tTrue
      have h0 := ih 0 (!pol) Q tFalse tTrue
      have hgate : Formula.gate Boolean.Op.not args = (args 0).not := gate_not_eq args
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa [compileFormulaAux, hgate, leafSize_not] using h0.1
      · simpa [compileFormulaAux, hgate, leafSize_not] using h0.2.1
      · intro S; simpa [compileFormulaAux, hgate, leafSizeIn_not] using h0.2.2.1 S
      · intro x u; exact h0.2.2.2.1 x u
      · intro x
        have hev : (Formula.gate Boolean.Op.not args).eval Boolean.interpretation x =
            !(args 0).eval Boolean.interpretation x := by
          rw [hgate, eval_not]
        rw [hev]
        have hxor : (!(args 0).eval Boolean.interpretation x ^^ pol) =
            ((args 0).eval Boolean.interpretation x ^^ !pol) := by
          cases (args 0).eval Boolean.interpretation x <;> cases pol <;> rfl
        rw [hxor]
        exact h0.2.2.2.2 x
    | and =>
      intro pol k Q tFalse tTrue
      have hgate : Formula.gate Boolean.Op.and args = (args 0).and (args 1) := gate_and_eq args
      have h1 := ih 1 pol Q tFalse tTrue
      set r₁ := compileFormulaAux (args 1) pol Q tFalse tTrue
      cases pol with
      | false =>
        exact compileBin_spec (by rw [hgate, leafSize_and]) (fun S => by rw [hgate, leafSizeIn_and])
          h1 (ih 0 false r₁.2.1 (tFalse.castAdd r₁.1) r₁.2.2) fun x => by
            rw [hgate, eval_and]
            cases (args 0).eval Boolean.interpretation x
            · simpa using h1.2.2.2.1 x tFalse
            · simpa using h1.2.2.2.2 x
      | true =>
        exact compileBin_spec (by rw [hgate, leafSize_and]) (fun S => by rw [hgate, leafSizeIn_and])
          h1 (ih 0 true r₁.2.1 r₁.2.2 (tTrue.castAdd r₁.1)) fun x => by
            rw [hgate, eval_and]
            cases (args 0).eval Boolean.interpretation x
            · simpa using h1.2.2.2.1 x tTrue
            · simpa using h1.2.2.2.2 x
    | or =>
      intro pol k Q tFalse tTrue
      have hgate : Formula.gate Boolean.Op.or args = (args 0).or (args 1) := gate_or_eq args
      have h1 := ih 1 pol Q tFalse tTrue
      set r₁ := compileFormulaAux (args 1) pol Q tFalse tTrue
      cases pol with
      | false =>
        exact compileBin_spec (by rw [hgate, leafSize_or]) (fun S => by rw [hgate, leafSizeIn_or])
          h1 (ih 0 false r₁.2.1 r₁.2.2 (tTrue.castAdd r₁.1)) fun x => by
            rw [hgate, eval_or]
            cases (args 0).eval Boolean.interpretation x
            · simpa using h1.2.2.2.2 x
            · simpa using h1.2.2.2.1 x tTrue
      | true =>
        exact compileBin_spec (by rw [hgate, leafSize_or]) (fun S => by rw [hgate, leafSizeIn_or])
          h1 (ih 0 true r₁.2.1 (tFalse.castAdd r₁.1) r₁.2.2) fun x => by
            rw [hgate, eval_or]
            cases (args 0).eval Boolean.interpretation x
            · simpa using h1.2.2.2.2 x
            · simpa using h1.2.2.2.1 x tFalse

/-- Compile any De Morgan formula `F` into an equivalent deterministic branching program with
exact query count `F.leafSize` and exact size `F.leafSize + 2`. -/
def _root_.Cslib.Circuits.Formula.toBranchingProgram {n : ℕ}
    (F : Formula Boolean.signature n) : BranchingProgram (Fin n) Bool :=
  let ⟨_, nodes, entry⟩ := compileFormulaAux F false (BranchingProgram.Nodes.sinkBase (Fin n))
    (BranchingProgram.Nodes.sinkIdx false) (BranchingProgram.Nodes.sinkIdx true)
  { nodes := nodes, start := entry }

@[simp] theorem _root_.Cslib.Circuits.Formula.eval_toBranchingProgram {n : ℕ}
    (F : Formula Boolean.signature n) (x : BitString n) :
    F.toBranchingProgram.eval x = F.eval Boolean.interpretation x := by
  have h := (compileFormulaAux_spec F false (BranchingProgram.Nodes.sinkBase (Fin n))
    (BranchingProgram.Nodes.sinkIdx false) (BranchingProgram.Nodes.sinkIdx true)).2.2.2.2 x
  dsimp only [Formula.toBranchingProgram, BranchingProgram.eval]
  rw [h, BranchingProgram.Nodes.eval_sinkBase_sinkIdx,
    BranchingProgram.Nodes.eval_sinkBase_sinkIdx]
  cases F.eval Boolean.interpretation x <;> rfl

@[simp] theorem _root_.Cslib.Circuits.Formula.branchCount_toBranchingProgram {n : ℕ}
    (F : Formula Boolean.signature n) :
    F.toBranchingProgram.branchCount = F.leafSize := by
  have h := (compileFormulaAux_spec F false (BranchingProgram.Nodes.sinkBase (Fin n))
    (BranchingProgram.Nodes.sinkIdx false) (BranchingProgram.Nodes.sinkIdx true)).2.1
  simpa [Formula.toBranchingProgram, BranchingProgram.branchCount,
    BranchingProgram.Nodes.branchCount_sinkBase] using h

@[simp] theorem _root_.Cslib.Circuits.Formula.size_toBranchingProgram {n : ℕ}
    (F : Formula Boolean.signature n) :
    F.toBranchingProgram.size = F.leafSize + 2 := by
  have h := (compileFormulaAux_spec F false (BranchingProgram.Nodes.sinkBase (Fin n))
    (BranchingProgram.Nodes.sinkIdx false) (BranchingProgram.Nodes.sinkIdx true)).1
  change 2 + _ = F.leafSize + 2
  omega

@[simp] theorem _root_.Cslib.Circuits.Formula.branchCountIn_toBranchingProgram {n : ℕ}
    (F : Formula Boolean.signature n) (S : Finset (Fin n)) :
    F.toBranchingProgram.branchCountIn S = F.leafSizeIn S := by
  have h := (compileFormulaAux_spec F false (BranchingProgram.Nodes.sinkBase (Fin n))
    (BranchingProgram.Nodes.sinkIdx false) (BranchingProgram.Nodes.sinkIdx true)).2.2.1 S
  simpa [Formula.toBranchingProgram, BranchingProgram.branchCountIn,
    BranchingProgram.Nodes.branchCountIn_sinkBase] using h

/-- Read-once De Morgan formulas compile to syntactic read-once deterministic branching programs
(`BranchingProgram.IsReadK 1`). -/
theorem _root_.Cslib.Circuits.Formula.isReadK_one_toBranchingProgram {n : ℕ}
    (F : Formula Boolean.signature n) (hro : ∀ i : Fin n, F.leafSizeIn {i} ≤ 1) :
    F.toBranchingProgram.IsReadK 1 :=
  BranchingProgram.isReadK_of_branchCountIn_le F.toBranchingProgram fun i => by
    rw [F.branchCountIn_toBranchingProgram]
    exact hro i

end FormulaToBP

/-! ### Section 4: Semantic `bpQuerySize`, `BPPoly`, `NC¹` Bridge, and Shrinkage (`Γ_BP = 1`) -/

section SemanticAndShrinkage

variable {n : ℕ}

/-- Minimum number of query nodes in a deterministic branching program computing `f`. -/
noncomputable def bpQuerySize (f : BooleanFunction n) : ℕ :=
  sInf {q | ∃ P : BranchingProgram (Fin n) Bool, P.eval = f ∧ P.branchCount = q}

theorem bpQuerySize_le {f : BooleanFunction n} {P : BranchingProgram (Fin n) Bool}
    (hP : P.eval = f) : bpQuerySize f ≤ P.branchCount :=
  Nat.sInf_le ⟨P, hP, rfl⟩

theorem exists_bp_eval_eq_branchCount_eq (f : BooleanFunction n) :
    ∃ P : BranchingProgram (Fin n) Bool, P.eval = f ∧ P.branchCount = bpQuerySize f := by
  obtain ⟨F, hF⟩ := Formula.exists_computes f
  refine Nat.sInf_mem
    (s := {q | ∃ P : BranchingProgram (Fin n) Bool, P.eval = f ∧ P.branchCount = q})
    ⟨F.leafSize, F.toBranchingProgram, ?_, F.branchCount_toBranchingProgram⟩
  funext x
  rw [F.eval_toBranchingProgram, hF x]

@[simp] theorem bpQuerySize_const (b : Bool) : bpQuerySize (fun _ : BitString n => b) = 0 :=
  Nat.le_zero.1 (bpQuerySize_le (P := BranchingProgram.const (Fin n) Bool b) (funext fun _ => rfl))

theorem bpQuerySize_le_formulaSize (f : BooleanFunction n) : bpQuerySize f ≤ formulaSize f := by
  obtain ⟨F, hF, hL⟩ := exists_computes_leafSize_eq f
  calc bpQuerySize f ≤ F.toBranchingProgram.branchCount :=
        bpQuerySize_le (funext fun x => by rw [F.eval_toBranchingProgram, hF x])
    _ = F.leafSize := F.branchCount_toBranchingProgram
    _ = formulaSize f := hL

theorem bpQuerySize_le_two_pow_formulaDepth (f : BooleanFunction n) :
    bpQuerySize f ≤ 2 ^ formulaDepth f :=
  (bpQuerySize_le_formulaSize f).trans (formulaSize_le_two_pow_formulaDepth f)

theorem clog_bpQuerySize_le_formulaDepth (f : BooleanFunction n) :
    Nat.clog 2 (bpQuerySize f) ≤ formulaDepth f :=
  Nat.clog_le_of_le_pow (bpQuerySize_le_two_pow_formulaDepth f)

/-- Languages whose slices have polynomial-size deterministic branching programs. -/
@[expose] def BPPoly : Set (Language Bool) :=
  {L | PolynomiallyBounded fun n => bpQuerySize (L.slice n)}

theorem FormulaPoly_subset_BPPoly : FormulaPoly ⊆ BPPoly :=
  fun _ hL => hL.mono_of_le fun _ => bpQuerySize_le_formulaSize _

/-- **`NC¹ ⊆ BPPoly`**: every language in `NC¹` has polynomial-size deterministic branching
programs (via `FormulaPoly = NC 1` and exact formula compilation). -/
theorem NC_one_subset_BPPoly : NC 1 ⊆ BPPoly := by
  rw [← FormulaPoly_eq_NC_one]
  exact FormulaPoly_subset_BPPoly

/-- Marginal probability that coordinate `i` is left free under `R_p` equals `p`. -/
private theorem sum_rpWeight_indicator_none (p : ℝ) (i : Fin n) :
    ∑ ρ : PartialAssignment (Fin n),
      (if ρ i = none then rpWeight p ρ else 0) = p := by
  let e : PartialAssignment (Fin n) ≃ Option Bool × ({j : Fin n // j ≠ i} → Option Bool) :=
    Equiv.piSplitAt i (fun _ => Option Bool)
  have hweight : ∀ q : Option Bool × ({j : Fin n // j ≠ i} → Option Bool),
      rpWeight p (e.symm q) =
        rpCoordWeight p q.1 * ∏ j : {j : Fin n // j ≠ i}, rpCoordWeight p (q.2 j) := by
    intro ⟨a, g⟩
    unfold rpWeight
    rw [← Finset.mul_prod_erase univ (fun j => rpCoordWeight p (e.symm (a, g) j)) (mem_univ i)]
    congr 1
    · have : e.symm (a, g) i = a := by simp [e]
      rw [this]
    · rw [← Finset.prod_coe_sort (univ.erase i) (fun j => rpCoordWeight p (e.symm (a, g) j))]
      refine Fintype.prod_equiv
        { toFun := fun x => ⟨x.val, (Finset.mem_erase.1 x.property).1⟩
          invFun := fun j => ⟨j.val, Finset.mem_erase.2 ⟨j.property, mem_univ _⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } _ _ fun x => ?_
      have hne : x.val ≠ i := (Finset.mem_erase.1 x.property).1
      have hval : e.symm (a, g) x.val = g ⟨x.val, hne⟩ := by simp [e, hne]
      exact congrArg (rpCoordWeight p) hval
  rw [← Fintype.sum_equiv e.symm
    (fun q => if e.symm q i = none then rpWeight p (e.symm q) else 0) _ (fun _ => rfl),
    Fintype.sum_prod_type]
  have h1 : ∀ a : Option Bool,
      (∑ g : {j : Fin n // j ≠ i} → Option Bool,
        if e.symm (a, g) i = none then rpWeight p (e.symm (a, g)) else 0) =
      if a = none then p else 0 := by
    intro a
    have ha : ∀ g, e.symm (a, g) i = a := fun g => by simp [e]
    simp_rw [ha]
    split_ifs with hnone
    · subst hnone
      simp_rw [hweight, ← Finset.mul_sum]
      have hprod : ∑ g : {j : Fin n // j ≠ i} → Option Bool,
          ∏ j : {j : Fin n // j ≠ i}, rpCoordWeight p (g j) = 1 := by
        rw [← Fintype.prod_sum]
        exact Finset.prod_eq_one fun _ _ => sum_rpCoordWeight p
      rw [hprod, mul_one]; rfl
    · simp
  simp_rw [h1]
  rw [Fintype.sum_option]
  simp

/-- **Exact `R_p` random-restriction shrinkage for deterministic branching programs (`Γ_BP = 1`)**:
the expected surviving query count under `R_p` equals `p * P.branchCount`. -/
theorem rpExpect_branchCount_restrict (P : BranchingProgram (Fin n) Bool) (p : ℝ) :
    ∑ ρ : PartialAssignment (Fin n), rpWeight p ρ * ((P.restrict ρ).branchCount : ℝ) =
      p * (P.branchCount : ℝ) := by
  have hexpand : ∀ ρ : PartialAssignment (Fin n),
      rpWeight p ρ * ((P.restrict ρ).branchCount : ℝ) =
        ∑ i : Fin n, (P.branchCountIn {i} : ℝ) * (if ρ i = none then rpWeight p ρ else 0) := by
    intro ρ
    have hfree : univ.filter (fun i : Fin n => i ∈ ρ.free) = ρ.free := by ext i; simp
    rw [P.branchCount_restrict ρ, P.branchCountIn_eq_sum ρ.free, Nat.cast_sum, Finset.mul_sum,
      ← hfree, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [PartialAssignment.mem_free]
    split_ifs <;> ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  calc ∑ i : Fin n, ∑ ρ : PartialAssignment (Fin n),
        (P.branchCountIn {i} : ℝ) * (if ρ i = none then rpWeight p ρ else 0)
      = ∑ i : Fin n, (P.branchCountIn {i} : ℝ) *
          ∑ ρ : PartialAssignment (Fin n), (if ρ i = none then rpWeight p ρ else 0) :=
        Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ i : Fin n, (P.branchCountIn {i} : ℝ) * p :=
        Finset.sum_congr rfl fun i _ => by rw [sum_rpWeight_indicator_none p i]
    _ = p * (P.branchCount : ℝ) := by
        rw [← Finset.sum_mul, P.branchCount_eq_sum, Nat.cast_sum, mul_comm]

/-- Semantic `R_p` shrinkage: `𝔼_{R_p}[bpQuerySize (f ∘ ρ.fill)] ≤ p * bpQuerySize f`. -/
theorem rpExpect_bpQuerySize_le (f : BooleanFunction n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ ρ : PartialAssignment (Fin n), rpWeight p ρ * (bpQuerySize (f ∘ ρ.fill) : ℝ) ≤
      p * (bpQuerySize f : ℝ) := by
  obtain ⟨P, hP, hq⟩ := exists_bp_eval_eq_branchCount_eq f
  calc ∑ ρ : PartialAssignment (Fin n), rpWeight p ρ * (bpQuerySize (f ∘ ρ.fill) : ℝ)
      ≤ ∑ ρ : PartialAssignment (Fin n), rpWeight p ρ * ((P.restrict ρ).branchCount : ℝ) := by
        refine Finset.sum_le_sum fun ρ _ =>
          mul_le_mul_of_nonneg_left ?_ (rpWeight_nonneg hp0 hp1 ρ)
        exact_mod_cast bpQuerySize_le (funext fun x => by rw [P.eval_restrict, hP]; rfl)
    _ = p * (P.branchCount : ℝ) := rpExpect_branchCount_restrict P p
    _ = p * (bpQuerySize f : ℝ) := by rw [hq]

/-- Counting lemma: among `ρ₀.extensions k`, the fraction of extensions leaving a given
`i ∈ ρ₀.free` free is `k / #ρ₀.free`. -/
private theorem card_filter_extensions_mem_free (ρ₀ : PartialAssignment (Fin n)) {k : ℕ}
    {i : Fin n} (hi : i ∈ ρ₀.free) :
    #((ρ₀.extensions k).filter fun ρ => i ∈ ρ.free) * #ρ₀.free = k * #(ρ₀.extensions k) := by
  have hsum_card :
      ∑ j ∈ ρ₀.free, #((ρ₀.extensions k).filter fun ρ => j ∈ ρ.free) =
        k * #(ρ₀.extensions k) := by
    calc ∑ j ∈ ρ₀.free, #((ρ₀.extensions k).filter fun ρ => j ∈ ρ.free)
        = ∑ j ∈ ρ₀.free, ∑ ρ ∈ ρ₀.extensions k, if j ∈ ρ.free then 1 else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
      _ = ∑ ρ ∈ ρ₀.extensions k, ∑ j ∈ ρ₀.free, if j ∈ ρ.free then 1 else 0 := Finset.sum_comm
      _ = ∑ _ρ ∈ ρ₀.extensions k, k := by
          refine Finset.sum_congr rfl fun ρ hρ => ?_
          obtain ⟨hext, hcard⟩ := PartialAssignment.mem_extensions.1 hρ
          rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.2 hext.free_subset, hcard]
      _ = k * #(ρ₀.extensions k) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have heq : ∀ j ∈ ρ₀.free,
      #((ρ₀.extensions k).filter fun ρ => j ∈ ρ.free) =
        #((ρ₀.extensions k).filter fun ρ => i ∈ ρ.free) := by
    intro j hj
    let σ := Equiv.swap i j
    have hcomp_ext : ∀ (ρ : PartialAssignment (Fin n)),
        ρ.Extends ρ₀ → PartialAssignment.Extends (ρ ∘ σ) ρ₀ := by
      intro ρ hext u b hu
      by_cases hui : u = i
      · subst hui; simp [PartialAssignment.mem_free] at hi; simp [hi] at hu
      · by_cases huj : u = j
        · subst huj; simp [PartialAssignment.mem_free] at hj; simp [hj] at hu
        · have hσu : σ u = u := Equiv.swap_apply_of_ne_of_ne hui huj
          simpa [Function.comp_apply, hσu] using hext u b hu
    have hcomp_free : ∀ (ρ : PartialAssignment (Fin n)),
        PartialAssignment.free (ρ ∘ σ) = ρ.free.map σ.toEmbedding := by
      intro ρ; ext u
      simp only [PartialAssignment.mem_free, Function.comp_apply, Finset.mem_map,
        Equiv.coe_toEmbedding]
      exact ⟨fun hu => ⟨σ u, hu, by simp [σ]⟩, by rintro ⟨v, hv, rfl⟩; simpa [σ] using hv⟩
    refine Finset.card_bij (fun ρ _ => (ρ ∘ σ : PartialAssignment (Fin n))) ?_ ?_ ?_
    · intro ρ hρ
      rw [Finset.mem_filter, PartialAssignment.mem_extensions] at hρ ⊢
      refine ⟨⟨hcomp_ext ρ hρ.1.1, by rw [hcomp_free, Finset.card_map, hρ.1.2]⟩, ?_⟩
      simp [PartialAssignment.mem_free, σ, PartialAssignment.mem_free.1 hρ.2]
    · intro ρ₁ _ ρ₂ _ h
      funext u; simpa [Function.comp_apply, σ] using congrFun h (σ u)
    · intro ρ hρ
      rw [Finset.mem_filter, PartialAssignment.mem_extensions] at hρ
      refine ⟨(ρ ∘ σ : PartialAssignment (Fin n)), ?_, by funext u; simp [σ]⟩
      rw [Finset.mem_filter, PartialAssignment.mem_extensions]
      refine ⟨⟨hcomp_ext ρ hρ.1.1, by rw [hcomp_free, Finset.card_map, hρ.1.2]⟩, ?_⟩
      simp [PartialAssignment.mem_free, σ, PartialAssignment.mem_free.1 hρ.2]
  rw [← hsum_card, Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Exact fixed-`k` uniform random-restriction shrinkage for branching programs** (pure `ℕ`,
direct counterpart to `Subbotovskaya`). -/
theorem sum_extensions_branchCount_restrict (P : BranchingProgram (Fin n) Bool)
    (ρ₀ : PartialAssignment (Fin n)) (k : ℕ) :
    (∑ ρ ∈ ρ₀.extensions k, (P.restrict ρ).branchCount) * #ρ₀.free =
      k * (P.restrict ρ₀).branchCount * #(ρ₀.extensions k) := by
  have hexpand : ∀ ρ ∈ ρ₀.extensions k,
      (P.restrict ρ).branchCount =
        ∑ i ∈ ρ₀.free, if i ∈ ρ.free then P.branchCountIn {i} else 0 := by
    intro ρ hρ
    have hsub := (PartialAssignment.mem_extensions.1 hρ).1.free_subset
    rw [P.branchCount_restrict ρ, P.branchCountIn_eq_sum ρ.free, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsub]
  rw [Finset.sum_congr rfl hexpand, Finset.sum_comm, Finset.sum_mul,
    P.branchCount_restrict ρ₀, P.branchCountIn_eq_sum ρ₀.free, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_right_comm,
    card_filter_extensions_mem_free ρ₀ hi]
  ring

/-- Existential fixed-`k` shrinkage for `bpQuerySize`: for `k ≤ n`, some partial assignment with
`k` free bits satisfies `bpQuerySize (f ∘ ρ.fill) * n ≤ k * bpQuerySize f`. -/
theorem exists_withFree_bpQuerySize_mul_le (f : BooleanFunction n) {k : ℕ} (hkn : k ≤ n) :
    ∃ ρ ∈ PartialAssignment.withFree (Fin n) k,
      bpQuerySize (f ∘ ρ.fill) * n ≤ k * bpQuerySize f := by
  obtain ⟨P, hP, hq⟩ := exists_bp_eval_eq_branchCount_eq f
  have hfree0 : #(PartialAssignment.empty : PartialAssignment (Fin n)).free = n := by
    simp [PartialAssignment.free]
  have hext_eq : (PartialAssignment.empty : PartialAssignment (Fin n)).extensions k =
      PartialAssignment.withFree (Fin n) k := by
    ext ρ; simp
  have hcard_pos : 0 < #(PartialAssignment.withFree (Fin n) k) := by
    rw [← hext_eq, PartialAssignment.card_extensions, hfree0]
    exact Nat.mul_pos (Nat.choose_pos hkn) (by positivity)
  obtain ⟨ρ, hρ, hmin⟩ := Finset.exists_min_image (PartialAssignment.withFree (Fin n) k)
    (fun ρ => (P.restrict ρ).branchCount) (Finset.card_pos.1 hcard_pos)
  refine ⟨ρ, hρ, ?_⟩
  have hsum := sum_extensions_branchCount_restrict P .empty k
  rw [hext_eq, hfree0, P.branchCount_restrict .empty] at hsum
  have hfree_univ : (PartialAssignment.empty : PartialAssignment (Fin n)).free = univ := by
    ext i; simp
  rw [hfree_univ, BranchingProgram.branchCountIn, P.nodes.branchCountIn_univ] at hsum
  have hle_sum :
      #(PartialAssignment.withFree (Fin n) k) * (P.restrict ρ).branchCount ≤
        ∑ ρ' ∈ PartialAssignment.withFree (Fin n) k, (P.restrict ρ').branchCount := by
    calc _ = ∑ _ ∈ PartialAssignment.withFree (Fin n) k, (P.restrict ρ).branchCount := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hmin
  have hmul :
      #(PartialAssignment.withFree (Fin n) k) * ((P.restrict ρ).branchCount * n) ≤
        #(PartialAssignment.withFree (Fin n) k) * (k * P.branchCount) := by
    calc _ = (#(PartialAssignment.withFree (Fin n) k) * (P.restrict ρ).branchCount) * n := by ring
      _ ≤ (∑ ρ' ∈ PartialAssignment.withFree (Fin n) k, (P.restrict ρ').branchCount) * n :=
          Nat.mul_le_mul_right n hle_sum
      _ = k * P.branchCount * #(PartialAssignment.withFree (Fin n) k) := hsum
      _ = #(PartialAssignment.withFree (Fin n) k) * (k * P.branchCount) := by ring
  have hq' : (P.restrict ρ).branchCount * n ≤ k * P.branchCount :=
    Nat.le_of_mul_le_mul_left hmul hcard_pos
  have hbp : bpQuerySize (f ∘ ρ.fill) ≤ (P.restrict ρ).branchCount :=
    bpQuerySize_le (funext fun x => by rw [P.eval_restrict, hP]; rfl)
  calc bpQuerySize (f ∘ ρ.fill) * n ≤ (P.restrict ρ).branchCount * n := Nat.mul_le_mul_right n hbp
    _ ≤ k * P.branchCount := hq'
    _ = k * bpQuerySize f := by rw [hq]

/-! ### Section 5: Exact Sharpness of `Γ_BP = 1` on `parity` -/

/-- If a branching program does not query coordinate `i`, then its output is invariant under
flipping coordinate `i`. -/
private theorem eval_update_of_branchCountIn_zero :
    ∀ {k : ℕ} (P : BranchingProgram.Nodes (Fin n) Bool k) (i : Fin n),
      P.branchCountIn {i} = 0 → ∀ (x : BitString n) (b : Bool) (v : Fin k),
        P.eval (Function.update x i b) v = P.eval x v
  | _, .empty, _, _, _, _, v => v.elim0
  | _, .node P (.sink _), i, h0, x, b, v => by
    induction v using Fin.lastCases with
    | last => simp
    | cast u => simp [eval_update_of_branchCountIn_zero P i h0 x b u]
  | _, .node P (.branch j next), i, h0, x, b, v => by
    simp only [BranchingProgram.Nodes.branchCountIn, mem_singleton] at h0
    have hji : j ≠ i := by intro h; subst h; simp at h0
    have hP0 : P.branchCountIn {i} = 0 := by simpa [hji] using h0
    induction v using Fin.lastCases with
    | last =>
      simp only [BranchingProgram.Nodes.eval_node_last_branch, Function.update_of_ne hji]
      exact eval_update_of_branchCountIn_zero P i hP0 x b (next (x j))
    | cast u =>
      simp only [BranchingProgram.Nodes.eval_node_castSucc]
      exact eval_update_of_branchCountIn_zero P i hP0 x b u

/-- Every essential coordinate must be queried at least once by any branching program
computing `f`. -/
theorem one_le_branchCountIn_of_essential {f : BooleanFunction n}
    {P : BranchingProgram (Fin n) Bool} (hP : P.eval = f) {i : Fin n} {x : BitString n}
    (hdiff : f (Function.update x i (!x i)) ≠ f x) :
    1 ≤ P.branchCountIn {i} := by
  by_contra h
  have h0 : P.branchCountIn {i} = 0 := by omega
  have heq : P.eval (Function.update x i (!x i)) = P.eval x :=
    eval_update_of_branchCountIn_zero P.nodes i h0 x (!x i) P.start
  rw [hP] at heq
  exact hdiff heq

/-- Every free coordinate of `parity n ∘ ρ.fill` is essential, giving
`#ρ.free ≤ bpQuerySize (parity n ∘ ρ.fill)`. -/
theorem card_free_le_bpQuerySize_parity_restrict (ρ : PartialAssignment (Fin n)) :
    #ρ.free ≤ bpQuerySize (parity n ∘ ρ.fill) := by
  obtain ⟨P, hP, hq⟩ := exists_bp_eval_eq_branchCount_eq (parity n ∘ ρ.fill)
  rw [← hq]
  calc #ρ.free = ∑ _i ∈ ρ.free, 1 := by simp
    _ ≤ ∑ i ∈ ρ.free, P.branchCountIn {i} := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hnone : ρ i = none := PartialAssignment.mem_free.1 hi
        refine one_le_branchCountIn_of_essential hP (x := fun _ => false) ?_
        have hfalse : ρ.fill (fun _ => false) i = false := by
          simp [PartialAssignment.fill_of_eq_none hnone]
        have hupd : ρ.fill (Function.update (fun _ : Fin n => false) i true) =
            Function.update (ρ.fill (fun _ => false)) i (!(ρ.fill (fun _ => false) i)) := by
          funext j
          by_cases hji : j = i
          · subst hji; simp [PartialAssignment.fill_of_eq_none hnone]
          · simp [PartialAssignment.fill, Function.update_of_ne hji]
        simp only [Function.comp_apply, Bool.not_false, hupd, parity_update_not]
        cases parity n (ρ.fill fun _ => false) <;> decide
    _ = P.branchCountIn ρ.free := (P.branchCountIn_eq_sum ρ.free).symm
    _ ≤ P.branchCount := P.branchCountIn_le_branchCount ρ.free

/-- `n ≤ bpQuerySize (parity n)`. -/
theorem le_bpQuerySize_parity (n : ℕ) : n ≤ bpQuerySize (parity n) := by
  have h := card_free_le_bpQuerySize_parity_restrict (n := n) .empty
  simpa [PartialAssignment.free, Function.comp_def] using h

/-- Direct `2 * n`-query layered branching program computing `parity n` (and `!parity n`). -/
private def parityNodesAux : (n : ℕ) → BranchingProgram.Nodes (Fin n) Bool (2 * n + 2)
  | 0 => BranchingProgram.Nodes.sinkBase (Fin 0)
  | n + 1 =>
    let Q := (parityNodesAux n).rename Fin.castSucc
    let q0 : BranchingProgram.Nodes (Fin (n + 1)) Bool (2 * n + 3) :=
      Q.node (.branch (Fin.last n) fun a =>
        if a then ⟨2 * n + 1, by omega⟩ else ⟨2 * n, by omega⟩)
    q0.node (.branch (Fin.last n) fun a =>
      if a then ⟨2 * n, by omega⟩ else ⟨2 * n + 1, by omega⟩)

private theorem parity_last_xor {m : ℕ} (x : BitString (m + 1)) :
    parity (m + 1) x = (x (Fin.last m) ^^ parity m fun i => x i.castSucc) := by
  have hx : x = Fin.snoc (fun i : Fin m => x i.castSucc) (x (Fin.last m)) := by
    funext i
    induction i using Fin.lastCases <;> simp
  conv_lhs => rw [hx]
  rw [parity_snoc, Bool.xor_comm]

private theorem parityNodesAux_spec :
    ∀ (n : ℕ),
      (parityNodesAux n).branchCount = 2 * n ∧
      (∀ x : BitString n,
        (parityNodesAux n).eval x ⟨2 * n, by omega⟩ = parity n x ∧
        (parityNodesAux n).eval x ⟨2 * n + 1, by omega⟩ = !(parity n x))
  | 0 => ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
  | n + 1 => by
    obtain ⟨hq, hev⟩ := parityNodesAux_spec n
    refine ⟨?_, fun x => ?_⟩
    · simp only [parityNodesAux, BranchingProgram.Nodes.branchCount,
        BranchingProgram.Nodes.branchCount_rename, hq]
      omega
    · have ih := hev (fun i => x i.castSucc)
      have hcast0 : (⟨2 * n, by omega⟩ : Fin (2 * n + 2)).castSucc =
          (⟨2 * n, by omega⟩ : Fin (2 * n + 3)) := rfl
      have hcast1 : (⟨2 * n + 1, by omega⟩ : Fin (2 * n + 2)).castSucc =
          (⟨2 * n + 1, by omega⟩ : Fin (2 * n + 3)) := rfl
      have hlast0 : (⟨2 * (n + 1), by omega⟩ : Fin (2 * (n + 1) + 2)) =
          (Fin.last (2 * n + 2)).castSucc := by
        apply Fin.ext; simp; omega
      have hlast1 : (⟨2 * (n + 1) + 1, by omega⟩ : Fin (2 * (n + 1) + 2)) =
          Fin.last (2 * n + 3) := by
        apply Fin.ext; simp; omega
      rw [hlast0, hlast1]
      constructor
      · dsimp only [parityNodesAux]
        rw [BranchingProgram.Nodes.eval_node_castSucc,
          BranchingProgram.Nodes.eval_node_last_branch, parity_last_xor]
        cases x (Fin.last n)
        · simp only [Bool.false_eq_true, ↓reduceIte, BranchingProgram.Nodes.eval_rename]
          simpa [Function.comp_def] using ih.1
        · simp only [↓reduceIte, BranchingProgram.Nodes.eval_rename]
          simpa [Function.comp_def, Bool.true_xor] using ih.2
      · dsimp only [parityNodesAux]
        rw [BranchingProgram.Nodes.eval_node_last_branch, parity_last_xor]
        cases x (Fin.last n)
        · simp only [Bool.false_eq_true, ↓reduceIte, ← hcast1,
            BranchingProgram.Nodes.eval_node_castSucc, BranchingProgram.Nodes.eval_rename]
          simpa [Function.comp_def] using ih.2
        · simp only [↓reduceIte, ← hcast0,
            BranchingProgram.Nodes.eval_node_castSucc, BranchingProgram.Nodes.eval_rename]
          simpa [Function.comp_def, Bool.true_xor] using ih.1

/-- `bpQuerySize (parity n) ≤ 2 * n`. -/
theorem bpQuerySize_parity_le (n : ℕ) : bpQuerySize (parity n) ≤ 2 * n := by
  let P : BranchingProgram (Fin n) Bool :=
    { nodes := parityNodesAux n, start := ⟨2 * n, by omega⟩ }
  have hspec := parityNodesAux_spec n
  calc bpQuerySize (parity n) ≤ P.branchCount :=
        bpQuerySize_le (funext fun x => (hspec.2 x).1)
    _ = 2 * n := hspec.1

/-- **Exact sharpness of `Γ_BP = 1` on `parity n`**: under `R_p`, the expected branching-program
query size of `parity n ∘ ρ.fill` is at least `p * n` (and at most `2 * p * n`). -/
theorem mul_le_rpExpect_bpQuerySize_parity (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * (n : ℝ) ≤
      ∑ ρ : PartialAssignment (Fin n), rpWeight p ρ * (bpQuerySize (parity n ∘ ρ.fill) : ℝ) := by
  have hexp_free :
      ∑ ρ : PartialAssignment (Fin n), rpWeight p ρ * (#ρ.free : ℝ) = p * (n : ℝ) := by
    have hcard : ∀ ρ : PartialAssignment (Fin n),
        rpWeight p ρ * (#ρ.free : ℝ) =
          ∑ i : Fin n, if ρ i = none then rpWeight p ρ else 0 := by
      intro ρ
      have hf : (#ρ.free : ℝ) = ∑ i : Fin n, if ρ i = none then (1 : ℝ) else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rfl
      rw [hf, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    simp_rw [hcard]
    rw [Finset.sum_comm]
    simp_rw [sum_rpWeight_indicator_none p]
    simp [mul_comm]
  rw [← hexp_free]
  refine Finset.sum_le_sum fun ρ _ =>
    mul_le_mul_of_nonneg_left ?_ (rpWeight_nonneg hp0 hp1 ρ)
  exact_mod_cast card_free_le_bpQuerySize_parity_restrict ρ

end SemanticAndShrinkage

/-! ### Section 6: Branching-Program Shannon Counting -/

section ShannonCounting

/-- Canonical encoding of a `q`-query sink-compressed branching program on `Fin b`: each query node
`j : Fin q` specifies a variable in `Fin b` and two earlier targets in `Fin (j + 2)`, plus a start
index in `Fin (q + 2)`. -/
private abbrev CanonBP (b q : ℕ) : Type :=
  ((j : Fin q) → Fin b × Fin (j.val + 2) × Fin (j.val + 2)) × Fin (q + 2)

/-- Convert a canonical branch-node triple `(coord, onFalse, onTrue)` into a branching step. -/
private def CanonBP.nodeStep {b j : ℕ} : Fin b × Fin (j + 2) × Fin (j + 2) →
    BranchingProgram.Step (Fin b) Bool (Fin (j + 2))
  | (coord, onFalse, onTrue) => .branch coord fun a => if a then onTrue else onFalse

/-- Decode a `CanonBP b q` into a topological branching program on `Fin b`. -/
private def CanonBP.toBP {b q : ℕ} (c : CanonBP b q) : BranchingProgram (Fin b) Bool where
  nodes := BranchingProgram.Nodes.ofFn fun k hk =>
    match k, hk with
    | 0, _ => .sink false
    | 1, _ => .sink true
    | j + 2, hj => CanonBP.nodeStep (c.1 ⟨j, by omega⟩)
  start := c.2

/-- Upper bound on the number of `CanonBP b q` encodings. -/
private theorem card_canonBP_le (b q : ℕ) :
    Fintype.card (CanonBP b q) ≤ (q + 2) * (b * (q + 2) ^ 2) ^ q := by
  rw [Fintype.card_prod, Fintype.card_fin, mul_comm, Fintype.card_pi]
  refine Nat.mul_le_mul_left (q + 2) ?_
  calc ∏ j : Fin q, Fintype.card (Fin b × Fin (j.val + 2) × Fin (j.val + 2))
      = ∏ j : Fin q, (b * ((j.val + 2) * (j.val + 2))) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        simp [Fintype.card_prod, Fintype.card_fin]
    _ ≤ ∏ _j : Fin q, (b * (q + 2) ^ 2) := by
        refine Finset.prod_le_prod fun j _ => ?_
        rw [sq]
        have hj : j.val + 2 ≤ q + 2 := by omega
        exact Nat.mul_le_mul_left b (Nat.mul_le_mul hj hj)
    _ = (b * (q + 2) ^ 2) ^ q := by simp

/-- Extending a canonical `CanonBP` encoding by one `.branch` node preserves evaluation. -/
private theorem exists_canonBP_step {b m q : ℕ} (hb : 1 ≤ b) (hmq : m + 1 ≤ q)
    (Q : BranchingProgram.Nodes (Fin b) Bool (m + 2))
    (step₀ : (j : Fin m) → Fin b × Fin (j.val + 2) × Fin (j.val + 2))
    (hstep₀ : ∀ (v : Fin (m + 2)) (x : BitString b),
      (CanonBP.toBP (step₀, v)).eval x = Q.eval x v)
    (i : Fin b) (c₀ c₁ : Fin (m + 2)) :
    ∃ step' : (j : Fin q) → Fin b × Fin (j.val + 2) × Fin (j.val + 2),
      ∀ (v : Fin (m + 1 + 2)) (x : BitString b),
        (CanonBP.toBP (step', v.castLE (by omega))).eval x =
          (Q.node (.branch i fun a => if a then c₁ else c₀)).eval x v := by
  let step' : (j : Fin q) → Fin b × Fin (j.val + 2) × Fin (j.val + 2) := fun j =>
    if hjm : j.val < m then
      step₀ ⟨j.val, hjm⟩
    else if hjeq : j.val = m then
      (i, c₀.cast (by omega), c₁.cast (by omega))
    else
      (⟨0, hb⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)
  refine ⟨step', fun v x => ?_⟩
  have hlt_agree : ∀ (u : Fin (m + 2)),
      (CanonBP.toBP (step', u.castLE (by omega))).eval x =
        (CanonBP.toBP (step₀, u)).eval x := by
    intro u
    obtain ⟨uval, hu⟩ := u
    induction uval using Nat.strong_induction_on with
    | ind uval ihu =>
      dsimp only [CanonBP.toBP, BranchingProgram.eval]
      match uval with
      | 0 =>
        have h0' : (⟨0, hu⟩ : Fin (m + 2)).castLE (by omega : m + 2 ≤ q + 2) =
            (⟨0, by omega⟩ : Fin (q + 2)) := rfl
        rw [h0', BranchingProgram.Nodes.eval_ofFn_sink x _ 0 (by omega) rfl,
          BranchingProgram.Nodes.eval_ofFn_sink x _ 0 (by omega) rfl]
      | 1 =>
        have h1' : (⟨1, hu⟩ : Fin (m + 2)).castLE (by omega : m + 2 ≤ q + 2) =
            (⟨1, by omega⟩ : Fin (q + 2)) := rfl
        rw [h1', BranchingProgram.Nodes.eval_ofFn_sink x _ 1 (by omega) rfl,
          BranchingProgram.Nodes.eval_ofFn_sink x _ 1 (by omega) rfl]
      | j + 2 =>
        have hjm : j < m := by omega
        have hj' : (⟨j + 2, hu⟩ : Fin (m + 2)).castLE (by omega : m + 2 ≤ q + 2) =
            (⟨j + 2, by omega⟩ : Fin (q + 2)) := rfl
        have hstep_eq : step' ⟨j, by omega⟩ = step₀ ⟨j, hjm⟩ := by simp [step', hjm]
        rcases hnode : step₀ ⟨j, hjm⟩ with ⟨coord, onFalse, onTrue⟩
        rw [hj',
          BranchingProgram.Nodes.eval_ofFn_branch x _ (j + 2) (by omega)
            (by dsimp only; rw [hstep_eq, hnode]; rfl),
          BranchingProgram.Nodes.eval_ofFn_branch x _ (j + 2) (by omega)
            (by dsimp only; rw [hnode]; rfl)]
        cases x coord
        · exact ihu onFalse.val onFalse.isLt (by omega)
        · exact ihu onTrue.val onTrue.isLt (by omega)
  induction v using Fin.lastCases with
  | cast u =>
    simpa [BranchingProgram.Nodes.eval_node_castSucc] using (hlt_agree u).trans (hstep₀ u x)
  | last =>
    dsimp only [CanonBP.toBP, BranchingProgram.eval]
    have hlast : (Fin.last (m + 2)).castLE (by omega : m + 1 + 2 ≤ q + 2) =
        (⟨m + 2, by omega⟩ : Fin (q + 2)) := rfl
    have hstep_m : step' ⟨m, by omega⟩ = (i, c₀, c₁) := by simp [step']
    rw [hlast,
      BranchingProgram.Nodes.eval_ofFn_branch x _ (m + 2) (by omega)
        (by dsimp only; rw [hstep_m]; rfl),
      BranchingProgram.Nodes.eval_node_last_branch]
    cases x i
    · exact (hlt_agree c₀).trans (hstep₀ c₀ x)
    · exact (hlt_agree c₁).trans (hstep₀ c₁ x)

/-- One branch step of `Nodes.restrictAux`, extracted to keep dependent pattern matching simple. -/
private def restrictBranchAux {b k : ℕ}
    (r : (m : ℕ) × BranchingProgram.Nodes (Fin b) Bool (m + 2) × (Fin k → Fin (m + 2)))
    (i : Fin b) (next : Bool → Fin k) : Option Bool →
    (m : ℕ) × BranchingProgram.Nodes (Fin b) Bool (m + 2) × (Fin (k + 1) → Fin (m + 2))
  | some bit => ⟨r.1, r.2.1, Fin.lastCases (r.2.2 (next bit)) r.2.2⟩
  | none =>
    ⟨r.1 + 1, r.2.1.node (.branch i fun a => r.2.2 (next a)),
      Fin.lastCases (Fin.last (r.1 + 2)) fun u => (r.2.2 u).castSucc⟩

private theorem exists_canonBP_restrictBranchAux {b k : ℕ} (hb : 1 ≤ b)
    (r : (m : ℕ) × BranchingProgram.Nodes (Fin b) Bool (m + 2) × (Fin k → Fin (m + 2)))
    (ihr : ∀ {q' : ℕ} (hq' : r.1 ≤ q'),
      ∃ step : (j : Fin q') → Fin b × Fin (j.val + 2) × Fin (j.val + 2),
        ∀ (v : Fin (r.1 + 2)) (x : BitString b),
          (CanonBP.toBP (step, v.castLE (by omega))).eval x = r.2.1.eval x v)
    (i : Fin b) (next : Bool → Fin k) (o : Option Bool)
    {q : ℕ} (hq : (restrictBranchAux r i next o).1 ≤ q) :
    ∃ step : (j : Fin q) → Fin b × Fin (j.val + 2) × Fin (j.val + 2),
      ∀ (v : Fin ((restrictBranchAux r i next o).1 + 2)) (x : BitString b),
        (CanonBP.toBP (step, v.castLE (by omega))).eval x =
          (restrictBranchAux r i next o).2.1.eval x v := by
  cases o with
  | some bit => exact ihr hq
  | none =>
    obtain ⟨step₀, hstep₀⟩ := ihr (q' := r.1) le_rfl
    have hstep₀' : ∀ (v : Fin (r.1 + 2)) (x : BitString b),
        (CanonBP.toBP (step₀, v)).eval x = r.2.1.eval x v := fun v x => hstep₀ v x
    obtain ⟨step', hstep'⟩ := exists_canonBP_step hb hq r.2.1 step₀ hstep₀' i
      (r.2.2 (next false)) (r.2.2 (next true))
    refine ⟨step', fun v x => ?_⟩
    have hfn : (fun a : Bool => if a then r.2.2 (next true) else r.2.2 (next false)) =
        (fun a : Bool => r.2.2 (next a)) := funext fun a => by cases a <;> rfl
    change (CanonBP.toBP (step', v.castLE (by omega))).eval x =
      (r.2.1.node (.branch i fun a => r.2.2 (next a))).eval x v
    rw [← hfn]
    exact hstep' v x

/-- Extract a canonical `CanonBP` encoding from a sink-compressed table produced by
`Nodes.restrictAux`. -/
private theorem exists_canonBP_of_restrictAux {b : ℕ} (hb : 1 ≤ b) :
    ∀ {k : ℕ} (P : BranchingProgram.Nodes (Fin b) Bool k) (ρ : PartialAssignment (Fin b))
      {q : ℕ} (hq : (P.restrictAux ρ).1 ≤ q),
      ∃ step : (j : Fin q) → Fin b × Fin (j.val + 2) × Fin (j.val + 2),
        ∀ (v : Fin ((P.restrictAux ρ).1 + 2)) (x : BitString b),
          (CanonBP.toBP (step, v.castLE (by omega))).eval x =
            (P.restrictAux ρ).2.1.eval x v := by
  intro k P ρ
  induction P with
  | empty =>
    intro q _
    refine ⟨fun _ => (⟨0, hb⟩, ⟨0, by omega⟩, ⟨0, by omega⟩), fun v x => ?_⟩
    dsimp only [CanonBP.toBP, BranchingProgram.eval, BranchingProgram.Nodes.restrictAux]
    fin_cases v
    · exact BranchingProgram.Nodes.eval_ofFn_sink x _ 0 (by omega) rfl
    · exact BranchingProgram.Nodes.eval_ofFn_sink x _ 1 (by omega) rfl
  | node P step ih =>
    cases step with
    | sink bit =>
      intro q hq
      simpa [BranchingProgram.Nodes.restrictAux] using ih hq
    | branch i next =>
      intro q hq
      exact exists_canonBP_restrictBranchAux hb (P.restrictAux ρ) (fun hq' => ih hq')
        i next (ρ i) hq

/-- Every `b`-bit Boolean function (`b ≥ 1`) with `bpQuerySize f ≤ q` is represented by some
`CanonBP b q`. -/
private theorem exists_canonBP_eval_eq {b q : ℕ} (hb : 1 ≤ b) {f : BooleanFunction b}
    (hf : bpQuerySize f ≤ q) : ∃ c : CanonBP b q, c.toBP.eval = f := by
  obtain ⟨P, hP, hPq⟩ := exists_bp_eval_eq_branchCount_eq f
  have hm : (P.nodes.restrictAux .empty).1 ≤ q := by
    rw [P.nodes.restrictAux_fst_eq_branchCountIn .empty]
    have hfree : (PartialAssignment.empty : PartialAssignment (Fin b)).free = univ := by
      ext i; simp
    rw [hfree, P.nodes.branchCountIn_univ]
    exact hPq.le.trans hf
  obtain ⟨step, hstep⟩ := exists_canonBP_of_restrictAux hb P.nodes .empty hm
  refine ⟨(step, ((P.nodes.restrictAux .empty).2.2 P.start).castLE (by omega)), funext fun x => ?_⟩
  rw [hstep ((P.nodes.restrictAux .empty).2.2 P.start) x]
  have hev := P.eval_restrict .empty x
  rw [← hP]
  simpa [BranchingProgram.restrict, BranchingProgram.eval] using hev

/-- **Branching-program function counting**: at most `(q + 2) * (b * (q + 2) ^ 2) ^ q` distinct
`b`-bit Boolean functions have branching-program query size at most `q`. -/
theorem card_bpQuerySize_le {b q : ℕ} (hb : 1 ≤ b) :
    #{f : BooleanFunction b | bpQuerySize f ≤ q} ≤ (q + 2) * (b * (q + 2) ^ 2) ^ q := by
  have hsub : (univ.filter fun f : BooleanFunction b => bpQuerySize f ≤ q) ⊆
      univ.image (fun c : CanonBP b q => c.toBP.eval) := by
    intro f hf
    rw [Finset.mem_filter] at hf
    rw [Finset.mem_image]
    obtain ⟨c, hc⟩ := exists_canonBP_eval_eq hb hf.2
    exact ⟨c, mem_univ c, hc⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
    (by simpa [Finset.card_univ] using card_canonBP_le b q))

/-- Elementary power-of-2 cap on the counting bound: whenever `q + 2 ≤ 2 ^ b`,
`(q + 2) * (b * (q + 2) ^ 2) ^ q ≤ 2 ^ (b + 3 * b * q)`. -/
private theorem canonBP_bound_le_two_pow {b q : ℕ} (hq : q + 2 ≤ 2 ^ b) :
    (q + 2) * (b * (q + 2) ^ 2) ^ q ≤ 2 ^ (b + 3 * b * q) := by
  have hb : b ≤ 2 ^ b := Nat.le_of_lt Nat.lt_two_pow_self
  calc (q + 2) * (b * (q + 2) ^ 2) ^ q
      ≤ 2 ^ b * (2 ^ b * (2 ^ b) ^ 2) ^ q := by gcongr
    _ = 2 ^ b * (2 ^ (3 * b)) ^ q := by
        congr 2; rw [← pow_mul, ← pow_add]; congr 1; ring
    _ = 2 ^ (b + 3 * b * q) := by rw [← pow_mul, ← pow_add]

private theorem four_mul_lt_two_pow {b : ℕ} (hb : 5 ≤ b) : 4 * b < 2 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have : 4 * (k + 1) < 2 ^ k * 2 := by omega
    simpa [pow_succ] using this

/-- **Shannon counting lower bound for deterministic branching programs**: for every `b ≥ 5`,
there exists a `b`-bit Boolean function `h` with `2 ^ b < 4 * b * bpQuerySize h`. -/
theorem exists_hard_function_bpQuerySize {b : ℕ} (hb : 5 ≤ b) :
    ∃ h : BooleanFunction b, 2 ^ b < 4 * b * bpQuerySize h := by
  have h4b : 4 * b < 2 ^ b := four_mul_lt_two_pow hb
  set q := 2 ^ b / (4 * b)
  have h4bq : 4 * b * q ≤ 2 ^ b := Nat.mul_div_le (2 ^ b) (4 * b)
  have hq2 : q + 2 ≤ 2 ^ b := by
    have : q ≤ 2 ^ b / 20 := Nat.div_le_div_left (by omega) (by omega)
    omega
  have hexp : b + 3 * b * q < 2 ^ b := by
    have : 4 * (b + 3 * b * q) < 4 * 2 ^ b := by linarith
    omega
  have hcard : #{f : BooleanFunction b | bpQuerySize f ≤ q} < Fintype.card (BooleanFunction b) := by
    calc #{f : BooleanFunction b | bpQuerySize f ≤ q}
        ≤ (q + 2) * (b * (q + 2) ^ 2) ^ q := card_bpQuerySize_le (by omega)
      _ ≤ 2 ^ (b + 3 * b * q) := canonBP_bound_le_two_pow hq2
      _ < 2 ^ (2 ^ b) := Nat.pow_lt_pow_right (by decide) hexp
      _ = Fintype.card (BooleanFunction b) := by simp [BooleanFunction, BitString]
  have hne : (univ.filter fun f : BooleanFunction b => ¬ bpQuerySize f ≤ q).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    have hall : (univ.filter fun f : BooleanFunction b => bpQuerySize f ≤ q) = univ := by
      ext f
      simp only [Finset.mem_filter, mem_univ, true_and, iff_true]
      by_contra hnot
      have hmem : f ∈ univ.filter fun f : BooleanFunction b => ¬ bpQuerySize f ≤ q := by
        simp only [Finset.mem_filter, mem_univ, true_and]
        exact hnot
      rw [hemp] at hmem
      exact Finset.notMem_empty f hmem
    rw [hall, Finset.card_univ] at hcard
    exact lt_irrefl _ hcard
  obtain ⟨h, hh⟩ := hne
  rw [Finset.mem_filter] at hh
  have hgt : q < bpQuerySize h := Nat.lt_of_not_ge hh.2
  have hdiv : 2 ^ b < 4 * b * (q + 1) := by
    simpa [q] using Nat.lt_mul_div_succ (2 ^ b) (by omega : 0 < 4 * b)
  exact ⟨h, lt_of_lt_of_le hdiv (Nat.mul_le_mul_left (4 * b) hgt)⟩

end ShannonCounting

/-! ### Section 7: 1-Per-Block Shrinkage and `Ω(N² / log² N)` Andreev Bounds -/

section AndreevBranchingProgram

/-- The `b`-element free variable set selecting coordinate `(j, t j)` in each block `j : Fin b`. -/
private def blockFreeSet {b m : ℕ} (t : Fin b → Fin m) : Finset (Fin (b * m)) :=
  univ.image fun j : Fin b => finProdFinEquiv (j, t j)

/-- Parity of the fixed bits `z` in block `j` outside the selected live coordinate `t j`. -/
private def blockRestParity {b m : ℕ} (t : Fin b → Fin m) (z : BitString (b * m)) (j : Fin b) :
    Bool :=
  parityOn (univ.erase (t j)) (fun r : Fin m => z (finProdFinEquiv (j, r)))

/-- Parity-inverting block embedding: sets coordinate `(j, t j)` to
`x j ^^ blockRestParity t z j` and every other coordinate to `z`, so that block `j` has exact
parity `x j`. -/
private def blockEmbed {b m : ℕ} (t : Fin b → Fin m) (z : BitString (b * m))
    (x : BitString b) : BitString (b * m) :=
  (blockFreeSet t).piecewise
    (fun u => x (finProdFinEquiv.symm u).1 ^^ blockRestParity t z (finProdFinEquiv.symm u).1) z

private theorem mem_blockFreeSet_iff {b m : ℕ} (t : Fin b → Fin m) (u : Fin (b * m)) :
    u ∈ blockFreeSet t ↔ (finProdFinEquiv.symm u).2 = t (finProdFinEquiv.symm u).1 := by
  simp only [blockFreeSet, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    simp
  · intro h
    refine ⟨(finProdFinEquiv.symm u).1, ?_⟩
    rw [← h, Prod.mk.eta, Equiv.apply_symm_apply]

private theorem parity_blockEmbed {b m : ℕ} (t : Fin b → Fin m) (z : BitString (b * m))
    (x : BitString b) (j : Fin b) :
    parity m (fun r : Fin m => blockEmbed t z x (finProdFinEquiv (j, r))) = x j := by
  rw [parity, parityOn_eq_xor_erase (mem_univ (t j))]
  have hat : blockEmbed t z x (finProdFinEquiv (j, t j)) = (x j ^^ blockRestParity t z j) := by
    have hmem : finProdFinEquiv (j, t j) ∈ blockFreeSet t :=
      mem_image.2 ⟨j, mem_univ j, rfl⟩
    simp [blockEmbed, Finset.piecewise, hmem]
  have hrest :
      parityOn (univ.erase (t j)) (fun r : Fin m => blockEmbed t z x (finProdFinEquiv (j, r))) =
        blockRestParity t z j := by
    unfold blockRestParity
    simp only [parityOn_eq_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hne : r ≠ t j := ne_of_mem_erase hr
    have hnot : finProdFinEquiv (j, r) ∉ blockFreeSet t := by
      rw [mem_blockFreeSet_iff]
      simpa using hne
    simp [blockEmbed, Finset.piecewise, hnot]
  rw [hat, hrest, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

private theorem blockEmbed_pair_injective {b m : ℕ} (t : Fin b → Fin m) :
    Function.Injective fun p : BitString (b * m) × BitString b =>
      (blockEmbed t p.1 p.2, fun j : Fin b => p.1 (finProdFinEquiv (j, t j))) := by
  rintro ⟨z, u⟩ ⟨z', u'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hy, hv⟩ := h
  have hfree (j : Fin b) : finProdFinEquiv (j, t j) ∈ blockFreeSet t :=
    mem_image.2 ⟨j, mem_univ j, rfl⟩
  have hz : z = z' := by
    funext i
    by_cases hi : i ∈ blockFreeSet t
    · obtain ⟨j, -, rfl⟩ := mem_image.1 hi
      exact congrFun hv j
    · have hyi := congrFun hy i
      simp only [blockEmbed, Finset.piecewise_eq_of_notMem _ _ _ hi] at hyi
      exact hyi
  subst hz
  refine Prod.ext rfl (funext fun j => ?_)
  have hyj := congrFun hy (finProdFinEquiv (j, t j))
  simp only [blockEmbed, Finset.piecewise_eq_of_mem _ _ _ (hfree j), Equiv.symm_apply_apply]
    at hyj
  exact Bool.xor_left_inj.1 hyj

private theorem sum_sum_blockEmbed {b m : ℕ} (t : Fin b → Fin m) (φ : BitString (b * m) → ℝ) :
    ∑ z : BitString (b * m), ∑ u : BitString b, φ (blockEmbed t z u) =
      2 ^ b * ∑ y : BitString (b * m), φ y := by
  have hbij : Function.Bijective fun p : BitString (b * m) × BitString b =>
      (blockEmbed t p.1 p.2, fun j : Fin b => p.1 (finProdFinEquiv (j, t j))) :=
    Finite.injective_iff_bijective.1 (blockEmbed_pair_injective t)
  calc ∑ z : BitString (b * m), ∑ u : BitString b, φ (blockEmbed t z u)
      = ∑ p : BitString (b * m) × BitString b, φ (blockEmbed t p.1 p.2) :=
        (Fintype.sum_prod_type' (fun z u => φ (blockEmbed t z u))).symm
    _ = ∑ q : BitString (b * m) × BitString b, φ q.1 :=
        Fintype.sum_bijective _ hbij _ _ fun _ => rfl
    _ = ∑ y : BitString (b * m), ∑ _v : BitString b, φ y :=
        Fintype.sum_prod_type' (fun y (_ : BitString b) => φ y)
    _ = 2 ^ b * ∑ y : BitString (b * m), φ y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

private theorem andreev_append_blockEmbed {b m : ℕ} (h : BooleanFunction b)
    (t : Fin b → Fin m) (z : BitString (b * m)) (x : BitString b) :
    andreev b m
        (Fin.append ((BitString.equivFin b).arrowCongr (Equiv.refl Bool) h) (blockEmbed t z x)) =
      h x := by
  unfold andreev
  have hpar : (fun j => parity m fun r =>
      (Fin.append ((BitString.equivFin b).arrowCongr (Equiv.refl Bool) h) (blockEmbed t z x))
        (andreevBlockVar b m j r)) = x := by
    funext j
    simpa [andreevBlockVar, Fin.append] using parity_blockEmbed t z x j
  rw [hpar]
  simp [andreevTableIndex, Fin.append]

/-- Number of query nodes in `P : BranchingProgram (Fin (2 ^ b + b * m)) Bool` reading one of the
`b` selected block variables `andreevBlockVar b m j (t j)`. Depends only on `P` and `t`. -/
@[expose] def blockQueryCount {b m : ℕ} (P : BranchingProgram (Fin (2 ^ b + b * m)) Bool)
    (t : Fin b → Fin m) : ℕ :=
  ∑ j : Fin b, P.branchCountIn {andreevBlockVar b m j (t j)}

/-- Partial assignment on Andreev's `2 ^ b + b * m` inputs fixing the truth-table prefix to `h`,
leaving coordinate `(j, t j)` free in each block `j`, and fixing all other block bits to `z`. -/
private def andreevBlockRestrict {b m : ℕ} (h : BooleanFunction b) (t : Fin b → Fin m)
    (z : BitString (b * m)) : PartialAssignment (Fin (2 ^ b + b * m)) :=
  Fin.addCases
    (fun idx => some (h ((BitString.equivFin b).symm idx)))
    (fun u => if u ∈ blockFreeSet t then none else some (z u))

private theorem free_andreevBlockRestrict {b m : ℕ} (h : BooleanFunction b)
    (t : Fin b → Fin m) (z : BitString (b * m)) :
    (andreevBlockRestrict h t z).free =
      univ.image (fun j : Fin b => andreevBlockVar b m j (t j)) := by
  ext w
  simp only [PartialAssignment.mem_free, Finset.mem_image, mem_univ, true_and]
  induction w using Fin.addCases with
  | left idx =>
    simp only [andreevBlockRestrict, Fin.addCases_left, reduceCtorEq, false_iff, not_exists]
    intro j hj
    have hval := congrArg Fin.val hj
    simp only [andreevBlockVar, Fin.val_natAdd, Fin.val_castAdd] at hval
    omega
  | right u =>
    simp only [andreevBlockRestrict, Fin.addCases_right, andreevBlockVar]
    constructor
    · intro hnone
      by_cases hu : u ∈ blockFreeSet t
      · simp only [blockFreeSet, Finset.mem_image, mem_univ, true_and] at hu
        obtain ⟨j, rfl⟩ := hu
        exact ⟨j, rfl⟩
      · simp [hu] at hnone
    · rintro ⟨j, hj⟩
      have hu : u = finProdFinEquiv (j, t j) := (Fin.natAdd_injective _ _ hj).symm
      subst hu
      have hmem : finProdFinEquiv (j, t j) ∈ blockFreeSet t :=
        Finset.mem_image.2 ⟨j, mem_univ j, rfl⟩
      simp [hmem]

private theorem andreevBlockVar_diag_injective {b m : ℕ} (t : Fin b → Fin m) :
    Function.Injective (fun j : Fin b => andreevBlockVar b m j (t j)) :=
  fun _ _ h => (Prod.ext_iff.1 (finProdFinEquiv.injective (Fin.natAdd_injective _ _ h))).1

/-- Restrict `P` to the `b`-bit Boolean function `u ↦ P(h, blockEmbed t z u)` (`b ≥ 1`) by
applying `P.restrict (andreevBlockRestrict h t z)`, projecting to `Fin b`, and flipping each
coordinate `j` by `blockRestParity t z j`. -/
private def restrictBlock {b m : ℕ} (hb : 1 ≤ b)
    (P : BranchingProgram (Fin (2 ^ b + b * m)) Bool)
    (h : BooleanFunction b) (t : Fin b → Fin m) (z : BitString (b * m)) :
    BranchingProgram (Fin b) Bool :=
  let proj : Fin (2 ^ b + b * m) → Fin b :=
    Fin.addCases (fun _ => ⟨0, hb⟩) (fun u => (finProdFinEquiv.symm u).1)
  ((P.restrict (andreevBlockRestrict h t z)).rename proj).flipCoords (blockRestParity t z)

private theorem eval_restrictBlock {b m : ℕ} (hb : 1 ≤ b)
    (P : BranchingProgram (Fin (2 ^ b + b * m)) Bool)
    (h : BooleanFunction b) (t : Fin b → Fin m) (z : BitString (b * m)) (x : BitString b) :
    (restrictBlock hb P h t z).eval x =
      P.eval (Fin.append ((BitString.equivFin b).arrowCongr (Equiv.refl Bool) h)
        (blockEmbed t z x)) := by
  simp only [restrictBlock, BranchingProgram.eval_flipCoords, BranchingProgram.eval_rename,
    BranchingProgram.eval_restrict]
  congr 1
  funext w
  induction w using Fin.addCases with
  | left idx =>
    simp [andreevBlockRestrict, PartialAssignment.fill, Fin.append_left]
  | right u =>
    simp only [andreevBlockRestrict, PartialAssignment.fill, Fin.addCases_right, Fin.append_right,
      blockEmbed, Finset.piecewise, Function.comp_apply]
    by_cases hu : u ∈ blockFreeSet t <;> simp [hu]

private theorem branchCount_restrictBlock {b m : ℕ} (hb : 1 ≤ b)
    (P : BranchingProgram (Fin (2 ^ b + b * m)) Bool)
    (h : BooleanFunction b) (t : Fin b → Fin m) (z : BitString (b * m)) :
    (restrictBlock hb P h t z).branchCount = blockQueryCount P t := by
  dsimp only [restrictBlock]
  rw [BranchingProgram.branchCount_flipCoords, BranchingProgram.branchCount_rename,
    BranchingProgram.branchCount_restrict, free_andreevBlockRestrict,
    BranchingProgram.branchCountIn_eq_sum]
  rw [Finset.sum_image (fun _ _ _ _ h => andreevBlockVar_diag_injective t h)]
  rfl

/-- Exact `1`-per-block average query count:
`m * ∑ t, blockQueryCount P t ≤ m ^ b * P.branchCount`. -/
theorem mul_sum_blockQueryCount_le {b m : ℕ} (P : BranchingProgram (Fin (2 ^ b + b * m)) Bool) :
    m * ∑ t : Fin b → Fin m, blockQueryCount P t ≤ m ^ b * P.branchCount := by
  unfold blockQueryCount
  rw [Finset.sum_comm, Finset.mul_sum]
  have hper_block : ∀ j : Fin b,
      m * ∑ t : Fin b → Fin m, P.branchCountIn {andreevBlockVar b m j (t j)} =
        m ^ b * ∑ r : Fin m, P.branchCountIn {andreevBlockVar b m j r} := by
    intro j
    let e : (Fin b → Fin m) ≃ Fin m × ({k : Fin b // k ≠ j} → Fin m) :=
      Equiv.piSplitAt j (fun _ => Fin m)
    rw [← Fintype.sum_equiv e.symm
      (fun p => P.branchCountIn {andreevBlockVar b m j (e.symm p j)}) _ (fun _ => rfl),
      Fintype.sum_prod_type]
    have hinner : ∀ r : Fin m,
        (∑ g : {k : Fin b // k ≠ j} → Fin m,
          P.branchCountIn {andreevBlockVar b m j (e.symm (r, g) j)}) =
        m ^ (b - 1) * P.branchCountIn {andreevBlockVar b m j r} := by
      intro r
      have hev : ∀ g, e.symm (r, g) j = r := fun g => by simp [e]
      simp_rw [hev, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_subtype_compl, Fintype.card_unique, Fintype.card_fin, smul_eq_mul]
    simp_rw [hinner, ← Finset.mul_sum]
    have hpow : m * m ^ (b - 1) = m ^ b := by
      have hb : 1 ≤ b := Nat.pos_of_ne_zero (by rintro rfl; exact j.elim0)
      rw [← pow_succ', Nat.sub_add_cancel hb]
    rw [← mul_assoc, hpow]
  rw [Finset.sum_congr rfl fun j _ => hper_block j, ← Finset.mul_sum]
  refine Nat.mul_le_mul_left (m ^ b) ?_
  have hinj : Function.Injective (fun p : Fin b × Fin m => andreevBlockVar b m p.1 p.2) :=
    fun _ _ h => finProdFinEquiv.injective (Fin.natAdd_injective _ _ h)
  calc ∑ j : Fin b, ∑ r : Fin m, P.branchCountIn {andreevBlockVar b m j r}
      = ∑ p : Fin b × Fin m, P.branchCountIn {andreevBlockVar b m p.1 p.2} :=
        (Fintype.sum_prod_type fun p : Fin b × Fin m =>
          P.branchCountIn {andreevBlockVar b m p.1 p.2}).symm
    _ = ∑ w ∈ univ.image (fun p : Fin b × Fin m => andreevBlockVar b m p.1 p.2),
          P.branchCountIn {w} :=
        (Finset.sum_image (f := fun w => P.branchCountIn {w})
          (g := fun p : Fin b × Fin m => andreevBlockVar b m p.1 p.2)
          fun _ _ _ _ h => hinj h).symm
    _ = P.branchCountIn (univ.image fun p : Fin b × Fin m => andreevBlockVar b m p.1 p.2) :=
        (P.branchCountIn_eq_sum _).symm
    _ ≤ P.branchCount := P.branchCountIn_le_branchCount _

/-- Existence of a `1`-per-block selection `t` with `blockQueryCount P t * m ≤ P.branchCount`. -/
theorem exists_blockQueryCount_mul_le {b m : ℕ} (hm : 1 ≤ m)
    (P : BranchingProgram (Fin (2 ^ b + b * m)) Bool) :
    ∃ t : Fin b → Fin m, blockQueryCount P t * m ≤ P.branchCount := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨t, -, hmin⟩ := Finset.exists_min_image (univ : Finset (Fin b → Fin m))
    (blockQueryCount P) Finset.univ_nonempty
  refine ⟨t, ?_⟩
  have hsum := mul_sum_blockQueryCount_le P
  have hle : m ^ b * blockQueryCount P t ≤ ∑ t' : Fin b → Fin m, blockQueryCount P t' := by
    calc _ = ∑ _t' : Fin b → Fin m, blockQueryCount P t := by simp [Finset.sum_const]
      _ ≤ _ := Finset.sum_le_sum fun t' _ => hmin t' (mem_univ t')
  have hmul : m ^ b * (blockQueryCount P t * m) ≤ m ^ b * P.branchCount := by
    calc _ = m * (m ^ b * blockQueryCount P t) := by ring
      _ ≤ m * ∑ t' : Fin b → Fin m, blockQueryCount P t' := Nat.mul_le_mul_left m hle
      _ ≤ m ^ b * P.branchCount := hsum
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-- **Universal worst-case Andreev branching-program reduction**: for every `b ≥ 1`, `m ≥ 1`, and
`h : BooleanFunction b`, `bpQuerySize h * m ≤ bpQuerySize (andreev b m)`. -/
theorem bpQuerySize_mul_le_bpQuerySize_andreev {b m : ℕ} (hb : 1 ≤ b) (hm : 1 ≤ m)
    (h : BooleanFunction b) : bpQuerySize h * m ≤ bpQuerySize (andreev b m) := by
  obtain ⟨P, hP, hPq⟩ := exists_bp_eval_eq_branchCount_eq (andreev b m)
  obtain ⟨t, ht⟩ := exists_blockQueryCount_mul_le hm P
  let Q := restrictBlock hb P h t (fun _ => false)
  have hQeval : Q.eval = h := funext fun x => by
    rw [eval_restrictBlock hb P h t _ x, hP, andreev_append_blockEmbed]
  have hQbp : bpQuerySize h ≤ blockQueryCount P t := by
    rw [← branchCount_restrictBlock hb P h t (fun _ => false)]
    exact bpQuerySize_le hQeval
  calc bpQuerySize h * m ≤ blockQueryCount P t * m := Nat.mul_le_mul_right m hQbp
    _ ≤ P.branchCount := ht
    _ = bpQuerySize (andreev b m) := hPq

/-- **Worst-case `Ω(N² / log² N)` Andreev lower bound for deterministic branching programs**:
for every `b ≥ 5` with `m = 2 ^ b / b` and `N = 2 ^ b + b * m`,
`N ^ 2 ≤ 32 * b ^ 2 * bpQuerySize (andreev b m)`. -/
theorem pow_two_le_mul_bpQuerySize_andreev_div {b : ℕ} (hb : 5 ≤ b) :
    (2 ^ b + b * (2 ^ b / b)) ^ 2 ≤ 32 * b ^ 2 * bpQuerySize (andreev b (2 ^ b / b)) := by
  have h4b : 4 * b < 2 ^ b := four_mul_lt_two_pow hb
  have hm : 1 ≤ 2 ^ b / b := Nat.div_pos (by omega) (by omega)
  obtain ⟨h, hh⟩ := exists_hard_function_bpQuerySize hb
  have hred := bpQuerySize_mul_le_bpQuerySize_andreev (by omega) hm h
  have hN : 2 ^ b + b * (2 ^ b / b) ≤ 2 * 2 ^ b := by
    have := Nat.mul_div_le (2 ^ b) b; omega
  have hbm : 2 ^ b ≤ 2 * (b * (2 ^ b / b)) := by
    have hrem := Nat.div_add_mod (2 ^ b) b
    have hmod := Nat.mod_lt (2 ^ b) (by omega : 0 < b)
    omega
  calc (2 ^ b + b * (2 ^ b / b)) ^ 2 ≤ (2 * 2 ^ b) ^ 2 := Nat.pow_le_pow_left hN 2
    _ = 4 * (2 ^ b * 2 ^ b) := by ring
    _ ≤ 4 * (2 ^ b * (2 * (b * (2 ^ b / b)))) := by gcongr
    _ = 8 * b * (2 ^ b * (2 ^ b / b)) := by ring
    _ ≤ 8 * b * (4 * b * bpQuerySize h * (2 ^ b / b)) := by gcongr
    _ = 32 * b ^ 2 * (bpQuerySize h * (2 ^ b / b)) := by ring
    _ ≤ 32 * b ^ 2 * bpQuerySize (andreev b (2 ^ b / b)) := Nat.mul_le_mul_left _ hred

/-! ### Section 8: Average-Case `Ω(ε² N² / log² N)` Andreev Lower Bound for Branching Programs -/

/-- Exact uniformity of the block embedding for any branching program `P` and any single fixed
block selection `t : Fin b → Fin m`. -/
private theorem sum_sum_agree_restrictBlock {b m : ℕ} (hb : 1 ≤ b)
    (P : BranchingProgram (Fin (2 ^ b + b * m)) Bool) (t : Fin b → Fin m) :
    ∑ z : BitString (b * m), ∑ h : BooleanFunction b,
        (#{u : BitString b | (restrictBlock hb P h t z).eval u = h u} : ℝ) =
      (2 ^ b : ℝ) * (#{w : BitString (2 ^ b + b * m) | P.eval w = andreev b m w} : ℝ) := by
  let enc : BooleanFunction b ≃ BitString (2 ^ b) :=
    (BitString.equivFin b).arrowCongr (Equiv.refl Bool)
  let e : BooleanFunction b × BitString (b * m) ≃ BitString (2 ^ b + b * m) :=
    { toFun := fun p => Fin.append (enc p.1) p.2
      invFun := fun w =>
        (enc.symm fun idx => w (Fin.castAdd (b * m) idx), fun u => w (Fin.natAdd (2 ^ b) u))
      left_inv := fun ⟨h, y⟩ => by
        ext x
        · simp [Fin.append_left]
        · simp [Fin.append_right]
      right_inv := fun w => by
        funext i
        induction i using Fin.addCases with
        | left idx => simp [Fin.append_left]
        | right u => simp [Fin.append_right] }
  rw [Finset.sum_comm]
  have hper_h : ∀ h : BooleanFunction b,
      ∑ z : BitString (b * m),
          (#{u : BitString b | (restrictBlock hb P h t z).eval u = h u} : ℝ) =
        (2 ^ b : ℝ) *
          (#{y : BitString (b * m) | P.eval (Fin.append (enc h) y) =
            andreev b m (Fin.append (enc h) y)} : ℝ) := by
    intro h
    calc ∑ z : BitString (b * m),
          (#{u : BitString b | (restrictBlock hb P h t z).eval u = h u} : ℝ)
        = ∑ z : BitString (b * m), ∑ u : BitString b,
            (if P.eval (Fin.append (enc h) (blockEmbed t z u)) =
                andreev b m (Fin.append (enc h) (blockEmbed t z u)) then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [eval_restrictBlock hb P h t z u, andreev_append_blockEmbed h t z u]
          simp [enc]
      _ = (2 ^ b : ℝ) * ∑ y : BitString (b * m),
            (if P.eval (Fin.append (enc h) y) =
                andreev b m (Fin.append (enc h) y) then (1 : ℝ) else 0) :=
          sum_sum_blockEmbed t fun y =>
            if P.eval (Fin.append (enc h) y) =
              andreev b m (Fin.append (enc h) y) then (1 : ℝ) else 0
      _ = _ := by rw [Finset.card_filter, Nat.cast_sum]; simp
  simp_rw [hper_h, ← Finset.mul_sum]
  congr 1
  rw [Finset.card_filter, Nat.cast_sum, ← Fintype.sum_equiv e
    (fun p => if P.eval (e p) = andreev b m (e p) then (1 : ℝ) else 0) _
    (fun _ => by split_ifs <;> simp),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [e]

/-- Hoeffding tail for a fixed `b`-bit function `g`: at most an `exp (-ε² 2^b / 2)` fraction of
all truth tables `h : BooleanFunction b` agree with `g` on at least `1 / 2 + ε / 2` of inputs. -/
private theorem card_truthTables_agree_ge_le {b : ℕ} (g : BooleanFunction b) {ε : ℝ}
    (hε : 0 ≤ ε) :
    (#{h : BooleanFunction b |
        (1 / 2 + ε / 2) * (2 ^ b : ℝ) ≤ (#{u : BitString b | g u = h u} : ℝ)} : ℝ) ≤
      2 ^ (2 ^ b) * Real.exp (-(ε ^ 2 * (2 ^ b : ℝ) / 2)) := by
  let σ : BooleanFunction b ≃ BooleanFunction b :=
    { toFun := fun h u => (h u == g u)
      invFun := fun k u => (k u == g u)
      left_inv := fun h => funext fun u => by dsimp only; cases h u <;> cases g u <;> rfl
      right_inv := fun k => funext fun u => by dsimp only; cases k u <;> cases g u <;> rfl }
  have huniv : (#(univ : Finset (BitString b)) : ℝ) = (2 ^ b : ℝ) := by simp [BitString]
  have hbij :
      #{h : BooleanFunction b |
          (1 / 2 + ε / 2) * (2 ^ b : ℝ) ≤ (#{u : BitString b | g u = h u} : ℝ)} =
      #{k : BooleanFunction b |
          (ε / 2 * (2 ^ b : ℝ)) ≤
            (#{u ∈ (univ : Finset (BitString b)) | k u = true} : ℝ) -
              (#(univ : Finset (BitString b)) : ℝ) / 2} := by
    refine Finset.card_bij (fun h _ => σ h) ?_ (fun _ _ _ _ h => σ.injective h) ?_
    · intro h hh
      rw [Finset.mem_filter] at hh ⊢
      refine ⟨mem_univ _, ?_⟩
      have hcard_u : (#{u ∈ (univ : Finset (BitString b)) | σ h u = true} : ℝ) =
          (#{u : BitString b | g u = h u} : ℝ) := by
        congr 1; congr 1; ext u
        simp only [Finset.mem_filter, mem_univ, true_and, σ, Equiv.coe_fn_mk, beq_iff_eq]
        exact eq_comm
      rw [hcard_u, huniv]
      linarith [hh.2]
    · intro k hk
      rw [Finset.mem_filter] at hk
      refine ⟨σ.symm k, ?_, σ.apply_symm_apply k⟩
      rw [Finset.mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have hcard_u : (#{u : BitString b | g u = σ.symm k u} : ℝ) =
          (#{u ∈ (univ : Finset (BitString b)) | k u = true} : ℝ) := by
        congr 1; congr 1; ext u
        simp only [Finset.mem_filter, mem_univ, true_and, σ, Equiv.coe_fn_symm_mk]
        cases k u <;> cases g u <;> decide
      rw [hcard_u]
      linarith [hk.2, huniv]
  rw [hbij]
  have hhoef := card_filter_le_card_filter_sub_half_le (univ : Finset (BitString b)) true
    (t := ε / 2 * (2 ^ b : ℝ)) (by positivity)
  have hcard_ι : Fintype.card (BitString b) = 2 ^ b := by simp [BitString]
  have h2b_pos : (0 : ℝ) < (2 ^ b : ℝ) := by positivity
  have hexp_eq : 2 * (ε / 2 * (2 ^ b : ℝ)) ^ 2 / (2 ^ b : ℝ) = ε ^ 2 * (2 ^ b : ℝ) / 2 := by
    field_simp
  simpa only [hcard_ι, huniv, hexp_eq] using hhoef

/-- **Finite average-case Andreev branching-program bound**: if `P` agrees with `andreev b m` on
at least a `1 / 2 + ε` fraction of all `2 ^ (2 ^ b + b * m)` inputs (`b ≥ 1`, `m ≥ 1`, `ε > 0`),
then for `q := P.branchCount / m`:
`ε ^ 2 * 2 ^ b / 2 ≤ Real.log (2 / ε) + Real.log ((q + 2) * (b * (q + 2) ^ 2) ^ q)`. -/
theorem sq_mul_two_pow_le_of_agree_andreev_bp {b m : ℕ} (hb : 1 ≤ b) (hm : 1 ≤ m)
    (P : BranchingProgram (Fin (2 ^ b + b * m)) Bool) {ε : ℝ} (hε : 0 < ε)
    (hagree :
      (1 / 2 + ε) * (2 ^ (2 ^ b + b * m) : ℝ) ≤
        (#{w : BitString (2 ^ b + b * m) | P.eval w = andreev b m w} : ℝ)) :
    ε ^ 2 * (2 ^ b : ℝ) / 2 ≤
      Real.log (2 / ε) +
        Real.log ((((P.branchCount / m + 2) *
          (b * (P.branchCount / m + 2) ^ 2) ^ (P.branchCount / m) : ℕ) : ℝ)) := by
  obtain ⟨t₀, ht₀⟩ := exists_blockQueryCount_mul_le hm P
  set q := P.branchCount / m
  have hq_le : blockQueryCount P t₀ ≤ q := (Nat.le_div_iff_mul_le hm).2 ht₀
  have hsum_z := sum_sum_agree_restrictBlock hb P t₀
  have htotal :
      (1 / 2 + ε) * (2 ^ (b * m) : ℝ) * (2 ^ (2 ^ b) : ℝ) * (2 ^ b : ℝ) ≤
        ∑ z : BitString (b * m), ∑ h : BooleanFunction b,
          (#{u : BitString b | (restrictBlock hb P h t₀ z).eval u = h u} : ℝ) := by
    rw [hsum_z]
    calc _ = (2 ^ b : ℝ) * ((1 / 2 + ε) * (2 ^ (2 ^ b + b * m) : ℝ)) := by rw [pow_add]; ring
      _ ≤ (2 ^ b : ℝ) * (#{w : BitString (2 ^ b + b * m) | P.eval w = andreev b m w} : ℝ) :=
          mul_le_mul_of_nonneg_left hagree (by positivity)
  obtain ⟨z₀, -, hz₀_max⟩ := Finset.exists_max_image (univ : Finset (BitString (b * m)))
    (fun z => ∑ h : BooleanFunction b,
      (#{u : BitString b | (restrictBlock hb P h t₀ z).eval u = h u} : ℝ))
    Finset.univ_nonempty
  have hz₀ :
      (1 / 2 + ε) * (2 ^ (2 ^ b) : ℝ) * (2 ^ b : ℝ) ≤
        ∑ h : BooleanFunction b,
          (#{u : BitString b | (restrictBlock hb P h t₀ z₀).eval u = h u} : ℝ) := by
    have hle : ∑ z : BitString (b * m), ∑ h : BooleanFunction b,
          (#{u : BitString b | (restrictBlock hb P h t₀ z).eval u = h u} : ℝ) ≤
        (2 ^ (b * m) : ℝ) * ∑ h : BooleanFunction b,
          (#{u : BitString b | (restrictBlock hb P h t₀ z₀).eval u = h u} : ℝ) := by
      calc _ ≤ ∑ _z : BitString (b * m), ∑ h : BooleanFunction b,
              (#{u : BitString b | (restrictBlock hb P h t₀ z₀).eval u = h u} : ℝ) :=
            Finset.sum_le_sum fun z _ => hz₀_max z (mem_univ z)
        _ = (2 ^ (b * m) : ℝ) * _ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h2bm : (0 : ℝ) < (2 ^ (b * m) : ℝ) := by positivity
    nlinarith
  let Good : Finset (BooleanFunction b) := univ.filter fun h =>
    (1 / 2 + ε / 2) * (2 ^ b : ℝ) ≤
      (#{u : BitString b | (restrictBlock hb P h t₀ z₀).eval u = h u} : ℝ)
  have hGood_card : (ε / 2) * (2 ^ (2 ^ b) : ℝ) ≤ (#Good : ℝ) := by
    have hsplit :
        ∑ h : BooleanFunction b,
            (#{u : BitString b | (restrictBlock hb P h t₀ z₀).eval u = h u} : ℝ) ≤
          (#Good : ℝ) * (2 ^ b : ℝ) +
            (2 ^ (2 ^ b) : ℝ) * ((1 / 2 + ε / 2) * (2 ^ b : ℝ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not univ
        (fun h => (1 / 2 + ε / 2) * (2 ^ b : ℝ) ≤
          (#{u : BitString b | (restrictBlock hb P h t₀ z₀).eval u = h u} : ℝ))]
      refine add_le_add ?_ ?_
      · calc ∑ h ∈ Good, (#{u : BitString b | (restrictBlock hb P h t₀ z₀).eval u = h u} : ℝ)
            ≤ ∑ _h ∈ Good, (2 ^ b : ℝ) := by
              refine Finset.sum_le_sum fun h _ => ?_
              have hle : #{u : BitString b | (restrictBlock hb P h t₀ z₀).eval u = h u} ≤
                  Fintype.card (BitString b) := Finset.card_le_univ _
              simpa [BitString] using (Nat.cast_le (α := ℝ)).2 hle
          _ = (#Good : ℝ) * (2 ^ b : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      · calc ∑ h ∈ univ.filter (fun h => ¬ (1 / 2 + ε / 2) * (2 ^ b : ℝ) ≤
                (#{u : BitString b | (restrictBlock hb P h t₀ z₀).eval u = h u} : ℝ)),
              (#{u : BitString b | (restrictBlock hb P h t₀ z₀).eval u = h u} : ℝ)
            ≤ ∑ _h ∈ univ.filter (fun h => ¬ (1 / 2 + ε / 2) * (2 ^ b : ℝ) ≤
                (#{u : BitString b | (restrictBlock hb P h t₀ z₀).eval u = h u} : ℝ)),
              ((1 / 2 + ε / 2) * (2 ^ b : ℝ)) :=
              Finset.sum_le_sum fun _ hh => le_of_not_ge (Finset.mem_filter.1 hh).2
          _ ≤ ∑ _h : BooleanFunction b, ((1 / 2 + ε / 2) * (2 ^ b : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ => by positivity
          _ = (2 ^ (2 ^ b) : ℝ) * ((1 / 2 + ε / 2) * (2 ^ b : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_pow, Nat.cast_ofNat]
    have h2b : (0 : ℝ) < (2 ^ b : ℝ) := by positivity
    nlinarith
  let Pool : Finset (BooleanFunction b) := univ.filter fun g => bpQuerySize g ≤ q
  have hGood_sub : Good ⊆ Pool.biUnion (fun g =>
      univ.filter fun h : BooleanFunction b =>
        (1 / 2 + ε / 2) * (2 ^ b : ℝ) ≤ (#{u : BitString b | g u = h u} : ℝ)) := by
    intro h hh
    rw [Finset.mem_biUnion]
    refine ⟨(restrictBlock hb P h t₀ z₀).eval, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨mem_univ _, ?_⟩
      calc bpQuerySize (restrictBlock hb P h t₀ z₀).eval
          ≤ (restrictBlock hb P h t₀ z₀).branchCount := bpQuerySize_le rfl
        _ = blockQueryCount P t₀ := branchCount_restrictBlock hb P h t₀ z₀
        _ ≤ q := hq_le
    · rw [Finset.mem_filter] at hh ⊢
      exact ⟨mem_univ _, hh.2⟩
  have hGood_upper :
      (#Good : ℝ) ≤
        ((((q + 2) * (b * (q + 2) ^ 2) ^ q : ℕ) : ℝ)) *
          ((2 ^ (2 ^ b) : ℝ) * Real.exp (-(ε ^ 2 * (2 ^ b : ℝ) / 2))) := by
    have hcard_le : (#Good : ℝ) ≤
        ∑ g ∈ Pool, (#{h : BooleanFunction b |
          (1 / 2 + ε / 2) * (2 ^ b : ℝ) ≤ (#{u : BitString b | g u = h u} : ℝ)} : ℝ) := by
      exact_mod_cast (Finset.card_le_card hGood_sub).trans Finset.card_biUnion_le
    calc (#Good : ℝ)
        ≤ ∑ g ∈ Pool, (#{h : BooleanFunction b |
            (1 / 2 + ε / 2) * (2 ^ b : ℝ) ≤ (#{u : BitString b | g u = h u} : ℝ)} : ℝ) := hcard_le
      _ ≤ ∑ _g ∈ Pool, ((2 ^ (2 ^ b) : ℝ) * Real.exp (-(ε ^ 2 * (2 ^ b : ℝ) / 2))) :=
          Finset.sum_le_sum fun g _ => card_truthTables_agree_ge_le g hε.le
      _ = (#Pool : ℝ) * ((2 ^ (2 ^ b) : ℝ) * Real.exp (-(ε ^ 2 * (2 ^ b : ℝ) / 2))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((((q + 2) * (b * (q + 2) ^ 2) ^ q : ℕ) : ℝ)) *
            ((2 ^ (2 ^ b) : ℝ) * Real.exp (-(ε ^ 2 * (2 ^ b : ℝ) / 2))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast card_bpQuerySize_le (b := b) (q := q) hb
  set M : ℝ := (((q + 2) * (b * (q + 2) ^ 2) ^ q : ℕ) : ℝ)
  have hM_pos : 0 < M := by
    dsimp only [M]
    have : 0 < (q + 2) * (b * (q + 2) ^ 2) ^ q := by positivity
    exact_mod_cast this
  have h22b : (0 : ℝ) < (2 ^ (2 ^ b) : ℝ) := by positivity
  have hcancel : ε / 2 ≤ M * Real.exp (-(ε ^ 2 * (2 ^ b : ℝ) / 2)) := by
    have := hGood_card.trans hGood_upper
    nlinarith
  have hexp_le : Real.exp (ε ^ 2 * (2 ^ b : ℝ) / 2) ≤ (2 / ε) * M := by
    have hpos_exp : 0 < Real.exp (ε ^ 2 * (2 ^ b : ℝ) / 2) := Real.exp_pos _
    rw [Real.exp_neg] at hcancel
    have h1 : (ε / 2) * Real.exp (ε ^ 2 * (2 ^ b : ℝ) / 2) ≤ M := by
      have := mul_le_mul_of_nonneg_right hcancel hpos_exp.le
      rwa [mul_assoc, inv_mul_cancel₀ hpos_exp.ne', mul_one] at this
    have h2 : Real.exp (ε ^ 2 * (2 ^ b : ℝ) / 2) ≤ M / (ε / 2) :=
      (le_div_iff₀ (by positivity)).2 (by linarith)
    calc Real.exp (ε ^ 2 * (2 ^ b : ℝ) / 2) ≤ M / (ε / 2) := h2
      _ = (2 / ε) * M := by field_simp
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
  rw [Real.log_exp, Real.log_mul (by positivity) hM_pos.ne'] at hlog
  exact hlog

/-- **Explicit `Ω(ε² N² / log² N)` average-case Andreev lower bound for deterministic branching
programs**: for every `b ≥ 5` with `m = 2 ^ b / b`, `N = 2 ^ b + b * m`, and `ε > 0` satisfying
`8 * (Real.log (2 / ε) + b) ≤ ε ^ 2 * 2 ^ b`, every deterministic branching program `P` agreeing
with `andreev b m` on at least a `1 / 2 + ε` fraction of all inputs satisfies
`ε ^ 2 * N ^ 2 / (96 * b ^ 2) ≤ P.branchCount`. -/
theorem branchCount_ge_mul_sq_div_log_sq_of_agree_andreev {b : ℕ} (hb : 5 ≤ b)
    (P : BranchingProgram (Fin (2 ^ b + b * (2 ^ b / b))) Bool)
    {ε : ℝ} (hε0 : 0 < ε)
    (hregime : 8 * (Real.log (2 / ε) + (b : ℝ)) ≤ ε ^ 2 * (2 ^ b : ℝ))
    (hagree :
      (1 / 2 + ε) * (2 ^ (2 ^ b + b * (2 ^ b / b)) : ℝ) ≤
        (#{w : BitString (2 ^ b + b * (2 ^ b / b)) |
          P.eval w = andreev b (2 ^ b / b) w} : ℝ)) :
    ε ^ 2 * ((2 ^ b + b * (2 ^ b / b) : ℕ) : ℝ) ^ 2 / (96 * (b : ℝ) ^ 2) ≤
      (P.branchCount : ℝ) := by
  have hε1 : ε ≤ 1 / 2 := by
    have hcard_le : (#{w : BitString (2 ^ b + b * (2 ^ b / b)) |
        P.eval w = andreev b (2 ^ b / b) w} : ℝ) ≤
        (2 ^ (2 ^ b + b * (2 ^ b / b)) : ℝ) := by
      have hnat : #{w : BitString (2 ^ b + b * (2 ^ b / b)) |
          P.eval w = andreev b (2 ^ b / b) w} ≤
          Fintype.card (BitString (2 ^ b + b * (2 ^ b / b))) := Finset.card_le_univ _
      simpa [BitString] using (Nat.cast_le (α := ℝ)).2 hnat
    have h2pos : (0 : ℝ) < (2 ^ (2 ^ b + b * (2 ^ b / b)) : ℝ) := by positivity
    nlinarith
  have h4b : 4 * b < 2 ^ b := four_mul_lt_two_pow hb
  have hm : 1 ≤ 2 ^ b / b := Nat.div_pos (by omega) (by omega)
  set q := P.branchCount / (2 ^ b / b)
  have hN_le : ((2 ^ b + b * (2 ^ b / b) : ℕ) : ℝ) ≤ 2 * (2 ^ b : ℝ) := by
    have : 2 ^ b + b * (2 ^ b / b) ≤ 2 * 2 ^ b := by
      have := Nat.mul_div_le (2 ^ b) b; omega
    exact_mod_cast this
  have hbm : (2 ^ b : ℝ) ≤ 2 * ((b : ℝ) * ((2 ^ b / b : ℕ) : ℝ)) := by
    have hrem := Nat.div_add_mod (2 ^ b) b
    have hmod := Nat.mod_lt (2 ^ b) (by omega : 0 < b)
    have hnat : 2 ^ b ≤ 2 * (b * (2 ^ b / b)) := by omega
    exact_mod_cast hnat
  have hq_mul : (q : ℝ) * ((2 ^ b / b : ℕ) : ℝ) ≤ (P.branchCount : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self P.branchCount (2 ^ b / b)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < ((2 ^ b / b : ℕ) : ℝ) := by positivity
  have hq_lower : ε ^ 2 * (2 ^ b : ℝ) / (12 * (b : ℝ)) ≤ (q : ℝ) := by
    by_cases hq2 : q + 2 ≤ 2 ^ b
    · have hmain := sq_mul_two_pow_le_of_agree_andreev_bp (by omega) hm P hε0 hagree
      have hcap : ((((q + 2) * (b * (q + 2) ^ 2) ^ q : ℕ) : ℝ)) ≤
          (2 : ℝ) ^ (b + 3 * b * q) := by
        exact_mod_cast canonBP_bound_le_two_pow hq2
      have hlog_cap :
          Real.log ((((q + 2) * (b * (q + 2) ^ 2) ^ q : ℕ) : ℝ)) ≤
            ((b + 3 * b * q : ℕ) : ℝ) * Real.log 2 := by
        have hpos : (0 : ℝ) < (((q + 2) * (b * (q + 2) ^ 2) ^ q : ℕ) : ℝ) := by
          have : 0 < (q + 2) * (b * (q + 2) ^ 2) ^ q := by positivity
          exact_mod_cast this
        calc Real.log ((((q + 2) * (b * (q + 2) ^ 2) ^ q : ℕ) : ℝ))
            ≤ Real.log ((2 : ℝ) ^ (b + 3 * b * q)) := Real.log_le_log hpos hcap
          _ = ((b + 3 * b * q : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 _
      have hlog2_le : Real.log 2 ≤ 1 := by
        have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by positivity) this
          _ = 1 := Real.log_exp 1
      have hlog_bound :
          Real.log ((((q + 2) * (b * (q + 2) ^ 2) ^ q : ℕ) : ℝ)) ≤
            (b : ℝ) + 3 * (b : ℝ) * (q : ℝ) := by
        have hcast : ((b + 3 * b * q : ℕ) : ℝ) = (b : ℝ) + 3 * (b : ℝ) * (q : ℝ) := by
          push_cast; ring
        rw [hcast] at hlog_cap
        nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
      have h3bq : ε ^ 2 * (2 ^ b : ℝ) / 4 ≤ 3 * (b : ℝ) * (q : ℝ) := by
        have hcomb : ε ^ 2 * (2 ^ b : ℝ) / 2 ≤
            Real.log (2 / ε) + ((b : ℝ) + 3 * (b : ℝ) * (q : ℝ)) :=
          hmain.trans (add_le_add le_rfl hlog_bound)
        have hreg : Real.log (2 / ε) + (b : ℝ) ≤ ε ^ 2 * (2 ^ b : ℝ) / 8 := by linarith [hregime]
        have hpos : (0 : ℝ) ≤ ε ^ 2 * (2 ^ b : ℝ) := by positivity
        linarith only [hcomb, hreg, hpos]
      rw [div_le_iff₀ (by positivity)]
      linarith
    · have hq_big : (2 ^ b : ℝ) ≤ 2 * (q : ℝ) := by
        have hnat : 2 ^ b ≤ 2 * q := by omega
        exact_mod_cast hnat
      rw [div_le_iff₀ (by positivity)]
      have hε2 : ε ^ 2 ≤ 1 / 4 := by nlinarith
      have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
      nlinarith
  calc ε ^ 2 * ((2 ^ b + b * (2 ^ b / b) : ℕ) : ℝ) ^ 2 / (96 * (b : ℝ) ^ 2)
      ≤ ε ^ 2 * (2 * (2 ^ b : ℝ)) ^ 2 / (96 * (b : ℝ) ^ 2) := by gcongr
    _ = ε ^ 2 * (2 ^ b : ℝ) * (2 ^ b : ℝ) / (24 * (b : ℝ) ^ 2) := by ring
    _ ≤ ε ^ 2 * (2 ^ b : ℝ) * (2 * ((b : ℝ) * ((2 ^ b / b : ℕ) : ℝ))) / (24 * (b : ℝ) ^ 2) := by
        gcongr
    _ = (ε ^ 2 * (2 ^ b : ℝ) / (12 * (b : ℝ))) * ((2 ^ b / b : ℕ) : ℝ) := by field_simp; ring
    _ ≤ (q : ℝ) * ((2 ^ b / b : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hq_lower hm_pos.le
    _ ≤ (P.branchCount : ℝ) := hq_mul

end AndreevBranchingProgram

end Cslib.BranchingPrograms
