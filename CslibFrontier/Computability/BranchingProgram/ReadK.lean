/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadOnceParity
public import CslibFrontier.Foundations.BooleanAnalysis.QuadraticForm
public import CslibFrontier.Foundations.Combinatorics.Expander.AffineFamily
public import CslibFrontier.Foundations.Combinatorics.Expander.Power
public import CslibFrontier.Foundations.Combinatorics.Expander.SimpleGraph
public import CslibFrontier.Foundations.Data.Code.ReedSolomon
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.CutRank
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Combinatorics.Expander.Mixing
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Lindsey
import CslibFrontier.Foundations.LinearAlgebra.Matrix.RankSupport
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.Count
import Mathlib.Data.List.Nodup
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower bounds for syntactic read-`k`-times branching programs

A nondeterministic branching program `P : NBP ι α n` is *syntactically read-`k`-times*
(`NBP.IsReadK k P`) when every coordinate `i : ι` is tested at most `k` times along every
source-to-target path, whether or not that path is consistent with an input
[Borodin, Razborov and Smolensky, Section 1][BorodinRazborovSmolensky1993],
[Okol'nishnikova][Okolnishnikova1993], [Jukna, Part V][Jukna2012]. For `k = 1`, this coincides
with `NBP.IsReadOnce` (`NBP.isReadK_one_iff_isReadOnce`). A deterministic branching program
`P : BranchingProgram ι α` is syntactically read-`k`-times (`BranchingProgram.IsReadK k P`) when
every coordinate is tested at most `k` times along every directed walk from `P.start` to **any**
sink (`.sink true` or `.sink false`); this is closed under output negation (`P.compl.IsReadK k ↔
P.IsReadK k`) and implies `P.toNBP.IsReadK k` (`BranchingProgram.IsReadK.toNBP`).

## Balanced rectangle decomposition

The core structural theorem (`NBP.exists_balancedRectangle_cover_of_isReadK`) formalizes the
decomposition method of [Borodin, Razborov and Smolensky, Section 2][BorodinRazborovSmolensky1993]
and [Okol'nishnikova][Okolnishnikova1993]: the accepting set `{x | P.Accepts x}` of any syntactic
read-`k`-times program on `m ≥ 64 * k ^ 2 * 4 ^ k` inputs can be covered by at most
`(P.wireCount + 1) ^ (4 * k ^ 2)` *balanced `s`-rectangles* (`BalancedRectangle m α s`) with
`s = m / (16 * 4 ^ k)`. Each rectangle has two disjoint coordinate sets `A, B` of size at least
`s` and factors as `fA x ∧ fB x` where `fA` does not depend on `B` and `fB` does not depend on `A`.

The proof proceeds in two combinatorial steps:

1. **Greedy syntactic cutting.** Along any accepting source-to-target walk, cut each time the set
   of coordinates reachable on *some* syntactic sub-walk from the current checkpoint first exceeds
   `d = m / (4 * k)`. Because `P` is syntactically read-`k`-times, every coordinate belongs to at
   most `k` segments, forcing strictly fewer than `4 * k ^ 2` transition wires and hence at most
   `(P.wireCount + 1) ^ (4 * k ^ 2)` cut sequences.
2. **Hypergraph two-coloring.** For each fixed cut sequence, averaging over all `2 ^ q`
   two-colorings of the segments yields a partition into two sets of segments whose untouched
   variables (after removing the `< 4 * k ^ 2` transition variables) form disjoint sets `A, B` of
   size at least `m / (16 * 4 ^ k)` each.

## Explicit exponential lower bounds

Two unconditional exponential lower bounds follow from the rectangle cover:

1. **Reed–Solomon codes over `ZMod p`** (`reedSolomonCode`,
   `reedSolomonCode_readK_nbp_lower_bound`, `reedSolomonCode_readK_bp_lower_bound`):
   for every prime `p ≥ m` and `s = m / (16 * 4 ^ k)`, every balanced `s`-rectangle inside the
   code of degree-`< (m - s)` polynomials has size at most `p ^ (m - 2 * s)`, whereas the code has
   size `p ^ (m - s)`. Thus every syntactic read-`k`-times `NBP` recognizing the code satisfies
   `p ^ (m / (16 * 4 ^ k)) ≤ (P.wireCount + 1) ^ (4 * k ^ 2)`.
2. **Explicit Boolean quadratic forms over `𝔽₂`** (`quadForm_readK_nbp_lower_bound`,
   `quadForm_readK_bp_lower_bound`): combining the cut-rank decomposition
   (`Matrix.dotProduct_mulVec_self_eq_add`) with Lindsey's lemma over `𝔽₂`
   (`Matrix.sq_sum_bilinear_mul_two_pow_rank_le`), any quadratic form `BitString.quadForm Q` whose
   polar matrix `Q + Qᵀ` has `blockRank ≥ r ≥ 1` on every disjoint pair of size `≥ m / (16 * 4 ^ k)`
   satisfies `2 ^ r ≤ 4 * (P.wireCount + 1) ^ (4 * k ^ 2)` for every syntactic read-`k`-times
   Boolean `NBP` (and `2 ^ r ≤ 4 * (3 * P.size + 2) ^ (4 * k ^ 2)` for deterministic
   `BranchingProgram`).
3. **Computable expander instantiation** (`expanderWalkQuadForm`,
   `expanderWalkQuadForm_readK_nbp_lower_bound`, `expanderWalkQuadForm_readK_bp_lower_bound`,
   `expanderWalkQuadForm_readK_nbp_not_poly`): taking the upper-triangular half of the adjacency
   matrix of the powered explicit arithmetic expander
   `((RotationMap.arithmeticExpander m).pow (expanderWalkPower k)).toSimpleGraph` gives an
   explicit computable Boolean function family with `blockRank = Ω_k(m)` across all disjoint
   `s`-subsets (via `RotationMap.abs_card_interedges_sub_le_mul_sqrt` and
   `Matrix.card_nonzero_columns_le_rank_mul`), yielding unconditional `2 ^ Ω_k(m)` size lower
   bounds for syntactic read-`k`-times nondeterministic and deterministic Boolean branching
   programs.

## Main definitions

* `Cslib.BranchingPrograms.NBP.IsReadK`: syntactic read-`k`-times condition for `NBP`.
* `Cslib.BranchingPrograms.BranchingProgram.IsReadK`: syntactic read-`k`-times condition for
  deterministic `BranchingProgram`.
* `Cslib.BranchingPrograms.BalancedRectangle`: a balanced `s`-rectangle over `Fin m → α`.
* `Cslib.BranchingPrograms.reedSolomonCode`: the Reed–Solomon code of degree `< K` over `ZMod p`.
* `Cslib.BranchingPrograms.upperHalfAdjMatrix`: the strictly upper-triangular half of a simple
  graph's adjacency matrix over `ZMod 2`.
* `Cslib.BranchingPrograms.expanderWalkPower`, `Cslib.BranchingPrograms.expanderWalkQuadMatrix`,
  `Cslib.BranchingPrograms.expanderWalkQuadForm`: the explicit computable Boolean quadratic form
  family built from powered arithmetic expanders.

## Main results

* `Cslib.BranchingPrograms.NBP.isReadK_one_iff_isReadOnce`: `IsReadK 1` coincides with
  `IsReadOnce`.
* `Cslib.BranchingPrograms.NBP.exists_balancedRectangle_cover_of_isReadK`: the
  Borodin–Razborov–Smolensky balanced rectangle decomposition theorem.
* `Cslib.BranchingPrograms.reedSolomonCode_readK_nbp_lower_bound`,
  `Cslib.BranchingPrograms.reedSolomonCode_readK_bp_lower_bound`: unconditional
  `p ^ Ω(m / (k ^ 2 * 4 ^ k))` lower bounds for Reed–Solomon codes.
* `Cslib.BranchingPrograms.quadForm_readK_nbp_lower_bound`,
  `Cslib.BranchingPrograms.quadForm_readK_bp_lower_bound`: general Boolean quadratic-form lower
  bounds from `blockRank`.
* `Cslib.BranchingPrograms.expanderWalkQuadForm_readK_nbp_lower_bound`,
  `Cslib.BranchingPrograms.expanderWalkQuadForm_readK_bp_lower_bound`,
  `Cslib.BranchingPrograms.expanderWalkQuadForm_readK_nbp_not_poly`,
  `Cslib.BranchingPrograms.expanderWalkQuadForm_readK_bp_not_poly`: unconditional `2 ^ Ω_k(m)`
  lower bounds and superpolynomial separations for an explicit computable Boolean function family.

## References

* [A. Borodin, A. A. Razborov, R. Smolensky, *On Lower Bounds for Read-$k$-Times Branching
  Programs*][BorodinRazborovSmolensky1993]
* [E. A. Okol'nishnikova, *On Lower Bounds for Branching Programs*][Okolnishnikova1993]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Part V][Jukna2012]
-/

public section

namespace Cslib.BranchingPrograms

open Finset Matrix Cslib.BitString Cslib.RotationMap
open scoped BigOperators

/-! ### Syntactic read-`k`-times branching programs -/

namespace NBP

variable {ι α : Type*}

/-- A nondeterministic branching program is *syntactically read-`k`-times* when no coordinate is
tested more than `k` times on any path from the source to the target, whether or not the path is
consistent with an input
[Borodin, Razborov and Smolensky, Section 1][BorodinRazborovSmolensky1993]. -/
@[expose]
def IsReadK [DecidableEq ι] (k : ℕ) {n : ℕ} (P : NBP ι α n) : Prop :=
  ∀ l ∈ P.routes, ∀ i : ι, (l.map Prod.fst).count i ≤ k

instance [DecidableEq ι] [Fintype ι] {k n : ℕ} (P : NBP ι α n) : Decidable (P.IsReadK k) :=
  inferInstanceAs (Decidable (∀ l ∈ P.routes, ∀ i : ι, (l.map Prod.fst).count i ≤ k))

/-- Every syntactic read-`k₁`-times program is also syntactically read-`k₂`-times for `k₁ ≤ k₂`. -/
theorem isReadK_mono [DecidableEq ι] {k₁ k₂ n : ℕ} {P : NBP ι α n} (hk : k₁ ≤ k₂)
    (h : P.IsReadK k₁) : P.IsReadK k₂ :=
  fun l hl i => (h l hl i).trans hk

/-- Syntactic read-once (`NBP.IsReadOnce`) is equivalent to `NBP.IsReadK 1`. -/
theorem isReadK_one_iff_isReadOnce [DecidableEq ι] {n : ℕ} (P : NBP ι α n) :
    P.IsReadK 1 ↔ P.IsReadOnce := by
  simp only [IsReadK, IsReadOnce, List.nodup_iff_count_le_one]

end NBP

namespace BranchingProgram

variable {ι α : Type*}

/-- Syntactic directed walks from node `v` to any sink (`.sink true` or `.sink false`) in a
topological node table `Nodes ι α n`, recording the `(coordinate, value)` query labels tested along
the walk whether or not the walk is consistent with an input. -/
@[expose]
def Nodes.HasSinkWalk : {n : ℕ} → Nodes ι α n → Fin n → List (ι × α) → Prop
  | 0, .empty, v, _ => v.elim0
  | _ + 1, .node P (.sink _), v, l =>
      Fin.lastCases (l = []) (fun u => Nodes.HasSinkWalk P u l) v
  | _ + 1, .node P (.branch i next), v, l =>
      Fin.lastCases
        (∃ (a : α) (l' : List (ι × α)), l = (i, a) :: l' ∧ Nodes.HasSinkWalk P (next a) l')
        (fun u => Nodes.HasSinkWalk P u l) v

/-- Syntactic directed walks from `P.start` to any sink (`.sink true` or `.sink false`). -/
@[expose]
def HasSinkWalk (P : BranchingProgram ι α) (l : List (ι × α)) : Prop :=
  Nodes.HasSinkWalk P.nodes P.start l

/-- A deterministic branching program is *syntactically read-`k`-times* when no coordinate is
tested more than `k` times along any directed walk from `P.start` to any sink (`.sink true` or
`.sink false`), whether or not the walk is consistent with an input
[Borodin, Razborov and Smolensky, Section 1][BorodinRazborovSmolensky1993]. -/
@[expose]
def IsReadK [DecidableEq ι] (k : ℕ) (P : BranchingProgram ι α) : Prop :=
  ∀ l, P.HasSinkWalk l → ∀ i : ι, (l.map Prod.fst).count i ≤ k

theorem isReadK_mono [DecidableEq ι] {k₁ k₂ : ℕ} {P : BranchingProgram ι α} (hk : k₁ ≤ k₂)
    (h : P.IsReadK k₁) : P.IsReadK k₂ :=
  fun l hl i => (h l hl i).trans hk

/-- Structural accumulator predicate deciding `Nodes.HasSinkWalk` count bounds without
`Finset.toList` or `Classical.choice`. -/
@[expose]
def Nodes.allSinkWalksWithin [DecidableEq ι] (k : ℕ) :
    {n : ℕ} → Nodes ι α n → Fin n → (ι → ℕ) → Prop
  | 0, .empty, v, _ => v.elim0
  | _ + 1, .node P (.sink _), v, acc =>
      Fin.lastCases (∀ i : ι, acc i ≤ k) (fun u => Nodes.allSinkWalksWithin k P u acc) v
  | _ + 1, .node P (.branch j next), v, acc =>
      Fin.lastCases
        (∀ a : α, Nodes.allSinkWalksWithin k P (next a)
          (fun i => if i = j then acc i + 1 else acc i))
        (fun u => Nodes.allSinkWalksWithin k P u acc) v

/-- Computable decision procedure for `Nodes.allSinkWalksWithin`. -/
@[expose]
def decidableAllSinkWalksWithin [DecidableEq ι] [Fintype ι] [Fintype α] (k : ℕ) :
    ∀ {n : ℕ} (P : Nodes ι α n) (v : Fin n) (acc : ι → ℕ),
      Decidable (Nodes.allSinkWalksWithin k P v acc)
  | 0, .empty, v, _ => v.elim0
  | _ + 1, .node P (.sink _), v, acc => by
      unfold Nodes.allSinkWalksWithin
      induction v using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last]
        exact Fintype.decidableForallFintype
      | cast u =>
        simp only [Fin.lastCases_castSucc]
        exact decidableAllSinkWalksWithin k P u acc
  | _ + 1, .node P (.branch j next), v, acc => by
      unfold Nodes.allSinkWalksWithin
      induction v using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last]
        letI : ∀ a : α, Decidable (Nodes.allSinkWalksWithin k P (next a)
            (fun i => if i = j then acc i + 1 else acc i)) :=
          fun a => decidableAllSinkWalksWithin k P (next a) _
        exact Fintype.decidableForallFintype
      | cast u =>
        simp only [Fin.lastCases_castSucc]
        exact decidableAllSinkWalksWithin k P u acc

theorem allSinkWalksWithin_iff [DecidableEq ι] (k : ℕ) :
    ∀ {n : ℕ} (P : Nodes ι α n) (v : Fin n) (acc : ι → ℕ),
      Nodes.allSinkWalksWithin k P v acc ↔
        ∀ l, Nodes.HasSinkWalk P v l → ∀ i : ι, acc i + (l.map Prod.fst).count i ≤ k
  | 0, .empty, v, _ => v.elim0
  | _ + 1, .node P (.sink _), v, acc => by
      induction v using Fin.lastCases with
      | last =>
        simp only [Nodes.allSinkWalksWithin, Nodes.HasSinkWalk, Fin.lastCases_last, forall_eq,
          List.map_nil, List.count_nil, add_zero]
      | cast u =>
        simp only [Nodes.allSinkWalksWithin, Nodes.HasSinkWalk, Fin.lastCases_castSucc]
        exact allSinkWalksWithin_iff k P u acc
  | _ + 1, .node P (.branch j next), v, acc => by
      induction v using Fin.lastCases with
      | last =>
        simp only [Nodes.allSinkWalksWithin, Nodes.HasSinkWalk, Fin.lastCases_last]
        have hstep (a : α) (l : List (ι × α)) (i : ι) :
            (if i = j then acc i + 1 else acc i) + (l.map Prod.fst).count i =
              acc i + (((j, a) :: l).map Prod.fst).count i := by
          simp only [List.map_cons, List.count_cons, beq_iff_eq]
          by_cases hij : j = i
          · subst hij; simp; omega
          · have hij' : i ≠ j := Ne.symm hij
            simp [hij, hij']
        constructor
        · rintro h _ ⟨a, l', rfl, hla⟩ i
          have ha := (allSinkWalksWithin_iff k P (next a) _).mp (h a) l' hla i
          rwa [hstep a l' i] at ha
        · intro h a
          rw [allSinkWalksWithin_iff k P (next a)]
          intro l' hla i
          rw [hstep a l' i]
          exact h ((j, a) :: l') ⟨a, l', rfl, hla⟩ i
      | cast u =>
        simp only [Nodes.allSinkWalksWithin, Nodes.HasSinkWalk, Fin.lastCases_castSucc]
        exact allSinkWalksWithin_iff k P u acc

instance [DecidableEq ι] [Fintype ι] [Fintype α] {k : ℕ} (P : BranchingProgram ι α) :
    Decidable (P.IsReadK k) := by
  letI := decidableAllSinkWalksWithin k P.nodes P.start (fun _ => 0)
  refine decidable_of_iff (Nodes.allSinkWalksWithin k P.nodes P.start (fun _ => 0)) ?_
  rw [allSinkWalksWithin_iff]
  simp only [IsReadK, HasSinkWalk, zero_add]

/-- Complement a single deterministic step by negating sink outputs. -/
@[expose]
def Step.compl {Node : Type*} : Step ι α Node → Step ι α Node
  | .sink b => .sink (!b)
  | .branch i next => .branch i next

/-- Complement a deterministic node sequence by negating all sink outputs. -/
@[expose]
def Nodes.compl : {n : ℕ} → Nodes ι α n → Nodes ι α n
  | _, .empty => .empty
  | _, .node P step => .node P.compl step.compl

/-- Complement a deterministic branching program by negating all sink outputs (preserving node
topology, `size`, and syntactic walks). -/
@[expose]
def compl (P : BranchingProgram ι α) : BranchingProgram ι α where
  size := P.size
  nodes := P.nodes.compl
  start := P.start

@[simp] theorem size_compl (P : BranchingProgram ι α) : P.compl.size = P.size := rfl

@[simp] theorem eval_compl (P : BranchingProgram ι α) (x : ι → α) :
    P.compl.eval x = !P.eval x := by
  suffices ∀ {n : ℕ} (Q : Nodes ι α n) (v : Fin n), Q.compl.eval x v = !Q.eval x v from
    this P.nodes P.start
  intro n Q
  induction Q with
  | empty => intro v; exact v.elim0
  | node Q step ih =>
    intro v
    induction v using Fin.lastCases with
    | last =>
      cases step with
      | sink b => simp [Nodes.compl, Step.compl, Nodes.eval]
      | branch i next => simp [Nodes.compl, Step.compl, Nodes.eval, ih]
    | cast u => simp [Nodes.compl, Nodes.eval, ih]

theorem Nodes.hasSinkWalk_compl_iff :
    ∀ {n : ℕ} (Q : Nodes ι α n) (v : Fin n) (l : List (ι × α)),
      Nodes.HasSinkWalk Q.compl v l ↔ Nodes.HasSinkWalk Q v l
  | 0, .empty, v, _ => v.elim0
  | _ + 1, .node Q step, v, l => by
      induction v using Fin.lastCases with
      | last =>
        cases step with
        | sink b => simp [Nodes.compl, Step.compl, Nodes.HasSinkWalk]
        | branch i next =>
          simp only [Nodes.compl, Step.compl, Nodes.HasSinkWalk, Fin.lastCases_last]
          exact exists_congr fun a => exists_congr fun l' =>
            and_congr_right fun _ => Nodes.hasSinkWalk_compl_iff Q (next a) l'
      | cast u =>
        cases step <;>
          simpa [Nodes.compl, Step.compl, Nodes.HasSinkWalk] using
            Nodes.hasSinkWalk_compl_iff Q u l

@[simp] theorem isReadK_compl_iff [DecidableEq ι] (k : ℕ) (P : BranchingProgram ι α) :
    P.compl.IsReadK k ↔ P.IsReadK k := by
  simp only [IsReadK, HasSinkWalk, compl, Nodes.hasSinkWalk_compl_iff]

private theorem tests_toNBP_zero [Fintype α] :
    ∀ {n : ℕ} (Q : Nodes ι α n), Q.toNBP.tests 0 = [[]]
  | 0, .empty => rfl
  | n + 1, .node Q step => by
      have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
      rw [Nodes.toNBP, h0, NBP.tests_node_castSucc, tests_toNBP_zero Q]

private theorem hasSinkWalk_of_mem_tests_toNBP [Fintype α] :
    ∀ {n : ℕ} (Q : Nodes ι α n) (v : Fin n) {l : List (ι × α)},
      l ∈ Q.toNBP.tests v.succ → Nodes.HasSinkWalk Q v l
  | 0, .empty, v, _, _ => v.elim0
  | n + 1, .node Q step, v, l, hl => by
      induction v using Fin.lastCases with
      | last =>
        have hlast : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
        rw [Nodes.toNBP, hlast, NBP.tests_node_last, List.mem_flatMap] at hl
        obtain ⟨w, hw, hlw⟩ := hl
        cases step with
        | sink b =>
          cases b
          · simp [Step.wires] at hw
          · simp only [Step.wires, List.mem_singleton] at hw
            subst hw
            simp only [Option.toList, List.nil_append, tests_toNBP_zero Q,
              List.map_cons, List.map_nil, List.mem_singleton] at hlw
            simpa [Nodes.HasSinkWalk] using hlw
        | branch i next =>
          simp only [Step.wires, List.mem_map] at hw
          obtain ⟨a, _, rfl⟩ := hw
          simp only [Option.toList, List.singleton_append, List.mem_map] at hlw
          obtain ⟨l', hl', rfl⟩ := hlw
          simp only [Nodes.HasSinkWalk, Fin.lastCases_last]
          exact ⟨a, l', rfl, hasSinkWalk_of_mem_tests_toNBP Q (next a) hl'⟩
      | cast u =>
        rw [Nodes.toNBP, Fin.succ_castSucc, NBP.tests_node_castSucc] at hl
        cases step <;>
          simpa [Nodes.HasSinkWalk] using hasSinkWalk_of_mem_tests_toNBP Q u hl

/-- Every accepting walk in `P.toNBP` is a syntactic sink walk of `P`, so `P.IsReadK k` implies
`P.toNBP.IsReadK k` (the converse fails because `P.toNBP` drops `.sink false` walks). -/
theorem IsReadK.toNBP [Fintype α] [DecidableEq ι] {k : ℕ} {P : BranchingProgram ι α}
    (h : P.IsReadK k) : P.toNBP.IsReadK k := by
  intro l hl
  simp only [BranchingProgram.toNBP, NBP.routes, List.flatMap_singleton, Option.toList,
    List.nil_append, List.map_id'] at hl
  exact h l (hasSinkWalk_of_mem_tests_toNBP P.nodes P.start hl)

/-- The wire count of `Nodes.toNBP` is at most `(|α| + 1) * n`. -/
theorem Nodes.wireCount_toNBP_le_card_add_one [Fintype α] :
    ∀ {n : ℕ} (P : Nodes ι α n), P.toNBP.wireCount ≤ (Fintype.card α + 1) * n
  | _, .empty => Nat.zero_le _
  | _, .node P step => by
    rw [toNBP, NBP.wireCount, Nat.mul_succ]
    refine Nat.add_le_add (wireCount_toNBP_le_card_add_one P) ?_
    cases step with
    | sink b => cases b <;> simp [Step.wires]
    | branch i next => simp [Step.wires]

/-- The wire count of `P.toNBP` is at most `(|α| + 1) * P.size + 1`. -/
theorem wireCount_toNBP_le_card_add_one [Fintype α] (P : BranchingProgram ι α) :
    P.toNBP.wireCount ≤ (Fintype.card α + 1) * P.size + 1 := by
  simpa [toNBP, NBP.wireCount] using
    Nat.add_le_add_right (Nodes.wireCount_toNBP_le_card_add_one P.nodes) 1

/-- `P.toNBP` accepts `x` if and only if `P.eval x = true`. -/
theorem accepts_toNBP_iff [Fintype α] [DecidableEq α] (P : BranchingProgram ι α) (x : ι → α) :
    P.toNBP.Accepts x ↔ P.eval x = true := by
  rw [NBP.Accepts, pathCount_toNBP]
  cases P.eval x <;> simp

end BranchingProgram

/-! ### DAG edges, syntactic walks, and reachability variables -/

namespace NBP

section Walks

variable {ι α : Type*}

/-- Lift a wire to a program with one additional later node. -/
@[expose]
def Wire.liftSucc {n : ℕ} (w : Wire ι α n) : Wire ι α (n + 1) :=
  ⟨w.head.castSucc, w.label⟩

/-- The source (last) node of a nondeterministic branching program. -/
@[expose]
def sourceNode : {n : ℕ} → NBP ι α n → Fin n
  | _, target => 0
  | _, node (n := n) _ _ => Fin.last n

/-- The target (first) node of a nondeterministic branching program. -/
@[expose]
def targetNode : {n : ℕ} → NBP ι α n → Fin n
  | _, target => 0
  | _, node _ _ => 0

/-- The outgoing wires at node `v` of `P`, with heads lifted into `Fin n`. -/
@[expose]
def wiresAt : {n : ℕ} → NBP ι α n → Fin n → List (Wire ι α n)
  | _, target, _ => []
  | _, node P wires, v =>
    Fin.lastCases (wires.map Wire.liftSucc) (fun u => (P.wiresAt u).map Wire.liftSucc) v

theorem wiresAt_node_last {n : ℕ} (P : NBP ι α n) (wires : List (Wire ι α n)) :
    (P.node wires).wiresAt (Fin.last n) = wires.map Wire.liftSucc := by
  simp [wiresAt]

theorem wiresAt_node_castSucc {n : ℕ} (P : NBP ι α n) (wires : List (Wire ι α n))
    (u : Fin n) : (P.node wires).wiresAt u.castSucc = (P.wiresAt u).map Wire.liftSucc := by
  simp [wiresAt]

theorem sum_length_wiresAt :
    ∀ {n : ℕ} (P : NBP ι α n), ∑ v : Fin n, (P.wiresAt v).length = P.wireCount
  | _, target => by simp [wiresAt, wireCount]
  | _, node P wires => by
    rw [Fin.sum_univ_castSucc, wiresAt_node_last, List.length_map, wireCount]
    simp only [wiresAt_node_castSucc, List.length_map, sum_length_wiresAt P]

theorem head_lt_of_mem_wiresAt :
    ∀ {n : ℕ} (P : NBP ι α n) (v : Fin n) {w : Wire ι α n}, w ∈ P.wiresAt v → w.head < v
  | _, target, _, _, hw => by simp [wiresAt] at hw
  | _, node P wires, v, w, hw => by
    induction v using Fin.lastCases with
    | last =>
      rw [wiresAt_node_last, List.mem_map] at hw
      obtain ⟨w₀, _, rfl⟩ := hw
      exact w₀.head.is_lt
    | cast u =>
      rw [wiresAt_node_castSucc, List.mem_map] at hw
      obtain ⟨w₀, hw₀, rfl⟩ := hw
      exact head_lt_of_mem_wiresAt P u hw₀

/-- A directed edge (wire occurrence) in `P`: its tail node and index in `P.wiresAt`. -/
abbrev Edge {n : ℕ} (P : NBP ι α n) :=
  Σ v : Fin n, Fin (P.wiresAt v).length

/-- Tail (source) node of a directed edge in `P`. -/
@[expose]
def Edge.tail {n : ℕ} {P : NBP ι α n} (e : Edge P) : Fin n := e.1

/-- Underlying wire of a directed edge in `P`. -/
@[expose]
def Edge.wire {n : ℕ} {P : NBP ι α n} (e : Edge P) : Wire ι α n :=
  (P.wiresAt e.1)[e.2]

/-- Head (destination) node of a directed edge in `P`. -/
@[expose]
def Edge.head {n : ℕ} {P : NBP ι α n} (e : Edge P) : Fin n := e.wire.head

/-- Optional `(coordinate, value)` test label of a directed edge in `P`. -/
@[expose]
def Edge.label {n : ℕ} {P : NBP ι α n} (e : Edge P) : Option (ι × α) := e.wire.label

/-- Whether edge `e` is active on input `x`. -/
@[expose]
def Edge.on [DecidableEq α] {n : ℕ} {P : NBP ι α n} (e : Edge P) (x : ι → α) : Bool :=
  e.wire.on x

theorem Edge.head_lt_tail {n : ℕ} {P : NBP ι α n} (e : Edge P) : e.head < e.tail :=
  head_lt_of_mem_wiresAt P e.1 (List.getElem_mem e.2.isLt)

theorem card_edge {n : ℕ} (P : NBP ι α n) : Fintype.card (Edge P) = P.wireCount := by
  simp only [Edge, Fintype.card_sigma, Fintype.card_fin, sum_length_wiresAt]

/-- A syntactic directed walk in `P` from `u` to `v`. -/
inductive Walk {n : ℕ} (P : NBP ι α n) : Fin n → Fin n → Type _
  /-- Empty walk at node `u`. -/
  | nil (u : Fin n) : Walk P u u
  /-- Prepend directed edge `e` from `u` to `w` onto a walk from `w` to `v`. -/
  | cons {u w v : Fin n} (e : Edge P) (ht : e.tail = u) (hh : e.head = w)
      (rest : Walk P w v) : Walk P u v

/-- Number of edges in a syntactic walk. -/
@[expose]
def Walk.length {n : ℕ} {P : NBP ι α n} : {u v : Fin n} → Walk P u v → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ _ _ rest => rest.length + 1

/-- Concatenate two syntactic walks with matching intermediate endpoint. -/
@[expose]
def Walk.append {n : ℕ} {P : NBP ι α n} :
    {u w v : Fin n} → Walk P u w → Walk P w v → Walk P u v
  | _, _, _, .nil _, π₂ => π₂
  | _, _, _, .cons e ht hh rest, π₂ => .cons e ht hh (rest.append π₂)

/-- Sequence of `(coordinate, value)` tests encountered along a walk. -/
@[expose]
def Walk.tests {n : ℕ} {P : NBP ι α n} : {u v : Fin n} → Walk P u v → List (ι × α)
  | _, _, .nil _ => []
  | _, _, .cons e _ _ rest => e.label.toList ++ rest.tests

theorem Walk.tests_append {n : ℕ} {P : NBP ι α n} {u w v : Fin n}
    (π₁ : Walk P u w) (π₂ : Walk P w v) :
    (π₁.append π₂).tests = π₁.tests ++ π₂.tests := by
  induction π₁ with
  | nil => rfl
  | cons e ht hh rest ih => simp [Walk.append, Walk.tests, ih]

/-- Whether every edge along walk `π` is active on input `x`. -/
@[expose]
def Walk.Active [DecidableEq α] {n : ℕ} {P : NBP ι α n} (x : ι → α) :
    {u v : Fin n} → Walk P u v → Prop
  | _, _, .nil _ => True
  | _, _, .cons e _ _ rest => e.on x = true ∧ rest.Active x

theorem Walk.active_append [DecidableEq α] {n : ℕ} {P : NBP ι α n} (x : ι → α)
    {u w v : Fin n} (π₁ : Walk P u w) (π₂ : Walk P w v) :
    (π₁.append π₂).Active x ↔ π₁.Active x ∧ π₂.Active x := by
  induction π₁ with
  | nil => simp [Walk.append, Walk.Active]
  | cons e ht hh rest ih => simp [Walk.append, Walk.Active, ih, and_assoc]

theorem Walk.active_iff_all_tests [DecidableEq α] {n : ℕ} {P : NBP ι α n} (x : ι → α)
    {u v : Fin n} (π : Walk P u v) :
    π.Active x ↔ (π.tests.all fun p => decide (x p.1 = p.2)) = true := by
  induction π with
  | nil => simp [Walk.Active, Walk.tests]
  | cons e ht hh rest ih =>
    simp only [Walk.Active, Walk.tests, List.all_append, Bool.and_eq_true, ih]
    refine and_congr_left fun _ => ?_
    change e.wire.on x = true ↔ _
    cases h : e.wire.label <;> simp [Wire.on, Edge.label, h]

theorem Walk.le_of_walk {n : ℕ} {P : NBP ι α n} {u v : Fin n} (π : Walk P u v) :
    v ≤ u := by
  induction π with
  | nil => exact le_rfl
  | cons e ht hh rest ih =>
    exact ih.trans (le_of_lt (hh ▸ ht ▸ e.head_lt_tail))

theorem Walk.tests_eq_nil_of_eq {n : ℕ} {P : NBP ι α n} {u : Fin n} (π : Walk P u u) :
    π.tests = [] := by
  cases π with
  | nil => rfl
  | cons e ht hh rest =>
    have h1 := rest.le_of_walk
    have h2 : e.head < e.tail := e.head_lt_tail
    rw [ht, hh] at h2
    exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)

private theorem targetNode_node {n : ℕ} (P : NBP ι α n) (wires : List (Wire ι α n)) :
    (P.node wires).targetNode = P.targetNode.castSucc := by
  cases P <;> rfl

private def Walk.liftNode {n : ℕ} {P : NBP ι α n} (wires : List (Wire ι α n)) :
    {u v : Fin n} → Walk P u v → Walk (P.node wires) u.castSucc v.castSucc
  | _, _, .nil u => .nil u.castSucc
  | _, _, .cons e ht hh rest =>
    let idx : Fin ((P.node wires).wiresAt e.1.castSucc).length :=
      ⟨e.2.val, by simp [wiresAt_node_castSucc]⟩
    let e' : Edge (P.node wires) := ⟨e.1.castSucc, idx⟩
    have ht' : e'.tail = _ := congrArg Fin.castSucc ht
    have hh' : e'.head = _ := by
      change (((P.node wires).wiresAt e.1.castSucc)[e.2.val]'idx.isLt).head = _
      simp only [wiresAt_node_castSucc, List.getElem_map, Wire.liftSucc]
      exact congrArg Fin.castSucc hh
    .cons e' ht' hh' (rest.liftNode wires)

private theorem Walk.tests_liftNode {n : ℕ} {P : NBP ι α n} (wires : List (Wire ι α n))
    {u v : Fin n} (π : Walk P u v) :
    (π.liftNode wires).tests = π.tests := by
  induction π with
  | nil => rfl
  | cons e ht hh rest ih =>
    simp only [Walk.liftNode, Walk.tests, ih]
    congr 2
    simp [Edge.label, Edge.wire, wiresAt_node_castSucc, Wire.liftSucc]

private theorem Walk.cast_of_castSucc {n : ℕ} {P : NBP ι α n} (wires : List (Wire ι α n)) :
    ∀ {u v : Fin n} (π : Walk (P.node wires) u.castSucc v.castSucc),
      ∃ π₀ : Walk P u v, π₀.tests = π.tests := by
  intro u v π
  generalize hu : u.castSucc = u' at π
  generalize hv : v.castSucc = v' at π
  induction π generalizing u v with
  | nil _ =>
    have huv : u = v := Fin.castSucc_injective n (hu.trans hv.symm)
    subst huv
    exact ⟨.nil u, rfl⟩
  | cons e ht hh rest ih =>
    subst hu
    rcases e with ⟨ev, eidx⟩
    simp only [Edge.tail] at ht
    subst ht
    have hlen : ((P.node wires).wiresAt u.castSucc).length = (P.wiresAt u).length := by
      simp [wiresAt_node_castSucc]
    have hlt : eidx.val < (P.wiresAt u).length := hlen ▸ eidx.isLt
    let e' : Edge (P.node wires) := ⟨u.castSucc, eidx⟩
    let e₀ : Edge P := ⟨u, ⟨eidx.val, hlt⟩⟩
    have hwire : Edge.wire e' = e₀.wire.liftSucc := by
      change ((P.node wires).wiresAt u.castSucc)[eidx.val] = ((P.wiresAt u)[eidx.val]).liftSucc
      simp [wiresAt_node_castSucc]
    have hhead : e₀.head.castSucc = Edge.head e' := by
      change e₀.wire.liftSucc.head = (Edge.wire e').head
      rw [hwire]
    obtain ⟨πrest, hrest⟩ := ih (hh ▸ hhead) hv
    refine ⟨.cons e₀ rfl rfl πrest, ?_⟩
    simp only [Walk.tests, hrest]
    congr 1
    change e₀.wire.label.toList = (Edge.wire e').label.toList
    rw [hwire]
    rfl

private theorem mem_tests_iff_exists_walk :
    ∀ {n : ℕ} (P : NBP ι α n) (u : Fin n) (l : List (ι × α)),
      l ∈ P.tests u ↔ ∃ π : Walk P u P.targetNode, π.tests = l
  | _, target, u, l => by
    have hu : u = 0 := Subsingleton.elim u 0
    subst hu
    simp only [tests, List.mem_singleton, targetNode]
    constructor
    · rintro rfl
      exact ⟨.nil 0, rfl⟩
    · rintro ⟨π, rfl⟩
      exact Walk.tests_eq_nil_of_eq π
  | _, node (n := n) P wires, u, l => by
    induction u using Fin.lastCases with
    | cast u =>
      rw [tests_node_castSucc, mem_tests_iff_exists_walk P u l, targetNode_node]
      constructor
      · rintro ⟨π, rfl⟩
        exact ⟨π.liftNode wires, π.tests_liftNode wires⟩
      · rintro ⟨π, rfl⟩
        exact Walk.cast_of_castSucc wires π
    | last =>
      rw [tests_node_last, List.mem_flatMap, targetNode_node]
      constructor
      · rintro ⟨w, hw, hl⟩
        rw [List.mem_map] at hl
        obtain ⟨l', hl', rfl⟩ := hl
        obtain ⟨π', hπ'⟩ := (mem_tests_iff_exists_walk P w.head l').mp hl'
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
        let idx : Fin ((P.node wires).wiresAt (Fin.last n)).length :=
          ⟨i, by simp [wiresAt_node_last, hi]⟩
        let e : Edge (P.node wires) := ⟨Fin.last n, idx⟩
        have hh : e.head = wires[i].head.castSucc := by
          change (((P.node wires).wiresAt (Fin.last n))[i]'idx.isLt).head = _
          simp [wiresAt_node_last, Wire.liftSucc]
        have hlab : e.label = wires[i].label := by
          change (((P.node wires).wiresAt (Fin.last n))[i]'idx.isLt).label = _
          simp [wiresAt_node_last, Wire.liftSucc]
        refine ⟨.cons e rfl hh (π'.liftNode wires), ?_⟩
        change e.label.toList ++ (π'.liftNode wires).tests = wires[i].label.toList ++ l'
        rw [hlab, Walk.tests_liftNode, hπ']
      · rintro ⟨π, rfl⟩
        generalize hu : (Fin.last n : Fin (n + 1)) = u' at π
        generalize hv : P.targetNode.castSucc = v' at π
        cases π with
        | nil =>
          have hne : (Fin.last n : Fin (n + 1)) ≠ P.targetNode.castSucc := by
            intro h
            have hval := congrArg Fin.val h
            simp only [Fin.val_last, Fin.val_castSucc] at hval
            exact absurd hval (ne_of_gt P.targetNode.isLt)
          exact absurd (hu.trans hv.symm) hne
        | cons e ht hh rest =>
          subst hu hv
          rcases e with ⟨ev, eidx⟩
          simp only [Edge.tail] at ht
          subst ht
          have hlen : ((P.node wires).wiresAt (Fin.last n)).length = wires.length := by
            simp [wiresAt_node_last]
          have hlt : eidx.val < wires.length := hlen ▸ eidx.isLt
          let e' : Edge (P.node wires) := ⟨Fin.last n, eidx⟩
          have hwire : Edge.wire e' = (wires[eidx.val]'hlt).liftSucc := by
            change ((P.node wires).wiresAt (Fin.last n))[eidx.val] = (wires[eidx.val]'hlt).liftSucc
            simp [wiresAt_node_last]
          have hhead :=
            (show (wires[eidx.val]'hlt).head.castSucc = (Edge.wire e').head by
              rw [hwire]; rfl).trans hh
          obtain ⟨π₀, hπ₀⟩ := Walk.cast_of_castSucc wires (hhead ▸ rest)
          refine ⟨wires[eidx.val]'hlt, List.getElem_mem hlt, List.mem_map.mpr ⟨π₀.tests, ?_, ?_⟩⟩
          · exact (mem_tests_iff_exists_walk P _ _).mpr ⟨π₀, rfl⟩
          · change (wires[eidx.val]'hlt).label.toList ++ π₀.tests =
              (Edge.wire e').label.toList ++ rest.tests
            rw [hπ₀, hwire]
            cases hhead
            rfl

theorem mem_routes_iff_exists_walk {n : ℕ} (P : NBP ι α n) (l : List (ι × α)) :
    l ∈ P.routes ↔ ∃ π : Walk P P.sourceNode P.targetNode, π.tests = l := by
  cases P with
  | target =>
    simpa [routes, tests, sourceNode, targetNode] using
      mem_tests_iff_exists_walk (target : NBP ι α 1) 0 l
  | node P wires =>
    rw [routes_node]
    exact mem_tests_iff_exists_walk (P.node wires) (Fin.last _) l

theorem accepts_iff_exists_active_walk [DecidableEq α] {n : ℕ}
    (P : NBP ι α n) (x : ι → α) :
    P.Accepts x ↔ ∃ π : Walk P P.sourceNode P.targetNode, π.Active x := by
  rw [Accepts, pathCount_eq_countP, ne_eq, List.countP_eq_zero]
  push Not
  constructor
  · rintro ⟨l, hl, hall⟩
    obtain ⟨π, rfl⟩ := (mem_routes_iff_exists_walk P l).mp hl
    exact ⟨π, (π.active_iff_all_tests x).mpr hall⟩
  · rintro ⟨π, hπ⟩
    exact ⟨π.tests, (mem_routes_iff_exists_walk P _).mpr ⟨π, rfl⟩,
      (π.active_iff_all_tests x).mp hπ⟩

theorem isReadK_iff_walks [DecidableEq ι] {k n : ℕ} (P : NBP ι α n) :
    P.IsReadK k ↔
      ∀ π : Walk P P.sourceNode P.targetNode, ∀ i : ι, (π.tests.map Prod.fst).count i ≤ k := by
  constructor
  · intro h π i
    exact h π.tests ((mem_routes_iff_exists_walk P _).mpr ⟨π, rfl⟩) i
  · intro h l hl i
    obtain ⟨π, rfl⟩ := (mem_routes_iff_exists_walk P l).mp hl
    exact h π i

/-- Syntactic reachability from `u` to `v` in `P`. -/
@[expose]
def HasWalk {n : ℕ} (P : NBP ι α n) (u v : Fin n) : Prop :=
  Nonempty (Walk P u v)

open scoped Classical in
/-- The set of coordinates tested on *some* syntactic walk in `P` from `u` to `v`. -/
@[expose]
noncomputable def reachVars {m n : ℕ} (P : NBP (Fin m) α n) (u v : Fin n) :
    Finset (Fin m) :=
  Finset.univ.filter fun i => ∃ π : Walk P u v, i ∈ π.tests.map Prod.fst

theorem mem_reachVars {m n : ℕ} (P : NBP (Fin m) α n) {u v : Fin n} {i : Fin m} :
    i ∈ P.reachVars u v ↔ ∃ π : Walk P u v, i ∈ π.tests.map Prod.fst := by
  classical
  simp [reachVars]

theorem reachVars_self {m n : ℕ} (P : NBP (Fin m) α n) (u : Fin n) :
    P.reachVars u u = ∅ := by
  ext i
  simp only [mem_reachVars, notMem_empty, iff_false, not_exists]
  intro π
  rw [π.tests_eq_nil_of_eq]
  simp

theorem reachVars_subset_of_hasWalk_right {m n : ℕ} (P : NBP (Fin m) α n)
    {u w v : Fin n} (hwv : P.HasWalk w v) : P.reachVars u w ⊆ P.reachVars u v := by
  obtain ⟨π₂⟩ := hwv
  intro i hi
  obtain ⟨π₁, hπ₁⟩ := (mem_reachVars P).mp hi
  refine (mem_reachVars P).mpr ⟨π₁.append π₂, ?_⟩
  rw [Walk.tests_append, List.map_append]
  exact List.mem_append_left _ hπ₁

/-- Along any syntactic chain of reachable nodes in a read-`k` NBP, every coordinate lies in the
reachability set of at most `k` consecutive segments. -/
theorem card_filter_mem_reachVars_le {m n k q : ℕ} (P : NBP (Fin m) α n)
    (hread : P.IsReadK k) (v : Fin (q + 1) → Fin n)
    (hsrc : P.HasWalk P.sourceNode (v 0))
    (htgt : P.HasWalk (v (Fin.last q)) P.targetNode)
    (hstep : ∀ a : Fin q, P.HasWalk (v a.castSucc) (v a.succ)) (i : Fin m) :
    #{a : Fin q | i ∈ P.reachVars (v a.castSucc) (v a.succ)} ≤ k := by
  classical
  -- Build a walk along the chain that tests `i` on every segment where `i ∈ reachVars`.
  have hchain : ∀ r : ℕ, (hr : r ≤ q) →
      ∃ π : Walk P (v 0) (v ⟨r, Nat.lt_succ_of_le hr⟩),
        #{a : Fin q | a.val < r ∧ i ∈ P.reachVars (v a.castSucc) (v a.succ)} ≤
          (π.tests.map Prod.fst).count i := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨.nil _, by simp⟩
    | succ r ih =>
      intro hr
      obtain ⟨π₁, hπ₁⟩ := ih (Nat.le_of_succ_le hr)
      let a₀ : Fin q := ⟨r, hr⟩
      have hseg : ∃ π₂ : Walk P (v a₀.castSucc) (v a₀.succ),
          (if i ∈ P.reachVars (v a₀.castSucc) (v a₀.succ) then 1 else 0) ≤
            (π₂.tests.map Prod.fst).count i := by
        by_cases hi : i ∈ P.reachVars (v a₀.castSucc) (v a₀.succ)
        · obtain ⟨π₂, hπ₂⟩ := (mem_reachVars P).mp hi
          exact ⟨π₂, by simpa [hi] using List.count_pos_iff.mpr hπ₂⟩
        · obtain ⟨π₂⟩ := hstep a₀
          exact ⟨π₂, by simp [hi]⟩
      obtain ⟨π₂, hπ₂⟩ := hseg
      refine ⟨π₁.append π₂, ?_⟩
      rw [Walk.tests_append, List.map_append, List.count_append]
      have hcard :
          #(Finset.univ.filter fun a : Fin q =>
            a.val < r + 1 ∧ i ∈ P.reachVars (v a.castSucc) (v a.succ)) =
          #(Finset.univ.filter fun a : Fin q =>
            a.val < r ∧ i ∈ P.reachVars (v a.castSucc) (v a.succ)) +
            if i ∈ P.reachVars (v a₀.castSucc) (v a₀.succ) then 1 else 0 := by
        by_cases hi : i ∈ P.reachVars (v a₀.castSucc) (v a₀.succ)
        · rw [ite_eq_left hi]
          have hEq :
              (Finset.univ.filter fun a : Fin q =>
                a.val < r + 1 ∧ i ∈ P.reachVars (v a.castSucc) (v a.succ)) =
              insert a₀ (Finset.univ.filter fun a : Fin q =>
                a.val < r ∧ i ∈ P.reachVars (v a.castSucc) (v a.succ)) := by
            ext a
            simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, a₀]
            constructor
            · rintro ⟨hlt, ha⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
              · exact Or.inr ⟨h, ha⟩
              · exact Or.inl h
            · rintro (h | ⟨hlt, ha⟩)
              · have ha0 : a = a₀ := Fin.ext h
                exact ⟨by omega, ha0 ▸ hi⟩
              · exact ⟨by omega, ha⟩
          rw [hEq, card_insert_of_notMem (by simp [a₀])]
        · rw [ite_eq_right hi, add_zero]
          congr 1
          ext a
          simp only [mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨hlt, ha⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
            · exact ⟨h, ha⟩
            · exfalso
              apply hi
              have : a = a₀ := Fin.ext h
              rwa [← this]
          · rintro ⟨hlt, ha⟩
            exact ⟨by omega, ha⟩
      omega
  obtain ⟨πmid, hπmid⟩ := hchain q le_rfl
  obtain ⟨πsrc⟩ := hsrc
  obtain ⟨πtgt⟩ := htgt
  have hfull := (isReadK_iff_walks P).mp hread ((πsrc.append πmid).append πtgt) i
  rw [Walk.tests_append, Walk.tests_append, List.map_append, List.map_append,
    List.count_append, List.count_append] at hfull
  have hfilter :
      (Finset.univ.filter fun a : Fin q =>
        a.val < q ∧ i ∈ P.reachVars (v a.castSucc) (v a.succ)) =
      Finset.univ.filter fun a : Fin q =>
        i ∈ P.reachVars (v a.castSucc) (v a.succ) := by
    ext a
    simp
  rw [hfilter] at hπmid
  omega

/-! ### Greedy walk cutting -/

/-- Find the first edge along a walk from `u` to `v` (starting from checkpoint `u₀`) where
`#(P.reachVars u₀ ·)` crosses `d`. -/
private theorem exists_first_cut_edge [DecidableEq α] {m n : ℕ} (P : NBP (Fin m) α n) (d : ℕ)
    {u₀ u v : Fin n} (π : Walk P u v) (h0 : P.HasWalk u₀ u)
    (hle : #(P.reachVars u₀ u) ≤ d) (hgt : d < #(P.reachVars u₀ v)) :
    ∃ (e : Edge P) (π₁ : Walk P u e.tail) (π₂ : Walk P e.head v),
      π₂.length < π.length ∧
      #(P.reachVars u₀ e.tail) ≤ d ∧
      d < #(P.reachVars u₀ e.head) ∧
      (∀ x : Fin m → α, π.Active x → π₁.Active x ∧ e.on x = true ∧ π₂.Active x) := by
  induction π with
  | nil u => exact absurd hgt (not_lt.mpr hle)
  | cons e ht hh rest ih =>
    subst ht hh
    by_cases hw : #(P.reachVars u₀ e.head) ≤ d
    · have h0' : P.HasWalk u₀ e.head := by
        obtain ⟨π₀⟩ := h0
        exact ⟨π₀.append (.cons e rfl rfl (.nil e.head))⟩
      obtain ⟨e', π₁', π₂', hlen, hle', hgt', hact⟩ := ih h0' hw hgt
      refine ⟨e', .cons e rfl rfl π₁', π₂', by simp [Walk.length]; omega, hle', hgt', ?_⟩
      intro x ⟨he, hrest⟩
      obtain ⟨h1, he', h2⟩ := hact x hrest
      exact ⟨⟨he, h1⟩, he', h2⟩
    · refine ⟨e, .nil e.tail, rest, by simp [Walk.length], hle, not_le.mp hw, ?_⟩
      intro x ⟨he, hrest⟩
      exact ⟨trivial, he, hrest⟩

/-- Start node of segment `a : Fin (edges.length + 1)` determined by a cut sequence `edges`
between `u` and `v`. -/
@[expose]
def segStart {n : ℕ} {P : NBP ι α n} (u : Fin n) (edges : List (Edge P))
    (a : Fin (edges.length + 1)) : Fin n :=
  if h : a.val = 0 then u else (edges[a.val - 1]'(by omega)).head

/-- End node of segment `a : Fin (edges.length + 1)` determined by a cut sequence `edges`
between `u` and `v`. -/
@[expose]
def segEnd {n : ℕ} {P : NBP ι α n} (v : Fin n) (edges : List (Edge P))
    (a : Fin (edges.length + 1)) : Fin n :=
  if h : a.val < edges.length then (edges[a.val]'h).tail else v

/-- Checkpoint node `a : Fin (edges.length + 2)` along a cut sequence `edges`:
`u`, then `edges[0].head`, ..., `edges[q-1].head`, then `v`. -/
@[expose]
def cutNode {n : ℕ} {P : NBP ι α n} (u v : Fin n) (edges : List (Edge P))
    (a : Fin (edges.length + 2)) : Fin n :=
  if h0 : a.val = 0 then u
  else if h1 : a.val ≤ edges.length then (edges[a.val - 1]'(by omega)).head
  else v

theorem segStart_cons_zero {n : ℕ} {P : NBP ι α n} (u : Fin n) (e : Edge P)
    (edges : List (Edge P)) : segStart u (e :: edges) 0 = u := by
  simp [segStart]

theorem segStart_cons_succ {n : ℕ} {P : NBP ι α n} (u : Fin n) (e : Edge P)
    (edges : List (Edge P)) (a : Fin (edges.length + 1)) :
    segStart u (e :: edges) a.succ = segStart e.head edges a := by
  cases a using Fin.cases with
  | zero => simp [segStart]
  | succ b => simp [segStart]

theorem segEnd_cons_zero {n : ℕ} {P : NBP ι α n} (v : Fin n) (e : Edge P)
    (edges : List (Edge P)) : segEnd v (e :: edges) 0 = e.tail := by
  simp [segEnd]

theorem segEnd_cons_succ {n : ℕ} {P : NBP ι α n} (v : Fin n) (e : Edge P)
    (edges : List (Edge P)) (a : Fin (edges.length + 1)) :
    segEnd v (e :: edges) a.succ = segEnd v edges a := by
  simp only [segEnd, Fin.val_succ, List.length_cons, Nat.add_lt_add_iff_right]
  split_ifs with h <;> rfl

/-- Any walk from `u` to `v` can be greedily cut into segments each having `≤ d` reachable
variables, separated by transition edges each crossing `d` from the previous checkpoint. -/
private theorem exists_greedyCut [DecidableEq α] {m n : ℕ} (P : NBP (Fin m) α n) (d : ℕ) :
    ∀ (L : ℕ) {u v : Fin n} (π : Walk P u v), π.length ≤ L →
      ∃ edges : List (Edge P),
        (∀ a : Fin (edges.length + 1),
          #(P.reachVars (segStart u edges a) (segEnd v edges a)) ≤ d) ∧
        (∀ a : Fin edges.length,
          d < #(P.reachVars (segStart u edges a.castSucc) (edges[a.val]).head)) ∧
        (∀ a : Fin (edges.length + 1),
          P.HasWalk (segStart u edges a) (segEnd v edges a)) ∧
        (∀ x : Fin m → α, π.Active x →
          (∀ e ∈ edges, e.on x = true) ∧
          (∀ a : Fin (edges.length + 1),
            ∃ σ : Walk P (segStart u edges a) (segEnd v edges a), σ.Active x)) := by
  intro L
  induction L with
  | zero =>
    intro u v π hL
    cases π with
    | nil u =>
      have hzero : ∀ a : Fin (([] : List (Edge P)).length + 1), a = 0 := fun a =>
        Fin.ext (by
          have h := a.isLt
          simp only [List.length_nil] at h
          change a.val = 0
          omega)
      refine ⟨[], ?_, fun a => a.elim0, ?_, ?_⟩
      · intro a; rw [hzero a]; simp [segStart, segEnd, reachVars_self]
      · intro a; rw [hzero a]; exact ⟨.nil u⟩
      · intro x _; refine ⟨by simp, fun a => ?_⟩; rw [hzero a]; exact ⟨.nil u, trivial⟩
    | cons _ _ _ _ => simp [Walk.length] at hL
  | succ L ih =>
    intro u v π hL
    by_cases huv : #(P.reachVars u v) ≤ d
    · have hzero : ∀ a : Fin (([] : List (Edge P)).length + 1), a = 0 := fun a =>
        Fin.ext (by
          have h := a.isLt
          simp only [List.length_nil] at h
          change a.val = 0
          omega)
      refine ⟨[], ?_, fun a => a.elim0, ?_, ?_⟩
      · intro a; rw [hzero a]; simpa [segStart, segEnd] using huv
      · intro a; rw [hzero a]; exact ⟨π⟩
      · intro x hx; refine ⟨by simp, fun a => ?_⟩; rw [hzero a]; exact ⟨π, hx⟩
    · obtain ⟨e, π₁, π₂, hlen, hle, hgt, hact⟩ :=
        exists_first_cut_edge P d π ⟨.nil u⟩ (by rw [reachVars_self]; simp) (not_le.mp huv)
      obtain ⟨edges, hseg, hcross, hwalk, hactive⟩ := ih π₂ (by omega)
      refine ⟨e :: edges, ?_, ?_, ?_, ?_⟩
      · intro a
        cases a using Fin.cases with
        | zero => simpa [segStart_cons_zero, segEnd_cons_zero] using hle
        | succ b => simpa [segStart_cons_succ, segEnd_cons_succ] using hseg b
      · intro a
        cases a using Fin.cases with
        | zero => simpa [segStart_cons_zero] using hgt
        | succ b => simpa [segStart_cons_succ] using hcross b
      · intro a
        cases a using Fin.cases with
        | zero => simpa [segStart_cons_zero, segEnd_cons_zero] using ⟨π₁⟩
        | succ b => simpa [segStart_cons_succ, segEnd_cons_succ] using hwalk b
      · intro x hx
        obtain ⟨h1, he, h2⟩ := hact x hx
        obtain ⟨hedges, hsegs⟩ := hactive x h2
        refine ⟨?_, ?_⟩
        · intro e' he'
          rcases List.mem_cons.mp he' with rfl | he'
          · exact he
          · exact hedges e' he'
        · intro a
          cases a using Fin.cases with
          | zero => rw [segStart_cons_zero, segEnd_cons_zero]; exact ⟨π₁, h1⟩
          | succ b => rw [segStart_cons_succ, segEnd_cons_succ]; exact hsegs b

/-- Soundness of segment-and-transition reconstruction: if every transition edge in `edges` is
active on `x` and every segment has an active walk on `x`, then `u` has an active walk to `v`
on `x`. -/
private theorem exists_active_walk_of_segments [DecidableEq α] {n : ℕ} (P : NBP ι α n)
    (x : ι → α) :
    ∀ (edges : List (Edge P)) (u v : Fin n),
      (∀ e ∈ edges, e.on x = true) →
      (∀ a : Fin (edges.length + 1),
        ∃ σ : Walk P (segStart u edges a) (segEnd v edges a), σ.Active x) →
      ∃ π : Walk P u v, π.Active x
  | [], u, v, _, hseg => by
    simpa [segStart, segEnd] using hseg 0
  | e :: edges, u, v, hedges, hseg => by
    have h0 := hseg 0
    rw [segStart_cons_zero, segEnd_cons_zero] at h0
    obtain ⟨σ₀, hσ₀⟩ := h0
    obtain ⟨πrest, hπrest⟩ := exists_active_walk_of_segments P x edges e.head v
      (fun e' he' => hedges e' (List.mem_cons_of_mem e he'))
      (fun b => by
        have hb := hseg b.succ
        rwa [segStart_cons_succ, segEnd_cons_succ] at hb)
    exact ⟨σ₀.append (.cons e rfl rfl πrest),
      (σ₀.active_append x _).mpr ⟨hσ₀, hedges e (List.mem_cons_self ..), hπrest⟩⟩

/-- From a valid segment chain, `cutNode` satisfies `HasWalk` at every step and each segment's
reachability variables lie inside the corresponding checkpoint interval. -/
private theorem cutNode_chain_props {m n : ℕ} (P : NBP (Fin m) α n) (edges : List (Edge P))
    (hwalk : ∀ a : Fin (edges.length + 1),
      P.HasWalk (segStart P.sourceNode edges a) (segEnd P.targetNode edges a)) :
    cutNode P.sourceNode P.targetNode edges 0 = P.sourceNode ∧
    cutNode P.sourceNode P.targetNode edges (Fin.last (edges.length + 1)) = P.targetNode ∧
    (∀ a : Fin (edges.length + 1),
      P.HasWalk (cutNode P.sourceNode P.targetNode edges a.castSucc)
        (cutNode P.sourceNode P.targetNode edges a.succ)) ∧
    (∀ a : Fin (edges.length + 1),
      P.reachVars (segStart P.sourceNode edges a) (segEnd P.targetNode edges a) ⊆
        P.reachVars (cutNode P.sourceNode P.targetNode edges a.castSucc)
          (cutNode P.sourceNode P.targetNode edges a.succ)) ∧
    (∀ a : Fin edges.length,
      cutNode P.sourceNode P.targetNode edges a.castSucc.castSucc =
        segStart P.sourceNode edges a.castSucc ∧
      cutNode P.sourceNode P.targetNode edges a.castSucc.succ = (edges[a.val]).head) := by
  have hstart (a : Fin (edges.length + 1)) :
      cutNode P.sourceNode P.targetNode edges a.castSucc = segStart P.sourceNode edges a := by
    simp only [cutNode, segStart, Fin.val_castSucc]
    split_ifs with h0 h1
    · rfl
    · rfl
    · omega
  refine ⟨by simp [cutNode], by simp [cutNode], ?_, ?_, ?_⟩
  · intro a
    rw [hstart a]
    obtain ⟨σ⟩ := hwalk a
    by_cases ha : a.val < edges.length
    · have hsucc : cutNode P.sourceNode P.targetNode edges a.succ = (edges[a.val]'ha).head := by
        simp only [cutNode, Fin.val_succ, Nat.succ_ne_zero, dite_false]
        rw [dite_eq_left (by omega)]
        simp
      have hend : segEnd P.targetNode edges a = (edges[a.val]'ha).tail := by
        simp [segEnd, ha]
      rw [hsucc]
      exact ⟨(hend ▸ σ).append (.cons (edges[a.val]'ha) rfl rfl (.nil _))⟩
    · have hsucc : cutNode P.sourceNode P.targetNode edges a.succ = P.targetNode := by
        simp only [cutNode, Fin.val_succ, Nat.succ_ne_zero, dite_false]
        rw [dite_eq_right (by omega)]
      have hend : segEnd P.targetNode edges a = P.targetNode := by
        simp [segEnd, ha]
      rw [hsucc]
      exact ⟨hend ▸ σ⟩
  · intro a
    rw [hstart a]
    by_cases ha : a.val < edges.length
    · have hsucc : cutNode P.sourceNode P.targetNode edges a.succ = (edges[a.val]'ha).head := by
        simp only [cutNode, Fin.val_succ, Nat.succ_ne_zero, dite_false]
        rw [dite_eq_left (by omega)]
        simp
      have hend : segEnd P.targetNode edges a = (edges[a.val]'ha).tail := by
        simp [segEnd, ha]
      rw [hsucc, hend]
      exact P.reachVars_subset_of_hasWalk_right ⟨.cons (edges[a.val]'ha) rfl rfl (.nil _)⟩
    · have hsucc : cutNode P.sourceNode P.targetNode edges a.succ = P.targetNode := by
        simp only [cutNode, Fin.val_succ, Nat.succ_ne_zero, dite_false]
        rw [dite_eq_right (by omega)]
      have hend : segEnd P.targetNode edges a = P.targetNode := by
        simp [segEnd, ha]
      rw [hsucc, hend]
  · intro a
    refine ⟨hstart a.castSucc, ?_⟩
    simp only [cutNode, Fin.val_succ, Fin.val_castSucc, Nat.succ_ne_zero, dite_false]
    rw [dite_eq_left (by omega)]
    simp

/-- A syntactic read-`k` greedy cut sequence has length strictly less than `4 * k ^ 2` and every
variable appears in at most `k` segments. -/
private theorem greedyCut_length_and_freq {m n k : ℕ} (P : NBP (Fin m) α n)
    (hk : 1 ≤ k) (hread : P.IsReadK k) (edges : List (Edge P))
    (hcross : ∀ a : Fin edges.length,
      m / (4 * k) < #(P.reachVars (segStart P.sourceNode edges a.castSucc) (edges[a.val]).head))
    (hwalk : ∀ a : Fin (edges.length + 1),
      P.HasWalk (segStart P.sourceNode edges a) (segEnd P.targetNode edges a)) :
    edges.length < 4 * k ^ 2 ∧
    (∀ i : Fin m,
      #{a : Fin (edges.length + 1) |
        i ∈ P.reachVars (segStart P.sourceNode edges a) (segEnd P.targetNode edges a)} ≤ k) := by
  classical
  obtain ⟨hc0, hclast, hcstep, hsub, hcross_eq⟩ := cutNode_chain_props P edges hwalk
  have hsrc : P.HasWalk P.sourceNode (cutNode P.sourceNode P.targetNode edges 0) := by
    rw [hc0]; exact ⟨.nil P.sourceNode⟩
  have htgt : P.HasWalk (cutNode P.sourceNode P.targetNode edges (Fin.last (edges.length + 1)))
      P.targetNode := by
    rw [hclast]; exact ⟨.nil P.targetNode⟩
  have hfreq_all : ∀ i : Fin m,
      #{a : Fin (edges.length + 1) |
        i ∈ P.reachVars (cutNode P.sourceNode P.targetNode edges a.castSucc)
          (cutNode P.sourceNode P.targetNode edges a.succ)} ≤ k :=
    card_filter_mem_reachVars_le P hread (cutNode P.sourceNode P.targetNode edges)
      hsrc htgt hcstep
  have hfreq_seg : ∀ i : Fin m,
      #{a : Fin (edges.length + 1) |
        i ∈ P.reachVars (segStart P.sourceNode edges a) (segEnd P.targetNode edges a)} ≤ k := by
    intro i
    refine (card_le_card ?_).trans (hfreq_all i)
    intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha ⊢
    exact hsub a ha
  refine ⟨?_, hfreq_seg⟩
  -- Double-count incidences across the `edges.length` crossing intervals.
  set d := m / (4 * k)
  have hsum_lo : edges.length * (d + 1) ≤
      ∑ a : Fin edges.length,
        #(P.reachVars (cutNode P.sourceNode P.targetNode edges a.castSucc.castSucc)
          (cutNode P.sourceNode P.targetNode edges a.castSucc.succ)) := by
    calc edges.length * (d + 1)
        = ∑ _a : Fin edges.length, (d + 1) := by simp
      _ ≤ _ := sum_le_sum fun a _ => by
          rw [(hcross_eq a).1, (hcross_eq a).2]
          exact hcross a
  have hsum_hi :
      ∑ a : Fin edges.length,
        #(P.reachVars (cutNode P.sourceNode P.targetNode edges a.castSucc.castSucc)
          (cutNode P.sourceNode P.targetNode edges a.castSucc.succ)) ≤ m * k := by
    calc ∑ a : Fin edges.length,
          #(P.reachVars (cutNode P.sourceNode P.targetNode edges a.castSucc.castSucc)
            (cutNode P.sourceNode P.targetNode edges a.castSucc.succ))
        ≤ ∑ a : Fin (edges.length + 1),
          #(P.reachVars (cutNode P.sourceNode P.targetNode edges a.castSucc)
            (cutNode P.sourceNode P.targetNode edges a.succ)) := by
          rw [Fin.sum_univ_castSucc]
          exact Nat.le_add_right _ _
      _ = ∑ i : Fin m,
            #{a : Fin (edges.length + 1) |
              i ∈ P.reachVars (cutNode P.sourceNode P.targetNode edges a.castSucc)
                (cutNode P.sourceNode P.targetNode edges a.succ)} := by
          have h1 (a : Fin (edges.length + 1)) :
              #(P.reachVars (cutNode P.sourceNode P.targetNode edges a.castSucc)
                (cutNode P.sourceNode P.targetNode edges a.succ)) =
                ∑ i : Fin m,
                  if i ∈ P.reachVars (cutNode P.sourceNode P.targetNode edges a.castSucc)
                    (cutNode P.sourceNode P.targetNode edges a.succ) then 1 else 0 := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.sum_const, smul_eq_mul, mul_one]
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.card_filter]
      _ ≤ ∑ _i : Fin m, k := sum_le_sum fun i _ => hfreq_all i
      _ = m * k := by simp
  have hlt : m < 4 * k * (d + 1) := Nat.lt_mul_div_succ m (by omega)
  have hlt2 : m * k < 4 * k ^ 2 * (d + 1) := by
    have : m * k < 4 * k * (d + 1) * k := Nat.mul_lt_mul_of_pos_right hlt (by omega)
    linarith [show 4 * k * (d + 1) * k = 4 * k ^ 2 * (d + 1) by ring]
  have hprod : edges.length * (d + 1) < 4 * k ^ 2 * (d + 1) :=
    lt_of_le_of_lt (hsum_lo.trans hsum_hi) hlt2
  exact Nat.lt_of_mul_lt_mul_right hprod

end Walks

end NBP

/-! ### Balanced rectangles and hypergraph two-coloring -/

/-- A *balanced `s`-rectangle* over `Fin m → α` is a set `{x | predLeft x ∧ predRight x}` where
`left` and `right` are disjoint coordinate sets of size at least `s` each, `predLeft` does not
depend on coordinates in `right`, and `predRight` does not depend on coordinates in `left`
[Borodin, Razborov and Smolensky, Section 2][BorodinRazborovSmolensky1993]. -/
structure BalancedRectangle (m : ℕ) (α : Type*) (s : ℕ) where
  /-- The first distinguished coordinate set. -/
  left : Finset (Fin m)
  /-- The second distinguished coordinate set. -/
  right : Finset (Fin m)
  /-- The two distinguished coordinate sets are disjoint. -/
  disjoint : Disjoint left right
  /-- The first set has at least `s` coordinates. -/
  card_left : s ≤ left.card
  /-- The second set has at least `s` coordinates. -/
  card_right : s ≤ right.card
  /-- Predicate independent of `right`. -/
  predLeft : (Fin m → α) → Prop
  /-- Predicate independent of `left`. -/
  predRight : (Fin m → α) → Prop
  /-- `predLeft` does not depend on coordinates in `right`. -/
  indepLeft : ∀ x y, (∀ i ∉ right, x i = y i) → (predLeft x ↔ predLeft y)
  /-- `predRight` does not depend on coordinates in `left`. -/
  indepRight : ∀ x y, (∀ i ∉ left, x i = y i) → (predRight x ↔ predRight y)

/-- The set of inputs belonging to a balanced rectangle. -/
@[expose]
def BalancedRectangle.toSet {m s : ℕ} {α : Type*} (R : BalancedRectangle m α s) :
    Set (Fin m → α) :=
  {x | R.predLeft x ∧ R.predRight x}

/-- Counting subsets `S : Finset (Fin q)` containing `P` and disjoint from `Q` (for disjoint
`P, Q`). -/
private theorem card_finset_subset_and_disjoint {q : ℕ} (P Q : Finset (Fin q))
    (hd : Disjoint P Q) :
    #{S : Finset (Fin q) | P ⊆ S ∧ Disjoint Q S} = 2 ^ (q - (#P + #Q)) := by
  classical
  have hbij : #{S : Finset (Fin q) | P ⊆ S ∧ Disjoint Q S} =
      #((P ∪ Q)ᶜ.powerset) := by
    refine card_bij (fun S _ => S \ P) (fun S hS => ?_) (fun S₁ hS₁ S₂ hS₂ hEq => ?_)
      (fun T hT => ?_)
    · obtain ⟨_, hPS, hQS⟩ := mem_filter.mp hS
      rw [mem_powerset]
      intro a ha
      rw [mem_sdiff] at ha
      rw [mem_compl, mem_union]
      rintro (hP | hQ)
      · exact ha.2 hP
      · exact disjoint_left.mp hQS hQ ha.1
    · obtain ⟨_, hP₁, _⟩ := mem_filter.mp hS₁
      obtain ⟨_, hP₂, _⟩ := mem_filter.mp hS₂
      rw [← union_sdiff_of_subset hP₁, ← union_sdiff_of_subset hP₂, hEq]
    · rw [mem_powerset] at hT
      refine ⟨P ∪ T, mem_filter.mpr ⟨mem_univ _, subset_union_left, ?_⟩, ?_⟩
      · rw [disjoint_union_right]
        refine ⟨hd.symm, disjoint_left.mpr fun a haQ haT => ?_⟩
        have := hT haT
        rw [mem_compl, mem_union] at this
        exact this (Or.inr haQ)
      · rw [union_sdiff_cancel_left]
        exact disjoint_left.mpr fun a haP haT => by
          have := hT haT
          rw [mem_compl, mem_union] at this
          exact this (Or.inl haP)
  rw [hbij, card_powerset, card_compl, Fintype.card_fin, card_union_of_disjoint hd]

/-- **Hypergraph two-coloring lemma**: given a family `U : Fin q → Finset (Fin m)` of segments
each of size at most `m / (4 * k)` where every coordinate belongs to at most `k` segments, and an
excluded set `W` of at most `4 * k ^ 2` coordinates, there is a subset `S` of segments and
disjoint sets `A, B ⊆ Fin m \ W` of size at least `m / (16 * 4 ^ k)` each such that segments in
`S` avoid `B` and segments outside `S` avoid `A`. -/
private theorem exists_balanced_disjoint_sets_of_bounded_freq {m k q : ℕ}
    (hk : 1 ≤ k) (hm : 64 * k ^ 2 * 4 ^ k ≤ m)
    (U : Fin q → Finset (Fin m))
    (hU_card : ∀ a, #(U a) ≤ m / (4 * k))
    (hU_freq : ∀ i, #{a : Fin q | i ∈ U a} ≤ k)
    (W : Finset (Fin m)) (hW : #W ≤ 4 * k ^ 2) :
    ∃ (S : Finset (Fin q)) (A B : Finset (Fin m)),
      Disjoint A B ∧ Disjoint A W ∧ Disjoint B W ∧
      (∀ a ∈ S, Disjoint (U a) B) ∧
      (∀ a ∉ S, Disjoint (U a) A) ∧
      m / (16 * 4 ^ k) ≤ #A ∧ m / (16 * 4 ^ k) ≤ #B := by
  classical
  let occ : Fin m → Finset (Fin q) := fun i => Finset.univ.filter fun a => i ∈ U a
  have hocc_le : ∀ i, #(occ i) ≤ k := hU_freq
  let Z : Finset (Fin m) := Finset.univ.filter fun i => occ i = ∅
  let V : Finset (Fin m) := Zᶜ
  have h4k_pos : 4 ≤ 4 ^ k := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 4) hk
    simpa using this
  by_cases hZ : m ≤ 2 * #Z
  · -- Case 1: at least `m / 2` variables never appear in any segment.
    let Z' := Z \ W
    have hZ'_card : m - 8 * k ^ 2 ≤ 2 * #Z' := by
      have : #Z - #W ≤ #Z' := le_card_sdiff W Z
      omega
    obtain ⟨A, hAZ', hAcard⟩ := exists_subset_card_eq (Nat.div_le_self #Z' 2)
    let B := Z' \ A
    have hBcard : #Z' / 2 ≤ #B := by
      have hcard := card_sdiff_add_card_eq_card hAZ'
      change #B + #A = #Z' at hcard
      omega
    have hdisj : Disjoint A B := disjoint_sdiff
    have hAW : Disjoint A W := disjoint_of_subset_left hAZ' sdiff_disjoint
    have hBW : Disjoint B W := disjoint_of_subset_left sdiff_subset sdiff_disjoint
    have hZ_avoid : ∀ i ∈ Z', ∀ a : Fin q, i ∉ U a := by
      intro i hi a hia
      have hiZ : i ∈ Z := (mem_sdiff.mp hi).1
      have hemp : occ i = ∅ := (mem_filter.mp hiZ).2
      have hmem : a ∈ occ i := mem_filter.mpr ⟨mem_univ a, hia⟩
      rw [hemp] at hmem
      exact notMem_empty a hmem
    have hhalf_ge : m / (16 * 4 ^ k) ≤ #Z' / 2 := by
      have h1 : 16 * k ^ 2 + 4 ≤ m := by nlinarith
      have h2 : m / 2 ≤ 2 * #Z' := by omega
      have h3 : m / 8 ≤ #Z' / 2 := by omega
      have h4 : 8 ≤ 16 * 4 ^ k := by omega
      exact (Nat.div_le_div_left h4 (by omega)).trans h3
    refine ⟨∅, A, B, hdisj, hAW, hBW, ?_, ?_, hAcard ▸ hhalf_ge, hhalf_ge.trans hBcard⟩
    · intro a ha; exact (notMem_empty a ha).elim
    · intro a _
      exact disjoint_right.mpr fun i hiA => hZ_avoid i (hAZ' hiA) a
  · -- Case 2: more than `m / 2` variables appear in at least one segment.
    have hV : m ≤ 2 * #V := by
      have hcard := card_compl_add_card Z
      change #V + #Z = Fintype.card (Fin m) at hcard
      rw [Fintype.card_fin] at hcard
      omega
    let A₀ : Finset (Fin q) → Finset (Fin m) := fun S => V.filter fun i => occ i ⊆ S
    let B₀ : Finset (Fin q) → Finset (Fin m) := fun S => V.filter fun i => Disjoint (occ i) S
    -- Every `i ∈ V` has at least `m / 4` partners `j ∈ V` with disjoint `occ`.
    have hpartners : ∀ i ∈ V,
        m ≤ 4 * #{j ∈ V | Disjoint (occ i) (occ j)} := by
      intro i _
      let bad := (occ i).biUnion U
      have hbad_card : 4 * #bad ≤ m := by
        have h1 : #bad ≤ ∑ a ∈ occ i, #(U a) := card_biUnion_le
        have h2 : ∑ a ∈ occ i, #(U a) ≤ #(occ i) * (m / (4 * k)) := by
          calc ∑ a ∈ occ i, #(U a)
              ≤ ∑ _a ∈ occ i, (m / (4 * k)) := sum_le_sum fun a _ => hU_card a
            _ = #(occ i) * (m / (4 * k)) := by simp
        have h3 : #(occ i) * (m / (4 * k)) ≤ k * (m / (4 * k)) :=
          Nat.mul_le_mul_right _ (hocc_le i)
        have h4 : 4 * (k * (m / (4 * k))) = (4 * k) * (m / (4 * k)) := by ring
        have h5 : (4 * k) * (m / (4 * k)) ≤ m := Nat.mul_div_le m (4 * k)
        omega
      have hsub : V \ bad ⊆ V.filter fun j => Disjoint (occ i) (occ j) := by
        intro j hj
        rw [mem_sdiff] at hj
        refine mem_filter.mpr ⟨hj.1, disjoint_left.mpr fun a hai haj => ?_⟩
        apply hj.2
        exact mem_biUnion.mpr ⟨a, hai, (mem_filter.mp haj).2⟩
      have hdiff : #V - #bad ≤ #(V \ bad) := le_card_sdiff bad V
      have hle := card_le_card hsub
      omega
    -- For each disjoint pair `(i, j)`, at least `2 ^ q / 4 ^ k` subsets `S` separate them.
    have hsep : ∀ i j : Fin m, Disjoint (occ i) (occ j) →
        2 ^ q ≤ 4 ^ k * #{S : Finset (Fin q) | occ i ⊆ S ∧ Disjoint (occ j) S} := by
      intro i j hd
      rw [card_finset_subset_and_disjoint (occ i) (occ j) hd]
      have h4pow : (4 : ℕ) ^ k = 2 ^ (2 * k) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      rw [h4pow, ← pow_add]
      have hsum_le : #(occ i) + #(occ j) ≤ 2 * k := by
        have := hocc_le i; have := hocc_le j; omega
      have hle_q : #(occ i) + #(occ j) ≤ q := by
        have := card_union_of_disjoint hd
        have hle : #(occ i ∪ occ j) ≤ q := by
          simpa [Fintype.card_fin] using card_le_univ (occ i ∪ occ j)
        omega
      exact Nat.pow_le_pow_right (by omega) (by omega)
    -- Double-counting `∑ S, #(A₀ S) * #(B₀ S)`.
    have hdouble :
        ∑ S : Finset (Fin q), #(A₀ S) * #(B₀ S) =
          ∑ i ∈ V, ∑ j ∈ V, #{S : Finset (Fin q) | occ i ⊆ S ∧ Disjoint (occ j) S} := by
      have h1 : ∀ S : Finset (Fin q),
          #(A₀ S) * #(B₀ S) =
            ∑ i ∈ V, ∑ j ∈ V, if occ i ⊆ S ∧ Disjoint (occ j) S then 1 else 0 := by
        intro S
        simp only [A₀, B₀, card_filter, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases h1 : occ i ⊆ S <;> by_cases h2 : Disjoint (occ j) S <;> simp [h1, h2]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← card_filter]
    have hsum_ge :
        2 ^ q * m ^ 2 ≤ 8 * 4 ^ k * ∑ S : Finset (Fin q), #(A₀ S) * #(B₀ S) := by
      have hstep1 :
          2 ^ q * ∑ i ∈ V, #{j ∈ V | Disjoint (occ i) (occ j)} ≤
            4 ^ k * ∑ S : Finset (Fin q), #(A₀ S) * #(B₀ S) := by
        rw [hdouble, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.mul_sum]
        calc 2 ^ q * #{j ∈ V | Disjoint (occ i) (occ j)}
            = ∑ j ∈ V, if Disjoint (occ i) (occ j) then 2 ^ q else 0 := by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
                mul_comm]
          _ ≤ ∑ j ∈ V, 4 ^ k * #{S : Finset (Fin q) | occ i ⊆ S ∧ Disjoint (occ j) S} := by
              refine Finset.sum_le_sum fun j _ => ?_
              split_ifs with hd
              · exact hsep i j hd
              · exact Nat.zero_le _
      have hstep2 : m ^ 2 ≤ 8 * ∑ i ∈ V, #{j ∈ V | Disjoint (occ i) (occ j)} := by
        have h1 : #V * m ≤ 4 * ∑ i ∈ V, #{j ∈ V | Disjoint (occ i) (occ j)} := by
          rw [Finset.mul_sum]
          calc #V * m = ∑ _i ∈ V, m := by simp
            _ ≤ ∑ i ∈ V, 4 * #{j ∈ V | Disjoint (occ i) (occ j)} :=
              Finset.sum_le_sum fun i hi => hpartners i hi
        have h2 : m ^ 2 ≤ 2 * (#V * m) := by nlinarith
        omega
      calc 2 ^ q * m ^ 2
          ≤ 2 ^ q * (8 * ∑ i ∈ V, #{j ∈ V | Disjoint (occ i) (occ j)}) :=
            Nat.mul_le_mul_left _ hstep2
        _ = 8 * (2 ^ q * ∑ i ∈ V, #{j ∈ V | Disjoint (occ i) (occ j)}) := by ring
        _ ≤ 8 * (4 ^ k * ∑ S : Finset (Fin q), #(A₀ S) * #(B₀ S)) :=
            Nat.mul_le_mul_left _ hstep1
        _ = 8 * 4 ^ k * ∑ S : Finset (Fin q), #(A₀ S) * #(B₀ S) := by ring
    -- Pigeonhole over all `2 ^ q` subsets `S : Finset (Fin q)`.
    have hexists : ∃ S : Finset (Fin q), m ^ 2 ≤ 8 * 4 ^ k * (#(A₀ S) * #(B₀ S)) := by
      by_contra hall
      push Not at hall
      have hlt : ∑ S : Finset (Fin q), (8 * 4 ^ k * (#(A₀ S) * #(B₀ S))) <
          ∑ _S : Finset (Fin q), m ^ 2 := by
        refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty) fun S _ => hall S
      rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_finset,
        Fintype.card_fin, smul_eq_mul] at hlt
      omega
    obtain ⟨S, hS⟩ := hexists
    have hm_pos : 0 < m := by nlinarith
    have hA₀_le : #(A₀ S) ≤ m := by
      simpa [Fintype.card_fin] using card_le_univ (A₀ S)
    have hB₀_le : #(B₀ S) ≤ m := by
      simpa [Fintype.card_fin] using card_le_univ (B₀ S)
    have hA₀_ge : m ≤ 8 * 4 ^ k * #(A₀ S) := by
      have : m * m ≤ (8 * 4 ^ k * #(A₀ S)) * m := by
        calc m * m = m ^ 2 := (sq m).symm
          _ ≤ 8 * 4 ^ k * (#(A₀ S) * #(B₀ S)) := hS
          _ = (8 * 4 ^ k * #(A₀ S)) * #(B₀ S) := by ring
          _ ≤ (8 * 4 ^ k * #(A₀ S)) * m := Nat.mul_le_mul_left _ hB₀_le
      exact Nat.le_of_mul_le_mul_right this hm_pos
    have hB₀_ge : m ≤ 8 * 4 ^ k * #(B₀ S) := by
      have : m * m ≤ (8 * 4 ^ k * #(B₀ S)) * m := by
        calc m * m = m ^ 2 := (sq m).symm
          _ ≤ 8 * 4 ^ k * (#(A₀ S) * #(B₀ S)) := hS
          _ = (8 * 4 ^ k * #(B₀ S)) * #(A₀ S) := by ring
          _ ≤ (8 * 4 ^ k * #(B₀ S)) * m := Nat.mul_le_mul_left _ hA₀_le
      exact Nat.le_of_mul_le_mul_right this hm_pos
    let A := A₀ S \ W
    let B := B₀ S \ W
    have hA_card : m / (16 * 4 ^ k) ≤ #A := by
      have hdiff : #(A₀ S) - #W ≤ #A := le_card_sdiff W (A₀ S)
      have hmul : m ≤ 16 * 4 ^ k * #A := by
        have h1 : 16 * 4 ^ k * #(A₀ S) ≤ 16 * 4 ^ k * (#A + #W) :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 : 16 * 4 ^ k * #W ≤ m := by
          calc 16 * 4 ^ k * #W ≤ 16 * 4 ^ k * (4 * k ^ 2) := Nat.mul_le_mul_left _ hW
            _ = 64 * k ^ 2 * 4 ^ k := by ring
            _ ≤ m := hm
        linarith
      exact Nat.div_le_of_le_mul hmul
    have hB_card : m / (16 * 4 ^ k) ≤ #B := by
      have hdiff : #(B₀ S) - #W ≤ #B := le_card_sdiff W (B₀ S)
      have hmul : m ≤ 16 * 4 ^ k * #B := by
        have h1 : 16 * 4 ^ k * #(B₀ S) ≤ 16 * 4 ^ k * (#B + #W) :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 : 16 * 4 ^ k * #W ≤ m := by
          calc 16 * 4 ^ k * #W ≤ 16 * 4 ^ k * (4 * k ^ 2) := Nat.mul_le_mul_left _ hW
            _ = 64 * k ^ 2 * 4 ^ k := by ring
            _ ≤ m := hm
        linarith
      exact Nat.div_le_of_le_mul hmul
    have hAB_disj : Disjoint A B := by
      refine disjoint_left.mpr fun i hiA hiB => ?_
      have hiA₀ := mem_filter.mp (mem_sdiff.mp hiA).1
      have hiB₀ := mem_filter.mp (mem_sdiff.mp hiB).1
      have hiV : occ i ≠ ∅ := by
        have := mem_compl.mp hiA₀.1
        simpa [Z] using this
      obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.mp hiV
      exact disjoint_left.mp hiB₀.2 ha (hiA₀.2 ha)
    refine ⟨S, A, B, hAB_disj, sdiff_disjoint, sdiff_disjoint, ?_, ?_, hA_card, hB_card⟩
    · intro a haS
      refine disjoint_right.mpr fun i hiB hia => ?_
      have hiB₀ := mem_filter.mp (mem_sdiff.mp hiB).1
      exact disjoint_left.mp hiB₀.2 (mem_filter.mpr ⟨mem_univ a, hia⟩) haS
    · intro a haS
      refine disjoint_right.mpr fun i hiA hia => ?_
      have hiA₀ := mem_filter.mp (mem_sdiff.mp hiA).1
      exact haS (hiA₀.2 (mem_filter.mpr ⟨mem_univ a, hia⟩))

/-! ### Borodin–Razborov–Smolensky balanced rectangle decomposition -/

namespace NBP

/-- **Borodin–Razborov–Smolensky (1993) balanced rectangle cover theorem**: the accepting set of
any syntactic read-`k`-times nondeterministic branching program `P` on `m ≥ 64 * k ^ 2 * 4 ^ k`
inputs is covered by at most `(P.wireCount + 1) ^ (4 * k ^ 2)` balanced `s`-rectangles with
`s = m / (16 * 4 ^ k)` [Borodin, Razborov and Smolensky, Section 2][BorodinRazborovSmolensky1993],
[Okol'nishnikova][Okolnishnikova1993]. -/
theorem exists_balancedRectangle_cover_of_isReadK
    {m n k : ℕ} {α : Type*} [DecidableEq α] (P : NBP (Fin m) α n)
    (hk : 1 ≤ k) (hread : P.IsReadK k) (hm : 64 * k ^ 2 * 4 ^ k ≤ m) :
    ∃ cover : List (BalancedRectangle m α (m / (16 * 4 ^ k))),
      cover.length ≤ (P.wireCount + 1) ^ (4 * k ^ 2) ∧
      (∀ R ∈ cover, R.toSet ⊆ {x | P.Accepts x}) ∧
      (∀ x, P.Accepts x → ∃ R ∈ cover, x ∈ R.toSet) := by
  classical
  -- Encode a list of length `< 4 * k ^ 2` into `Fin (4 * k ^ 2) → Option (Edge P)`.
  let Code := Fin (4 * k ^ 2) → Option (Edge P)
  let encode : List (Edge P) → Code := fun edges i => edges[i.val]?
  have henc_inj : ∀ edges₁ edges₂ : List (Edge P),
      edges₁.length ≤ 4 * k ^ 2 → edges₂.length ≤ 4 * k ^ 2 →
      encode edges₁ = encode edges₂ → edges₁ = edges₂ := by
    intro l₁ l₂ hl₁ hl₂ hEq
    refine List.ext_getElem? fun i => ?_
    by_cases hi : i < 4 * k ^ 2
    · exact congrFun hEq ⟨i, hi⟩
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  -- A code `c : Code` is valid if it arises from a cut list satisfying the segment bounds.
  let ValidEdges (edges : List (Edge P)) : Prop :=
    edges.length < 4 * k ^ 2 ∧
    (∀ a : Fin (edges.length + 1),
      #(P.reachVars (segStart P.sourceNode edges a) (segEnd P.targetNode edges a)) ≤
        m / (4 * k)) ∧
    (∀ i : Fin m,
      #{a : Fin (edges.length + 1) |
        i ∈ P.reachVars (segStart P.sourceNode edges a) (segEnd P.targetNode edges a)} ≤ k)
  let ValidCode (c : Code) : Prop := ∃ edges : List (Edge P), ValidEdges edges ∧ encode edges = c
  -- Build one balanced rectangle for every valid cut list `edges`.
  have hrect_of_valid : ∀ edges : List (Edge P), ValidEdges edges →
      ∃ R : BalancedRectangle m α (m / (16 * 4 ^ k)),
        R.toSet ⊆ {x | P.Accepts x} ∧
        ∀ x : Fin m → α,
          (∀ e ∈ edges, e.on x = true) →
          (∀ a : Fin (edges.length + 1),
            ∃ σ : Walk P (segStart P.sourceNode edges a) (segEnd P.targetNode edges a),
              σ.Active x) →
          x ∈ R.toSet := by
    intro edges ⟨hlen, hcard, hfreq⟩
    let U : Fin (edges.length + 1) → Finset (Fin m) :=
      fun a => P.reachVars (segStart P.sourceNode edges a) (segEnd P.targetNode edges a)
    let W : Finset (Fin m) :=
      (edges.filterMap fun e => e.label.map Prod.fst).toFinset
    have hW_card : #W ≤ 4 * k ^ 2 := by
      calc #W ≤ (edges.filterMap fun e => e.label.map Prod.fst).length := List.toFinset_card_le _
        _ ≤ edges.length := List.length_filterMap_le _ _
        _ ≤ 4 * k ^ 2 := le_of_lt hlen
    obtain ⟨S, A, B, hAB, hAW, hBW, hS_B, hSc_A, hA, hB⟩ :=
      exists_balanced_disjoint_sets_of_bounded_freq hk hm U hcard hfreq W hW_card
    have hmemW : ∀ e ∈ edges, ∀ i a, e.label = some (i, a) → i ∈ W := by
      intro e he i a hla
      rw [List.mem_toFinset, List.mem_filterMap]
      exact ⟨e, he, by simp [hla]⟩
    have hedge_indep : ∀ e ∈ edges, ∀ x y : Fin m → α,
        (∀ i ∉ B, x i = y i) → (e.on x = true ↔ e.on y = true) := by
      intro e he x y hxy
      change e.wire.on x = true ↔ e.wire.on y = true
      cases hl : e.wire.label with
      | none => simp [Wire.on, hl]
      | some p =>
        have hpW : p.1 ∈ W := hmemW e he p.1 p.2 hl
        have hpB : p.1 ∉ B := disjoint_right.mp hBW hpW
        simp [Wire.on, hl, hxy p.1 hpB]
    have hwalk_indep : ∀ (a : Fin (edges.length + 1)) (C : Finset (Fin m)),
        Disjoint (U a) C →
        ∀ (σ : Walk P (segStart P.sourceNode edges a) (segEnd P.targetNode edges a))
          (x y : Fin m → α), (∀ i ∉ C, x i = y i) → (σ.Active x ↔ σ.Active y) := by
      intro a C hdisj σ x y hxy
      rw [σ.active_iff_all_tests x, σ.active_iff_all_tests y]
      have hcongr : ∀ p ∈ σ.tests, decide (x p.1 = p.2) = decide (y p.1 = p.2) := by
        intro p hp
        have hpU : p.1 ∈ U a := (mem_reachVars P).mpr ⟨σ, List.mem_map.mpr ⟨p, hp, rfl⟩⟩
        have hpC : p.1 ∉ C := disjoint_left.mp hdisj hpU
        rw [hxy p.1 hpC]
      simp only [List.all_eq_true]
      exact ⟨fun h p hp => hcongr p hp ▸ h p hp, fun h p hp => (hcongr p hp).symm ▸ h p hp⟩
    let predL : (Fin m → α) → Prop := fun x =>
      (∀ e ∈ edges, e.on x = true) ∧
      (∀ a ∈ S, ∃ σ : Walk P (segStart P.sourceNode edges a) (segEnd P.targetNode edges a),
        σ.Active x)
    let predR : (Fin m → α) → Prop := fun x =>
      ∀ a ∉ S, ∃ σ : Walk P (segStart P.sourceNode edges a) (segEnd P.targetNode edges a),
        σ.Active x
    let R : BalancedRectangle m α (m / (16 * 4 ^ k)) :=
      { left := A
        right := B
        disjoint := hAB
        card_left := hA
        card_right := hB
        predLeft := predL
        predRight := predR
        indepLeft := fun x y hxy => by
          refine and_congr ?_ ?_
          · exact forall₂_congr fun e he => hedge_indep e he x y hxy
          · refine forall₂_congr fun a ha => exists_congr fun σ => ?_
            exact hwalk_indep a B (hS_B a ha) σ x y hxy
        indepRight := fun x y hxy => by
          refine forall₂_congr fun a ha => exists_congr fun σ => ?_
          exact hwalk_indep a A (hSc_A a ha) σ x y hxy }
    refine ⟨R, ?_, ?_⟩
    · intro x hx
      rcases hx with ⟨⟨hedges, hS⟩, hSc⟩
      refine (accepts_iff_exists_active_walk P x).mpr ?_
      refine exists_active_walk_of_segments P x edges P.sourceNode P.targetNode hedges fun a => ?_
      by_cases ha : a ∈ S
      · exact hS a ha
      · exact hSc a ha
    · intro x hedges hsegs
      exact ⟨⟨hedges, fun a _ => hsegs a⟩, fun a _ => hsegs a⟩
  -- Enumerate all valid codes in `Finset.univ.filter ValidCode` and attach one rectangle each.
  let validCodes : Finset Code := Finset.univ.filter ValidCode
  let rectOfCode : (c : Code) → ValidCode c → BalancedRectangle m α (m / (16 * 4 ^ k)) :=
    fun c hc => (hrect_of_valid hc.choose hc.choose_spec.1).choose
  let cover : List (BalancedRectangle m α (m / (16 * 4 ^ k))) :=
    validCodes.attach.toList.map fun c => rectOfCode c.val (mem_filter.mp c.property).2
  refine ⟨cover, ?_, ?_, ?_⟩
  · calc cover.length = validCodes.attach.toList.length := List.length_map _
      _ = validCodes.card := by simp
      _ ≤ Fintype.card Code := card_le_univ validCodes
      _ = (P.wireCount + 1) ^ (4 * k ^ 2) := by
          dsimp only [Code]
          rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, card_edge]
  · intro R hR
    rw [List.mem_map] at hR
    obtain ⟨⟨c, hc⟩, _, rfl⟩ := hR
    have hvc : ValidCode c := (mem_filter.mp hc).2
    exact (hrect_of_valid hvc.choose hvc.choose_spec.1).choose_spec.1
  · intro x hx
    obtain ⟨π, hπ⟩ := (accepts_iff_exists_active_walk P x).mp hx
    obtain ⟨edges, hcard, hcross, hwalk, hact⟩ :=
      exists_greedyCut P (m / (4 * k)) π.length π le_rfl
    obtain ⟨hlen, hfreq⟩ := greedyCut_length_and_freq P hk hread edges hcross hwalk
    have hve : ValidEdges edges := ⟨hlen, hcard, hfreq⟩
    let c : Code := encode edges
    have hvc : ValidCode c := ⟨edges, hve, rfl⟩
    have hc_mem : c ∈ validCodes := mem_filter.mpr ⟨mem_univ c, hvc⟩
    have hchoose_eq : hvc.choose = edges :=
      henc_inj hvc.choose edges (le_of_lt hvc.choose_spec.1.1) (le_of_lt hlen) hvc.choose_spec.2
    have hseg_eq : ∀ {l₁ l₂ : List (Edge P)} (hl : l₁ = l₂) (a : Fin (l₁.length + 1)),
        segStart P.sourceNode l₁ a = segStart P.sourceNode l₂ ⟨a.val, hl ▸ a.isLt⟩ ∧
        segEnd P.targetNode l₁ a = segEnd P.targetNode l₂ ⟨a.val, hl ▸ a.isLt⟩ := by
      rintro l _ rfl a; exact ⟨rfl, rfl⟩
    refine ⟨rectOfCode c hvc, ?_, ?_⟩
    · refine List.mem_map.mpr ⟨⟨c, hc_mem⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
    · obtain ⟨hedges, hsegs⟩ := hact x hπ
      refine (hrect_of_valid hvc.choose hvc.choose_spec.1).choose_spec.2 x ?_ ?_
      · rwa [hchoose_eq]
      · intro a
        have ha : a.val < edges.length + 1 := hchoose_eq ▸ a.isLt
        obtain ⟨hstart, hend⟩ := hseg_eq hchoose_eq a
        rw [hstart, hend]
        exact hsegs ⟨a.val, ha⟩

end NBP

/-! ### Explicit Reed–Solomon code lower bound over `ZMod p` -/

/-- Canonical evaluation map `i ↦ (i : ZMod p)` on `Fin m` for Reed–Solomon codes. -/
@[expose]
def reedSolomonPoints (p m : ℕ) (i : Fin m) : ZMod p := i.val

private theorem reedSolomonPoints_injective {p m : ℕ} (hmp : m ≤ p) :
    Function.Injective (reedSolomonPoints p m) := fun i j hij => by
  have hi : i.val < p := lt_of_lt_of_le i.isLt hmp
  have hj : j.val < p := lt_of_lt_of_le j.isLt hmp
  have := congrArg ZMod.val hij
  rw [reedSolomonPoints, reedSolomonPoints, ZMod.val_natCast_of_lt hi,
    ZMod.val_natCast_of_lt hj] at this
  exact Fin.ext this

/-- The *Reed–Solomon code* of length `m` and dimension `K` over `ZMod p`: carrier set of
canonical `Cslib.Code.reedSolomon (reedSolomonPoints p m) K`, consisting of evaluations of all
polynomials of degree `< K` at `0, 1, ..., m - 1`. -/
@[expose]
noncomputable def reedSolomonCode (p m K : ℕ) [Fact p.Prime] : Set (Fin m → ZMod p) :=
  (Cslib.Code.reedSolomon (reedSolomonPoints p m) K : Set (Fin m → ZMod p))

theorem mem_reedSolomonCode_iff {p m K : ℕ} [Fact p.Prime] {x : Fin m → ZMod p} :
    x ∈ reedSolomonCode p m K ↔
      ∃ f : Polynomial (ZMod p), f.degree < (K : WithBot ℕ) ∧
        ∀ i : Fin m, x i = f.eval (i.val : ZMod p) := by
  rw [reedSolomonCode, SetLike.mem_coe, Cslib.Code.mem_reedSolomon]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, hf, fun _ => rfl⟩
  · rintro ⟨f, hf, hx⟩
    exact ⟨f, hf, funext fun i => (hx i).symm⟩

/-- The Reed–Solomon code `reedSolomonCode p m K` has exactly `p ^ K` codewords for `K ≤ m ≤ p`,
derived from `Cslib.Code.finrank_reedSolomon`. -/
theorem card_reedSolomonCode {p m K : ℕ} [Fact p.Prime] (hK : K ≤ m) (hmp : m ≤ p) :
    (reedSolomonCode p m K).ncard = p ^ K := by
  classical
  have hfin : Module.finrank (ZMod p) (Cslib.Code.reedSolomon (reedSolomonPoints p m) K) = K :=
    Cslib.Code.finrank_reedSolomon (reedSolomonPoints_injective hmp)
      (by simpa [Fintype.card_fin] using hK)
  rw [reedSolomonCode, Set.ncard_eq_toFinset_card', Set.toFinset_card]
  change Fintype.card (Cslib.Code.reedSolomon (reedSolomonPoints p m) K) = p ^ K
  rw [Module.card_eq_pow_finrank (K := ZMod p), hfin, ZMod.card]

/-- Every balanced `s`-rectangle contained in `reedSolomonCode p m (m - s)` has cardinality at
most `p ^ (m - 2 * s)`, derived via `Cslib.Code.le_hammingNorm_of_mem_reedSolomon`. -/
theorem BalancedRectangle.card_le_of_subset_reedSolomonCode
    {p m s : ℕ} [Fact p.Prime] (R : BalancedRectangle m (ZMod p) s)
    (h2s : 2 * s ≤ m) (hmp : m ≤ p)
    (hsub : R.toSet ⊆ reedSolomonCode p m (m - s)) :
    R.toSet.ncard ≤ p ^ (m - 2 * s) := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  obtain ⟨A', hA'sub, hA'card⟩ := exists_subset_card_eq R.card_left
  obtain ⟨B', hB'sub, hB'card⟩ := exists_subset_card_eq R.card_right
  have hAB' : Disjoint A' B' := Disjoint.mono hA'sub hB'sub R.disjoint
  let C' : Finset (Fin m) := (A' ∪ B')ᶜ
  have hC'card : #C' = m - 2 * s := by
    have h1 := card_compl_add_card (A' ∪ B')
    change #C' + #(A' ∪ B') = Fintype.card (Fin m) at h1
    rw [card_union_of_disjoint hAB', hA'card, hB'card, Fintype.card_fin] at h1
    omega
  have hinj_pts := reedSolomonPoints_injective hmp
  let proj : (Fin m → ZMod p) → (C' → ZMod p) := fun x i => x i.val
  have hinj : Set.InjOn proj ↑R.toSet.toFinset := by
    intro x hx y hy hEq
    have hxR : x ∈ R.toSet := Set.mem_toFinset.mp (Finset.mem_coe.mp hx)
    have hyR : y ∈ R.toSet := Set.mem_toFinset.mp (Finset.mem_coe.mp hy)
    let h : Fin m → ZMod p := fun i => if i ∈ B' then y i else x i
    have hhL : R.predLeft h := (R.indepLeft x h fun i hi => by
      have hiB' : i ∉ B' := fun h' => hi (hB'sub h')
      simp [h, hiB']).mp hxR.1
    have hhR : R.predRight h := (R.indepRight y h fun i hi => by
      have hiA' : i ∉ A' := fun h' => hi (hA'sub h')
      by_cases hiB' : i ∈ B'
      · simp [h, hiB']
      · have hiC' : i ∈ C' := mem_compl.mpr (by simp [hiA', hiB'])
        simpa [h, hiB'] using (congrFun hEq ⟨i, hiC'⟩).symm).mp hyR.2
    have hhRS : h ∈ Cslib.Code.reedSolomon (reedSolomonPoints p m) (m - s) := hsub ⟨hhL, hhR⟩
    have hxRS : x ∈ Cslib.Code.reedSolomon (reedSolomonPoints p m) (m - s) := hsub hxR
    have hyRS : y ∈ Cslib.Code.reedSolomon (reedSolomonPoints p m) (m - s) := hsub hyR
    have hhx : h = x := by
      by_contra hne
      have hdist := Cslib.Code.le_hammingNorm_of_mem_reedSolomon hinj_pts
        (Submodule.sub_mem _ hhRS hxRS) (sub_ne_zero.mpr hne)
      rw [Fintype.card_fin] at hdist
      have hle : hammingNorm (h - x) ≤ #B' := by
        refine (card_le_card fun i hi => ?_)
        rw [mem_filter] at hi
        by_contra hiB'
        exact hi.2 (by simp [Pi.sub_apply, h, hiB'])
      rw [hB'card] at hle
      omega
    have hhy : h = y := by
      by_contra hne
      have hdist := Cslib.Code.le_hammingNorm_of_mem_reedSolomon hinj_pts
        (Submodule.sub_mem _ hhRS hyRS) (sub_ne_zero.mpr hne)
      rw [Fintype.card_fin] at hdist
      have hle : hammingNorm (h - y) ≤ #A' := by
        refine (card_le_card fun i hi => ?_)
        rw [mem_filter] at hi
        by_contra hiA'
        apply hi.2
        by_cases hiB' : i ∈ B'
        · simp [Pi.sub_apply, h, hiB']
        · have hiC' : i ∈ C' := mem_compl.mpr (by simp [hiA', hiB'])
          have hxy : x i = y i := congrFun hEq ⟨i, hiC'⟩
          simp [Pi.sub_apply, h, hiB', hxy]
      rw [hA'card] at hle
      omega
    exact hhx.symm.trans hhy
  calc #R.toSet.toFinset
      = #(R.toSet.toFinset.image proj) := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (C' → ZMod p) := card_le_univ _
    _ = p ^ (m - 2 * s) := by
        rw [Fintype.card_fun, Fintype.card_coe, hC'card, ZMod.card]

/-- Helper: cardinality of a finite set covered by a list of sets of bounded size. -/
private theorem ncard_le_length_mul_of_cover {α β : Type*} [Finite α]
    (S : Set α) (cover : List β) (mem : β → Set α) (M : ℕ)
    (hcover : ∀ x ∈ S, ∃ R ∈ cover, x ∈ mem R)
    (hcard : ∀ R ∈ cover, (mem R).ncard ≤ M) :
    S.ncard ≤ cover.length * M := by
  classical
  have := Fintype.ofFinite α
  induction cover generalizing S with
  | nil =>
    have hemp : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx => by
      obtain ⟨_, hmem, _⟩ := hcover x hx
      exact List.not_mem_nil hmem
    simp [hemp]
  | cons R rest ih =>
    let S' : Set α := {x ∈ S | ∃ R' ∈ rest, x ∈ mem R'}
    have hsplit : S.toFinset ⊆ (mem R).toFinset ∪ S'.toFinset := by
      intro x hx
      have hxS : x ∈ S := Set.mem_toFinset.mp hx
      obtain ⟨R', hR', hxR'⟩ := hcover x hxS
      rcases List.mem_cons.mp hR' with rfl | hR'rest
      · exact mem_union_left _ (Set.mem_toFinset.mpr hxR')
      · exact mem_union_right _ (Set.mem_toFinset.mpr ⟨hxS, R', hR'rest, hxR'⟩)
    have hrest : S'.ncard ≤ rest.length * M :=
      ih S' (fun _ hx => hx.2) (fun R' hR' => hcard R' (List.mem_cons_of_mem R hR'))
    rw [Set.ncard_eq_toFinset_card'] at hrest ⊢
    have hRcard : #(mem R).toFinset ≤ M := by
      simpa [Set.ncard_eq_toFinset_card'] using hcard R (List.mem_cons_self ..)
    calc #S.toFinset
        ≤ #(mem R).toFinset + #S'.toFinset := (card_le_card hsplit).trans (card_union_le _ _)
      _ ≤ M + rest.length * M := Nat.add_le_add hRcard hrest
      _ = (R :: rest).length * M := by simp [Nat.succ_mul, Nat.add_comm]

/-- **Unconditional read-`k` NBP lower bound for Reed–Solomon codes**
[Borodin, Razborov and Smolensky][BorodinRazborovSmolensky1993]: every syntactic read-`k`-times
nondeterministic branching program over `ZMod p` (`p` prime, `m ≤ p`, `m ≥ 64 * k ^ 2 * 4 ^ k`)
recognizing `reedSolomonCode p m (m - m / (16 * 4 ^ k))` satisfies
`p ^ (m / (16 * 4 ^ k)) ≤ (P.wireCount + 1) ^ (4 * k ^ 2)`. -/
theorem reedSolomonCode_readK_nbp_lower_bound
    {p m n k : ℕ} [Fact p.Prime] (P : NBP (Fin m) (ZMod p) n)
    (hk : 1 ≤ k) (hread : P.IsReadK k)
    (hm : 64 * k ^ 2 * 4 ^ k ≤ m) (hmp : m ≤ p)
    (hcomp : ∀ x, P.Accepts x ↔ x ∈ reedSolomonCode p m (m - m / (16 * 4 ^ k))) :
    p ^ (m / (16 * 4 ^ k)) ≤ (P.wireCount + 1) ^ (4 * k ^ 2) := by
  set s := m / (16 * 4 ^ k)
  have h4k : 4 ≤ 4 ^ k := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 4) hk
    simpa using this
  have h2s : 2 * s ≤ m := by
    have hle : 16 * 4 ^ k * s ≤ m := Nat.mul_div_le m (16 * 4 ^ k)
    nlinarith
  obtain ⟨cover, hlen, hsub, hcov⟩ := P.exists_balancedRectangle_cover_of_isReadK hk hread hm
  have hset_eq : ({x : Fin m → ZMod p | P.Accepts x} : Set _) = reedSolomonCode p m (m - s) := by
    ext x; exact hcomp x
  have hbound : (reedSolomonCode p m (m - s)).ncard ≤ cover.length * p ^ (m - 2 * s) := by
    rw [← hset_eq]
    exact ncard_le_length_mul_of_cover {x | P.Accepts x} cover BalancedRectangle.toSet
      (p ^ (m - 2 * s)) hcov fun R hR => R.card_le_of_subset_reedSolomonCode h2s hmp
        fun x hx => (hcomp x).mp (hsub R hR hx)
  rw [card_reedSolomonCode (Nat.sub_le m s) hmp] at hbound
  have hsplit : m - s = (m - 2 * s) + s := by omega
  have hpos : 0 < p ^ (m - 2 * s) := pow_pos (Fact.out : p.Prime).pos _
  have hmul : p ^ s * p ^ (m - 2 * s) ≤ (P.wireCount + 1) ^ (4 * k ^ 2) * p ^ (m - 2 * s) := by
    calc p ^ s * p ^ (m - 2 * s) = p ^ (m - s) := by rw [hsplit, pow_add, mul_comm]
      _ ≤ cover.length * p ^ (m - 2 * s) := hbound
      _ ≤ (P.wireCount + 1) ^ (4 * k ^ 2) * p ^ (m - 2 * s) := Nat.mul_le_mul_right _ hlen
  exact Nat.le_of_mul_le_mul_right hmul hpos

/-- **Unconditional read-`k` deterministic branching program lower bound for Reed–Solomon codes**:
every syntactic read-`k`-times deterministic `BranchingProgram` recognizing
`reedSolomonCode p m (m - m / (16 * 4 ^ k))` satisfies
`p ^ (m / (16 * 4 ^ k)) ≤ ((p + 1) * P.size + 2) ^ (4 * k ^ 2)`. -/
theorem reedSolomonCode_readK_bp_lower_bound
    {p m k : ℕ} [Fact p.Prime] (P : BranchingProgram (Fin m) (ZMod p))
    (hk : 1 ≤ k) (hread : P.IsReadK k)
    (hm : 64 * k ^ 2 * 4 ^ k ≤ m) (hmp : m ≤ p)
    (hcomp : ∀ x, P.eval x = true ↔ x ∈ reedSolomonCode p m (m - m / (16 * 4 ^ k))) :
    p ^ (m / (16 * 4 ^ k)) ≤ ((p + 1) * P.size + 2) ^ (4 * k ^ 2) := by
  have hlb := reedSolomonCode_readK_nbp_lower_bound P.toNBP hk hread.toNBP hm hmp
    fun x => (P.accepts_toNBP_iff x).trans (hcomp x)
  have hwc : P.toNBP.wireCount + 1 ≤ (p + 1) * P.size + 2 := by
    have := P.wireCount_toNBP_le_card_add_one
    rw [ZMod.card] at this
    omega
  exact hlb.trans (Nat.pow_le_pow_left hwc _)

/-! ### Explicit Boolean quadratic forms and Lindsey's lemma -/

/-- Any quadratic form `BitString.quadForm Q` over `𝔽₂` with nonzero polar matrix `Q + Qᵀ ≠ 0`
accepts at least a quarter of all Boolean inputs: `2 ^ m ≤ 4 * #{x | quadForm Q x = true}`. -/
theorem card_quadForm_true_ge {m : ℕ} (Q : Matrix (Fin m) (Fin m) (ZMod 2))
    (hQ : Q + Qᵀ ≠ 0) :
    2 ^ m ≤ 4 * #{x : Fin m → Bool | BitString.quadForm Q x = true} := by
  classical
  have hex : ∃ i j : Fin m, (Q + Qᵀ) i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hQ (Matrix.ext fun i j => h i j)
  obtain ⟨i, j, hij_nz⟩ := hex
  have hij_ne : i ≠ j := by
    rintro rfl
    apply hij_nz
    simp only [Matrix.add_apply, transpose_apply]
    generalize Q i i = z
    decide +revert
  have hij_one : (Q + Qᵀ) i j = 1 := by
    revert hij_nz
    generalize (Q + Qᵀ) i j = z
    decide +revert
  -- Group inputs by flipping `i`, `j`, or both: among every 4-tuple `{x, x^i, x^j, x^{ij}}`,
  -- the sum of the four quadratic-form values in `ZMod 2` equals `(Q + Qᵀ) i j = 1`, so at least
  -- one of the four is `true`.
  let flip : Fin m → (Fin m → Bool) → (Fin m → Bool) :=
    fun k x t => if t = k then !x k else x t
  have hflip_invol (k : Fin m) : Function.Involutive (flip k) := by
    intro x; funext t; by_cases h : t = k <;> simp [flip, h]
  have hflip_val (k : Fin m) (x : Fin m → Bool) :
      (fun t => bitVal (ZMod 2) (flip k x t)) =
        (fun t => bitVal (ZMod 2) (x t)) + Pi.single k (1 : ZMod 2) := by
    funext t
    by_cases h : t = k
    · subst h
      simp only [flip, ↓reduceIte, Pi.add_apply, Pi.single_eq_same]
      cases x t <;> decide
    · simp [flip, h]
  have hquad_add (v w : Fin m → ZMod 2) :
      (v + w) ⬝ᵥ Q *ᵥ (v + w) = v ⬝ᵥ Q *ᵥ v + w ⬝ᵥ Q *ᵥ w + v ⬝ᵥ (Q + Qᵀ) *ᵥ w := by
    simp only [mulVec_add, dotProduct_add, add_dotProduct]
    have hcomm : w ⬝ᵥ Q *ᵥ v = v ⬝ᵥ Qᵀ *ᵥ w := by
      simp only [dotProduct, mulVec, transpose_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hcomm, Matrix.add_mulVec, dotProduct_add]
    ring
  have hfour : ∀ x : Fin m → Bool,
      BitString.quadForm Q x = true ∨
      BitString.quadForm Q (flip i x) = true ∨
      BitString.quadForm Q (flip j x) = true ∨
      BitString.quadForm Q (flip i (flip j x)) = true := by
    intro x
    set v : Fin m → ZMod 2 := fun t => bitVal (ZMod 2) (x t)
    set ei : Fin m → ZMod 2 := Pi.single i (1 : ZMod 2)
    set ej : Fin m → ZMod 2 := Pi.single j (1 : ZMod 2)
    have hsum :
        v ⬝ᵥ Q *ᵥ v + (v + ei) ⬝ᵥ Q *ᵥ (v + ei) + (v + ej) ⬝ᵥ Q *ᵥ (v + ej) +
          (v + ei + ej) ⬝ᵥ Q *ᵥ (v + ei + ej) = 1 := by
      have h1 := hquad_add v ei
      have h2 := hquad_add v ej
      have h3 := hquad_add (v + ei) ej
      have h4 : (v + ei) ⬝ᵥ (Q + Qᵀ) *ᵥ ej =
          v ⬝ᵥ (Q + Qᵀ) *ᵥ ej + ei ⬝ᵥ (Q + Qᵀ) *ᵥ ej := add_dotProduct _ _ _
      have heiej : ei ⬝ᵥ (Q + Qᵀ) *ᵥ ej = 1 := by
        simp only [ei, ej, dotProduct, mulVec]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp [hij_one]
          · intro b _ hbj; simp [Pi.single_eq_of_ne hbj]
          · intro h; exact (h (mem_univ j)).elim
        · intro a _ hai; simp [Pi.single_eq_of_ne hai]
        · intro h; exact (h (mem_univ i)).elim
      have htwo (z : ZMod 2) : z + z = 0 := by decide +revert
      rw [h3, h1, h2, h4, heiej]
      have hcancel :
          v ⬝ᵥ Q *ᵥ v + (v ⬝ᵥ Q *ᵥ v + ei ⬝ᵥ Q *ᵥ ei + v ⬝ᵥ (Q + Qᵀ) *ᵥ ei) +
            (v ⬝ᵥ Q *ᵥ v + ej ⬝ᵥ Q *ᵥ ej + v ⬝ᵥ (Q + Qᵀ) *ᵥ ej) +
            (v ⬝ᵥ Q *ᵥ v + ei ⬝ᵥ Q *ᵥ ei + v ⬝ᵥ (Q + Qᵀ) *ᵥ ei + ej ⬝ᵥ Q *ᵥ ej +
              (v ⬝ᵥ (Q + Qᵀ) *ᵥ ej + 1)) =
          ((v ⬝ᵥ Q *ᵥ v + v ⬝ᵥ Q *ᵥ v) + (v ⬝ᵥ Q *ᵥ v + v ⬝ᵥ Q *ᵥ v)) +
            (ei ⬝ᵥ Q *ᵥ ei + ei ⬝ᵥ Q *ᵥ ei) +
            (ej ⬝ᵥ Q *ᵥ ej + ej ⬝ᵥ Q *ᵥ ej) +
            (v ⬝ᵥ (Q + Qᵀ) *ᵥ ei + v ⬝ᵥ (Q + Qᵀ) *ᵥ ei) +
            (v ⬝ᵥ (Q + Qᵀ) *ᵥ ej + v ⬝ᵥ (Q + Qᵀ) *ᵥ ej) + 1 := by ring
      rw [hcancel]
      simp only [htwo, zero_add]
    by_contra hnone
    push Not at hnone
    have h0 (y : Fin m → Bool) (hy : BitString.quadForm Q y ≠ true) :
        (fun t => bitVal (ZMod 2) (y t)) ⬝ᵥ Q *ᵥ (fun t => bitVal (ZMod 2) (y t)) = 0 := by
      have hne1 : (fun t => bitVal (ZMod 2) (y t)) ⬝ᵥ Q *ᵥ (fun t => bitVal (ZMod 2) (y t)) ≠ 1 :=
        fun h1 => hy ((BitString.quadForm_eq_true_iff Q y).mpr h1)
      revert hne1
      generalize (fun t => bitVal (ZMod 2) (y t)) ⬝ᵥ Q *ᵥ (fun t => bitVal (ZMod 2) (y t)) = z
      decide +revert
    have hv0 : v ⬝ᵥ Q *ᵥ v = 0 := h0 x hnone.1
    have hvi0 : (v + ei) ⬝ᵥ Q *ᵥ (v + ei) = 0 := by
      simpa [hflip_val, v, ei] using h0 (flip i x) hnone.2.1
    have hvj0 : (v + ej) ⬝ᵥ Q *ᵥ (v + ej) = 0 := by
      simpa [hflip_val, v, ej] using h0 (flip j x) hnone.2.2.1
    have hvij0 : (v + ei + ej) ⬝ᵥ Q *ᵥ (v + ei + ej) = 0 := by
      have hfl : (fun t => bitVal (ZMod 2) (flip i (flip j x) t)) = v + ei + ej := by
        rw [hflip_val, hflip_val]
        abel
      simpa [hfl] using h0 (flip i (flip j x)) hnone.2.2.2
    rw [hv0, hvi0, hvj0, hvij0] at hsum
    exact absurd hsum (by decide)
  -- Each accepting input covers at most 4 inputs under `{id, flip i, flip j, flip i ∘ flip j}`.
  let T : Finset (Fin m → Bool) := Finset.univ.filter fun x => BitString.quadForm Q x = true
  have huniv : (Finset.univ : Finset (Fin m → Bool)) ⊆
      T ∪ T.image (flip i) ∪ T.image (flip j) ∪ T.image (flip j ∘ flip i) := by
    intro x _
    rcases hfour x with h1 | h2 | h3 | h4
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ x, h1⟩)))
    · refine mem_union_left _ (mem_union_left _ (mem_union_right _ ?_))
      exact mem_image.mpr ⟨flip i x, mem_filter.mpr ⟨mem_univ _, h2⟩, hflip_invol i x⟩
    · refine mem_union_left _ (mem_union_right _ ?_)
      exact mem_image.mpr ⟨flip j x, mem_filter.mpr ⟨mem_univ _, h3⟩, hflip_invol j x⟩
    · refine mem_union_right _ ?_
      refine mem_image.mpr ⟨flip i (flip j x), mem_filter.mpr ⟨mem_univ _, h4⟩, ?_⟩
      change flip j (flip i (flip i (flip j x))) = x
      rw [hflip_invol i, hflip_invol j]
  calc 2 ^ m = #(Finset.univ : Finset (Fin m → Bool)) := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    _ ≤ #(T ∪ T.image (flip i) ∪ T.image (flip j) ∪ T.image (flip j ∘ flip i)) :=
      card_le_card huniv
    _ ≤ #T + #(T.image (flip i)) + #(T.image (flip j)) + #(T.image (flip j ∘ flip i)) := by
      have h1 := card_union_le (T ∪ T.image (flip i) ∪ T.image (flip j))
        (T.image (flip j ∘ flip i))
      have h2 := card_union_le (T ∪ T.image (flip i)) (T.image (flip j))
      have h3 := card_union_le T (T.image (flip i))
      omega
    _ ≤ #T + #T + #T + #T := by
      have hi := card_image_le (s := T) (f := flip i)
      have hj := card_image_le (s := T) (f := flip j)
      have hij := card_image_le (s := T) (f := flip j ∘ flip i)
      omega
    _ = 4 * #T := by ring

/-- Quadratic form decomposition into three disjoint coordinate blocks `A`, `B`, `C = (A ∪ B)ᶜ`:
`v ⬝ᵥ Q *ᵥ v = g(u, z) + h(w, z) + u ⬝ᵥ (Q + Qᵀ)_{A,B} *ᵥ w`. -/
theorem quadForm_split_three {m : ℕ} (Q : Matrix (Fin m) (Fin m) (ZMod 2))
    (A B : Finset (Fin m)) (hAB : Disjoint A B) (v : Fin m → ZMod 2)
    (u : A → ZMod 2) (w : B → ZMod 2) (z : ↥(A ∪ B)ᶜ → ZMod 2)
    (hvA : ∀ i : A, v i.val = u i) (hvB : ∀ j : B, v j.val = w j)
    (hvC : ∀ k : ↥(A ∪ B)ᶜ, v k.val = z k) :
    v ⬝ᵥ Q *ᵥ v =
      ((∑ i : A, ∑ j : A, u i * Q i.val j.val * u j) +
       (∑ i : A, ∑ j : ↥(A ∪ B)ᶜ, u i * (Q + Qᵀ) i.val j.val * z j) +
       (∑ i : ↥(A ∪ B)ᶜ, ∑ j : ↥(A ∪ B)ᶜ, z i * Q i.val j.val * z j)) +
      ((∑ i : B, ∑ j : B, w i * Q i.val j.val * w j) +
       (∑ i : B, ∑ j : ↥(A ∪ B)ᶜ, w i * (Q + Qᵀ) i.val j.val * z j)) +
      u ⬝ᵥ ((Q + Qᵀ).submatrix (Subtype.val : A → Fin m) (Subtype.val : B → Fin m)) *ᵥ w := by
  let C : Finset (Fin m) := (A ∪ B)ᶜ
  have hsplit (f : Fin m → ZMod 2) :
      ∑ i : Fin m, f i = (∑ i : A, f i.val) + (∑ j : B, f j.val) + (∑ k : C, f k.val) := by
    have huniv : (Finset.univ : Finset (Fin m)) = (A ∪ B) ∪ C := (union_compl (A ∪ B)).symm
    have hdisj : Disjoint (A ∪ B) C := disjoint_compl_right
    calc ∑ i : Fin m, f i = ∑ i ∈ (A ∪ B) ∪ C, f i := by rw [← huniv]
      _ = (∑ i ∈ A ∪ B, f i) + ∑ k ∈ C, f k := Finset.sum_union hdisj
      _ = (∑ i ∈ A, f i) + (∑ j ∈ B, f j) + ∑ k ∈ C, f k := by rw [Finset.sum_union hAB]
      _ = (∑ i : A, f i.val) + (∑ j : B, f j.val) + (∑ k : C, f k.val) := by
          simp only [Finset.sum_coe_sort]
  have hswap (S T : Finset (Fin m)) :
      ∑ j : T, ∑ i : S, v j.val * Q j.val i.val * v i.val =
        ∑ i : S, ∑ j : T, v i.val * Qᵀ i.val j.val * v j.val := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [transpose_apply]
    ring
  have hpair (S T : Finset (Fin m)) (fS : S → ZMod 2) (fT : T → ZMod 2)
      (hfS : ∀ i : S, v i.val = fS i) (hfT : ∀ j : T, v j.val = fT j) :
      (∑ i : S, ∑ j : T, v i.val * Q i.val j.val * v j.val) +
        (∑ j : T, ∑ i : S, v j.val * Q j.val i.val * v i.val) =
        ∑ i : S, ∑ j : T, fS i * (Q + Qᵀ) i.val j.val * fT j := by
    rw [hswap S T, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hfS, hfT, Matrix.add_apply]
    ring
  have hdiag (S : Finset (Fin m)) (fS : S → ZMod 2) (hfS : ∀ i : S, v i.val = fS i) :
      ∑ i : S, ∑ j : S, v i.val * Q i.val j.val * v j.val =
        ∑ i : S, ∑ j : S, fS i * Q i.val j.val * fS j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp only [hfS]
  have hbilin :
      u ⬝ᵥ ((Q + Qᵀ).submatrix (Subtype.val : A → Fin m) (Subtype.val : B → Fin m)) *ᵥ w =
        ∑ i : A, ∑ j : B, u i * (Q + Qᵀ) i.val j.val * w j := by
    simp only [dotProduct, mulVec, submatrix_apply, Finset.mul_sum, mul_assoc]
  have h9 :
      v ⬝ᵥ Q *ᵥ v =
        (∑ i : A, ∑ j : A, v i.val * Q i.val j.val * v j.val) +
        (∑ i : A, ∑ j : B, v i.val * Q i.val j.val * v j.val) +
        (∑ i : A, ∑ j : C, v i.val * Q i.val j.val * v j.val) +
        ((∑ i : B, ∑ j : A, v i.val * Q i.val j.val * v j.val) +
         (∑ i : B, ∑ j : B, v i.val * Q i.val j.val * v j.val) +
         (∑ i : B, ∑ j : C, v i.val * Q i.val j.val * v j.val)) +
        ((∑ i : C, ∑ j : A, v i.val * Q i.val j.val * v j.val) +
         (∑ i : C, ∑ j : B, v i.val * Q i.val j.val * v j.val) +
         (∑ i : C, ∑ j : C, v i.val * Q i.val j.val * v j.val)) := by
    calc v ⬝ᵥ Q *ᵥ v = ∑ i : Fin m, ∑ j : Fin m, v i * Q i j * v j := by
          simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
      _ = _ := by simp only [hsplit, Finset.sum_add_distrib]
  rw [h9, hbilin, ← hdiag A u hvA, ← hdiag B w hvB, ← hdiag C z hvC,
    ← hpair A B u w hvA hvB, ← hpair A C u z hvA hvC, ← hpair B C w z hvB hvC]
  ring

/-- **Balanced rectangle bound for quadratic forms via Lindsey's lemma**: if a balanced
`s`-rectangle `R` is contained in `{x | BitString.quadForm Q x = true}`, then
`R.toSet.ncard * 2 ^ ((Q + Qᵀ).blockRank R.left R.right) ≤ 2 ^ m`. -/
theorem BalancedRectangle.card_mul_two_pow_blockRank_le_of_subset_quadForm
    {m s : ℕ} (Q : Matrix (Fin m) (Fin m) (ZMod 2))
    (R : BalancedRectangle m Bool s)
    (hsub : R.toSet ⊆ {x | BitString.quadForm Q x = true}) :
    R.toSet.ncard *
      2 ^ ((Q + Qᵀ).blockRank (↑R.left : Set (Fin m)) (↑R.right : Set (Fin m))) ≤ 2 ^ m := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  set A := R.left
  set B := R.right
  set C : Finset (Fin m) := (A ∪ B)ᶜ
  set M : Matrix A B (ZMod 2) := (Q + Qᵀ).submatrix Subtype.val Subtype.val
  have hrank : M.rank = (Q + Qᵀ).blockRank (↑A : Set (Fin m)) (↑B : Set (Fin m)) :=
    ((Q + Qᵀ).blockRank_eq_rank (↑A : Set (Fin m)) (↑B : Set (Fin m))).symm
  -- Bijection between `Fin m → ZMod 2` and `(A → ZMod 2) × (B → ZMod 2) × (C → ZMod 2)`.
  let glue : (A → ZMod 2) → (B → ZMod 2) → (C → ZMod 2) → (Fin m → ZMod 2) :=
    fun u w z i =>
      if hA : i ∈ A then u ⟨i, hA⟩
      else if hB : i ∈ B then w ⟨i, hB⟩
      else z ⟨i, mem_compl.mpr (by simp [hA, hB])⟩
  have hglueA (u : A → ZMod 2) (w : B → ZMod 2) (z : C → ZMod 2) (i : A) :
      glue u w z i.val = u i := by simp [glue, i.property]
  have hglueB (u : A → ZMod 2) (w : B → ZMod 2) (z : C → ZMod 2) (j : B) :
      glue u w z j.val = w j := by
    have hjA : j.val ∉ A := disjoint_right.mp R.disjoint j.property
    simp [glue, hjA, j.property]
  have hglueC (u : A → ZMod 2) (w : B → ZMod 2) (z : C → ZMod 2) (k : C) :
      glue u w z k.val = z k := by
    have hk := mem_compl.mp k.property
    rw [mem_union, not_or] at hk
    simp [glue, hk.1, hk.2]
  let toBits : (Fin m → ZMod 2) → (Fin m → Bool) := fun v i => bitEquiv (v i)
  have hbitVal_toBits (v : Fin m → ZMod 2) :
      (fun i => bitVal (ZMod 2) (toBits v i)) = v := by
    funext i
    change bitVal (ZMod 2) (bitEquiv (v i)) = v i
    generalize v i = a
    decide +revert
  have htoBits_bitVal (x : Fin m → Bool) :
      toBits (fun i => bitVal (ZMod 2) (x i)) = x := by
    funext i
    change bitEquiv (bitVal (ZMod 2) (x i)) = x i
    cases x i <;> decide
  let splitEquiv : (Fin m → Bool) ≃ (C → ZMod 2) × (A → ZMod 2) × (B → ZMod 2) :=
    { toFun := fun x =>
        (fun k => bitVal (ZMod 2) (x k.val),
         fun i => bitVal (ZMod 2) (x i.val),
         fun j => bitVal (ZMod 2) (x j.val))
      invFun := fun p => toBits (glue p.2.1 p.2.2 p.1)
      left_inv := fun x => by
        funext i
        change bitEquiv (glue (fun a => bitVal (ZMod 2) (x a.val))
          (fun b => bitVal (ZMod 2) (x b.val)) (fun c => bitVal (ZMod 2) (x c.val)) i) = x i
        have hgl : glue (fun a => bitVal (ZMod 2) (x a.val))
            (fun b => bitVal (ZMod 2) (x b.val)) (fun c => bitVal (ZMod 2) (x c.val)) i =
            bitVal (ZMod 2) (x i) := by
          dsimp only [glue]
          split_ifs <;> rfl
        rw [hgl]
        exact congrFun (htoBits_bitVal x) i
      right_inv := fun ⟨z, u, w⟩ => by
        refine Prod.ext (funext fun k => ?_) (Prod.ext (funext fun i => ?_) (funext fun j => ?_))
        · simpa [hglueC] using congrFun (hbitVal_toBits (glue u w z)) k.val
        · simpa [hglueA] using congrFun (hbitVal_toBits (glue u w z)) i.val
        · simpa [hglueB] using congrFun (hbitVal_toBits (glue u w z)) j.val }
  -- For each fixed `z : C → ZMod 2`, the slice is a product `Pz × Qz` bounded by Lindsey's lemma.
  let Pz (z : C → ZMod 2) : Finset (A → ZMod 2) :=
    Finset.univ.filter fun u => R.predLeft (toBits (glue u 0 z))
  let Qz (z : C → ZMod 2) : Finset (B → ZMod 2) :=
    Finset.univ.filter fun w => R.predRight (toBits (glue 0 w z))
  have hmem_slice (z : C → ZMod 2) (u : A → ZMod 2) (w : B → ZMod 2) :
      toBits (glue u w z) ∈ R.toSet ↔ u ∈ Pz z ∧ w ∈ Qz z := by
    simp only [BalancedRectangle.toSet, Set.mem_ofPred_eq, Pz, Qz, mem_filter, mem_univ, true_and]
    refine and_congr ?_ ?_
    · exact R.indepLeft _ _ fun i hiB => by
        dsimp only [toBits, glue]
        by_cases hA : i ∈ A
        · rw [dite_eq_left hA, dite_eq_left hA]
        · rw [dite_eq_right hA, dite_eq_right hA, dite_eq_right hiB, dite_eq_right hiB]
    · exact R.indepRight _ _ fun i hiA => by
        dsimp only [toBits, glue]
        rw [dite_eq_right hiA, dite_eq_right hiA]
  have hcard_R : #R.toSet.toFinset = ∑ z : C → ZMod 2, #(Pz z) * #(Qz z) := by
    have h1 : #R.toSet.toFinset =
        #(Finset.univ.filter fun p : (C → ZMod 2) × (A → ZMod 2) × (B → ZMod 2) =>
          p.2.1 ∈ Pz p.1 ∧ p.2.2 ∈ Qz p.1) := by
      refine card_bij (fun x _ => splitEquiv x) (fun x hx => ?_)
        (fun x₁ _ x₂ _ hEq => splitEquiv.injective hEq) (fun p hp => ?_)
      · have hxR : x ∈ R.toSet := Set.mem_toFinset.mp hx
        have hx' : splitEquiv.symm (splitEquiv x) ∈ R.toSet := by
          rwa [splitEquiv.symm_apply_apply]
        exact mem_filter.mpr ⟨mem_univ _, (hmem_slice _ _ _).mp hx'⟩
      · refine ⟨splitEquiv.symm p, Set.mem_toFinset.mpr ?_, splitEquiv.apply_symm_apply p⟩
        exact (hmem_slice p.1 p.2.1 p.2.2).mpr (mem_filter.mp hp).2
    rw [h1, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Fintype.sum_prod_type]
    have hinner : ∀ u : A → ZMod 2,
        ∑ w : B → ZMod 2, (if u ∈ Pz z ∧ w ∈ Qz z then 1 else 0) =
          if u ∈ Pz z then #(Qz z) else 0 := by
      intro u
      by_cases hu : u ∈ Pz z
      · simp [hu]
      · simp [hu]
    simp_rw [hinner]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  -- Lindsey bound on each slice `z`.
  have hslice_bound (z : C → ZMod 2) :
      #(Pz z) * #(Qz z) * 2 ^ M.rank ≤ 2 ^ #A * 2 ^ #B := by
    let gZ : (A → ZMod 2) → ZMod 2 := fun u =>
      (∑ i : A, ∑ j : A, u i * Q i.val j.val * u j) +
      (∑ i : A, ∑ j : C, u i * (Q + Qᵀ) i.val j.val * z j) +
      (∑ i : C, ∑ j : C, z i * Q i.val j.val * z j)
    let hZ : (B → ZMod 2) → ZMod 2 := fun w =>
      (∑ i : B, ∑ j : B, w i * Q i.val j.val * w j) +
      (∑ i : B, ∑ j : C, w i * (Q + Qᵀ) i.val j.val * z j)
    let gR : (A → ZMod 2) → ℝ := fun u => (-1 : ℝ) ^ (gZ u).val
    let hR : (B → ZMod 2) → ℝ := fun w => (-1 : ℝ) ^ (hZ w).val
    have hg : ∀ u, |gR u| ≤ 1 := fun u => by simp [gR]
    have hh : ∀ w, |hR w| ≤ 1 := fun w => by simp [hR]
    have hlindsey := Matrix.sq_sum_bilinear_mul_two_pow_rank_le M (Pz z) (Qz z) gR hR hg hh
    have hsum_eq :
        ∑ u ∈ Pz z, ∑ w ∈ Qz z, gR u * hR w * (-1 : ℝ) ^ (u ⬝ᵥ M *ᵥ w).val =
          -((#(Pz z) : ℝ) * #(Qz z)) := by
      have hterm : ∀ u ∈ Pz z, ∀ w ∈ Qz z,
          gR u * hR w * (-1 : ℝ) ^ (u ⬝ᵥ M *ᵥ w).val = (-1 : ℝ) := by
        intro u hu w hw
        have hmem : toBits (glue u w z) ∈ R.toSet := (hmem_slice z u w).mpr ⟨hu, hw⟩
        have hq : BitString.quadForm Q (toBits (glue u w z)) = true := hsub hmem
        have hval1 : glue u w z ⬝ᵥ Q *ᵥ glue u w z = 1 := by
          have := (BitString.quadForm_eq_true_iff Q (toBits (glue u w z))).mp hq
          rwa [hbitVal_toBits] at this
        have hsplit := quadForm_split_three Q A B R.disjoint (glue u w z) u w z
          (hglueA u w z) (hglueB u w z) (hglueC u w z)
        have hsum1 : gZ u + hZ w + u ⬝ᵥ M *ᵥ w = 1 := hsplit.symm.trans hval1
        calc gR u * hR w * (-1 : ℝ) ^ (u ⬝ᵥ M *ᵥ w).val
            = (-1 : ℝ) ^ (gZ u + hZ w).val * (-1 : ℝ) ^ (u ⬝ᵥ M *ᵥ w).val := by
              rw [ZMod.neg_one_pow_val_add]
          _ = (-1 : ℝ) ^ (gZ u + hZ w + u ⬝ᵥ M *ᵥ w).val := (ZMod.neg_one_pow_val_add _ _).symm
          _ = (-1 : ℝ) ^ (1 : ZMod 2).val := by rw [hsum1]
          _ = -1 := by rw [show (1 : ZMod 2).val = 1 from rfl]; simp
      calc ∑ u ∈ Pz z, ∑ w ∈ Qz z, gR u * hR w * (-1 : ℝ) ^ (u ⬝ᵥ M *ᵥ w).val
          = ∑ u ∈ Pz z, ∑ _w ∈ Qz z, (-1 : ℝ) :=
            Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun w hw => hterm u hu w hw
        _ = -((#(Pz z) : ℝ) * #(Qz z)) := by simp [Finset.sum_const, nsmul_eq_mul]
    rw [hsum_eq, neg_sq] at hlindsey
    simp only [Fintype.card_coe] at hlindsey
    rcases Nat.eq_zero_or_pos (#(Pz z) * #(Qz z)) with h0 | hpos
    · simp [h0]
    · have hposR : (0 : ℝ) < (#(Pz z) : ℝ) * #(Qz z) := by exact_mod_cast hpos
      have hreal : ((#(Pz z) : ℝ) * #(Qz z)) * 2 ^ M.rank ≤ 2 ^ #A * 2 ^ #B := by
        refine le_of_mul_le_mul_left ?_ hposR
        calc ((#(Pz z) : ℝ) * #(Qz z)) * (((#(Pz z) : ℝ) * #(Qz z)) * 2 ^ M.rank)
            = ((#(Pz z) : ℝ) * #(Qz z)) ^ 2 * 2 ^ M.rank := by ring
          _ ≤ #(Pz z) * #(Qz z) * 2 ^ #A * 2 ^ #B := hlindsey
          _ = ((#(Pz z) : ℝ) * #(Qz z)) * (2 ^ #A * 2 ^ #B) := by ring
      exact_mod_cast hreal
  -- Sum over all `2 ^ #C` assignments `z : C → ZMod 2`.
  have hcards : #C + #A + #B = m := by
    have h1 := card_compl_add_card (A ∪ B)
    have h2 : #(A ∪ B) = #A + #B := card_union_of_disjoint R.disjoint
    change #C + #(A ∪ B) = Fintype.card (Fin m) at h1
    rw [h2, Fintype.card_fin] at h1
    omega
  rw [← hrank, hcard_R, Finset.sum_mul]
  calc ∑ z : C → ZMod 2, #(Pz z) * #(Qz z) * 2 ^ M.rank
      ≤ ∑ _z : C → ZMod 2, (2 ^ #A * 2 ^ #B) :=
        Finset.sum_le_sum fun z _ => hslice_bound z
    _ = Fintype.card (C → ZMod 2) * (2 ^ #A * 2 ^ #B) := by simp
    _ = 2 ^ #C * (2 ^ #A * 2 ^ #B) := by simp [ZMod.card]
    _ = 2 ^ (#C + #A + #B) := by rw [pow_add, pow_add, mul_assoc]
    _ = 2 ^ m := by rw [hcards]

/-- **General Boolean quadratic-form read-`k` NBP lower bound**
[Borodin, Razborov and Smolensky][BorodinRazborovSmolensky1993]: if the polar matrix `Q + Qᵀ`
over `𝔽₂` has `blockRank ≥ r ≥ 1` across every disjoint pair of coordinate sets of size at least
`m / (16 * 4 ^ k)`, then every syntactic read-`k`-times Boolean `NBP` computing
`BitString.quadForm Q` satisfies `2 ^ r ≤ 4 * (P.wireCount + 1) ^ (4 * k ^ 2)`. -/
theorem quadForm_readK_nbp_lower_bound
    {m n k r : ℕ} (Q : Matrix (Fin m) (Fin m) (ZMod 2))
    (P : NBP (Fin m) Bool n)
    (hk : 1 ≤ k) (hread : P.IsReadK k) (hm : 64 * k ^ 2 * 4 ^ k ≤ m)
    (hr_pos : 1 ≤ r)
    (hrank : ∀ A B : Finset (Fin m), Disjoint A B →
      m / (16 * 4 ^ k) ≤ A.card → m / (16 * 4 ^ k) ≤ B.card →
      r ≤ (Q + Qᵀ).blockRank (↑A : Set (Fin m)) (↑B : Set (Fin m)))
    (hcomp : ∀ x, P.Accepts x ↔ BitString.quadForm Q x = true) :
    2 ^ r ≤ 4 * (P.wireCount + 1) ^ (4 * k ^ 2) := by
  classical
  set s := m / (16 * 4 ^ k)
  -- `Q + Qᵀ ≠ 0` follows immediately from `hr_pos` and `hrank` on any two disjoint `s`-sets.
  have h4k : 4 ≤ 4 ^ k := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 4) hk
    simpa using this
  have h2s : 2 * s ≤ m := by
    have hle : 16 * 4 ^ k * s ≤ m := Nat.mul_div_le m (16 * 4 ^ k)
    nlinarith
  have hQ_nz : Q + Qᵀ ≠ 0 := by
    intro h0
    obtain ⟨A, _, hAcard⟩ := exists_subset_card_eq (s := (Finset.univ : Finset (Fin m)))
      (by rw [Finset.card_univ, Fintype.card_fin]; omega : s ≤ #(Finset.univ : Finset (Fin m)))
    have hAc_ge : s ≤ #Aᶜ := by
      have := card_compl_add_card A
      rw [hAcard, Fintype.card_fin] at this
      omega
    obtain ⟨B, hBsub, hBcard⟩ := exists_subset_card_eq hAc_ge
    have hAB : Disjoint A B := disjoint_of_subset_right hBsub disjoint_compl_right
    have hr0 := hrank A B hAB (le_of_eq hAcard.symm) (le_of_eq hBcard.symm)
    rw [h0, Matrix.blockRank_eq_rank] at hr0
    have hsub0 : (0 : Matrix (Fin m) (Fin m) (ZMod 2)).submatrix
        (Subtype.val : (↑A : Set (Fin m)) → Fin m)
        (Subtype.val : (↑B : Set (Fin m)) → Fin m) = 0 := rfl
    rw [hsub0, Matrix.rank_zero] at hr0
    omega
  obtain ⟨cover, hlen, hsub, hcov⟩ := P.exists_balancedRectangle_cover_of_isReadK hk hread hm
  have hT_ge : 2 ^ m ≤ 4 * ({x : Fin m → Bool | P.Accepts x} : Set _).ncard := by
    rw [Set.ncard_eq_toFinset_card']
    have hEq : ({x : Fin m → Bool | P.Accepts x} : Set _).toFinset =
        Finset.univ.filter fun x : Fin m → Bool => BitString.quadForm Q x = true := by
      ext x; simp [hcomp x]
    rw [hEq]
    exact card_quadForm_true_ge Q hQ_nz
  -- Sum the Lindsey rectangle bound across all rectangles in `cover`.
  have hrect_le : ∀ R ∈ cover, R.toSet.ncard * 2 ^ r ≤ 2 ^ m := by
    intro R hR
    have hrR : r ≤ (Q + Qᵀ).blockRank (↑R.left : Set (Fin m)) (↑R.right : Set (Fin m)) :=
      hrank R.left R.right R.disjoint R.card_left R.card_right
    have hL := R.card_mul_two_pow_blockRank_le_of_subset_quadForm Q
      fun x hx => (hcomp x).mp (hsub R hR hx)
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hrR)).trans hL
  have hcov_mul :
      ({x : Fin m → Bool | P.Accepts x} : Set _).ncard * 2 ^ r ≤ cover.length * 2 ^ m := by
    have haux : ∀ (L : List (BalancedRectangle m Bool s)) (S : Set (Fin m → Bool)),
        (∀ x ∈ S, ∃ R' ∈ L, x ∈ R'.toSet) →
        (∀ R' ∈ L, R'.toSet.ncard * 2 ^ r ≤ 2 ^ m) →
        S.ncard * 2 ^ r ≤ L.length * 2 ^ m := by
      intro L
      induction L with
      | nil =>
        intro S hS _
        have hemp : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx => by
          obtain ⟨_, hm', _⟩ := hS x hx; exact List.not_mem_nil hm'
        simp [hemp]
      | cons R₀ L₀ ihL =>
        intro S hS hL₀
        let S₀ : Set (Fin m → Bool) := {x ∈ S | ∃ R' ∈ L₀, x ∈ R'.toSet}
        have hSsub : S.toFinset ⊆ R₀.toSet.toFinset ∪ S₀.toFinset := by
          intro x hx
          have hxS : x ∈ S := Set.mem_toFinset.mp hx
          obtain ⟨R', hR', hxR'⟩ := hS x hxS
          rcases List.mem_cons.mp hR' with rfl | hR'L
          · exact mem_union_left _ (Set.mem_toFinset.mpr hxR')
          · exact mem_union_right _ (Set.mem_toFinset.mpr ⟨hxS, R', hR'L, hxR'⟩)
        have h1 : S.ncard ≤ R₀.toSet.ncard + S₀.ncard := by
          rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
          exact (card_le_card hSsub).trans (card_union_le _ _)
        have h2 := ihL S₀ (fun _ hx => hx.2) (fun R' hR' => hL₀ R' (List.mem_cons_of_mem R₀ hR'))
        have h3 := hL₀ R₀ (List.mem_cons_self ..)
        have hmul := Nat.mul_le_mul_right (2 ^ r) h1
        rw [Nat.add_mul] at hmul
        simp only [List.length_cons, Nat.succ_mul]
        omega
    exact haux cover {x | P.Accepts x} hcov hrect_le
  have hmul : 2 ^ r * 2 ^ m ≤ 4 * (P.wireCount + 1) ^ (4 * k ^ 2) * 2 ^ m := by
    calc 2 ^ r * 2 ^ m = 2 ^ m * 2 ^ r := mul_comm _ _
      _ ≤ (4 * ({x : Fin m → Bool | P.Accepts x} : Set _).ncard) * 2 ^ r :=
          Nat.mul_le_mul_right _ hT_ge
      _ = 4 * (({x : Fin m → Bool | P.Accepts x} : Set _).ncard * 2 ^ r) := by ring
      _ ≤ 4 * (cover.length * 2 ^ m) := Nat.mul_le_mul_left _ hcov_mul
      _ ≤ 4 * ((P.wireCount + 1) ^ (4 * k ^ 2) * 2 ^ m) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hlen)
      _ = 4 * (P.wireCount + 1) ^ (4 * k ^ 2) * 2 ^ m := by ring
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

/-- **General Boolean quadratic-form read-`k` deterministic branching program lower bound**:
under the same block-rank hypothesis on `Q + Qᵀ`, every syntactic read-`k`-times deterministic
Boolean `BranchingProgram` computing `BitString.quadForm Q` satisfies
`2 ^ r ≤ 4 * (3 * P.size + 2) ^ (4 * k ^ 2)`. -/
theorem quadForm_readK_bp_lower_bound
    {m k r : ℕ} (Q : Matrix (Fin m) (Fin m) (ZMod 2))
    (P : BranchingProgram (Fin m) Bool)
    (hk : 1 ≤ k) (hread : P.IsReadK k) (hm : 64 * k ^ 2 * 4 ^ k ≤ m)
    (hr_pos : 1 ≤ r)
    (hrank : ∀ A B : Finset (Fin m), Disjoint A B →
      m / (16 * 4 ^ k) ≤ A.card → m / (16 * 4 ^ k) ≤ B.card →
      r ≤ (Q + Qᵀ).blockRank (↑A : Set (Fin m)) (↑B : Set (Fin m)))
    (hcomp : ∀ x, P.eval x = BitString.quadForm Q x) :
    2 ^ r ≤ 4 * (3 * P.size + 2) ^ (4 * k ^ 2) := by
  have hlb := quadForm_readK_nbp_lower_bound Q P.toNBP hk hread.toNBP hm hr_pos hrank
    fun x => by rw [P.accepts_toNBP_iff, hcomp x]
  have hwc : P.toNBP.wireCount + 1 ≤ 3 * P.size + 2 := by
    have := P.wireCount_toNBP_le_card_add_one
    simp only [Fintype.card_bool] at this
    omega
  exact hlb.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hwc _))

/-! ### Explicit computable Boolean function family via powered arithmetic expanders -/

/-- The strictly upper-triangular half of the adjacency matrix of a simple graph on `Fin m` over
`𝔽₂ = ZMod 2`. Its polar matrix `M + Mᵀ` equals the full adjacency matrix `H.adjMatrix (ZMod 2)`.
-/
@[expose]
def upperHalfAdjMatrix {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] :
    Matrix (Fin m) (Fin m) (ZMod 2) :=
  Matrix.of fun i j => if i < j ∧ H.Adj i j then 1 else 0

/-- The polar matrix `upperHalfAdjMatrix H + (upperHalfAdjMatrix H)ᵀ` is the full `𝔽₂`-adjacency
matrix of `H`. -/
theorem upperHalfAdjMatrix_add_transpose {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] :
    upperHalfAdjMatrix H + (upperHalfAdjMatrix H)ᵀ = H.adjMatrix (ZMod 2) := by
  ext i j
  simp only [Matrix.add_apply, transpose_apply, upperHalfAdjMatrix, Matrix.of_apply,
    SimpleGraph.adjMatrix_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hnot : ¬ j < i := not_lt.mpr (le_of_lt hij)
    by_cases hadj : H.Adj i j <;> simp [hij, hnot, hadj]
  · simp
  · have hnot : ¬ i < j := not_lt.mpr (le_of_lt hji)
    by_cases hadj : H.Adj i j
    · simp [hnot, hji, hadj, H.symm.symm i j hadj]
    · have hadj' : ¬ H.Adj j i := fun h => hadj (H.symm.symm j i h)
      simp [hnot, hji, hadj, hadj']

/-- **Block-rank lower bound for powered rotation maps**: for any regular rotation map `G` on
`Fin m`, power `t`, and disjoint sets `A, B` of size at least `s`, if
`G.spectralExpansion ^ (2 * t) * m ^ 2 ≤ s ^ 2 / 2`, then the `𝔽₂`-adjacency matrix of
`(G.pow t).toSimpleGraph` has `blockRank A B ≥ s / (2 * (Fintype.card D) ^ t)`. -/
theorem blockRank_toSimpleGraph_pow_ge {m t s : ℕ} {D : Type*} [Fintype D] [Nonempty D]
    (G : RotationMap (Fin m) D) (A B : Finset (Fin m)) (hAB : Disjoint A B)
    (hA : s ≤ #A) (hB : s ≤ #B)
    (hspec : G.spectralExpansion ^ (2 * t) * (m : ℝ) ^ 2 ≤ (s : ℝ) ^ 2 / 2) :
    s / (2 * (Fintype.card D) ^ t) ≤
      (((G.pow t).toSimpleGraph.adjMatrix (ZMod 2)).blockRank
        (↑A : Set (Fin m)) (↑B : Set (Fin m))) := by
  classical
  set Gt := G.pow t
  set Ht := Gt.toSimpleGraph
  set M : Matrix A B (ZMod 2) := (Ht.adjMatrix (ZMod 2)).submatrix Subtype.val Subtype.val
  have hrank : M.rank = (Ht.adjMatrix (ZMod 2)).blockRank (↑A : Set (Fin m)) (↑B : Set (Fin m)) :=
    ((Ht.adjMatrix (ZMod 2)).blockRank_eq_rank (↑A : Set (Fin m)) (↑B : Set (Fin m))).symm
  -- Every row of `M` has at most `(Fintype.card D) ^ t` nonzero entries.
  have hrow (u : A) : #{v : B | M u v ≠ 0} ≤ (Fintype.card D) ^ t := by
    have hsub : Finset.image (Subtype.val : B → Fin m) {v : B | M u v ≠ 0} ⊆
        Finset.univ.image (Gt.neighbor u.val) := by
      intro w hw
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
      have hne : M u v ≠ 0 := (mem_filter.mp hv).2
      have hadj : Ht.Adj u.val v.val := by
        simpa [M, SimpleGraph.adjMatrix_apply] using hne
      obtain ⟨_, wdir, hwdir⟩ := (Gt.toSimpleGraph_adj).mp hadj
      exact mem_image.mpr ⟨wdir, mem_univ wdir, hwdir⟩
    calc #{v : B | M u v ≠ 0}
        = #(Finset.image (Subtype.val : B → Fin m) {v : B | M u v ≠ 0}) :=
          (card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ #(Finset.univ.image (Gt.neighbor u.val)) := card_le_card hsub
      _ ≤ #(Finset.univ : Finset (Fin t → D)) := card_image_le
      _ = (Fintype.card D) ^ t := by simp
  -- Partition `B` into columns `B₀` adjacent to `A` and `B₁` with no edges from `A`.
  let B₀ : Finset (Fin m) := B.filter fun v => ∃ u ∈ A, Ht.Adj u v
  let B₁ : Finset (Fin m) := B \ B₀
  have hB₀_card : #B₀ ≤ M.rank * (Fintype.card D) ^ t := by
    have hbij : #B₀ = #{v : B | ∃ u : A, M u v ≠ 0} := by
      refine card_bij (fun v hv => ⟨v, (mem_filter.mp hv).1⟩) (fun v hv => ?_)
        (fun _ _ _ _ h => congrArg Subtype.val h) (fun v hv => ?_)
      · obtain ⟨hvB, u, huA, hadj⟩ := mem_filter.mp hv
        exact mem_filter.mpr ⟨mem_univ _, ⟨u, huA⟩, by simp [M, SimpleGraph.adjMatrix_apply, hadj]⟩
      · obtain ⟨u, hu⟩ := (mem_filter.mp hv).2
        have hadj : Ht.Adj u.val v.val := by simpa [M, SimpleGraph.adjMatrix_apply] using hu
        exact ⟨v.val, mem_filter.mpr ⟨v.property, u.val, u.property, hadj⟩, rfl⟩
    rw [hbij]
    exact M.card_nonzero_columns_le_rank_mul ((Fintype.card D) ^ t) hrow
  have hB_split : #B = #B₀ + #B₁ := by
    have hsub : B₀ ⊆ B := filter_subset _ _
    have hcard := card_sdiff_add_card_eq_card hsub
    change #B₁ + #B₀ = #B at hcard
    omega
  -- `Gt` has zero interedges between `A` and `B₁`.
  have hinter : Gt.interedges A B₁ = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨hpA, hpB₁⟩ := Gt.mem_interedges.mp hp
    have hpB : Gt.neighbor p.1 p.2 ∈ B := (mem_sdiff.mp hpB₁).1
    have hpNotB₀ : Gt.neighbor p.1 p.2 ∉ B₀ := (mem_sdiff.mp hpB₁).2
    have hne : p.1 ≠ Gt.neighbor p.1 p.2 := fun h => disjoint_left.mp hAB hpA (h ▸ hpB)
    apply hpNotB₀
    exact mem_filter.mpr ⟨hpB, p.1, hpA, Gt.toSimpleGraph_adj.mpr ⟨hne, p.2, rfl⟩⟩
  -- Expander mixing lemma on `Gt` between `A` and `B₁`.
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · simp
  have hA_pos : 0 < #A := lt_of_lt_of_le hs_pos hA
  have hB_pos : 0 < #B := lt_of_lt_of_le hs_pos hB
  have hm_pos : (0 : ℝ) < m := by
    have : 0 < m := lt_of_lt_of_le hA_pos (by simpa [Fintype.card_fin] using card_le_univ A)
    exact_mod_cast this
  have hDt_pos : (0 : ℝ) < (Fintype.card (Fin t → D) : ℝ) := by
    have : 0 < Fintype.card D := Fintype.card_pos
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    positivity
  have hB₁_bound : (#A : ℝ) * #B₁ ≤ G.spectralExpansion ^ (2 * t) * (m : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos #B₁ with h0 | hB₁_pos
    · rw [h0, Nat.cast_zero, mul_zero]
      exact mul_nonneg (pow_nonneg G.spectralExpansion_nonneg _) (sq_nonneg _)
    · have hmix := Gt.abs_card_interedges_sub_le_mul_sqrt A B₁
      rw [hinter, card_empty, Nat.cast_zero, zero_sub, abs_neg, Fintype.card_fin] at hmix
      have hpos_lhs : 0 ≤ (Fintype.card (Fin t → D) : ℝ) * #A * #B₁ / m := by positivity
      rw [abs_of_nonneg hpos_lhs] at hmix
      have hspec_le : Gt.spectralExpansion ≤ G.spectralExpansion ^ t :=
        G.spectralExpansion_pow_le t
      have hmix' : (Fintype.card (Fin t → D) : ℝ) * #A * #B₁ / m ≤
          G.spectralExpansion ^ t * (Fintype.card (Fin t → D) : ℝ) * √((#A : ℝ) * #B₁) := by
        refine hmix.trans ?_
        gcongr
      have hdiv : (#A : ℝ) * #B₁ / m ≤ G.spectralExpansion ^ t * √((#A : ℝ) * #B₁) := by
        refine le_of_mul_le_mul_left ?_ hDt_pos
        calc (Fintype.card (Fin t → D) : ℝ) * ((#A : ℝ) * #B₁ / m)
            = (Fintype.card (Fin t → D) : ℝ) * #A * #B₁ / m := by ring
          _ ≤ G.spectralExpansion ^ t * (Fintype.card (Fin t → D) : ℝ) * √((#A : ℝ) * #B₁) :=
              hmix'
          _ = (Fintype.card (Fin t → D) : ℝ) * (G.spectralExpansion ^ t * √((#A : ℝ) * #B₁)) := by
              ring
      have hsq : ((#A : ℝ) * #B₁ / m) ^ 2 ≤
          (G.spectralExpansion ^ t * √((#A : ℝ) * #B₁)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hdiv 2
      have hprod_nn : (0 : ℝ) ≤ (#A : ℝ) * #B₁ := by positivity
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hprod_nn, ← pow_mul, mul_comm t 2] at hsq
      have hprod_pos : (0 : ℝ) < (#A : ℝ) * #B₁ := by positivity
      have hmul_m2 : ((#A : ℝ) * #B₁) ^ 2 ≤
          (G.spectralExpansion ^ (2 * t) * ((#A : ℝ) * #B₁)) * (m : ℝ) ^ 2 := by
        rw [mul_pow]
        exact (div_le_iff₀ (sq_pos_of_pos hm_pos)).mp hsq
      refine le_of_mul_le_mul_left ?_ hprod_pos
      calc ((#A : ℝ) * #B₁) * ((#A : ℝ) * #B₁) = ((#A : ℝ) * #B₁) ^ 2 := (sq _).symm
        _ ≤ (G.spectralExpansion ^ (2 * t) * ((#A : ℝ) * #B₁)) * (m : ℝ) ^ 2 := hmul_m2
        _ = ((#A : ℝ) * #B₁) * (G.spectralExpansion ^ (2 * t) * (m : ℝ) ^ 2) := by ring
  -- Combine `hB_split`, `hB₀_card`, `hB₁_bound`, and `hspec`.
  have hAB_ge : (s : ℝ) ^ 2 ≤ (#A : ℝ) * #B := by
    have h1 : (s : ℝ) ≤ #A := by exact_mod_cast hA
    have h2 : (s : ℝ) ≤ #B := by exact_mod_cast hB
    nlinarith
  have hB₁_half : (#A : ℝ) * #B₁ ≤ (#A : ℝ) * #B / 2 :=
    hB₁_bound.trans (hspec.trans (by linarith))
  have hB₀_half : (#A : ℝ) * #B / 2 ≤ (#A : ℝ) * #B₀ := by
    have hsplitR : (#B : ℝ) = #B₀ + #B₁ := by exact_mod_cast hB_split
    nlinarith
  have hB_le_two_B₀ : (#B : ℝ) ≤ 2 * #B₀ := by
    have hA_posR : (0 : ℝ) < #A := by exact_mod_cast hA_pos
    nlinarith
  have hB_le_nat : s ≤ 2 * (Fintype.card D) ^ t * M.rank := by
    have h1 : #B ≤ 2 * #B₀ := by exact_mod_cast hB_le_two_B₀
    have h2 : s ≤ 2 * (M.rank * (Fintype.card D) ^ t) := by omega
    linarith [show 2 * (M.rank * (Fintype.card D) ^ t) = 2 * (Fintype.card D) ^ t * M.rank by ring]
  rw [← hrank]
  exact Nat.div_le_of_le_mul hB_le_nat

/-- Explicit walk length `t(k) = 64 * 4 ^ k * (400 * 257 ^ 16)` making the spectral expansion of
`(arithmeticExpander m).pow t(k)` at most `1 / (64 * 4 ^ k)`. -/
@[expose]
def expanderWalkPower (k : ℕ) : ℕ :=
  64 * 4 ^ k * (400 * 257 ^ 16)

/-- Explicit computable quadratic-form matrix over `𝔽₂` on `Fin m` built from the `t`-th power of
`RotationMap.arithmeticExpander m`. -/
@[expose]
def expanderWalkQuadMatrix (m t : ℕ) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  upperHalfAdjMatrix ((RotationMap.arithmeticExpander m).pow t).toSimpleGraph

/-- Explicit computable Boolean function on `Fin m → Bool` given by the quadratic form of the
`t`-th power of `RotationMap.arithmeticExpander m`. -/
@[expose]
def expanderWalkQuadForm (m t : ℕ) (x : Fin m → Bool) : Bool :=
  BitString.quadForm (expanderWalkQuadMatrix m t) x

/-- Explicit spectral decay bound for `arithmeticExpander m` at power `expanderWalkPower k`. -/
private theorem arithmeticExpander_spectral_decay (m k : ℕ) :
    (RotationMap.arithmeticExpander m).spectralExpansion ^ (2 * expanderWalkPower k) *
      (64 * (4 : ℝ) ^ k) ^ 2 ≤ 1 := by
  set ε : ℝ := 9 / (400 * (257 : ℝ) ^ 16)
  set t := expanderWalkPower k
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < 1 := by norm_num [ε]
  have hspec_le : (RotationMap.arithmeticExpander m).spectralExpansion ≤ 1 - ε :=
    (RotationMap.spectralExpansion_arithmeticExpander_le m).trans (by norm_num [ε])
  have hspec_nn : 0 ≤ (RotationMap.arithmeticExpander m).spectralExpansion :=
    (RotationMap.arithmeticExpander m).spectralExpansion_nonneg
  -- `(1 - ε) ^ t * (1 + ε) ^ t = (1 - ε ^ 2) ^ t ≤ 1`, and `(1 + ε) ^ t ≥ 1 + t * ε ≥ 64 * 4 ^ k`.
  have hprod_le : (1 - ε) ^ t * (1 + ε) ^ t ≤ 1 := by
    rw [← mul_pow]
    have hbase : (1 - ε) * (1 + ε) ≤ 1 := by nlinarith
    have hbase_nn : 0 ≤ (1 - ε) * (1 + ε) := by nlinarith
    exact (pow_le_pow_left₀ hbase_nn hbase t).trans (by simp)
  have hbern : 1 + (t : ℝ) * ε ≤ (1 + ε) ^ t := one_add_mul_le_pow (by linarith) t
  have htε : 64 * (4 : ℝ) ^ k ≤ 1 + (t : ℝ) * ε := by
    have hcalc : (t : ℝ) * ε = 9 * (64 * (4 : ℝ) ^ k) := by
      simp only [t, expanderWalkPower, ε, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp
    have h4k_nn : (0 : ℝ) ≤ 64 * (4 : ℝ) ^ k := by positivity
    linarith
  have hstep1 : (1 - ε) ^ t * (64 * (4 : ℝ) ^ k) ≤ 1 := by
    have h1 : (1 - ε) ^ t * (64 * (4 : ℝ) ^ k) ≤ (1 - ε) ^ t * (1 + ε) ^ t :=
      mul_le_mul_of_nonneg_left (htε.trans hbern) (pow_nonneg (by linarith) t)
    exact h1.trans hprod_le
  have hstep2 : (RotationMap.arithmeticExpander m).spectralExpansion ^ t *
      (64 * (4 : ℝ) ^ k) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hspec_nn hspec_le t) (by positivity)).trans hstep1
  have hsq := pow_le_pow_left₀ (by positivity) hstep2 2
  rw [mul_pow, ← pow_mul, mul_comm t 2, one_pow] at hsq
  exact hsq

/-- **Unconditional exponential read-`k` NBP lower bound for an explicit computable Boolean
function family** [Borodin, Razborov and Smolensky][BorodinRazborovSmolensky1993],
[Okol'nishnikova][Okolnishnikova1993]: for every `k ≥ 1`, setting `t = expanderWalkPower k` and
`D_k = 2 * (2 * 257 ^ 12) ^ t` (a constant depending only on `k`), every syntactic read-`k`-times
Boolean `NBP` computing `expanderWalkQuadForm m t` on
`m ≥ max (64 * k ^ 2 * 4 ^ k) (16 * 4 ^ k * D_k)` inputs satisfies
`2 ^ (m / (16 * 4 ^ k) / D_k) ≤ 4 * (P.wireCount + 1) ^ (4 * k ^ 2)`. -/
theorem expanderWalkQuadForm_readK_nbp_lower_bound
    {m n k : ℕ} (P : NBP (Fin m) Bool n)
    (hk : 1 ≤ k) (hread : P.IsReadK k)
    (hm : 64 * k ^ 2 * 4 ^ k ≤ m)
    (hm_rank : 16 * 4 ^ k * (2 * (2 * 257 ^ 12) ^ expanderWalkPower k) ≤ m)
    (hcomp : ∀ x, P.Accepts x ↔ expanderWalkQuadForm m (expanderWalkPower k) x = true) :
    2 ^ (m / (16 * 4 ^ k) / (2 * (2 * 257 ^ 12) ^ expanderWalkPower k)) ≤
      4 * (P.wireCount + 1) ^ (4 * k ^ 2) := by
  set t := expanderWalkPower k
  set s := m / (16 * 4 ^ k)
  set Dk := 2 * (2 * 257 ^ 12) ^ t
  set r := s / Dk
  have hDk_pos : 0 < Dk := by positivity
  have hr_pos : 1 ≤ r := by
    have hs_ge : Dk ≤ s := Nat.le_div_iff_mul_le (by positivity) |>.mpr (by linarith)
    exact (Nat.le_div_iff_mul_le hDk_pos).mpr (by linarith)
  have hcardD : Fintype.card (AffinePlaneFamilyLabel (ZMod 257) 257) = 2 * 257 ^ 12 := by
    have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    exact RotationMap.card_affinePlaneFamilyLabel (ZMod.finEquiv 257).toEquiv.symm
  have hspec : (RotationMap.arithmeticExpander m).spectralExpansion ^ (2 * t) * (m : ℝ) ^ 2 ≤
      (s : ℝ) ^ 2 / 2 := by
    have hs_ge2 : 2 ≤ s := by
      have : 2 * (16 * 4 ^ k) ≤ m := by
        have hk2 : 1 ≤ k ^ 2 := by nlinarith
        nlinarith
      exact (Nat.le_div_iff_mul_le (by positivity)).mpr this
    have hm_le_32s : (m : ℝ) ≤ 32 * (4 : ℝ) ^ k * s := by
      have h1 : m < 16 * 4 ^ k * (s + 1) := Nat.lt_mul_div_succ m (by positivity)
      have h2 : s + 1 ≤ 2 * s := by omega
      have h3 : m ≤ 32 * 4 ^ k * s := by nlinarith
      exact_mod_cast h3
    have hdec := arithmeticExpander_spectral_decay m k
    have hcoeff_pos : (0 : ℝ) < (64 * (4 : ℝ) ^ k) ^ 2 := by positivity
    have hsq_m : (m : ℝ) ^ 2 ≤ (64 * (4 : ℝ) ^ k) ^ 2 * ((s : ℝ) ^ 2 / 2) := by
      have h1 : (m : ℝ) ^ 2 ≤ (32 * (4 : ℝ) ^ k * s) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_32s 2
      have h2 : (32 * (4 : ℝ) ^ k * s) ^ 2 ≤ (64 * (4 : ℝ) ^ k) ^ 2 * ((s : ℝ) ^ 2 / 2) := by
        have hnonneg : (0 : ℝ) ≤ ((4 : ℝ) ^ k) ^ 2 * (s : ℝ) ^ 2 := by positivity
        have hdiff : (64 * (4 : ℝ) ^ k) ^ 2 * ((s : ℝ) ^ 2 / 2) - (32 * (4 : ℝ) ^ k * s) ^ 2 =
            1024 * (((4 : ℝ) ^ k) ^ 2 * (s : ℝ) ^ 2) := by ring
        linarith
      exact h1.trans h2
    calc (RotationMap.arithmeticExpander m).spectralExpansion ^ (2 * t) * (m : ℝ) ^ 2
        ≤ (RotationMap.arithmeticExpander m).spectralExpansion ^ (2 * t) *
            ((64 * (4 : ℝ) ^ k) ^ 2 * ((s : ℝ) ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left hsq_m
            (pow_nonneg (RotationMap.arithmeticExpander m).spectralExpansion_nonneg _)
      _ = ((RotationMap.arithmeticExpander m).spectralExpansion ^ (2 * t) *
            (64 * (4 : ℝ) ^ k) ^ 2) * ((s : ℝ) ^ 2 / 2) := by ring
      _ ≤ 1 * ((s : ℝ) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hdec (by positivity)
      _ = (s : ℝ) ^ 2 / 2 := one_mul _
  refine quadForm_readK_nbp_lower_bound (expanderWalkQuadMatrix m t) P hk hread hm hr_pos ?_ hcomp
  intro A B hAB hA hB
  rw [expanderWalkQuadMatrix, upperHalfAdjMatrix_add_transpose]
  have hbr := blockRank_toSimpleGraph_pow_ge (RotationMap.arithmeticExpander m) A B hAB hA hB hspec
  simpa only [hcardD] using hbr

/-- **Unconditional exponential read-`k` deterministic branching program lower bound for an
explicit computable Boolean function family**: under the same thresholds, every syntactic
read-`k`-times deterministic Boolean `BranchingProgram` computing `expanderWalkQuadForm m t`
satisfies `2 ^ (m / (16 * 4 ^ k) / D_k) ≤ 4 * (3 * P.size + 2) ^ (4 * k ^ 2)`. -/
theorem expanderWalkQuadForm_readK_bp_lower_bound
    {m k : ℕ} (P : BranchingProgram (Fin m) Bool)
    (hk : 1 ≤ k) (hread : P.IsReadK k)
    (hm : 64 * k ^ 2 * 4 ^ k ≤ m)
    (hm_rank : 16 * 4 ^ k * (2 * (2 * 257 ^ 12) ^ expanderWalkPower k) ≤ m)
    (hcomp : ∀ x, P.eval x = expanderWalkQuadForm m (expanderWalkPower k) x) :
    2 ^ (m / (16 * 4 ^ k) / (2 * (2 * 257 ^ 12) ^ expanderWalkPower k)) ≤
      4 * (3 * P.size + 2) ^ (4 * k ^ 2) := by
  have hlb := expanderWalkQuadForm_readK_nbp_lower_bound P.toNBP hk hread.toNBP hm hm_rank
    fun x => by rw [P.accepts_toNBP_iff, hcomp x]
  have hwc : P.toNBP.wireCount + 1 ≤ 3 * P.size + 2 := by
    have := P.wireCount_toNBP_le_card_add_one
    simp only [Fintype.card_bool] at this
    omega
  exact hlb.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hwc _))

/-- Elementary exponential-beats-polynomial helper: for every `c ≥ 1`, `d`, `e`, there exists `M`
such that for all `m ≥ M`, `4 * (m ^ d + 1) ^ e < 2 ^ (m / c)`. -/
private theorem exists_exp_gt_poly_div (c d e : ℕ) (hc : 1 ≤ c) :
    ∃ M : ℕ, ∀ m ≥ M, 4 * (m ^ d + 1) ^ e < 2 ^ (m / c) := by
  -- First prove `∀ K C, ∃ T, ∀ t ≥ T, C * t ^ K < 2 ^ t` by induction on `K`.
  have hpow : ∀ K C : ℕ, ∃ T : ℕ, ∀ t ≥ T, C * t ^ K < 2 ^ t := by
    intro K
    induction K with
    | zero =>
      intro C
      refine ⟨C + 1, fun t ht => ?_⟩
      simp only [pow_zero, mul_one]
      exact lt_of_le_of_lt (by omega : C ≤ t) (Nat.lt_two_pow_self)
    | succ K ih =>
      intro C
      obtain ⟨T₁, hT₁⟩ := ih (C * 3 ^ K * 2 + 1)
      refine ⟨2 * (T₁ + 4), fun t ht => ?_⟩
      set a := t / 2
      set b := t - t / 2
      have hab : a + b = t := by omega
      have ha_ge : T₁ ≤ a := by omega
      have ha_pos : 1 ≤ a := by omega
      have ht_le_3a : t ≤ 3 * a := by omega
      have ht_le_2b : t ≤ 2 * b := by omega
      have h1 : (C * 3 ^ K * 2 + 1) * a ^ K < 2 ^ a := hT₁ a ha_ge
      have h2 : b < 2 ^ b := Nat.lt_two_pow_self
      have hbound : C * t ^ (K + 1) ≤ (C * 3 ^ K * 2 + 1) * a ^ K * b := by
        have htK : t ^ K ≤ (3 * a) ^ K := Nat.pow_le_pow_left ht_le_3a K
        rw [mul_pow] at htK
        calc C * t ^ (K + 1) = C * (t ^ K * t) := by rw [pow_succ]
          _ ≤ C * (3 ^ K * a ^ K * (2 * b)) :=
            Nat.mul_le_mul_left C (Nat.mul_le_mul htK ht_le_2b)
          _ = (C * 3 ^ K * 2) * a ^ K * b := by ring
          _ ≤ (C * 3 ^ K * 2 + 1) * a ^ K * b :=
            Nat.mul_le_mul_right b (Nat.mul_le_mul_right (a ^ K) (Nat.le_succ _))
      calc C * t ^ (K + 1) ≤ (C * 3 ^ K * 2 + 1) * a ^ K * b := hbound
        _ < 2 ^ a * 2 ^ b := Nat.mul_lt_mul_of_lt_of_lt h1 h2
        _ = 2 ^ t := by rw [← pow_add, hab]
  -- Reduce `4 * (m ^ d + 1) ^ e` to `C * (m / c) ^ (d * e)` for `m ≥ c`.
  obtain ⟨T, hT⟩ := hpow (d * e) (4 * (2 * (2 * c) ^ d) ^ e)
  refine ⟨max (T * c) c, fun m hm => ?_⟩
  set t := m / c
  have ht_ge : T ≤ t := (Nat.le_div_iff_mul_le (by omega)).mpr (le_trans (le_max_left _ _) hm)
  have hm_ge_c : c ≤ m := le_trans (le_max_right _ _) hm
  have ht_pos : 1 ≤ t := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hm_le : m ≤ 2 * c * t := by
    have h1 : m < c * (t + 1) := Nat.lt_mul_div_succ m (by omega)
    have h2 : t + 1 ≤ 2 * t := by omega
    nlinarith
  have hpoly_le : 4 * (m ^ d + 1) ^ e ≤ 4 * (2 * (2 * c) ^ d) ^ e * t ^ (d * e) := by
    have hmd : m ^ d + 1 ≤ 2 * (2 * c) ^ d * t ^ d := by
      have h1 : m ^ d ≤ (2 * c * t) ^ d := Nat.pow_le_pow_left hm_le d
      rw [mul_pow] at h1
      have h2 : 1 ≤ (2 * c) ^ d * t ^ d := by
        have hpos : 0 < (2 * c) ^ d * t ^ d :=
          Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
        exact hpos
      calc m ^ d + 1 ≤ (2 * c) ^ d * t ^ d + (2 * c) ^ d * t ^ d := Nat.add_le_add h1 h2
        _ = 2 * (2 * c) ^ d * t ^ d := by ring
    calc 4 * (m ^ d + 1) ^ e
        ≤ 4 * (2 * (2 * c) ^ d * t ^ d) ^ e := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hmd e)
      _ = 4 * ((2 * (2 * c) ^ d) ^ e * (t ^ d) ^ e) := by rw [mul_pow]
      _ = 4 * (2 * (2 * c) ^ d) ^ e * t ^ (d * e) := by rw [← pow_mul, mul_assoc]
  exact lt_of_le_of_lt hpoly_le (hT t ht_ge)

/-- **Superpolynomial separation for syntactic read-`k`-times Boolean NBPs**: for every `k ≥ 1`
and every polynomial degree `d`, there exists `M` such that for all `m ≥ M`, no syntactic
read-`k`-times Boolean `NBP` of wire count at most `m ^ d` computes
`expanderWalkQuadForm m (expanderWalkPower k)`. -/
theorem expanderWalkQuadForm_readK_nbp_not_poly (k d : ℕ) (hk : 1 ≤ k) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ {n : ℕ} (P : NBP (Fin m) Bool n),
      P.IsReadK k →
      (∀ x, P.Accepts x ↔ expanderWalkQuadForm m (expanderWalkPower k) x = true) →
      m ^ d < P.wireCount := by
  set c := 16 * 4 ^ k * (2 * (2 * 257 ^ 12) ^ expanderWalkPower k)
  have hc : 1 ≤ c := Nat.pos_of_ne_zero (by positivity)
  obtain ⟨M₀, hM₀⟩ := exists_exp_gt_poly_div c d (4 * k ^ 2) hc
  refine ⟨max M₀ (max (64 * k ^ 2 * 4 ^ k) c), fun m hm n P hread hcomp => ?_⟩
  by_contra hle
  push Not at hle
  have hlb := expanderWalkQuadForm_readK_nbp_lower_bound P hk hread
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm)
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm) hcomp
  rw [Nat.div_div_eq_div_mul] at hlb
  change 2 ^ (m / c) ≤ 4 * (P.wireCount + 1) ^ (4 * k ^ 2) at hlb
  have hgt := hM₀ m (le_trans (le_max_left _ _) hm)
  have hmono : 4 * (P.wireCount + 1) ^ (4 * k ^ 2) ≤ 4 * (m ^ d + 1) ^ (4 * k ^ 2) :=
    Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.add_le_add_right hle 1) _)
  omega

/-- **Superpolynomial separation for syntactic read-`k`-times deterministic Boolean branching
programs**: for every `k ≥ 1` and every polynomial degree `d`, there exists `M` such that for all
`m ≥ M`, no syntactic read-`k`-times deterministic Boolean `BranchingProgram` of size at most
`m ^ d` computes `expanderWalkQuadForm m (expanderWalkPower k)`. -/
theorem expanderWalkQuadForm_readK_bp_not_poly (k d : ℕ) (hk : 1 ≤ k) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ (P : BranchingProgram (Fin m) Bool),
      P.IsReadK k →
      (∀ x, P.eval x = expanderWalkQuadForm m (expanderWalkPower k) x) →
      m ^ d < P.size := by
  obtain ⟨M, hM⟩ := expanderWalkQuadForm_readK_nbp_not_poly k (d + 1) hk
  refine ⟨max M 4, fun m hm P hread hcomp => ?_⟩
  have hm4 : 4 ≤ m := le_trans (le_max_right _ _) hm
  have hnbp := hM m (le_trans (le_max_left _ _) hm) P.toNBP hread.toNBP
    fun x => by rw [P.accepts_toNBP_iff, hcomp x]
  have hwc : P.toNBP.wireCount ≤ 3 * P.size + 1 := by
    simpa [Fintype.card_bool] using P.wireCount_toNBP_le_card_add_one
  by_contra hle
  push Not at hle
  have h1 : 3 * P.size + 1 ≤ 3 * m ^ d + 1 := by omega
  have h2 : 3 * m ^ d + 1 ≤ m ^ (d + 1) := by
    rw [pow_succ]
    have hmd : 1 ≤ m ^ d := Nat.one_le_pow d m (by omega)
    nlinarith
  omega

end Cslib.BranchingPrograms
