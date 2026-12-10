/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Monotone.DepthHierarchy
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import CslibFrontier.Computability.Circuit.Monotone.Clique.Closure.Asymptotic
import CslibFrontier.Computability.Circuit.Monotone.Tardos.Invariant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.Int.MatrixPower
import CslibFrontier.Computability.PolyTime.Int.Table
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# É. Tardos's exponential separation between monotone circuits and `P`

This module completes the polynomial-time Turing-machine implementation and monotone circuit
lower-bound bridge on top of
`CslibFrontier/Computability/Circuit/Monotone/Tardos/Invariant.lean`, proving É. Tardos's
exponential separation between `P` and monotone circuits [Tardos1988, pp. 141–142].

1. **Integer Frank–Wolfe decider (`tardosCoreDecider`):** given an `n × n` adjacency table for a
   simple graph `G` on `Fin n` and a threshold `k`, the solver tracks integer numerators `A_t`
   representing `X_t = (1 / (n * roundDenom n * triWeight t)) • A_t` across `fwSteps n`
   triangular-weighted Frank–Wolfe steps. Each step computes the `n` columns of
   `B_t ^ (2 ^ powerSteps n)` via `Cslib.IntTable.powerColumn` (since
   `2 ^ powerSteps n ≤ 384 * n ^ 7 + 1` is polynomially bounded in `n`), rounds via
   `roundIntMatrix`, and updates `A_{t+1} = A_t + (n * (t + 2)) • Q_t`. Every intermediate entry
   stays bounded by `n * roundDenom n * triWeight t`, keeping the iterate encoding size `O(n ^ 3)`
   and placing the decider in native multi-tape polynomial time. Adding Tardos's edge-count bonus
   `e₂(G) / (4 * n ^ 2)` turns the `< 1 / (2 * n ^ 2)` Frank–Wolfe approximation into a strictly
   monotone clique–coloring separator.
2. **Monotone language in `P \ mP/poly` (`tardosLang`):** at input lengths `m = n.choose 2`
   (`n ≥ 2`), `tardosLang` interprets a bit string `w : List Bool` as a simple graph on `Fin n`
   via the computable triangular edge indexing `j * (j - 1) / 2 + i` (`0 ≤ i < j < n`) and runs
   `tardosCoreDecider` at threshold `k = n.sqrt + 1`; at all other lengths it rejects. Every slice
   is monotone (`monotone_slice_tardosLang`), `tardosLang ∈ P encBits` (`tardosLang_mem_P`), and
   rewiring any monotone circuit for `tardosLang.slice (n.choose 2)` via `Circuit.mapInputs` into
   `Cslib.Circuits.Monotone.two_pow_lt_size_of_separates_sqrt` forces more than
   `2 ^ (n.sqrt.sqrt / 2)` gates for every `2 ^ 40 ≤ n` (`two_pow_lt_size_tardosLang`), hence
   `tardosLang ∉ MonotonePPoly` (`tardosLang_notMem_MonotonePPoly`).
3. **Graph-instance form (`tardos_monotone_clique_coloring_in_P`):** applying the same integer
   Frank–Wolfe decider to `Cslib.Complexity.CliqueInstance` yields a monotone language in
   `Cslib.Complexity.P Cslib.Complexity.encCliqueInstance` separating `k`-cliques from
   `(k - 1)`-colorable graphs.

## Main definitions

* `Cslib.Circuits.Monotone.Tardos.triEdgeIdx`: computable triangular edge index
  `j * (j - 1) / 2 + i` for unordered vertex pairs `i ≠ j`.
* `Cslib.Circuits.Monotone.Tardos.wordGraph`: simple graph on `Fin n` decoded from a bit string
  via `triEdgeIdx`.
* `Cslib.Circuits.Monotone.Tardos.tardosLang`: explicit monotone language over `Bool` separating
  `P encBits` from `MonotonePPoly` with `2 ^ (n.sqrt.sqrt / 2)` monotone circuit lower bounds.

## Main results

* `Cslib.Circuits.Monotone.Tardos.monotone_slice_tardosLang`: every length slice of `tardosLang`
  is monotone.
* `Cslib.Circuits.Monotone.Tardos.tardosLang_mem_P`: `(tardosLang : Set (List Bool)) ∈ P encBits`.
* `Cslib.Circuits.Monotone.Tardos.tardosLang_of_isNClique`,
  `Cslib.Circuits.Monotone.Tardos.tardosLang_notMem_of_colorable`: clique–coloring separation of
  `tardosLang` on `n.choose 2`-bit words.
* `Cslib.Circuits.Monotone.Tardos.two_pow_lt_size_tardosLang`: exponential lower bound
  `2 ^ (n.sqrt.sqrt / 2) < C.size` for every monotone circuit computing
  `tardosLang.slice (n.choose 2)` (`2 ^ 40 ≤ n`).
* `Cslib.Circuits.Monotone.Tardos.tardosLang_notMem_MonotonePPoly`,
  `Cslib.Circuits.Monotone.Tardos.exists_monotone_in_P_exponential_size`: É. Tardos's exponential
  separation of monotone languages in `P` from monotone circuits (`MonotonePPoly`).
* `Cslib.Circuits.Monotone.Tardos.tardos_monotone_clique_coloring_in_P`: monotone polynomial-time
  clique–coloring separator in `Cslib.Complexity.P Cslib.Complexity.encCliqueInstance`.

## References

* [É. Tardos, *The Gap Between Monotone and Non-Monotone Circuit Complexity is Exponential*,
  Combinatorica 8(1), 1988, pp. 141–142][Tardos1988]
* [N. Alon, R. B. Boppana, *The monotone circuit complexity of Boolean functions*,
  Combinatorica 7(1), 1987, pp. 1–22][AlonBoppana1987]
-/

public section

namespace Cslib.Circuits.Monotone.Tardos

open Cslib Cslib.BitString.Graph Cslib.Circuits Cslib.Circuits.Monotone
open Cslib.Complexity Turing.MultiTapeTM
open scoped Matrix

/-! ### 1. Executable integer Frank–Wolfe solver -/

/-- Executable Euclidean integer division matching `a / b` whenever `0 < b`. -/
private def posDiv (a b : ℤ) : ℤ :=
  let q : ℤ := ((a.natAbs / b.natAbs : ℕ) : ℤ)
  if a < 0 then
    if a.natAbs % b.natAbs = 0 then -q else -q - 1
  else
    q

private theorem posDiv_eq_ediv {a b : ℤ} (hb : 0 < b) : posDiv a b = a / b := by
  have hb_eq : (b.natAbs : ℤ) = b := Int.natAbs_of_nonneg hb.le
  unfold posDiv
  split_ifs with ha hmod
  · have hdm : (b.natAbs : ℤ) * ((a.natAbs / b.natAbs : ℕ) : ℤ) +
        ((a.natAbs % b.natAbs : ℕ) : ℤ) = (a.natAbs : ℤ) := by
      exact_mod_cast Nat.div_add_mod a.natAbs b.natAbs
    have hmul : a = b * -((a.natAbs / b.natAbs : ℕ) : ℤ) := by
      rw [hb_eq, hmod, Nat.cast_zero, add_zero] at hdm
      linarith [show -(a.natAbs : ℤ) = a by omega]
    conv_rhs => rw [hmul]
    rw [Int.mul_ediv_cancel_left _ hb.ne']
  · have hlt : a.natAbs % b.natAbs < b.natAbs := Nat.mod_lt _ (by omega)
    have hdm : (b.natAbs : ℤ) * ((a.natAbs / b.natAbs : ℕ) : ℤ) +
        ((a.natAbs % b.natAbs : ℕ) : ℤ) = (a.natAbs : ℤ) := by
      exact_mod_cast Nat.div_add_mod a.natAbs b.natAbs
    have hrem : a = b * (-((a.natAbs / b.natAbs : ℕ) : ℤ) - 1) +
        ((b.natAbs - a.natAbs % b.natAbs : ℕ) : ℤ) := by
      have hsub : ((b.natAbs - a.natAbs % b.natAbs : ℕ) : ℤ) =
          b - ((a.natAbs % b.natAbs : ℕ) : ℤ) := by omega
      rw [hb_eq] at hdm
      linarith [show -(a.natAbs : ℤ) = a by omega]
    conv_rhs => rw [hrem]
    rw [Int.mul_add_ediv_left _ _ hb.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
  · conv_rhs => rw [← Int.natAbs_of_nonneg (by omega : 0 ≤ a), ← hb_eq]
    exact (Int.natCast_ediv a.natAbs b.natAbs).symm

/-- Common positive denominator `n * roundDenom n * triWeight t` of the `t`-th Frank–Wolfe
integer numerator matrix. -/
private def fwDenom (n t : ℕ) : ℕ :=
  n * roundDenom n * triWeight t

private theorem fwDenom_pos {n : ℕ} (hn : 1 ≤ n) (t : ℕ) : 0 < fwDenom n t :=
  Nat.mul_pos (Nat.mul_pos hn (roundDenom_pos hn)) (triWeight_pos t)

/-- Initial Frank–Wolfe integer numerator matrix `roundDenom n • I`, representing `(1 / n) • I`. -/
private def initTable (n : ℕ) : List (List ℤ) :=
  tabulateTable n n fun i j => if i = j then (roundDenom n : ℤ) else 0

/-- Scaled shifted gradient matrix `fwDenom n t • (penalizedGrad G X_t + shiftCoeff n • I)`. -/
private def shiftedGradTable (n : ℕ) (adj : List (List ℤ)) (t : ℕ) (A : List (List ℤ)) :
    List (List ℤ) :=
  let D : ℤ := (fwDenom n t : ℤ)
  tabulateTable n n fun i j =>
    if i = j then D * (1 + (shiftCoeff n : ℤ))
    else if rowEntry adj i j = 1 then D
    else D - 2 * (penaltyCoeff n : ℤ) * rowEntry A i j

/-- All `n` columns of `B ^ (2 ^ powerSteps n)`, computed via `Cslib.IntTable.powerColumn`. -/
private def powerCols (n : ℕ) (B : List (List ℤ)) : List (List ℤ) :=
  (List.range n).map fun j => IntTable.powerColumn B (2 ^ powerSteps n) j

/-- Pre-slack integer rounding table matching `roundBaseInt P` when `cols` stores the columns of
`P`. -/
private def roundBaseTable (n : ℕ) (cols : List (List ℤ)) : List (List ℤ) :=
  let trP : ℤ := ((List.range n).map fun i => rowEntry cols i i).sum
  tabulateTable n n fun i j =>
    posDiv ((roundScale n : ℤ) * rowEntry cols j i) trP + if i = j then (n : ℤ) else 0

/-- Executable table version of `roundIntMatrix`, reading `P i j` as `rowEntry cols j i`. -/
private def roundTable (n : ℕ) (cols : List (List ℤ)) : List (List ℤ) :=
  let base := roundBaseTable n cols
  let trBase : ℤ := ((List.range n).map fun i => rowEntry base i i).sum
  let slack : ℤ := (roundDenom n : ℤ) - trBase
  tabulateTable n n fun i j =>
    rowEntry base i j + if i = 0 ∧ j = 0 then slack else 0

/-- One triangular-weighted integer Frank–Wolfe step `(t, A_t) ↦ (t + 1, A_{t+1})`. -/
private def fwStep (par : ℕ × List (List ℤ)) (st : ℕ × List (List ℤ)) : ℕ × List (List ℤ) :=
  let n := par.1
  let adj := par.2
  let t := st.1
  let A := st.2
  let Q := roundTable n (powerCols n (shiftedGradTable n adj t A))
  let w : ℤ := ((n * (t + 2) : ℕ) : ℤ)
  (t + 1, tabulateTable n n fun i j => rowEntry A i j + w * rowEntry Q i j)

/-- Final integer numerator table after `fwSteps n` Frank–Wolfe iterations. -/
private def fwFinalTable (n : ℕ) (adj : List (List ℤ)) : List (List ℤ) :=
  ((fwStep (n, adj))^[fwSteps n] (0, initTable n)).2

/-- Sum of all entries in the top-left `n × n` block of an integer table. -/
private def tableSum (n : ℕ) (A : List (List ℤ)) : ℤ :=
  ((List.range n).map fun i => ((List.range n).map fun j => rowEntry A i j).sum).sum

/-- Sum of squared off-diagonal non-edge entries of `A` relative to a `0/1` adjacency table. -/
private def nonEdgeSqSum (n : ℕ) (adj A : List (List ℤ)) : ℤ :=
  ((List.range n).map fun i =>
    ((List.range n).map fun j =>
      if i = j then 0
      else if rowEntry adj i j = 0 then rowEntry A i j * rowEntry A i j
      else 0).sum).sum

/-- Core monotone clique–coloring decider on an `n × n` `0/1` adjacency table `adj` and threshold
`k`: runs `fwSteps n` integer Frank–Wolfe steps, adds Tardos's edge-count bonus `e₂(G) / (4 n²)`,
and compares against `k - 1 / 2` in exact integer arithmetic. -/
private def tardosCoreDecider (n k : ℕ) (adj : List (List ℤ)) : Bool :=
  if k = 0 then true
  else if n < k then false
  else
    let A := fwFinalTable n adj
    let D : ℤ := (fwDenom n (fwSteps n) : ℤ)
    let sumAll := tableSum n A
    let sumNonEdgeSq := nonEdgeSqSum n adj A
    let e2 := tableSum n adj
    let lhs : ℤ :=
      4 * (n : ℤ) ^ 2 * (D * sumAll - (penaltyCoeff n : ℤ) * sumNonEdgeSq) + e2 * D ^ 2
    let rhs : ℤ := (2 * (k : ℤ) - 1) * (2 * (n : ℤ) ^ 2 * D ^ 2)
    decide (rhs ≤ lhs)

/-! ### 2. Exact correspondence with `Tardos.Invariant` -/

/-- A `0/1` table `adj` represents a simple graph `G` on `Fin n`. -/
private def RepresentsGraph (n : ℕ) (adj : List (List ℤ)) (G : SimpleGraph (Fin n)) : Prop :=
  IsTableShape n n adj ∧
    ∀ i j : Fin n,
      (G.Adj i j → rowEntry adj i.val j.val = 1) ∧
      (¬ G.Adj i j → rowEntry adj i.val j.val = 0)

/-- Extract the `Fin n × Fin n` integer matrix stored in a row table. -/
private def matOfTable (n : ℕ) (A : List (List ℤ)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => rowEntry A i.val j.val

/-- Real spectraplex matrix `(1 / fwDenom n t) • matOfTable n A`. -/
private noncomputable def realMat (n t : ℕ) (A : List (List ℤ)) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / (fwDenom n t : ℝ)) • (matOfTable n A).map (Int.cast : ℤ → ℝ)

private theorem sum_map_range_eq_fin {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]
    rfl

private theorem tabulateTable_eq_ofFn_matOfTable {n : ℕ} {A : List (List ℤ)}
    (hA : IsTableShape n n A) :
    A = List.ofFn fun i : Fin n => List.ofFn fun j : Fin n => matOfTable n A i j := by
  refine List.ext_getElem (by simp [hA.1]) fun i hi1 hi2 => ?_
  have hi : i < n := by simpa [hA.1] using hi1
  have hrow_len : A[i].length = n := hA.2 A[i] (List.getElem_mem hi1)
  refine List.ext_getElem (by simp [hrow_len]) fun j hj1 hj2 => ?_
  have hj : j < n := by simpa [hrow_len] using hj1
  simp only [List.getElem_ofFn, matOfTable, Matrix.of_apply, rowEntry,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some,
    List.getElem?_eq_getElem hj1]

private theorem matOfTable_shiftedGrad {n t : ℕ} (G : SimpleGraph (Fin n))
    {adj A : List (List ℤ)} (hadj : RepresentsGraph n adj G) :
    (matOfTable n (shiftedGradTable n adj t A)).map (Int.cast : ℤ → ℝ) =
      (fwDenom n t : ℝ) •
        (penalizedGrad G (realMat n t A) +
          (shiftCoeff n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  ext i j
  simp only [Matrix.map_apply, matOfTable, Matrix.of_apply, shiftedGradTable,
    rowEntry_tabulateTable_of_lt _ i.isLt j.isLt, Matrix.smul_apply, Matrix.add_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, penalizedGrad_apply_diag]
    push_cast
    ring
  · have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp only [hval, hij, ↓reduceIte, mul_zero, add_zero]
    by_cases he : G.Adj i j
    · simp only [(hadj.2 i j).1 he, ↓reduceIte, penalizedGrad_apply_adj G _ he, mul_one]
      push_cast
      rfl
    · simp only [(hadj.2 i j).2 he, zero_ne_one, ↓reduceIte,
        penalizedGrad_apply_nonEdge G _ hij he, realMat, Matrix.smul_apply, Matrix.map_apply,
        matOfTable, Matrix.of_apply, smul_eq_mul]
      have hDne : (fwDenom n t : ℝ) ≠ 0 := by
        have hn : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
        exact (Nat.cast_pos.mpr (fwDenom_pos hn t)).ne'
      push_cast
      field_simp [hDne]

private theorem roundTable_spec {n : ℕ} (hn : 1 ≤ n) {B : List (List ℤ)}
    (hB : IsTableShape n n B)
    (hPtr : 0 < (matOfTable n B ^ (2 ^ powerSteps n)).trace) :
    matOfTable n (roundTable n (powerCols n B)) =
      roundIntMatrix hn (matOfTable n B ^ (2 ^ powerSteps n)) := by
  set P : Matrix (Fin n) (Fin n) ℤ := matOfTable n B ^ (2 ^ powerSteps n)
  have hcol (i j : Fin n) : rowEntry (powerCols n B) j.val i.val = P i j := by
    simp only [powerCols, rowEntry, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range j.isLt, Option.map_some, Option.getD_some]
    rw [tabulateTable_eq_ofFn_matOfTable hB,
      IntTable.powerColumn_ofFn (matOfTable n B) (2 ^ powerSteps n) j]
    simp [P]
  have htrP : ((List.range n).map fun i => rowEntry (powerCols n B) i i).sum = P.trace := by
    rw [sum_map_range_eq_fin]
    simp only [Matrix.trace, Matrix.diag]
    exact Finset.sum_congr rfl fun i _ => hcol i i
  have hbase (i j : Fin n) :
      rowEntry (roundBaseTable n (powerCols n B)) i.val j.val = roundBaseInt P i j := by
    simp only [roundBaseTable, rowEntry_tabulateTable_of_lt _ i.isLt j.isLt, roundBaseInt,
      Matrix.of_apply, htrP, hcol i j, posDiv_eq_ediv hPtr, Fin.ext_iff]
  have htrBase :
      ((List.range n).map fun i => rowEntry (roundBaseTable n (powerCols n B)) i i).sum =
        (roundBaseInt P).trace := by
    rw [sum_map_range_eq_fin]
    simp only [Matrix.trace, Matrix.diag]
    exact Finset.sum_congr rfl fun i _ => hbase i i
  ext i j
  simp only [matOfTable, Matrix.of_apply, roundTable, roundIntMatrix,
    rowEntry_tabulateTable_of_lt _ i.isLt j.isLt, hbase i j, htrBase, Fin.ext_iff]

/-- One-step correspondence between `fwStep` and `rounded_power_lmo_gap` in `Tardos/Invariant`. -/
private theorem fwStep_spec {n t : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    {adj A : List (List ℤ)} (hadj : RepresentsGraph n adj G)
    (hspec : IsSpectraplex (realMat n t A)) :
    let st' := fwStep (n, adj) (t, A)
    let Q := roundTable n (powerCols n (shiftedGradTable n adj t A))
    ∃ Y : Matrix (Fin n) (Fin n) ℝ,
      IsSpectraplex Y ∧
      (∀ Z : Matrix (Fin n) (Fin n) ℝ, IsSpectraplex Z →
        matInner (penalizedGrad G (realMat n t A)) Z -
          matInner (penalizedGrad G (realMat n t A)) Y ≤ 1 / (4 * (n : ℝ) ^ 2)) ∧
      (∀ i < n, ∀ j < n, |rowEntry Q i j| ≤ (roundDenom n : ℤ)) ∧
      realMat n (t + 1) st'.2 =
        ((triWeight t : ℝ) / (triWeight (t + 1) : ℝ)) • realMat n t A +
          (((t + 2 : ℕ) : ℝ) / (triWeight (t + 1) : ℝ)) • Y := by
  set B := shiftedGradTable n adj t A
  set P : Matrix (Fin n) (Fin n) ℤ := matOfTable n B ^ (2 ^ powerSteps n)
  have hP_eq : P.map (Int.cast : ℤ → ℝ) =
      ((fwDenom n t : ℝ) ^ (2 ^ powerSteps n)) •
        (penalizedGrad G (realMat n t A) +
          (shiftCoeff n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) ^ (2 ^ powerSteps n) := by
    rw [show P.map (Int.cast : ℤ → ℝ) =
        ((matOfTable n B).map (Int.cast : ℤ → ℝ)) ^ (2 ^ powerSteps n) from
      map_pow (RingHom.mapMatrix (Int.castRingHom ℝ)) (matOfTable n B) (2 ^ powerSteps n),
      matOfTable_shiftedGrad G hadj, smul_pow]
  obtain ⟨hPtr, hY_spec, hgap, hQ_bound⟩ :=
    rounded_power_lmo_gap hn G hspec (pow_pos (Nat.cast_pos.mpr (fwDenom_pos hn t)) _) hP_eq
  have hQ_eq : matOfTable n (roundTable n (powerCols n B)) = roundIntMatrix hn P :=
    roundTable_spec hn (isTableShape_tabulateTable n n _) hPtr
  refine ⟨(1 / (roundDenom n : ℝ)) • (roundIntMatrix hn P).map Int.cast, hY_spec, hgap,
    fun i hi j hj => ?_, ?_⟩
  · have heq : rowEntry (roundTable n (powerCols n B)) i j =
        roundIntMatrix hn P ⟨i, hi⟩ ⟨j, hj⟩ := by
      simpa only [matOfTable, Matrix.of_apply] using congrFun (congrFun hQ_eq ⟨i, hi⟩) ⟨j, hj⟩
    rw [heq]
    exact hQ_bound ⟨i, hi⟩ ⟨j, hj⟩
  · ext i j
    simp only [realMat, fwStep, matOfTable, Matrix.smul_apply, Matrix.add_apply, Matrix.map_apply,
      Matrix.of_apply, rowEntry_tabulateTable_of_lt _ i.isLt j.isLt, smul_eq_mul]
    have hQij : rowEntry (roundTable n (powerCols n B)) i.val j.val = roundIntMatrix hn P i j := by
      simpa only [matOfTable, Matrix.of_apply] using congrFun (congrFun hQ_eq i) j
    rw [hQij]
    have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    have hD0 : (roundDenom n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (roundDenom_pos hn)).ne'
    have hS0 : (triWeight t : ℝ) ≠ 0 := (Nat.cast_pos.mpr (triWeight_pos t)).ne'
    have hS1 : (triWeight (t + 1) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (triWeight_pos (t + 1))).ne'
    simp only [fwDenom, Nat.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    field_simp [hn0, hD0, hS0, hS1]

private theorem realMat_initTable {n : ℕ} (hn : 1 ≤ n) :
    realMat n 0 (initTable n) = (1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  simp only [realMat, matOfTable, initTable, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply,
    rowEntry_tabulateTable_of_lt _ i.isLt j.isLt, Matrix.one_apply, smul_eq_mul, Fin.ext_iff,
    fwDenom, triWeight]
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hD0 : (roundDenom n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (roundDenom_pos hn)).ne'
  split_ifs
  · push_cast
    field_simp [hn0, hD0]
  · simp

/-- Inductive invariant on the `t`-th iterate `(fwStep (n, adj))^[t] (0, initTable n)`:
index tracking, shape, spectraplex membership, and entry bound `≤ fwDenom n t`. -/
private theorem fwIter_invariant {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    {adj : List (List ℤ)} (hadj : RepresentsGraph n adj G) (t : ℕ) :
    let st := (fwStep (n, adj))^[t] (0, initTable n)
    st.1 = t ∧ IsTableShape n n st.2 ∧ IsSpectraplex (realMat n t st.2) ∧
      (∀ i < n, ∀ j < n, |rowEntry st.2 i j| ≤ (fwDenom n t : ℤ)) := by
  induction t with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    refine ⟨trivial, isTableShape_tabulateTable n n _,
      realMat_initTable hn ▸ isSpectraplex_inv_smul_one hn, fun i hi j hj => ?_⟩
    simp only [initTable, rowEntry_tabulateTable_of_lt _ hi hj, fwDenom, triWeight]
    split_ifs
    · rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (by nlinarith [roundDenom_pos hn] : roundDenom n ≤ n * roundDenom n * 1)
    · simp only [abs_zero]
      exact Nat.cast_nonneg _
  | succ t ih =>
    rcases ih with ⟨ht1, _, hspec, hbound⟩
    set st := (fwStep (n, adj))^[t] (0, initTable n)
    have hsucc : (fwStep (n, adj))^[t + 1] (0, initTable n) = fwStep (n, adj) (t, st.2) := by
      rw [Function.iterate_succ_apply']
      exact congrArg (fwStep (n, adj)) (Prod.ext ht1 rfl)
    obtain ⟨Y, hY_spec, _, hQ_bound, hnext_mat⟩ := fwStep_spec hn G hadj hspec
    have hcomb_spec : IsSpectraplex (realMat n (t + 1) (fwStep (n, adj) (t, st.2)).2) := by
      set γ : ℝ := ((t + 2 : ℕ) : ℝ) / (triWeight (t + 1) : ℝ)
      have hS1_pos : (0 : ℝ) < triWeight (t + 1) := Nat.cast_pos.mpr (triWeight_pos (t + 1))
      have hS1_eq : (triWeight (t + 1) : ℝ) = (triWeight t : ℝ) + ((t + 2 : ℕ) : ℝ) := by
        exact_mod_cast triWeight_succ t
      have h1mγ : 1 - γ = (triWeight t : ℝ) / (triWeight (t + 1) : ℝ) := by
        dsimp only [γ]
        field_simp [hS1_pos.ne']
        linarith
      rw [hnext_mat, ← h1mγ]
      exact isSpectraplex_convex_comb hspec hY_spec (by positivity)
        ((div_le_one hS1_pos).mpr (by linarith [show (0 : ℝ) ≤ triWeight t by positivity]))
    refine ⟨by simp [hsucc, fwStep], by simp [hsucc, fwStep, isTableShape_tabulateTable],
      hsucc ▸ hcomb_spec, fun i hi j hj => ?_⟩
    rw [hsucc]
    simp only [fwStep, rowEntry_tabulateTable_of_lt _ hi hj]
    have hstep_le : |rowEntry st.2 i j + ((n * (t + 2) : ℕ) : ℤ) *
        rowEntry (roundTable n (powerCols n (shiftedGradTable n adj t st.2))) i j| ≤
        |rowEntry st.2 i j| + ((n * (t + 2) : ℕ) : ℤ) *
          |rowEntry (roundTable n (powerCols n (shiftedGradTable n adj t st.2))) i j| := by
      have hnn : (0 : ℤ) ≤ ((n * (t + 2) : ℕ) : ℤ) := Nat.cast_nonneg _
      calc _ ≤ |rowEntry st.2 i j| + |((n * (t + 2) : ℕ) : ℤ) *
              rowEntry (roundTable n (powerCols n (shiftedGradTable n adj t st.2))) i j| :=
            abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_of_nonneg hnn]
    have hD_succ : (fwDenom n (t + 1) : ℤ) =
        (fwDenom n t : ℤ) + ((n * (t + 2) : ℕ) : ℤ) * (roundDenom n : ℤ) := by
      simp only [fwDenom, triWeight_succ]
      push_cast
      ring
    have hQmul := mul_le_mul_of_nonneg_left (hQ_bound i hi j hj)
      (Nat.cast_nonneg (n * (t + 2)) : (0 : ℤ) ≤ _)
    linarith [hbound i hi j hj, hQmul]

/-- Frank–Wolfe convergence for `fwFinalTable`: the final real iterate `X_T` lies in the
spectraplex and satisfies
`penalizedTheta G - 1 / (2 * n ^ 2) < penalizedObj G X_T ≤ penalizedTheta G`. -/
private theorem fwFinalTable_spec {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    {adj : List (List ℤ)} (hadj : RepresentsGraph n adj G) :
    let X := realMat n (fwSteps n) (fwFinalTable n adj)
    IsSpectraplex X ∧
      penalizedTheta G - 1 / (2 * (n : ℝ) ^ 2) < penalizedObj G X ∧
      penalizedObj G X ≤ penalizedTheta G := by
  let Xseq : ℕ → Matrix (Fin n) (Fin n) ℝ :=
    fun t => realMat n t ((fwStep (n, adj))^[t] (0, initTable n)).2
  have hstep : ∀ t < fwSteps n, ∃ Y : Matrix (Fin n) (Fin n) ℝ,
      IsSpectraplex Y ∧
      (∀ Z : Matrix (Fin n) (Fin n) ℝ, IsSpectraplex Z →
        matInner (penalizedGrad G (Xseq t)) Z - matInner (penalizedGrad G (Xseq t)) Y ≤
          1 / (4 * (n : ℝ) ^ 2)) ∧
      Xseq (t + 1) = ((triWeight t : ℝ) / (triWeight (t + 1) : ℝ)) • Xseq t +
        (((t + 2 : ℕ) : ℝ) / (triWeight (t + 1) : ℝ)) • Y := by
    intro t _
    obtain ⟨ht1, _, hspec, _⟩ := fwIter_invariant hn G hadj t
    obtain ⟨Y, hY_spec, hgap, _, hnext_mat⟩ := fwStep_spec hn G hadj hspec
    have hsucc : (fwStep (n, adj))^[t + 1] (0, initTable n) =
        fwStep (n, adj) (t, ((fwStep (n, adj))^[t] (0, initTable n)).2) := by
      rw [Function.iterate_succ_apply']
      exact congrArg (fwStep (n, adj)) (Prod.ext ht1 rfl)
    exact ⟨Y, hY_spec, hgap, by dsimp only [Xseq]; rw [hsucc]; exact hnext_mat⟩
  obtain ⟨hXT_spec, hgap⟩ := frankWolfe_gap_lt hn G Xseq (realMat_initTable hn) hstep
  dsimp only [Xseq, fwFinalTable] at hXT_spec hgap ⊢
  exact ⟨hXT_spec, by linarith, penalizedObj_le_penalizedTheta G hXT_spec⟩

/-! ### 3. Monotonicity and clique–coloring separation of `tardosCoreDecider` -/

/-- Exact real value of Tardos's regularized score: `penalizedObj G X_T + e₂(G) / (4 * n ^ 2)`. -/
private noncomputable def tardosScore {n : ℕ} (G : SimpleGraph (Fin n)) (adj : List (List ℤ)) :
    ℝ :=
  open scoped Classical in
  penalizedObj G (realMat n (fwSteps n) (fwFinalTable n adj)) +
    ((Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card : ℝ) / (4 * (n : ℝ) ^ 2)

private theorem tardosCoreDecider_eq_true_iff {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (G : SimpleGraph (Fin n)) {adj : List (List ℤ)} (hadj : RepresentsGraph n adj G) :
    tardosCoreDecider n k adj = true ↔ (k : ℝ) - 1 / 2 ≤ tardosScore G adj := by
  classical
  have hn : 1 ≤ n := hk1.trans hkn
  set A := fwFinalTable n adj
  set D : ℤ := (fwDenom n (fwSteps n) : ℤ)
  have hDpos : (0 : ℝ) < (D : ℝ) := by
    dsimp only [D]
    exact_mod_cast fwDenom_pos hn (fwSteps n)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hscale_pos : (0 : ℝ) < 4 * (n : ℝ) ^ 2 * (D : ℝ) ^ 2 := by positivity
  have hsumAll : (tableSum n A : ℝ) = ∑ i : Fin n, ∑ j : Fin n, (rowEntry A i.val j.val : ℝ) := by
    simp only [tableSum, sum_map_range_eq_fin, Int.cast_sum]
  have hnonEdge : (nonEdgeSqSum n adj A : ℝ) =
      ∑ i : Fin n, ∑ j : Fin n,
        if i ≠ j ∧ ¬ G.Adj i j then (rowEntry A i.val j.val : ℝ) ^ 2 else 0 := by
    simp only [nonEdgeSqSum, sum_map_range_eq_fin, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp
    · have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
      by_cases he : G.Adj i j
      · simp [hij, hval, he, (hadj.2 i j).1 he]
      · simp [hij, hval, he, (hadj.2 i j).2 he, sq]
  have he2 : (tableSum n adj : ℝ) =
      ((Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card : ℝ) := by
    simp only [tableSum, sum_map_range_eq_fin, Int.cast_sum, Finset.card_filter,
      Fintype.sum_prod_type, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases he : G.Adj i j
    · simp [he, (hadj.2 i j).1 he]
    · simp [he, (hadj.2 i j).2 he]
  have hobj : penalizedObj G (realMat n (fwSteps n) A) =
      (tableSum n A : ℝ) / (D : ℝ) -
        (penaltyCoeff n : ℝ) * (nonEdgeSqSum n adj A : ℝ) / (D : ℝ) ^ 2 := by
    rw [penalizedObj_eq G, hsumAll, hnonEdge]
    simp only [realMat, matOfTable, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply,
      smul_eq_mul, one_div]
    have hD_cast : (fwDenom n (fwSteps n) : ℝ) = (D : ℝ) := by simp [D]
    rw [hD_cast]
    have h1 : ∑ i : Fin n, ∑ j : Fin n, (D : ℝ)⁻¹ * (rowEntry A i.val j.val : ℝ) =
        (∑ i : Fin n, ∑ j : Fin n, (rowEntry A i.val j.val : ℝ)) / (D : ℝ) := by
      simp_rw [← Finset.mul_sum, div_eq_inv_mul]
    have h2 : ∑ i : Fin n, ∑ j : Fin n,
          (if i ≠ j ∧ ¬ G.Adj i j then ((D : ℝ)⁻¹ * (rowEntry A i.val j.val : ℝ)) ^ 2 else 0) =
        (∑ i : Fin n, ∑ j : Fin n,
          if i ≠ j ∧ ¬ G.Adj i j then (rowEntry A i.val j.val : ℝ) ^ 2 else 0) / (D : ℝ) ^ 2 := by
      simp only [mul_pow, inv_pow]
      have hite : ∀ i j : Fin n,
          (if i ≠ j ∧ ¬ G.Adj i j then ((D : ℝ) ^ 2)⁻¹ * (rowEntry A i.val j.val : ℝ) ^ 2 else 0) =
          ((D : ℝ) ^ 2)⁻¹ * (if i ≠ j ∧ ¬ G.Adj i j then (rowEntry A i.val j.val : ℝ) ^ 2 else 0) :=
        fun i j => by split_ifs <;> ring
      simp_rw [hite, ← Finset.mul_sum, div_eq_inv_mul]
    rw [h1, h2]
    ring
  have hmul : (4 * (n : ℝ) ^ 2 * (D : ℝ) ^ 2) * tardosScore G adj =
      4 * (n : ℝ) ^ 2 * ((D : ℝ) * (tableSum n A : ℝ) -
        (penaltyCoeff n : ℝ) * (nonEdgeSqSum n adj A : ℝ)) +
        (tableSum n adj : ℝ) * (D : ℝ) ^ 2 := by
    dsimp only [tardosScore]
    rw [hobj, ← he2]
    field_simp [hn_pos.ne', hDpos.ne']
  have hmul_rhs : (4 * (n : ℝ) ^ 2 * (D : ℝ) ^ 2) * ((k : ℝ) - 1 / 2) =
      (2 * (k : ℝ) - 1) * (2 * (n : ℝ) ^ 2 * (D : ℝ) ^ 2) := by ring
  have hk0 : k ≠ 0 := by omega
  have hnlt : ¬ n < k := by omega
  simp only [tardosCoreDecider, hk0, hnlt, ↓reduceIte, decide_eq_true_eq]
  rw [← mul_le_mul_iff_of_pos_left hscale_pos, hmul_rhs, hmul]
  dsimp only [A, D]
  exact_mod_cast Iff.rfl

private theorem tardosCoreDecider_mono {n k : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    {adj₁ adj₂ : List (List ℤ)}
    (h₁ : RepresentsGraph n adj₁ G₁) (h₂ : RepresentsGraph n adj₂ G₂)
    (hle : G₁ ≤ G₂) (hacc : tardosCoreDecider n k adj₁ = true) :
    tardosCoreDecider n k adj₂ = true := by
  classical
  by_cases hk0 : k = 0
  · simp [tardosCoreDecider, hk0]
  by_cases hkn : n < k
  · simp [tardosCoreDecider, hk0, hkn] at hacc
  by_cases hEq : G₁ = G₂
  · subst hEq
    have hadj_eq : adj₁ = adj₂ := eq_of_isTableShape_of_rowEntry_eq h₁.1 h₂.1 fun i hi j hj => by
      by_cases he : G₁.Adj ⟨i, hi⟩ ⟨j, hj⟩
      · rw [(h₁.2 ⟨i, hi⟩ ⟨j, hj⟩).1 he, (h₂.2 ⟨i, hi⟩ ⟨j, hj⟩).1 he]
      · rw [(h₁.2 ⟨i, hi⟩ ⟨j, hj⟩).2 he, (h₂.2 ⟨i, hi⟩ ⟨j, hj⟩).2 he]
    rwa [← hadj_eq]
  · have hn : 1 ≤ n := by omega
    rw [tardosCoreDecider_eq_true_iff (by omega) (by omega) G₁ h₁] at hacc
    rw [tardosCoreDecider_eq_true_iff (by omega) (by omega) G₂ h₂]
    obtain ⟨_, _, hobj1_le⟩ := fwFinalTable_spec hn G₁ h₁
    obtain ⟨_, hobj2_gt, _⟩ := fwFinalTable_spec hn G₂ h₂
    have htheta_le : penalizedTheta G₁ ≤ penalizedTheta G₂ := penalizedTheta_mono hle
    have hne : ∃ u v : Fin n, G₂.Adj u v ∧ ¬ G₁.Adj u v := by
      by_contra hall
      push Not at hall
      apply hEq
      ext u v
      exact ⟨fun h => hle h, fun h => hall u v h⟩
    obtain ⟨u, v, huv2, huv1⟩ := hne
    set E₁ := Finset.univ.filter fun p : Fin n × Fin n => G₁.Adj p.1 p.2
    set E₂ := Finset.univ.filter fun p : Fin n × Fin n => G₂.Adj p.1 p.2
    have hsub : E₁ ⊆ E₂ := fun p hp =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle (Finset.mem_filter.mp hp).2⟩
    have hpair_sub : ({(u, v), (v, u)} : Finset (Fin n × Fin n)) ⊆ E₂ \ E₁ := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv2⟩,
          fun h => huv1 (Finset.mem_filter.mp h).2⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv2.symm⟩,
          fun h => huv1 (Finset.mem_filter.mp h).2.symm⟩
    have hpair_card : ({(u, v), (v, u)} : Finset (Fin n × Fin n)).card = 2 := by
      rw [Finset.card_pair]
      intro h
      exact huv2.ne (Prod.mk.inj h).1
    have hE_diff : E₁.card + 2 ≤ E₂.card := by
      have h1 : 2 ≤ (E₂ \ E₁).card := hpair_card ▸ Finset.card_le_card hpair_sub
      finset_card
    have hE_diffR : ((E₁.card : ℝ) + 2) / (4 * (n : ℝ) ^ 2) ≤ (E₂.card : ℝ) / (4 * (n : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hE_diff) (by positivity)
    have hbonus : (E₁.card : ℝ) / (4 * (n : ℝ) ^ 2) + 1 / (2 * (n : ℝ) ^ 2) ≤
        (E₂.card : ℝ) / (4 * (n : ℝ) ^ 2) := by
      have h2eq : ((E₁.card : ℝ) + 2) / (4 * (n : ℝ) ^ 2) =
          (E₁.card : ℝ) / (4 * (n : ℝ) ^ 2) + 1 / (2 * (n : ℝ) ^ 2) := by
        have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
        field_simp [hn_ne]
        ring
      linarith
    dsimp only [tardosScore] at hacc ⊢
    linarith

private theorem tardosCoreDecider_of_isNClique {n k : ℕ} {G : SimpleGraph (Fin n)}
    {adj : List (List ℤ)} (hadj : RepresentsGraph n adj G)
    {S : Finset (Fin n)} (hS : G.IsNClique k S) :
    tardosCoreDecider n k adj = true := by
  classical
  by_cases hk0 : k = 0
  · simp [tardosCoreDecider, hk0]
  have hkn : k ≤ n := by
    rw [← hS.card_eq]
    exact (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  have hn : 1 ≤ n := by omega
  rw [tardosCoreDecider_eq_true_iff (by omega) hkn G hadj]
  obtain ⟨_, hobj_gt, _⟩ := fwFinalTable_spec hn G hadj
  have hcl : (k : ℝ) ≤ penalizedTheta G := clique_le_penalizedTheta ⟨S, hS⟩
  have h12 : 1 / (2 * (n : ℝ) ^ 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    cast_nlinarith
  have hbonus_nn : (0 : ℝ) ≤
      ((Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card : ℝ) / (4 * (n : ℝ) ^ 2) :=
    by positivity
  dsimp only [tardosScore]
  linarith

private theorem tardosCoreDecider_eq_false_of_colorable {n k : ℕ} (hk1 : 1 ≤ k)
    {G : SimpleGraph (Fin n)} {adj : List (List ℤ)}
    (hadj : RepresentsGraph n adj G) (hcol : G.Colorable (k - 1)) :
    tardosCoreDecider n k adj = false := by
  classical
  by_cases hkn : n < k
  · simp [tardosCoreDecider, show k ≠ 0 by omega, hkn]
  have hn : 1 ≤ n := by omega
  rw [Bool.eq_false_iff]
  intro hacc
  rw [tardosCoreDecider_eq_true_iff hk1 (by omega) G hadj] at hacc
  obtain ⟨_, _, hobj_le⟩ := fwFinalTable_spec hn G hadj
  have hth_le : penalizedTheta G ≤ ((k - 1 : ℕ) : ℝ) + 1 / 16 := penalizedTheta_le_colorable hcol
  have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk1, Nat.cast_one]
  have hE_le : (Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card ≤ n ^ 2 := by
    calc (Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card
        ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_filter_le _ _
      _ = n ^ 2 := by simp [sq]
  have hbonus_le :
      ((Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card : ℝ) /
        (4 * (n : ℝ) ^ 2) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    cast_linarith
  dsimp only [tardosScore] at hacc
  linarith

/-! ### 4. Native multi-tape `PolyTime` certificates for `tardosCoreDecider` -/

@[fun_prop]
private theorem computableInPolyTime_posDiv {α : Type} {encIn : α ↪ List Bool}
    {a b : α → ℤ} (ha : ComputableInPolyTime a encIn encIntBin)
    (hb : ComputableInPolyTime b encIn encIntBin) :
    ComputableInPolyTime (fun x => posDiv (a x) (b x)) encIn encIntBin := by
  have ha_abs : ComputableInPolyTime (fun x => (a x).natAbs) encIn encNat :=
    ComputableInPolyTime.intBin_natAbs.comp ha
  have hb_abs : ComputableInPolyTime (fun x => (b x).natAbs) encIn encNat :=
    ComputableInPolyTime.intBin_natAbs.comp hb
  have hq : ComputableInPolyTime (fun x => (((a x).natAbs / (b x).natAbs : ℕ) : ℤ))
      encIn encIntBin := by
    polytime
  have hmod0 : ComputableInPolyTime (fun x => decide ((a x).natAbs % (b x).natAbs = 0))
      encIn encBool := by
    polytime
  have hneg_branch : ComputableInPolyTime
      (fun x => if (a x).natAbs % (b x).natAbs = 0 then
          -(((a x).natAbs / (b x).natAbs : ℕ) : ℤ)
        else -(((a x).natAbs / (b x).natAbs : ℕ) : ℤ) - 1) encIn encIntBin := by
    have hnq := ComputableInPolyTime.intBin_neg.comp hq
    have hnq1 := ComputableInPolyTime.intBin_sub' hnq (ComputableInPolyTime.const 1)
    refine (hmod0.ite' hnq hnq1).of_enc_eq fun x => congrArg encIntBin ?_
    simp only [decide_eq_true_eq, Function.comp_apply]
  have hcond : ComputableInPolyTime (fun x => decide (a x < 0)) encIn encBool := by polytime
  refine (hcond.ite' hneg_branch hq).of_enc_eq fun x => congrArg encIntBin ?_
  simp only [posDiv, decide_eq_true_eq]

private theorem two_pow_powerSteps_le (n : ℕ) : 2 ^ powerSteps n ≤ 384 * n ^ 7 + 1 := by
  unfold powerSteps
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hm : 1 < 192 * n ^ 7 := by
      have : 1 ≤ n ^ 7 := one_le_pow₀ hn
      omega
    have hlt := Nat.pow_pred_clog_lt_self 2 hm
    rw [Nat.pred_eq_sub_one] at hlt
    have hc : 1 ≤ Nat.clog 2 (192 * n ^ 7) := Nat.clog_pos (by decide) hm
    have hpow : 2 ^ Nat.clog 2 (192 * n ^ 7) = 2 * 2 ^ (Nat.clog 2 (192 * n ^ 7) - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hc]
    omega

@[fun_prop]
private theorem computableInPolyTime_two_pow_powerSteps {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun x => 2 ^ powerSteps (n x)) encIn encUnary := by
  have hnB : ComputableInPolyTime n encIn encNat := ComputableInPolyTime.unary_to_binary.comp hn
  have hm : ComputableInPolyTime (fun x => 192 * (n x) ^ 7) encIn encNat := by polytime
  have hval : ComputableInPolyTime (fun x => 2 ^ powerSteps (n x)) encIn encNat :=
    ComputableInPolyTime.binary_two_pow.comp (ComputableInPolyTime.binary_clog_two.comp hm)
  have hbd : ComputableInPolyTime (fun x => 384 * (n x) ^ 7 + 1) encIn encUnary := by polytime
  exact ComputableInPolyTime.binary_to_unary_bounded hval hbd fun x => two_pow_powerSteps_le (n x)

@[fun_prop]
private theorem computableInPolyTime_fwDenom_int {α : Type} {encIn : α ↪ List Bool}
    {n t : α → ℕ} (hn : ComputableInPolyTime n encIn encUnary)
    (ht : ComputableInPolyTime t encIn encUnary) :
    ComputableInPolyTime (fun x => (fwDenom (n x) (t x) : ℤ)) encIn encIntBin := by
  have hnB : ComputableInPolyTime n encIn encNat := ComputableInPolyTime.unary_to_binary.comp hn
  have htB : ComputableInPolyTime t encIn encNat := ComputableInPolyTime.unary_to_binary.comp ht
  have hfw : ComputableInPolyTime (fun x => fwDenom (n x) (t x)) encIn encNat := by
    polytime [fwDenom, roundDenom, roundScale, triWeight]
  exact ComputableInPolyTime.intBin_natCast.comp hfw

@[fun_prop]
private theorem computableInPolyTime_shiftedGradTable {α : Type} {encIn : α ↪ List Bool}
    {n t : α → ℕ} {adj A : α → List (List ℤ)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hadj : ComputableInPolyTime adj encIn encIntTable)
    (ht : ComputableInPolyTime t encIn encUnary)
    (hA : ComputableInPolyTime A encIn encIntTable) :
    ComputableInPolyTime (fun x => shiftedGradTable (n x) (adj x) (t x) (A x))
      encIn encIntTable := by
  unfold shiftedGradTable
  refine computableInPolyTime_tabulateTable hn hn ?_
  have hn' : ComputableInPolyTime (fun q : TableIndex α => n q.ctx)
      (encProd (encProd encIn encUnary) encUnary) encUnary := by polytime
  have ht' : ComputableInPolyTime (fun q : TableIndex α => t q.ctx)
      (encProd (encProd encIn encUnary) encUnary) encUnary := by polytime
  have hD := computableInPolyTime_fwDenom_int hn' ht'
  have hnB := ComputableInPolyTime.unary_to_binary.comp hn'
  have hshift : ComputableInPolyTime (fun q : TableIndex α => (shiftCoeff (n q.ctx) : ℤ))
      (encProd (encProd encIn encUnary) encUnary) encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp (by polytime [shiftCoeff])
  have hpen : ComputableInPolyTime (fun q : TableIndex α => (penaltyCoeff (n q.ctx) : ℤ))
      (encProd (encProd encIn encUnary) encUnary) encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp (by polytime [penaltyCoeff])
  polytime

@[fun_prop]
private theorem computableInPolyTime_powerCols {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {B : α → List (List ℤ)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hB : ComputableInPolyTime B encIn encIntTable) :
    ComputableInPolyTime (fun x => powerCols (n x) (B x)) encIn encIntTable := by
  unfold powerCols
  refine ComputableInPolyTime.mapWithInput (by polytime) ?_
  exact IntTable.computableInPolyTime_powerColumn (hB.comp (by polytime))
    (computableInPolyTime_two_pow_powerSteps (hn.comp (by polytime))) (by polytime)

@[fun_prop]
private theorem computableInPolyTime_roundBaseTable {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {cols : α → List (List ℤ)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hcols : ComputableInPolyTime cols encIn encIntTable) :
    ComputableInPolyTime (fun x => roundBaseTable (n x) (cols x)) encIn encIntTable := by
  unfold roundBaseTable
  have htrP : ComputableInPolyTime
      (fun x => ((List.range (n x)).map fun i => rowEntry (cols x) i i).sum) encIn encIntBin :=
    ComputableInPolyTime.intBin_sum.comp
      (ComputableInPolyTime.mapWithInput (by polytime) (by polytime))
  refine computableInPolyTime_tabulateTable hn hn ?_
  have hn' : ComputableInPolyTime (fun q : TableIndex α => n q.ctx)
      (encProd (encProd encIn encUnary) encUnary) encUnary := by polytime
  have hnB := ComputableInPolyTime.unary_to_binary.comp hn'
  have hsc : ComputableInPolyTime (fun q : TableIndex α => (roundScale (n q.ctx) : ℤ))
      (encProd (encProd encIn encUnary) encUnary) encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp (by polytime [roundScale])
  have htr' := htrP.comp (by polytime : ComputableInPolyTime (fun q : TableIndex α => q.ctx)
      (encProd (encProd encIn encUnary) encUnary) encIn)
  have hdiv := computableInPolyTime_posDiv (ComputableInPolyTime.intBin_mul' hsc (by polytime)) htr'
  polytime

@[fun_prop]
private theorem computableInPolyTime_roundDenom_int {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun x => (roundDenom (n x) : ℤ)) encIn encIntBin := by
  have hnB := ComputableInPolyTime.unary_to_binary.comp hn
  exact ComputableInPolyTime.intBin_natCast.comp (by polytime [roundDenom, roundScale])

@[fun_prop]
private theorem computableInPolyTime_roundTable {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {cols : α → List (List ℤ)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hcols : ComputableInPolyTime cols encIn encIntTable) :
    ComputableInPolyTime (fun x => roundTable (n x) (cols x)) encIn encIntTable := by
  unfold roundTable
  have hbase := computableInPolyTime_roundBaseTable hn hcols
  have htrBase : ComputableInPolyTime
      (fun x => ((List.range (n x)).map fun i => rowEntry (roundBaseTable (n x) (cols x)) i i).sum)
      encIn encIntBin :=
    ComputableInPolyTime.intBin_sum.comp
      (ComputableInPolyTime.mapWithInput (by polytime) (by polytime))
  have hslack : ComputableInPolyTime
      (fun x => (roundDenom (n x) : ℤ) -
        ((List.range (n x)).map fun i => rowEntry (roundBaseTable (n x) (cols x)) i i).sum)
      encIn encIntBin := by polytime
  refine computableInPolyTime_tabulateTable hn hn ?_
  have hslack' := hslack.comp (by polytime : ComputableInPolyTime (fun q : TableIndex α => q.ctx)
      (encProd (encProd encIn encUnary) encUnary) encIn)
  have hbase' := hbase.comp (by polytime : ComputableInPolyTime (fun q : TableIndex α => q.ctx)
      (encProd (encProd encIn encUnary) encUnary) encIn)
  polytime

private theorem computableInPolyTime_fwStep :
    ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × (ℕ × List (List ℤ)) => fwStep p.1 p.2)
      (encProd (encProd encUnary encIntTable) (encProd encUnary encIntTable))
      (encProd encUnary encIntTable) := by
  unfold fwStep
  have hnext : ComputableInPolyTime
      (fun p : (ℕ × List (List ℤ)) × (ℕ × List (List ℤ)) =>
        tabulateTable p.1.1 p.1.1 fun i j =>
          rowEntry p.2.2 i j + ((p.1.1 * (p.2.1 + 2) : ℕ) : ℤ) *
            rowEntry (roundTable p.1.1 (powerCols p.1.1 (shiftedGradTable p.1.1 p.1.2 p.2.1 p.2.2)))
              i j)
      (encProd (encProd encUnary encIntTable) (encProd encUnary encIntTable)) encIntTable := by
    refine computableInPolyTime_tabulateTable (by polytime) (by polytime) ?_
    have hw : ComputableInPolyTime
        (fun q : TableIndex ((ℕ × List (List ℤ)) × (ℕ × List (List ℤ))) =>
          ((q.ctx.1.1 * (q.ctx.2.1 + 2) : ℕ) : ℤ))
        (encProd (encProd (encProd (encProd encUnary encIntTable) (encProd encUnary encIntTable))
          encUnary) encUnary) encIntBin :=
      ComputableInPolyTime.intBin_natCast_unary.comp (by polytime)
    polytime
  exact (by polytime : ComputableInPolyTime
      (fun p : (ℕ × List (List ℤ)) × (ℕ × List (List ℤ)) => p.2.1 + 1)
      (encProd (encProd encUnary encIntTable) (encProd encUnary encIntTable)) encUnary).prod hnext

private theorem length_encIntTable_le {n B : ℕ} {A : List (List ℤ)}
    (hshape : IsTableShape n n A) (hbound : ∀ i < n, ∀ j < n, (rowEntry A i j).natAbs.size ≤ B) :
    (encIntTable A).length ≤ n * (2 * (n * (2 * (B + 1) + 1)) + 1) := by
  refine length_encList_le (encList encIntBin) A (b := n * (2 * (B + 1) + 1)) (fun row hrow => ?_)
    |>.trans (by rw [hshape.1])
  refine length_encList_le encIntBin row (b := B + 1) (fun z hz => ?_)
    |>.trans (by rw [hshape.2 row hrow])
  obtain ⟨i, j, hi, hj, rfl⟩ := exists_rowEntry_eq_of_mem hrow hz
  rw [length_encIntBin]
  exact Nat.add_le_add_right (hbound i (hshape.1 ▸ hi) j (hshape.2 row hrow ▸ hj)) 1

private theorem size_fwDenom_le (n t : ℕ) (ht : t ≤ fwSteps n) :
    (fwDenom n t).size ≤ 22 * n + 30 := by
  have h1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have hrd : roundDenom n ≤ 2 ^ 9 * (2 ^ n) ^ 9 := by
    have h2 : n ^ 2 ≤ (n + 1) ^ 9 :=
      (Nat.pow_le_pow_left (Nat.le_succ n) 2).trans (Nat.pow_le_pow_right (by omega) (by decide))
    have h9 : n ^ 9 ≤ (n + 1) ^ 9 := Nat.pow_le_pow_left (Nat.le_succ n) 9
    calc roundDenom n = 384 * n ^ 9 + n ^ 2 := rfl
      _ ≤ 2 ^ 9 * (n + 1) ^ 9 := by omega
      _ ≤ 2 ^ 9 * (2 ^ n) ^ 9 := by gcongr
  have htri : triWeight t ≤ (2 ^ 10 * (2 ^ n) ^ 6) ^ 2 := by
    have hfw : fwSteps n + 2 ≤ 2 ^ 10 * (2 ^ n) ^ 6 := by
      have hge1 : 1 ≤ (n + 1) ^ 6 := one_le_pow₀ (by omega)
      have h6 : n ^ 6 ≤ (n + 1) ^ 6 := Nat.pow_le_pow_left (Nat.le_succ n) 6
      calc fwSteps n + 2 = 512 * n ^ 6 + 2 := rfl
        _ ≤ 2 ^ 10 * (n + 1) ^ 6 := by omega
        _ ≤ 2 ^ 10 * (2 ^ n) ^ 6 := by gcongr
    exact (Nat.div_le_self _ 2).trans (by nlinarith)
  rw [Nat.size_le]
  calc fwDenom n t = n * roundDenom n * triWeight t := rfl
    _ ≤ 2 ^ n * (2 ^ 9 * (2 ^ n) ^ 9) * (2 ^ 10 * (2 ^ n) ^ 6) ^ 2 := by gcongr; omega
    _ = 2 ^ (22 * n + 29) := by ring
    _ < 2 ^ (22 * n + 30) := Nat.pow_lt_pow_right (by decide) (by omega)

/-- Uniform `PolyTime` certificate for `tardosCoreDecider` whenever every input's adjacency table
represents a simple graph on `Fin (n x)`. -/
private theorem computableInPolyTime_tardosCoreDecider {α : Type} {encIn : α ↪ List Bool}
    {n k : α → ℕ} {adj : α → List (List ℤ)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hk : ComputableInPolyTime k encIn encNat)
    (hadj : ComputableInPolyTime adj encIn encIntTable)
    (hrep : ∀ x, 1 ≤ n x → ∃ G : SimpleGraph (Fin (n x)), RepresentsGraph (n x) (adj x) G) :
    ComputableInPolyTime (fun x => tardosCoreDecider (n x) (k x) (adj x)) encIn encBool := by
  have hfw : ComputableInPolyTime (fun x => fwFinalTable (n x) (adj x)) encIn encIntTable := by
    unfold fwFinalTable
    have hcount : ComputableInPolyTime (fun x => fwSteps (n x)) encIn encUnary := by
      polytime [fwSteps]
    have hinit : ComputableInPolyTime (fun x => (0, initTable (n x))) encIn
        (encProd encUnary encIntTable) :=
      (ComputableInPolyTime.const 0).prod (computableInPolyTime_tabulateTable hn hn (by polytime))
    have hnBound := hn.polyBounded
    have hiter := ComputableInPolyTime.iterateWith (encPar := encProd encUnary encIntTable)
      (encState := encProd encUnary encIntTable)
      (hn.prod hadj) hcount hinit computableInPolyTime_fwStep
      (bound := fun x =>
        2 * (fwSteps (n x) + 1) + 2 * (n x * (2 * (n x * (2 * (22 * n x + 31) + 1)) + 1)) + 2)
      (by
        unfold fwSteps
        growth_poly [hnBound])
      (fun x i hi => by
        rcases Nat.eq_zero_or_pos (n x) with hn0 | hn1
        · have hi0 : i = 0 := by simp [fwSteps, hn0] at hi; omega
          subst hi0
          simp [initTable, tabulateTable, encProd, encList, fwSteps, hn0]
        · obtain ⟨G, hG⟩ := hrep x hn1
          obtain ⟨ht1, hshape, _, hbound⟩ := fwIter_invariant hn1 G hG i
          set st := (fwStep (n x, adj x))^[i] (0, initTable (n x))
          have hlen_st : (encProd encUnary encIntTable st).length ≤
              2 * st.1 + 1 + (encIntTable st.2).length := by
            rw [length_encProd]
            have hu : (encUnary st.1).length = st.1 := List.length_replicate
            omega
          have htab_le : (encIntTable st.2).length ≤
              n x * (2 * (n x * (2 * (22 * n x + 31) + 1)) + 1) := by
            refine length_encIntTable_le hshape fun r hr c hc => ?_
            have habs : (rowEntry st.2 r c).natAbs ≤ fwDenom (n x) i :=
              Int.ofNat_le.mp (by rw [Int.natCast_natAbs]; exact hbound r hr c hc)
            exact (Nat.size_le_size habs).trans ((size_fwDenom_le (n x) i hi).trans (by omega))
          rw [ht1] at hlen_st
          omega)
    exact (ComputableInPolyTime.snd encUnary encIntTable).comp hiter
  have htableSum : ∀ {f : α → List (List ℤ)},
      ComputableInPolyTime f encIn encIntTable →
      ComputableInPolyTime (fun x => tableSum (n x) (f x)) encIn encIntBin := fun hf => by
    unfold tableSum
    refine ComputableInPolyTime.intBin_sum.comp (ComputableInPolyTime.mapWithInput (by polytime) ?_)
    refine ComputableInPolyTime.intBin_sum.comp (ComputableInPolyTime.mapWithInput (by polytime) ?_)
    polytime
  have hsumAll := htableSum hfw
  have he2 := htableSum hadj
  have hnonEdge : ComputableInPolyTime
      (fun x => nonEdgeSqSum (n x) (adj x) (fwFinalTable (n x) (adj x))) encIn encIntBin := by
    have hgen : ∀ {A : α → List (List ℤ)},
        ComputableInPolyTime A encIn encIntTable →
        ComputableInPolyTime (fun x => nonEdgeSqSum (n x) (adj x) (A x)) encIn encIntBin :=
      fun hA => by
        unfold nonEdgeSqSum
        have hrange1 :
            ComputableInPolyTime (fun x => List.range (n x)) encIn (encList encUnary) := by
          polytime
        refine ComputableInPolyTime.intBin_sum.comp (ComputableInPolyTime.mapWithInput hrange1 ?_)
        have hrange2 : ComputableInPolyTime (fun p : α × ℕ => List.range (n p.1))
            (encProd encIn encUnary) (encList encUnary) := by polytime
        refine ComputableInPolyTime.intBin_sum.comp (ComputableInPolyTime.mapWithInput hrange2 ?_)
        polytime
    exact hgen hfw
  have hD : ComputableInPolyTime (fun x => (fwDenom (n x) (fwSteps (n x)) : ℤ)) encIn encIntBin :=
    computableInPolyTime_fwDenom_int hn (by polytime [fwSteps])
  have hpen : ComputableInPolyTime (fun x => (penaltyCoeff (n x) : ℤ)) encIn encIntBin := by
    have hnB := ComputableInPolyTime.unary_to_binary.comp hn
    exact ComputableInPolyTime.intBin_natCast.comp (by polytime [penaltyCoeff])
  have hnZ : ComputableInPolyTime (fun x => (n x : ℤ)) encIn encIntBin :=
    ComputableInPolyTime.intBin_natCast_unary.comp hn
  have hkZ : ComputableInPolyTime (fun x => (k x : ℤ)) encIn encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp hk
  have hmain : ComputableInPolyTime
      (fun x => decide
        ((2 * (k x : ℤ) - 1) * (2 * (n x : ℤ) ^ 2 * (fwDenom (n x) (fwSteps (n x)) : ℤ) ^ 2) ≤
          4 * (n x : ℤ) ^ 2 *
            ((fwDenom (n x) (fwSteps (n x)) : ℤ) * tableSum (n x) (fwFinalTable (n x) (adj x)) -
              (penaltyCoeff (n x) : ℤ) *
                nonEdgeSqSum (n x) (adj x) (fwFinalTable (n x) (adj x))) +
            tableSum (n x) (adj x) * (fwDenom (n x) (fwSteps (n x)) : ℤ) ^ 2))
      encIn encBool := by
    polytime
  have hk0 : ComputableInPolyTime (fun x => decide (k x = 0)) encIn encBool := by polytime
  have hnlt : ComputableInPolyTime (fun x => decide (n x < k x)) encIn encBool := by
    have hnB := ComputableInPolyTime.unary_to_binary.comp hn
    polytime
  refine (hk0.ite' (ComputableInPolyTime.const true)
    (hnlt.ite' (ComputableInPolyTime.const false) hmain)).of_enc_eq fun x => congrArg encBool ?_
  simp only [tardosCoreDecider, decide_eq_true_eq]

/-! ### 5. Explicit monotone language in `P encBits \ MonotonePPoly` -/

/-- Computable triangular edge index for an unordered pair of distinct vertices:
`j * (j - 1) / 2 + i` when `i < j`, symmetric in `(i, j)`. -/
@[expose] def triEdgeIdx (i j : ℕ) : ℕ :=
  if i < j then j * (j - 1) / 2 + i
  else if j < i then i * (i - 1) / 2 + j
  else 0

private theorem triEdgeIdx_comm (i j : ℕ) : triEdgeIdx i j = triEdgeIdx j i := by
  unfold triEdgeIdx
  split_ifs <;> omega

private theorem tri_lt_of_lt {a b d : ℕ} (hab : a < b) (hbd : b < d) :
    b * (b - 1) / 2 + a < d * (d - 1) / 2 := by
  have h1 : b * (b - 1) + 2 * a < b * (b + 1) := by
    cases b with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      nlinarith
  have h2 : b * (b + 1) ≤ d * (d - 1) := by
    cases d with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      nlinarith
  have he1 : 2 ∣ b * (b - 1) := (Nat.even_mul_pred_self b).two_dvd
  have he2 : 2 ∣ d * (d - 1) := (Nat.even_mul_pred_self d).two_dvd
  omega

private theorem triEdgeIdx_lt {n i j : ℕ} (hi : i < n) (hj : j < n) (hne : i ≠ j) :
    triEdgeIdx i j < n.choose 2 := by
  rw [Nat.choose_two_right]
  unfold triEdgeIdx
  split_ifs with h1 h2
  · exact tri_lt_of_lt h1 hj
  · exact tri_lt_of_lt h2 hi
  · omega

private theorem triEdgeIdx_injective {i₁ j₁ i₂ j₂ : ℕ} (h1 : i₁ < j₁) (h2 : i₂ < j₂)
    (heq : triEdgeIdx i₁ j₁ = triEdgeIdx i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  simp only [triEdgeIdx, h1, h2, ↓reduceIte] at heq
  have hj : j₁ = j₂ := by
    rcases lt_trichotomy j₁ j₂ with hlt1 | rfl | hgt1
    · exact absurd heq (lt_of_lt_of_le (tri_lt_of_lt h1 hlt1) (Nat.le_add_right _ _)).ne
    · rfl
    · exact absurd heq.symm (lt_of_lt_of_le (tri_lt_of_lt h2 hgt1) (Nat.le_add_right _ _)).ne
  subst hj
  omega

/-- Bijection between unordered distinct vertex pairs `Edge n` and `Fin (n.choose 2)` via
`triEdgeIdx`. -/
private noncomputable def triEdgeEquiv (n : ℕ) : Edge n ≃ Fin (n.choose 2) :=
  Equiv.ofBijective
    (fun e =>
      ⟨e.val.lift ⟨fun u v => triEdgeIdx u.val v.val, fun u v => triEdgeIdx_comm u.val v.val⟩, by
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | mk u v =>
          have hne : u.val ≠ v.val := fun h => he (by simp [Fin.ext h])
          exact triEdgeIdx_lt u.isLt v.isLt hne⟩)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun e₁ e₂ heq => by
          rcases e₁ with ⟨e₁, he₁⟩
          rcases e₂ with ⟨e₂, he₂⟩
          induction e₁ using Sym2.ind with
          | mk u₁ v₁ =>
            induction e₂ using Sym2.ind with
            | mk u₂ v₂ =>
              have hval : triEdgeIdx u₁.val v₁.val = triEdgeIdx u₂.val v₂.val :=
                congrArg Fin.val heq
              have hne1 : u₁.val ≠ v₁.val := fun h => he₁ (by simp [Fin.ext h])
              have hne2 : u₂.val ≠ v₂.val := fun h => he₂ (by simp [Fin.ext h])
              rcases lt_or_gt_of_ne hne1 with h1 | h1 <;>
                rcases lt_or_gt_of_ne hne2 with h2 | h2
              · obtain ⟨hu, hv⟩ := triEdgeIdx_injective h1 h2 hval
                exact Subtype.ext (by dsimp only; rw [Fin.ext hu, Fin.ext hv])
              · rw [triEdgeIdx_comm u₂.val v₂.val] at hval
                obtain ⟨hu, hv⟩ := triEdgeIdx_injective h1 h2 hval
                exact Subtype.ext (by dsimp only; rw [Fin.ext hu, Fin.ext hv, Sym2.eq_swap])
              · rw [triEdgeIdx_comm u₁.val v₁.val] at hval
                obtain ⟨hu, hv⟩ := triEdgeIdx_injective h1 h2 hval
                exact Subtype.ext (by dsimp only; rw [Fin.ext hu, Fin.ext hv, Sym2.eq_swap])
              · rw [triEdgeIdx_comm u₁.val v₁.val, triEdgeIdx_comm u₂.val v₂.val] at hval
                obtain ⟨hu, hv⟩ := triEdgeIdx_injective h1 h2 hval
                exact Subtype.ext (by dsimp only; rw [Fin.ext hu, Fin.ext hv]),
        by rw [Fintype.card_fin]; exact edgeCount_eq_choose n⟩)

private theorem triEdgeEquiv_edge {n : ℕ} {u v : Fin n} (h : u ≠ v) :
    (triEdgeEquiv n (edge h)).val = triEdgeIdx u.val v.val := rfl

/-- Recover `n` from `m = n.choose 2`: `(2 * n.choose 2).sqrt + 1 = n` for every `n ≥ 1`. -/
private theorem sqrt_two_mul_choose_two_add_one {n : ℕ} (hn : 1 ≤ n) :
    (2 * n.choose 2).sqrt + 1 = n := by
  have h2 : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  rw [h2]
  have hsq : (n * (n - 1)).sqrt = n - 1 := by
    cases n with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      exact le_antisymm
        (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by nlinarith)))
        (Nat.le_sqrt.mpr (by nlinarith))
  omega

/-- Executable `n × n` `0/1` adjacency table decoded from an edge bit word `w : List Bool` via
`triEdgeIdx`. -/
private def wordAdjTable (n : ℕ) (w : List Bool) : List (List ℤ) :=
  tabulateTable n n fun i j =>
    if decide (i ≠ j) && w.getD (triEdgeIdx i j) false then 1 else 0

/-- Simple graph on `Fin n` decoded from an edge bit word `w : List Bool` via `triEdgeIdx`. -/
@[expose] def wordGraph (n : ℕ) (w : List Bool) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ w.getD (triEdgeIdx u.val v.val) false = true
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by rwa [triEdgeIdx_comm]⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

private theorem representsGraph_wordAdjTable (n : ℕ) (w : List Bool) :
    RepresentsGraph n (wordAdjTable n w) (wordGraph n w) := by
  refine ⟨isTableShape_tabulateTable n n _, fun i j => ?_⟩
  simp only [wordAdjTable, rowEntry_tabulateTable_of_lt _ i.isLt j.isLt, wordGraph,
    Bool.and_eq_true, decide_eq_true_eq, ne_eq, Fin.ext_iff, List.getD_eq_getElem?_getD]
  constructor <;> intro h <;> simp [h]

/-- Executable polynomial-time decider for `tardosLang`. -/
private def tardosLangDecider (w : List Bool) : Bool :=
  let m := w.length
  let n := (2 * m).sqrt + 1
  if decide (2 ≤ n) && decide (n * (n - 1) / 2 = m) then
    tardosCoreDecider n (n.sqrt + 1) (wordAdjTable n w)
  else
    false

/-- **Tardos's explicit monotone language in `P \ mP/poly`** [Tardos1988]: on bit strings of
length `m = n.choose 2` (`n ≥ 2`), interprets the input as a simple graph on `Fin n` via
`triEdgeIdx` and runs the polynomial-time integer Frank–Wolfe clique–coloring separator at
threshold `k = n.sqrt + 1`; rejects all other lengths. -/
def tardosLang : Language Bool :=
  {w | tardosLangDecider w = true}

private theorem mem_tardosLang_iff_of_length {n : ℕ} (hn : 2 ≤ n) {w : List Bool}
    (hw : w.length = n.choose 2) :
    w ∈ tardosLang ↔ tardosCoreDecider n (n.sqrt + 1) (wordAdjTable n w) = true := by
  have hrec : (2 * w.length).sqrt + 1 = n := by
    rw [hw]
    exact sqrt_two_mul_choose_two_add_one (by omega)
  have hlen : n * (n - 1) / 2 = w.length := by
    rw [hw, Nat.choose_two_right]
  change tardosLangDecider w = true ↔ _
  simp only [tardosLangDecider, hrec, hn, hlen, decide_true, Bool.and_self, ↓reduceIte]

/-- Every length slice of `tardosLang` is a monotone Boolean function. -/
theorem monotone_slice_tardosLang (m : ℕ) : Monotone (tardosLang.slice m) := by
  intro x y hxy
  cases hx : tardosLang.slice m x
  · exact Bool.false_le _
  · have hy : tardosLang.slice m y = true := by
      rw [Language.slice_eq_true_iff] at hx ⊢
      change tardosLangDecider (List.ofFn x) = true at hx
      change tardosLangDecider (List.ofFn y) = true
      set n := (2 * m).sqrt + 1
      have hlx : (List.ofFn x).length = m := List.length_ofFn
      have hly : (List.ofFn y).length = m := List.length_ofFn
      simp only [tardosLangDecider, hlx, hly] at hx ⊢
      split_ifs at hx ⊢ with hc
      · refine tardosCoreDecider_mono (representsGraph_wordAdjTable n (List.ofFn x))
          (representsGraph_wordAdjTable n (List.ofFn y)) ?_ hx
        intro u v ⟨hne, hbit⟩
        refine ⟨hne, ?_⟩
        have hidx : triEdgeIdx u.val v.val < m := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          exact (triEdgeIdx_lt u.isLt v.isLt (fun h => hne (Fin.ext h))).trans_eq
            (by rw [Nat.choose_two_right]; exact hc.2)
        simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hidx, ↓reduceDIte,
          Option.getD_some] at hbit ⊢
        exact hxy ⟨triEdgeIdx u.val v.val, hidx⟩ hbit
    rw [hy]

/-- **Clique acceptance for `tardosLang`**: if the graph decoded from an `n.choose 2`-bit word `w`
(`n ≥ 2`) contains an `(n.sqrt + 1)`-clique, then `w ∈ tardosLang`. -/
theorem tardosLang_of_isNClique {n : ℕ} (hn : 2 ≤ n) {w : List Bool} (hw : w.length = n.choose 2)
    {S : Finset (Fin n)} (hS : (wordGraph n w).IsNClique (n.sqrt + 1) S) :
    w ∈ tardosLang := by
  rw [mem_tardosLang_iff_of_length hn hw]
  exact tardosCoreDecider_of_isNClique (representsGraph_wordAdjTable n w) hS

/-- **Coloring rejection for `tardosLang`**: if the graph decoded from an `n.choose 2`-bit word `w`
(`n ≥ 2`) is `n.sqrt`-colorable, then `w ∉ tardosLang`. -/
theorem tardosLang_notMem_of_colorable {n : ℕ} (hn : 2 ≤ n) {w : List Bool}
    (hw : w.length = n.choose 2) (hcol : (wordGraph n w).Colorable n.sqrt) :
    w ∉ tardosLang := by
  rw [mem_tardosLang_iff_of_length hn hw]
  have hf := tardosCoreDecider_eq_false_of_colorable (k := n.sqrt + 1) (by omega)
    (representsGraph_wordAdjTable n w) (by simpa using hcol)
  rw [hf]
  decide

@[fun_prop]
private theorem computableInPolyTime_triEdgeIdx {α : Type} {encIn : α ↪ List Bool}
    {i j : α → ℕ} (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => triEdgeIdx (i x) (j x)) encIn encUnary := by
  unfold triEdgeIdx
  have hhalf : ∀ (a b : α → ℕ), ComputableInPolyTime a encIn encUnary →
      ComputableInPolyTime b encIn encUnary →
      ComputableInPolyTime (fun x => b x * (b x - 1) / 2 + a x) encIn encUnary :=
    fun a b ha hb => by
      have haB := ComputableInPolyTime.unary_to_binary.comp ha
      have hbB := ComputableInPolyTime.unary_to_binary.comp hb
      have hval : ComputableInPolyTime (fun x => b x * (b x - 1) / 2 + a x) encIn encNat := by
        polytime
      exact ComputableInPolyTime.binary_to_unary_bounded hval (by polytime :
          ComputableInPolyTime (fun x => b x * b x + a x) encIn encUnary)
        fun x => Nat.add_le_add_right
          ((Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))) _
  have h1 := hhalf i j hi hj
  have h2 := hhalf j i hj hi
  polytime

/-- **`tardosLang ∈ P encBits`**: the monotone language `tardosLang` is decided in native
multi-tape polynomial time. -/
theorem tardosLang_mem_P : (tardosLang : Set (List Bool)) ∈ P encBits := by
  refine ⟨tardosLangDecider, ?_, fun _ => Iff.rfl⟩
  have hmU : ComputableInPolyTime (fun w : List Bool => w.length) encBits encUnary :=
    ComputableInPolyTime.length_bits
  have hmB : ComputableInPolyTime (fun w : List Bool => w.length) encBits encNat :=
    ComputableInPolyTime.unary_to_binary.comp hmU
  have hnB : ComputableInPolyTime (fun w : List Bool => (2 * w.length).sqrt + 1)
      encBits encNat := by
    have h2m : ComputableInPolyTime (fun w : List Bool => 2 * w.length) encBits encNat := by
      polytime
    have hsq := ComputableInPolyTime.binary_sqrt.comp h2m
    polytime
  have hnU : ComputableInPolyTime (fun w : List Bool => (2 * w.length).sqrt + 1)
      encBits encUnary :=
    ComputableInPolyTime.binary_to_unary_bounded hnB (by polytime : ComputableInPolyTime
        (fun w : List Bool => 2 * w.length + 1) encBits encUnary)
      fun w => Nat.add_le_add_right (Nat.sqrt_le_self _) 1
  have hkB : ComputableInPolyTime (fun w : List Bool => ((2 * w.length).sqrt + 1).sqrt + 1)
      encBits encNat := by
    have hsq := ComputableInPolyTime.binary_sqrt.comp hnB
    polytime
  have hadj : ComputableInPolyTime
      (fun w : List Bool => wordAdjTable ((2 * w.length).sqrt + 1) w) encBits encIntTable := by
    unfold wordAdjTable
    refine computableInPolyTime_tabulateTable hnU hnU ?_
    have hidx : ComputableInPolyTime
        (fun q : TableIndex (List Bool) => triEdgeIdx q.row q.col)
        (encProd (encProd encBits encUnary) encUnary) encUnary :=
      computableInPolyTime_triEdgeIdx (by polytime) (by polytime)
    have hbit : ComputableInPolyTime
        (fun q : TableIndex (List Bool) => q.ctx.getD (triEdgeIdx q.row q.col) false)
        (encProd (encProd encBits encUnary) encUnary) encBool :=
      ComputableInPolyTime.bitsGetDWithInput (by polytime :
          ComputableInPolyTime (fun q : TableIndex (List Bool) => q.ctx)
            (encProd (encProd encBits encUnary) encUnary) encBits) hidx false
    polytime
  have hcore := computableInPolyTime_tardosCoreDecider hnU hkB hadj fun w _ =>
    ⟨wordGraph _ w, representsGraph_wordAdjTable _ w⟩
  have hcond : ComputableInPolyTime
      (fun w : List Bool =>
        decide (2 ≤ (2 * w.length).sqrt + 1) &&
          decide (((2 * w.length).sqrt + 1) * (((2 * w.length).sqrt + 1) - 1) / 2 = w.length))
      encBits encBool := by
    polytime
  refine (hcond.ite' hcore (ComputableInPolyTime.const false)).of_enc_eq fun w =>
    congrArg encBool ?_
  rfl

/-- **Exponential monotone circuit lower bound for `tardosLang`** [Tardos1988], [AlonBoppana1987]:
for every `n ≥ 2 ^ 40`, every fan-in-two monotone circuit computing `tardosLang.slice (n.choose 2)`
has strictly more than `2 ^ (n.sqrt.sqrt / 2)` gates. -/
theorem two_pow_lt_size_tardosLang {n : ℕ} (hn : 2 ^ 40 ≤ n)
    {C : Circuit signature (n.choose 2) 1}
    (hC : C.Computes interpretation (single (tardosLang.slice (n.choose 2)))) :
    2 ^ (n.sqrt.sqrt / 2) < C.size := by
  let π : Fin (n.choose 2) → Fin (edgeCount n) :=
    fun i => edgeEquiv n ((triEdgeEquiv n).symm i)
  let C' : Circuit signature (edgeCount n) 1 := C.mapInputs π
  have hgraph_eq (x : Fin (edgeCount n) → Bool) :
      wordGraph n (List.ofFn (x ∘ π)) = graph x := by
    ext u v
    by_cases huv : u = v
    · subst huv
      simp [wordGraph]
    · rw [graph_adj huv]
      have hlt : triEdgeIdx u.val v.val < n.choose 2 :=
        triEdgeIdx_lt u.isLt v.isLt (fun h => huv (Fin.ext h))
      have hπ : π ⟨triEdgeIdx u.val v.val, hlt⟩ = edgeEquiv n (edge huv) := by
        dsimp only [π]
        congr 1
        apply (triEdgeEquiv n).injective
        rw [Equiv.apply_symm_apply]
        exact Fin.ext (triEdgeEquiv_edge huv).symm
      simp only [wordGraph, huv, ne_eq, not_false_eq_true, true_and,
        List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some,
        Function.comp_apply, hπ]
  have hsep : Clique.Separates (n.sqrt + 1) n.sqrt fun x => C'.eval interpretation x 0 := by
    refine ⟨fun x hcl => ?_, fun x hcol => ?_⟩
    · obtain ⟨S, hS⟩ := clique_eq_true_iff.mp hcl
      have heval : C'.eval interpretation x 0 = tardosLang.slice (n.choose 2) (x ∘ π) := by
        simpa only [C', Circuit.eval_mapInputs, single] using congrFun (hC (x ∘ π)) 0
      dsimp only
      rw [heval, Language.slice_eq_true_iff]
      exact tardosLang_of_isNClique (by omega) List.length_ofFn (hgraph_eq x ▸ hS)
    · have heval : C'.eval interpretation x 0 = tardosLang.slice (n.choose 2) (x ∘ π) := by
        simpa only [C', Circuit.eval_mapInputs, single] using congrFun (hC (x ∘ π)) 0
      dsimp only
      rw [heval, Bool.eq_false_iff, ne_eq, Language.slice_eq_true_iff]
      exact tardosLang_notMem_of_colorable (by omega) List.length_ofFn (hgraph_eq x ▸ hcol)
  exact two_pow_lt_size_of_separates_sqrt hn (Nat.lt_succ_self _) (by omega) hsep

private theorem sq_le_two_pow_of_four_le {t : ℕ} (ht : 4 ≤ t) : t ^ 2 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    have h1 : (t + 1) ^ 2 ≤ 2 * t ^ 2 := by nlinarith
    rw [pow_succ 2 t]
    omega

/-- **`tardosLang ∉ MonotonePPoly`** [Tardos1988]: no polynomial-size family of fan-in-two
monotone circuits decides `tardosLang`. -/
theorem tardosLang_notMem_MonotonePPoly : tardosLang ∉ MonotonePPoly := by
  rintro ⟨s, ⟨d, hd⟩, hC⟩
  rw [Filter.EventuallyLE, Filter.eventually_atTop] at hd
  obtain ⟨M, hM⟩ := hd
  let r : ℕ := max 10 (max M (8 * d + 5))
  let n : ℕ := 2 ^ (4 * r)
  have hr10 : 10 ≤ r := le_max_left _ _
  have hrM : M ≤ r := (le_max_left _ _).trans (le_max_right _ _)
  have hrd : 8 * d + 5 ≤ r := (le_max_right _ _).trans (le_max_right _ _)
  have hn40 : 2 ^ 40 ≤ n := Nat.pow_le_pow_right (by decide) (by omega)
  have hsqrt1 : n.sqrt = 2 ^ (2 * r) := by
    have hsq : n = 2 ^ (2 * r) * 2 ^ (2 * r) := by
      dsimp only [n]
      rw [← pow_add]
      congr 1
      omega
    rw [hsq, Nat.sqrt_eq]
  have hsqrt2 : n.sqrt.sqrt = 2 ^ r := by
    rw [hsqrt1]
    have hsq : 2 ^ (2 * r) = 2 ^ r * 2 ^ r := by
      rw [← pow_add]
      congr 1
      omega
    rw [hsq, Nat.sqrt_eq]
  have hhalf : n.sqrt.sqrt / 2 = 2 ^ (r - 1) := by
    have hpow : 2 ^ r = 2 ^ (r - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hsqrt2, hpow]
    exact Nat.mul_div_cancel _ (by decide)
  obtain ⟨C, hCc, hCs⟩ := hC (n.choose 2)
  have hlb : 2 ^ (2 ^ (r - 1)) < C.size := by
    simpa only [hhalf] using two_pow_lt_size_tardosLang hn40 hCc
  have hM_le : M ≤ n.choose 2 := by
    have h4 : 4 ≤ n := le_trans (by decide : 4 ≤ 2 ^ 40) hn40
    have hle : n ≤ n.choose 2 := by
      rw [Nat.choose_two_right]
      have hsub : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
      have : 2 * n ≤ n * (n - 1) := by nlinarith
      omega
    have hrn : r ≤ n := (Nat.lt_two_pow_self (n := r)).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have hch_le : n.choose 2 ≤ 2 ^ (8 * r) := by
    rw [Nat.choose_two_right]
    calc n * (n - 1) / 2 ≤ n * n :=
          (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left n (Nat.sub_le _ _))
      _ = 2 ^ (8 * r) := by
          dsimp only [n]
          rw [← pow_add]
          congr 1
          omega
  have hub : C.size ≤ 2 ^ (8 * d * r) := by
    calc C.size ≤ s (n.choose 2) := hCs
      _ ≤ (n.choose 2) ^ d := hM _ hM_le
      _ ≤ (2 ^ (8 * r)) ^ d := Nat.pow_le_pow_left hch_le d
      _ = 2 ^ (8 * d * r) := by
          rw [← pow_mul]
          congr 1
          ring
  have hexp_lt : 2 ^ (r - 1) < 8 * d * r :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hlb.trans_le hub)
  have hsq : (r - 1) ^ 2 ≤ 2 ^ (r - 1) := sq_le_two_pow_of_four_le (by omega)
  have hrsub : r - 1 + 1 = r := Nat.sub_add_cancel (by omega)
  have hdom : 8 * d * r ≤ (r - 1) ^ 2 := by nlinarith
  omega

/-- **É. Tardos's exponential separation between monotone circuits and `P`**
[Tardos1988, pp. 141–142]: there exists a language `L : Language Bool` whose every length slice is
monotone, which lies in `P encBits`, whose slice at every input length `N = n.choose 2`
(`n ≥ 2 ^ 40`) requires more than `2 ^ (n.sqrt.sqrt / 2)` (`= 2 ^ Ω(N ^ (1 / 8))`) fan-in-two
monotone gates, and which consequently does not lie in `MonotonePPoly`. -/
theorem exists_monotone_in_P_exponential_size :
    ∃ L : Language Bool,
      (∀ m : ℕ, Monotone (L.slice m)) ∧
      (L : Set (List Bool)) ∈ P encBits ∧
      (∀ n : ℕ, 2 ^ 40 ≤ n → ∀ C : Circuit signature (n.choose 2) 1,
        C.Computes interpretation (single (L.slice (n.choose 2))) →
        2 ^ (n.sqrt.sqrt / 2) < C.size) ∧
      L ∉ MonotonePPoly :=
  ⟨tardosLang, monotone_slice_tardosLang, tardosLang_mem_P,
    fun _ hn _ hC => two_pow_lt_size_tardosLang hn hC, tardosLang_notMem_MonotonePPoly⟩

/-! ### 6. Clique-instance monotone polynomial-time separator -/

/-- Simple graph on `Fin G.distinctVertices.length` induced by `G.toSimpleGraph`. -/
private def finGraph (G : Graph) : SimpleGraph (Fin G.distinctVertices.length) :=
  SimpleGraph.comap (fun i => G.distinctVertices.getD i.val 0) G.toSimpleGraph

/-- Executable `0/1` adjacency table for a `Cslib.Complexity.Graph` on its deduplicated vertices. -/
private def graphAdjTable (G : Graph) : List (List ℤ) :=
  let V := G.distinctVertices
  let n := V.length
  tabulateTable n n fun i j =>
    if decide (i ≠ j) && G.adjBool (V.getD i 0) (V.getD j 0) then 1 else 0

private theorem representsGraph_graphAdjTable (G : Graph) :
    RepresentsGraph G.distinctVertices.length (graphAdjTable G) (finGraph G) := by
  refine ⟨isTableShape_tabulateTable _ _ _, fun i j => ?_⟩
  simp only [graphAdjTable, rowEntry_tabulateTable_of_lt _ i.isLt j.isLt]
  have hiff : (decide (i.val ≠ j.val) &&
      G.adjBool (G.distinctVertices.getD i.val 0) (G.distinctVertices.getD j.val 0)) = true ↔
      (finGraph G).Adj i j := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff, finGraph,
      SimpleGraph.comap_adj]
    exact ⟨fun h => h.2,
      fun h => ⟨fun heq => h.ne (congrArg (fun t => G.distinctVertices.getD t 0) heq), h⟩⟩
  constructor
  · intro h
    simp only [hiff.mpr h, ↓reduceIte]
  · intro h
    have hf : (decide (i.val ≠ j.val) &&
        G.adjBool (G.distinctVertices.getD i.val 0) (G.distinctVertices.getD j.val 0)) = false :=
      Bool.eq_false_iff.mpr (mt hiff.mp h)
    simp only [hf, Bool.false_eq_true, ↓reduceIte]

private def cliqueInstanceDecider (x : CliqueInstance) : Bool :=
  tardosCoreDecider x.graph.distinctVertices.length x.m (graphAdjTable x.graph)

/-- **Tardos's Theorem (1988) in `CliqueInstance` form** [Tardos1988, pp. 141–142]: there exists
a decision problem `T ⊆ CliqueInstance` in `Cslib.Complexity.P encCliqueInstance` that is monotone
under edge addition on any fixed declared vertex list, accepts every `(G, k) ∈ Clique`, and
rejects every `(G, k)` (`k ≥ 1`) whose induced graph is `(k - 1)`-colorable. -/
theorem tardos_monotone_clique_coloring_in_P :
    ∃ T : Set CliqueInstance,
      T ∈ P encCliqueInstance ∧
      (∀ G₁ G₂ : Graph, ∀ k : ℕ,
        G₁.vertices = G₂.vertices →
        (∀ u ∈ G₁.vertices, ∀ v ∈ G₁.vertices,
          G₁.toSimpleGraph.Adj u v → G₂.toSimpleGraph.Adj u v) →
        (⟨G₁, k⟩ : CliqueInstance) ∈ T →
        (⟨G₂, k⟩ : CliqueInstance) ∈ T) ∧
      (∀ G : Graph, ∀ k : ℕ,
        (⟨G, k⟩ : CliqueInstance) ∈ Clique →
        (⟨G, k⟩ : CliqueInstance) ∈ T) ∧
      (∀ G : Graph, ∀ k : ℕ, 1 ≤ k →
        G.induced.Colorable (k - 1) →
        (⟨G, k⟩ : CliqueInstance) ∉ T) := by
  refine ⟨{x | cliqueInstanceDecider x = true}, ⟨cliqueInstanceDecider, ?_, fun _ => Iff.rfl⟩,
    ?_, ?_, ?_⟩
  · unfold cliqueInstanceDecider
    have hV : ComputableInPolyTime (fun x : CliqueInstance => x.graph.distinctVertices)
        encCliqueInstance (encList encNat) :=
      Graph.computableInPolyTime_distinctVertices.comp (by polytime)
    have hn : ComputableInPolyTime (fun x : CliqueInstance => x.graph.distinctVertices.length)
        encCliqueInstance encUnary :=
      (ComputableInPolyTime.length_list encNat).comp hV
    have hadj : ComputableInPolyTime (fun x : CliqueInstance => graphAdjTable x.graph)
        encCliqueInstance encIntTable := by
      unfold graphAdjTable
      refine computableInPolyTime_tabulateTable hn hn ?_
      have hV' : ComputableInPolyTime
          (fun q : TableIndex CliqueInstance => q.ctx.graph.distinctVertices)
          (encProd (encProd encCliqueInstance encUnary) encUnary) (encList encNat) :=
        hV.comp (by polytime : ComputableInPolyTime (fun q : TableIndex CliqueInstance => q.ctx)
          (encProd (encProd encCliqueInstance encUnary) encUnary) encCliqueInstance)
      have hVi : ComputableInPolyTime
          (fun q : TableIndex CliqueInstance => q.ctx.graph.distinctVertices.getD q.row 0)
          (encProd (encProd encCliqueInstance encUnary) encUnary) encNat :=
        ComputableInPolyTime.listGetDWithInput hV' (by polytime) 0
      have hVj : ComputableInPolyTime
          (fun q : TableIndex CliqueInstance => q.ctx.graph.distinctVertices.getD q.col 0)
          (encProd (encProd encCliqueInstance encUnary) encUnary) encNat :=
        ComputableInPolyTime.listGetDWithInput hV' (by polytime) 0
      have hG' : ComputableInPolyTime (fun q : TableIndex CliqueInstance => q.ctx.graph)
          (encProd (encProd encCliqueInstance encUnary) encUnary) encGraph := by polytime
      have ha := Graph.computableInPolyTime_adjBool_comp hG' hVi hVj
      polytime
    exact computableInPolyTime_tardosCoreDecider hn (by polytime) hadj fun x _ =>
      ⟨finGraph x.graph, representsGraph_graphAdjTable x.graph⟩
  · intro G₁ G₂ k hV hE hacc
    have hdist : G₁.distinctVertices = G₂.distinctVertices := by
      simp only [Graph.distinctVertices, hV]
    have hN : G₁.distinctVertices.length = G₂.distinctVertices.length := congrArg List.length hdist
    let H₂ : SimpleGraph (Fin G₁.distinctVertices.length) :=
      SimpleGraph.comap (Fin.cast hN) (finGraph G₂)
    have hrep2 : RepresentsGraph G₁.distinctVertices.length (graphAdjTable G₂) H₂ := by
      have h0 := representsGraph_graphAdjTable G₂
      refine ⟨hN ▸ h0.1, fun i j => ?_⟩
      simpa only [H₂, SimpleGraph.comap_adj, Fin.val_cast] using
        h0.2 (Fin.cast hN i) (Fin.cast hN j)
    have hle : finGraph G₁ ≤ H₂ := by
      intro i j hij
      have hi : G₁.distinctVertices.getD i.val 0 ∈ G₁.vertices := by
        rw [← Graph.vertexEquiv_apply]; exact (G₁.vertexEquiv i).property
      have hj : G₁.distinctVertices.getD j.val 0 ∈ G₁.vertices := by
        rw [← Graph.vertexEquiv_apply]; exact (G₁.vertexEquiv j).property
      simpa only [H₂, SimpleGraph.comap_adj, finGraph, Fin.val_cast, hdist] using hE _ hi _ hj hij
    change tardosCoreDecider G₁.distinctVertices.length k (graphAdjTable G₁) = true at hacc
    change tardosCoreDecider G₂.distinctVertices.length k (graphAdjTable G₂) = true
    rw [← hN]
    exact tardosCoreDecider_mono (representsGraph_graphAdjTable G₁) hrep2 hle hacc
  · intro G k hcl
    obtain ⟨S, hS⟩ := hcl
    have hcl_fin : (finGraph G).IsNClique k (S.map G.vertexEquiv.symm.toEmbedding) := by
      refine ⟨fun a ha b hb hab => ?_, by rw [Finset.card_map, hS.card_eq]⟩
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hb
      have huv : u ≠ v := fun h => hab (by rw [h])
      have hadj : G.toSimpleGraph.Adj u.val v.val := hS.isClique hu hv huv
      simpa only [finGraph, SimpleGraph.comap_adj, Equiv.coe_toEmbedding, ← Graph.vertexEquiv_apply,
        Equiv.apply_symm_apply] using hadj
    exact tardosCoreDecider_of_isNClique (representsGraph_graphAdjTable G) hcl_fin
  · intro G k hk1 ⟨C⟩
    have hcol : (finGraph G).Colorable (k - 1) :=
      ⟨SimpleGraph.Coloring.mk (fun i => C (G.vertexEquiv i)) fun {i j} hij =>
        C.valid (by simpa only [Graph.induced, finGraph, SimpleGraph.comap_adj,
          Function.Embedding.coe_subtype, Graph.vertexEquiv_apply] using hij)⟩
    have hf := tardosCoreDecider_eq_false_of_colorable hk1 (representsGraph_graphAdjTable G) hcol
    change ¬ tardosCoreDecider G.distinctVertices.length k (graphAdjTable G) = true
    rw [hf]
    decide

end Cslib.Circuits.Monotone.Tardos
