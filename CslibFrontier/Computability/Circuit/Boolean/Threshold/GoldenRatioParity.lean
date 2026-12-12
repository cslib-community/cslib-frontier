/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Threshold
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.DepthTwo
public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Computability.Circuit.FanIn
public import CslibFrontier.Foundations.Data.BitString.Parity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
import CslibFrontier.Computability.Circuit.Boolean.AltFormula
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Foundations.Data.BitString.Parity.Weight
import CslibFrontier.Foundations.Data.BitString.WordOps
import CslibFrontier.Foundations.Data.Nat.CeilDiv
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Golden-ratio all-depth threshold circuits for parity

This module formalizes the recursive all-depth threshold circuit upper bound for parity of Paturi
and Saks ([PaturiSaks1994], Section 3, Theorem 1, pp. 260–262; conference version
[PaturiSaks1990], Section 2, Theorem 1, p. 399), achieving
`O(D * m ^ (1 + 1 / (F_{D+1} - 1)))` wires at threshold depth `D`, where `F_k = Nat.fib k` is the
`k`-th Fibonacci number (`1 / (F_{D+1} - 1) ≤ 4 * φ ^ (-D)` with `φ = Real.goldenRatio`).
The matching superlinear wire lower bound `n ^ (1 + c * θ ^ (-d))` for bounded-depth threshold
circuits computing parity is proved by Impagliazzo, Paturi, and Saks ([ImpagliazzoPaturiSaks1997]);
the companion Fibonacci schedule linear program achieving the same excess exponent
`1 / (F_{D+1} - 1)` is analyzed in
`CslibFrontier/Computability/Circuit/Boolean/Threshold/ToeplitzScheduleLP.lean`.

## Construction overview

For every `D ≥ 2` and `m : ℕ`, we recursively build a single shared **zero-internal-`NOT`**
positive-threshold network on `2 * m` dual-rail input wires `(x, !x)` (`AltFormula.literals x`)
producing:

* `K` dual pairs `(a_u, na_u)` at depth `≤ D - 1` with `na_u = !a_u` and
  `weight a = 2 * T + (parity m x).toNat` (with `2 * T + 1 ≤ K` for `m ≥ 1`), and
* explicit dual parity wires `(p, np)` at depth `≤ D` with `p = parity m x` and `np = !parity m x`.

At depth `D ≥ 3`, partitioning `m` inputs into `R = m ⌈/⌉ b` blocks of size at most
`b = max 1 ⌊m ^ β_D⌋₊` (`β_D = (F_D - 1) / (F_{D+1} - 1)`), running depth `D - 1` once per block,
and feeding the combined linear wires (at depth `≤ D - 2`) into `2 * (R / 2)` global threshold
gates (at depth `≤ D - 1`) yields the exact Fibonacci wire recurrence
`W(D, m) ≤ 66 * D * m ^ (1 + 1 / (F_{D+1} - 1))` with no `2 ^ D` blowup.

Composing this network with a Layer-0 negation layer yields
`Threshold.exists_goldenRatio_parity_circuit`, while compiling the zero-`NOT` dual-rail network into
`WeightedThreshold.signature` using `±1` input weights eliminates Layer-0 negations and yields exact
depth `≤ D` in `WeightedThreshold.exists_goldenRatio_parity_circuit`.

## Mapping to Paturi–Saks Theorem 1

Compared with [PaturiSaks1994], Section 3, Theorem 1 (p. 260; [PaturiSaks1990], Section 2,
Theorem 1, p. 399), which states that for `d ≥ 2` and `d = O(log log n)` there exists a depth-`d`
threshold circuit with `O(n ^ (1 + 1 / Θ(φ ^ d)))` edges, `O(n)` nodes, and `O(log n)`-bit integer
weights computing parity:

* **Depth and input range:** both Lean theorems hold for all `D ≥ 2` (and `m ≥ 1` for unweighted
  `Threshold`, or all `m : ℕ` for `WeightedThreshold`), without a `D = O(log log m)` cutoff.
* **Wire bound and exponent:** the Lean statements give explicit constants `67 * D` (`Threshold`)
  and `66 * D` (`WeightedThreshold`) with the exact Fibonacci excess exponent `1 / (F_{D+1} - 1)`
  (bounded by `4 * Real.goldenRatio ^ (-D)` in `inv_fib_sub_one_le_goldenRatio_pow`), retaining an
  explicit factor of `D` rather than absorbing it into `O(·)`.
* **Gate and weight conventions:** `Threshold.signature` uses unweighted positive threshold gates
  with Layer-0 negations (`depthWith thresholdCost ≤ D`, unweighted `depth ≤ D + 1`, `totalFanIn`),
  and `WeightedThreshold.signature` uses `≥ threshold` gates (the constructed circuit uses only
  `±1` weights, with exact `depth ≤ D` and active `wireCount`), whereas Paturi–Saks uses strict
  `> 0` integer-weighted gates with a constant-`1` source node and `O(log n)`-bit weights.
* **Node/gate count:** `Threshold.exists_goldenRatio_parity_circuit` certifies
  `C.size ≤ C.totalFanIn` and `WeightedThreshold.exists_goldenRatio_parity_circuit` bounds
  `C.wireCount` without a separate `O(m)` gate-count conjunct.

## Main results

* `Cslib.Circuits.Boolean.Threshold.exists_goldenRatio_parity_circuit`: for all `D ≥ 2` and
  `m ≥ 1`, a `Threshold.signature` circuit computing `parity m` with threshold depth `≤ D`,
  unweighted depth `≤ D + 1`, `totalFanIn ≤ 67 * D * m ^ (1 + 1 / (F_{D+1} - 1))`, and
  `size ≤ totalFanIn`.
* `Cslib.Circuits.Boolean.WeightedThreshold.exists_goldenRatio_parity_circuit`: for all `D ≥ 2`
  and `m : ℕ`, a `WeightedThreshold.signature` circuit computing `parity m` with exact depth `≤ D`
  and `wireCount ≤ 66 * D * m ^ (1 + 1 / (F_{D+1} - 1))`.
* `Cslib.Circuits.Boolean.inv_fib_sub_one_le_goldenRatio_pow`: quantitative comparison of the
  Fibonacci excess exponent `1 / (F_{D+1} - 1)` with `4 * Real.goldenRatio ^ (-D)`.

## References

* [R. Paturi, M. E. Saks, *Approximating Threshold Circuits by Rational Functions*, Section 3,
  Theorem 1, pp. 260–262][PaturiSaks1994]
* [R. Paturi, M. E. Saks, *On Threshold Circuits for Parity*, Section 2, Theorem 1,
  p. 399][PaturiSaks1990]
* [R. Impagliazzo, R. Paturi, M. E. Saks, *Size--Depth Tradeoffs for Threshold
  Circuits*][ImpagliazzoPaturiSaks1997] (matching lower bound context)
-/

public section

namespace Cslib.Circuits.Boolean

open Finset BitString

/-! ### Fibonacci helpers -/

section FibonacciHelpers

private theorem fib_succ_sub_one_pos {D : ℕ} (hD : 2 ≤ D) :
    (0 : ℝ) < (Nat.fib (D + 1) : ℝ) - 1 := by
  have h : 2 ≤ Nat.fib (D + 1) := (by decide : 2 ≤ Nat.fib 3).trans (Nat.fib_mono (by omega))
  cast_linarith

private theorem fib_cast_add_two (k : ℕ) :
    (Nat.fib (k + 2) : ℝ) = (Nat.fib k : ℝ) + (Nat.fib (k + 1) : ℝ) := by
  exact_mod_cast Nat.fib_add_two (n := k)

end FibonacciHelpers

namespace Threshold

/-! ### Block-partition helpers -/

section BlockPartitionHelpers

/-- Size of block `q` when partitioning `m` coordinates into contiguous blocks of width `b`. -/
private def blockSizeAt (m b q : ℕ) : ℕ :=
  min b (m - q * b)

private theorem blockSizeAt_le (m b q : ℕ) : blockSizeAt m b q ≤ b :=
  min_le_left _ _

private theorem block_index_lt {m b q j : ℕ} (hj : j < blockSizeAt m b q) :
    q * b + j < m := by
  unfold blockSizeAt at hj
  omega

private theorem blockSizeAt_pos {m b q : ℕ} (hb : 1 ≤ b) (hq : q < m ⌈/⌉ b) :
    1 ≤ blockSizeAt m b q := by
  have hlt : q * b < m :=
    Nat.lt_of_not_ge fun h => Nat.not_le_of_gt hq ((Nat.ceilDiv_le_iff (by omega)).mpr h)
  unfold blockSizeAt
  omega

private theorem sum_range_blockSizeAt (m b k : ℕ) :
    ∑ q ∈ range k, blockSizeAt m b q = min m (k * b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, blockSizeAt, Nat.succ_mul]
    omega

private theorem sum_univ_blockSizeAt {m b : ℕ} (hb : 1 ≤ b) :
    ∑ q : Fin (m ⌈/⌉ b), blockSizeAt m b q.val = m := by
  rw [Fin.sum_univ_eq_sum_range (fun q => blockSizeAt m b q), sum_range_blockSizeAt]
  exact min_eq_left (Nat.le_ceilDiv_mul (by omega))

end BlockPartitionHelpers

/-! ### Bit-string weight, parity, and dual-threshold identities -/

section DualThresholdMath

/-- Dual threshold identity: for complementary bit strings `na = !a`, `Th^K_{K + 1 - c}(na)` is
exactly `!Th^K_c(a)` for every cutoff `c : ℕ`. -/
private theorem threshold_dual {K c : ℕ} {a na : BitString K}
    (hdual : ∀ u : Fin K, na u = !a u) :
    Cslib.threshold K (K + 1 - c) na = !Cslib.threshold K c a := by
  have hw : weight na = K - weight a := by
    rw [show na = fun u => !a u from funext hdual, weight_not, Fintype.card_fin]
  have hle : weight a ≤ K := weight_le_length a
  rw [Cslib.threshold_apply, Cslib.threshold_apply, hw, Bool.eq_iff_iff, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-- Counting threshold indicators `2 * (j + 1) ≤ w` over `j : Fin T` equals `w / 2` whenever
`w / 2 ≤ T`. -/
private theorem weight_evenThresholds {T w : ℕ} (hw : w / 2 ≤ T) :
    weight (fun j : Fin T => decide (2 * (j.val + 1) ≤ w)) = w / 2 := by
  rw [weight_eq_sum_toNat, Fin.sum_univ_eq_sum_range (fun j => (decide (2 * (j + 1) ≤ w)).toNat)]
  have haux : ∀ k : ℕ, ∑ j ∈ range k, (decide (2 * (j + 1) ≤ w)).toNat = min k (w / 2) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih]
      by_cases h : 2 * (k + 1) ≤ w <;> simp only [h, decide_true, decide_false, Bool.toNat_true,
        Bool.toNat_false] <;> omega
  rw [haux T, min_eq_right hw]

/-- Core linearization identity: given `a` with `weight a = 2 * S + weight p` and `T = R / 2`,
replacing `a` by `p` plus two copies of `nb_j = !Th^K_{2 * (S + j + 1)}(a)` yields a string of
weight `2 * T + (parity R p).toNat`. -/
private theorem weight_linearized_parity {K R S : ℕ} {a na : BitString K} {p : BitString R}
    (hdual : ∀ u, na u = !a u) (hwa : weight a = 2 * S + weight p) :
    let T := R / 2
    let nb : BitString T :=
      fun j => Cslib.threshold K (K + 1 - 2 * (S + j.val + 1)) na
    weight (Fin.append p (Fin.append nb nb)) = 2 * T + (parity R p).toNat := by
  intro T nb
  have hnb : nb = fun j : Fin T => !decide (2 * (j.val + 1) ≤ weight p) := by
    funext j
    dsimp only [nb]
    rw [threshold_dual hdual, Cslib.threshold_apply, hwa]
    congr 1
    exact decide_eq_decide.mpr (by omega)
  have hle : weight p / 2 ≤ T := Nat.div_le_div_right (weight_le_length p)
  have hwnb : weight nb = T - weight p / 2 := by
    rw [hnb, weight_not, Fintype.card_fin, weight_evenThresholds hle]
  rw [weight_append, weight_append, hwnb, parity_eq_decide_weight]
  rcases Nat.mod_two_eq_zero_or_one (weight p) with hmod | hmod <;>
    simp only [hmod, Nat.reduceEqDiff, decide_false, decide_true, Bool.toNat_false,
      Bool.toNat_true] <;> omega

/-- Parity of `m` bits splits across a contiguous partition into `m ⌈/⌉ b` blocks of width
at most `b`. -/
private theorem parity_eq_parity_blocks {m b : ℕ} (hb : 1 ≤ b) (x : BitString m) :
    parity m x =
      parity (m ⌈/⌉ b) fun q =>
        parity (blockSizeAt m b q.val) fun j =>
          x ⟨q.val * b + j.val, block_index_lt j.isLt⟩ := by
  let B (q : Fin (m ⌈/⌉ b)) : Finset (Fin m) := univ.filter fun i => i.val / b = q.val
  have hdisj : ((univ : Finset (Fin (m ⌈/⌉ b))) : Set (Fin (m ⌈/⌉ b))).PairwiseDisjoint B :=
    fun _ _ _ _ hne => disjoint_left.mpr fun _ h1 h2 => hne <| Fin.ext <|
      (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2
  have hcover : (univ : Finset (Fin (m ⌈/⌉ b))).biUnion B = univ := by
    ext i
    simp only [B, mem_biUnion, mem_univ, mem_filter, true_and, iff_true]
    exact ⟨⟨i.val / b, Nat.div_lt_of_lt_mul <| (Nat.mul_comm _ _).symm ▸
      lt_of_lt_of_le i.isLt (Nat.le_ceilDiv_mul (by omega))⟩, rfl⟩
  rw [parity, ← hcover, parityOn_biUnion hdisj, ← parity]
  congr 1
  funext q
  rw [parity, parityOn_eq_sum, parityOn_eq_sum]
  symm
  refine Finset.sum_nbij (fun j : Fin (blockSizeAt m b q.val) =>
    (⟨q.val * b + j.val, block_index_lt j.isLt⟩ : Fin m)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j _
    simp only [B, mem_filter, mem_univ, true_and]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt (lt_of_lt_of_le j.isLt (blockSizeAt_le m b q.val)), Nat.zero_add]
  · intro _ _ _ _ h
    exact Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega)
  · intro i hi
    have hdecomp : q.val * b + i.val % b = i.val := by
      rw [← (mem_filter.mp hi).2, Nat.mul_comm, Nat.div_add_mod]
    have hlt : i.val % b < b := Nat.mod_lt _ (by omega)
    exact ⟨⟨i.val % b, by unfold blockSizeAt; omega⟩, mem_univ _, Fin.ext hdecomp⟩

end DualThresholdMath

/-! ### Parallel gate-layer helper on `Program` -/

section AppendLayer

open Cslib.Circuits

private theorem wire_castAdd_succ {n g k : ℕ} (w : Wire n g) :
    w.castAdd (k + 1) = (w.castAdd k).castSucc := by
  cases w <;> rfl

/-- Append `k` parallel gates, each reading only wires from `p`, to `p : Program σ n g`. -/
private def appendLayer {σ : Signature} {n g : ℕ} (p : Program σ n g) :
    {k : ℕ} → (Fin k → Line σ n g) → Program σ n (g + k)
  | 0, _ => p
  | k + 1, lines =>
      (appendLayer p (fun j => lines j.castSucc)).gate
        ((lines (Fin.last k)).mapWires (Wire.castAdd k))

private theorem trace_appendLayer_castAdd {σ : Signature} {U : Type*} {n g k : ℕ}
    (p : Program σ n g) (lines : Fin k → Line σ n g) (I : Interpretation σ U)
    (x : Fin n → U) (w : Wire n g) :
    (appendLayer p lines).trace I x (w.castAdd k) = p.trace I x w := by
  induction k with
  | zero => cases w <;> rfl
  | succ k ih =>
    rw [appendLayer, wire_castAdd_succ, Program.trace_gate_castSucc]
    exact ih (fun j => lines j.castSucc)

private theorem trace_appendLayer_natAdd {σ : Signature} {U : Type*} {n g k : ℕ}
    (p : Program σ n g) (lines : Fin k → Line σ n g) (I : Interpretation σ U)
    (x : Fin n → U) (j : Fin k) :
    (appendLayer p lines).trace I x (.gate (Fin.natAdd g j)) =
      I (lines j).op (fun a => p.trace I x ((lines j).wires a)) := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    induction j using Fin.lastCases with
    | last =>
      rw [appendLayer, show Fin.natAdd g (Fin.last k) = Fin.last (g + k) from Fin.ext rfl,
        Program.trace_gate_last]
      congr 1
      funext a
      exact trace_appendLayer_castAdd p (fun i => lines i.castSucc) I x _
    | cast j =>
      rw [appendLayer,
        show (Wire.gate (Fin.natAdd g j.castSucc) : Wire n (g + (k + 1))) =
          (Wire.gate (Fin.natAdd g j) : Wire n (g + k)).castSucc from rfl,
        Program.trace_gate_castSucc]
      exact ih (fun i => lines i.castSucc) j

private theorem wireDepths_appendLayer_castAdd {σ : Signature} {n g k : ℕ}
    (p : Program σ n g) (lines : Fin k → Line σ n g) (w : Wire n g) :
    (appendLayer p lines).wireDepths (w.castAdd k) = p.wireDepths w := by
  rw [← Program.wireDepthsWith_one, ← Program.wireDepthsWith_one]
  exact trace_appendLayer_castAdd p lines (depthInterpretation 1) (fun _ => 0) w

private theorem wireDepths_appendLayer_natAdd {σ : Signature} {n g k : ℕ}
    (p : Program σ n g) (lines : Fin k → Line σ n g) (j : Fin k) :
    (appendLayer p lines).wireDepths (.gate (Fin.natAdd g j)) =
      (lines j).depth p.wireDepths := by
  rw [← Program.wireDepthsWith_one, ← Program.wireDepthsWith_one, ← Line.depthWith_one]
  exact trace_appendLayer_natAdd p lines (depthInterpretation 1) (fun _ => 0) j

private theorem cost_appendLayer {σ : Signature} {n g k : ℕ}
    (p : Program σ n g) (lines : Fin k → Line σ n g) (cost : σ.Op → ℕ) :
    (appendLayer p lines).cost cost = p.cost cost + ∑ j : Fin k, cost (lines j).op := by
  induction k with
  | zero => simp [appendLayer]
  | succ k ih =>
    rw [appendLayer, Program.cost_gate, ih, Fin.sum_univ_castSucc]
    simp only [Line.mapWires_op]
    omega

private theorem line_depth_le_succ {σ : Signature} {n g d : ℕ} (line : Line σ n g)
    (depths : Wire n g → ℕ) (h : ∀ a, depths (line.wires a) ≤ d) :
    line.depth depths ≤ d + 1 := by
  rw [← Line.depthWith_one, Line.depthWith_eq_sup]
  exact Nat.add_le_add_right (Finset.sup_le fun a _ => h a) 1

end AppendLayer

/-! ### Zero-internal-`NOT` dual-rail positive-threshold parity network -/

open Cslib.Circuits

/-- Cost assigning `1` to negation gates and `0` to positive threshold gates. -/
private def notCost : Op → ℕ
  | .not => 1
  | .threshold _ _ => 0

private theorem literals_castAdd {m : ℕ} (x : BitString m) (i : Fin m) :
    AltFormula.literals x (Fin.castAdd m i) = x i :=
  Fin.append_left _ _ i

private theorem literals_natAdd {m : ℕ} (x : BitString m) (i : Fin m) :
    AltFormula.literals x (Fin.natAdd m i) = !x i :=
  Fin.append_right _ _ i

/-- A single shared zero-`NOT` positive-threshold network on `m + m` dual-rail inputs `(x, !x)`,
outputting both a depth-`(D - 1)` dual linear representation (`linPos`, `linNeg`) and a depth-`D`
dual parity pair (`parPos`, `parNeg`). -/
private structure DualParityNet (m : ℕ) where
  size : ℕ
  program : Program signature (m + m) size
  linCount : ℕ
  offset : ℕ
  linPos : Fin linCount → Wire (m + m) size
  linNeg : Fin linCount → Wire (m + m) size
  parPos : Wire (m + m) size
  parNeg : Wire (m + m) size

/-- Extract the single-output parity circuit on `m + m` dual-rail inputs from a `DualParityNet`. -/
private def DualParityNet.toParityCircuit {m : ℕ} (net : DualParityNet m) :
    Circuit signature (m + m) 1 :=
  ⟨net.program, fun _ => net.parPos⟩

/-- Intermediate parallel bundle of `R` block sub-networks sharing one program on `m + m` inputs. -/
private structure BlockBundle (m R : ℕ) where
  size : ℕ
  program : Program signature (m + m) size
  linCount : ℕ
  offset : ℕ
  linPos : Fin linCount → Wire (m + m) size
  linNeg : Fin linCount → Wire (m + m) size
  parPos : Fin R → Wire (m + m) size
  parNeg : Fin R → Wire (m + m) size

/-- Global middle threshold layer added when closing a `BlockBundle m R`. -/
private def BlockBundle.midLines {m R : ℕ} (B : BlockBundle m R) :
    Fin (R / 2 + R / 2) → Line signature (m + m) B.size :=
  Fin.append
    (fun j : Fin (R / 2) => ⟨.threshold B.linCount (2 * (B.offset + j.val + 1)), B.linPos⟩)
    (fun j : Fin (R / 2) =>
      ⟨.threshold B.linCount (B.linCount + 1 - 2 * (B.offset + j.val + 1)), B.linNeg⟩)

private def BlockBundle.p1 {m R : ℕ} (B : BlockBundle m R) :
    Program signature (m + m) (B.size + (R / 2 + R / 2)) :=
  appendLayer B.program B.midLines

private def BlockBundle.bWire {m R : ℕ} (B : BlockBundle m R) (j : Fin (R / 2)) :
    Wire (m + m) (B.size + (R / 2 + R / 2)) :=
  .gate (Fin.natAdd B.size (Fin.castAdd (R / 2) j))

private def BlockBundle.nbWire {m R : ℕ} (B : BlockBundle m R) (j : Fin (R / 2)) :
    Wire (m + m) (B.size + (R / 2 + R / 2)) :=
  .gate (Fin.natAdd B.size (Fin.natAdd (R / 2) j))

private def BlockBundle.linPos1 {m R : ℕ} (B : BlockBundle m R) :
    Fin (R + (R / 2 + R / 2)) → Wire (m + m) (B.size + (R / 2 + R / 2)) :=
  Fin.append (fun q => (B.parPos q).castAdd (R / 2 + R / 2)) (Fin.append B.nbWire B.nbWire)

private def BlockBundle.linNeg1 {m R : ℕ} (B : BlockBundle m R) :
    Fin (R + (R / 2 + R / 2)) → Wire (m + m) (B.size + (R / 2 + R / 2)) :=
  Fin.append (fun q => (B.parNeg q).castAdd (R / 2 + R / 2)) (Fin.append B.bWire B.bWire)

private def BlockBundle.topLines {m R : ℕ} (B : BlockBundle m R) :
    Fin 2 → Line signature (m + m) (B.size + (R / 2 + R / 2)) :=
  ![⟨.threshold (R + (R / 2 + R / 2)) (2 * (R / 2) + 1), B.linPos1⟩,
    ⟨.threshold (R + (R / 2 + R / 2)) (R + (R / 2 + R / 2) - 2 * (R / 2)), B.linNeg1⟩]

/-- Close a `BlockBundle m R` into a `DualParityNet m` by adding `2 * (R / 2)` global threshold
gates at depth `≤ d + 1` and `2` top parity gates at depth `≤ d + 2`. -/
private def closeBundle {m R : ℕ} (B : BlockBundle m R) : DualParityNet m where
  size := B.size + (R / 2 + R / 2) + 2
  program := appendLayer B.p1 B.topLines
  linCount := R + (R / 2 + R / 2)
  offset := R / 2
  linPos u := (B.linPos1 u).castAdd 2
  linNeg u := (B.linNeg1 u).castAdd 2
  parPos := .gate (Fin.natAdd (B.size + (R / 2 + R / 2)) 0)
  parNeg := .gate (Fin.natAdd (B.size + (R / 2 + R / 2)) 1)

/-- Trivial zero-gate `BlockBundle m m` viewing each input bit as a size-1 block (depth-2 base). -/
private def inputBundle (m : ℕ) : BlockBundle m m where
  size := 0
  program := .empty
  linCount := m
  offset := 0
  linPos i := .input (Fin.castAdd m i)
  linNeg i := .input (Fin.natAdd m i)
  parPos i := .input (Fin.castAdd m i)
  parNeg i := .input (Fin.natAdd m i)

/-- Empty bundle with `0` blocks. -/
private def emptyBundle (m : ℕ) : BlockBundle m 0 where
  size := 0
  program := .empty
  linCount := 0
  offset := 0
  linPos := Fin.elim0
  linNeg := Fin.elim0
  parPos := Fin.elim0
  parNeg := Fin.elim0

/-- Dual-rail input feed wiring `k` embedded coordinates of `Fin m` into a `BlockBundle m r`. -/
private def blockFeed {m r k : ℕ} (B : BlockBundle m r) (emb : Fin k → Fin m) :
    Fin (k + k) → Wire (m + m) B.size :=
  fun i => .input (Fin.addCases (fun j => Fin.castAdd m (emb j))
    (fun j => Fin.natAdd m (emb j)) i)

/-- Append one block sub-network `N : DualParityNet k` reading coordinates via `emb : Fin k → Fin m`
into a `BlockBundle m r`. -/
private def mergeBlockStep {m r k : ℕ} (B : BlockBundle m r) (N : DualParityNet k)
    (emb : Fin k → Fin m) : BlockBundle m (r + 1) where
  size := B.size + N.size
  program := B.program.append (blockFeed B emb) N.program
  linCount := B.linCount + N.linCount
  offset := B.offset + N.offset
  linPos := Fin.append (fun u => (B.linPos u).castAdd N.size)
    (fun v => Program.appendedWire (blockFeed B emb) (N.linPos v))
  linNeg := Fin.append (fun u => (B.linNeg u).castAdd N.size)
    (fun v => Program.appendedWire (blockFeed B emb) (N.linNeg v))
  parPos := Fin.snoc (fun q => (B.parPos q).castAdd N.size)
    (Program.appendedWire (blockFeed B emb) N.parPos)
  parNeg := Fin.snoc (fun q => (B.parNeg q).castAdd N.size)
    (Program.appendedWire (blockFeed B emb) N.parNeg)

/-- Build the parallel bundle of the first `k` contiguous blocks of width `b` out of `m` bits,
calling `subNet (blockSizeAt m b q)` on each block `q < k`. -/
private def buildBlockBundlePrefix (m b : ℕ) (subNet : ∀ s : ℕ, DualParityNet s) :
    (k : ℕ) → (k ≤ m ⌈/⌉ b) → BlockBundle m k
  | 0, _ => emptyBundle m
  | k + 1, hk =>
      mergeBlockStep (buildBlockBundlePrefix m b subNet k (by omega))
        (subNet (blockSizeAt m b k)) (fun j => ⟨k * b + j.val, block_index_lt j.isLt⟩)

/-- Computable parametric recursive zero-`NOT` dual-rail parity network: at depth `D = d + 3`,
partitions `m` bits into blocks of width `max 1 (blockSize (d + 3) m)`. -/
private def goldenRatioNetOfBlocks (blockSize : ℕ → ℕ → ℕ) : (D m : ℕ) → DualParityNet m
  | 0, m => closeBundle (inputBundle m)
  | 1, m => closeBundle (inputBundle m)
  | 2, m => closeBundle (inputBundle m)
  | d + 3, m =>
      let b := max 1 (blockSize (d + 3) m)
      closeBundle (buildBlockBundlePrefix m b
        (fun s => goldenRatioNetOfBlocks blockSize (d + 2) s) (m ⌈/⌉ b) le_rfl)

/-! ### Invariants of `closeBundle`, `mergeBlockStep`, and `goldenRatioNetOfBlocks` -/

/-- Semantic, depth, and structural invariant for a `BlockBundle m R` at linear depth `d`. -/
private structure BundleInv {m R : ℕ} (B : BlockBundle m R) (d : ℕ)
    (blockPar : BitString m → BitString R) : Prop where
  lin_dual : ∀ (x : BitString m) (u : Fin B.linCount),
    B.program.trace interpretation (AltFormula.literals x) (B.linNeg u) =
      !B.program.trace interpretation (AltFormula.literals x) (B.linPos u)
  par_pos : ∀ (x : BitString m) (q : Fin R),
    B.program.trace interpretation (AltFormula.literals x) (B.parPos q) = blockPar x q
  par_neg : ∀ (x : BitString m) (q : Fin R),
    B.program.trace interpretation (AltFormula.literals x) (B.parNeg q) = !blockPar x q
  lin_weight : ∀ x : BitString m,
    weight (fun u => B.program.trace interpretation (AltFormula.literals x) (B.linPos u)) =
      2 * B.offset + weight (blockPar x)
  offset_le : 2 * B.offset + R ≤ B.linCount
  lin_depth : ∀ u : Fin B.linCount,
    B.program.wireDepths (B.linPos u) ≤ d ∧ B.program.wireDepths (B.linNeg u) ≤ d
  par_depth : ∀ q : Fin R,
    B.program.wireDepths (B.parPos q) ≤ d + 1 ∧ B.program.wireDepths (B.parNeg q) ≤ d + 1
  no_not : B.program.cost notCost = 0
  size_le_fanIn : B.size ≤ B.program.cost Op.arity

/-- Semantic, depth, and structural invariant for a `DualParityNet m` at parity depth `D ≥ 2`. -/
private structure NetInv {m : ℕ} (N : DualParityNet m) (D : ℕ) : Prop where
  lin_dual : ∀ (x : BitString m) (u : Fin N.linCount),
    N.program.trace interpretation (AltFormula.literals x) (N.linNeg u) =
      !N.program.trace interpretation (AltFormula.literals x) (N.linPos u)
  lin_weight : ∀ x : BitString m,
    weight (fun u => N.program.trace interpretation (AltFormula.literals x) (N.linPos u)) =
      2 * N.offset + (parity m x).toNat
  offset_le : 1 ≤ m → 2 * N.offset + 1 ≤ N.linCount
  par_pos : ∀ x : BitString m,
    N.program.trace interpretation (AltFormula.literals x) N.parPos = parity m x
  par_neg : ∀ x : BitString m,
    N.program.trace interpretation (AltFormula.literals x) N.parNeg = !parity m x
  lin_depth : ∀ u : Fin N.linCount,
    N.program.wireDepths (N.linPos u) ≤ D - 1 ∧ N.program.wireDepths (N.linNeg u) ≤ D - 1
  par_depth :
    N.program.wireDepths N.parPos ≤ D ∧ N.program.wireDepths N.parNeg ≤ D
  no_not : N.program.cost notCost = 0
  size_le_fanIn : 1 ≤ m → N.size ≤ N.program.cost Op.arity
  parPos_isGate : ∃ g : Fin N.size, N.parPos = .gate g

private theorem closeBundle_cost {m R : ℕ} (B : BlockBundle m R) (c : Op → ℕ) :
    (closeBundle B).program.cost c =
      B.program.cost c +
      (∑ j : Fin (R / 2), c (.threshold B.linCount (2 * (B.offset + j.val + 1)))) +
      (∑ j : Fin (R / 2), c (.threshold B.linCount (B.linCount + 1 - 2 * (B.offset + j.val + 1)))) +
      c (.threshold (R + (R / 2 + R / 2)) (2 * (R / 2) + 1)) +
      c (.threshold (R + (R / 2 + R / 2)) (R + (R / 2 + R / 2) - 2 * (R / 2))) := by
  dsimp only [closeBundle, BlockBundle.p1, BlockBundle.midLines, BlockBundle.topLines]
  rw [cost_appendLayer, cost_appendLayer, Fin.sum_univ_add, Fin.sum_univ_two]
  simp only [Fin.append_left, Fin.append_right, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private theorem closeBundle_fanIn {m R : ℕ} (B : BlockBundle m R) :
    (closeBundle B).program.cost Op.arity =
      B.program.cost Op.arity + 2 * (R / 2) * B.linCount + 2 * (R + 2 * (R / 2)) := by
  rw [closeBundle_cost]
  simp only [Op.arity, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

private theorem closeBundle_inv {m R d : ℕ} (hR : 1 ≤ m → 1 ≤ R) (B : BlockBundle m R)
    (blockPar : BitString m → BitString R)
    (hB : BundleInv B d blockPar)
    (hpar : ∀ x : BitString m, parity R (blockPar x) = parity m x) :
    NetInv (closeBundle B) (d + 2) := by
  have hmid (x : BitString m) (j : Fin (R / 2)) :
      B.p1.trace interpretation (AltFormula.literals x) (B.bWire j) =
        Cslib.threshold B.linCount (2 * (B.offset + j.val + 1))
          (fun u => B.program.trace interpretation (AltFormula.literals x) (B.linPos u)) ∧
      B.p1.trace interpretation (AltFormula.literals x) (B.nbWire j) =
        Cslib.threshold B.linCount (B.linCount + 1 - 2 * (B.offset + j.val + 1))
          (fun u => B.program.trace interpretation (AltFormula.literals x) (B.linNeg u)) := by
    constructor
    · rw [BlockBundle.p1, BlockBundle.bWire, trace_appendLayer_natAdd, BlockBundle.midLines,
        Fin.append_left]
      rfl
    · rw [BlockBundle.p1, BlockBundle.nbWire, trace_appendLayer_natAdd, BlockBundle.midLines,
        Fin.append_right]
      rfl
  have hnb_eq_not_b (x : BitString m) (j : Fin (R / 2)) :
      B.p1.trace interpretation (AltFormula.literals x) (B.nbWire j) =
        !B.p1.trace interpretation (AltFormula.literals x) (B.bWire j) :=
    (hmid x j).2.trans <| (threshold_dual (hB.lin_dual x)).trans <|
      congrArg (!·) (hmid x j).1.symm
  have hlin1_dual (x : BitString m) (u : Fin (R + (R / 2 + R / 2))) :
      B.p1.trace interpretation (AltFormula.literals x) (B.linNeg1 u) =
        !B.p1.trace interpretation (AltFormula.literals x) (B.linPos1 u) := by
    induction u using Fin.addCases with
    | left q => simp only [BlockBundle.linNeg1, BlockBundle.linPos1, BlockBundle.p1,
        Fin.append_left, trace_appendLayer_castAdd, hB.par_neg, hB.par_pos]
    | right u => induction u using Fin.addCases <;>
        simp only [BlockBundle.linNeg1, BlockBundle.linPos1, Fin.append_right, Fin.append_left,
          hnb_eq_not_b, Bool.not_not]
  have hlin1_weight (x : BitString m) :
      weight (fun u => B.p1.trace interpretation (AltFormula.literals x) (B.linPos1 u)) =
        2 * (R / 2) + (parity m x).toNat := by
    have heq : (fun u => B.p1.trace interpretation (AltFormula.literals x) (B.linPos1 u)) =
        Fin.append (blockPar x) (Fin.append
          (fun j => B.p1.trace interpretation (AltFormula.literals x) (B.nbWire j))
          (fun j => B.p1.trace interpretation (AltFormula.literals x) (B.nbWire j))) := by
      funext u
      induction u using Fin.addCases with
      | left q => simp only [BlockBundle.linPos1, BlockBundle.p1, Fin.append_left,
          trace_appendLayer_castAdd, hB.par_pos]
      | right u => induction u using Fin.addCases <;>
          simp only [BlockBundle.linPos1, Fin.append_right, Fin.append_left]
    rw [heq, show (fun j => B.p1.trace interpretation (AltFormula.literals x) (B.nbWire j)) = _ from
      funext fun j => (hmid x j).2, weight_linearized_parity (hB.lin_dual x) (hB.lin_weight x),
      hpar x]
  have hlin1_depth (u : Fin (R + (R / 2 + R / 2))) :
      B.p1.wireDepths (B.linPos1 u) ≤ d + 1 ∧ B.p1.wireDepths (B.linNeg1 u) ≤ d + 1 := by
    have hb_d (j : Fin (R / 2)) : B.p1.wireDepths (B.bWire j) ≤ d + 1 := by
      simp only [BlockBundle.p1, BlockBundle.bWire, wireDepths_appendLayer_natAdd,
        BlockBundle.midLines, Fin.append_left]
      exact line_depth_le_succ _ _ fun a => (hB.lin_depth a).1
    have hnb_d (j : Fin (R / 2)) : B.p1.wireDepths (B.nbWire j) ≤ d + 1 := by
      simp only [BlockBundle.p1, BlockBundle.nbWire, wireDepths_appendLayer_natAdd,
        BlockBundle.midLines, Fin.append_right]
      exact line_depth_le_succ _ _ fun a => (hB.lin_depth a).2
    induction u using Fin.addCases with
    | left q => simpa only [BlockBundle.linPos1, BlockBundle.linNeg1, BlockBundle.p1,
        Fin.append_left, wireDepths_appendLayer_castAdd] using hB.par_depth q
    | right u => induction u using Fin.addCases <;>
        simp only [BlockBundle.linPos1, BlockBundle.linNeg1, Fin.append_right, Fin.append_left] <;>
        exact ⟨hnb_d _, hb_d _⟩
  exact
    { lin_dual := fun x u => by
        simpa only [closeBundle, trace_appendLayer_castAdd] using hlin1_dual x u
      lin_weight := fun x =>
        (congrArg weight (funext fun u =>
          trace_appendLayer_castAdd B.p1 B.topLines _ _ (B.linPos1 u))).trans (hlin1_weight x)
      offset_le := fun hm => by
        dsimp only [closeBundle]
        linarith [hR hm]
      par_pos := fun x => by
        simp only [closeBundle, trace_appendLayer_natAdd, BlockBundle.topLines,
          Matrix.cons_val_zero, interpretation_threshold, Cslib.threshold_apply, hlin1_weight]
        cases parity m x <;> simp
      par_neg := fun x => by
        simp only [closeBundle, trace_appendLayer_natAdd, BlockBundle.topLines,
          Matrix.cons_val_one, Matrix.cons_val_zero, interpretation_threshold]
        rw [show R + (R / 2 + R / 2) - 2 * (R / 2) =
            R + (R / 2 + R / 2) + 1 - (2 * (R / 2) + 1) by omega,
          threshold_dual (hlin1_dual x), Cslib.threshold_apply, hlin1_weight x]
        cases parity m x <;> simp
      lin_depth := fun u =>
        ⟨(wireDepths_appendLayer_castAdd B.p1 B.topLines _).trans_le (hlin1_depth u).1,
          (wireDepths_appendLayer_castAdd B.p1 B.topLines _).trans_le (hlin1_depth u).2⟩
      par_depth := by
        simp only [closeBundle, wireDepths_appendLayer_natAdd, BlockBundle.topLines,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨line_depth_le_succ _ _ fun a => (hlin1_depth a).1,
          line_depth_le_succ _ _ fun a => (hlin1_depth a).2⟩
      no_not := by simp [closeBundle_cost, hB.no_not, notCost]
      size_le_fanIn := fun hm => by
        change B.size + (R / 2 + R / 2) + 2 ≤ (closeBundle B).program.cost Op.arity
        rw [closeBundle_fanIn]
        have := hB.size_le_fanIn
        have := hR hm
        omega
      parPos_isGate := ⟨Fin.natAdd (B.size + (R / 2 + R / 2)) 0, rfl⟩ }

private theorem inputBundle_inv (m : ℕ) :
    BundleInv (inputBundle m) 0 (fun x => x) where
  lin_dual x u := (literals_natAdd x u).trans (congrArg (!·) (literals_castAdd x u).symm)
  par_pos x q := by simp only [inputBundle, Program.trace, Wire.elim_input, literals_castAdd]
  par_neg x q := by simp only [inputBundle, Program.trace, Wire.elim_input, literals_natAdd]
  lin_weight x := by
    change weight (fun u : Fin m => AltFormula.literals x (Fin.castAdd m u)) = 2 * 0 + weight x
    simp only [literals_castAdd, Nat.mul_zero, Nat.zero_add]
  offset_le := by simp [inputBundle]
  lin_depth _ := ⟨le_rfl, le_rfl⟩
  par_depth _ := ⟨Nat.zero_le 1, Nat.zero_le 1⟩
  no_not := rfl
  size_le_fanIn := le_rfl

private theorem emptyBundle_inv (m d : ℕ) :
    BundleInv (emptyBundle m) d (fun _ => Fin.elim0) where
  lin_dual _ u := u.elim0
  par_pos _ q := q.elim0
  par_neg _ q := q.elim0
  lin_weight _ := by simp only [emptyBundle, Nat.mul_zero, Nat.zero_add]; rfl
  offset_le := by simp [emptyBundle]
  lin_depth u := u.elim0
  par_depth q := q.elim0
  no_not := rfl
  size_le_fanIn := le_rfl

private theorem mergeBlockStep_inv {m r k d : ℕ} (hk : 1 ≤ k) (B : BlockBundle m r)
    (N : DualParityNet k) (emb : Fin k → Fin m) (blockPar : BitString m → BitString r)
    (hB : BundleInv B d blockPar) (hN : NetInv N (d + 1)) :
    BundleInv (mergeBlockStep B N emb) d
      (fun x => Fin.snoc (blockPar x) (parity k (x ∘ emb))) := by
  have hfeed (x : BitString m) :
      (fun i => B.program.trace interpretation (AltFormula.literals x) (blockFeed B emb i)) =
        AltFormula.literals (x ∘ emb) := by
    funext i
    induction i using Fin.addCases <;>
      simp only [blockFeed, Fin.addCases_left, Fin.addCases_right, Program.trace, Wire.elim_input,
        literals_castAdd, literals_natAdd, Function.comp_apply]
  have htrace_N (x : BitString m) (w : Wire (k + k) N.size) :
      (B.program.append (blockFeed B emb) N.program).trace interpretation (AltFormula.literals x)
          (Program.appendedWire (blockFeed B emb) w) =
        N.program.trace interpretation (AltFormula.literals (x ∘ emb)) w := by
    rw [Program.trace_append_appendedWire, hfeed x]
  have hdepth_N (w : Wire (k + k) N.size) :
      (B.program.append (blockFeed B emb) N.program).wireDepths
          (Program.appendedWire (blockFeed B emb) w) ≤ N.program.wireDepths w := by
    simpa only [Nat.add_zero] using
      Program.wireDepths_append_appendedWire_le B.program (blockFeed B emb) (D := 0)
        (fun i => by simp [blockFeed]) N.program w
  exact
    { lin_dual := fun x u => by
        induction u using Fin.addCases <;>
          simp only [mergeBlockStep, Fin.append_left, Fin.append_right,
            Program.trace_append_castAdd, htrace_N, hB.lin_dual, hN.lin_dual]
      par_pos := fun x q => by
        induction q using Fin.lastCases <;>
          simp only [mergeBlockStep, Fin.snoc_last, Fin.snoc_castSucc,
            Program.trace_append_castAdd, htrace_N, hB.par_pos, hN.par_pos]
      par_neg := fun x q => by
        induction q using Fin.lastCases <;>
          simp only [mergeBlockStep, Fin.snoc_last, Fin.snoc_castSucc,
            Program.trace_append_castAdd, htrace_N, hB.par_neg, hN.par_neg]
      lin_weight := fun x => by
        have hlin : (fun u : Fin (B.linCount + N.linCount) =>
              (mergeBlockStep B N emb).program.trace interpretation (AltFormula.literals x)
                ((mergeBlockStep B N emb).linPos u)) =
            Fin.append
              (fun u => B.program.trace interpretation (AltFormula.literals x) (B.linPos u))
              (fun v => N.program.trace interpretation (AltFormula.literals (x ∘ emb))
                (N.linPos v)) := by
          funext u
          induction u using Fin.addCases <;>
            simp only [mergeBlockStep, Fin.append_left, Fin.append_right,
              Program.trace_append_castAdd, htrace_N]
        change weight (fun u : Fin (B.linCount + N.linCount) =>
            (mergeBlockStep B N emb).program.trace interpretation (AltFormula.literals x)
              ((mergeBlockStep B N emb).linPos u)) =
          2 * (B.offset + N.offset) + weight (Fin.snoc (blockPar x) (parity k (x ∘ emb)))
        rw [hlin, weight_append, hB.lin_weight x, hN.lin_weight (x ∘ emb), weight_snoc]
        omega
      offset_le := by
        change 2 * (B.offset + N.offset) + (r + 1) ≤ B.linCount + N.linCount
        linarith [hB.offset_le, hN.offset_le hk]
      lin_depth := fun u => by
        induction u using Fin.addCases with
        | left u =>
          simpa only [mergeBlockStep, Fin.append_left, Program.wireDepths_append_castAdd] using
            hB.lin_depth u
        | right v =>
          simp only [mergeBlockStep, Fin.append_right]
          have hd := hN.lin_depth v
          exact ⟨(hdepth_N _).trans (by omega), (hdepth_N _).trans (by omega)⟩
      par_depth := fun q => by
        induction q using Fin.lastCases with
        | last =>
          simp only [mergeBlockStep, Fin.snoc_last]
          exact ⟨(hdepth_N _).trans hN.par_depth.1, (hdepth_N _).trans hN.par_depth.2⟩
        | cast q =>
          simpa only [mergeBlockStep, Fin.snoc_castSucc, Program.wireDepths_append_castAdd] using
            hB.par_depth q
      no_not := by simp only [mergeBlockStep, Program.cost_append, hB.no_not, hN.no_not]
      size_le_fanIn := by
        simp only [mergeBlockStep, Program.cost_append]
        exact Nat.add_le_add hB.size_le_fanIn (hN.size_le_fanIn hk) }

private theorem buildBlockBundlePrefix_linCount (m b : ℕ) (subNet : ∀ s : ℕ, DualParityNet s)
    (k : ℕ) (hk : k ≤ m ⌈/⌉ b) :
    (buildBlockBundlePrefix m b subNet k hk).linCount =
      ∑ q ∈ range k, (subNet (blockSizeAt m b q)).linCount := by
  induction k with
  | zero => simp [buildBlockBundlePrefix, emptyBundle]
  | succ k ih =>
    rw [buildBlockBundlePrefix, sum_range_succ, ← ih (by omega)]
    rfl

private theorem buildBlockBundlePrefix_cost (m b : ℕ) (subNet : ∀ s : ℕ, DualParityNet s)
    (k : ℕ) (hk : k ≤ m ⌈/⌉ b) (c : signature.Op → ℕ) :
    (buildBlockBundlePrefix m b subNet k hk).program.cost c =
      ∑ q ∈ range k, (subNet (blockSizeAt m b q)).program.cost c := by
  induction k with
  | zero => simp [buildBlockBundlePrefix, emptyBundle]
  | succ k ih =>
    rw [buildBlockBundlePrefix, sum_range_succ, ← ih (by omega)]
    exact Program.cost_append (σ := signature) _ _ _ c

private theorem buildBlockBundlePrefix_inv {m b d : ℕ} (hb : 1 ≤ b)
    (subNet : ∀ s : ℕ, DualParityNet s)
    (hsub : ∀ s : ℕ, NetInv (subNet s) (d + 1))
    (k : ℕ) (hk : k ≤ m ⌈/⌉ b) :
    BundleInv (buildBlockBundlePrefix m b subNet k hk) d
      (fun x q =>
        parity (blockSizeAt m b q.val) fun j =>
          x ⟨q.val * b + j.val, block_index_lt j.isLt⟩) := by
  induction k with
  | zero =>
    dsimp only [buildBlockBundlePrefix]
    convert emptyBundle_inv m d using 1
  | succ k ih =>
    dsimp only [buildBlockBundlePrefix]
    have hstep := mergeBlockStep_inv (blockSizeAt_pos hb (by omega)) _
      (subNet (blockSizeAt m b k)) (fun j => ⟨k * b + j.val, block_index_lt j.isLt⟩) _
      (ih (by omega)) (hsub _)
    convert hstep using 1
    funext x q
    induction q using Fin.lastCases <;>
      simp only [Fin.snoc_last, Fin.snoc_castSucc] <;> rfl

private theorem goldenRatioNetOfBlocks_inv (blockSize : ℕ → ℕ → ℕ) :
    ∀ (D m : ℕ), NetInv (goldenRatioNetOfBlocks blockSize D m) (max 2 D) := by
  have hbase (m : ℕ) : NetInv (closeBundle (inputBundle m)) 2 :=
    closeBundle_inv (d := 0) id (inputBundle m) (fun x => x) (inputBundle_inv m) (fun _ => rfl)
  intro D
  induction D with
  | zero => exact hbase
  | succ D ih =>
    match D with
    | 0 | 1 => exact hbase
    | d + 2 =>
      intro m
      set b := max 1 (blockSize (d + 3) m)
      have hb : 1 ≤ b := le_max_left _ _
      have hR : 1 ≤ m → 1 ≤ m ⌈/⌉ b := fun hm =>
        Nat.pos_of_ne_zero fun h0 => by
          have := Nat.le_ceilDiv_mul (a := m) (by omega : 0 < b)
          rw [h0, Nat.zero_mul] at this
          omega
      have hB := buildBlockBundlePrefix_inv (m := m) (b := b) (d := d + 1) hb
        (fun s => goldenRatioNetOfBlocks blockSize (d + 2) s)
        (fun s => by simpa only [Nat.max_eq_right (by omega : 2 ≤ d + 2)] using ih s)
        (m ⌈/⌉ b) le_rfl
      rw [show max 2 (d + 3) = (d + 1) + 2 by omega]
      simpa only [goldenRatioNetOfBlocks] using
        closeBundle_inv (d := d + 1) hR _ _ hB fun x => (parity_eq_parity_blocks hb x).symm

private theorem goldenRatioNetOfBlocks_fanIn_succ (blockSize : ℕ → ℕ → ℕ) (d m : ℕ) :
    let b := max 1 (blockSize (d + 3) m)
    let R := m ⌈/⌉ b
    (goldenRatioNetOfBlocks blockSize (d + 3) m).program.cost Op.arity =
      (∑ q ∈ range R,
        (goldenRatioNetOfBlocks blockSize (d + 2) (blockSizeAt m b q)).program.cost Op.arity) +
      2 * (R / 2) *
        (∑ q ∈ range R, (goldenRatioNetOfBlocks blockSize (d + 2) (blockSizeAt m b q)).linCount) +
      2 * (R + 2 * (R / 2)) := by
  simp only [goldenRatioNetOfBlocks, closeBundle_fanIn, buildBlockBundlePrefix_cost,
    buildBlockBundlePrefix_linCount]

private theorem depth_goldenRatioNetOfBlocks_toParityCircuit_le (blockSize : ℕ → ℕ → ℕ)
    {D : ℕ} (hD : 2 ≤ D) (m : ℕ) :
    (goldenRatioNetOfBlocks blockSize D m).toParityCircuit.depth ≤ D := by
  refine (Circuit.depth_le_iff _).2 fun _ => ?_
  have h := (goldenRatioNetOfBlocks_inv blockSize D m).par_depth.1
  rwa [Nat.max_eq_right hD] at h

/-! ### Layer-0 dual-input circuit -/

/-- Layer-0 dual-rail input preparation `(x, !x)` using `m` negation gates (`depth ≤ 1`,
`depthWith thresholdCost = 0`, `totalFanIn = m`). -/
private def dualInputCircuit (m : ℕ) : Circuit signature m (m + m) :=
  (Circuit.id signature m).append (Circuit.pi fun i : Fin m => Circuit.oneGate .not fun _ => i)

private theorem eval_dualInputCircuit (m : ℕ) (x : BitString m) :
    (dualInputCircuit m).eval interpretation x = AltFormula.literals x := by
  rw [dualInputCircuit, Circuit.eval_append, Circuit.eval_pi]
  rfl

private theorem depth_dualInputCircuit_le (m : ℕ) : (dualInputCircuit m).depth ≤ 1 := by
  circuit_bound [dualInputCircuit, Circuit.id]

private theorem depthWith_dualInputCircuit (m : ℕ) :
    (dualInputCircuit m).depthWith thresholdCost = 0 := by
  apply Nat.eq_zero_of_le_zero
  circuit_bound [dualInputCircuit, Circuit.id, thresholdCost_not]

private theorem totalFanIn_dualInputCircuit (m : ℕ) :
    (dualInputCircuit m).totalFanIn = m := by
  unfold Circuit.totalFanIn dualInputCircuit
  rw [Circuit.cost_program_append (σ := signature), Circuit.cost_program_pi (σ := signature)]
  change 0 + ∑ _ : Fin m, (0 + 1) = m
  simp

private theorem size_dualInputCircuit (m : ℕ) : (dualInputCircuit m).size = m := by
  simp [dualInputCircuit, Circuit.id]

/-! ### Optimal Fibonacci block-size schedule and exact wire recurrence -/

/-- Block-size exponent `β_D = (F_D - 1) / (F_{D+1} - 1)` for depth `D ≥ 3`. -/
private noncomputable def fibBeta (D : ℕ) : ℝ :=
  ((Nat.fib D : ℝ) - 1) / ((Nat.fib (D + 1) : ℝ) - 1)

/-- Linear-width exponent `κ_D = F_{D-1} / (F_{D+1} - 1)`. -/
private noncomputable def fibKappa (D : ℕ) : ℝ :=
  (Nat.fib (D - 1) : ℝ) / ((Nat.fib (D + 1) : ℝ) - 1)

/-- Excess wire exponent `ε_D = 1 / (F_{D+1} - 1)`. -/
private noncomputable def fibEps (D : ℕ) : ℝ :=
  1 / ((Nat.fib (D + 1) : ℝ) - 1)

/-- Optimal Fibonacci block-size schedule `b = max 1 ⌊m ^ β_D⌋₊`. -/
private noncomputable def fibBlockSize (D m : ℕ) : ℕ :=
  max 1 ⌊(m : ℝ) ^ fibBeta D⌋₊

private theorem fibKappa_two : fibKappa 2 = 1 := by
  unfold fibKappa
  rw [show Nat.fib (2 - 1) = 1 by decide, show Nat.fib 3 = 2 by decide]
  norm_num

private theorem fibEps_two : fibEps 2 = 1 := by
  unfold fibEps
  rw [show Nat.fib 3 = 2 by decide]
  norm_num

private theorem fibBeta_nonneg {D : ℕ} (hD : 3 ≤ D) : 0 ≤ fibBeta D := by
  unfold fibBeta
  have h1 : (0 : ℝ) < (Nat.fib D : ℝ) - 1 := by
    simpa only [show D - 1 + 1 = D by omega] using fib_succ_sub_one_pos (D := D - 1) (by omega)
  have h2 := fib_succ_sub_one_pos (D := D) (by omega)
  positivity

private theorem fibKappa_nonneg {D : ℕ} (hD : 2 ≤ D) : 0 ≤ fibKappa D := by
  unfold fibKappa
  have hden := fib_succ_sub_one_pos hD
  positivity

private theorem fibEps_nonneg {D : ℕ} (hD : 2 ≤ D) : 0 ≤ fibEps D := by
  unfold fibEps
  have hden := fib_succ_sub_one_pos hD
  positivity

private theorem one_sub_fibBeta {D : ℕ} (hD : 3 ≤ D) :
    1 - fibBeta D = fibKappa D := by
  unfold fibBeta fibKappa
  have hden : (Nat.fib (D + 1) : ℝ) - 1 ≠ 0 := (fib_succ_sub_one_pos (by omega)).ne'
  have hfib : (Nat.fib (D + 1) : ℝ) = (Nat.fib (D - 1) : ℝ) + (Nat.fib D : ℝ) := by
    simpa only [show D - 1 + 2 = D + 1 by omega, show D - 1 + 1 = D by omega] using
      fib_cast_add_two (D - 1)
  field_simp [hden]
  linarith

private theorem fibBeta_mul_fibEps_pred {D : ℕ} (hD : 3 ≤ D) :
    fibBeta D * fibEps (D - 1) = fibEps D := by
  unfold fibBeta fibEps
  have hnum : D - 1 + 1 = D := by omega
  have hD0 : (Nat.fib D : ℝ) - 1 ≠ 0 := by
    simpa only [hnum] using (fib_succ_sub_one_pos (D := D - 1) (by omega)).ne'
  have hD1 : (Nat.fib (D + 1) : ℝ) - 1 ≠ 0 := (fib_succ_sub_one_pos (by omega)).ne'
  rw [hnum]
  field_simp [hD0, hD1]

private theorem two_mul_one_sub_fibBeta_add_mul_fibKappa {D : ℕ} (hD : 3 ≤ D) :
    2 * (1 - fibBeta D) + fibBeta D * fibKappa (D - 1) = 1 + fibEps D := by
  obtain ⟨k, rfl⟩ : ∃ k, D = k + 3 := ⟨D - 3, by omega⟩
  rw [one_sub_fibBeta (by omega)]
  unfold fibBeta fibKappa fibEps
  rw [show k + 3 - 1 = k + 2 by omega, show k + 2 - 1 = k + 1 by omega]
  have hD0 : (Nat.fib (k + 3) : ℝ) - 1 ≠ 0 := (fib_succ_sub_one_pos (D := k + 2) (by omega)).ne'
  have hD1 : (Nat.fib (k + 4) : ℝ) - 1 ≠ 0 := (fib_succ_sub_one_pos (D := k + 3) (by omega)).ne'
  have h1 := fib_cast_add_two (k + 1)
  have h2 := fib_cast_add_two (k + 2)
  field_simp [hD0, hD1]
  linarith

private theorem fibBlockSize_bounds {D m : ℕ} (hD : 3 ≤ D) (hm : 1 ≤ m) :
    1 ≤ fibBlockSize D m ∧
      (fibBlockSize D m : ℝ) ≤ (m : ℝ) ^ fibBeta D ∧
      (m : ℝ) ^ fibBeta D ≤ 2 * (fibBlockSize D m : ℝ) := by
  have hpow1 : (1 : ℝ) ≤ (m : ℝ) ^ fibBeta D :=
    Real.one_le_rpow (by exact_mod_cast hm) (fibBeta_nonneg hD)
  have hfloor1 : 1 ≤ ⌊(m : ℝ) ^ fibBeta D⌋₊ :=
    Nat.le_floor (by simpa only [Nat.cast_one] using hpow1)
  have hbeq : fibBlockSize D m = ⌊(m : ℝ) ^ fibBeta D⌋₊ := max_eq_right hfloor1
  refine ⟨hbeq ▸ hfloor1, hbeq ▸ Nat.floor_le (by positivity), ?_⟩
  rw [hbeq]
  cast_linarith [Nat.lt_floor_add_one ((m : ℝ) ^ fibBeta D), hfloor1]

private theorem blockSizeAt_rpow_le {m b q : ℕ} {β e : ℝ}
    (hb_le : (b : ℝ) ≤ (m : ℝ) ^ β) (he : 0 ≤ e) :
    (blockSizeAt m b q : ℝ) ^ e ≤ (m : ℝ) ^ (β * e) := by
  calc (blockSizeAt m b q : ℝ) ^ e
      ≤ (b : ℝ) ^ e := by gcongr; exact_mod_cast blockSizeAt_le m b q
    _ ≤ ((m : ℝ) ^ β) ^ e := by gcongr
    _ = (m : ℝ) ^ (β * e) := (Real.rpow_mul (Nat.cast_nonneg m) β e).symm

private theorem ceilDiv_fibBlockSize_le {D m : ℕ} (hD : 3 ≤ D) (hm : 1 ≤ m) :
    ((m ⌈/⌉ fibBlockSize D m : ℕ) : ℝ) ≤ 3 * (m : ℝ) ^ fibKappa D := by
  obtain ⟨hb1, _, hpow_le⟩ := fibBlockSize_bounds hD hm
  set b := fibBlockSize D m
  have hb0 : (0 : ℝ) < (b : ℝ) := by positivity
  have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
  have hR_le : ((m ⌈/⌉ b : ℕ) : ℝ) ≤ (m : ℝ) / (b : ℝ) + 1 := by
    rw [← div_self hb0.ne', ← add_div, le_div_iff₀ hb0]
    exact_mod_cast (Nat.ceilDiv_mul_lt (a := m) (by omega : 0 < b)).le
  have hmb : (m : ℝ) / (b : ℝ) ≤ 2 * (m : ℝ) ^ fibKappa D := by
    rw [← one_sub_fibBeta hD, Real.rpow_sub hm0, Real.rpow_one, ← mul_div_assoc,
      div_le_div_iff₀ hb0 (Real.rpow_pos_of_pos hm0 _)]
    nlinarith
  have h1_le : (1 : ℝ) ≤ (m : ℝ) ^ fibKappa D :=
    Real.one_le_rpow (by exact_mod_cast hm) (fibKappa_nonneg (by omega))
  linarith

/-- Non-inductive linear-layer width bound `linCount ≤ 6 * m ^ κ_D` for all `D ≥ 2`, `m ≥ 1`. -/
private theorem linCount_goldenRatioNet_le {D m : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m) :
    ((goldenRatioNetOfBlocks fibBlockSize D m).linCount : ℝ) ≤ 6 * (m : ℝ) ^ fibKappa D := by
  match D with
  | 0 | 1 => omega
  | 2 =>
    rw [fibKappa_two, Real.rpow_one]
    change ((m + (m / 2 + m / 2) : ℕ) : ℝ) ≤ 6 * (m : ℝ)
    cast_linarith [Nat.div_mul_le_self m 2]
  | d + 3 =>
    have hR := ceilDiv_fibBlockSize_le (D := d + 3) (by omega) hm
    have hbeq : max 1 (fibBlockSize (d + 3) m) = fibBlockSize (d + 3) m :=
      max_eq_right (fibBlockSize_bounds (by omega) hm).1
    dsimp only [goldenRatioNetOfBlocks, closeBundle]
    rw [hbeq]
    cast_linarith [Nat.div_mul_le_self (m ⌈/⌉ fibBlockSize (d + 3) m) 2]

/-- Wire count upper bound for `goldenRatioNetOfBlocks fibBlockSize`:
`W(D, m) ≤ 66 * D * m ^ (1 + 1 / (F_{D+1} - 1))` for all `D ≥ 2` and `m ≥ 1`. -/
private theorem totalFanIn_goldenRatioNet_le {D : ℕ} (hD : 2 ≤ D) :
    ∀ {m : ℕ}, 1 ≤ m →
      ((goldenRatioNetOfBlocks fibBlockSize D m).program.cost Op.arity : ℝ) ≤
        66 * (D : ℝ) * (m : ℝ) ^ (1 + fibEps D) := by
  induction D, hD using Nat.le_induction with
  | base =>
    intro m hm
    have hfan : (goldenRatioNetOfBlocks fibBlockSize 2 m).program.cost Op.arity ≤ 5 * m ^ 2 := by
      change (closeBundle (inputBundle m)).program.cost Op.arity ≤ 5 * m ^ 2
      rw [closeBundle_fanIn]
      change 0 + 2 * (m / 2) * m + 2 * (m + 2 * (m / 2)) ≤ 5 * m ^ 2
      nlinarith [Nat.div_mul_le_self m 2]
    rw [fibEps_two, show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    cast_linarith [sq_nonneg (m : ℝ)]
  | succ d hd ih =>
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
    set D := k + 3
    set b := fibBlockSize D m
    set R := m ⌈/⌉ b
    obtain ⟨hb1, hb_le, _⟩ := fibBlockSize_bounds (D := D) (by omega) hm
    have hR_bound : (R : ℝ) ≤ 3 * (m : ℝ) ^ fibKappa D := ceilDiv_fibBlockSize_le (by omega) hm
    have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    let subNet := fun s => goldenRatioNetOfBlocks fibBlockSize (k + 2) s
    have hfan_eq : (goldenRatioNetOfBlocks fibBlockSize D m).program.cost Op.arity =
        (∑ q ∈ range R, (subNet (blockSizeAt m b q)).program.cost Op.arity) +
        2 * (R / 2) * (∑ q ∈ range R, (subNet (blockSizeAt m b q)).linCount) +
        2 * (R + 2 * (R / 2)) := by
      have hrec := goldenRatioNetOfBlocks_fanIn_succ fibBlockSize k m
      dsimp only at hrec
      rwa [show max 1 (fibBlockSize (k + 3) m) = b from max_eq_right hb1] at hrec
    have hterm1 : (∑ q ∈ range R, ((subNet (blockSizeAt m b q)).program.cost Op.arity : ℝ)) ≤
        66 * ((k + 2 : ℕ) : ℝ) * (m : ℝ) ^ (1 + fibEps D) := by
      have hsum_mq : ∑ q ∈ range R, (blockSizeAt m b q : ℝ) = (m : ℝ) := by
        exact_mod_cast
          (Fin.sum_univ_eq_sum_range _ R).symm.trans (sum_univ_blockSizeAt (m := m) hb1)
      calc ∑ q ∈ range R, ((subNet (blockSizeAt m b q)).program.cost Op.arity : ℝ)
          ≤ ∑ q ∈ range R,
              66 * ((k + 2 : ℕ) : ℝ) * (blockSizeAt m b q : ℝ) * (m : ℝ) ^ fibEps D := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hmq_pos : 1 ≤ blockSizeAt m b q := blockSizeAt_pos hb1 (mem_range.mp hq)
            have hih := ih hmq_pos
            rw [Real.rpow_add (by positivity : (0 : ℝ) < blockSizeAt m b q), Real.rpow_one] at hih
            have hpow := (blockSizeAt_rpow_le (q := q) hb_le (fibEps_nonneg hd)).trans_eq
              (congrArg ((m : ℝ) ^ ·) (fibBeta_mul_fibEps_pred (D := D) (by omega)))
            nlinarith [mul_le_mul_of_nonneg_left hpow
              (by positivity : (0 : ℝ) ≤ 66 * ((k + 2 : ℕ) : ℝ) * blockSizeAt m b q)]
        _ = 66 * ((k + 2 : ℕ) : ℝ) * (∑ q ∈ range R, (blockSizeAt m b q : ℝ)) *
              (m : ℝ) ^ fibEps D := by rw [Finset.mul_sum, Finset.sum_mul]
        _ = 66 * ((k + 2 : ℕ) : ℝ) * (m : ℝ) ^ (1 + fibEps D) := by
            rw [hsum_mq, Real.rpow_add hm0, Real.rpow_one]
            ring
    have hterm2 : (2 * ((R / 2 : ℕ) : ℝ)) *
          (∑ q ∈ range R, ((subNet (blockSizeAt m b q)).linCount : ℝ)) ≤
        54 * (m : ℝ) ^ (1 + fibEps D) := by
      have hsumK : ∑ q ∈ range R, ((subNet (blockSizeAt m b q)).linCount : ℝ) ≤
          (R : ℝ) * (6 * (m : ℝ) ^ (fibBeta D * fibKappa (k + 2))) := by
        simpa only [Finset.card_range, nsmul_eq_mul] using
          Finset.sum_le_card_nsmul (range R) _ _ fun q hq =>
            (linCount_goldenRatioNet_le hd (blockSizeAt_pos hb1 (mem_range.mp hq))).trans
              (mul_le_mul_of_nonneg_left
                (blockSizeAt_rpow_le (q := q) hb_le (fibKappa_nonneg hd)) (by norm_num))
      have h2T : (2 * ((R / 2 : ℕ) : ℝ)) ≤ (R : ℝ) := by cast_linarith [Nat.div_mul_le_self R 2]
      have hR_sq : (R : ℝ) * (R : ℝ) ≤ 9 * (m : ℝ) ^ (2 * (1 - fibBeta D)) := by
        calc (R : ℝ) * (R : ℝ)
            ≤ (3 * (m : ℝ) ^ (1 - fibBeta D)) * (3 * (m : ℝ) ^ (1 - fibBeta D)) := by
              rw [one_sub_fibBeta (by omega)]
              gcongr
          _ = 9 * ((m : ℝ) ^ (1 - fibBeta D) * (m : ℝ) ^ (1 - fibBeta D)) := by ring
          _ = 9 * (m : ℝ) ^ (2 * (1 - fibBeta D)) := by rw [← Real.rpow_add hm0, ← two_mul]
      calc (2 * ((R / 2 : ℕ) : ℝ)) *
              (∑ q ∈ range R, ((subNet (blockSizeAt m b q)).linCount : ℝ))
          ≤ (R : ℝ) * ((R : ℝ) * (6 * (m : ℝ) ^ (fibBeta D * fibKappa (k + 2)))) := by gcongr
        _ = 6 * ((R : ℝ) * (R : ℝ)) * (m : ℝ) ^ (fibBeta D * fibKappa (k + 2)) := by ring
        _ ≤ 6 * (9 * (m : ℝ) ^ (2 * (1 - fibBeta D))) *
              (m : ℝ) ^ (fibBeta D * fibKappa (k + 2)) := by gcongr
        _ = 54 * ((m : ℝ) ^ (2 * (1 - fibBeta D)) *
              (m : ℝ) ^ (fibBeta D * fibKappa (k + 2))) := by ring
        _ = 54 * (m : ℝ) ^ (1 + fibEps D) := by
            rw [← Real.rpow_add hm0, show k + 2 = D - 1 by omega,
              two_mul_one_sub_fibBeta_add_mul_fibKappa (D := D) (by omega)]
    have hterm3 : (2 * ((R : ℝ) + 2 * ((R / 2 : ℕ) : ℝ))) ≤ 12 * (m : ℝ) ^ (1 + fibEps D) := by
      have htop : (2 * ((R : ℝ) + 2 * ((R / 2 : ℕ) : ℝ))) ≤ 4 * (R : ℝ) := by
        cast_linarith [Nat.div_mul_le_self R 2]
      have hκ : fibKappa D ≤ 1 + fibEps D := by
        rw [← one_sub_fibBeta (by omega)]
        linarith [fibBeta_nonneg (D := D) (by omega), fibEps_nonneg (D := D) (by omega)]
      have hpow_le := Real.rpow_le_rpow_of_exponent_le hm1 hκ
      linarith
    have hcast : ((goldenRatioNetOfBlocks fibBlockSize D m).program.cost Op.arity : ℝ) =
        (∑ q ∈ range R, ((subNet (blockSizeAt m b q)).program.cost Op.arity : ℝ)) +
        (2 * ((R / 2 : ℕ) : ℝ)) *
          (∑ q ∈ range R, ((subNet (blockSizeAt m b q)).linCount : ℝ)) +
        (2 * ((R : ℝ) + 2 * ((R / 2 : ℕ) : ℝ))) := by
      rw [hfan_eq]
      push_cast
      ring
    rw [hcast, show ((k + 2 + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) + 1 from Nat.cast_succ (k + 2)]
    linarith

/-- **Golden-ratio all-depth unweighted threshold circuit upper bound for parity**
([PaturiSaks1994], Section 3, Theorem 1, pp. 260–262; [PaturiSaks1990], Section 2, Theorem 1,
p. 399): for every `D ≥ 2` and `m ≥ 1`, there is a `Threshold.signature` circuit computing
`parity m` with threshold depth (`depthWith thresholdCost`) at most `D`, unweighted depth at most
`D + 1`, total incoming wire count (`Circuit.totalFanIn`) at most
`67 * D * m ^ (1 + 1 / (F_{D+1} - 1))`, and gate count at most its total wire count.

Compared with Paturi–Saks Theorem 1, this formalization holds for all `D ≥ 2` (without a
`D = O(log log m)` cutoff), uses unweighted positive threshold gates with Layer-0 negations
(instead of `O(log m)`-bit integer weights), carries an explicit `67 * D` factor and exact
Fibonacci excess `1 / (F_{D+1} - 1)` (cf. `inv_fib_sub_one_le_goldenRatio_pow`), and certifies
`C.size ≤ C.totalFanIn` rather than a separate `O(m)` node bound. -/
theorem exists_goldenRatio_parity_circuit {D m : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m) :
    ∃ C : Circuit signature m 1,
      C.Computes interpretation (single (parity m)) ∧
      C.depthWith thresholdCost ≤ D ∧
      C.depth ≤ D + 1 ∧
      (C.totalFanIn : ℝ) ≤
        67 * (D : ℝ) * (m : ℝ) ^ (1 + 1 / ((Nat.fib (D + 1) : ℝ) - 1)) ∧
      C.size ≤ C.totalFanIn := by
  let net := goldenRatioNetOfBlocks fibBlockSize D m
  let C := net.toParityCircuit.comp (dualInputCircuit m)
  have hnet_d : net.toParityCircuit.depth ≤ D :=
    depth_goldenRatioNetOfBlocks_toParityCircuit_le fibBlockSize hD m
  have hnet_dw : net.toParityCircuit.depthWith thresholdCost ≤ D :=
    (Circuit.depthWith_le_depth (σ := signature) thresholdCost_le_one _).trans hnet_d
  have hdual_d := depth_dualInputCircuit_le m
  have hfan : C.totalFanIn = m + net.program.cost Op.arity := by
    unfold Circuit.totalFanIn C DualParityNet.toParityCircuit
    rw [Circuit.cost_program_comp (σ := signature)]
    exact congrArg (· + _) (totalFanIn_dualInputCircuit m)
  refine ⟨C, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    funext o
    rw [Subsingleton.elim o 0, Circuit.eval_comp, eval_dualInputCircuit, single_apply]
    exact (goldenRatioNetOfBlocks_inv fibBlockSize D m).par_pos x
  · circuit_bound [C, depthWith_dualInputCircuit, hnet_dw]
  · circuit_bound [C, hdual_d, hnet_d]
  · rw [hfan, Nat.cast_add]
    have hnet := totalFanIn_goldenRatioNet_le hD hm
    have hm_le : (m : ℝ) ≤ (m : ℝ) ^ (1 + fibEps D) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm : (1 : ℝ) ≤ m)
          (by linarith [fibEps_nonneg hD] : (1 : ℝ) ≤ 1 + fibEps D)
    have hpow_nn : (0 : ℝ) ≤ (m : ℝ) ^ (1 + fibEps D) := by positivity
    change (m : ℝ) + (net.program.cost Op.arity : ℝ) ≤ 67 * (D : ℝ) * (m : ℝ) ^ (1 + fibEps D)
    cast_nlinarith
  · rw [hfan]
    unfold C DualParityNet.toParityCircuit
    rw [Circuit.size_comp, size_dualInputCircuit]
    exact Nat.add_le_add_left ((goldenRatioNetOfBlocks_inv fibBlockSize D m).size_le_fanIn hm) m

end Threshold

/-! ### Signed-input compilation into `WeightedThreshold.signature` (exact depth `≤ D`) -/

namespace WeightedThreshold

open Cslib.Circuits

/-- Predicate testing whether a wire of a dual-rail `(m + m)`-input program reads a negated input
coordinate (`Fin.natAdd m i`, i.e. index `≥ m`). -/
private def isNegInput {m g : ℕ} : Wire (m + m) g → Bool
  | .input idx => decide (m ≤ idx.val)
  | .gate _ => false

/-- Collapse a dual-rail wire on `m + m` inputs `(x, !x)` onto its underlying `m`-input wire. -/
private def collapseWire {m g : ℕ} : Wire (m + m) g → Wire m g
  | .input idx =>
      if h : idx.val < m then .input ⟨idx.val, h⟩
      else .input ⟨idx.val - m, by omega⟩
  | .gate k => .gate k

/-- Translate one `Threshold` line on `m + m` dual-rail inputs into a `WeightedThreshold` line on
`m` inputs, assigning weight `-1` (and shifting the threshold by `-1`) to negated input wires. -/
private def toWeightedSignedLine {m g : ℕ} (line : Line Threshold.signature (m + m) g) :
    Line signature m g :=
  match line with
  | ⟨.not, wires⟩ =>
      ⟨ofThresholdOp .not, fun a => collapseWire (wires a)⟩
  | ⟨.threshold r j, wires⟩ =>
      let negCount : ℕ := #{a : Fin r | isNegInput (wires a) = true}
      let op : Op :=
        { arity := r
          weight := fun a => if isNegInput (wires a) then (-1 : ℝ) else 1
          threshold := (j : ℝ) - (negCount : ℝ) }
      ⟨op, fun a => collapseWire (wires a)⟩

private def toWeightedSignedProgram {m : ℕ} :
    {g : ℕ} → Program Threshold.signature (m + m) g → Program signature m g
  | _, .empty => .empty
  | _, .gate p line => (toWeightedSignedProgram p).gate (toWeightedSignedLine line)

/-- Eliminate Layer-0 input negations from any zero-`.not` `Threshold` circuit on `m + m` dual-rail
inputs by compiling to `WeightedThreshold.signature` on `m` inputs with `±1` input weights. -/
private def toWeightedSigned {m k : ℕ} (c : Circuit Threshold.signature (m + m) k) :
    Circuit signature m k :=
  ⟨toWeightedSignedProgram c.program, fun o => collapseWire (c.outputs o)⟩

private theorem elim_collapseWire_of_isNegInput_false {m g : ℕ} (x : BitString m)
    (z : Fin g → Bool) {w : Wire (m + m) g} (hw : isNegInput w = false) :
    Wire.elim x z (collapseWire w) = Wire.elim (AltFormula.literals x) z w := by
  cases w with
  | input idx =>
    simp only [isNegInput, decide_eq_false_iff_not, not_le] at hw
    have hidx : idx = Fin.castAdd m ⟨idx.val, hw⟩ := Fin.ext rfl
    simp only [collapseWire, hw, ↓reduceDIte, Wire.elim_input]
    exact ((congrArg (AltFormula.literals x) hidx).trans
      (Threshold.literals_castAdd x ⟨idx.val, hw⟩)).symm
  | gate _ => rfl

private theorem signed_term_eq {m g : ℕ} (x : BitString m) (z : Fin g → Bool)
    (w : Wire (m + m) g) :
    (if isNegInput w = true then (-1 : ℝ) else 1) *
        ((Wire.elim x z (collapseWire w)).toNat : ℝ) =
      ((Wire.elim (AltFormula.literals x) z w).toNat : ℝ) -
        if isNegInput w = true then 1 else 0 := by
  cases hneg : isNegInput w with
  | false =>
    rw [elim_collapseWire_of_isNegInput_false x z hneg]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, sub_zero]
  | true =>
    cases w with
    | gate _ => simp [isNegInput] at hneg
    | input idx =>
      simp only [isNegInput, decide_eq_true_eq] at hneg
      have hnotlt : ¬ idx.val < m := by omega
      have hidx : idx = Fin.natAdd m ⟨idx.val - m, by omega⟩ :=
        Fin.ext (by dsimp only [Fin.natAdd]; omega)
      have hdual : AltFormula.literals x idx = !x ⟨idx.val - m, by omega⟩ :=
        (congrArg (AltFormula.literals x) hidx).trans
          (Threshold.literals_natAdd x ⟨idx.val - m, by omega⟩)
      simp only [collapseWire, hnotlt, ↓reduceDIte, Wire.elim_input, ↓reduceIte, hdual]
      cases x ⟨idx.val - m, by omega⟩ <;> norm_num

private theorem eval_toWeightedSignedLine {m g : ℕ} (line : Line Threshold.signature (m + m) g)
    (hnot : line.op ≠ .not) (x : BitString m) (z : Fin g → Bool) :
    (toWeightedSignedLine line).eval interpretation x z =
      line.eval Threshold.interpretation (AltFormula.literals x) z := by
  obtain ⟨op, wires⟩ := line
  cases op with
  | not => exact (hnot rfl).elim
  | threshold r j =>
    change decide (((j : ℝ) - (#{a : Fin r | isNegInput (wires a) = true} : ℝ)) ≤
      ∑ a : Fin r, (if isNegInput (wires a) = true then (-1 : ℝ) else 1) *
        ((Wire.elim x z (collapseWire (wires a))).toNat : ℝ)) =
      Cslib.threshold r j (fun a => Wire.elim (AltFormula.literals x) z (wires a))
    have hsum : (∑ a : Fin r, (if isNegInput (wires a) = true then (-1 : ℝ) else 1) *
        ((Wire.elim x z (collapseWire (wires a))).toNat : ℝ)) =
        (weight (fun a => Wire.elim (AltFormula.literals x) z (wires a)) : ℝ) -
          (#{a : Fin r | isNegInput (wires a) = true} : ℝ) := by
      simp_rw [signed_term_eq x z]
      rw [Finset.sum_sub_distrib, weight_eq_sum_toNat, Nat.cast_sum, Finset.card_filter,
        Nat.cast_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
    rw [hsum, Cslib.threshold_apply, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    constructor <;> intro h <;> cast_linarith

private theorem eval_toWeightedSignedProgram {m : ℕ} :
    ∀ {g : ℕ} (p : Program Threshold.signature (m + m) g),
      p.cost Threshold.notCost = 0 → ∀ x : BitString m,
        (toWeightedSignedProgram p).eval interpretation x =
          p.eval Threshold.interpretation (AltFormula.literals x)
  | _, .empty, _, _ => funext fun k => k.elim0
  | _, .gate p line, hcost, x => by
    rw [Program.cost_gate] at hcost
    have hp : p.cost Threshold.notCost = 0 := by omega
    have hline : line.op ≠ .not := by
      cases hop : line.op with
      | not => rw [hop] at hcost; change p.cost Threshold.notCost + 1 = 0 at hcost; omega
      | threshold _ _ => intro hc; cases hc
    have ih := eval_toWeightedSignedProgram p hp x
    funext k
    induction k using Fin.lastCases with
    | last =>
      rw [toWeightedSignedProgram, Program.eval_gate_last, Program.eval_gate_last, ih]
      exact eval_toWeightedSignedLine line hline x _
    | cast _ =>
      rw [toWeightedSignedProgram, Program.eval_gate_castSucc, Program.eval_gate_castSucc, ih]

private theorem wire_elim_zero_collapseWire {m g : ℕ} (d : Fin g → ℕ) (w : Wire (m + m) g) :
    Wire.elim (fun _ => 0) d (collapseWire w) = Wire.elim (fun _ => 0) d w := by
  cases w with
  | input _ => dsimp only [collapseWire]; split_ifs <;> rfl
  | gate _ => rfl

private theorem depths_toWeightedSignedProgram {m : ℕ} :
    ∀ {g : ℕ} (p : Program Threshold.signature (m + m) g),
      (toWeightedSignedProgram p).depths = p.depths
  | _, .empty => funext fun k => k.elim0
  | _, .gate p line => by
    have ih := depths_toWeightedSignedProgram p
    funext k
    induction k using Fin.lastCases with
    | last =>
      rw [toWeightedSignedProgram, Program.depths_gate_last, Program.depths_gate_last]
      change (toWeightedSignedLine line).depth
          (Wire.elim (fun _ => 0) (toWeightedSignedProgram p).depths) =
        line.depth (Wire.elim (fun _ => 0) p.depths)
      rw [ih, ← Line.depthWith_one, ← Line.depthWith_one, Line.depthWith_eq_sup,
        Line.depthWith_eq_sup]
      obtain ⟨op, wires⟩ := line
      cases op <;> exact congrArg (· + 1)
        (Finset.sup_congr rfl fun a _ => wire_elim_zero_collapseWire p.depths (wires a))
    | cast _ =>
      rw [toWeightedSignedProgram, Program.depths_gate_castSucc, Program.depths_gate_castSucc, ih]

private theorem cost_arity_toWeightedSignedProgram {m : ℕ} :
    ∀ {g : ℕ} (p : Program Threshold.signature (m + m) g),
      (toWeightedSignedProgram p).cost Op.arity = p.cost Threshold.Op.arity
  | _, .empty => rfl
  | _, .gate p line => by
    rw [toWeightedSignedProgram, Program.cost_gate, Program.cost_gate,
      cost_arity_toWeightedSignedProgram p]
    obtain ⟨op, _⟩ := line
    cases op <;> rfl

private theorem depth_toWeightedSigned {m k : ℕ} (c : Circuit Threshold.signature (m + m) k) :
    (toWeightedSigned c).depth = c.depth := by
  have hwd : (toWeightedSigned c).outputDepths = c.outputDepths := by
    funext o
    change Wire.elim (fun _ => 0) (toWeightedSignedProgram c.program).depths
        (collapseWire (c.outputs o)) =
      Wire.elim (fun _ => 0) c.program.depths (c.outputs o)
    rw [depths_toWeightedSignedProgram, wire_elim_zero_collapseWire]
  rw [Circuit.depth, Circuit.depth, hwd]

private theorem wireCount_toWeightedSigned_le {m k : ℕ}
    (c : Circuit Threshold.signature (m + m) k) :
    (toWeightedSigned c).wireCount ≤ c.totalFanIn :=
  (toWeightedSigned c).wireCount_le_cost_arity.trans_eq
    (cost_arity_toWeightedSignedProgram c.program)

private theorem eval_toWeightedSigned {m k : ℕ} (c : Circuit Threshold.signature (m + m) k)
    (hnot : c.program.cost Threshold.notCost = 0)
    (hout : ∀ o : Fin k, ∀ idx : Fin (m + m), c.outputs o = .input idx → idx.val < m)
    (x : BitString m) :
    (toWeightedSigned c).eval interpretation x =
      c.eval Threshold.interpretation (AltFormula.literals x) := by
  funext o
  change Wire.elim x ((toWeightedSignedProgram c.program).eval interpretation x)
      (collapseWire (c.outputs o)) =
    Wire.elim (AltFormula.literals x)
      (c.program.eval Threshold.interpretation (AltFormula.literals x)) (c.outputs o)
  rw [eval_toWeightedSignedProgram c.program hnot x]
  have hneg : isNegInput (c.outputs o) = false := by
    cases hco : c.outputs o with
    | gate _ => rfl
    | input idx =>
      have hlt := hout o idx hco
      simp only [isNegInput, decide_eq_false_iff_not]
      omega
  exact elim_collapseWire_of_isNegInput_false x _ hneg

/-- **Golden-ratio all-depth weighted threshold circuit upper bound for parity**
([PaturiSaks1994], Section 3, Theorem 1, pp. 260–262; [PaturiSaks1990], Section 2, Theorem 1,
p. 399): for every `D ≥ 2` and `m : ℕ`, there is a `WeightedThreshold.signature` circuit computing
`parity m` with exact depth at most `D` (eliminating Layer-0 negations via `±1` input weights) and
active wire count at most `66 * D * m ^ (1 + 1 / (F_{D+1} - 1))`.

Compared with Paturi–Saks Theorem 1, this formalization holds for all `D ≥ 2` and `m : ℕ` (without
a `D = O(log log m)` cutoff), uses `±1` weights under the `≥ threshold` convention (instead of
`O(log m)`-bit integer weights under strict `> 0`), carries an explicit `66 * D` factor and exact
Fibonacci excess `1 / (F_{D+1} - 1)` (cf. `inv_fib_sub_one_le_goldenRatio_pow`), and omits a
separate `O(m)` node-count conjunct. -/
theorem exists_goldenRatio_parity_circuit {D m : ℕ} (hD : 2 ≤ D) :
    ∃ C : Circuit signature m 1,
      C.Computes interpretation (single (parity m)) ∧
      C.depth ≤ D ∧
      (C.wireCount : ℝ) ≤ 66 * (D : ℝ) * (m : ℝ) ^ (1 + 1 / ((Nat.fib (D + 1) : ℝ) - 1)) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · let C : Circuit signature 0 1 := Circuit.oneGate ⟨0, Fin.elim0, 1⟩ Fin.elim0
    refine ⟨C, fun x => funext fun o => ?_, ?_, ?_⟩
    · rw [Subsingleton.elim o 0, single_apply]
      change decide ((1 : ℝ) ≤ ∑ a : Fin 0, _) = parity 0 x
      simp only [Finset.univ_eq_empty, Finset.sum_empty, parity, parityOn_eq_sum]
      norm_num
      rfl
    · have hc : C.depth ≤ 1 := by circuit_bound [C]
      omega
    · have hw : C.wireCount = 0 := Nat.eq_zero_of_le_zero C.wireCount_le_cost_arity
      rw [hw, Nat.cast_zero]
      positivity
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    let net := Threshold.goldenRatioNetOfBlocks Threshold.fibBlockSize D m
    let C := toWeightedSigned net.toParityCircuit
    have hinv := Threshold.goldenRatioNetOfBlocks_inv Threshold.fibBlockSize D m
    refine ⟨C, ?_, ?_, ?_⟩
    · intro x
      funext o
      rw [Subsingleton.elim o 0, single_apply]
      have hout : ∀ j : Fin 1, ∀ idx : Fin (m + m),
          net.toParityCircuit.outputs j = .input idx → idx.val < m := by
        intro _ idx hidx
        obtain ⟨g, hg⟩ := hinv.parPos_isGate
        change net.parPos = .input idx at hidx
        rw [hg] at hidx
        cases hidx
      rw [congrFun (eval_toWeightedSigned net.toParityCircuit hinv.no_not hout x) 0]
      exact hinv.par_pos x
    · rw [depth_toWeightedSigned]
      exact Threshold.depth_goldenRatioNetOfBlocks_toParityCircuit_le Threshold.fibBlockSize hD m
    · exact (Nat.cast_le.mpr (wireCount_toWeightedSigned_le net.toParityCircuit)).trans
        (Threshold.totalFanIn_goldenRatioNet_le hD hm)

end WeightedThreshold

/-! ### Golden-ratio comparison lemma -/

section GoldenRatioBounds

/-- Quantitative Fibonacci-to-golden-ratio excess bound: for all `D ≥ 2`,
`1 / ((Nat.fib (D + 1) : ℝ) - 1) ≤ 4 * Real.goldenRatio ^ (-(D : ℝ))`. -/
theorem inv_fib_sub_one_le_goldenRatio_pow {D : ℕ} (hD : 2 ≤ D) :
    1 / ((Nat.fib (D + 1) : ℝ) - 1) ≤ 4 * Real.goldenRatio ^ (-(D : ℝ)) := by
  have hfib_pos : (0 : ℝ) < (Nat.fib (D + 1) : ℝ) - 1 := fib_succ_sub_one_pos hD
  have hφ_pos : (0 : ℝ) < Real.goldenRatio := Real.goldenRatio_pos
  have hconj : -Real.goldenConj ≤ 1 := by
    linarith [Real.goldenRatio_add_goldenConj, Real.goldenRatio_lt_two]
  have hfib_le : Nat.fib D ≤ Nat.fib (D + 1) := Nat.fib_mono (Nat.le_succ D)
  have h2 : 2 ≤ Nat.fib (D + 1) := (by decide : 2 ≤ Nat.fib 3).trans (Nat.fib_mono (by omega))
  have hpow : Real.goldenRatio ^ D ≤ 4 * ((Nat.fib (D + 1) : ℝ) - 1) := by
    rw [← Real.fib_succ_sub_goldenConj_mul_fib D]
    cast_nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.fib D)]
  rw [Real.rpow_neg hφ_pos.le, Real.rpow_natCast, ← div_eq_mul_inv,
    div_le_div_iff₀ hfib_pos (pow_pos hφ_pos D)]
  linarith

end GoldenRatioBounds

end Cslib.Circuits.Boolean
