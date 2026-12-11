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
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Foundations.Data.BitString.Parity.Weight
import CslibFrontier.Foundations.Data.BitString.WordOps
import CslibFrontier.Foundations.Data.Nat.CeilDiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Golden-ratio all-depth threshold circuits for parity

This module formalizes the recursive positive-threshold parity construction of Impagliazzo,
Paturi, and Saks ([ImpagliazzoPaturiSaks1997]) achieving
`O(D * n ^ (1 + 1 / (F_{D+1} - 1)))` wires at threshold depth `D`, where `F_k = Nat.fib k` is
the `k`-th Fibonacci number (`F_{D+1} ≈ φ^{D+1} / √5` with `φ = Real.goldenRatio`).

## Construction overview

For every `D ≥ 2` and `m ≥ 1`, we recursively build a single shared **zero-internal-`NOT`**
positive-threshold network on `2 * m` dual-rail input wires `(x, !x)` producing:

* `K` dual pairs `(a_u, na_u)` at depth `≤ D - 1` with `na_u = !a_u` and
  `weight a = 2 * T + (parity m x).toNat` (with `2 * T + 1 ≤ K`), and
* explicit dual parity wires `(p, np)` at depth `≤ D` with `p = parity m x` and `np = !parity m x`.

At depth `D ≥ 3`, partitioning `m` inputs into `R = m ⌈/⌉ b` blocks of size at most
`b = max 1 ⌊m ^ β_D⌋₊` (`β_D = (F_D - 1) / (F_{D+1} - 1)`), running depth `D - 1` once per block,
and feeding the combined linear wires (at depth `≤ D - 2`) into `2 * (R / 2)` global threshold
gates (at depth `≤ D - 1`) yields the exact Fibonacci wire recurrence
`W(D, m) ≤ 66 * D * m ^ (1 + 1 / (F_{D+1} - 1))` with no `2 ^ D` blowup.

The parametric construction `Threshold.goldenRatioParityCircuitOfBlocks` is completely computable
for any block-size schedule; instantiating it at the optimal Fibonacci block-size schedule yields
`Threshold.exists_goldenRatio_parity_circuit`.

## Main definitions

* `Cslib.Circuits.Boolean.Threshold.notCost`: gate cost assigning `1` to `.not` and `0` to
  positive threshold gates.
* `Cslib.Circuits.Boolean.Threshold.dualInput`: dual-rail encoding `(x, !x)` on `m + m` bits.
* `Cslib.Circuits.Boolean.Threshold.goldenRatioParityCircuitOfBlocks`: computable parametric
  positive-threshold parity circuit (with Layer-0 input negations only).
* `Cslib.Circuits.Boolean.WeightedThreshold.toWeightedSigned`: exact-depth compilation of any
  zero-`NOT` dual-rail `Threshold` circuit into `WeightedThreshold.signature` via `±1` input
  weights.

## Main results

* `Cslib.Circuits.Boolean.Threshold.exists_goldenRatio_parity_circuit`: for all `D ≥ 2` and
  `m ≥ 1`, a `Threshold.signature` circuit computing `parity m` with threshold depth `≤ D`,
  unweighted depth `≤ D + 1`, `totalFanIn ≤ 67 * D * m ^ (1 + 1 / (F_{D+1} - 1))`, and
  `size ≤ totalFanIn`.
* `Cslib.Circuits.Boolean.WeightedThreshold.exists_goldenRatio_parity_circuit`: for all `D ≥ 2`
  and `m ≥ 1`, a `WeightedThreshold.signature` circuit computing `parity m` with exact depth `≤ D`
  and `wireCount ≤ 66 * D * m ^ (1 + 1 / (F_{D+1} - 1))`.
* `Cslib.Circuits.Boolean.inv_fib_sub_one_le_goldenRatio_pow`: quantitative comparison of the
  Fibonacci excess exponent `1 / (F_{D+1} - 1)` with `Real.goldenRatio ^ (-D)`.

## References

* [R. Impagliazzo, R. Paturi, M. E. Saks, *Size--Depth Tradeoffs for Threshold
  Circuits*][ImpagliazzoPaturiSaks1997]
-/

public section

namespace Cslib.Circuits.Boolean

open Finset BitString

/-! ### Fibonacci helpers -/

section FibonacciHelpers

private theorem fib_ge_two_of_ge_three {D : ℕ} (hD : 3 ≤ D) : 2 ≤ Nat.fib D := by
  have hmono : Nat.fib 3 ≤ Nat.fib D := Nat.fib_mono hD
  have h3 : Nat.fib 3 = 2 := by decide
  omega

private theorem fib_succ_sub_one_pos {D : ℕ} (hD : 2 ≤ D) :
    (0 : ℝ) < (Nat.fib (D + 1) : ℝ) - 1 := by
  have h : (2 : ℝ) ≤ (Nat.fib (D + 1) : ℝ) := by
    exact_mod_cast fib_ge_two_of_ge_three (D := D + 1) (by omega)
  linarith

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
  have hna : na = fun u => !a u := funext hdual
  have hw : weight na = K - weight a := by
    rw [hna, weight_not, Fintype.card_fin]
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
      by_cases h : 2 * (k + 1) ≤ w
      · simp only [h, decide_true, Bool.toNat_true]; omega
      · simp only [h, decide_false, Bool.toNat_false]; omega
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
  have hnb_eq (j : Fin T) : nb j = !decide (2 * (j.val + 1) ≤ weight p) := by
    dsimp only [nb]
    rw [threshold_dual hdual, Cslib.threshold_apply, hwa]
    congr 1
    exact decide_eq_decide.mpr (by omega)
  have hle : weight p / 2 ≤ T := Nat.div_le_div_right (weight_le_length p)
  have hwnb : weight nb = T - weight p / 2 := by
    have h1 : nb = fun j => !decide (2 * (j.val + 1) ≤ weight p) := funext hnb_eq
    rw [h1, weight_not, Fintype.card_fin, weight_evenThresholds hle]
  rw [weight_append, weight_append, hwnb, parity_eq_decide_weight]
  rcases Nat.mod_two_eq_zero_or_one (weight p) with hmod | hmod
  · simp only [hmod, Nat.reduceEqDiff, decide_false, Bool.toNat_false]
    omega
  · simp only [hmod, decide_true, Bool.toNat_true]
    omega

/-- Parity of `m` bits splits across a contiguous partition into `m ⌈/⌉ b` blocks of width
at most `b`. -/
private theorem parity_eq_parity_blocks {m b : ℕ} (hb : 1 ≤ b) (x : BitString m) :
    parity m x =
      parity (m ⌈/⌉ b) fun q =>
        parity (blockSizeAt m b q.val) fun j =>
          x ⟨q.val * b + j.val, block_index_lt j.isLt⟩ := by
  have hprefix : ∀ k : ℕ, k ≤ m ⌈/⌉ b →
      parityOn (univ.filter fun i : Fin m => i.val < k * b) x =
        parity k fun q : Fin k =>
          parity (blockSizeAt m b q.val) fun j =>
            x ⟨q.val * b + j.val, block_index_lt j.isLt⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      have hempty : (univ.filter fun i : Fin m => i.val < 0 * b) = ∅ := by
        ext i
        simp
      rw [hempty, parityOn_empty]
      rfl
    | succ k ih =>
      intro hk
      let S₁ : Finset (Fin m) := univ.filter fun i : Fin m => i.val < k * b
      let S₂ : Finset (Fin m) := univ.filter fun i : Fin m => k * b ≤ i.val ∧ i.val < (k + 1) * b
      have hunion : (univ.filter fun i : Fin m => i.val < (k + 1) * b) = S₁ ∪ S₂ := by
        ext i
        simp only [S₁, S₂, mem_filter, mem_univ, true_and, mem_union]
        have : k * b ≤ (k + 1) * b := Nat.mul_le_mul_right b (Nat.le_succ k)
        omega
      have hdisj : Disjoint S₁ S₂ := disjoint_left.mpr fun i h1 h2 => by
        have := (mem_filter.mp h1).2
        have := (mem_filter.mp h2).2
        omega
      have hS₂ : parityOn S₂ x =
          parity (blockSizeAt m b k) fun j =>
            x ⟨k * b + j.val, block_index_lt j.isLt⟩ := by
        rw [parity, parityOn_eq_sum, parityOn_eq_sum]
        symm
        refine Finset.sum_nbij (fun j : Fin (blockSizeAt m b k) =>
          (⟨k * b + j.val, block_index_lt j.isLt⟩ : Fin m)) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro j _
          have hj := j.isLt
          unfold blockSizeAt at hj
          refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
          · exact Nat.le_add_right _ _
          · dsimp only
            rw [Nat.succ_mul]
            omega
        · intro j₁ _ j₂ _ h
          have hv := congrArg Fin.val h
          dsimp only at hv
          exact Fin.ext (by omega)
        · intro i hi
          obtain ⟨hi1, hi2⟩ := (mem_filter.mp hi).2
          have hsub : i.val - k * b < blockSizeAt m b k := by
            unfold blockSizeAt
            rw [Nat.succ_mul] at hi2
            omega
          exact ⟨⟨i.val - k * b, hsub⟩, mem_univ _, Fin.ext (Nat.add_sub_of_le hi1)⟩
      rw [hunion, parityOn_union hdisj, ih (by omega), hS₂]
      have hsnoc : (fun q : Fin (k + 1) =>
          parity (blockSizeAt m b q.val) fun j =>
            x ⟨q.val * b + j.val, block_index_lt j.isLt⟩) =
          Fin.snoc
            (fun q : Fin k =>
              parity (blockSizeAt m b q.val) fun j =>
                x ⟨q.val * b + j.val, block_index_lt j.isLt⟩)
            (parity (blockSizeAt m b k) fun j =>
              x ⟨k * b + j.val, block_index_lt j.isLt⟩) := by
        funext q
        induction q using Fin.lastCases with
        | last =>
          rw [Fin.snoc_last]
          rfl
        | cast q =>
          rw [Fin.snoc_castSucc]
          rfl
      rw [hsnoc, parity_snoc]
  have hall : (univ.filter fun i : Fin m => i.val < (m ⌈/⌉ b) * b) = univ := by
    have hle : m ≤ (m ⌈/⌉ b) * b := Nat.le_ceilDiv_mul (by omega)
    ext i
    simp only [mem_filter, mem_univ, true_and, iff_true]
    exact lt_of_lt_of_le i.isLt hle
  simpa only [parity, hall] using hprefix (m ⌈/⌉ b) le_rfl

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
      rw [appendLayer]
      have hlast : Fin.natAdd g (Fin.last k) = Fin.last (g + k) := Fin.ext rfl
      rw [hlast, Program.trace_gate_last]
      simp only [Line.mapWires]
      congr 1
      funext a
      exact trace_appendLayer_castAdd p (fun i => lines i.castSucc) I x
        ((lines (Fin.last k)).wires a)
    | cast j =>
      rw [appendLayer]
      have hcast : (Wire.gate (Fin.natAdd g j.castSucc) : Wire n (g + (k + 1))) =
          (Wire.gate (Fin.natAdd g j) : Wire n (g + k)).castSucc := by
        rfl
      rw [hcast, Program.trace_gate_castSucc]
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

/-- Cost assigning `1` to negation gates and `0` to positive threshold gates. A program satisfies
`p.cost notCost = 0` exactly when it uses zero `.not` gates. -/
@[expose] def notCost : Op → ℕ
  | .not => 1
  | .threshold _ _ => 0

/-- Dual-rail input encoding `(x, !x)` as a bit string on `m + m` coordinates. -/
@[expose] def dualInput {m : ℕ} (x : BitString m) : BitString (m + m) :=
  Fin.append x (fun i => !x i)

private theorem dualInput_castAdd {m : ℕ} (x : BitString m) (i : Fin m) :
    dualInput x (Fin.castAdd m i) = x i :=
  Fin.append_left _ _ i

private theorem dualInput_natAdd {m : ℕ} (x : BitString m) (i : Fin m) :
    dualInput x (Fin.natAdd m i) = !x i :=
  Fin.append_right _ _ i

/-- A single shared zero-`NOT` positive-threshold network on `m + m` dual-rail inputs `(x, !x)`,
outputting both a depth-`(D - 1)` dual linear representation (`linPos`, `linNeg`) and a depth-`D`
dual parity pair (`parPos`, `parNeg`). -/
private structure DualParityNet (m : ℕ) where
  /-- Number of gates in the shared program. -/
  size : ℕ
  /-- Shared threshold program on `m + m` dual-rail inputs. -/
  program : Program signature (m + m) size
  /-- Number of dual pairs in the linearized layer. -/
  linCount : ℕ
  /-- Integer offset `T` satisfying `weight linPos = 2 * T + (parity m x).toNat`. -/
  offset : ℕ
  /-- Positive linearized output wires (at depth `≤ D - 1`). -/
  linPos : Fin linCount → Wire (m + m) size
  /-- Complementary linearized output wires (at depth `≤ D - 1`). -/
  linNeg : Fin linCount → Wire (m + m) size
  /-- Positive parity output wire (at depth `≤ D`). -/
  parPos : Wire (m + m) size
  /-- Negative parity output wire (at depth `≤ D`). -/
  parNeg : Wire (m + m) size

/-- Extract the single-output parity circuit on `m + m` dual-rail inputs from a `DualParityNet`. -/
private def DualParityNet.toParityCircuit {m : ℕ} (net : DualParityNet m) :
    Circuit signature (m + m) 1 :=
  ⟨net.program, fun _ => net.parPos⟩

/-- Intermediate parallel bundle of `R` block sub-networks sharing one program on `m + m` inputs. -/
private structure BlockBundle (m R : ℕ) where
  /-- Number of gates in the combined program. -/
  size : ℕ
  /-- Combined threshold program on `m + m` dual-rail inputs. -/
  program : Program signature (m + m) size
  /-- Combined number of linear dual pairs across all `R` blocks. -/
  linCount : ℕ
  /-- Sum of block offsets across all `R` blocks. -/
  offset : ℕ
  /-- Combined positive linear wires (at depth `≤ d`). -/
  linPos : Fin linCount → Wire (m + m) size
  /-- Combined negative linear wires (at depth `≤ d`). -/
  linNeg : Fin linCount → Wire (m + m) size
  /-- Positive block-parity wires (at depth `≤ d + 1`). -/
  parPos : Fin R → Wire (m + m) size
  /-- Negative block-parity wires (at depth `≤ d + 1`). -/
  parNeg : Fin R → Wire (m + m) size

/-- Close a `BlockBundle m R` into a `DualParityNet m` by adding `2 * (R / 2)` global threshold
gates at depth `≤ d + 1` (reading the depth-`≤ d` combined linear wires) and `2` top parity gates
at depth `≤ d + 2`. -/
private def closeBundle {m R : ℕ} (B : BlockBundle m R) : DualParityNet m :=
  let T : ℕ := R / 2
  let midLines : Fin (T + T) → Line signature (m + m) B.size :=
    Fin.append
      (fun j : Fin T => ⟨.threshold B.linCount (2 * (B.offset + j.val + 1)), B.linPos⟩)
      (fun j : Fin T =>
        ⟨.threshold B.linCount (B.linCount + 1 - 2 * (B.offset + j.val + 1)), B.linNeg⟩)
  let p1 : Program signature (m + m) (B.size + (T + T)) := appendLayer B.program midLines
  let bWire : Fin T → Wire (m + m) (B.size + (T + T)) :=
    fun j => .gate (Fin.natAdd B.size (Fin.castAdd T j))
  let nbWire : Fin T → Wire (m + m) (B.size + (T + T)) :=
    fun j => .gate (Fin.natAdd B.size (Fin.natAdd T j))
  let K' : ℕ := R + (T + T)
  let linPos1 : Fin K' → Wire (m + m) (B.size + (T + T)) :=
    Fin.append (fun q => (B.parPos q).castAdd (T + T)) (Fin.append nbWire nbWire)
  let linNeg1 : Fin K' → Wire (m + m) (B.size + (T + T)) :=
    Fin.append (fun q => (B.parNeg q).castAdd (T + T)) (Fin.append bWire bWire)
  let topLines : Fin 2 → Line signature (m + m) (B.size + (T + T)) :=
    ![⟨.threshold K' (2 * T + 1), linPos1⟩, ⟨.threshold K' (K' - 2 * T), linNeg1⟩]
  let p2 : Program signature (m + m) (B.size + (T + T) + 2) := appendLayer p1 topLines
  { size := B.size + (T + T) + 2
    program := p2
    linCount := K'
    offset := T
    linPos := fun u => (linPos1 u).castAdd 2
    linNeg := fun u => (linNeg1 u).castAdd 2
    parPos := .gate (Fin.natAdd (B.size + (T + T)) 0)
    parNeg := .gate (Fin.natAdd (B.size + (T + T)) 1) }

/-- Trivial zero-gate `BlockBundle m m` viewing each input bit as a size-1 block (used for the
depth-2 base case). -/
private def inputBundle (m : ℕ) : BlockBundle m m where
  size := 0
  program := .empty
  linCount := m
  offset := 0
  linPos := fun i => .input (Fin.castAdd m i)
  linNeg := fun i => .input (Fin.natAdd m i)
  parPos := fun i => .input (Fin.castAdd m i)
  parNeg := fun i => .input (Fin.natAdd m i)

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

/-- Append one block sub-network `N : DualParityNet k` reading coordinates via `emb : Fin k → Fin m`
into a `BlockBundle m r`. -/
private def mergeBlockStep {m r k : ℕ} (B : BlockBundle m r) (N : DualParityNet k)
    (emb : Fin k → Fin m) : BlockBundle m (r + 1) :=
  let feed : Fin (k + k) → Wire (m + m) B.size :=
    fun i => .input (Fin.addCases (fun j => Fin.castAdd m (emb j))
      (fun j => Fin.natAdd m (emb j)) i)
  { size := B.size + N.size
    program := B.program.append feed N.program
    linCount := B.linCount + N.linCount
    offset := B.offset + N.offset
    linPos := Fin.append (fun u => (B.linPos u).castAdd N.size)
      (fun v => Program.appendedWire feed (N.linPos v))
    linNeg := Fin.append (fun u => (B.linNeg u).castAdd N.size)
      (fun v => Program.appendedWire feed (N.linNeg v))
    parPos := Fin.snoc (fun q => (B.parPos q).castAdd N.size)
      (Program.appendedWire feed N.parPos)
    parNeg := Fin.snoc (fun q => (B.parNeg q).castAdd N.size)
      (Program.appendedWire feed N.parNeg) }

/-- Build the parallel bundle of the first `k` contiguous blocks of width `b` out of `m` bits,
calling `subNet (blockSizeAt m b q)` on each block `q < k`. -/
private def buildBlockBundlePrefix (m b : ℕ) (subNet : ∀ s : ℕ, DualParityNet s) :
    (k : ℕ) → (k ≤ m ⌈/⌉ b) → BlockBundle m k
  | 0, _ => emptyBundle m
  | k + 1, hk =>
      let prev := buildBlockBundlePrefix m b subNet k (by omega)
      let mk := blockSizeAt m b k
      let emb : Fin mk → Fin m := fun j => ⟨k * b + j.val, block_index_lt j.isLt⟩
      mergeBlockStep prev (subNet mk) emb

/-- Computable parametric recursive zero-`NOT` dual-rail parity network: at depth `D = d + 3`,
partitions `m` bits into blocks of width `max 1 (blockSize (d + 3) m)`. -/
private def goldenRatioNetOfBlocks (blockSize : ℕ → ℕ → ℕ) : (D m : ℕ) → DualParityNet m
  | 0, m => closeBundle (inputBundle m)
  | 1, m => closeBundle (inputBundle m)
  | 2, m => closeBundle (inputBundle m)
  | d + 3, m =>
      let b := max 1 (blockSize (d + 3) m)
      let R := m ⌈/⌉ b
      let B := buildBlockBundlePrefix m b (fun s => goldenRatioNetOfBlocks blockSize (d + 2) s)
        R le_rfl
      closeBundle B

/-! ### Invariants of `closeBundle`, `mergeBlockStep`, and `goldenRatioNetOfBlocks` -/

/-- Semantic, depth, and structural invariant for a `BlockBundle m R` at linear depth `d`. -/
private structure BundleInv {m R : ℕ} (B : BlockBundle m R) (d : ℕ)
    (blockPar : BitString m → BitString R) : Prop where
  lin_dual : ∀ (x : BitString m) (u : Fin B.linCount),
    B.program.trace interpretation (dualInput x) (B.linNeg u) =
      !B.program.trace interpretation (dualInput x) (B.linPos u)
  par_pos : ∀ (x : BitString m) (q : Fin R),
    B.program.trace interpretation (dualInput x) (B.parPos q) = blockPar x q
  par_neg : ∀ (x : BitString m) (q : Fin R),
    B.program.trace interpretation (dualInput x) (B.parNeg q) = !blockPar x q
  lin_weight : ∀ x : BitString m,
    weight (fun u => B.program.trace interpretation (dualInput x) (B.linPos u)) =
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
    N.program.trace interpretation (dualInput x) (N.linNeg u) =
      !N.program.trace interpretation (dualInput x) (N.linPos u)
  lin_weight : ∀ x : BitString m,
    weight (fun u => N.program.trace interpretation (dualInput x) (N.linPos u)) =
      2 * N.offset + (parity m x).toNat
  offset_le : 1 ≤ m → 2 * N.offset + 1 ≤ N.linCount
  par_pos : ∀ x : BitString m,
    N.program.trace interpretation (dualInput x) N.parPos = parity m x
  par_neg : ∀ x : BitString m,
    N.program.trace interpretation (dualInput x) N.parNeg = !parity m x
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
  dsimp only [closeBundle]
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
  let T : ℕ := R / 2
  let midLines : Fin (T + T) → Line signature (m + m) B.size :=
    Fin.append
      (fun j : Fin T => ⟨.threshold B.linCount (2 * (B.offset + j.val + 1)), B.linPos⟩)
      (fun j : Fin T =>
        ⟨.threshold B.linCount (B.linCount + 1 - 2 * (B.offset + j.val + 1)), B.linNeg⟩)
  let p1 : Program signature (m + m) (B.size + (T + T)) := appendLayer B.program midLines
  let bWire : Fin T → Wire (m + m) (B.size + (T + T)) :=
    fun j => .gate (Fin.natAdd B.size (Fin.castAdd T j))
  let nbWire : Fin T → Wire (m + m) (B.size + (T + T)) :=
    fun j => .gate (Fin.natAdd B.size (Fin.natAdd T j))
  let K' : ℕ := R + (T + T)
  let linPos1 : Fin K' → Wire (m + m) (B.size + (T + T)) :=
    Fin.append (fun q => (B.parPos q).castAdd (T + T)) (Fin.append nbWire nbWire)
  let linNeg1 : Fin K' → Wire (m + m) (B.size + (T + T)) :=
    Fin.append (fun q => (B.parNeg q).castAdd (T + T)) (Fin.append bWire bWire)
  let topLines : Fin 2 → Line signature (m + m) (B.size + (T + T)) :=
    ![⟨.threshold K' (2 * T + 1), linPos1⟩, ⟨.threshold K' (K' - 2 * T), linNeg1⟩]
  let p2 : Program signature (m + m) (B.size + (T + T) + 2) := appendLayer p1 topLines
  have hmid_l (j : Fin T) :
      midLines (Fin.castAdd T j) =
        ⟨.threshold B.linCount (2 * (B.offset + j.val + 1)), B.linPos⟩ :=
    Fin.append_left _ _ j
  have hmid_r (j : Fin T) :
      midLines (Fin.natAdd T j) =
        ⟨.threshold B.linCount (B.linCount + 1 - 2 * (B.offset + j.val + 1)), B.linNeg⟩ :=
    Fin.append_right _ _ j
  have htop0 : topLines 0 = ⟨.threshold K' (2 * T + 1), linPos1⟩ := rfl
  have htop1 : topLines 1 = ⟨.threshold K' (K' - 2 * T), linNeg1⟩ := rfl
  have hb_trace (x : BitString m) (j : Fin T) :
      p1.trace interpretation (dualInput x) (bWire j) =
        Cslib.threshold B.linCount (2 * (B.offset + j.val + 1))
          (fun u => B.program.trace interpretation (dualInput x) (B.linPos u)) := by
    dsimp only [p1, bWire]
    rw [trace_appendLayer_natAdd, hmid_l j]
    rfl
  have hnb_trace (x : BitString m) (j : Fin T) :
      p1.trace interpretation (dualInput x) (nbWire j) =
        Cslib.threshold B.linCount (B.linCount + 1 - 2 * (B.offset + j.val + 1))
          (fun u => B.program.trace interpretation (dualInput x) (B.linNeg u)) := by
    dsimp only [p1, nbWire]
    rw [trace_appendLayer_natAdd, hmid_r j]
    rfl
  have hnb_eq_not_b (x : BitString m) (j : Fin T) :
      p1.trace interpretation (dualInput x) (nbWire j) =
        !p1.trace interpretation (dualInput x) (bWire j) := by
    rw [hnb_trace, hb_trace]
    exact threshold_dual (hB.lin_dual x)
  have hlin1_dual (x : BitString m) (u : Fin K') :
      p1.trace interpretation (dualInput x) (linNeg1 u) =
        !p1.trace interpretation (dualInput x) (linPos1 u) := by
    induction u using Fin.addCases with
    | left q =>
      simp only [linNeg1, linPos1, Fin.append_left, p1]
      rw [trace_appendLayer_castAdd, trace_appendLayer_castAdd, hB.par_neg x q, hB.par_pos x q]
    | right u =>
      induction u using Fin.addCases with
      | left j =>
        simp only [linNeg1, linPos1, Fin.append_right, Fin.append_left]
        rw [hnb_eq_not_b x j, Bool.not_not]
      | right j =>
        simp only [linNeg1, linPos1, Fin.append_right]
        rw [hnb_eq_not_b x j, Bool.not_not]
  have hlin1_pos_eq (x : BitString m) :
      (fun u : Fin K' => p1.trace interpretation (dualInput x) (linPos1 u)) =
        Fin.append (blockPar x)
          (Fin.append
            (fun j : Fin T =>
              Cslib.threshold B.linCount (B.linCount + 1 - 2 * (B.offset + j.val + 1))
                (fun u => B.program.trace interpretation (dualInput x) (B.linNeg u)))
            (fun j : Fin T =>
              Cslib.threshold B.linCount (B.linCount + 1 - 2 * (B.offset + j.val + 1))
                (fun u => B.program.trace interpretation (dualInput x) (B.linNeg u)))) := by
    funext u
    induction u using Fin.addCases with
    | left q =>
      simp only [linPos1, Fin.append_left, p1]
      rw [trace_appendLayer_castAdd, hB.par_pos x q]
    | right u =>
      induction u using Fin.addCases with
      | left j =>
        simp only [linPos1, Fin.append_right, Fin.append_left]
        exact hnb_trace x j
      | right j =>
        simp only [linPos1, Fin.append_right]
        exact hnb_trace x j
  have hlin1_weight (x : BitString m) :
      weight (fun u : Fin K' => p1.trace interpretation (dualInput x) (linPos1 u)) =
        2 * T + (parity m x).toNat := by
    rw [hlin1_pos_eq x, weight_linearized_parity (hB.lin_dual x) (hB.lin_weight x), hpar x]
  have hlin1_depth (u : Fin K') :
      p1.wireDepths (linPos1 u) ≤ d + 1 ∧ p1.wireDepths (linNeg1 u) ≤ d + 1 := by
    have hb_d (j : Fin T) : p1.wireDepths (bWire j) ≤ d + 1 := by
      dsimp only [p1, bWire]
      rw [wireDepths_appendLayer_natAdd, hmid_l j]
      exact line_depth_le_succ _ _ fun a => (hB.lin_depth a).1
    have hnb_d (j : Fin T) : p1.wireDepths (nbWire j) ≤ d + 1 := by
      dsimp only [p1, nbWire]
      rw [wireDepths_appendLayer_natAdd, hmid_r j]
      exact line_depth_le_succ _ _ fun a => (hB.lin_depth a).2
    induction u using Fin.addCases with
    | left q =>
      simp only [linPos1, linNeg1, Fin.append_left, p1]
      rw [wireDepths_appendLayer_castAdd, wireDepths_appendLayer_castAdd]
      exact hB.par_depth q
    | right u =>
      induction u using Fin.addCases with
      | left j =>
        simp only [linPos1, linNeg1, Fin.append_right, Fin.append_left]
        exact ⟨hnb_d j, hb_d j⟩
      | right j =>
        simp only [linPos1, linNeg1, Fin.append_right]
        exact ⟨hnb_d j, hb_d j⟩
  refine
    { lin_dual := fun x u => by
        change p2.trace interpretation (dualInput x) ((linNeg1 u).castAdd 2) =
          !p2.trace interpretation (dualInput x) ((linPos1 u).castAdd 2)
        dsimp only [p2]
        rw [trace_appendLayer_castAdd, trace_appendLayer_castAdd]
        exact hlin1_dual x u
      lin_weight := fun x => by
        have heq :
            (fun u : Fin K' => p2.trace interpretation (dualInput x) ((linPos1 u).castAdd 2)) =
            (fun u : Fin K' => p1.trace interpretation (dualInput x) (linPos1 u)) := by
          funext u
          exact trace_appendLayer_castAdd p1 topLines interpretation (dualInput x) (linPos1 u)
        change weight
          (fun u : Fin K' => p2.trace interpretation (dualInput x) ((linPos1 u).castAdd 2)) = _
        rw [heq]
        exact hlin1_weight x
      offset_le := fun hm => by
        have hR1 : 1 ≤ R := hR hm
        change 2 * T + 1 ≤ K'
        dsimp only [K', T]
        omega
      par_pos := fun x => by
        change p2.trace interpretation (dualInput x) (.gate (Fin.natAdd (B.size + (T + T)) 0)) = _
        dsimp only [p2]
        rw [trace_appendLayer_natAdd, htop0]
        change Cslib.threshold K' (2 * T + 1)
          (fun u => p1.trace interpretation (dualInput x) (linPos1 u)) = parity m x
        rw [Cslib.threshold_apply, hlin1_weight x]
        cases parity m x <;> simp
      par_neg := fun x => by
        change p2.trace interpretation (dualInput x) (.gate (Fin.natAdd (B.size + (T + T)) 1)) = _
        dsimp only [p2]
        rw [trace_appendLayer_natAdd, htop1]
        change Cslib.threshold K' (K' - 2 * T)
          (fun u => p1.trace interpretation (dualInput x) (linNeg1 u)) = !parity m x
        have hsub : K' - 2 * T = K' + 1 - (2 * T + 1) := by omega
        rw [hsub, threshold_dual (hlin1_dual x), Cslib.threshold_apply, hlin1_weight x]
        cases parity m x <;> simp
      lin_depth := fun u => by
        change p2.wireDepths ((linPos1 u).castAdd 2) ≤ d + 1 ∧
          p2.wireDepths ((linNeg1 u).castAdd 2) ≤ d + 1
        dsimp only [p2]
        rw [wireDepths_appendLayer_castAdd, wireDepths_appendLayer_castAdd]
        exact hlin1_depth u
      par_depth := by
        change p2.wireDepths (.gate (Fin.natAdd (B.size + (T + T)) 0)) ≤ d + 2 ∧
          p2.wireDepths (.gate (Fin.natAdd (B.size + (T + T)) 1)) ≤ d + 2
        dsimp only [p2]
        rw [wireDepths_appendLayer_natAdd, wireDepths_appendLayer_natAdd, htop0, htop1]
        exact ⟨line_depth_le_succ _ _ fun a => (hlin1_depth a).1,
          line_depth_le_succ _ _ fun a => (hlin1_depth a).2⟩
      no_not := by
        rw [closeBundle_cost, hB.no_not]
        simp [notCost]
      size_le_fanIn := fun hm => by
        have hR1 : 1 ≤ R := hR hm
        change B.size + (T + T) + 2 ≤ (closeBundle B).program.cost Op.arity
        rw [closeBundle_fanIn]
        have hBsz := hB.size_le_fanIn
        have hBlin : 1 ≤ B.linCount := by
          have := hB.offset_le
          omega
        have h1 : T + T ≤ 2 * T * B.linCount := by
          have : 2 * T * 1 ≤ 2 * T * B.linCount := Nat.mul_le_mul_left (2 * T) hBlin
          omega
        dsimp only [T] at h1 ⊢
        omega
      parPos_isGate := ⟨Fin.natAdd (B.size + (T + T)) 0, rfl⟩ }

private theorem inputBundle_inv (m : ℕ) :
    BundleInv (inputBundle m) 0 (fun x => x) where
  lin_dual x u := by
    exact (dualInput_natAdd x u).trans (congrArg (!·) (dualInput_castAdd x u).symm)
  par_pos x q := by
    simp only [inputBundle, Program.trace, Wire.elim_input, dualInput_castAdd]
  par_neg x q := by
    simp only [inputBundle, Program.trace, Wire.elim_input, dualInput_natAdd]
  lin_weight x := by
    change weight (fun u : Fin m => dualInput x (Fin.castAdd m u)) = 2 * 0 + weight x
    simp only [dualInput_castAdd, Nat.mul_zero, Nat.zero_add]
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
  lin_weight _ := by
    simp only [emptyBundle, Nat.mul_zero, Nat.zero_add]
    rfl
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
  let feed : Fin (k + k) → Wire (m + m) B.size :=
    fun i => .input (Fin.addCases (fun j => Fin.castAdd m (emb j))
      (fun j => Fin.natAdd m (emb j)) i)
  have hfeed (x : BitString m) :
      (fun i : Fin (k + k) => B.program.trace interpretation (dualInput x) (feed i)) =
        dualInput (x ∘ emb) := by
    funext i
    induction i using Fin.addCases with
    | left j =>
      simp only [feed, Fin.addCases_left, Program.trace, Wire.elim_input, dualInput_castAdd,
        Function.comp_apply]
    | right j =>
      simp only [feed, Fin.addCases_right, Program.trace, Wire.elim_input, dualInput_natAdd,
        Function.comp_apply]
  have hfeed_depth (i : Fin (k + k)) : B.program.wireDepths (feed i) ≤ 0 := by
    simp [feed]
  have hN_lin_d : ∀ v,
      N.program.wireDepths (N.linPos v) ≤ d ∧ N.program.wireDepths (N.linNeg v) ≤ d := by
    intro v
    simpa only [Nat.add_sub_cancel] using hN.lin_depth v
  refine
    { lin_dual := fun x u => by
        induction u using Fin.addCases with
        | left u =>
          simp only [mergeBlockStep, Fin.append_left]
          rw [Program.trace_append_castAdd, Program.trace_append_castAdd]
          exact hB.lin_dual x u
        | right v =>
          simp only [mergeBlockStep, Fin.append_right]
          rw [Program.trace_append_appendedWire, Program.trace_append_appendedWire]
          change N.program.trace interpretation
              (fun i => B.program.trace interpretation (dualInput x) (feed i)) (N.linNeg v) =
            !N.program.trace interpretation
              (fun i => B.program.trace interpretation (dualInput x) (feed i)) (N.linPos v)
          rw [hfeed x]
          exact hN.lin_dual (x ∘ emb) v
      par_pos := fun x q => by
        induction q using Fin.lastCases with
        | last =>
          simp only [mergeBlockStep, Fin.snoc_last]
          rw [Program.trace_append_appendedWire]
          change N.program.trace interpretation
            (fun i => B.program.trace interpretation (dualInput x) (feed i)) N.parPos = _
          rw [hfeed x]
          exact hN.par_pos (x ∘ emb)
        | cast q =>
          simp only [mergeBlockStep, Fin.snoc_castSucc]
          rw [Program.trace_append_castAdd]
          exact hB.par_pos x q
      par_neg := fun x q => by
        induction q using Fin.lastCases with
        | last =>
          simp only [mergeBlockStep, Fin.snoc_last]
          rw [Program.trace_append_appendedWire]
          change N.program.trace interpretation
            (fun i => B.program.trace interpretation (dualInput x) (feed i)) N.parNeg = _
          rw [hfeed x]
          exact hN.par_neg (x ∘ emb)
        | cast q =>
          simp only [mergeBlockStep, Fin.snoc_castSucc]
          rw [Program.trace_append_castAdd]
          exact hB.par_neg x q
      lin_weight := fun x => by
        have hlin : (fun u : Fin (B.linCount + N.linCount) =>
            (mergeBlockStep B N emb).program.trace interpretation (dualInput x)
              ((mergeBlockStep B N emb).linPos u)) =
            Fin.append
              (fun u => B.program.trace interpretation (dualInput x) (B.linPos u))
              (fun v => N.program.trace interpretation (dualInput (x ∘ emb)) (N.linPos v)) := by
          funext u
          induction u using Fin.addCases with
          | left u =>
            simp only [mergeBlockStep, Fin.append_left]
            exact Program.trace_append_castAdd B.program feed interpretation (dualInput x)
              N.program (B.linPos u)
          | right v =>
            simp only [mergeBlockStep, Fin.append_right]
            rw [Program.trace_append_appendedWire]
            change N.program.trace interpretation
              (fun i => B.program.trace interpretation (dualInput x) (feed i)) (N.linPos v) = _
            rw [hfeed x]
        change weight (fun u : Fin (B.linCount + N.linCount) =>
            (mergeBlockStep B N emb).program.trace interpretation (dualInput x)
              ((mergeBlockStep B N emb).linPos u)) = _
        rw [hlin, weight_append, hB.lin_weight x, hN.lin_weight (x ∘ emb), weight_snoc]
        change 2 * B.offset + weight (blockPar x) + (2 * N.offset + (parity k (x ∘ emb)).toNat) =
          2 * (B.offset + N.offset) + (weight (blockPar x) + (parity k (x ∘ emb)).toNat)
        omega
      offset_le := by
        change 2 * (B.offset + N.offset) + (r + 1) ≤ B.linCount + N.linCount
        have := hB.offset_le
        have := hN.offset_le hk
        omega
      lin_depth := fun u => by
        induction u using Fin.addCases with
        | left u =>
          simp only [mergeBlockStep, Fin.append_left]
          rw [Program.wireDepths_append_castAdd, Program.wireDepths_append_castAdd]
          exact hB.lin_depth u
        | right v =>
          simp only [mergeBlockStep, Fin.append_right]
          constructor
          · exact (Program.wireDepths_append_appendedWire_le B.program feed hfeed_depth N.program
              (N.linPos v)).trans (by simpa only [Nat.add_zero] using (hN_lin_d v).1)
          · exact (Program.wireDepths_append_appendedWire_le B.program feed hfeed_depth N.program
              (N.linNeg v)).trans (by simpa only [Nat.add_zero] using (hN_lin_d v).2)
      par_depth := fun q => by
        induction q using Fin.lastCases with
        | last =>
          simp only [mergeBlockStep, Fin.snoc_last]
          constructor
          · exact (Program.wireDepths_append_appendedWire_le B.program feed hfeed_depth N.program
              N.parPos).trans (by simpa only [Nat.add_zero] using hN.par_depth.1)
          · exact (Program.wireDepths_append_appendedWire_le B.program feed hfeed_depth N.program
              N.parNeg).trans (by simpa only [Nat.add_zero] using hN.par_depth.2)
        | cast q =>
          simp only [mergeBlockStep, Fin.snoc_castSucc]
          rw [Program.wireDepths_append_castAdd, Program.wireDepths_append_castAdd]
          exact hB.par_depth q
      no_not := by
        change (B.program.append feed N.program).cost notCost = 0
        rw [Program.cost_append, hB.no_not, hN.no_not]
      size_le_fanIn := by
        change B.size + N.size ≤ (B.program.append feed N.program).cost Op.arity
        rw [Program.cost_append]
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
    have hfn : (fun (x : BitString m) (q : Fin 0) =>
        parity (blockSizeAt m b q.val) fun j =>
          x ⟨q.val * b + j.val, block_index_lt j.isLt⟩) = fun _ => Fin.elim0 := by
      funext _ q
      exact q.elim0
    rw [hfn]
    exact emptyBundle_inv m d
  | succ k ih =>
    have hprev := ih (by omega)
    have hk_lt : k < m ⌈/⌉ b := by omega
    have hmk_pos : 1 ≤ blockSizeAt m b k := blockSizeAt_pos hb hk_lt
    let emb : Fin (blockSizeAt m b k) → Fin m := fun j => ⟨k * b + j.val, block_index_lt j.isLt⟩
    have hstep := mergeBlockStep_inv hmk_pos _ (subNet (blockSizeAt m b k)) emb _ hprev
      (hsub _)
    have hpar_eq :
        (fun x : BitString m =>
          Fin.snoc
            (fun q : Fin k =>
              parity (blockSizeAt m b q.val) fun j =>
                x ⟨q.val * b + j.val, block_index_lt j.isLt⟩)
            (parity (blockSizeAt m b k) (x ∘ emb))) =
        (fun x (q : Fin (k + 1)) =>
          parity (blockSizeAt m b q.val) fun j =>
            x ⟨q.val * b + j.val, block_index_lt j.isLt⟩) := by
      funext x q
      induction q using Fin.lastCases with
      | last => exact Fin.snoc_last _ _
      | cast q => exact Fin.snoc_castSucc _ _ q
    simpa only [buildBlockBundlePrefix, hpar_eq] using hstep

private theorem goldenRatioNetOfBlocks_inv (blockSize : ℕ → ℕ → ℕ) :
    ∀ (D m : ℕ), NetInv (goldenRatioNetOfBlocks blockSize D m) (max 2 D) := by
  have hbase : ∀ m : ℕ, NetInv (closeBundle (inputBundle m)) 2 :=
    fun m => closeBundle_inv (d := 0) id (inputBundle m) (fun x => x) (inputBundle_inv m)
      (fun _ => rfl)
  intro D
  induction D with
  | zero =>
    intro m
    exact hbase m
  | succ D ih =>
    cases D with
    | zero =>
      intro m
      exact hbase m
    | succ d =>
      cases d with
      | zero =>
        intro m
        exact hbase m
      | succ d =>
        intro m
        let b := max 1 (blockSize (d + 3) m)
        have hb : 1 ≤ b := le_max_left _ _
        let R := m ⌈/⌉ b
        have hR : 1 ≤ m → 1 ≤ R := fun hm => by
          by_contra h
          have h0 : R = 0 := by omega
          have hle : m ≤ R * b := Nat.le_ceilDiv_mul (by omega)
          rw [h0, Nat.zero_mul] at hle
          omega
        have hsub : ∀ s : ℕ,
            NetInv (goldenRatioNetOfBlocks blockSize (d + 2) s) ((d + 1) + 1) := by
          intro s
          simpa only [Nat.max_eq_right (by omega : 2 ≤ d + 2)] using ih s
        have hB := buildBlockBundlePrefix_inv (m := m) (b := b) (d := d + 1) hb
          (fun s => goldenRatioNetOfBlocks blockSize (d + 2) s) hsub R le_rfl
        have hpar : ∀ x : BitString m,
            parity R (fun q =>
              parity (blockSizeAt m b q.val) fun j =>
                x ⟨q.val * b + j.val, block_index_lt j.isLt⟩) = parity m x :=
          fun x => (parity_eq_parity_blocks hb x).symm
        have hmax : max 2 (d + 3) = (d + 1) + 2 := by omega
        rw [hmax]
        simpa only [goldenRatioNetOfBlocks] using closeBundle_inv (d := d + 1) hR _ _ hB hpar

private theorem depth_goldenRatioNetOfBlocks_toParityCircuit_le (blockSize : ℕ → ℕ → ℕ)
    {D : ℕ} (hD : 2 ≤ D) (m : ℕ) :
    (goldenRatioNetOfBlocks blockSize D m).toParityCircuit.depth ≤ D := by
  refine (Circuit.depth_le_iff _).2 fun _ => ?_
  have h := (goldenRatioNetOfBlocks_inv blockSize D m).par_depth.1
  rwa [Nat.max_eq_right hD] at h

private theorem eval_goldenRatioNetOfBlocks_toParityCircuit (blockSize : ℕ → ℕ → ℕ)
    (D m : ℕ) (x : BitString m) :
    (goldenRatioNetOfBlocks blockSize D m).toParityCircuit.eval interpretation (dualInput x) 0 =
      parity m x :=
  (goldenRatioNetOfBlocks_inv blockSize D m).par_pos x

/-! ### Layer-0 dual-input circuit and computable `Threshold.signature` parity circuit -/

/-- Layer-0 dual-rail input preparation `(x, !x)` using `m` negation gates (`depth ≤ 1`,
`depthWith thresholdCost = 0`, `totalFanIn = m`). -/
private def dualInputCircuit (m : ℕ) : Circuit signature m (m + m) :=
  (Circuit.id signature m).append (Circuit.pi fun i : Fin m => Circuit.oneGate .not fun _ => i)

private theorem eval_dualInputCircuit (m : ℕ) (x : BitString m) :
    (dualInputCircuit m).eval interpretation x = dualInput x := by
  funext i
  induction i using Fin.addCases with
  | left j =>
    simp only [dualInputCircuit, Circuit.eval_append, Fin.append_left, Circuit.id,
      Circuit.eval_wiring, Function.comp_id, dualInput_castAdd]
  | right j =>
    simp only [dualInputCircuit, Circuit.eval_append, Fin.append_right, Circuit.eval_pi,
      Circuit.eval_oneGate, interpretation_not, dualInput_natAdd]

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

/-- Computable parametric positive-threshold parity circuit on `m` inputs using only Layer-0
negations and `goldenRatioNetOfBlocks`. -/
def goldenRatioParityCircuitOfBlocks (blockSize : ℕ → ℕ → ℕ) (D m : ℕ) :
    Circuit signature m 1 :=
  (goldenRatioNetOfBlocks blockSize D m).toParityCircuit.comp (dualInputCircuit m)

/-- `goldenRatioParityCircuitOfBlocks` computes `parity m` for all `D`, `m`, and any block-size
schedule `blockSize`. -/
theorem computes_goldenRatioParityCircuitOfBlocks (blockSize : ℕ → ℕ → ℕ) (D m : ℕ) :
    (goldenRatioParityCircuitOfBlocks blockSize D m).Computes interpretation
      (single (parity m)) := by
  intro x
  funext o
  have ho : o = 0 := Subsingleton.elim o 0
  subst ho
  simp only [goldenRatioParityCircuitOfBlocks, Circuit.eval_comp, eval_dualInputCircuit,
    single_apply]
  exact eval_goldenRatioNetOfBlocks_toParityCircuit blockSize D m x

/-- Threshold depth (negations free) of `goldenRatioParityCircuitOfBlocks` is at most `D`
for every `D ≥ 2`. -/
theorem depthWith_goldenRatioParityCircuitOfBlocks_le (blockSize : ℕ → ℕ → ℕ) {D : ℕ}
    (hD : 2 ≤ D) (m : ℕ) :
    (goldenRatioParityCircuitOfBlocks blockSize D m).depthWith thresholdCost ≤ D := by
  have hnet : (goldenRatioNetOfBlocks blockSize D m).toParityCircuit.depthWith thresholdCost ≤ D :=
    (Circuit.depthWith_le_depth (σ := signature) thresholdCost_le_one _).trans
      (depth_goldenRatioNetOfBlocks_toParityCircuit_le blockSize hD m)
  circuit_bound [goldenRatioParityCircuitOfBlocks, depthWith_dualInputCircuit, hnet]

/-- Unweighted depth (counting Layer-0 negations) of `goldenRatioParityCircuitOfBlocks` is at most
`D + 1` for every `D ≥ 2`. -/
theorem depth_goldenRatioParityCircuitOfBlocks_le (blockSize : ℕ → ℕ → ℕ) {D : ℕ}
    (hD : 2 ≤ D) (m : ℕ) :
    (goldenRatioParityCircuitOfBlocks blockSize D m).depth ≤ D + 1 := by
  have hnet := depth_goldenRatioNetOfBlocks_toParityCircuit_le blockSize hD m
  have hdual := depth_dualInputCircuit_le m
  circuit_bound [goldenRatioParityCircuitOfBlocks, hdual, hnet]

/-- Total incoming wire count (`Circuit.totalFanIn`) of `goldenRatioParityCircuitOfBlocks` equals
`m` plus the wire count of `goldenRatioNetOfBlocks`. -/
private theorem totalFanIn_goldenRatioParityCircuitOfBlocks (blockSize : ℕ → ℕ → ℕ) (D m : ℕ) :
    (goldenRatioParityCircuitOfBlocks blockSize D m).totalFanIn =
      m + (goldenRatioNetOfBlocks blockSize D m).program.cost Op.arity := by
  unfold Circuit.totalFanIn goldenRatioParityCircuitOfBlocks DualParityNet.toParityCircuit
  rw [Circuit.cost_program_comp (σ := signature)]
  exact congrArg (· + _) (totalFanIn_dualInputCircuit m)

/-- For `m ≥ 1`, every gate in `goldenRatioParityCircuitOfBlocks` has arity at least `1`, so
`size ≤ totalFanIn`. -/
theorem size_goldenRatioParityCircuitOfBlocks_le_totalFanIn (blockSize : ℕ → ℕ → ℕ) (D : ℕ)
    {m : ℕ} (hm : 1 ≤ m) :
    (goldenRatioParityCircuitOfBlocks blockSize D m).size ≤
      (goldenRatioParityCircuitOfBlocks blockSize D m).totalFanIn := by
  rw [totalFanIn_goldenRatioParityCircuitOfBlocks]
  unfold goldenRatioParityCircuitOfBlocks DualParityNet.toParityCircuit
  rw [Circuit.size_comp, size_dualInputCircuit]
  exact Nat.add_le_add_left ((goldenRatioNetOfBlocks_inv blockSize D m).size_le_fanIn hm) m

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
  have h1 : Nat.fib 1 = 1 := by decide
  have h3 : Nat.fib 3 = 2 := by decide
  rw [show (2 - 1 : ℕ) = 1 by rfl, h1, h3]
  norm_num

private theorem fibEps_two : fibEps 2 = 1 := by
  unfold fibEps
  have h3 : Nat.fib 3 = 2 := by decide
  rw [h3]
  norm_num

private theorem fibBeta_nonneg {D : ℕ} (hD : 3 ≤ D) : 0 ≤ fibBeta D := by
  unfold fibBeta
  have h1 : (0 : ℝ) < (Nat.fib D : ℝ) - 1 := by
    have := fib_succ_sub_one_pos (D := D - 1) (by omega)
    simpa only [show D - 1 + 1 = D by omega] using this
  have h2 : (0 : ℝ) < (Nat.fib (D + 1) : ℝ) - 1 := fib_succ_sub_one_pos (by omega)
  exact div_nonneg h1.le h2.le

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
    have := fib_cast_add_two (D - 1)
    simpa only [show D - 1 + 2 = D + 1 by omega, show D - 1 + 1 = D by omega] using this
  field_simp [hden]
  linarith

private theorem fibBeta_mul_fibEps_pred {D : ℕ} (hD : 3 ≤ D) :
    fibBeta D * fibEps (D - 1) = fibEps D := by
  unfold fibBeta fibEps
  have hnum_eq : D - 1 + 1 = D := by omega
  rw [hnum_eq]
  have hD0 : (Nat.fib D : ℝ) - 1 ≠ 0 := by
    have := fib_succ_sub_one_pos (D := D - 1) (by omega)
    simpa only [hnum_eq] using this.ne'
  have hD1 : (Nat.fib (D + 1) : ℝ) - 1 ≠ 0 := (fib_succ_sub_one_pos (by omega)).ne'
  field_simp [hD0, hD1]

private theorem two_mul_one_sub_fibBeta_add_mul_fibKappa {D : ℕ} (hD : 3 ≤ D) :
    2 * (1 - fibBeta D) + fibBeta D * fibKappa (D - 1) = 1 + fibEps D := by
  rw [one_sub_fibBeta hD]
  unfold fibBeta fibKappa fibEps
  have hD_eq : D - 1 + 1 = D := by omega
  have hD2_eq : D - 1 - 1 = D - 2 := by omega
  rw [hD_eq, hD2_eq]
  have hD0 : (Nat.fib D : ℝ) - 1 ≠ 0 := by
    have := fib_succ_sub_one_pos (D := D - 1) (by omega)
    simpa only [hD_eq] using this.ne'
  have hD1 : (Nat.fib (D + 1) : ℝ) - 1 ≠ 0 := (fib_succ_sub_one_pos (by omega)).ne'
  have hfib1 : (Nat.fib D : ℝ) = (Nat.fib (D - 2) : ℝ) + (Nat.fib (D - 1) : ℝ) := by
    have := fib_cast_add_two (D - 2)
    simpa only [show D - 2 + 2 = D by omega, show D - 2 + 1 = D - 1 by omega] using this
  have hfib2 : (Nat.fib (D + 1) : ℝ) = (Nat.fib (D - 1) : ℝ) + (Nat.fib D : ℝ) := by
    have := fib_cast_add_two (D - 1)
    simpa only [show D - 1 + 2 = D + 1 by omega, show D - 1 + 1 = D by omega] using this
  field_simp [hD0, hD1]
  linarith

private theorem fibKappa_le_one_add_fibEps {D : ℕ} (hD : 3 ≤ D) :
    fibKappa D ≤ 1 + fibEps D := by
  rw [← one_sub_fibBeta hD]
  have hβ := fibBeta_nonneg hD
  have hε := fibEps_nonneg (by omega : 2 ≤ D)
  linarith

private theorem fibBlockSize_bounds {D m : ℕ} (hD : 3 ≤ D) (hm : 1 ≤ m) :
    1 ≤ fibBlockSize D m ∧
      (fibBlockSize D m : ℝ) ≤ (m : ℝ) ^ fibBeta D ∧
      (m : ℝ) ^ fibBeta D ≤ 2 * (fibBlockSize D m : ℝ) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpow1 : (1 : ℝ) ≤ (m : ℝ) ^ fibBeta D := Real.one_le_rpow hm1 (fibBeta_nonneg hD)
  have hfloor1 : 1 ≤ ⌊(m : ℝ) ^ fibBeta D⌋₊ :=
    Nat.le_floor (by simpa only [Nat.cast_one] using hpow1)
  have hbeq : fibBlockSize D m = ⌊(m : ℝ) ^ fibBeta D⌋₊ := max_eq_right hfloor1
  refine ⟨by rw [hbeq]; exact hfloor1, ?_, ?_⟩
  · rw [hbeq]
    exact Nat.floor_le (by positivity)
  · rw [hbeq]
    have hlt := Nat.lt_floor_add_one ((m : ℝ) ^ fibBeta D)
    have hf1 : (1 : ℝ) ≤ (⌊(m : ℝ) ^ fibBeta D⌋₊ : ℝ) := Nat.one_le_cast.mpr hfloor1
    linarith

private theorem blockSizeAt_rpow_le {m b q : ℕ} {β e : ℝ}
    (hb_le : (b : ℝ) ≤ (m : ℝ) ^ β) (he : 0 ≤ e) :
    (blockSizeAt m b q : ℝ) ^ e ≤ (m : ℝ) ^ (β * e) := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hmq_le : (blockSizeAt m b q : ℝ) ≤ (b : ℝ) := by exact_mod_cast blockSizeAt_le m b q
  have h1 : (blockSizeAt m b q : ℝ) ^ e ≤ (b : ℝ) ^ e :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hmq_le he
  have h2 : (b : ℝ) ^ e ≤ ((m : ℝ) ^ β) ^ e := Real.rpow_le_rpow hb0 hb_le he
  rw [← Real.rpow_mul hm0] at h2
  exact h1.trans h2

private theorem ceilDiv_fibBlockSize_le {D m : ℕ} (hD : 3 ≤ D) (hm : 1 ≤ m) :
    ((m ⌈/⌉ fibBlockSize D m : ℕ) : ℝ) ≤ 3 * (m : ℝ) ^ fibKappa D := by
  obtain ⟨hb1, _, hpow_le⟩ := fibBlockSize_bounds hD hm
  set b := fibBlockSize D m
  have hb0 : (0 : ℝ) < (b : ℝ) := by positivity
  have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmul : ((m ⌈/⌉ b : ℕ) : ℝ) * (b : ℝ) ≤ (m : ℝ) + (b : ℝ) := by
    exact_mod_cast (Nat.ceilDiv_mul_lt (a := m) (by omega : 0 < b)).le
  have hR_le : ((m ⌈/⌉ b : ℕ) : ℝ) ≤ (m : ℝ) / (b : ℝ) + 1 := by
    have hdiv := (le_div_iff₀ hb0).mpr hmul
    rw [add_div, div_self hb0.ne'] at hdiv
    exact hdiv
  have hmb : (m : ℝ) / (b : ℝ) ≤ 2 * (m : ℝ) ^ (1 - fibBeta D) := by
    have hpow_pos : (0 : ℝ) < (m : ℝ) ^ fibBeta D := Real.rpow_pos_of_pos hm0 _
    have h1 : (m : ℝ) / (b : ℝ) ≤ 2 * (m : ℝ) / (m : ℝ) ^ fibBeta D := by
      rw [div_le_div_iff₀ hb0 hpow_pos]
      nlinarith
    have h2 : (m : ℝ) / (m : ℝ) ^ fibBeta D = (m : ℝ) ^ (1 - fibBeta D) := by
      rw [Real.rpow_sub hm0, Real.rpow_one]
    rw [mul_div_assoc, h2] at h1
    exact h1
  have h1_le : (1 : ℝ) ≤ (m : ℝ) ^ (1 - fibBeta D) := by
    rw [one_sub_fibBeta hD]
    exact Real.one_le_rpow hm1 (fibKappa_nonneg (by omega))
  rw [one_sub_fibBeta hD] at hmb h1_le
  linarith

/-- Joint induction proving `linCount ≤ 6 * m ^ κ_D` and
`totalFanIn ≤ 66 * D * m ^ (1 + 1 / (F_{D+1} - 1))` for `goldenRatioNetOfBlocks fibBlockSize`. -/
private theorem goldenRatioNet_bounds :
    ∀ {D : ℕ}, 2 ≤ D → ∀ {m : ℕ}, 1 ≤ m →
      ((goldenRatioNetOfBlocks fibBlockSize D m).linCount : ℝ) ≤ 6 * (m : ℝ) ^ fibKappa D ∧
      ((goldenRatioNetOfBlocks fibBlockSize D m).program.cost Op.arity : ℝ) ≤
        66 * (D : ℝ) * (m : ℝ) ^ (1 + fibEps D) := by
  intro D
  induction D with
  | zero =>
    intro hD
    omega
  | succ D ih =>
    cases D with
    | zero =>
      intro hD
      omega
    | succ d =>
      cases d with
      | zero =>
        intro _ m hm
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        constructor
        · rw [fibKappa_two, Real.rpow_one]
          have hlin : (goldenRatioNetOfBlocks fibBlockSize 2 m).linCount ≤ 2 * m := by
            change m + (m / 2 + m / 2) ≤ 2 * m
            omega
          have hlinR : ((goldenRatioNetOfBlocks fibBlockSize 2 m).linCount : ℝ) ≤ 2 * (m : ℝ) := by
            exact_mod_cast hlin
          linarith
        · rw [fibEps_two]
          have hfan :
              (goldenRatioNetOfBlocks fibBlockSize 2 m).program.cost Op.arity ≤ 5 * m ^ 2 := by
            change (closeBundle (inputBundle m)).program.cost Op.arity ≤ 5 * m ^ 2
            rw [closeBundle_fanIn]
            have h0 : (inputBundle m).program.cost Op.arity = 0 := rfl
            have hlin : (inputBundle m).linCount = m := rfl
            rw [h0, hlin]
            have h2m : 2 * (m / 2) ≤ m := by omega
            have hmul : 2 * (m / 2) * m ≤ m * m := Nat.mul_le_mul_right m h2m
            have hm_le_sq : m ≤ m * m := Nat.le_mul_self m
            have hsq : m ^ 2 = m * m := sq m
            omega
          have hfanR : ((goldenRatioNetOfBlocks fibBlockSize 2 m).program.cost Op.arity : ℝ) ≤
              5 * (m : ℝ) ^ (2 : ℕ) := by exact_mod_cast hfan
          have hpow : (m : ℝ) ^ ((1 : ℝ) + 1) = (m : ℝ) ^ (2 : ℕ) := by
            rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
          have h2 : ((0 + 1 + 1 : ℕ) : ℝ) = 2 := by norm_num
          rw [hpow, h2]
          have hmsq : (0 : ℝ) ≤ (m : ℝ) ^ (2 : ℕ) := by positivity
          linarith
      | succ d =>
        intro _ m hm
        set D := d + 3
        have hD3 : 3 ≤ D := by omega
        have hD2 : 2 ≤ d + 2 := by omega
        obtain ⟨hb1, hb_le, _⟩ := fibBlockSize_bounds hD3 hm
        set b := fibBlockSize D m
        have hbeq : max 1 b = b := max_eq_right hb1
        set R := m ⌈/⌉ b
        have hR_bound : (R : ℝ) ≤ 3 * (m : ℝ) ^ fibKappa D := ceilDiv_fibBlockSize_le hD3 hm
        have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        let subNet := fun s => goldenRatioNetOfBlocks fibBlockSize (d + 2) s
        have hlin_bound : ((goldenRatioNetOfBlocks fibBlockSize D m).linCount : ℝ) ≤
            6 * (m : ℝ) ^ fibKappa D := by
          have hlin : (goldenRatioNetOfBlocks fibBlockSize D m).linCount ≤ 2 * R := by
            dsimp only [D, goldenRatioNetOfBlocks, closeBundle]
            rw [hbeq]
            omega
          have hlinR : ((goldenRatioNetOfBlocks fibBlockSize D m).linCount : ℝ) ≤ 2 * (R : ℝ) := by
            exact_mod_cast hlin
          linarith
        refine ⟨hlin_bound, ?_⟩
        -- Exact wire decomposition at depth `D = d + 3`.
        let B := buildBlockBundlePrefix m b subNet R le_rfl
        have hfan_eq : (goldenRatioNetOfBlocks fibBlockSize D m).program.cost Op.arity =
            (∑ q ∈ range R, (subNet (blockSizeAt m b q)).program.cost Op.arity) +
            2 * (R / 2) * (∑ q ∈ range R, (subNet (blockSizeAt m b q)).linCount) +
            2 * (R + 2 * (R / 2)) := by
          have h1 : goldenRatioNetOfBlocks fibBlockSize D m = closeBundle B := by
            have hgen : ∀ b₁ b₂ : ℕ, b₁ = b₂ →
                closeBundle (buildBlockBundlePrefix m b₁ subNet (m ⌈/⌉ b₁) le_rfl) =
                  closeBundle (buildBlockBundlePrefix m b₂ subNet (m ⌈/⌉ b₂) le_rfl) :=
              fun _ _ h => h ▸ rfl
            exact hgen (max 1 b) b hbeq
          rw [h1, closeBundle_fanIn, buildBlockBundlePrefix_cost, buildBlockBundlePrefix_linCount]
        -- Term 1: inner recursive wires `≤ 66 * (d + 2) * m ^ (1 + ε_D)`.
        have hterm1 : (∑ q ∈ range R, ((subNet (blockSizeAt m b q)).program.cost Op.arity : ℝ)) ≤
            66 * ((d + 2 : ℕ) : ℝ) * (m : ℝ) ^ (1 + fibEps D) := by
          have hstep : ∀ q ∈ range R,
              ((subNet (blockSizeAt m b q)).program.cost Op.arity : ℝ) ≤
                66 * ((d + 2 : ℕ) : ℝ) * (blockSizeAt m b q : ℝ) * (m : ℝ) ^ fibEps D := by
            intro q hq
            have hmq_pos : 1 ≤ blockSizeAt m b q := blockSizeAt_pos hb1 (mem_range.mp hq)
            have hih := (ih hD2 hmq_pos).2
            have hmq0 : (0 : ℝ) < (blockSizeAt m b q : ℝ) := by positivity
            have hsplit : (blockSizeAt m b q : ℝ) ^ (1 + fibEps (d + 2)) =
                (blockSizeAt m b q : ℝ) * (blockSizeAt m b q : ℝ) ^ fibEps (d + 2) := by
              rw [Real.rpow_add hmq0, Real.rpow_one]
            have hpow_le : (blockSizeAt m b q : ℝ) ^ fibEps (d + 2) ≤ (m : ℝ) ^ fibEps D :=
              (blockSizeAt_rpow_le (q := q) hb_le (fibEps_nonneg hD2)).trans_eq
                (congrArg ((m : ℝ) ^ ·) (fibBeta_mul_fibEps_pred (D := D) hD3))
            calc ((subNet (blockSizeAt m b q)).program.cost Op.arity : ℝ)
                ≤ 66 * ((d + 2 : ℕ) : ℝ) * ((blockSizeAt m b q : ℝ) *
                    (blockSizeAt m b q : ℝ) ^ fibEps (d + 2)) :=
                  hsplit ▸ hih
              _ = 66 * ((d + 2 : ℕ) : ℝ) * (blockSizeAt m b q : ℝ) *
                    (blockSizeAt m b q : ℝ) ^ fibEps (d + 2) := by ring
              _ ≤ 66 * ((d + 2 : ℕ) : ℝ) * (blockSizeAt m b q : ℝ) * (m : ℝ) ^ fibEps D :=
                  mul_le_mul_of_nonneg_left hpow_le (by positivity)
          have hsum_mq : ∑ q ∈ range R, (blockSizeAt m b q : ℝ) = (m : ℝ) := by
            have := sum_univ_blockSizeAt (m := m) hb1
            rw [Fin.sum_univ_eq_sum_range] at this
            exact_mod_cast this
          calc ∑ q ∈ range R, ((subNet (blockSizeAt m b q)).program.cost Op.arity : ℝ)
              ≤ ∑ q ∈ range R,
                  66 * ((d + 2 : ℕ) : ℝ) * (blockSizeAt m b q : ℝ) * (m : ℝ) ^ fibEps D :=
                Finset.sum_le_sum hstep
            _ = 66 * ((d + 2 : ℕ) : ℝ) * (∑ q ∈ range R, (blockSizeAt m b q : ℝ)) *
                  (m : ℝ) ^ fibEps D := by
                rw [Finset.mul_sum, Finset.sum_mul]
            _ = 66 * ((d + 2 : ℕ) : ℝ) * ((m : ℝ) * (m : ℝ) ^ fibEps D) := by
                rw [hsum_mq]
                ring
            _ = 66 * ((d + 2 : ℕ) : ℝ) * (m : ℝ) ^ (1 + fibEps D) := by
                rw [Real.rpow_add hm0, Real.rpow_one]
        -- Term 2: global threshold layer `≤ 54 * m ^ (1 + ε_D)`.
        have hterm2 : (2 * ((R / 2 : ℕ) : ℝ)) *
              (∑ q ∈ range R, ((subNet (blockSizeAt m b q)).linCount : ℝ)) ≤
            54 * (m : ℝ) ^ (1 + fibEps D) := by
          have hK_each : ∀ q ∈ range R,
              ((subNet (blockSizeAt m b q)).linCount : ℝ) ≤
                6 * (m : ℝ) ^ (fibBeta D * fibKappa (d + 2)) := by
            intro q hq
            have hmq_pos : 1 ≤ blockSizeAt m b q := blockSizeAt_pos hb1 (mem_range.mp hq)
            exact (ih hD2 hmq_pos).1.trans
              (mul_le_mul_of_nonneg_left
                (blockSizeAt_rpow_le (q := q) hb_le (fibKappa_nonneg hD2)) (by norm_num))
          have hsumK : ∑ q ∈ range R, ((subNet (blockSizeAt m b q)).linCount : ℝ) ≤
              (R : ℝ) * (6 * (m : ℝ) ^ (fibBeta D * fibKappa (d + 2))) := by
            calc ∑ q ∈ range R, ((subNet (blockSizeAt m b q)).linCount : ℝ)
                ≤ ∑ _q ∈ range R, (6 * (m : ℝ) ^ (fibBeta D * fibKappa (d + 2))) :=
                  Finset.sum_le_sum hK_each
              _ = (R : ℝ) * (6 * (m : ℝ) ^ (fibBeta D * fibKappa (d + 2))) := by
                  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have h2T' : (2 * ((R / 2 : ℕ) : ℝ)) ≤ (R : ℝ) := by
            have hR2 : (2 * (R / 2) : ℕ) ≤ R := by omega
            have : ((2 * (R / 2) : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR2
            simpa only [Nat.cast_mul, Nat.cast_ofNat] using this
          have hR_sq : (R : ℝ) * (R : ℝ) ≤ 9 * (m : ℝ) ^ (2 * (1 - fibBeta D)) := by
            have hR0 : (0 : ℝ) ≤ (R : ℝ) := by positivity
            have hsq := mul_le_mul hR_bound hR_bound hR0 (by positivity)
            rw [← one_sub_fibBeta hD3] at hsq
            have hmul_pow : (m : ℝ) ^ (1 - fibBeta D) * (m : ℝ) ^ (1 - fibBeta D) =
                (m : ℝ) ^ (2 * (1 - fibBeta D)) := by
              rw [← Real.rpow_add hm0, ← two_mul]
            have h9 : (3 * (m : ℝ) ^ (1 - fibBeta D)) * (3 * (m : ℝ) ^ (1 - fibBeta D)) =
                9 * (m : ℝ) ^ (2 * (1 - fibBeta D)) := by
              rw [← hmul_pow]
              ring
            linarith
          have hexp : (m : ℝ) ^ (2 * (1 - fibBeta D)) * (m : ℝ) ^ (fibBeta D * fibKappa (d + 2)) =
              (m : ℝ) ^ (1 + fibEps D) := by
            rw [← Real.rpow_add hm0]
            congr 1
            exact two_mul_one_sub_fibBeta_add_mul_fibKappa (D := D) hD3
          calc (2 * ((R / 2 : ℕ) : ℝ)) *
                  (∑ q ∈ range R, ((subNet (blockSizeAt m b q)).linCount : ℝ))
              ≤ (R : ℝ) * ((R : ℝ) * (6 * (m : ℝ) ^ (fibBeta D * fibKappa (d + 2)))) :=
                mul_le_mul h2T' hsumK (by positivity) (by positivity)
            _ = 6 * ((R : ℝ) * (R : ℝ)) * (m : ℝ) ^ (fibBeta D * fibKappa (d + 2)) := by ring
            _ ≤ 6 * (9 * (m : ℝ) ^ (2 * (1 - fibBeta D))) *
                  (m : ℝ) ^ (fibBeta D * fibKappa (d + 2)) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact mul_le_mul_of_nonneg_left hR_sq (by norm_num)
            _ = 54 * ((m : ℝ) ^ (2 * (1 - fibBeta D)) *
                  (m : ℝ) ^ (fibBeta D * fibKappa (d + 2))) := by ring
            _ = 54 * (m : ℝ) ^ (1 + fibEps D) := by rw [hexp]
        -- Term 3: top two gates `≤ 12 * m ^ (1 + ε_D)`.
        have hterm3 : (2 * ((R : ℝ) + 2 * ((R / 2 : ℕ) : ℝ))) ≤ 12 * (m : ℝ) ^ (1 + fibEps D) := by
          have htop : 2 * (R + 2 * (R / 2)) ≤ 4 * R := by omega
          have htopR : ((2 * (R + 2 * (R / 2)) : ℕ) : ℝ) ≤ 4 * (R : ℝ) := by exact_mod_cast htop
          have htopR' : (2 * ((R : ℝ) + 2 * ((R / 2 : ℕ) : ℝ))) ≤ 4 * (R : ℝ) := by
            simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using htopR
          have hpow_le : (m : ℝ) ^ fibKappa D ≤ (m : ℝ) ^ (1 + fibEps D) :=
            Real.rpow_le_rpow_of_exponent_le hm1 (fibKappa_le_one_add_fibEps hD3)
          linarith
        -- Combine all three terms: `66 * (d + 2) + 54 + 12 = 66 * (d + 3)`.
        have hcast : ((goldenRatioNetOfBlocks fibBlockSize D m).program.cost Op.arity : ℝ) =
            (∑ q ∈ range R, ((subNet (blockSizeAt m b q)).program.cost Op.arity : ℝ)) +
            (2 * ((R / 2 : ℕ) : ℝ)) *
              (∑ q ∈ range R, ((subNet (blockSizeAt m b q)).linCount : ℝ)) +
            (2 * ((R : ℝ) + 2 * ((R / 2 : ℕ) : ℝ))) := by
          rw [hfan_eq]
          push_cast
          ring
        rw [hcast]
        have hDcast : (D : ℝ) = ((d + 2 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (show D = (d + 2) + 1 by omega)
        rw [hDcast]
        linarith

/-- Wire count upper bound for `goldenRatioNetOfBlocks fibBlockSize`:
`W(D, m) ≤ 66 * D * m ^ (1 + 1 / (F_{D+1} - 1))` for all `D ≥ 2` and `m ≥ 1`. -/
private theorem totalFanIn_goldenRatioNet_le {D m : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m) :
    ((goldenRatioNetOfBlocks fibBlockSize D m).program.cost Op.arity : ℝ) ≤
      66 * (D : ℝ) * (m : ℝ) ^ (1 + 1 / ((Nat.fib (D + 1) : ℝ) - 1)) :=
  (goldenRatioNet_bounds hD hm).2

/-- **Golden-ratio all-depth unweighted threshold circuit upper bound for parity**
([ImpagliazzoPaturiSaks1997]): for every `D ≥ 2` and `m ≥ 1`, there is a `Threshold.signature`
circuit computing `parity m` with threshold depth at most `D`, unweighted depth at most `D + 1`,
total incoming wire count (`Circuit.totalFanIn`) at most
`67 * D * m ^ (1 + 1 / (F_{D+1} - 1))`, and gate count at most its total wire count. -/
theorem exists_goldenRatio_parity_circuit {D m : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m) :
    ∃ C : Circuit signature m 1,
      C.Computes interpretation (single (parity m)) ∧
      C.depthWith thresholdCost ≤ D ∧
      C.depth ≤ D + 1 ∧
      (C.totalFanIn : ℝ) ≤
        67 * (D : ℝ) * (m : ℝ) ^ (1 + 1 / ((Nat.fib (D + 1) : ℝ) - 1)) ∧
      C.size ≤ C.totalFanIn := by
  refine ⟨goldenRatioParityCircuitOfBlocks fibBlockSize D m,
    computes_goldenRatioParityCircuitOfBlocks fibBlockSize D m,
    depthWith_goldenRatioParityCircuitOfBlocks_le fibBlockSize hD m,
    depth_goldenRatioParityCircuitOfBlocks_le fibBlockSize hD m,
    ?_,
    size_goldenRatioParityCircuitOfBlocks_le_totalFanIn fibBlockSize D hm⟩
  rw [totalFanIn_goldenRatioParityCircuitOfBlocks, Nat.cast_add]
  have hnet := totalFanIn_goldenRatioNet_le hD hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
  have heps : (0 : ℝ) ≤ 1 / ((Nat.fib (D + 1) : ℝ) - 1) := fibEps_nonneg hD
  have hm_le : (m : ℝ) ≤ (m : ℝ) ^ (1 + 1 / ((Nat.fib (D + 1) : ℝ) - 1)) := by
    calc (m : ℝ) = (m : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (m : ℝ) ^ (1 + 1 / ((Nat.fib (D + 1) : ℝ) - 1)) :=
          Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
  have hpow_nonneg : (0 : ℝ) ≤ (m : ℝ) ^ (1 + 1 / ((Nat.fib (D + 1) : ℝ) - 1)) := by positivity
  nlinarith

end Threshold

/-! ### Signed-input compilation into `WeightedThreshold.signature` (exact depth `≤ D`) -/

namespace WeightedThreshold

open Cslib.Circuits

/-- Predicate testing whether a wire of a dual-rail `(m + m)`-input program reads a negated input
coordinate (`Fin.natAdd m i`, i.e. index `≥ m`). -/
private def isNegInput {m g : ℕ} : Wire (m + m) g → Bool
  | .input idx => decide (m ≤ idx.val)
  | .gate _ => false

/-- Collapse a dual-rail wire on `m + m` inputs `(x, !x)` onto its underlying `m`-input wire,
mapping both `Fin.castAdd m i` and `Fin.natAdd m i` to `.input i` and preserving gates. -/
private def collapseWire {m g : ℕ} : Wire (m + m) g → Wire m g
  | .input idx =>
      if h : idx.val < m then .input ⟨idx.val, h⟩
      else .input ⟨idx.val - m, by omega⟩
  | .gate k => .gate k

/-- Translate one `Threshold` line on `m + m` dual-rail inputs into a `WeightedThreshold` line on
`m` inputs, assigning weight `-1` (and shifting the threshold by `-1`) to every negated input wire
`.input (Fin.natAdd m i)`. -/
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

/-- Translate a `Threshold` program on `m + m` dual-rail inputs line-by-line into a
`WeightedThreshold` program on `m` inputs. -/
private def toWeightedSignedProgram {m : ℕ} :
    {g : ℕ} → Program Threshold.signature (m + m) g → Program signature m g
  | _, .empty => .empty
  | _, .gate p line => (toWeightedSignedProgram p).gate (toWeightedSignedLine line)

/-- Eliminate Layer-0 input negations from any zero-`.not` `Threshold` circuit on `m + m` dual-rail
inputs by compiling to `WeightedThreshold.signature` on `m` inputs with `±1` input weights. -/
def toWeightedSigned {m k : ℕ} (c : Circuit Threshold.signature (m + m) k) :
    Circuit signature m k :=
  ⟨toWeightedSignedProgram c.program, fun o => collapseWire (c.outputs o)⟩

private theorem elim_collapseWire_of_isNegInput_false {m g : ℕ} (x : BitString m)
    (z : Fin g → Bool) {w : Wire (m + m) g} (hw : isNegInput w = false) :
    Wire.elim x z (collapseWire w) = Wire.elim (Threshold.dualInput x) z w := by
  cases w with
  | input idx =>
    simp only [isNegInput, decide_eq_false_iff_not, not_le] at hw
    have hidx : idx = Fin.castAdd m ⟨idx.val, hw⟩ := Fin.ext rfl
    have hdual : Threshold.dualInput x idx = x ⟨idx.val, hw⟩ :=
      (congrArg (Threshold.dualInput x) hidx).trans (Threshold.dualInput_castAdd x ⟨idx.val, hw⟩)
    simp only [collapseWire, hw, ↓reduceDIte, Wire.elim_input]
    exact hdual.symm
  | gate k => rfl

private theorem signed_term_eq {m g : ℕ} (x : BitString m) (z : Fin g → Bool)
    (w : Wire (m + m) g) :
    (if isNegInput w = true then (-1 : ℝ) else 1) *
        ((Wire.elim x z (collapseWire w)).toNat : ℝ) =
      ((Wire.elim (Threshold.dualInput x) z w).toNat : ℝ) -
        if isNegInput w = true then 1 else 0 := by
  cases hneg : isNegInput w with
  | false =>
    rw [elim_collapseWire_of_isNegInput_false x z hneg]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, sub_zero]
  | true =>
    cases w with
    | gate k => simp [isNegInput] at hneg
    | input idx =>
      simp only [isNegInput, decide_eq_true_eq] at hneg
      have hnotlt : ¬ idx.val < m := by omega
      have hidx : idx = Fin.natAdd m ⟨idx.val - m, by omega⟩ :=
        Fin.ext (by dsimp only [Fin.natAdd]; omega)
      have hdual : Threshold.dualInput x idx = !x ⟨idx.val - m, by omega⟩ :=
        (congrArg (Threshold.dualInput x) hidx).trans
          (Threshold.dualInput_natAdd x ⟨idx.val - m, by omega⟩)
      simp only [collapseWire, hnotlt, ↓reduceDIte, Wire.elim_input, ↓reduceIte]
      rw [hdual]
      cases x ⟨idx.val - m, by omega⟩ <;> norm_num

private theorem eval_toWeightedSignedLine {m g : ℕ} (line : Line Threshold.signature (m + m) g)
    (hnot : line.op ≠ .not) (x : BitString m) (z : Fin g → Bool) :
    (toWeightedSignedLine line).eval interpretation x z =
      line.eval Threshold.interpretation (Threshold.dualInput x) z := by
  obtain ⟨op, wires⟩ := line
  cases op with
  | not => exact (hnot rfl).elim
  | threshold r j =>
    change decide (((j : ℝ) - (#{a : Fin r | isNegInput (wires a) = true} : ℝ)) ≤
      ∑ a : Fin r, (if isNegInput (wires a) = true then (-1 : ℝ) else 1) *
        ((Wire.elim x z (collapseWire (wires a))).toNat : ℝ)) =
      Cslib.threshold r j (fun a => Wire.elim (Threshold.dualInput x) z (wires a))
    have hsum : (∑ a : Fin r, (if isNegInput (wires a) = true then (-1 : ℝ) else 1) *
        ((Wire.elim x z (collapseWire (wires a))).toNat : ℝ)) =
        (weight (fun a => Wire.elim (Threshold.dualInput x) z (wires a)) : ℝ) -
          (#{a : Fin r | isNegInput (wires a) = true} : ℝ) := by
      simp_rw [signed_term_eq x z]
      rw [Finset.sum_sub_distrib, weight_eq_sum_toNat, Nat.cast_sum, Finset.card_filter,
        Nat.cast_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> simp
    rw [hsum, Cslib.threshold_apply, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    constructor <;> intro h
    · exact_mod_cast (by linarith :
        (j : ℝ) ≤ (weight (fun a => Wire.elim (Threshold.dualInput x) z (wires a)) : ℝ))
    · have hR :
          (j : ℝ) ≤ (weight (fun a => Wire.elim (Threshold.dualInput x) z (wires a)) : ℝ) := by
        exact_mod_cast h
      linarith

private theorem eval_toWeightedSignedProgram {m : ℕ} :
    ∀ {g : ℕ} (p : Program Threshold.signature (m + m) g),
      p.cost Threshold.notCost = 0 → ∀ x : BitString m,
        (toWeightedSignedProgram p).eval interpretation x =
          p.eval Threshold.interpretation (Threshold.dualInput x)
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
    | cast k =>
      rw [toWeightedSignedProgram, Program.eval_gate_castSucc, Program.eval_gate_castSucc, ih]

private theorem wire_elim_zero_collapseWire {m g : ℕ} (d : Fin g → ℕ) (w : Wire (m + m) g) :
    Wire.elim (fun _ => 0) d (collapseWire w) = Wire.elim (fun _ => 0) d w := by
  cases w with
  | input idx =>
    dsimp only [collapseWire]
    split_ifs <;> rfl
  | gate k => rfl

private theorem depth_toWeightedSignedLine {m g : ℕ} (line : Line Threshold.signature (m + m) g)
    (d : Fin g → ℕ) :
    (toWeightedSignedLine line).depth (Wire.elim (fun _ => 0) d) =
      line.depth (Wire.elim (fun _ => 0) d) := by
  rw [← Line.depthWith_one, ← Line.depthWith_one, Line.depthWith_eq_sup, Line.depthWith_eq_sup]
  obtain ⟨op, wires⟩ := line
  cases op with
  | not =>
    congr 1
    exact Finset.sup_congr rfl fun a _ => wire_elim_zero_collapseWire d (wires a)
  | threshold r j =>
    congr 1
    exact Finset.sup_congr rfl fun a _ => wire_elim_zero_collapseWire d (wires a)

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
      rw [ih]
      exact depth_toWeightedSignedLine line p.depths
    | cast k =>
      rw [toWeightedSignedProgram, Program.depths_gate_castSucc, Program.depths_gate_castSucc, ih]

private theorem cost_arity_toWeightedSignedProgram {m : ℕ} :
    ∀ {g : ℕ} (p : Program Threshold.signature (m + m) g),
      (toWeightedSignedProgram p).cost Op.arity = p.cost Threshold.Op.arity
  | _, .empty => rfl
  | _, .gate p line => by
    rw [toWeightedSignedProgram, Program.cost_gate, Program.cost_gate,
      cost_arity_toWeightedSignedProgram p]
    obtain ⟨op, wires⟩ := line
    cases op <;> rfl

/-- `toWeightedSigned` preserves circuit depth exactly (no `+ 1` negation-layer overhead). -/
theorem depth_toWeightedSigned {m k : ℕ} (c : Circuit Threshold.signature (m + m) k) :
    (toWeightedSigned c).depth = c.depth := by
  have hwd : (toWeightedSigned c).outputDepths = c.outputDepths := by
    funext o
    change Wire.elim (fun _ => 0) (toWeightedSignedProgram c.program).depths
        (collapseWire (c.outputs o)) =
      Wire.elim (fun _ => 0) c.program.depths (c.outputs o)
    rw [depths_toWeightedSignedProgram, wire_elim_zero_collapseWire]
  rw [Circuit.depth, Circuit.depth, hwd]

/-- `toWeightedSigned` bounds active `wireCount` by the source circuit's `totalFanIn`. -/
theorem wireCount_toWeightedSigned_le {m k : ℕ} (c : Circuit Threshold.signature (m + m) k) :
    (toWeightedSigned c).wireCount ≤ c.totalFanIn :=
  (toWeightedSigned c).wireCount_le_cost_arity.trans_eq
    (cost_arity_toWeightedSignedProgram c.program)

/-- `toWeightedSigned` preserves evaluation on `dualInput x` for every zero-`.not` circuit whose
designated outputs are not negated input wires. -/
theorem eval_toWeightedSigned {m k : ℕ} (c : Circuit Threshold.signature (m + m) k)
    (hnot : c.program.cost Threshold.notCost = 0)
    (hout : ∀ o : Fin k, ∀ idx : Fin (m + m), c.outputs o = .input idx → idx.val < m)
    (x : BitString m) :
    (toWeightedSigned c).eval interpretation x =
      c.eval Threshold.interpretation (Threshold.dualInput x) := by
  funext o
  change Wire.elim x ((toWeightedSignedProgram c.program).eval interpretation x)
      (collapseWire (c.outputs o)) =
    Wire.elim (Threshold.dualInput x)
      (c.program.eval Threshold.interpretation (Threshold.dualInput x)) (c.outputs o)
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
([ImpagliazzoPaturiSaks1997]): for every `D ≥ 2` and `m ≥ 1`, there is a `WeightedThreshold`
circuit computing `parity m` with exact depth at most `D` (eliminating Layer-0 negations via `±1`
input weights) and active wire count at most `66 * D * m ^ (1 + 1 / (F_{D+1} - 1))`. -/
theorem exists_goldenRatio_parity_circuit {D m : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m) :
    ∃ C : Circuit signature m 1,
      C.Computes interpretation (single (parity m)) ∧
      C.depth ≤ D ∧
      (C.wireCount : ℝ) ≤ 66 * (D : ℝ) * (m : ℝ) ^ (1 + 1 / ((Nat.fib (D + 1) : ℝ) - 1)) := by
  let net := Threshold.goldenRatioNetOfBlocks Threshold.fibBlockSize D m
  let C := toWeightedSigned net.toParityCircuit
  have hinv := Threshold.goldenRatioNetOfBlocks_inv Threshold.fibBlockSize D m
  refine ⟨C, ?_, ?_, ?_⟩
  · intro x
    funext o
    have ho : o = 0 := Subsingleton.elim o 0
    subst ho
    have hout : ∀ j : Fin 1, ∀ idx : Fin (m + m),
        net.toParityCircuit.outputs j = .input idx → idx.val < m := by
      intro _ idx hidx
      obtain ⟨g, hg⟩ := hinv.parPos_isGate
      change net.parPos = .input idx at hidx
      rw [hg] at hidx
      cases hidx
    have hev := congrFun (eval_toWeightedSigned net.toParityCircuit hinv.no_not hout x) 0
    rw [hev, single_apply]
    exact Threshold.eval_goldenRatioNetOfBlocks_toParityCircuit Threshold.fibBlockSize D m x
  · rw [depth_toWeightedSigned]
    exact Threshold.depth_goldenRatioNetOfBlocks_toParityCircuit_le Threshold.fibBlockSize hD m
  · have hw : (C.wireCount : ℝ) ≤ (net.program.cost Threshold.Op.arity : ℝ) := by
      exact_mod_cast wireCount_toWeightedSigned_le net.toParityCircuit
    exact hw.trans (Threshold.totalFanIn_goldenRatioNet_le hD hm)

end WeightedThreshold

/-! ### Golden-ratio comparison lemmas -/

section GoldenRatioBounds

private theorem goldenRatio_pow_le_four_mul_fib_sub_one :
    ∀ {D : ℕ}, 2 ≤ D → Real.goldenRatio ^ D ≤ 4 * ((Nat.fib (D + 1) : ℝ) - 1) := by
  intro D
  induction D using Nat.strong_induction_on with
  | _ D ih =>
    intro hD
    have hlt2 : Real.goldenRatio < 2 := Real.goldenRatio_lt_two
    have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
    match D with
    | 0 => omega
    | 1 => omega
    | 2 =>
      have h3 : (Nat.fib 3 : ℝ) = 2 := by exact_mod_cast (by decide : Nat.fib 3 = 2)
      rw [h3]
      linarith
    | 3 =>
      have h4 : (Nat.fib 4 : ℝ) = 3 := by exact_mod_cast (by decide : Nat.fib 4 = 3)
      have h3pow : Real.goldenRatio ^ 3 = Real.goldenRatio * Real.goldenRatio ^ 2 := by ring
      rw [h4, h3pow, hsq]
      have hmul :
          Real.goldenRatio * (Real.goldenRatio + 1) = Real.goldenRatio ^ 2 + Real.goldenRatio := by
        ring
      rw [hmul, hsq]
      linarith
    | k + 4 =>
      have h1 := ih (k + 2) (by omega) (by omega)
      have h2 := ih (k + 3) (by omega) (by omega)
      have hpow : Real.goldenRatio ^ (k + 4) =
          Real.goldenRatio ^ (k + 3) + Real.goldenRatio ^ (k + 2) := by
        have := Real.goldenRatio_pow_sub_goldenRatio_pow (k + 2)
        linarith
      have hfib : (Nat.fib (k + 5) : ℝ) =
          (Nat.fib (k + 3) : ℝ) + (Nat.fib (k + 4) : ℝ) := by
        exact_mod_cast Nat.fib_add_two (n := k + 3)
      rw [show k + 4 + 1 = k + 5 by omega, hpow, hfib]
      linarith

/-- Quantitative Fibonacci-to-golden-ratio excess bound: for all `D ≥ 2`,
`((Nat.fib (D + 1) : ℝ) - 1)⁻¹ ≤ 4 * Real.goldenRatio ^ (-(D : ℝ))`. -/
theorem inv_fib_sub_one_le_goldenRatio_pow {D : ℕ} (hD : 2 ≤ D) :
    ((Nat.fib (D + 1) : ℝ) - 1)⁻¹ ≤ 4 * Real.goldenRatio ^ (-(D : ℝ)) := by
  have hfib_pos : (0 : ℝ) < (Nat.fib (D + 1) : ℝ) - 1 := fib_succ_sub_one_pos hD
  have hφ_pos : (0 : ℝ) < Real.goldenRatio := Real.goldenRatio_pos
  have hpow_pos : (0 : ℝ) < Real.goldenRatio ^ D := pow_pos hφ_pos D
  have hbound : Real.goldenRatio ^ D ≤ 4 * ((Nat.fib (D + 1) : ℝ) - 1) :=
    goldenRatio_pow_le_four_mul_fib_sub_one hD
  rw [Real.rpow_neg hφ_pos.le, Real.rpow_natCast, ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ hfib_pos hpow_pos]
  linarith

end GoldenRatioBounds

end Cslib.Circuits.Boolean
