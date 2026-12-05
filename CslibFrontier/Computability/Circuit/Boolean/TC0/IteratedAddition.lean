/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Languages.Slice
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import CslibFrontier.Computability.Circuit.Boolean.Threshold
public import CslibFrontier.Foundations.Data.BitString.Basic
import Cslib.Computability.Circuit.Composition
import Cslib.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.Boolean.AC0
import CslibFrontier.Computability.Circuit.Boolean.ConstDepth
import CslibFrontier.Computability.Circuit.Boolean.Threshold.Parity
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.BitVec
import CslibFrontier.Foundations.Data.BitString.Propagation
import CslibFrontier.Foundations.Data.BitString.Threshold
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.Radix.Digit
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.BitVec
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant-Depth Threshold (`TC⁰`) Circuits for Iterated Addition

Non-uniform constant-depth, polynomial-size, polynomial-fan-in unweighted threshold circuits
(`Cslib.Circuits.Boolean.Threshold`) for iterated addition of `m` unsigned `L`-bit integers
encoded least-significant-bit first via `Cslib.BitString.equivFin`, after the `log n`-block
even/odd split hint of [Immerman, Chapter 5, Exercise 5.29(1) (pp. 111–112)][Immerman1999].

These are nonuniform steps, not the cited results. Immerman's Exercise 5.29(1) asks for
first-order uniform `ThC⁰` (Definition 5.17, pp. 105–106), and the iterated-addition remark of
[Hesse, Allender, and Barrington, Section 2.2, preprint p. 5][HesseAllenderBarrington2002] is made
for DLOGTIME-uniform `TC⁰`; both uniform statements remain open
([#10992](https://github.com/cslib-community/cslib-frontier/issues/10992)), and nothing here is
registered in the results inventory.

Each `L`-bit summand is split into blocks of width `b = max 1 ⌈log₂(m + 1)⌉`. Each block sum
is bounded by `m * (2 ^ b - 1) < 2 ^ (2 * b)` and computed in constant depth by unweighted
threshold gates (`weightedSumEq`). Even- and odd-indexed block sums occupy disjoint `2 * b`-bit
windows and are added by an `AC⁰` carry-lookahead adder (`ac0Add`), yielding `iteratedAddCircuit`
of depth `≤ 10`. Reusable constant-depth threshold primitives (`thOr`, `weightedSumEq`,
`ac0LtConst`, `ac0SubConst`, `depth_comapOutputs_le`, `exists_thresholdCircuit_testBit`) are also
exported for `CslibFrontier/Computability/Circuit/Boolean/TC0/IteratedProduct.lean`.

## Model and scope

`Cslib.Circuits.Boolean.TC0` is **non-uniform** `TC⁰` (`ConstDepth Threshold.interpretation =
ConstDepth (Unbounded.extInterpretation majority)`), without first-order, logspace, or
polynomial-time uniformity (unlike `Immerman1999` Definition 5.17's FO-uniform `ThC⁰` and
`Vollmer1999`'s uniform approach). `iteratedAddCircuit` is a `noncomputable` non-uniform circuit
family (using classical `Fintype.equivFinOfCardEq` in `weightedSumGe`), paired with explicit
polynomial `FanInAtMost` bounds strengthening bare gate-count `TC0`. `val_eval_iteratedAddCircuit`
outputs all `iterAddOutW m L` bits simultaneously for arbitrary `(m, L)`, while
`iteratedAdd_bit_mem_TC0` witnesses slice-language membership in non-uniform `TC0` for any
input-partition schedule `m n * L n ≤ n` and fixed per-length output bit index `j : ℕ → ℕ`.

## Main definitions

* `Cslib.Circuits.Boolean.TC0.iterAddOutW`: output bit width of `iteratedAddCircuit`.
* `Cslib.Circuits.Boolean.TC0.iteratedAddCircuit`: non-uniform depth-`≤ 10` threshold circuit
  summing `m` unsigned `L`-bit integers packed in row-major order via `finProdFinEquiv`.
* `Cslib.Circuits.Boolean.TC0.thOr`, `Cslib.Circuits.Boolean.TC0.weightedSumEq`,
  `Cslib.Circuits.Boolean.TC0.ac0LtConst`, `Cslib.Circuits.Boolean.TC0.ac0SubConst`: constant-depth
  threshold building blocks shared with iterated multiplication.

## Main results

* `Cslib.Circuits.Boolean.TC0.val_eval_iteratedAddCircuit`: exact unsigned sum via
  `BitString.equivFin`.
* `Cslib.Circuits.Boolean.TC0.depth_iteratedAddCircuit_le`,
  `Cslib.Circuits.Boolean.TC0.size_iteratedAddCircuit_le`,
  `Cslib.Circuits.Boolean.TC0.fanInAtMost_iteratedAddCircuit`: constant depth (`≤ 10`) and explicit
  polynomial size and fan-in bounds.
* `Cslib.Circuits.Boolean.TC0.iteratedAdd_bit_mem_TC0`: any fixed per-length output bit of an
  iterated sum on slices of length `n` with `m n * L n ≤ n` lies in non-uniform
  `Cslib.Circuits.Boolean.TC0`.

## References

* [N. Immerman, *Descriptive Complexity*][Immerman1999], Chapter 5, Definition 5.17 (pp. 105–106)
  and Exercise 5.29(1) (pp. 111–112; author `ch5.pdf` pp. 17–18, 23–24): the FO-uniform
  statement, not proved here.
* [W. Hesse, E. Allender, D. A. Mix Barrington, *Uniform Constant-Depth Threshold Circuits for
  Division and Iterated Multiplication*][HesseAllenderBarrington2002], Section 2.1 (nonuniform
  `TC⁰`, preprint pp. 4–5) and Section 2.2 (DLOGTIME-uniform iterated addition, preprint p. 5, not
  proved here).
* Background literature (internal locators not inspected directly):
  [A. K. Chandra, L. Stockmeyer, U. Vishkin, *Constant Depth Reducibility*]
  [ChandraStockmeyerVishkin1984]; [H. Vollmer, *Introduction to Circuit Complexity*][Vollmer1999].
-/

public section

namespace Cslib.Circuits.Boolean.TC0

open Finset Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Internal threshold helpers -/

/-- Unbounded conjunction of `m` single-output threshold circuits (`Th^m_m`). -/
private def thAnd {n m : ℕ} (cs : Fin m → Circuit Threshold.signature n 1) :
    Circuit Threshold.signature n 1 :=
  (Circuit.oneGate (Threshold.Op.threshold m m) (id : Fin m → Fin m)).comp (Circuit.pi cs)

@[simp] private theorem eval_thAnd {n m : ℕ} (cs : Fin m → Circuit Threshold.signature n 1)
    (x : BitString n) (o : Fin 1) :
    (thAnd cs).eval Threshold.interpretation x o =
      decide (∀ j : Fin m, (cs j).eval Threshold.interpretation x 0 = true) := by
  simp [thAnd, Cslib.threshold_self]

@[simp] private theorem size_thAnd {n m : ℕ} (cs : Fin m → Circuit Threshold.signature n 1) :
    (thAnd cs).size = (∑ j : Fin m, (cs j).size) + 1 := by
  simp [thAnd]

private theorem depth_thAnd_le {n m D : ℕ} {cs : Fin m → Circuit Threshold.signature n 1}
    (h : ∀ j, (cs j).depth ≤ D) : (thAnd cs).depth ≤ D + 1 := by
  have hcomp := Circuit.depth_comp_le
    (Circuit.oneGate (Threshold.Op.threshold m m) (id : Fin m → Fin m)) (Circuit.pi cs)
  have hpi := Circuit.depth_pi_le cs h
  simp only [Circuit.depth_oneGate] at hcomp
  exact hcomp.trans (by omega)

private theorem fanInAtMost_thAnd {n m r : ℕ} {cs : Fin m → Circuit Threshold.signature n 1}
    (h : ∀ j, (cs j).FanInAtMost r) (hm : m ≤ r) : (thAnd cs).FanInAtMost r :=
  ((Circuit.fanInAtMost_oneGate _ _ r).mpr hm).comp (Circuit.fanInAtMost_pi h)

/-- Unbounded disjunction of `m` single-output threshold circuits (`Th^m_1`). -/
def thOr {n m : ℕ} (cs : Fin m → Circuit Threshold.signature n 1) :
    Circuit Threshold.signature n 1 :=
  (Circuit.oneGate (Threshold.Op.threshold m 1) (id : Fin m → Fin m)).comp (Circuit.pi cs)

/-- Evaluating `thOr cs` checks whether at least one circuit `cs j` outputs `true`. -/
@[simp] theorem eval_thOr {n m : ℕ} (cs : Fin m → Circuit Threshold.signature n 1)
    (x : BitString n) (o : Fin 1) :
    (thOr cs).eval Threshold.interpretation x o =
      decide (∃ j : Fin m, (cs j).eval Threshold.interpretation x 0 = true) := by
  simp [thOr, Cslib.threshold_one_right]

/-- Gate count of `thOr cs`. -/
@[simp] theorem size_thOr {n m : ℕ} (cs : Fin m → Circuit Threshold.signature n 1) :
    (thOr cs).size = (∑ j : Fin m, (cs j).size) + 1 := by
  simp [thOr]

/-- Depth bound for `thOr cs`. -/
theorem depth_thOr_le {n m D : ℕ} {cs : Fin m → Circuit Threshold.signature n 1}
    (h : ∀ j, (cs j).depth ≤ D) : (thOr cs).depth ≤ D + 1 := by
  have hcomp := Circuit.depth_comp_le
    (Circuit.oneGate (Threshold.Op.threshold m 1) (id : Fin m → Fin m)) (Circuit.pi cs)
  have hpi := Circuit.depth_pi_le cs h
  simp only [Circuit.depth_oneGate] at hcomp
  exact hcomp.trans (by omega)

/-- Fan-in bound for `thOr cs`. -/
theorem fanInAtMost_thOr {n m r : ℕ} {cs : Fin m → Circuit Threshold.signature n 1}
    (h : ∀ j, (cs j).FanInAtMost r) (hm : m ≤ r) : (thOr cs).FanInAtMost r :=
  ((Circuit.fanInAtMost_oneGate _ _ r).mpr hm).comp (Circuit.fanInAtMost_pi h)

private theorem fanInAtMost_parityCircuit (k : ℕ) :
    (Threshold.parityCircuit k).FanInAtMost (max 1 k) := by
  refine ((Circuit.fanInAtMost_oneGate _ _ _).2 (le_max_right 1 k)).comp
    (Circuit.fanInAtMost_pi fun j => ?_)
  have hneg : ∀ b, (Threshold.negIf b).FanInAtMost (max 1 k) := fun b => by
    cases b
    · exact Circuit.fanInAtMost_wiring _ _
    · exact (Circuit.fanInAtMost_oneGate _ _ _).2 (le_max_left 1 k)
  exact (hneg _).comp ((Circuit.fanInAtMost_oneGate _ _ _).2 (le_max_right 1 k))

/-! ### Small-integer weighted threshold gadgets -/

/-- Single unweighted threshold gate testing `v ≤ ∑ i, w i * (x i).toNat` by repeating wire `i`
exactly `w i` times (`size = 1`, `depth = 1`, fan-in `∑ i, w i`). -/
private noncomputable def weightedSumGe {k : ℕ} (w : Fin k → ℕ) (v : ℕ) :
    Circuit Threshold.signature k 1 :=
  let total := ∑ i : Fin k, w i
  have hcard : Fintype.card (Σ i : Fin k, Fin (w i)) = total := by
    simp [total]
  let e : Fin total ≃ Σ i : Fin k, Fin (w i) := (Fintype.equivFinOfCardEq hcard).symm
  Circuit.oneGate (.threshold total v) fun a => (e a).1

@[simp] private theorem eval_weightedSumGe {k : ℕ} (w : Fin k → ℕ) (v : ℕ)
    (x : BitString k) (o : Fin 1) :
    (weightedSumGe w v).eval Threshold.interpretation x o =
      decide (v ≤ ∑ i : Fin k, w i * (x i).toNat) := by
  unfold weightedSumGe
  simp only [Circuit.eval_oneGate, Threshold.interpretation_threshold, Cslib.threshold,
    Cslib.BitString.weight_eq_sum_toNat]
  congr 2
  set total := ∑ i : Fin k, w i
  have hcard : Fintype.card (Σ i : Fin k, Fin (w i)) = total := by simp [total]
  let e : Fin total ≃ Σ i : Fin k, Fin (w i) := (Fintype.equivFinOfCardEq hcard).symm
  change (∑ a : Fin total, (x (e a).1).toNat) = ∑ i : Fin k, w i * (x i).toNat
  rw [Equiv.sum_comp e (fun p : Σ i : Fin k, Fin (w i) => (x p.1).toNat), Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => by simp

@[simp] private theorem size_weightedSumGe {k : ℕ} (w : Fin k → ℕ) (v : ℕ) :
    (weightedSumGe w v).size = 1 :=
  rfl

@[simp] private theorem depth_weightedSumGe {k : ℕ} (w : Fin k → ℕ) (v : ℕ) :
    (weightedSumGe w v).depth = 1 :=
  Circuit.depth_oneGate _ _

private theorem fanInAtMost_weightedSumGe {k r : ℕ} (w : Fin k → ℕ) (v : ℕ)
    (hr : ∑ i : Fin k, w i ≤ r) : (weightedSumGe w v).FanInAtMost r :=
  (Circuit.fanInAtMost_oneGate _ _ r).mpr hr

/-- Exact equality test `∑ i, w i * (x i).toNat = v` (`depth ≤ 3`, `size = 4`). -/
noncomputable def weightedSumEq {k : ℕ} (w : Fin k → ℕ) (v : ℕ) :
    Circuit Threshold.signature k 1 :=
  Unbounded.binCircuit Threshold.ofUnbounded (.and 2) rfl
    (weightedSumGe w v) (Unbounded.notCircuit Threshold.ofUnbounded (weightedSumGe w (v + 1)))

/-- Evaluating `weightedSumEq w v` checks `∑ i, w i * (x i).toNat = v`. -/
@[simp] theorem eval_weightedSumEq {k : ℕ} (w : Fin k → ℕ) (v : ℕ)
    (x : BitString k) (o : Fin 1) :
    (weightedSumEq w v).eval Threshold.interpretation x o =
      decide (∑ i : Fin k, w i * (x i).toNat = v) := by
  rw [Bool.eq_iff_iff]
  simp only [weightedSumEq, Unbounded.eval_binCircuit_and, Unbounded.eval_notCircuit,
    eval_weightedSumGe, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not]
  omega

/-- Gate count of `weightedSumEq w v`. -/
@[simp] theorem size_weightedSumEq {k : ℕ} (w : Fin k → ℕ) (v : ℕ) :
    (weightedSumEq w v).size = 4 := by
  simp [weightedSumEq]

/-- Depth bound for `weightedSumEq w v`. -/
theorem depth_weightedSumEq_le {k : ℕ} (w : Fin k → ℕ) (v : ℕ) :
    (weightedSumEq w v).depth ≤ 3 := by
  have h1 := Unbounded.depth_binCircuit_le (φ := Threshold.ofUnbounded) (.and 2) rfl
    (weightedSumGe w v) (Unbounded.notCircuit Threshold.ofUnbounded (weightedSumGe w (v + 1)))
  have h2 := Unbounded.depth_notCircuit_le (φ := Threshold.ofUnbounded) (weightedSumGe w (v + 1))
  simp only [depth_weightedSumGe] at h1 h2
  exact h1.trans (by omega)

/-- Fan-in bound for `weightedSumEq w v`. -/
theorem fanInAtMost_weightedSumEq {k r : ℕ} (w : Fin k → ℕ) (v : ℕ)
    (hw : ∑ i : Fin k, w i ≤ r) (hr : 2 ≤ r) : (weightedSumEq w v).FanInAtMost r :=
  Unbounded.fanInAtMost_binCircuit (.and 2) rfl (fanInAtMost_weightedSumGe w v hw)
    (Unbounded.fanInAtMost_notCircuit (fanInAtMost_weightedSumGe w (v + 1) hw) (by omega)) hr

/-- Bit `u` of `∑ i, w i * (x i).toNat`, valid whenever `∑ i, w i ≤ bound` (`depth ≤ 4`). -/
private noncomputable def weightedSumBit {k : ℕ} (w : Fin k → ℕ) (bound u : ℕ) :
    Circuit Threshold.signature k 1 :=
  thOr fun v : Fin (bound + 1) =>
    if Nat.testBit v.val u then weightedSumEq w v.val
    else Unbounded.constCircuit Threshold.ofUnbounded false

private theorem eval_weightedSumBit {k : ℕ} {w : Fin k → ℕ} {bound : ℕ}
    (hb : ∑ i : Fin k, w i ≤ bound) (u : ℕ) (x : BitString k) (o : Fin 1) :
    (weightedSumBit w bound u).eval Threshold.interpretation x o =
      Nat.testBit (∑ i : Fin k, w i * (x i).toNat) u := by
  set S := ∑ i : Fin k, w i * (x i).toNat
  have hSle : S ≤ bound :=
    (Finset.sum_le_sum fun i _ => by cases x i <;> simp).trans hb
  rw [Bool.eq_iff_iff]
  simp only [weightedSumBit, eval_thOr, decide_eq_true_eq]
  constructor
  · rintro ⟨v, hv⟩
    by_cases ht : Nat.testBit v.val u = true
    · simp only [ht, ↓reduceIte, eval_weightedSumEq, decide_eq_true_eq] at hv
      change S = v.val at hv
      rwa [hv]
    · simp [ht] at hv
  · intro hS
    refine ⟨⟨S, Nat.lt_succ_of_le hSle⟩, ?_⟩
    simp [hS, S]

private theorem size_weightedSumBit_le {k : ℕ} (w : Fin k → ℕ) (bound u : ℕ) :
    (weightedSumBit w bound u).size ≤ 4 * (bound + 1) + 1 := by
  rw [weightedSumBit, size_thOr]
  refine Nat.add_le_add_right ?_ 1
  calc
    (∑ v : Fin (bound + 1),
        (if Nat.testBit v.val u then weightedSumEq w v.val
         else Unbounded.constCircuit Threshold.ofUnbounded false).size)
        ≤ ∑ _v : Fin (bound + 1), 4 :=
          Finset.sum_le_sum fun v _ => by split_ifs <;> simp
    _ = 4 * (bound + 1) := by simp [mul_comm]

private theorem depth_weightedSumBit_le {k : ℕ} (w : Fin k → ℕ) (bound u : ℕ) :
    (weightedSumBit w bound u).depth ≤ 4 :=
  depth_thOr_le fun v => by
    split_ifs
    · exact depth_weightedSumEq_le w v.val
    · exact (Unbounded.depth_constCircuit_le false).trans (by omega)

private theorem fanInAtMost_weightedSumBit {k r : ℕ} (w : Fin k → ℕ) (bound u : ℕ)
    (hw : ∑ i : Fin k, w i ≤ r) (hb : bound + 1 ≤ r) (hr : 2 ≤ r) :
    (weightedSumBit w bound u).FanInAtMost r :=
  fanInAtMost_thOr (fun v => by
    split_ifs
    · exact fanInAtMost_weightedSumEq w v.val hw hr
    · exact Unbounded.fanInAtMost_constCircuit false r) hb

/-! ### Constant-depth `AC⁰` carry-lookahead addition, comparison, and subtraction -/

/-- Carry-lookahead circuit for the carry into bit position `j ≤ L` when adding two `L`-bit
unsigned numbers `a, b` packed as `Fin.append a b`. -/
private def ac0Carry (L : ℕ) (j : Fin (L + 1)) : Circuit Threshold.signature (L + L) 1 :=
  thOr fun k : Fin j.val =>
    let idxK : Fin L := ⟨k.val, lt_of_lt_of_le k.isLt (Nat.le_of_lt_succ j.isLt)⟩
    let gen : Circuit Threshold.signature (L + L) 1 :=
      Unbounded.binCircuit Threshold.ofUnbounded (.and 2) rfl
        (Circuit.wiring Threshold.signature fun _ => Fin.castAdd L idxK)
        (Circuit.wiring Threshold.signature fun _ => Fin.natAdd L idxK)
    let props : Fin (j.val - 1 - k.val) → Circuit Threshold.signature (L + L) 1 := fun l =>
      let idx : Fin L := ⟨k.val + 1 + l.val, by omega⟩
      Unbounded.binCircuit Threshold.ofUnbounded (.or 2) rfl
        (Circuit.wiring Threshold.signature fun _ => Fin.castAdd L idx)
        (Circuit.wiring Threshold.signature fun _ => Fin.natAdd L idx)
    thAnd (Fin.cons gen props)

/-- Boolean carry-lookahead condition: some bit `k < j` generates a carry and all bits in
`(k, j)` propagate it. -/
private def carryDNF {L : ℕ} (a b : BitString L) (j : ℕ) (hj : j ≤ L) : Prop :=
  ∃ k : Fin j,
    a ⟨k.val, lt_of_lt_of_le k.isLt hj⟩ = true ∧
    b ⟨k.val, lt_of_lt_of_le k.isLt hj⟩ = true ∧
    ∀ l : Fin L, k.val < l.val → l.val < j → (a l = true ∨ b l = true)

private theorem eval_ac0Carry_iff (L : ℕ) (a b : BitString L) (j : Fin (L + 1)) :
    (ac0Carry L j).eval Threshold.interpretation (Fin.append a b) 0 = true ↔
      carryDNF a b j.val (Nat.le_of_lt_succ j.isLt) := by
  simp only [ac0Carry, eval_thOr, eval_thAnd, decide_eq_true_eq, carryDNF]
  constructor
  · rintro ⟨k, hk⟩
    have h0 := hk 0
    simp only [Fin.cons_zero, Unbounded.eval_binCircuit_and, Circuit.eval_wiring,
      Function.comp_apply, Fin.append_left, Fin.append_right, Bool.and_eq_true] at h0
    refine ⟨k, h0.1, h0.2, fun l hkl hlj => ?_⟩
    have hstep := hk (Fin.succ ⟨l.val - k.val - 1, by omega⟩)
    simp only [Fin.cons_succ, Unbounded.eval_binCircuit_or, Circuit.eval_wiring,
      Function.comp_apply, Fin.append_left, Fin.append_right, Bool.or_eq_true] at hstep
    have hidx : (⟨k.val + 1 + (l.val - k.val - 1), by omega⟩ : Fin L) = l :=
      Fin.ext (show k.val + 1 + (l.val - k.val - 1) = l.val by omega)
    rwa [hidx] at hstep
  · rintro ⟨k, ha, hb, hprop⟩
    refine ⟨k, fun idx => Fin.cases ?_ (fun l => ?_) idx⟩
    · simp only [Fin.cons_zero, Unbounded.eval_binCircuit_and, Circuit.eval_wiring,
        Function.comp_apply, Fin.append_left, Fin.append_right, Bool.and_eq_true]
      exact ⟨ha, hb⟩
    · simp only [Fin.cons_succ, Unbounded.eval_binCircuit_or, Circuit.eval_wiring,
        Function.comp_apply, Fin.append_left, Fin.append_right, Bool.or_eq_true]
      exact hprop ⟨k.val + 1 + l.val, by omega⟩ (by dsimp only; omega)
        (by dsimp only; have := l.isLt; omega)

private theorem carryDNF_iff_bitVecCarry {L : ℕ} (a b : BitString L) (j : ℕ) (hj : j ≤ L) :
    carryDNF a b j hj ↔
      BitVec.carry j (BitString.equivBitVec a) (BitString.equivBitVec b) false = true := by
  rw [BitString.bitVec_carry_eq_true_iff]
  simp only [carryDNF]
  constructor
  · rintro ⟨k, ha, hb, hprop⟩
    refine ⟨k.val, k.isLt, ?_, ?_, fun l hkl hlj => ?_⟩
    · rwa [BitString.getLsbD_equivBitVec a ⟨k.val, lt_of_lt_of_le k.isLt hj⟩]
    · rwa [BitString.getLsbD_equivBitVec b ⟨k.val, lt_of_lt_of_le k.isLt hj⟩]
    · simpa only [BitString.getLsbD_equivBitVec a ⟨l, lt_of_lt_of_le hlj hj⟩,
        BitString.getLsbD_equivBitVec b ⟨l, lt_of_lt_of_le hlj hj⟩] using
        hprop ⟨l, lt_of_lt_of_le hlj hj⟩ hkl hlj
  · rintro ⟨k, hkj, ha, hb, hprop⟩
    rw [BitString.getLsbD_equivBitVec a ⟨k, lt_of_lt_of_le hkj hj⟩] at ha
    rw [BitString.getLsbD_equivBitVec b ⟨k, lt_of_lt_of_le hkj hj⟩] at hb
    refine ⟨⟨k, hkj⟩, ha, hb, fun l hkl hlj => ?_⟩
    simpa only [BitString.getLsbD_equivBitVec a l, BitString.getLsbD_equivBitVec b l] using
      hprop l.val hkl hlj

private theorem eval_ac0Carry (L : ℕ) (a b : BitString L) (j : Fin (L + 1)) :
    (ac0Carry L j).eval Threshold.interpretation (Fin.append a b) 0 =
      BitVec.carry j.val (BitString.equivBitVec a) (BitString.equivBitVec b) false := by
  rw [Bool.eq_iff_iff, eval_ac0Carry_iff, carryDNF_iff_bitVecCarry]

private theorem depth_ac0Carry_le (L : ℕ) (j : Fin (L + 1)) : (ac0Carry L j).depth ≤ 3 := by
  refine depth_thOr_le fun k => depth_thAnd_le fun idx => ?_
  refine Fin.cases ?_ (fun l => ?_) idx
  · simp only [Fin.cons_zero]
    exact (Unbounded.depth_binCircuit_le _ _ _ _).trans (by simp)
  · simp only [Fin.cons_succ]
    exact (Unbounded.depth_binCircuit_le _ _ _ _).trans (by simp)

private theorem size_ac0Carry_le (L : ℕ) (j : Fin (L + 1)) :
    (ac0Carry L j).size ≤ (L + 1) ^ 2 + 1 := by
  rw [ac0Carry, size_thOr]
  refine Nat.add_le_add_right ?_ 1
  have hterm : ∀ k : Fin j.val,
      (thAnd (Fin.cons
        (Unbounded.binCircuit Threshold.ofUnbounded (.and 2) rfl
          (Circuit.wiring Threshold.signature fun _ =>
            Fin.castAdd L ⟨k.val, lt_of_lt_of_le k.isLt (Nat.le_of_lt_succ j.isLt)⟩)
          (Circuit.wiring Threshold.signature fun _ =>
            Fin.natAdd L ⟨k.val, lt_of_lt_of_le k.isLt (Nat.le_of_lt_succ j.isLt)⟩))
        (fun l : Fin (j.val - 1 - k.val) =>
          Unbounded.binCircuit Threshold.ofUnbounded (.or 2) rfl
            (Circuit.wiring Threshold.signature fun _ =>
              Fin.castAdd L ⟨k.val + 1 + l.val, by omega⟩)
            (Circuit.wiring Threshold.signature fun _ =>
              Fin.natAdd L ⟨k.val + 1 + l.val, by omega⟩)))).size ≤
        L + 1 := by
    intro k
    rw [size_thAnd, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Unbounded.size_binCircuit, Circuit.size_wiring,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  calc
    _ ≤ ∑ _k : Fin j.val, (L + 1) := Finset.sum_le_sum fun k _ => hterm k
    _ = j.val * (L + 1) := by simp
    _ ≤ (L + 1) * (L + 1) :=
      Nat.mul_le_mul_right _ ((Nat.le_of_lt_succ j.isLt).trans (Nat.le_succ L))
    _ = (L + 1) ^ 2 := by ring

private theorem fanInAtMost_ac0Carry (L : ℕ) (j : Fin (L + 1)) :
    (ac0Carry L j).FanInAtMost (max 2 L) := by
  refine fanInAtMost_thOr (fun k => fanInAtMost_thAnd (fun idx => ?_) (by omega)) (by omega)
  refine Fin.cases ?_ (fun l => ?_) idx
  · simp only [Fin.cons_zero]
    exact Unbounded.fanInAtMost_binCircuit (.and 2) rfl
      (Circuit.fanInAtMost_wiring _ _) (Circuit.fanInAtMost_wiring _ _) (le_max_left _ _)
  · simp only [Fin.cons_succ]
    exact Unbounded.fanInAtMost_binCircuit (.or 2) rfl
      (Circuit.fanInAtMost_wiring _ _) (Circuit.fanInAtMost_wiring _ _) (le_max_left _ _)

/-- Constant-depth carry-lookahead adder for two `L`-bit unsigned integers (`depth ≤ 6`), using
`Threshold.parityCircuit 3` for each sum bit without duplicating the carry subcircuit. -/
private def ac0Add (L : ℕ) : Circuit Threshold.signature (L + L) (L + 1) :=
  Circuit.pi fun j : Fin (L + 1) =>
    if hj : j.val < L then
      (Threshold.parityCircuit 3).comp
        (Circuit.pi ![Circuit.wiring Threshold.signature fun _ => Fin.castAdd L ⟨j.val, hj⟩,
          Circuit.wiring Threshold.signature fun _ => Fin.natAdd L ⟨j.val, hj⟩,
          ac0Carry L j])
    else
      ac0Carry L j

private theorem parity_three (a b c : Bool) : Cslib.parity 3 ![a, b, c] = (a ^^ b ^^ c) := by
  cases a <;> cases b <;> cases c <;> decide

private theorem val_eval_ac0Add (L : ℕ) (a b : BitString L) :
    (BitString.equivFin (L + 1)
      ((ac0Add L).eval Threshold.interpretation (Fin.append a b)) : ℕ) =
      (BitString.equivFin L a : ℕ) + (BitString.equivFin L b : ℕ) := by
  set out := (ac0Add L).eval Threshold.interpretation (Fin.append a b)
  have hinit : BitString.equivBitVec (Fin.init out) =
      BitString.equivBitVec a + BitString.equivBitVec b := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitString.getLsbD_equivBitVec _ ⟨i, hi⟩]
    have hpi : Fin.init out ⟨i, hi⟩ =
        (Threshold.parityCircuit 3).eval Threshold.interpretation
          ![a ⟨i, hi⟩, b ⟨i, hi⟩,
            BitVec.carry i (BitString.equivBitVec a) (BitString.equivBitVec b) false] 0 := by
      simp only [out, Fin.init, ac0Add, Circuit.eval_pi, Fin.val_castSucc, hi, ↓reduceDIte,
        Circuit.eval_comp]
      congr 1
      funext t
      fin_cases t
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, Circuit.eval_wiring, Function.comp_apply,
          Fin.append_left]
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Circuit.eval_wiring,
          Function.comp_apply, Fin.append_right]
      · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          eval_ac0Carry, Fin.val_castSucc]
    have hcomp := congrFun (Threshold.computes_parityCircuit (n := 3)
      ![a ⟨i, hi⟩, b ⟨i, hi⟩,
        BitVec.carry i (BitString.equivBitVec a) (BitString.equivBitVec b) false]) 0
    rw [hpi, hcomp, single_apply, parity_three, BitVec.getLsbD_add hi,
      BitString.getLsbD_equivBitVec a ⟨i, hi⟩, BitString.getLsbD_equivBitVec b ⟨i, hi⟩]
    exact Bool.xor_assoc _ _ _
  have hlast : out (Fin.last L) =
      decide (2 ^ L ≤ (BitString.equivFin L a : ℕ) + (BitString.equivFin L b : ℕ)) := by
    simp only [out, ac0Add, Circuit.eval_pi, Fin.val_last, lt_irrefl, ↓reduceDIte, eval_ac0Carry,
      BitVec.carry_width, BitString.toNat_equivBitVec_eq_equivFin, Bool.toNat_false, add_zero,
      ge_iff_le]
  rw [BitString.val_equivFin_succ, ← BitString.toNat_equivBitVec_eq_equivFin, hinit, hlast,
    BitVec.toNat_add, BitString.toNat_equivBitVec_eq_equivFin,
    BitString.toNat_equivBitVec_eq_equivFin]
  have ha := (BitString.equivFin L a).isLt
  have hb := (BitString.equivFin L b).isLt
  by_cases h : 2 ^ L ≤ (BitString.equivFin L a : ℕ) + (BitString.equivFin L b : ℕ)
  · simp only [h, decide_true, Bool.toNat_true, one_mul]
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [h, decide_false, Bool.toNat_false, zero_mul, add_zero]
    exact Nat.mod_eq_of_lt (by omega)

private theorem depth_ac0Add_le (L : ℕ) : (ac0Add L).depth ≤ 6 :=
  Circuit.depth_pi_le _ fun j => by
    split_ifs
    · have h1 := Circuit.depth_comp_le (Threshold.parityCircuit 3)
        (Circuit.pi ![Circuit.wiring Threshold.signature fun _ => Fin.castAdd L ⟨j.val, ‹_›⟩,
          Circuit.wiring Threshold.signature fun _ => Fin.natAdd L ⟨j.val, ‹_›⟩,
          ac0Carry L j])
      have h2 := Threshold.depth_parityCircuit_le (n := 3)
      have h3 : (Circuit.pi
          ![Circuit.wiring Threshold.signature fun _ => Fin.castAdd L ⟨j.val, ‹_›⟩,
            Circuit.wiring Threshold.signature fun _ => Fin.natAdd L ⟨j.val, ‹_›⟩,
            ac0Carry L j]).depth ≤ 3 :=
        Circuit.depth_pi_le _ fun t => by
          fin_cases t
          · simp
          · simp
          · exact depth_ac0Carry_le L j
      omega
    · exact (depth_ac0Carry_le L j).trans (by omega)

private theorem size_ac0Add_le (L : ℕ) : (ac0Add L).size ≤ (L + 1) ^ 3 + 6 * (L + 1) := by
  rw [ac0Add, Circuit.size_pi]
  calc
    _ ≤ ∑ _j : Fin (L + 1), ((L + 1) ^ 2 + 6) := by
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs
      · rw [Circuit.size_comp, Circuit.size_pi, Fin.sum_univ_three, Threshold.size_parityCircuit]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, Circuit.size_wiring]
        have := size_ac0Carry_le L j
        omega
      · have := size_ac0Carry_le L j
        omega
    _ = (L + 1) * ((L + 1) ^ 2 + 6) := by simp
    _ = (L + 1) ^ 3 + 6 * (L + 1) := by ring

private theorem fanInAtMost_ac0Add (L : ℕ) : (ac0Add L).FanInAtMost (max 3 L) :=
  Circuit.fanInAtMost_pi fun j => by
    split_ifs
    · refine ((fanInAtMost_parityCircuit 3).mono (by omega)).comp
        (Circuit.fanInAtMost_pi fun t => ?_)
      fin_cases t
      · exact Circuit.fanInAtMost_wiring _ _
      · exact Circuit.fanInAtMost_wiring _ _
      · exact (fanInAtMost_ac0Carry L j).mono (by omega)
    · exact (fanInAtMost_ac0Carry L j).mono (by omega)

/-- Single-bit matcher testing `x idx = b` (`depth ≤ 1`, `size ≤ 1`). -/
private def litCircuit {L : ℕ} (b : Bool) (idx : Fin L) : Circuit Threshold.signature L 1 :=
  if b then Circuit.wiring Threshold.signature fun _ => idx
  else Unbounded.notCircuit Threshold.ofUnbounded (Circuit.wiring Threshold.signature fun _ => idx)

@[simp] private theorem eval_litCircuit {L : ℕ} (b : Bool) (idx : Fin L) (x : BitString L)
    (o : Fin 1) :
    (litCircuit b idx).eval Threshold.interpretation x o = decide (x idx = b) := by
  cases b <;> cases h : x idx <;> simp [litCircuit, h]

private theorem size_litCircuit_le {L : ℕ} (b : Bool) (idx : Fin L) :
    (litCircuit b idx).size ≤ 1 := by
  cases b <;> simp [litCircuit]

private theorem depth_litCircuit_le {L : ℕ} (b : Bool) (idx : Fin L) :
    (litCircuit b idx).depth ≤ 1 := by
  cases b
  · exact (Unbounded.depth_notCircuit_le _).trans (by simp)
  · simp [litCircuit]

private theorem fanInAtMost_litCircuit {L r : ℕ} (b : Bool) (idx : Fin L) (hr : 1 ≤ r) :
    (litCircuit b idx).FanInAtMost r := by
  cases b
  · exact Unbounded.fanInAtMost_notCircuit (Circuit.fanInAtMost_wiring _ _) hr
  · exact Circuit.fanInAtMost_wiring _ _

private theorem lt_equivFin_iff {w : ℕ} (u v : BitString w) :
    (BitString.equivFin w u : ℕ) < (BitString.equivFin w v : ℕ) ↔
      ∃ j : Fin w, u j = false ∧ v j = true ∧ ∀ i : Fin w, j.val < i.val → u i = v i := by
  induction w with
  | zero =>
    have hu := (BitString.equivFin 0 u).isLt
    have hv := (BitString.equivFin 0 v).isLt
    exact ⟨fun h => by omega, fun ⟨j, _⟩ => j.elim0⟩
  | succ w ih =>
    rw [BitString.val_equivFin_succ, BitString.val_equivFin_succ]
    have hult := (BitString.equivFin w (Fin.init u)).isLt
    have hvlt := (BitString.equivFin w (Fin.init v)).isLt
    by_cases hlast : u (Fin.last w) = v (Fin.last w)
    · rw [hlast, Nat.add_lt_add_iff_right, ih]
      exact ⟨fun ⟨j, h1, h2, h3⟩ => ⟨j.castSucc, h1, h2, fun i hi =>
          Fin.lastCases (fun _ => hlast) (fun k hk => h3 k hk) i hi⟩,
        fun ⟨j, h1, h2, h3⟩ => Fin.lastCases (fun hu hv _ => by rw [hlast, hv] at hu; cases hu)
          (fun k hk1 hk2 hk3 => ⟨k, hk1, hk2, fun i hi => hk3 i.castSucc hi⟩) j h1 h2 h3⟩
    · cases hlu : u (Fin.last w) <;> cases hlv : v (Fin.last w)
      · exact absurd (hlu.trans hlv.symm) hlast
      · simp only [Bool.toNat_false, zero_mul, add_zero, Bool.toNat_true, one_mul]
        exact ⟨fun _ => ⟨Fin.last w, hlu, hlv, fun i hi => by have := i.isLt; simp at hi; omega⟩,
          fun _ => by omega⟩
      · simp only [Bool.toNat_true, one_mul, Bool.toNat_false, zero_mul, add_zero]
        exact ⟨fun h => by omega, fun ⟨j, h1, h2, h3⟩ =>
          Fin.lastCases (fun h _ _ => by rw [hlu] at h; cases h)
            (fun k _ _ hk3 => by
              have := hk3 (Fin.last w) k.isLt; rw [hlu, hlv] at this; cases this) j h1 h2 h3⟩
      · exact absurd (hlu.trans hlv.symm) hlast

/-- Constant-depth `AC⁰` comparison `(BitString.equivFin L x : ℕ) < c` against a fixed constant `c`
(`depth ≤ 3`). -/
def ac0LtConst (L c : ℕ) : Circuit Threshold.signature L 1 :=
  if 2 ^ L ≤ c then Unbounded.constCircuit Threshold.ofUnbounded true
  else
    thOr fun j : Fin L =>
      if Nat.testBit c j.val then
        let hi : Fin (L - 1 - j.val) → Circuit Threshold.signature L 1 := fun l =>
          let idx : Fin L := ⟨j.val + 1 + l.val, by omega⟩
          litCircuit (Nat.testBit c idx.val) idx
        thAnd (Fin.cons (litCircuit false j) hi)
      else Unbounded.constCircuit Threshold.ofUnbounded false

/-- Evaluating `ac0LtConst L c` checks `(BitString.equivFin L x : ℕ) < c`. -/
theorem eval_ac0LtConst (L c : ℕ) (x : BitString L) (o : Fin 1) :
    (ac0LtConst L c).eval Threshold.interpretation x o =
      decide ((BitString.equivFin L x : ℕ) < c) := by
  unfold ac0LtConst
  split_ifs with hbig
  · rw [Unbounded.eval_constCircuit, eq_comm, decide_eq_true_eq]
    exact lt_of_lt_of_le (BitString.equivFin L x).isLt hbig
  · have hc_lt : c < 2 ^ L := not_le.mp hbig
    have hlex_c :
        (BitString.equivFin L x : ℕ) < c ↔
          ∃ j : Fin L, x j = false ∧ Nat.testBit c j.val = true ∧
            ∀ i : Fin L, j.val < i.val → x i = Nat.testBit c i.val := by
      simpa [BitString.equivFin_symm_apply] using
        lt_equivFin_iff x ((BitString.equivFin L).symm ⟨c, hc_lt⟩)
    rw [Bool.eq_iff_iff, eval_thOr, decide_eq_true_eq, decide_eq_true_eq, hlex_c]
    constructor
    · rintro ⟨j, hj⟩
      by_cases hcj : Nat.testBit c j.val = true
      · simp only [hcj, ↓reduceIte, eval_thAnd, decide_eq_true_eq] at hj
        have h0 : x j = false := by simpa [Fin.cons_zero] using hj 0
        refine ⟨j, h0, hcj, fun i hi => ?_⟩
        have hstep := hj (Fin.succ ⟨i.val - j.val - 1, by omega⟩)
        have hidx : (⟨j.val + 1 + (i.val - j.val - 1), by omega⟩ : Fin L) = i :=
          Fin.ext (show j.val + 1 + (i.val - j.val - 1) = i.val by omega)
        simp only [Fin.cons_succ, eval_litCircuit, decide_eq_true_eq, hidx] at hstep
        have hval : j.val + 1 + (i.val - j.val - 1) = i.val := by omega
        rwa [hval] at hstep
      · simp [hcj] at hj
    · rintro ⟨j, hxj, hcj, hhi⟩
      refine ⟨j, ?_⟩
      simp only [hcj, ↓reduceIte, eval_thAnd, decide_eq_true_eq]
      intro idx
      refine Fin.cases ?_ (fun l => ?_) idx
      · simp [Fin.cons_zero, hxj]
      · simp only [Fin.cons_succ, eval_litCircuit, decide_eq_true_eq]
        exact hhi ⟨j.val + 1 + l.val, by omega⟩ (by dsimp only; omega)

/-- Depth bound for `ac0LtConst L c`. -/
theorem depth_ac0LtConst_le (L c : ℕ) : (ac0LtConst L c).depth ≤ 3 := by
  unfold ac0LtConst
  split_ifs
  · exact (Unbounded.depth_constCircuit_le true).trans (by omega)
  · refine depth_thOr_le fun j => ?_
    split_ifs
    · refine depth_thAnd_le fun idx => Fin.cases ?_ (fun l => ?_) idx
      · simp only [Fin.cons_zero]
        exact depth_litCircuit_le false j
      · simp only [Fin.cons_succ]
        exact depth_litCircuit_le _ _
    · exact (Unbounded.depth_constCircuit_le false).trans (by omega)

/-- Gate count bound for `ac0LtConst L c`. -/
theorem size_ac0LtConst_le (L c : ℕ) : (ac0LtConst L c).size ≤ L * (L + 2) + 1 := by
  unfold ac0LtConst
  split_ifs
  · simp
  · rw [size_thOr]
    refine Nat.add_le_add_right ?_ 1
    calc
      _ ≤ ∑ _j : Fin L, (L + 2) := by
        refine Finset.sum_le_sum fun j _ => ?_
        split_ifs
        · rw [size_thAnd, Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          have h0 := size_litCircuit_le false j
          have hs : (∑ l : Fin (L - 1 - j.val),
              (litCircuit (Nat.testBit c (j.val + 1 + l.val))
                (⟨j.val + 1 + l.val, by omega⟩ : Fin L)).size) ≤ L - 1 - j.val :=
            (Finset.sum_le_sum fun l _ =>
              size_litCircuit_le (Nat.testBit c (j.val + 1 + l.val))
                (⟨j.val + 1 + l.val, by omega⟩ : Fin L)).trans_eq (by simp)
          omega
        · simp
      _ = L * (L + 2) := by simp

/-- Fan-in bound for `ac0LtConst L c`. -/
theorem fanInAtMost_ac0LtConst (L c : ℕ) : (ac0LtConst L c).FanInAtMost (max 2 L) := by
  unfold ac0LtConst
  split_ifs
  · exact Unbounded.fanInAtMost_constCircuit true _
  · refine fanInAtMost_thOr (fun j => ?_) (le_max_right 2 L)
    split_ifs
    · refine fanInAtMost_thAnd (fun idx => Fin.cases ?_ (fun l => ?_) idx) (by omega)
      · simp only [Fin.cons_zero]
        exact fanInAtMost_litCircuit false j (by omega)
      · simp only [Fin.cons_succ]
        exact fanInAtMost_litCircuit _ _ (by omega)
    · exact Unbounded.fanInAtMost_constCircuit false _

/-- Constant-depth `AC⁰` subtraction of a fixed constant `c ≤ (BitString.equivFin L x : ℕ)`
(`depth ≤ 7`). -/
def ac0SubConst (L c : ℕ) : Circuit Threshold.signature L L :=
  let constVec : Circuit Threshold.signature L L :=
    Circuit.pi fun j : Fin L =>
      Unbounded.constCircuit Threshold.ofUnbounded (Nat.testBit (2 ^ L - c % 2 ^ L) j.val)
  let added := (ac0Add L).comp ((Circuit.id Threshold.signature L).append constVec)
  added.comapOutputs fun j : Fin L => j.castSucc

/-- Evaluating `ac0SubConst L c` computes `(BitString.equivFin L x : ℕ) - c` whenever
`c ≤ (BitString.equivFin L x : ℕ)`. -/
theorem val_eval_ac0SubConst {L c : ℕ} {x : BitString L}
    (hcx : c ≤ (BitString.equivFin L x : ℕ)) :
    (BitString.equivFin L ((ac0SubConst L c).eval Threshold.interpretation x) : ℕ) =
      (BitString.equivFin L x : ℕ) - c := by
  have hx_lt : (BitString.equivFin L x : ℕ) < 2 ^ L := (BitString.equivFin L x).isLt
  have hmod : c % 2 ^ L = c := Nat.mod_eq_of_lt (lt_of_le_of_lt hcx hx_lt)
  set d := 2 ^ L - c
  let dbits : BitString L := fun j => Nat.testBit d j.val
  have hev_const :
      (Circuit.pi fun j : Fin L =>
        Unbounded.constCircuit Threshold.ofUnbounded (n := L)
          (Nat.testBit (2 ^ L - c % 2 ^ L) j.val)).eval Threshold.interpretation x = dbits := by
    funext j
    simp [dbits, d, hmod]
  have hout : (ac0SubConst L c).eval Threshold.interpretation x =
      Fin.init ((ac0Add L).eval Threshold.interpretation (Fin.append x dbits)) := by
    funext j
    simp [ac0SubConst, Fin.init, Circuit.eval_append, hev_const]
  have hlow :
      (BitString.equivFin L ((ac0SubConst L c).eval Threshold.interpretation x) : ℕ) =
        (BitString.equivFin (L + 1)
          ((ac0Add L).eval Threshold.interpretation (Fin.append x dbits)) : ℕ) % 2 ^ L := by
    rw [hout, BitString.val_equivFin_succ, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (BitString.equivFin L _).isLt]
  rw [hlow, val_eval_ac0Add]
  rcases Nat.eq_zero_or_pos c with rfl | hcpos
  · have hdbits : dbits = fun _ => false := by
      funext j
      simp [dbits, d, Nat.testBit_two_pow_of_ne j.isLt.ne.symm]
    rw [hdbits, BitString.val_equivFin_false, add_zero, Nat.mod_eq_of_lt hx_lt, Nat.sub_zero]
  · have hd : (BitString.equivFin L dbits : ℕ) = d := by
      simpa [dbits, BitString.val_equivFin_eq_sum, mul_comm] using
        Nat.sum_two_pow_mul_testBit (by omega : d < 2 ^ L)
    rw [hd]
    have heq : (BitString.equivFin L x : ℕ) + d = ((BitString.equivFin L x : ℕ) - c) + 1 * 2 ^ L :=
      by omega
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-- Remapping or projecting outputs never increases circuit depth. -/
theorem depth_comapOutputs_le {σ : Signature} {n m m' : ℕ}
    (c : Circuit σ n m) (f : Fin m' → Fin m) :
    (c.comapOutputs f).depth ≤ c.depth :=
  (Circuit.depth_le_iff _).2 fun j => c.outputDepths_le_depth (f j)

/-- Depth bound for `ac0SubConst L c`. -/
theorem depth_ac0SubConst_le (L c : ℕ) : (ac0SubConst L c).depth ≤ 7 := by
  let cv : Circuit Threshold.signature L L :=
    Circuit.pi fun j : Fin L =>
      Unbounded.constCircuit Threshold.ofUnbounded (Nat.testBit (2 ^ L - c % 2 ^ L) j.val)
  have h1 := depth_comapOutputs_le
    ((ac0Add L).comp ((Circuit.id Threshold.signature L).append cv))
    (fun j : Fin L => j.castSucc)
  have h2 := Circuit.depth_comp_le (ac0Add L) ((Circuit.id Threshold.signature L).append cv)
  have h3 := Circuit.depth_append_le (Circuit.id Threshold.signature L) cv
  have h4 : cv.depth ≤ 1 := Circuit.depth_pi_le _ fun _ => Unbounded.depth_constCircuit_le _
  have h5 := depth_ac0Add_le L
  have hid : (Circuit.id Threshold.signature L).depth = 0 := Circuit.depth_wiring _
  change (((ac0Add L).comp ((Circuit.id Threshold.signature L).append cv)).comapOutputs
    fun j : Fin L => j.castSucc).depth ≤ 7
  omega

/-- Gate count bound for `ac0SubConst L c`. -/
theorem size_ac0SubConst_le (L c : ℕ) :
    (ac0SubConst L c).size ≤ (L + 1) ^ 3 + 7 * (L + 1) := by
  have h1 : (ac0SubConst L c).size = L + (ac0Add L).size := by
    simp [ac0SubConst]
  have h2 := size_ac0Add_le L
  omega

/-- Fan-in bound for `ac0SubConst L c`. -/
theorem fanInAtMost_ac0SubConst (L c : ℕ) : (ac0SubConst L c).FanInAtMost (max 3 L) := by
  unfold ac0SubConst
  exact (fanInAtMost_ac0Add L).comp ((Circuit.fanInAtMost_wiring _ _).append
    (Circuit.fanInAtMost_pi fun _ => Unbounded.fanInAtMost_constCircuit _ _))

/-! ### Constant-depth `TC⁰` iterated addition of `m` unsigned `L`-bit integers -/

/-- Block width `b = max 1 ⌈log₂(m + 1)⌉` for iterated addition of `m` numbers. -/
private def iterAddBlockW (m : ℕ) : ℕ :=
  max 1 (Nat.clog 2 (m + 1))

/-- Number of blocks covering `L`-bit integers when adding `m` numbers. -/
private def iterAddNumBlocks (m L : ℕ) : ℕ :=
  (L + iterAddBlockW m - 1) / iterAddBlockW m

/-- Total bit width of each even/odd block assembly (`(numBlocks + 1) * b`). -/
private def iterAddHalfW (m L : ℕ) : ℕ :=
  (iterAddNumBlocks m L + 1) * iterAddBlockW m

/-- Output bit width of `iteratedAddCircuit m L`. -/
def iterAddOutW (m L : ℕ) : ℕ :=
  iterAddHalfW m L + 1

private theorem iterAddBlockW_pos (m : ℕ) : 1 ≤ iterAddBlockW m :=
  le_max_left 1 _

private theorem le_two_pow_iterAddBlockW (m : ℕ) : m + 1 ≤ 2 ^ iterAddBlockW m :=
  (Nat.le_pow_clog (by norm_num) (m + 1)).trans
    (Nat.pow_le_pow_right (by norm_num) (le_max_right 1 _))

private theorem two_pow_iterAddBlockW_le (m : ℕ) : 2 ^ iterAddBlockW m ≤ 2 * (m + 1) := by
  unfold iterAddBlockW
  by_cases hm : m = 0
  · subst hm; simp
  · have hpos : 1 ≤ Nat.clog 2 (m + 1) := Nat.clog_pos (by norm_num) (by omega)
    rw [max_eq_right hpos]
    have hlt : 2 ^ (Nat.clog 2 (m + 1) - 1) < m + 1 :=
      Nat.pow_pred_clog_lt_self (x := m + 1) (b := 2) (by omega)
    have hpow : 2 ^ Nat.clog 2 (m + 1) = 2 * 2 ^ (Nat.clog 2 (m + 1) - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
    omega

private theorem le_numBlocks_mul_blockW (m L : ℕ) :
    L ≤ iterAddNumBlocks m L * iterAddBlockW m := by
  have hb := iterAddBlockW_pos m
  unfold iterAddNumBlocks
  have := Nat.div_add_mod (L + iterAddBlockW m - 1) (iterAddBlockW m)
  have := Nat.mod_lt (L + iterAddBlockW m - 1) (by omega : 0 < iterAddBlockW m)
  rw [mul_comm]
  omega

private theorem iterAddHalfW_le (m L : ℕ) : iterAddHalfW m L ≤ L + 4 * (m + 1) := by
  unfold iterAddHalfW iterAddNumBlocks
  have hb : iterAddBlockW m ≤ 2 * (m + 1) :=
    Nat.lt_two_pow_self.le.trans (two_pow_iterAddBlockW_le m)
  have hdiv : ((L + iterAddBlockW m - 1) / iterAddBlockW m) * iterAddBlockW m ≤
      L + iterAddBlockW m - 1 := Nat.div_mul_le_self _ _
  have h1 : ((L + iterAddBlockW m - 1) / iterAddBlockW m + 1) * iterAddBlockW m =
      ((L + iterAddBlockW m - 1) / iterAddBlockW m) * iterAddBlockW m + iterAddBlockW m := by ring
  omega

/-- `iterAddOutW m L` is at least `L`. -/
theorem le_iterAddOutW (m L : ℕ) : L ≤ iterAddOutW m L := by
  have h := le_numBlocks_mul_blockW m L
  unfold iterAddOutW iterAddHalfW
  have : (iterAddNumBlocks m L + 1) * iterAddBlockW m =
      iterAddNumBlocks m L * iterAddBlockW m + iterAddBlockW m := by ring
  omega

/-- Explicit linear upper bound on `iterAddOutW m L`. -/
theorem iterAddOutW_le (m L : ℕ) : iterAddOutW m L ≤ L + 4 * (m + 1) + 1 :=
  Nat.add_le_add_right (iterAddHalfW_le m L) 1

private theorem two_pow_two_mul_blockW_le (m : ℕ) :
    2 ^ (2 * iterAddBlockW m) ≤ 4 * (m + 1) ^ 2 := by
  have h1 := two_pow_iterAddBlockW_le m
  rw [two_mul, pow_add]
  exact (Nat.mul_le_mul h1 h1).trans_eq (by ring)

/-- Extract block `r`'s weight vector on the `m * L` input bits: bit `(i, r * b + t)` receives
weight `2 ^ t` (whenever `r * b + t < L`), else `0`. -/
private def blockWeights (m L r : ℕ) : Fin (m * L) → ℕ :=
  let b := iterAddBlockW m
  fun idx =>
    let j := idx.val % L
    if r * b ≤ j ∧ j < (r + 1) * b then 2 ^ (j - r * b) else 0

private theorem sum_blockWeights_le (m L r : ℕ) :
    ∑ idx : Fin (m * L), blockWeights m L r idx ≤ m * (2 ^ iterAddBlockW m - 1) := by
  set b := iterAddBlockW m
  let e : Fin m × Fin L ≃ Fin (m * L) := finProdFinEquiv
  rw [← e.sum_comp, Fintype.sum_prod_type]
  calc
    (∑ i : Fin m, ∑ j : Fin L, blockWeights m L r (e (i, j)))
        ≤ ∑ _i : Fin m, (2 ^ b - 1) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hmod : ∀ j : Fin L, (e (i, j)).val % L = j.val := fun j => by
            simp [e, finProdFinEquiv, Nat.mod_eq_of_lt j.isLt]
          have hsub :
              (∑ j : Fin L, blockWeights m L r (e (i, j))) ≤ ∑ t : Fin b, 2 ^ t.val := by
            let s := Finset.univ.filter (fun j : Fin L => r * b ≤ j.val ∧ j.val < (r + 1) * b)
            have h1 : (∑ j : Fin L, blockWeights m L r (e (i, j))) =
                ∑ j ∈ s, 2 ^ (j.val - r * b) := by
              rw [Finset.sum_filter]
              exact Finset.sum_congr rfl fun j _ => by simp [blockWeights, hmod j, b]
            rw [h1]
            let f : Fin L → Fin b := fun j =>
              if h : r * b ≤ j.val ∧ j.val < (r + 1) * b then
                ⟨j.val - r * b, by
                  have hrb : (r + 1) * b = r * b + b := by ring
                  omega⟩
              else ⟨0, iterAddBlockW_pos m⟩
            have hinj : Set.InjOn f (s : Set (Fin L)) := by
              intro j₁ hj₁ j₂ hj₂ hfeq
              have h1' := (Finset.mem_filter.mp hj₁).2
              have h2' := (Finset.mem_filter.mp hj₂).2
              have hv := congrArg Fin.val hfeq
              simp only [f, h1', h2', and_self, ↓reduceDIte] at hv
              exact Fin.ext (by omega)
            have heq_img : (∑ j ∈ s, 2 ^ (j.val - r * b)) = ∑ t ∈ s.image f, 2 ^ t.val := by
              rw [Finset.sum_image hinj]
              exact Finset.sum_congr rfl fun j hj => by simp [f, (Finset.mem_filter.mp hj).2]
            rw [heq_img]
            exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          have hgeom : ∑ t : Fin b, 2 ^ t.val = 2 ^ b - 1 := by
            rw [Fin.sum_univ_eq_sum_range (fun t => 2 ^ t), Nat.geomSum_eq (by norm_num)]
            simp
          exact hsub.trans_eq hgeom
    _ = m * (2 ^ b - 1) := by simp

private theorem weightedSum_blockWeights_eq (m L r : ℕ) (x : BitString (m * L)) :
    (∑ idx : Fin (m * L), blockWeights m L r idx * (x idx).toNat) =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter
          (fun j : Fin L => r * iterAddBlockW m ≤ j.val ∧ j.val < (r + 1) * iterAddBlockW m),
        (x (finProdFinEquiv (i, j))).toNat * 2 ^ (j.val - r * iterAddBlockW m) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hmod : (finProdFinEquiv (i, j)).val % L = j.val := by
    simp [finProdFinEquiv, Nat.mod_eq_of_lt j.isLt]
  unfold blockWeights
  rw [hmod]
  by_cases h : r * iterAddBlockW m ≤ j.val ∧ j.val < (r + 1) * iterAddBlockW m
  · simp [h, mul_comm]
  · simp [h]

/-- Even (`parity = 0`) or odd (`parity = 1`) non-overlapping `2 * b`-bit block-sum assembly. -/
private noncomputable def iterAddParityVec (m L parity : ℕ) :
    Circuit Threshold.signature (m * L) (iterAddHalfW m L) :=
  let b := iterAddBlockW m
  Circuit.pi fun p : Fin (iterAddHalfW m L) =>
    if parity * b ≤ p.val ∧ 2 * ((p.val - parity * b) / (2 * b)) + parity < iterAddNumBlocks m L
    then
      weightedSumBit
        (blockWeights m L (2 * ((p.val - parity * b) / (2 * b)) + parity))
        (2 ^ (2 * b)) ((p.val - parity * b) % (2 * b))
    else Unbounded.constCircuit Threshold.ofUnbounded false

/-- **Non-uniform constant-depth `TC⁰` iterated addition circuit** adding `m` unsigned `L`-bit
integers packed in row-major order via `finProdFinEquiv : Fin m × Fin L ≃ Fin (m * L)`
(`depth ≤ 10`, explicit polynomial size and polynomial `FanInAtMost` in `(m, L)`). The construction
is `noncomputable` and non-uniform (relying on classical `Fintype.equivFinOfCardEq` in
`weightedSumGe`). -/
noncomputable def iteratedAddCircuit (m L : ℕ) :
    Circuit Threshold.signature (m * L) (iterAddOutW m L) :=
  (ac0Add (iterAddHalfW m L)).comp ((iterAddParityVec m L 0).append (iterAddParityVec m L 1))

/-- Assembling `Q` non-overlapping `2 * b`-bit numbers starting at bit offset `offset`. -/
private theorem val_equivFin_assembleBlocks {W b offset Q : ℕ} (hb : 0 < b)
    (hW : offset + Q * (2 * b) ≤ W) (f : ℕ → ℕ) (hf : ∀ q < Q, f q < 2 ^ (2 * b))
    (bits : BitString W)
    (hbits : ∀ p : Fin W, bits p =
      if offset ≤ p.val ∧ (p.val - offset) / (2 * b) < Q then
        Nat.testBit (f ((p.val - offset) / (2 * b))) ((p.val - offset) % (2 * b))
      else false) :
    (BitString.equivFin W bits : ℕ) = ∑ q : Fin Q, f q.val * 2 ^ (offset + q.val * (2 * b)) := by
  have h2b : 0 < 2 * b := by omega
  let g : Fin Q × Fin (2 * b) → Fin W := fun ⟨q, u⟩ =>
    ⟨offset + q.val * (2 * b) + u.val, by
      have h1 : (q.val + 1) * (2 * b) ≤ Q * (2 * b) := Nat.mul_le_mul_right _ q.isLt
      have h2 : (q.val + 1) * (2 * b) = q.val * (2 * b) + 2 * b := by ring
      have := u.isLt
      omega⟩
  have hdiv_mod : ∀ (q u : ℕ), u < 2 * b →
      (q * (2 * b) + u) / (2 * b) = q ∧ (q * (2 * b) + u) % (2 * b) = u := fun q u hu => by
    rw [mul_comm q (2 * b)]
    exact ⟨by rw [Nat.mul_add_div h2b, Nat.div_eq_of_lt hu, add_zero],
      by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hu]⟩
  have hginj : Function.Injective g := by
    rintro ⟨q₁, u₁⟩ ⟨q₂, u₂⟩ h
    have hv := congrArg Fin.val h
    dsimp only [g] at hv
    have hsub : q₁.val * (2 * b) + u₁.val = q₂.val * (2 * b) + u₂.val := by omega
    exact Prod.ext
      (Fin.ext <| by rw [← (hdiv_mod q₁.val u₁.val u₁.isLt).1,
        ← (hdiv_mod q₂.val u₂.val u₂.isLt).1, hsub])
      (Fin.ext <| by rw [← (hdiv_mod q₁.val u₁.val u₁.isLt).2,
        ← (hdiv_mod q₂.val u₂.val u₂.isLt).2, hsub])
  rw [BitString.val_equivFin_eq_sum]
  have hsub :
      (∑ p : Fin W, (bits p).toNat * 2 ^ p.val) =
        ∑ p ∈ Finset.univ.image g, (bits p).toNat * 2 ^ p.val := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
    rw [hbits p]
    split_ifs with hcond
    · exfalso
      apply hp
      rw [Finset.mem_image]
      refine ⟨(⟨(p.val - offset) / (2 * b), hcond.2⟩,
        ⟨(p.val - offset) % (2 * b), Nat.mod_lt _ h2b⟩), Finset.mem_univ _, Fin.ext ?_⟩
      dsimp only [g]
      have hdm := Nat.div_add_mod (p.val - offset) (2 * b)
      rw [mul_comm] at hdm
      omega
    · simp
  rw [hsub, Finset.sum_image (fun x _ y _ h => hginj h), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hinner :
      (∑ u : Fin (2 * b), (bits (g (q, u))).toNat * 2 ^ (g (q, u)).val) =
        (∑ u : Fin (2 * b), 2 ^ u.val * ((f q.val).testBit u.val).toNat) *
          2 ^ (offset + q.val * (2 * b)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hbits (g (q, u))]
    have hoff : offset ≤ (g (q, u)).val := by dsimp only [g]; omega
    have hsub_eq : (g (q, u)).val - offset = q.val * (2 * b) + u.val := by dsimp only [g]; omega
    have hdm := hdiv_mod q.val u.val u.isLt
    simp only [hoff, hsub_eq, hdm.1, hdm.2, q.isLt, and_self, ↓reduceIte]
    dsimp only [g]
    rw [pow_add]
    ring
  rw [hinner, Nat.sum_two_pow_mul_testBit (hf q.val q.isLt)]

/-- Splitting `∑ r < R, g r` into even indices `2 * q` and odd indices `2 * q + 1`. -/
private theorem sum_range_split_even_odd (R : ℕ) (g : ℕ → ℕ) :
    (∑ q : Fin ((R + 1) / 2), g (2 * q.val)) + (∑ q : Fin (R / 2), g (2 * q.val + 1)) =
      ∑ r ∈ Finset.range R, g r := by
  have hc : ∀ {a b : ℕ} (h : a = b) (f : ℕ → ℕ),
      (∑ q : Fin a, f q.val) = ∑ q : Fin b, f q.val := fun h _ => by subst h; rfl
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ, ← ih]
    rcases Nat.even_or_odd R with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have he : (∑ q : Fin ((k + k + 1 + 1) / 2), g (2 * q.val)) =
          (∑ q : Fin ((k + k + 1) / 2), g (2 * q.val)) + g (k + k) := by
        rw [hc (show (k + k + 1 + 1) / 2 = k + 1 by omega) (fun q => g (2 * q)),
          Fin.sum_univ_castSucc, hc (show (k + k + 1) / 2 = k by omega) (fun q => g (2 * q))]
        simp only [Fin.val_castSucc, Fin.val_last, two_mul]
      have ho : (∑ q : Fin ((k + k + 1) / 2), g (2 * q.val + 1)) =
          ∑ q : Fin ((k + k) / 2), g (2 * q.val + 1) :=
        hc (show (k + k + 1) / 2 = (k + k) / 2 by omega) (fun q => g (2 * q + 1))
      rw [he, ho]; ring
    · have he : (∑ q : Fin ((2 * k + 1 + 1 + 1) / 2), g (2 * q.val)) =
          ∑ q : Fin ((2 * k + 1 + 1) / 2), g (2 * q.val) :=
        hc (show (2 * k + 1 + 1 + 1) / 2 = (2 * k + 1 + 1) / 2 by omega) (fun q => g (2 * q))
      have ho : (∑ q : Fin ((2 * k + 1 + 1) / 2), g (2 * q.val + 1)) =
          (∑ q : Fin ((2 * k + 1) / 2), g (2 * q.val + 1)) + g (2 * k + 1) := by
        rw [hc (show (2 * k + 1 + 1) / 2 = k + 1 by omega) (fun q => g (2 * q + 1)),
          Fin.sum_univ_castSucc, hc (show (2 * k + 1) / 2 = k by omega) (fun q => g (2 * q + 1))]
        simp only [Fin.val_castSucc, Fin.val_last]
      rw [he, ho]; ring

private theorem val_eval_iterAddParityVec (m L parity : ℕ) (hpar : parity ≤ 1)
    (x : BitString (m * L)) :
    let b := iterAddBlockW m
    let R := iterAddNumBlocks m L
    let S : ℕ → ℕ := fun r => ∑ idx : Fin (m * L), blockWeights m L r idx * (x idx).toNat
    (BitString.equivFin (iterAddHalfW m L)
      ((iterAddParityVec m L parity).eval Threshold.interpretation x) : ℕ) =
      ∑ q : Fin ((R + 1 - parity) / 2),
        S (2 * q.val + parity) * 2 ^ ((2 * q.val + parity) * b) := by
  intro b R S
  have hbpos : 0 < b := iterAddBlockW_pos m
  have hm_lt : m < 2 ^ b := by dsimp only [b]; have := le_two_pow_iterAddBlockW m; omega
  have hSle : ∀ r, ∑ idx : Fin (m * L), blockWeights m L r idx ≤ 2 ^ (2 * b) := fun r =>
    (sum_blockWeights_le m L r).trans
      ((Nat.mul_le_mul hm_lt.le (Nat.sub_le _ _)).trans_eq (by rw [two_mul, pow_add]))
  have hS_lt : ∀ r, S r < 2 ^ (2 * b) := fun r =>
    ((Finset.sum_le_sum fun idx _ => by cases x idx <;> simp).trans
      (sum_blockWeights_le m L r)).trans_lt
      ((Nat.mul_le_mul_left m (Nat.sub_le _ _)).trans_lt
        ((Nat.mul_lt_mul_of_pos_right hm_lt (by positivity)).trans_eq (by rw [two_mul, pow_add])))
  have hW : parity * b + ((R + 1 - parity) / 2) * (2 * b) ≤ iterAddHalfW m L := by
    change parity * b + ((R + 1 - parity) / 2) * (2 * b) ≤ (R + 1) * b
    have hdiv : ((R + 1 - parity) / 2) * 2 ≤ R + 1 - parity := Nat.div_mul_le_self _ 2
    have hsub : parity + (R + 1 - parity) = R + 1 := by omega
    nlinarith
  have h := val_equivFin_assembleBlocks hbpos hW (fun q => S (2 * q + parity))
    (fun q _ => hS_lt (2 * q + parity))
    ((iterAddParityVec m L parity).eval Threshold.interpretation x)
    (fun p => by
      rw [iterAddParityVec, Circuit.eval_pi]
      dsimp only
      have hcond :
          (parity * iterAddBlockW m ≤ p.val ∧
            2 * ((p.val - parity * iterAddBlockW m) / (2 * iterAddBlockW m)) + parity <
              iterAddNumBlocks m L) ↔
            (parity * b ≤ p.val ∧ (p.val - parity * b) / (2 * b) < (R + 1 - parity) / 2) := by
        dsimp only [b, R]; omega
      by_cases hp : parity * iterAddBlockW m ≤ p.val ∧
          2 * ((p.val - parity * iterAddBlockW m) / (2 * iterAddBlockW m)) + parity <
            iterAddNumBlocks m L
      · rw [ite_eq_left hp, ite_eq_left (hcond.mp hp)]
        exact eval_weightedSumBit (hSle _) _ x 0
      · have hnot : ¬ (parity * b ≤ p.val ∧
            (p.val - parity * b) / (2 * b) < (R + 1 - parity) / 2) := fun hc => hp (hcond.mpr hc)
        rw [ite_eq_right hp, ite_eq_right hnot, Unbounded.eval_constCircuit])
  refine h.trans (Finset.sum_congr rfl fun q _ => ?_)
  congr 2
  ring

/-- `iteratedAddCircuit m L` computes the exact unsigned sum of `m` integers of `L` bits. -/
theorem val_eval_iteratedAddCircuit (m L : ℕ) (x : BitString (m * L)) :
    (BitString.equivFin (iterAddOutW m L)
      ((iteratedAddCircuit m L).eval Threshold.interpretation x) : ℕ) =
      ∑ i : Fin m, (BitString.equivFin L fun j : Fin L => x (finProdFinEquiv (i, j)) : ℕ) := by
  set b := iterAddBlockW m
  set R := iterAddNumBlocks m L
  have hbpos : 0 < b := iterAddBlockW_pos m
  let S : ℕ → ℕ := fun r => ∑ idx : Fin (m * L), blockWeights m L r idx * (x idx).toNat
  unfold iteratedAddCircuit iterAddOutW
  rw [Circuit.eval_comp, Circuit.eval_append, val_eval_ac0Add,
    val_eval_iterAddParityVec m L 0 (by omega), val_eval_iterAddParityVec m L 1 (by omega)]
  simp only [Nat.sub_zero, add_zero]
  change (∑ q : Fin ((R + 1) / 2), S (2 * q.val) * 2 ^ (2 * q.val * b)) +
      (∑ q : Fin (R / 2), S (2 * q.val + 1) * 2 ^ ((2 * q.val + 1) * b)) = _
  rw [sum_range_split_even_odd R (fun r => S r * 2 ^ (r * b))]
  have hS_eq : ∀ r, S r * 2 ^ (r * b) =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter
          (fun j : Fin L => r * b ≤ j.val ∧ j.val < (r + 1) * b),
        (x (finProdFinEquiv (i, j))).toNat * 2 ^ j.val := by
    intro r
    dsimp only [S]
    rw [weightedSum_blockWeights_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := (Finset.mem_filter.mp hj).2
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hj'.1]
  simp_rw [hS_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [BitString.val_equivFin_eq_sum,
    ← Finset.sum_fiberwise_of_maps_to (g := fun j : Fin L => j.val / b) (t := Finset.range R)
      (fun j _ => by
        rw [Finset.mem_range]
        exact (Nat.div_lt_iff_lt_mul hbpos).mpr
          (lt_of_lt_of_le j.isLt (le_numBlocks_mul_blockW m L)))]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr ?_ (fun _ _ => rfl)
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    exact Nat.div_eq_of_lt_le h1 (by simpa [add_mul, one_mul] using h2)
  · intro hdiv
    have hdm := Nat.div_add_mod j.val b
    have hml := Nat.mod_lt j.val hbpos
    rw [hdiv, mul_comm] at hdm
    have hrb : (r + 1) * b = r * b + b := by ring
    omega

private theorem depth_iterAddParityVec_le (m L parity : ℕ) :
    (iterAddParityVec m L parity).depth ≤ 4 :=
  Circuit.depth_pi_le _ fun _ => by
    split_ifs
    · exact depth_weightedSumBit_le _ _ _
    · exact (Unbounded.depth_constCircuit_le false).trans (by omega)

/-- `iteratedAddCircuit m L` has constant depth at most `10`. -/
theorem depth_iteratedAddCircuit_le (m L : ℕ) : (iteratedAddCircuit m L).depth ≤ 10 := by
  unfold iteratedAddCircuit iterAddOutW
  have hcomp := Circuit.depth_comp_le (ac0Add (iterAddHalfW m L))
    ((iterAddParityVec m L 0).append (iterAddParityVec m L 1))
  have happ := Circuit.depth_append_le (iterAddParityVec m L 0) (iterAddParityVec m L 1)
  have h0 := depth_iterAddParityVec_le m L 0
  have h1 := depth_iterAddParityVec_le m L 1
  have hadd := depth_ac0Add_le (iterAddHalfW m L)
  omega

private theorem size_iterAddParityVec_le (m L parity : ℕ) :
    (iterAddParityVec m L parity).size ≤ iterAddHalfW m L * (16 * (m + 1) ^ 2 + 5) := by
  have h2b_le := two_pow_two_mul_blockW_le m
  rw [iterAddParityVec, Circuit.size_pi]
  refine (Finset.sum_le_sum (g := fun _ => 16 * (m + 1) ^ 2 + 5) fun p _ => ?_).trans_eq (by simp)
  split_ifs
  · have := size_weightedSumBit_le
      (blockWeights m L (2 * ((p.val - parity * iterAddBlockW m) / (2 * iterAddBlockW m)) + parity))
      (2 ^ (2 * iterAddBlockW m))
      ((p.val - parity * iterAddBlockW m) % (2 * iterAddBlockW m))
    omega
  · simp

/-- Explicit polynomial upper bound on the gate count of `iteratedAddCircuit m L`. -/
theorem size_iteratedAddCircuit_le (m L : ℕ) :
    (iteratedAddCircuit m L).size ≤
      2 * (L + 4 * (m + 1)) * (16 * (m + 1) ^ 2 + 5) +
        (L + 4 * (m + 1) + 1) ^ 3 + 6 * (L + 4 * (m + 1) + 1) := by
  have hWle := iterAddHalfW_le m L
  rw [iteratedAddCircuit, Circuit.size_comp, Circuit.size_append]
  have hs0 := size_iterAddParityVec_le m L 0
  have hs1 := size_iterAddParityVec_le m L 1
  have hadd := size_ac0Add_le (iterAddHalfW m L)
  have hW1 : iterAddHalfW m L * (16 * (m + 1) ^ 2 + 5) ≤
      (L + 4 * (m + 1)) * (16 * (m + 1) ^ 2 + 5) := Nat.mul_le_mul_right _ hWle
  have hW3 : (iterAddHalfW m L + 1) ^ 3 ≤ (L + 4 * (m + 1) + 1) ^ 3 :=
    Nat.pow_le_pow_left (by omega) 3
  have h2mul : 2 * (L + 4 * (m + 1)) * (16 * (m + 1) ^ 2 + 5) =
      (L + 4 * (m + 1)) * (16 * (m + 1) ^ 2 + 5) +
      (L + 4 * (m + 1)) * (16 * (m + 1) ^ 2 + 5) := by ring
  omega

private theorem fanInAtMost_iterAddParityVec (m L parity : ℕ) :
    (iterAddParityVec m L parity).FanInAtMost
      (max (4 * (m + 1) ^ 2 + 1) (L + 4 * (m + 1))) := by
  set F := max (4 * (m + 1) ^ 2 + 1) (L + 4 * (m + 1))
  have h2b_le := two_pow_two_mul_blockW_le m
  have hF2 : 2 ≤ F := by
    have h1 : 4 * (m + 1) ^ 2 + 1 ≤ F := le_max_left _ _
    have h2 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow 2 (m + 1) (by omega)
    omega
  have hF_w : ∀ r, ∑ idx : Fin (m * L), blockWeights m L r idx ≤ F := fun r => by
    have h1 := sum_blockWeights_le m L r
    have h2 : m ≤ 2 ^ iterAddBlockW m := by have := le_two_pow_iterAddBlockW m; omega
    have h5 : m * (2 ^ iterAddBlockW m - 1) ≤ 4 * (m + 1) ^ 2 :=
      (Nat.mul_le_mul h2 (Nat.sub_le _ _)).trans
        ((show 2 ^ iterAddBlockW m * 2 ^ iterAddBlockW m = 2 ^ (2 * iterAddBlockW m) by
          rw [two_mul, pow_add]).le.trans h2b_le)
    exact (h1.trans h5).trans (by have : 4 * (m + 1) ^ 2 + 1 ≤ F := le_max_left _ _; omega)
  have hFb : 2 ^ (2 * iterAddBlockW m) + 1 ≤ F :=
    (Nat.add_le_add_right h2b_le 1).trans (le_max_left _ _)
  exact Circuit.fanInAtMost_pi fun _ => by
    split_ifs
    · exact fanInAtMost_weightedSumBit _ _ _ (hF_w _) hFb hF2
    · exact Unbounded.fanInAtMost_constCircuit false F

/-- Explicit polynomial upper bound on the maximum gate fan-in of `iteratedAddCircuit m L`. -/
theorem fanInAtMost_iteratedAddCircuit (m L : ℕ) :
    (iteratedAddCircuit m L).FanInAtMost (max (4 * (m + 1) ^ 2 + 1) (L + 4 * (m + 1))) := by
  set F := max (4 * (m + 1) ^ 2 + 1) (L + 4 * (m + 1))
  have hF3 : 3 ≤ F := by
    have h1 : 4 * (m + 1) ^ 2 + 1 ≤ F := le_max_left _ _
    have h2 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow 2 (m + 1) (by omega)
    omega
  have hFW : max 3 (iterAddHalfW m L) ≤ F :=
    max_le hF3 ((iterAddHalfW_le m L).trans (le_max_right _ _))
  exact ((fanInAtMost_ac0Add (iterAddHalfW m L)).mono hFW).comp
    ((fanInAtMost_iterAddParityVec m L 0).append (fanInAtMost_iterAddParityVec m L 1))

/-- Projecting bit `j` of an unsigned `W`-bit integer computed by a threshold circuit `C` on
`k ≤ n` wires into a single-output threshold circuit on `n` wires (returning `false` when
`W ≤ j`), with depth `≤ max 1 C.depth` and size `≤ max 1 C.size`. -/
theorem exists_thresholdCircuit_testBit {n k W : ℕ} (hk : k ≤ n)
    (C : Circuit Threshold.signature k W) (f : BitString k → ℕ)
    (hval : ∀ y : BitString k,
      (BitString.equivFin W (C.eval Threshold.interpretation y) : ℕ) = f y)
    (j : ℕ) :
    ∃ C' : Circuit Threshold.signature n 1,
      (∀ x : BitString n,
        C'.eval Threshold.interpretation x =
          fun _ => Nat.testBit (f fun idx => x ⟨idx.val, lt_of_lt_of_le idx.isLt hk⟩) j) ∧
      C'.depth ≤ max 1 C.depth ∧ C'.size ≤ max 1 C.size := by
  by_cases hj : j < W
  · let wireIn : Circuit Threshold.signature n k :=
      Circuit.wiring Threshold.signature fun idx => ⟨idx.val, lt_of_lt_of_le idx.isLt hk⟩
    refine ⟨(C.comapOutputs fun _ : Fin 1 => ⟨j, hj⟩).comp wireIn,
      fun x => funext fun _ => ?_, ?_, ?_⟩
    · have htb := BitString.testBit_equivFin
        (C.eval Threshold.interpretation (wireIn.eval Threshold.interpretation x)) ⟨j, hj⟩
      rw [hval] at htb
      simpa [wireIn, Function.comp_def] using htb.symm
    · have hcomp := Circuit.depth_comp_le (C.comapOutputs fun _ : Fin 1 => ⟨j, hj⟩) wireIn
      have hco := depth_comapOutputs_le C (fun _ : Fin 1 => ⟨j, hj⟩)
      have hw : wireIn.depth = 0 := Circuit.depth_wiring _
      omega
    · simp [wireIn]
  · refine ⟨Unbounded.constCircuit Threshold.ofUnbounded false,
      fun x => funext fun _ => ?_,
      (Unbounded.depth_constCircuit_le false).trans (le_max_left _ _),
      by simp⟩
    rw [Unbounded.eval_constCircuit]
    have hlt : f (fun idx => x ⟨idx.val, lt_of_lt_of_le idx.isLt hk⟩) < 2 ^ W := by
      rw [← hval]
      exact (BitString.equivFin W _).isLt
    exact (Nat.testBit_eq_false_of_lt
      (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hj)))).symm

/-- **Step, not Immerman's Exercise 5.29(1): iterated addition lies in non-uniform `TC⁰`.**
This is a nonuniform version of
[Immerman, Chapter 5, Exercise 5.29(1), pp. 111–112][Immerman1999], which asks for first-order
uniform `ThC⁰` (Definition 5.17); that uniform statement remains open
([#10992](https://github.com/cslib-community/cslib-frontier/issues/10992)). For any input-partition
schedule `m, L : ℕ → ℕ` with `m n * L n ≤ n` and any fixed per-length output bit schedule
`j : ℕ → ℕ`, the language extracting bit `j n` of the unsigned sum of the `m n` `L n`-bit integers
stored in the first `m n * L n` bits of `x` belongs to non-uniform `Cslib.Circuits.Boolean.TC0`
(`ConstDepth Threshold.interpretation`, without FO-, logspace-, or P-uniformity). -/
theorem iteratedAdd_bit_mem_TC0 {m L : ℕ → ℕ} (hml : ∀ n, m n * L n ≤ n) (j : ℕ → ℕ) :
    Language.ofSlices (fun n (x : BitString n) =>
      Nat.testBit (∑ i : Fin (m n),
        (BitString.equivFin (L n) fun k =>
          x ⟨(finProdFinEquiv (i, k)).val,
            lt_of_lt_of_le (finProdFinEquiv (i, k)).isLt (hml n)⟩ : ℕ)) (j n)) ∈
      Cslib.Circuits.Boolean.TC0 := by
  rw [TC0_eq_constDepth_threshold, ConstDepth.mem_iff]
  let s : ℕ → ℕ := fun n =>
    2 * (n + 4 * (n + 1)) * (16 * (n + 1) ^ 2 + 5) +
      (n + 4 * (n + 1) + 1) ^ 3 + 6 * (n + 4 * (n + 1) + 1) + 1
  refine ⟨10, s, by fun_prop, fun n => ?_⟩
  by_cases hzero : m n = 0 ∨ L n = 0
  · refine ⟨Unbounded.constCircuit Threshold.ofUnbounded false, fun x => funext fun _ => ?_,
      (Unbounded.depth_constCircuit_le false).trans (by omega), by simp [s]⟩
    rw [Language.slice_ofSlices, single_apply, Unbounded.eval_constCircuit]
    have hsum : (∑ i : Fin (m n),
        (BitString.equivFin (L n) fun k =>
          x ⟨(finProdFinEquiv (i, k)).val,
            lt_of_lt_of_le (finProdFinEquiv (i, k)).isLt (hml n)⟩ : ℕ)) = 0 := by
      rcases hzero with hm0 | hL0
      · simp [hm0]
      · refine Finset.sum_eq_zero fun i _ => ?_
        have hlt := (BitString.equivFin (L n) fun k =>
          x ⟨(finProdFinEquiv (i, k)).val,
            lt_of_lt_of_le (finProdFinEquiv (i, k)).isLt (hml n)⟩).isLt
        have hpow : 2 ^ L n = 1 := by rw [hL0]; rfl
        omega
    rw [hsum, Nat.zero_testBit]
  · push Not at hzero
    have hm_le : m n ≤ n :=
      (Nat.le_mul_of_pos_right (m n) (Nat.pos_of_ne_zero hzero.2)).trans (hml n)
    have hL_le : L n ≤ n :=
      (Nat.le_mul_of_pos_left (L n) (Nat.pos_of_ne_zero hzero.1)).trans (hml n)
    obtain ⟨C, heval, hdepth, hsize⟩ := exists_thresholdCircuit_testBit (hml n)
      (iteratedAddCircuit (m n) (L n)) _ (val_eval_iteratedAddCircuit (m n) (L n)) (j n)
    refine ⟨C, fun x => funext fun o => by
        simpa only [Language.slice_ofSlices, single_apply] using congrFun (heval x) o,
      hdepth.trans (max_le (by omega) (depth_iteratedAddCircuit_le (m n) (L n))), ?_⟩
    have hle := size_iteratedAddCircuit_le (m n) (L n)
    have h1 : (L n + 4 * (m n + 1)) * (16 * (m n + 1) ^ 2 + 5) ≤
        (n + 4 * (n + 1)) * (16 * (n + 1) ^ 2 + 5) :=
      Nat.mul_le_mul (by omega)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 2)) 5)
    have h2 : (L n + 4 * (m n + 1) + 1) ^ 3 ≤ (n + 4 * (n + 1) + 1) ^ 3 :=
      Nat.pow_le_pow_left (by omega) 3
    exact hsize.trans (max_le (by simp [s]) (by dsimp only [s]; nlinarith))

end Cslib.Circuits.Boolean.TC0
