/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import Cslib.Computability.Circuit.Basic
public import CslibFrontier.Computability.Circuit.Boolean.Threshold
import Cslib.Computability.Circuit.Composition
import Cslib.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Foundations.Data.BitString.Threshold
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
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

Constant-depth, polynomial-size, polynomial-fan-in unweighted threshold circuits
(`Cslib.Circuits.Boolean.Threshold`) for small-integer weighted threshold predicates
(`weightedSumGe`, `weightedSumEq`, `weightedSumBit`), carry-lookahead binary addition (`ac0Add`),
constant comparison and subtraction (`ac0LtConst`, `ac0SubConst`), and iterated integer addition of
`m` unsigned `L`-bit integers (`iteratedAddCircuit`, depth `≤ 10`).

## Main results

* `val_eval_iteratedAddCircuit`, `depth_iteratedAddCircuit_le`, `size_iteratedAddCircuit_le`,
  `fanInAtMost_iteratedAddCircuit`: exactness, depth `≤ 10`, polynomial size and fan-in.
-/

public section

namespace Cslib.Circuits.Boolean.TC0

open Finset Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Unsigned LSB-first binary representation -/

/-- Unsigned value of an LSB-first `w`-bit vector `x : Fin w → Bool`. -/
def bitsVal {w : ℕ} (x : Fin w → Bool) : ℕ :=
  ∑ j : Fin w, (x j).toNat * 2 ^ j.val

/-- LSB-first `w`-bit binary representation of a natural number `v`. -/
def natBits (w v : ℕ) : Fin w → Bool :=
  fun j => Nat.testBit v j.val

/-- Pointwise formula for `bitsVal`. -/
theorem bitsVal_eq_sum {w : ℕ} (x : Fin w → Bool) :
    bitsVal x = ∑ j : Fin w, (x j).toNat * 2 ^ j.val := by
  rfl

/-- Pointwise formula for `natBits`. -/
@[simp] theorem natBits_apply (w v : ℕ) (j : Fin w) :
    natBits w v j = Nat.testBit v j.val := by
  rfl

/-- Every `w`-bit vector has unsigned value strictly less than `2 ^ w`. -/
theorem bitsVal_lt {w : ℕ} (x : Fin w → Bool) : bitsVal x < 2 ^ w := by
  induction w with
  | zero => simp [bitsVal]
  | succ w ih =>
    rw [bitsVal, Fin.sum_univ_castSucc]
    have hlt := ih (fun j => x j.castSucc)
    have hlast : (x (Fin.last w)).toNat ≤ 1 := by cases x (Fin.last w) <;> decide
    have hpow : 2 ^ (w + 1) = 2 ^ w + 2 ^ w := by rw [pow_succ]; omega
    have hmul : (x (Fin.last w)).toNat * 2 ^ w ≤ 2 ^ w := by
      calc (x (Fin.last w)).toNat * 2 ^ w ≤ 1 * 2 ^ w := Nat.mul_le_mul_right _ hlast
        _ = 2 ^ w := one_mul _
    change bitsVal (fun j => x j.castSucc) + (x (Fin.last w)).toNat * 2 ^ w < 2 ^ (w + 1)
    omega

/-- `bitsVal` of `natBits w v` equals `v % 2 ^ w`. -/
theorem bitsVal_natBits_eq_mod (w v : ℕ) : bitsVal (natBits w v) = v % 2 ^ w := by
  induction w generalizing v with
  | zero => simp [bitsVal, Nat.mod_one]
  | succ w ih =>
    rw [bitsVal, Fin.sum_univ_succ]
    simp only [natBits, Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    have htail :
        (∑ i : Fin w, (Nat.testBit v (i.val + 1)).toNat * 2 ^ (i.val + 1)) =
          2 * bitsVal (natBits w (v / 2)) := by
      rw [bitsVal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [natBits, Nat.testBit_succ, pow_succ']
      ring
    rw [htail, ih (v / 2), Nat.testBit_zero]
    have hbit : (decide (v % 2 = 1)).toNat = v % 2 := by
      rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h]
    rw [hbit, pow_succ', ← Nat.mod_mul_right_div_self,
      ← Nat.mod_mul_right_mod v 2 (2 ^ w), Nat.mod_add_div]

/-- If `v < 2 ^ w`, then `bitsVal (natBits w v) = v`. -/
theorem bitsVal_natBits {w v : ℕ} (hv : v < 2 ^ w) : bitsVal (natBits w v) = v := by
  rw [bitsVal_natBits_eq_mod, Nat.mod_eq_of_lt hv]

/-- Extracting bit `j` of `bitsVal x` recovers `x j`. -/
theorem testBit_bitsVal {w : ℕ} (x : Fin w → Bool) (j : Fin w) :
    Nat.testBit (bitsVal x) j.val = x j := by
  induction w with
  | zero => exact j.elim0
  | succ w ih =>
    have hsplit : bitsVal x = (x 0).toNat + 2 * bitsVal (fun i : Fin w => x i.succ) := by
      rw [bitsVal, Fin.sum_univ_succ, bitsVal, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by rw [pow_succ']; ring
    rw [hsplit]
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [Fin.val_zero, Nat.testBit_zero]
      cases x 0 <;> simp
    · simp only [Fin.val_succ, Nat.testBit_succ]
      have hdiv : ((x 0).toNat + 2 * bitsVal (fun k : Fin w => x k.succ)) / 2 =
          bitsVal (fun k : Fin w => x k.succ) := by
        cases x 0 <;> simp [Nat.add_mul_div_left]
      rw [hdiv]
      exact ih (fun k => x k.succ) i

/-- `bitsVal` is injective on `Fin w → Bool`. -/
theorem bitsVal_injective (w : ℕ) : Function.Injective (bitsVal (w := w)) := by
  intro x y h
  funext j
  rw [← testBit_bitsVal x j, ← testBit_bitsVal y j, h]

/-! ### Basic combinators over `Threshold.signature` -/

/-- Projection wire reading input `i : Fin n`. -/
def thWire {n : ℕ} (i : Fin n) : Circuit Threshold.signature n 1 :=
  Circuit.wiring Threshold.signature fun _ => i

@[simp] theorem eval_thWire {n : ℕ} (i : Fin n) (x : Fin n → Bool) (o : Fin 1) :
    (thWire i).eval Threshold.interpretation x o = x i := by
  rfl

@[simp] theorem size_thWire {n : ℕ} (i : Fin n) : (thWire i).size = 0 := by rfl

@[simp] theorem depth_thWire {n : ℕ} (i : Fin n) : (thWire i).depth = 0 := by
  exact Circuit.depth_wiring _

theorem fanInAtMost_thWire {n : ℕ} (i : Fin n) (r : ℕ) : (thWire i).FanInAtMost r :=
  Circuit.fanInAtMost_wiring _ r

/-- Constant gate outputting `b : Bool`. -/
def thConst {n : ℕ} (b : Bool) : Circuit Threshold.signature n 1 :=
  if b then Circuit.oneGate (.threshold 0 0) Fin.elim0
  else Circuit.oneGate (.threshold 0 1) Fin.elim0

@[simp] theorem eval_thConst {n : ℕ} (b : Bool) (x : Fin n → Bool) (o : Fin 1) :
    (thConst b).eval Threshold.interpretation x o = b := by
  cases b <;> simp [thConst, Cslib.threshold, Cslib.BitString.weight]

@[simp] theorem size_thConst {n : ℕ} (b : Bool) : (thConst (n := n) b).size = 1 := by
  cases b <;> rfl

@[simp] theorem depth_thConst {n : ℕ} (b : Bool) : (thConst (n := n) b).depth = 1 := by
  cases b <;> exact Circuit.depth_oneGate _ _

theorem fanInAtMost_thConst {n : ℕ} (b : Bool) (r : ℕ) : (thConst (n := n) b).FanInAtMost r := by
  cases b <;> simp [thConst]

/-- Negation of a single-output threshold circuit. -/
def thNot {n : ℕ} (C : Circuit Threshold.signature n 1) : Circuit Threshold.signature n 1 :=
  (Circuit.oneGate (.not : Threshold.Op) fun _ => 0).comp C

@[simp] theorem eval_thNot {n : ℕ} (C : Circuit Threshold.signature n 1)
    (x : Fin n → Bool) (o : Fin 1) :
    (thNot C).eval Threshold.interpretation x o = !(C.eval Threshold.interpretation x 0) := by
  simp [thNot]

@[simp] theorem size_thNot {n : ℕ} (C : Circuit Threshold.signature n 1) :
    (thNot C).size = C.size + 1 := by
  simp [thNot]

theorem depth_thNot_le {n : ℕ} (C : Circuit Threshold.signature n 1) :
    (thNot C).depth ≤ C.depth + 1 := by
  have h := Circuit.depth_comp_le (Circuit.oneGate (Threshold.Op.not) fun _ => 0) C
  simpa [thNot, add_comm] using h

theorem fanInAtMost_thNot {n r : ℕ} {C : Circuit Threshold.signature n 1}
    (hC : C.FanInAtMost r) (hr : 1 ≤ r) : (thNot C).FanInAtMost r :=
  ((Circuit.fanInAtMost_oneGate _ _ r).mpr hr).comp hC

/-- Unbounded conjunction of `m` single-output threshold circuits (`Th^m_m`). -/
def thAnd {n m : ℕ} (cs : Fin m → Circuit Threshold.signature n 1) :
    Circuit Threshold.signature n 1 :=
  (Circuit.oneGate (Threshold.Op.threshold m m) (id : Fin m → Fin m)).comp (Circuit.pi cs)

@[simp] theorem eval_thAnd {n m : ℕ} (cs : Fin m → Circuit Threshold.signature n 1)
    (x : Fin n → Bool) (o : Fin 1) :
    (thAnd cs).eval Threshold.interpretation x o =
      decide (∀ j : Fin m, (cs j).eval Threshold.interpretation x 0 = true) := by
  simp [thAnd, Cslib.threshold_self]

@[simp] theorem size_thAnd {n m : ℕ} (cs : Fin m → Circuit Threshold.signature n 1) :
    (thAnd cs).size = (∑ j : Fin m, (cs j).size) + 1 := by
  simp [thAnd]

theorem depth_thAnd_le {n m D : ℕ} {cs : Fin m → Circuit Threshold.signature n 1}
    (h : ∀ j, (cs j).depth ≤ D) : (thAnd cs).depth ≤ D + 1 := by
  unfold thAnd
  have hcomp := Circuit.depth_comp_le
    (Circuit.oneGate (Threshold.Op.threshold m m) (id : Fin m → Fin m)) (Circuit.pi cs)
  have hpi := Circuit.depth_pi_le cs h
  simp only [Circuit.depth_oneGate] at hcomp
  omega

theorem fanInAtMost_thAnd {n m r : ℕ} {cs : Fin m → Circuit Threshold.signature n 1}
    (h : ∀ j, (cs j).FanInAtMost r) (hm : m ≤ r) : (thAnd cs).FanInAtMost r :=
  ((Circuit.fanInAtMost_oneGate _ _ r).mpr hm).comp (Circuit.fanInAtMost_pi h)

/-- Unbounded disjunction of `m` single-output threshold circuits (`Th^m_1`). -/
def thOr {n m : ℕ} (cs : Fin m → Circuit Threshold.signature n 1) :
    Circuit Threshold.signature n 1 :=
  (Circuit.oneGate (Threshold.Op.threshold m 1) (id : Fin m → Fin m)).comp (Circuit.pi cs)

@[simp] theorem eval_thOr {n m : ℕ} (cs : Fin m → Circuit Threshold.signature n 1)
    (x : Fin n → Bool) (o : Fin 1) :
    (thOr cs).eval Threshold.interpretation x o =
      decide (∃ j : Fin m, (cs j).eval Threshold.interpretation x 0 = true) := by
  simp [thOr, Cslib.threshold_one_right]

@[simp] theorem size_thOr {n m : ℕ} (cs : Fin m → Circuit Threshold.signature n 1) :
    (thOr cs).size = (∑ j : Fin m, (cs j).size) + 1 := by
  simp [thOr]

theorem depth_thOr_le {n m D : ℕ} {cs : Fin m → Circuit Threshold.signature n 1}
    (h : ∀ j, (cs j).depth ≤ D) : (thOr cs).depth ≤ D + 1 := by
  unfold thOr
  have hcomp := Circuit.depth_comp_le
    (Circuit.oneGate (Threshold.Op.threshold m 1) (id : Fin m → Fin m)) (Circuit.pi cs)
  have hpi := Circuit.depth_pi_le cs h
  simp only [Circuit.depth_oneGate] at hcomp
  omega

theorem fanInAtMost_thOr {n m r : ℕ} {cs : Fin m → Circuit Threshold.signature n 1}
    (h : ∀ j, (cs j).FanInAtMost r) (hm : m ≤ r) : (thOr cs).FanInAtMost r :=
  ((Circuit.fanInAtMost_oneGate _ _ r).mpr hm).comp (Circuit.fanInAtMost_pi h)

/-- Binary conjunction of two threshold circuits. -/
def thAnd2 {n : ℕ} (C D : Circuit Threshold.signature n 1) : Circuit Threshold.signature n 1 :=
  thAnd ![C, D]

@[simp] theorem eval_thAnd2 {n : ℕ} (C D : Circuit Threshold.signature n 1)
    (x : Fin n → Bool) (o : Fin 1) :
    (thAnd2 C D).eval Threshold.interpretation x o =
      (C.eval Threshold.interpretation x 0 && D.eval Threshold.interpretation x 0) := by
  simp [thAnd2, Fin.forall_fin_two]

@[simp] theorem size_thAnd2 {n : ℕ} (C D : Circuit Threshold.signature n 1) :
    (thAnd2 C D).size = C.size + D.size + 1 := by
  simp [thAnd2, Fin.sum_univ_two]

theorem depth_thAnd2_le {n d : ℕ} {C D : Circuit Threshold.signature n 1}
    (hC : C.depth ≤ d) (hD : D.depth ≤ d) : (thAnd2 C D).depth ≤ d + 1 :=
  depth_thAnd_le (Fin.forall_fin_two.mpr ⟨hC, hD⟩)

theorem fanInAtMost_thAnd2 {n r : ℕ} {C D : Circuit Threshold.signature n 1}
    (hC : C.FanInAtMost r) (hD : D.FanInAtMost r) (hr : 2 ≤ r) : (thAnd2 C D).FanInAtMost r :=
  fanInAtMost_thAnd (Fin.forall_fin_two.mpr ⟨hC, hD⟩) hr

/-- Binary disjunction of two threshold circuits. -/
def thOr2 {n : ℕ} (C D : Circuit Threshold.signature n 1) : Circuit Threshold.signature n 1 :=
  thOr ![C, D]

@[simp] theorem eval_thOr2 {n : ℕ} (C D : Circuit Threshold.signature n 1)
    (x : Fin n → Bool) (o : Fin 1) :
    (thOr2 C D).eval Threshold.interpretation x o =
      (C.eval Threshold.interpretation x 0 || D.eval Threshold.interpretation x 0) := by
  simp [thOr2, Fin.exists_fin_two]

@[simp] theorem size_thOr2 {n : ℕ} (C D : Circuit Threshold.signature n 1) :
    (thOr2 C D).size = C.size + D.size + 1 := by
  simp [thOr2, Fin.sum_univ_two]

theorem depth_thOr2_le {n d : ℕ} {C D : Circuit Threshold.signature n 1}
    (hC : C.depth ≤ d) (hD : D.depth ≤ d) : (thOr2 C D).depth ≤ d + 1 :=
  depth_thOr_le (Fin.forall_fin_two.mpr ⟨hC, hD⟩)

theorem fanInAtMost_thOr2 {n r : ℕ} {C D : Circuit Threshold.signature n 1}
    (hC : C.FanInAtMost r) (hD : D.FanInAtMost r) (hr : 2 ≤ r) : (thOr2 C D).FanInAtMost r :=
  fanInAtMost_thOr (Fin.forall_fin_two.mpr ⟨hC, hD⟩) hr

/-- Binary XOR of two threshold circuits. -/
def thXor2 {n : ℕ} (C D : Circuit Threshold.signature n 1) : Circuit Threshold.signature n 1 :=
  thOr2 (thAnd2 C (thNot D)) (thAnd2 (thNot C) D)

@[simp] theorem eval_thXor2 {n : ℕ} (C D : Circuit Threshold.signature n 1)
    (x : Fin n → Bool) (o : Fin 1) :
    (thXor2 C D).eval Threshold.interpretation x o =
      xor (C.eval Threshold.interpretation x 0) (D.eval Threshold.interpretation x 0) := by
  simp only [thXor2, eval_thOr2, eval_thAnd2, eval_thNot]
  cases C.eval Threshold.interpretation x 0 <;> cases D.eval Threshold.interpretation x 0 <;> rfl

theorem size_thXor2 {n : ℕ} (C D : Circuit Threshold.signature n 1) :
    (thXor2 C D).size = 2 * C.size + 2 * D.size + 5 := by
  simp only [thXor2, size_thOr2, size_thAnd2, size_thNot]
  ring

theorem depth_thXor2_le {n d : ℕ} {C D : Circuit Threshold.signature n 1}
    (hC : C.depth ≤ d) (hD : D.depth ≤ d) : (thXor2 C D).depth ≤ d + 3 :=
  depth_thOr2_le
    (depth_thAnd2_le (hC.trans (Nat.le_succ d))
      ((depth_thNot_le D).trans (Nat.add_le_add_right hD 1)))
    (depth_thAnd2_le ((depth_thNot_le C).trans (Nat.add_le_add_right hC 1))
      (hD.trans (Nat.le_succ d)))

theorem fanInAtMost_thXor2 {n r : ℕ} {C D : Circuit Threshold.signature n 1}
    (hC : C.FanInAtMost r) (hD : D.FanInAtMost r) (hr : 2 ≤ r) : (thXor2 C D).FanInAtMost r :=
  fanInAtMost_thOr2
    (fanInAtMost_thAnd2 hC (fanInAtMost_thNot hD (by omega)) hr)
    (fanInAtMost_thAnd2 (fanInAtMost_thNot hC (by omega)) hD hr) hr

/-! ### Small-integer weighted threshold gadgets -/

/-- Single unweighted threshold gate testing `v ≤ ∑ i, w i * (x i).toNat` by repeating wire `i`
exactly `w i` times (`size = 1`, `depth = 1`, fan-in `∑ i, w i`). -/
noncomputable def weightedSumGe {k : ℕ} (w : Fin k → ℕ) (v : ℕ) :
    Circuit Threshold.signature k 1 :=
  let total := ∑ i : Fin k, w i
  have hcard : Fintype.card (Σ i : Fin k, Fin (w i)) = total := by
    simp [total]
  let e : Fin total ≃ Σ i : Fin k, Fin (w i) := (Fintype.equivFinOfCardEq hcard).symm
  Circuit.oneGate (.threshold total v) fun a => (e a).1

/-- `weightedSumGe w v` evaluates to `decide (v ≤ ∑ i, w i * (x i).toNat)`. -/
@[simp] theorem eval_weightedSumGe {k : ℕ} (w : Fin k → ℕ) (v : ℕ)
    (x : Fin k → Bool) (o : Fin 1) :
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
  refine Finset.sum_congr rfl fun i _ => by simp

@[simp] theorem size_weightedSumGe {k : ℕ} (w : Fin k → ℕ) (v : ℕ) :
    (weightedSumGe w v).size = 1 := by rfl

@[simp] theorem depth_weightedSumGe {k : ℕ} (w : Fin k → ℕ) (v : ℕ) :
    (weightedSumGe w v).depth = 1 := by
  exact Circuit.depth_oneGate _ _

theorem fanInAtMost_weightedSumGe {k r : ℕ} (w : Fin k → ℕ) (v : ℕ)
    (hr : ∑ i : Fin k, w i ≤ r) : (weightedSumGe w v).FanInAtMost r :=
  (Circuit.fanInAtMost_oneGate _ _ r).mpr hr

/-- Exact equality test `∑ i, w i * (x i).toNat = v` (`depth ≤ 3`, `size = 4`). -/
noncomputable def weightedSumEq {k : ℕ} (w : Fin k → ℕ) (v : ℕ) :
    Circuit Threshold.signature k 1 :=
  thAnd2 (weightedSumGe w v) (thNot (weightedSumGe w (v + 1)))

@[simp] theorem eval_weightedSumEq {k : ℕ} (w : Fin k → ℕ) (v : ℕ)
    (x : Fin k → Bool) (o : Fin 1) :
    (weightedSumEq w v).eval Threshold.interpretation x o =
      decide (∑ i : Fin k, w i * (x i).toNat = v) := by
  rw [Bool.eq_iff_iff]
  simp only [weightedSumEq, eval_thAnd2, eval_thNot, eval_weightedSumGe,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  omega

@[simp] theorem size_weightedSumEq {k : ℕ} (w : Fin k → ℕ) (v : ℕ) :
    (weightedSumEq w v).size = 4 := by
  simp [weightedSumEq]

theorem depth_weightedSumEq_le {k : ℕ} (w : Fin k → ℕ) (v : ℕ) :
    (weightedSumEq w v).depth ≤ 3 :=
  depth_thAnd2_le (by simp) ((depth_thNot_le _).trans (by simp))

theorem fanInAtMost_weightedSumEq {k r : ℕ} (w : Fin k → ℕ) (v : ℕ)
    (hw : ∑ i : Fin k, w i ≤ r) (hr : 2 ≤ r) : (weightedSumEq w v).FanInAtMost r :=
  fanInAtMost_thAnd2 (fanInAtMost_weightedSumGe w v hw)
    (fanInAtMost_thNot (fanInAtMost_weightedSumGe w (v + 1) hw) (by omega)) hr

/-- Bit `u` of `∑ i, w i * (x i).toNat`, valid whenever `∑ i, w i ≤ bound` (`depth ≤ 4`). -/
noncomputable def weightedSumBit {k : ℕ} (w : Fin k → ℕ) (bound u : ℕ) :
    Circuit Threshold.signature k 1 :=
  thOr fun v : Fin (bound + 1) =>
    if Nat.testBit v.val u then weightedSumEq w v.val else thConst false

theorem eval_weightedSumBit {k : ℕ} {w : Fin k → ℕ} {bound : ℕ}
    (hb : ∑ i : Fin k, w i ≤ bound) (u : ℕ) (x : Fin k → Bool) (o : Fin 1) :
    (weightedSumBit w bound u).eval Threshold.interpretation x o =
      Nat.testBit (∑ i : Fin k, w i * (x i).toNat) u := by
  set S := ∑ i : Fin k, w i * (x i).toNat
  have hSle : S ≤ bound := by
    calc S ≤ ∑ i : Fin k, w i := Finset.sum_le_sum fun i _ => by cases x i <;> simp
      _ ≤ bound := hb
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

theorem size_weightedSumBit_le {k : ℕ} (w : Fin k → ℕ) (bound u : ℕ) :
    (weightedSumBit w bound u).size ≤ 4 * (bound + 1) + 1 := by
  rw [weightedSumBit, size_thOr]
  refine Nat.add_le_add_right ?_ 1
  calc
    (∑ v : Fin (bound + 1),
        (if Nat.testBit v.val u then weightedSumEq w v.val else thConst false).size)
        ≤ ∑ _v : Fin (bound + 1), 4 := by
          refine Finset.sum_le_sum fun v _ => ?_
          split_ifs <;> simp
    _ = 4 * (bound + 1) := by simp [mul_comm]

theorem depth_weightedSumBit_le {k : ℕ} (w : Fin k → ℕ) (bound u : ℕ) :
    (weightedSumBit w bound u).depth ≤ 4 :=
  depth_thOr_le fun v => by
    split_ifs
    · exact depth_weightedSumEq_le w v.val
    · simp

theorem fanInAtMost_weightedSumBit {k r : ℕ} (w : Fin k → ℕ) (bound u : ℕ)
    (hw : ∑ i : Fin k, w i ≤ r) (hb : bound + 1 ≤ r) (hr : 2 ≤ r) :
    (weightedSumBit w bound u).FanInAtMost r :=
  fanInAtMost_thOr (fun v => by
    split_ifs
    · exact fanInAtMost_weightedSumEq w v.val hw hr
    · exact fanInAtMost_thConst false r) hb

/-! ### Constant-depth `AC⁰` carry-lookahead addition, comparison, and subtraction -/

/-- Carry-lookahead circuit for the carry into bit position `j ≤ L` when adding two `L`-bit
unsigned numbers `a, b` packed as `Fin.append a b`. -/
private def ac0Carry (L : ℕ) (j : Fin (L + 1)) : Circuit Threshold.signature (L + L) 1 :=
  thOr fun k : Fin j.val =>
    let gen : Circuit Threshold.signature (L + L) 1 :=
      thAnd2 (thWire (Fin.castAdd L ⟨k.val, lt_of_lt_of_le k.isLt (Nat.le_of_lt_succ j.isLt)⟩))
        (thWire (Fin.natAdd L ⟨k.val, lt_of_lt_of_le k.isLt (Nat.le_of_lt_succ j.isLt)⟩))
    let props : Fin (j.val - 1 - k.val) → Circuit Threshold.signature (L + L) 1 := fun l =>
      let idx : Fin L := ⟨k.val + 1 + l.val, by omega⟩
      thOr2 (thWire (Fin.castAdd L idx)) (thWire (Fin.natAdd L idx))
    thAnd (Fin.cons gen props)

private theorem eval_ac0Carry (L : ℕ) (a b : Fin L → Bool) :
    ∀ j : Fin (L + 1),
      (ac0Carry L j).eval Threshold.interpretation (Fin.append a b) 0 =
        decide (2 ^ j.val ≤
          bitsVal (fun i : Fin j.val =>
            a ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ j.isLt)⟩) +
          bitsVal (fun i : Fin j.val =>
            b ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ j.isLt)⟩)) := by
  intro ⟨jval, hj⟩
  induction jval with
  | zero =>
    simp [ac0Carry, bitsVal]
  | succ m ih =>
    have hmL : m < L := Nat.lt_of_succ_le (Nat.le_of_lt_succ hj)
    have hsplit :
        bitsVal (fun i : Fin (m + 1) =>
          a ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ hj)⟩) +
        bitsVal (fun i : Fin (m + 1) =>
          b ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ hj)⟩) =
        ((a ⟨m, hmL⟩).toNat + (b ⟨m, hmL⟩).toNat) * 2 ^ m +
          (bitsVal (fun i : Fin m => a ⟨i.val, lt_trans i.isLt hmL⟩) +
           bitsVal (fun i : Fin m => b ⟨i.val, lt_trans i.isLt hmL⟩)) := by
      simp only [bitsVal, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
      ring
    have hlow_lt :
        bitsVal (fun i : Fin m => a ⟨i.val, lt_trans i.isLt hmL⟩) +
        bitsVal (fun i : Fin m => b ⟨i.val, lt_trans i.isLt hmL⟩) < 2 ^ m + 2 ^ m :=
      Nat.add_lt_add (bitsVal_lt _) (bitsVal_lt _)
    have hcarry_rec :
        (2 ^ (m + 1) ≤
          bitsVal (fun i : Fin (m + 1) =>
            a ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ hj)⟩) +
          bitsVal (fun i : Fin (m + 1) =>
            b ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ hj)⟩)) ↔
        (a ⟨m, hmL⟩ = true ∧ b ⟨m, hmL⟩ = true) ∨
        ((a ⟨m, hmL⟩ = true ∨ b ⟨m, hmL⟩ = true) ∧
          2 ^ m ≤
            bitsVal (fun i : Fin m => a ⟨i.val, lt_trans i.isLt hmL⟩) +
            bitsVal (fun i : Fin m => b ⟨i.val, lt_trans i.isLt hmL⟩)) := by
      rw [hsplit, show 2 ^ (m + 1) = 2 * 2 ^ m by rw [pow_succ]; ring]
      cases a ⟨m, hmL⟩ <;> cases b ⟨m, hmL⟩ <;> simp <;> omega
    have hih := ih (Nat.lt_trans (Nat.lt_succ_self m) hj)
    have hih_iff :
        (ac0Carry L ⟨m, Nat.lt_trans (Nat.lt_succ_self m) hj⟩).eval
            Threshold.interpretation (Fin.append a b) 0 = true ↔
          2 ^ m ≤
            bitsVal (fun i : Fin m => a ⟨i.val, lt_trans i.isLt hmL⟩) +
            bitsVal (fun i : Fin m => b ⟨i.val, lt_trans i.isLt hmL⟩) := by
      rw [hih, decide_eq_true_eq]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, hcarry_rec]
    -- Unfold `ac0Carry L ⟨m + 1, hj⟩` and split `k : Fin (m + 1)` into `k = m` vs `k < m`.
    simp only [ac0Carry, eval_thOr, decide_eq_true_eq]
    constructor
    · rintro ⟨k, hk⟩
      simp only [eval_thAnd, decide_eq_true_eq] at hk
      have hgen : a ⟨k.val, lt_of_lt_of_le k.isLt (Nat.le_of_lt_succ hj)⟩ = true ∧
          b ⟨k.val, lt_of_lt_of_le k.isLt (Nat.le_of_lt_succ hj)⟩ = true := by
        have h0 := hk 0
        simp only [Fin.cons_zero, eval_thAnd2, eval_thWire, Fin.append_left, Fin.append_right,
          Bool.and_eq_true] at h0
        exact h0
      by_cases hkm : k.val = m
      · left
        have heq : (⟨k.val, lt_of_lt_of_le k.isLt (Nat.le_of_lt_succ hj)⟩ : Fin L) = ⟨m, hmL⟩ :=
          Fin.ext hkm
        rwa [heq] at hgen
      · right
        have hklt : k.val < m := by omega
        have hprop_m : a ⟨m, hmL⟩ = true ∨ b ⟨m, hmL⟩ = true := by
          have hl : m - 1 - k.val < m + 1 - 1 - k.val := by omega
          have hlast := hk (Fin.succ ⟨m - 1 - k.val, hl⟩)
          simp only [Fin.cons_succ, eval_thOr2, eval_thWire, Fin.append_left, Fin.append_right,
            Bool.or_eq_true] at hlast
          have hidx : (⟨k.val + 1 + (m - 1 - k.val), by omega⟩ : Fin L) = ⟨m, hmL⟩ :=
            Fin.ext (show k.val + 1 + (m - 1 - k.val) = m by omega)
          rwa [hidx] at hlast
        refine ⟨hprop_m, hih_iff.mp ?_⟩
        simp only [ac0Carry, eval_thOr, eval_thAnd, decide_eq_true_eq]
        refine ⟨⟨k.val, hklt⟩, fun idx => ?_⟩
        refine Fin.cases ?_ (fun l => ?_) idx
        · simp only [Fin.cons_zero, eval_thAnd2, eval_thWire, Fin.append_left, Fin.append_right,
            Bool.and_eq_true]
          exact hgen
        · have hl' : l.val < m + 1 - 1 - k.val := by
            have := l.isLt; dsimp only at this; omega
          have hsucc := hk (Fin.succ ⟨l.val, hl'⟩)
          simp only [Fin.cons_succ, eval_thOr2, eval_thWire, Fin.append_left, Fin.append_right,
            Bool.or_eq_true] at hsucc ⊢
          exact hsucc
    · rintro (⟨ha, hb⟩ | ⟨hpm, hlow⟩)
      · refine ⟨⟨m, Nat.lt_succ_self m⟩, ?_⟩
        simp only [eval_thAnd, decide_eq_true_eq]
        intro idx
        refine Fin.cases ?_ (fun l => absurd l.isLt (by omega)) idx
        simp only [Fin.cons_zero, eval_thAnd2, eval_thWire, Fin.append_left, Fin.append_right,
          Bool.and_eq_true]
        exact ⟨ha, hb⟩
      · have hlow' := hih_iff.mpr hlow
        simp only [ac0Carry, eval_thOr, eval_thAnd, decide_eq_true_eq] at hlow'
        obtain ⟨k, hk⟩ := hlow'
        refine ⟨⟨k.val, Nat.lt_succ_of_lt k.isLt⟩, ?_⟩
        simp only [eval_thAnd, decide_eq_true_eq]
        intro idx
        refine Fin.cases ?_ (fun l => ?_) idx
        · have h0 := hk 0
          simp only [Fin.cons_zero, eval_thAnd2, eval_thWire, Fin.append_left, Fin.append_right,
            Bool.and_eq_true] at h0 ⊢
          exact h0
        · by_cases hlm : l.val < m - 1 - k.val
          · have hs := hk (Fin.succ ⟨l.val, hlm⟩)
            simp only [Fin.cons_succ, eval_thOr2, eval_thWire, Fin.append_left, Fin.append_right,
              Bool.or_eq_true] at hs ⊢
            exact hs
          · have hidx : (⟨k.val + 1 + l.val, by omega⟩ : Fin L) = ⟨m, hmL⟩ :=
              Fin.ext (show k.val + 1 + l.val = m by have := l.isLt; omega)
            simp only [Fin.cons_succ, eval_thOr2, eval_thWire, Fin.append_left, Fin.append_right,
              Bool.or_eq_true]
            rwa [hidx]

private theorem depth_ac0Carry_le (L : ℕ) (j : Fin (L + 1)) : (ac0Carry L j).depth ≤ 3 := by
  refine depth_thOr_le fun k => depth_thAnd_le fun idx => ?_
  refine Fin.cases ?_ (fun l => ?_) idx
  · simp only [Fin.cons_zero]
    exact depth_thAnd2_le (by simp) (by simp)
  · simp only [Fin.cons_succ]
    exact depth_thOr2_le (by simp) (by simp)

private theorem size_ac0Carry_le (L : ℕ) (j : Fin (L + 1)) :
    (ac0Carry L j).size ≤ (L + 1) ^ 2 + 1 := by
  rw [ac0Carry, size_thOr]
  refine Nat.add_le_add_right ?_ 1
  have hterm : ∀ k : Fin j.val,
      (thAnd (Fin.cons
        (thAnd2 (thWire (Fin.castAdd L ⟨k.val, lt_of_lt_of_le k.isLt (Nat.le_of_lt_succ j.isLt)⟩))
          (thWire (Fin.natAdd L ⟨k.val, lt_of_lt_of_le k.isLt (Nat.le_of_lt_succ j.isLt)⟩)))
        (fun l : Fin (j.val - 1 - k.val) =>
          thOr2 (thWire (Fin.castAdd L ⟨k.val + 1 + l.val, by omega⟩))
            (thWire (Fin.natAdd L ⟨k.val + 1 + l.val, by omega⟩))))).size ≤ L + 1 := by
    intro k
    rw [size_thAnd, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, size_thAnd2, size_thOr2, size_thWire,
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
    exact fanInAtMost_thAnd2 (fanInAtMost_thWire _ _) (fanInAtMost_thWire _ _) (le_max_left _ _)
  · simp only [Fin.cons_succ]
    exact fanInAtMost_thOr2 (fanInAtMost_thWire _ _) (fanInAtMost_thWire _ _) (le_max_left _ _)

/-- Constant-depth `AC⁰` carry-lookahead adder for two `L`-bit unsigned integers (`depth ≤ 6`). -/
def ac0Add (L : ℕ) : Circuit Threshold.signature (L + L) (L + 1) :=
  Circuit.pi fun j : Fin (L + 1) =>
    if hj : j.val < L then
      thXor2 (thXor2 (thWire (Fin.castAdd L ⟨j.val, hj⟩)) (thWire (Fin.natAdd L ⟨j.val, hj⟩)))
        (ac0Carry L j)
    else
      ac0Carry L j

/-- `ac0Add L` computes the exact `(L + 1)`-bit unsigned sum `bitsVal a + bitsVal b`. -/
theorem val_eval_ac0Add (L : ℕ) (a b : Fin L → Bool) :
    bitsVal ((ac0Add L).eval Threshold.interpretation (Fin.append a b)) =
      bitsVal a + bitsVal b := by
  have hbit : ∀ j : Fin (L + 1),
      (ac0Add L).eval Threshold.interpretation (Fin.append a b) j =
        Nat.testBit (bitsVal a + bitsVal b) j.val := by
    intro j
    rw [ac0Add, Circuit.eval_pi]
    have hsplit : ∀ (k : ℕ) (hk : k ≤ L),
        bitsVal a + bitsVal b =
          (bitsVal (fun i : Fin k => a ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) +
           bitsVal (fun i : Fin k => b ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)) +
          2 ^ k * (∑ i : Fin (L - k), ((a ⟨k + i.val, by omega⟩).toNat +
            (b ⟨k + i.val, by omega⟩).toNat) * 2 ^ i.val) := by
      intro k hk
      have hvec : ∀ f : Fin L → Bool,
          bitsVal f =
            bitsVal (fun i : Fin k => f ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) +
            2 ^ k * ∑ i : Fin (L - k), (f ⟨k + i.val, by omega⟩).toNat * 2 ^ i.val := by
        intro f
        let e : Fin k ⊕ Fin (L - k) ≃ Fin L :=
          finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
        rw [bitsVal, ← e.sum_comp, Fintype.sum_sum_type, bitsVal, Finset.mul_sum]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine Finset.sum_congr rfl fun i _ => ?_
          have hi : e (Sum.inl i) = ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ := Fin.ext (by simp [e])
          rw [hi]
        · refine Finset.sum_congr rfl fun i _ => ?_
          have hi : e (Sum.inr i) = ⟨k + i.val, by omega⟩ := Fin.ext (by simp [e])
          rw [hi, pow_add]
          ring
      rw [hvec a, hvec b]
      simp_rw [add_mul, Finset.sum_add_distrib, mul_add]
      ring
    by_cases hj : j.val < L
    · simp only [hj, ↓reduceDIte, eval_thXor2, eval_thWire, Fin.append_left, Fin.append_right,
        eval_ac0Carry]
      set low :=
        bitsVal (fun i : Fin j.val => a ⟨i.val, lt_trans i.isLt hj⟩) +
        bitsVal (fun i : Fin j.val => b ⟨i.val, lt_trans i.isLt hj⟩)
      have hlow_lt : low < 2 * 2 ^ j.val := by
        have := Nat.add_lt_add (bitsVal_lt (fun i : Fin j.val => a ⟨i.val, lt_trans i.isLt hj⟩))
          (bitsVal_lt (fun i : Fin j.val => b ⟨i.val, lt_trans i.isLt hj⟩))
        omega
      have hdiv_low : low / 2 ^ j.val = (decide (2 ^ j.val ≤ low)).toNat := by
        by_cases hc : 2 ^ j.val ≤ low
        · have h1 : low / 2 ^ j.val = 1 := by
            refine Nat.div_eq_of_lt_le (by simpa using hc) (by simpa using hlow_lt)
          simp [hc, h1]
        · have h0 : low / 2 ^ j.val = 0 := Nat.div_eq_of_lt (not_le.mp hc)
          simp [hc, h0]
      have hdiv_full :
          (bitsVal a + bitsVal b) / 2 ^ j.val =
            (decide (2 ^ j.val ≤ low)).toNat +
              (a ⟨j.val, hj⟩).toNat + (b ⟨j.val, hj⟩).toNat +
              2 * ∑ i : Fin (L - j.val - 1),
                ((a ⟨j.val + 1 + i.val, by omega⟩).toNat +
                 (b ⟨j.val + 1 + i.val, by omega⟩).toNat) * 2 ^ i.val := by
        have hs := hsplit j.val hj.le
        rw [hs, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j.val), hdiv_low]
        have hsucc : L - j.val = (L - j.val - 1) + 1 := by omega
        have hsum_split :
            (∑ i : Fin (L - j.val),
              ((a ⟨j.val + i.val, by omega⟩).toNat + (b ⟨j.val + i.val, by omega⟩).toNat) *
                2 ^ i.val) =
            ((a ⟨j.val, hj⟩).toNat + (b ⟨j.val, hj⟩).toNat) +
              2 * ∑ i : Fin (L - j.val - 1),
                ((a ⟨j.val + 1 + i.val, by omega⟩).toNat +
                 (b ⟨j.val + 1 + i.val, by omega⟩).toNat) * 2 ^ i.val := by
          let e' : Fin ((L - j.val - 1) + 1) ≃ Fin (L - j.val) := finCongr hsucc.symm
          rw [← e'.sum_comp, Fin.sum_univ_succ, Finset.mul_sum]
          congr 1
          · simp [e']
          · refine Finset.sum_congr rfl fun i _ => ?_
            have hidx : (⟨j.val + (e' i.succ).val, by omega⟩ : Fin L) =
                ⟨j.val + 1 + i.val, by omega⟩ := Fin.ext (by simp [e']; omega)
            have hpow : (e' i.succ).val = i.val + 1 := by simp [e']
            rw [hidx, hpow, pow_succ']
            ring
        rw [hsum_split]
        ring
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv_full]
      cases a ⟨j.val, hj⟩ <;> cases b ⟨j.val, hj⟩ <;> cases decide (2 ^ j.val ≤ low) <;>
        simp [Nat.add_assoc]
    · have hjL : j.val = L := by omega
      simp only [hj, ↓reduceDIte, eval_ac0Carry]
      have hvec_eq : ∀ f : Fin L → Bool,
          bitsVal (fun i : Fin j.val =>
            f ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ j.isLt)⟩) =
            bitsVal f := fun f => by
        rw [bitsVal, bitsVal, ← (finCongr hjL).sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : (⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ j.isLt)⟩ : Fin L) =
            finCongr hjL i := Fin.ext (by simp)
        rw [hi]
        simp
      rw [hvec_eq a, hvec_eq b, hjL]
      have hlt : bitsVal a + bitsVal b < 2 * 2 ^ L := by
        have := Nat.add_lt_add (bitsVal_lt a) (bitsVal_lt b); omega
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
      by_cases hc : 2 ^ L ≤ bitsVal a + bitsVal b
      · have h1 : (bitsVal a + bitsVal b) / 2 ^ L = 1 :=
          Nat.div_eq_of_lt_le (by simpa using hc) (by simpa using hlt)
        simp [hc, h1]
      · have h0 : (bitsVal a + bitsVal b) / 2 ^ L = 0 := Nat.div_eq_of_lt (not_le.mp hc)
        simp [hc, h0]
  have heq : (ac0Add L).eval Threshold.interpretation (Fin.append a b) =
      natBits (L + 1) (bitsVal a + bitsVal b) := funext hbit
  rw [heq]
  exact bitsVal_natBits (by
    have := Nat.add_lt_add (bitsVal_lt a) (bitsVal_lt b)
    rw [pow_succ]; omega)

theorem depth_ac0Add_le (L : ℕ) : (ac0Add L).depth ≤ 6 :=
  Circuit.depth_pi_le _ fun j => by
    split_ifs
    · exact depth_thXor2_le (depth_thXor2_le (by simp) (by simp)) (depth_ac0Carry_le L j)
    · exact (depth_ac0Carry_le L j).trans (by omega)

theorem size_ac0Add_le (L : ℕ) : (ac0Add L).size ≤ 3 * (L + 1) ^ 3 + 17 * (L + 1) := by
  rw [ac0Add, Circuit.size_pi]
  calc
    _ ≤ ∑ _j : Fin (L + 1), (3 * (L + 1) ^ 2 + 17) := by
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs
      · rw [size_thXor2, size_thXor2, size_thWire, size_thWire]
        have := size_ac0Carry_le L j
        nlinarith
      · have := size_ac0Carry_le L j
        nlinarith
    _ = (L + 1) * (3 * (L + 1) ^ 2 + 17) := by simp
    _ = 3 * (L + 1) ^ 3 + 17 * (L + 1) := by ring

theorem fanInAtMost_ac0Add (L : ℕ) : (ac0Add L).FanInAtMost (max 2 L) :=
  Circuit.fanInAtMost_pi fun j => by
    split_ifs
    · exact fanInAtMost_thXor2
        (fanInAtMost_thXor2 (fanInAtMost_thWire _ _) (fanInAtMost_thWire _ _) (le_max_left _ _))
        (fanInAtMost_ac0Carry L j) (le_max_left _ _)
    · exact fanInAtMost_ac0Carry L j

/-- Constant-depth `AC⁰` comparison `bitsVal x < c` against a fixed constant `c` (`depth ≤ 3`). -/
def ac0LtConst (L c : ℕ) : Circuit Threshold.signature L 1 :=
  if 2 ^ L ≤ c then thConst true
  else
    thOr fun j : Fin L =>
      if Nat.testBit c j.val then
        let hi : Fin (L - 1 - j.val) → Circuit Threshold.signature L 1 := fun l =>
          let idx : Fin L := ⟨j.val + 1 + l.val, by omega⟩
          if Nat.testBit c idx.val then thWire idx else thNot (thWire idx)
        thAnd (Fin.cons (thNot (thWire j)) hi)
      else thConst false

theorem eval_ac0LtConst (L c : ℕ) (x : Fin L → Bool) (o : Fin 1) :
    (ac0LtConst L c).eval Threshold.interpretation x o = decide (bitsVal x < c) := by
  unfold ac0LtConst
  split_ifs with hbig
  · rw [eval_thConst, eq_comm, decide_eq_true_eq]
    exact lt_of_lt_of_le (bitsVal_lt x) hbig
  · have hc_lt : c < 2 ^ L := not_le.mp hbig
    have hc_eq : bitsVal (natBits L c) = c := bitsVal_natBits hc_lt
    have hlex : ∀ (w : ℕ) (u v : Fin w → Bool),
        bitsVal u < bitsVal v ↔
          ∃ j : Fin w, u j = false ∧ v j = true ∧ ∀ i : Fin w, j.val < i.val → u i = v i := by
      intro w
      induction w with
      | zero => intro u v; simp [bitsVal]
      | succ w ih =>
        intro u v
        have hu : bitsVal u =
            bitsVal (fun i : Fin w => u i.castSucc) + (u (Fin.last w)).toNat * 2 ^ w := by
          rw [bitsVal, Fin.sum_univ_castSucc]; rfl
        have hv : bitsVal v =
            bitsVal (fun i : Fin w => v i.castSucc) + (v (Fin.last w)).toNat * 2 ^ w := by
          rw [bitsVal, Fin.sum_univ_castSucc]; rfl
        have hult := bitsVal_lt (fun i : Fin w => u i.castSucc)
        have hvlt := bitsVal_lt (fun i : Fin w => v i.castSucc)
        rw [hu, hv]
        cases hlu : u (Fin.last w) <;> cases hlv : v (Fin.last w)
        · simp only [Bool.toNat_false, zero_mul, add_zero, ih]
          exact ⟨fun ⟨j, h1, h2, h3⟩ => ⟨j.castSucc, h1, h2, fun i hi =>
              Fin.lastCases (fun _ => by rw [hlu, hlv]) (fun k hk => h3 k hk) i hi⟩,
            fun ⟨j, h1, h2, h3⟩ => Fin.lastCases (fun _ h _ => by rw [hlv] at h; cases h)
              (fun k hk1 hk2 hk3 => ⟨k, hk1, hk2, fun i hi => hk3 i.castSucc hi⟩) j h1 h2 h3⟩
        · simp only [Bool.toNat_false, zero_mul, add_zero, Bool.toNat_true, one_mul]
          refine ⟨fun _ => ⟨Fin.last w, hlu, hlv, fun i hi => ?_⟩, fun _ => by omega⟩
          have := i.isLt; simp only [Fin.val_last] at hi; omega
        · simp only [Bool.toNat_true, one_mul, Bool.toNat_false, zero_mul, add_zero]
          refine ⟨fun h => by omega, fun ⟨j, h1, h2, h3⟩ =>
            Fin.lastCases (fun h _ _ => by rw [hlu] at h; cases h)
              (fun k _ _ hk3 => by
                have := hk3 (Fin.last w) k.isLt; rw [hlu, hlv] at this; cases this) j h1 h2 h3⟩
        · simp only [Bool.toNat_true, one_mul, Nat.add_lt_add_iff_right, ih]
          exact ⟨fun ⟨j, h1, h2, h3⟩ => ⟨j.castSucc, h1, h2, fun i hi =>
              Fin.lastCases (fun _ => by rw [hlu, hlv]) (fun k hk => h3 k hk) i hi⟩,
            fun ⟨j, h1, h2, h3⟩ => Fin.lastCases (fun h _ _ => by rw [hlu] at h; cases h)
              (fun k hk1 hk2 hk3 => ⟨k, hk1, hk2, fun i hi => hk3 i.castSucc hi⟩) j h1 h2 h3⟩
    have hlex_c :
        bitsVal x < c ↔
          ∃ j : Fin L, x j = false ∧ natBits L c j = true ∧
            ∀ i : Fin L, j.val < i.val → x i = natBits L c i := by
      simpa [hc_eq] using hlex L x (natBits L c)
    rw [Bool.eq_iff_iff, eval_thOr, decide_eq_true_eq, decide_eq_true_eq, hlex_c]
    constructor
    · rintro ⟨j, hj⟩
      by_cases hcj : Nat.testBit c j.val = true
      · simp only [hcj, ↓reduceIte, eval_thAnd, decide_eq_true_eq] at hj
        have h0 : x j = false := by
          have := hj 0
          simpa [Fin.cons_zero] using this
        refine ⟨j, h0, by simpa [natBits] using hcj, fun i hi => ?_⟩
        have hl : i.val - j.val - 1 < L - 1 - j.val := by omega
        have hstep := hj (Fin.succ ⟨i.val - j.val - 1, hl⟩)
        have hval : j.val + 1 + (i.val - j.val - 1) = i.val := by omega
        simp only [Fin.cons_succ, hval] at hstep
        by_cases hci : Nat.testBit c i.val = true
        · simp only [hci, ↓reduceIte, eval_thWire] at hstep
          rw [natBits_apply, hci, hstep]
        · have hcf : Nat.testBit c i.val = false := Bool.eq_false_iff.mpr hci
          simp only [hcf, Bool.false_eq_true, ↓reduceIte, eval_thNot, eval_thWire,
            Bool.not_eq_true'] at hstep
          rw [natBits_apply, hcf, hstep]
      · simp [hcj] at hj
    · rintro ⟨j, hxj, hcj, hhi⟩
      refine ⟨j, ?_⟩
      simp only [natBits] at hcj
      simp only [hcj, ↓reduceIte, eval_thAnd, decide_eq_true_eq]
      intro idx
      refine Fin.cases ?_ (fun l => ?_) idx
      · simp [Fin.cons_zero, hxj]
      · simp only [Fin.cons_succ]
        have heq := hhi ⟨j.val + 1 + l.val, by omega⟩ (by dsimp only; omega)
        rw [natBits_apply] at heq
        by_cases hci : Nat.testBit c (j.val + 1 + l.val) = true
        · simp only [hci, ↓reduceIte, eval_thWire]
          rw [heq, hci]
        · have hcf : Nat.testBit c (j.val + 1 + l.val) = false := Bool.eq_false_iff.mpr hci
          simp only [hcf, Bool.false_eq_true, ↓reduceIte, eval_thNot, eval_thWire,
            Bool.not_eq_true']
          rw [heq, hcf]

theorem depth_ac0LtConst_le (L c : ℕ) : (ac0LtConst L c).depth ≤ 3 := by
  unfold ac0LtConst
  split_ifs
  · simp
  · refine depth_thOr_le fun j => ?_
    split_ifs
    · refine depth_thAnd_le fun idx => ?_
      refine Fin.cases ?_ (fun l => ?_) idx
      · simp only [Fin.cons_zero]
        exact (depth_thNot_le _).trans (by simp)
      · simp only [Fin.cons_succ]
        split_ifs
        · simp
        · exact (depth_thNot_le _).trans (by simp)
    · simp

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
          simp only [Fin.cons_zero, Fin.cons_succ, size_thNot, size_thWire]
          have hs : (∑ l : Fin (L - 1 - j.val),
              (if Nat.testBit c (j.val + 1 + l.val) then
                thWire (⟨j.val + 1 + l.val, by omega⟩ : Fin L)
               else thNot (thWire ⟨j.val + 1 + l.val, by omega⟩)).size) ≤ L - 1 - j.val := by
            calc _ ≤ ∑ _l : Fin (L - 1 - j.val), 1 :=
                  Finset.sum_le_sum fun l _ => by split_ifs <;> simp
              _ = L - 1 - j.val := by simp
          omega
        · simp
      _ = L * (L + 2) := by simp

theorem fanInAtMost_ac0LtConst (L c : ℕ) : (ac0LtConst L c).FanInAtMost (max 2 L) := by
  unfold ac0LtConst
  split_ifs
  · exact fanInAtMost_thConst true _
  · refine fanInAtMost_thOr (fun j => ?_) (le_max_right 2 L)
    split_ifs
    · refine fanInAtMost_thAnd (fun idx => ?_) (by omega)
      refine Fin.cases ?_ (fun l => ?_) idx
      · simp only [Fin.cons_zero]
        exact fanInAtMost_thNot (fanInAtMost_thWire _ _) (by omega)
      · simp only [Fin.cons_succ]
        split_ifs
        · exact fanInAtMost_thWire _ _
        · exact fanInAtMost_thNot (fanInAtMost_thWire _ _) (by omega)
    · exact fanInAtMost_thConst false _

/-- Constant-depth `AC⁰` subtraction of a fixed constant `c ≤ bitsVal x` (`depth ≤ 7`). -/
def ac0SubConst (L c : ℕ) : Circuit Threshold.signature L L :=
  let constVec : Circuit Threshold.signature L L :=
    Circuit.pi fun j : Fin L => thConst (Nat.testBit (2 ^ L - c % 2 ^ L) j.val)
  let added := (ac0Add L).comp ((Circuit.id Threshold.signature L).append constVec)
  added.comapOutputs fun j : Fin L => j.castSucc

theorem val_eval_ac0SubConst {L c : ℕ} {x : Fin L → Bool} (hcx : c ≤ bitsVal x) :
    bitsVal ((ac0SubConst L c).eval Threshold.interpretation x) = bitsVal x - c := by
  have hc_lt : c < 2 ^ L := lt_of_le_of_lt hcx (bitsVal_lt x)
  have hmod : c % 2 ^ L = c := Nat.mod_eq_of_lt hc_lt
  set d := 2 ^ L - c
  have hev_full :
      bitsVal ((ac0Add L).eval Threshold.interpretation (Fin.append x (natBits L d))) =
        bitsVal x + bitsVal (natBits L d) := val_eval_ac0Add L x (natBits L d)
  have hev_const :
      (Circuit.pi fun j : Fin L => thConst (n := L) (Nat.testBit (2 ^ L - c % 2 ^ L) j.val)).eval
        Threshold.interpretation x = natBits L d := by
    funext j
    simp [d, hmod]
  have hlow :
      bitsVal ((ac0SubConst L c).eval Threshold.interpretation x) =
        bitsVal ((ac0Add L).eval Threshold.interpretation
          (Fin.append x (natBits L d))) % 2 ^ L := by
    have happ :
        ((Circuit.id Threshold.signature L).append
          (Circuit.pi fun j : Fin L => thConst (Nat.testBit (2 ^ L - c % 2 ^ L) j.val))).eval
          Threshold.interpretation x = Fin.append x (natBits L d) := by
      rw [Circuit.eval_append, hev_const]
      rfl
    have hout : (ac0SubConst L c).eval Threshold.interpretation x =
        fun j : Fin L =>
          (ac0Add L).eval Threshold.interpretation (Fin.append x (natBits L d)) j.castSucc := by
      funext j
      simp [ac0SubConst, happ]
    rw [hout]
    set y := (ac0Add L).eval Threshold.interpretation (Fin.append x (natBits L d))
    rw [bitsVal, bitsVal, Fin.sum_univ_castSucc]
    have hlt := bitsVal_lt (fun j : Fin L => y j.castSucc)
    change bitsVal (fun j : Fin L => y j.castSucc) =
      (bitsVal (fun j : Fin L => y j.castSucc) + (y (Fin.last L)).toNat * 2 ^ L) % 2 ^ L
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  rw [hlow, hev_full]
  rcases Nat.eq_zero_or_pos c with rfl | hcpos
  · simp [d, bitsVal_natBits_eq_mod, Nat.mod_eq_of_lt (bitsVal_lt x)]
  · have hd_lt : d < 2 ^ L := by omega
    rw [bitsVal_natBits hd_lt]
    have hx_lt : bitsVal x < 2 ^ L := bitsVal_lt x
    have heq : bitsVal x + d = (bitsVal x - c) + 1 * 2 ^ L := by omega
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

theorem depth_ac0SubConst_le (L c : ℕ) : (ac0SubConst L c).depth ≤ 7 := by
  let cv : Circuit Threshold.signature L L :=
    Circuit.pi fun j : Fin L => thConst (Nat.testBit (2 ^ L - c % 2 ^ L) j.val)
  have h1 : (ac0SubConst L c).depth ≤ ((ac0Add L).comp
      ((Circuit.id Threshold.signature L).append cv)).depth := by
    rw [Circuit.depth_le_iff]
    intro j
    exact Circuit.outputDepths_le_depth _ j.castSucc
  have h2 := Circuit.depth_comp_le (ac0Add L) ((Circuit.id Threshold.signature L).append cv)
  have h3 := Circuit.depth_append_le (Circuit.id Threshold.signature L) cv
  have h4 : cv.depth ≤ 1 := Circuit.depth_pi_le _ fun _ => by simp
  have h5 := depth_ac0Add_le L
  have hid : (Circuit.id Threshold.signature L).depth = 0 := Circuit.depth_wiring _
  omega

theorem size_ac0SubConst_le (L c : ℕ) :
    (ac0SubConst L c).size ≤ 3 * (L + 1) ^ 3 + 18 * (L + 1) := by
  have h1 : (ac0SubConst L c).size = L + (ac0Add L).size := by
    simp [ac0SubConst]
  have h2 := size_ac0Add_le L
  omega

theorem fanInAtMost_ac0SubConst (L c : ℕ) : (ac0SubConst L c).FanInAtMost (max 2 L) := by
  unfold ac0SubConst
  exact (fanInAtMost_ac0Add L).comp ((Circuit.fanInAtMost_wiring _ _).append
    (Circuit.fanInAtMost_pi fun _ => fanInAtMost_thConst _ _))

/-! ### Constant-depth `TC⁰` iterated addition of `m` unsigned `L`-bit integers -/

/-- Block width `b = max 1 (Nat.clog 2 (m + 1))` for iterated addition of `m` numbers. -/
def iterAddBlockW (m : ℕ) : ℕ :=
  max 1 (Nat.clog 2 (m + 1))

/-- Number of blocks covering `L`-bit integers when adding `m` numbers. -/
def iterAddNumBlocks (m L : ℕ) : ℕ :=
  (L + iterAddBlockW m - 1) / iterAddBlockW m

/-- Total bit width of each even/odd block assembly (`(numBlocks + 1) * b`). -/
def iterAddHalfW (m L : ℕ) : ℕ :=
  (iterAddNumBlocks m L + 1) * iterAddBlockW m

/-- Output width of `iteratedAddCircuit m L`. -/
abbrev iterAddOutW (m L : ℕ) : ℕ :=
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
            clear hsub hmod
            induction b with
            | zero => simp
            | succ k ih =>
              rw [Fin.sum_univ_castSucc]
              simp only [Fin.val_castSucc, Fin.val_last]
              rw [ih]
              have := Nat.one_le_two_pow (n := k)
              rw [pow_succ]; omega
          exact hsub.trans_eq hgeom
    _ = m * (2 ^ b - 1) := by simp

private theorem weightedSum_blockWeights_eq (m L r : ℕ) (x : Fin (m * L) → Bool) :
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

private noncomputable def iterAddEvenVec (m L : ℕ) :
    Circuit Threshold.signature (m * L) (iterAddHalfW m L) :=
  Circuit.pi fun p : Fin (iterAddHalfW m L) =>
    if 2 * (p.val / (2 * iterAddBlockW m)) < iterAddNumBlocks m L then
      weightedSumBit (blockWeights m L (2 * (p.val / (2 * iterAddBlockW m))))
        (2 ^ (2 * iterAddBlockW m)) (p.val % (2 * iterAddBlockW m))
    else thConst false

private noncomputable def iterAddOddVec (m L : ℕ) :
    Circuit Threshold.signature (m * L) (iterAddHalfW m L) :=
  Circuit.pi fun p : Fin (iterAddHalfW m L) =>
    if p.val < iterAddBlockW m then thConst false
    else if 2 * ((p.val - iterAddBlockW m) / (2 * iterAddBlockW m)) + 1 <
        iterAddNumBlocks m L then
      weightedSumBit
        (blockWeights m L (2 * ((p.val - iterAddBlockW m) / (2 * iterAddBlockW m)) + 1))
        (2 ^ (2 * iterAddBlockW m)) ((p.val - iterAddBlockW m) % (2 * iterAddBlockW m))
    else thConst false

/-- **Constant-depth `TC⁰` iterated addition circuit** adding `m` unsigned `L`-bit integers
packed in row-major order via `finProdFinEquiv : Fin m × Fin L ≃ Fin (m * L)` (`depth ≤ 10`,
polynomial size and polynomial fan-in in `(m, L)`). -/
noncomputable def iteratedAddCircuit (m L : ℕ) :
    Circuit Threshold.signature (m * L) (iterAddOutW m L) :=
  (ac0Add (iterAddHalfW m L)).comp ((iterAddEvenVec m L).append (iterAddOddVec m L))

/-- Helper: assembling `Q` non-overlapping `2 * b`-bit numbers starting at bit offset `offset`. -/
private theorem bitsVal_assembleBlocks {W b offset Q : ℕ} (hb : 0 < b)
    (hW : offset + Q * (2 * b) ≤ W) (f : ℕ → ℕ) (hf : ∀ q < Q, f q < 2 ^ (2 * b))
    (bits : Fin W → Bool)
    (hbits : ∀ p : Fin W, bits p =
      if offset ≤ p.val ∧ (p.val - offset) / (2 * b) < Q then
        Nat.testBit (f ((p.val - offset) / (2 * b))) ((p.val - offset) % (2 * b))
      else false) :
    bitsVal bits = ∑ q : Fin Q, f q.val * 2 ^ (offset + q.val * (2 * b)) := by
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
    have hq : q₁.val = q₂.val := by
      rw [← (hdiv_mod q₁.val u₁.val u₁.isLt).1, ← (hdiv_mod q₂.val u₂.val u₂.isLt).1, hsub]
    have hu : u₁.val = u₂.val := by
      rw [← (hdiv_mod q₁.val u₁.val u₁.isLt).2, ← (hdiv_mod q₂.val u₂.val u₂.isLt).2, hsub]
    exact Prod.ext (Fin.ext hq) (Fin.ext hu)
  rw [bitsVal]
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
        bitsVal (natBits (2 * b) (f q.val)) * 2 ^ (offset + q.val * (2 * b)) := by
    rw [bitsVal, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hbits (g (q, u))]
    have hoff : offset ≤ (g (q, u)).val := by dsimp only [g]; omega
    have hsub_eq : (g (q, u)).val - offset = q.val * (2 * b) + u.val := by dsimp only [g]; omega
    have hdm := hdiv_mod q.val u.val u.isLt
    simp only [hoff, hsub_eq, hdm.1, hdm.2, q.isLt, and_self, ↓reduceIte, natBits_apply]
    dsimp only [g]
    rw [pow_add]
    ring
  rw [hinner, bitsVal_natBits (hf q.val q.isLt)]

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

/-- `iteratedAddCircuit m L` computes the exact unsigned sum of `m` integers of `L` bits. -/
theorem val_eval_iteratedAddCircuit (m L : ℕ) (x : Fin (m * L) → Bool) :
    bitsVal ((iteratedAddCircuit m L).eval Threshold.interpretation x) =
      ∑ i : Fin m, bitsVal fun j : Fin L => x (finProdFinEquiv (i, j)) := by
  set b := iterAddBlockW m
  set R := iterAddNumBlocks m L
  set W := iterAddHalfW m L
  set bound := 2 ^ (2 * b)
  have hbpos : 0 < b := iterAddBlockW_pos m
  have hm_lt : m < 2 ^ b := by
    have h : m + 1 ≤ 2 ^ b := le_two_pow_iterAddBlockW m
    omega
  let S : ℕ → ℕ := fun r => ∑ idx : Fin (m * L), blockWeights m L r idx * (x idx).toNat
  have hSle : ∀ r, ∑ idx : Fin (m * L), blockWeights m L r idx ≤ bound := fun r => by
    have h1 : ∑ idx : Fin (m * L), blockWeights m L r idx ≤ m * (2 ^ b - 1) :=
      sum_blockWeights_le m L r
    calc
      _ ≤ m * (2 ^ b - 1) := h1
      _ ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul hm_lt.le (Nat.sub_le _ _)
      _ = bound := by simp [bound, two_mul, pow_add]
  have hS_lt : ∀ r, S r < 2 ^ (2 * b) := fun r => by
    have h1 : S r ≤ m * (2 ^ b - 1) :=
      (Finset.sum_le_sum fun idx _ => by cases x idx <;> simp).trans (sum_blockWeights_le m L r)
    calc
      S r ≤ m * (2 ^ b - 1) := h1
      _ ≤ m * 2 ^ b := Nat.mul_le_mul_left m (Nat.sub_le _ _)
      _ < 2 ^ b * 2 ^ b := Nat.mul_lt_mul_of_pos_right hm_lt (by positivity)
      _ = 2 ^ (2 * b) := by rw [two_mul, pow_add]
  rw [iteratedAddCircuit, Circuit.eval_comp, Circuit.eval_append, val_eval_ac0Add]
  have heven_W : 0 + ((R + 1) / 2) * (2 * b) ≤ W := by
    change 0 + ((R + 1) / 2) * (2 * b) ≤ (R + 1) * b
    have : ((R + 1) / 2) * 2 ≤ R + 1 := Nat.div_mul_le_self (R + 1) 2
    nlinarith
  have hodd_W : b + (R / 2) * (2 * b) ≤ W := by
    change b + (R / 2) * (2 * b) ≤ (R + 1) * b
    have : (R / 2) * 2 ≤ R := Nat.div_mul_le_self R 2
    nlinarith
  have heven :
      bitsVal ((iterAddEvenVec m L).eval Threshold.interpretation x) =
        ∑ q : Fin ((R + 1) / 2), S (2 * q.val) * 2 ^ (2 * q.val * b) := by
    have h := bitsVal_assembleBlocks hbpos heven_W (fun q => S (2 * q)) (fun q _ => hS_lt (2 * q))
      ((iterAddEvenVec m L).eval Threshold.interpretation x)
      (fun p => by
        rw [iterAddEvenVec, Circuit.eval_pi]
        dsimp only
        have hcond : (2 * (p.val / (2 * b)) < R) ↔
            (0 ≤ p.val ∧ (p.val - 0) / (2 * b) < (R + 1) / 2) := by
          simp only [Nat.zero_le, Nat.sub_zero, true_and]; omega
        by_cases hp : 2 * (p.val / (2 * b)) < R
        · have hp' : 2 * (p.val / (2 * iterAddBlockW m)) < iterAddNumBlocks m L := hp
          have hp2 : p.val / (2 * b) < (R + 1) / 2 := (hcond.mp hp).2
          simp only [hp', Nat.zero_le, Nat.sub_zero, true_and, hp2, ↓reduceIte]
          exact eval_weightedSumBit (hSle _) _ x 0
        · have hp' : ¬ 2 * (p.val / (2 * iterAddBlockW m)) < iterAddNumBlocks m L := hp
          have hnot : ¬ (0 ≤ p.val ∧ (p.val - 0) / (2 * b) < (R + 1) / 2) :=
            fun h => hp (hcond.mpr h)
          simp only [hp', hnot, ↓reduceIte, eval_thConst])
    simpa [mul_assoc, mul_left_comm] using h
  have hodd :
      bitsVal ((iterAddOddVec m L).eval Threshold.interpretation x) =
        ∑ q : Fin (R / 2), S (2 * q.val + 1) * 2 ^ ((2 * q.val + 1) * b) := by
    have h := bitsVal_assembleBlocks hbpos hodd_W (fun q => S (2 * q + 1))
      (fun q _ => hS_lt (2 * q + 1))
      ((iterAddOddVec m L).eval Threshold.interpretation x)
      (fun p => by
        rw [iterAddOddVec, Circuit.eval_pi]
        dsimp only
        by_cases hpb : p.val < b
        · have hpb' : p.val < iterAddBlockW m := hpb
          have hnot : ¬ (b ≤ p.val ∧ (p.val - b) / (2 * b) < R / 2) := by omega
          simp only [hpb', hnot, ↓reduceIte, eval_thConst]
        · have hpb' : ¬ p.val < iterAddBlockW m := hpb
          simp only [hpb', ↓reduceIte]
          have hcond : (2 * ((p.val - b) / (2 * b)) + 1 < R) ↔
              (b ≤ p.val ∧ (p.val - b) / (2 * b) < R / 2) := by omega
          by_cases hq : 2 * ((p.val - b) / (2 * b)) + 1 < R
          · have hq' : 2 * ((p.val - iterAddBlockW m) / (2 * iterAddBlockW m)) + 1 <
                iterAddNumBlocks m L := hq
            simp only [hq', hcond.mp hq, ↓reduceIte]
            exact eval_weightedSumBit (hSle _) _ x 0
          · have hq' : ¬ 2 * ((p.val - iterAddBlockW m) / (2 * iterAddBlockW m)) + 1 <
                iterAddNumBlocks m L := hq
            have hnot : ¬ (b ≤ p.val ∧ (p.val - b) / (2 * b) < R / 2) :=
              fun h => hq (hcond.mpr h)
            simp only [hq', hnot, ↓reduceIte, eval_thConst])
    refine h.trans (Finset.sum_congr rfl fun q _ => ?_)
    congr 2
    ring
  rw [heven, hodd, sum_range_split_even_odd R (fun r => S r * 2 ^ (r * b))]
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
  rw [bitsVal, ← Finset.sum_fiberwise_of_maps_to (g := fun j : Fin L => j.val / b)
      (t := Finset.range R) (fun j _ => by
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

/-- `iteratedAddCircuit m L` has constant depth at most `10`. -/
theorem depth_iteratedAddCircuit_le (m L : ℕ) : (iteratedAddCircuit m L).depth ≤ 10 := by
  rw [iteratedAddCircuit]
  have hcomp := Circuit.depth_comp_le (ac0Add (iterAddHalfW m L))
    ((iterAddEvenVec m L).append (iterAddOddVec m L))
  have happ := Circuit.depth_append_le (iterAddEvenVec m L) (iterAddOddVec m L)
  have hev : (iterAddEvenVec m L).depth ≤ 4 :=
    Circuit.depth_pi_le _ fun p => by
      split_ifs
      · exact depth_weightedSumBit_le _ _ _
      · simp
  have hod : (iterAddOddVec m L).depth ≤ 4 :=
    Circuit.depth_pi_le _ fun p => by
      split_ifs
      · simp
      · exact depth_weightedSumBit_le _ _ _
      · simp
  have hadd := depth_ac0Add_le (iterAddHalfW m L)
  omega

/-- Explicit polynomial upper bound on `iterAddHalfW m L`. -/
theorem iterAddHalfW_le (m L : ℕ) : iterAddHalfW m L ≤ L + 4 * (m + 1) := by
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

private theorem two_pow_two_mul_blockW_le (m : ℕ) :
    2 ^ (2 * iterAddBlockW m) ≤ 4 * (m + 1) ^ 2 := by
  have h1 := two_pow_iterAddBlockW_le m
  rw [two_mul, pow_add]
  exact (Nat.mul_le_mul h1 h1).trans_eq (by ring)

/-- Explicit polynomial upper bound on the gate count of `iteratedAddCircuit m L`. -/
theorem size_iteratedAddCircuit_le (m L : ℕ) :
    (iteratedAddCircuit m L).size ≤
      2 * (L + 4 * (m + 1)) * (16 * (m + 1) ^ 2 + 5) +
        3 * (L + 4 * (m + 1) + 1) ^ 3 + 17 * (L + 4 * (m + 1) + 1) := by
  have hWle := iterAddHalfW_le m L
  have h2b_le := two_pow_two_mul_blockW_le m
  have hbit_sz : ∀ r u, (weightedSumBit (blockWeights m L r) (2 ^ (2 * iterAddBlockW m)) u).size ≤
      16 * (m + 1) ^ 2 + 5 := fun r u => by
    have := size_weightedSumBit_le (blockWeights m L r) (2 ^ (2 * iterAddBlockW m)) u; omega
  rw [iteratedAddCircuit, Circuit.size_comp, Circuit.size_append,
    iterAddEvenVec, iterAddOddVec, Circuit.size_pi, Circuit.size_pi]
  have hs1 : (∑ p : Fin (iterAddHalfW m L),
      (if 2 * (p.val / (2 * iterAddBlockW m)) < iterAddNumBlocks m L then
        weightedSumBit (blockWeights m L (2 * (p.val / (2 * iterAddBlockW m))))
          (2 ^ (2 * iterAddBlockW m)) (p.val % (2 * iterAddBlockW m))
      else thConst false).size) ≤ iterAddHalfW m L * (16 * (m + 1) ^ 2 + 5) :=
    (Finset.sum_le_sum (g := fun _ => 16 * (m + 1) ^ 2 + 5) fun _ _ => by
      split_ifs
      · exact hbit_sz _ _
      · simp).trans_eq (by simp)
  have hs2 : (∑ p : Fin (iterAddHalfW m L),
      (if p.val < iterAddBlockW m then thConst false
      else if 2 * ((p.val - iterAddBlockW m) / (2 * iterAddBlockW m)) + 1 <
          iterAddNumBlocks m L then
        weightedSumBit
          (blockWeights m L (2 * ((p.val - iterAddBlockW m) / (2 * iterAddBlockW m)) + 1))
          (2 ^ (2 * iterAddBlockW m)) ((p.val - iterAddBlockW m) % (2 * iterAddBlockW m))
      else thConst false).size) ≤ iterAddHalfW m L * (16 * (m + 1) ^ 2 + 5) :=
    (Finset.sum_le_sum (g := fun _ => 16 * (m + 1) ^ 2 + 5) fun _ _ => by
      split_ifs
      · simp
      · exact hbit_sz _ _
      · simp).trans_eq (by simp)
  have hadd := size_ac0Add_le (iterAddHalfW m L)
  have hW1 : iterAddHalfW m L * (16 * (m + 1) ^ 2 + 5) ≤
      (L + 4 * (m + 1)) * (16 * (m + 1) ^ 2 + 5) := Nat.mul_le_mul_right _ hWle
  have hW3 : (iterAddHalfW m L + 1) ^ 3 ≤ (L + 4 * (m + 1) + 1) ^ 3 :=
    Nat.pow_le_pow_left (by omega) 3
  have h2mul : 2 * (L + 4 * (m + 1)) * (16 * (m + 1) ^ 2 + 5) =
      (L + 4 * (m + 1)) * (16 * (m + 1) ^ 2 + 5) +
      (L + 4 * (m + 1)) * (16 * (m + 1) ^ 2 + 5) := by ring
  omega

/-- Explicit polynomial upper bound on the maximum gate fan-in of `iteratedAddCircuit m L`. -/
theorem fanInAtMost_iteratedAddCircuit (m L : ℕ) :
    (iteratedAddCircuit m L).FanInAtMost (max (4 * (m + 1) ^ 2 + 1) (L + 4 * (m + 1))) := by
  set F := max (4 * (m + 1) ^ 2 + 1) (L + 4 * (m + 1))
  have h2b_le := two_pow_two_mul_blockW_le m
  have hF2 : 2 ≤ F := by
    have h1 : 4 * (m + 1) ^ 2 + 1 ≤ F := le_max_left _ _
    have h2 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow 2 (m + 1) (by omega)
    omega
  have hFW : max 2 (iterAddHalfW m L) ≤ F :=
    max_le hF2 ((iterAddHalfW_le m L).trans (le_max_right _ _))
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
  rw [iteratedAddCircuit]
  refine ((fanInAtMost_ac0Add (iterAddHalfW m L)).mono hFW).comp
    ((Circuit.fanInAtMost_pi fun _ => ?_).append (Circuit.fanInAtMost_pi fun _ => ?_))
  · split_ifs
    · exact fanInAtMost_weightedSumBit _ _ _ (hF_w _) hFb hF2
    · exact fanInAtMost_thConst false F
  · split_ifs
    · exact fanInAtMost_thConst false F
    · exact fanInAtMost_weightedSumBit _ _ _ (hF_w _) hFb hF2
    · exact fanInAtMost_thConst false F

end Cslib.Circuits.Boolean.TC0
