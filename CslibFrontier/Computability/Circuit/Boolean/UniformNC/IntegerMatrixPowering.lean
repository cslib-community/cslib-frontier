/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC.MatrixSquaring
public import Mathlib.Data.Matrix.Basic
import CslibFrontier.Computability.Circuit.Boolean.DepthTime
import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Foundations.Data.Nat.Div
import Mathlib.Data.Nat.Size

/-!
# Uniform De Morgan circuits for exact integer matrix powering

Given `n` input wires, `V ≥ 1` vertices, a horizon `T ≥ 1`, and a depth-1 input-reading
specification `baseBitGate u v b` (`b ∈ {0, 1}`) encoding a `V × V` integer matrix
`A(x)[u, v] ∈ {0, 1, 2}` whose row sums are at most `2`, this module constructs a fan-in-2
De Morgan circuit `Cslib.Circuits.Boolean.IntMatPow.matPowCircuit` deciding whether the filtered
row sum `∑_{v : acceptRow v} (A(x)^T)[start, v]` is at least `2 ^ (T - 1)`.

Since every row sum of `A(x)^t` is at most `2 ^ t`, working in exact unsigned `W`-bit binary
arithmetic with `W = T + 1` avoids all modular overflow (`2 ^ T < 2 ^ W`), eliminating rational
division, prime moduli, and Chinese remaindering
[Borodin, Cook and Pippenger][BorodinCookPippenger1983],
[Chandra, Stockmeyer and Vishkin][ChandraStockmeyerVishkin1984],
[Ladner and Fischer][LadnerFischer1980].

Each matrix multiplication computes `V * W` shifted partial products, reduces them via a
reverse-heap complete binary tree of 4-to-2 carry-save adders (`18 * W` gates per node, depth
`O(log (V * W))`), and finishes with a parallel-prefix carry-lookahead adder (`O(W log W)` gates,
depth `O(log W)`).
Binary exponentiation maintains `P_s = A^(2^s)` and `Q_s = A^(T % 2^s)` across `r = Nat.size T`
rounds (`Q_{s+1} = Q_s * (if bit s of T then P_s else I)`), followed by one filtered row-sum block
and a single OR gate testing bits `T - 1` and `T`.

Unlike `CslibFrontier.Computability.Circuit.Boolean.CarrySave` and
`CslibFrontier.Computability.Circuit.Boolean.CarryLookahead` (which build non-uniform `Circuit`
combinators via `Circuit.balanced` and `Circuit.comp` without logspace gate serialization), this
module provides closed-form fan-in-2 De Morgan gate emitters `gateCode` together with
linear-workspace `ComputableInSpace` certificates ready for
`MatrixSquaring.computableInLogSpace_encCircuit`.

## Main definitions

* `Cslib.Circuits.Boolean.IntMatPow.BaseBitGateWf`: well-formedness for depth-1 two-bit matrix
  entry specifications.
* `Cslib.Circuits.Boolean.IntMatPow.totalGates`, `gateCode`, `outWire`, `matPowCircuit`: closed-form
  gate list, output wire, and decoded `Circuit signature n 1`.

## Main results

* `Cslib.Circuits.Boolean.IntMatPow.code_matPowCircuit`, `size_matPowCircuit`: exact code and gate
  count.
* `Cslib.Circuits.Boolean.IntMatPow.totalGates_le`: polynomial gate-count upper bound
  `totalGates V T ≤ 200 * V ^ 3 * (T + 1) ^ 3`.
* `Cslib.Circuits.Boolean.IntMatPow.depth_matPowCircuit_le`:
  depth `≤ (Nat.size T + 1) * (12 * Nat.size (V * (T + 1)) + 2 * Nat.size (T + 1) + 8) + 2`.
* `Cslib.Circuits.Boolean.IntMatPow.eval_matPowCircuit_eq_true_iff`: exact equivalence with
  `2 ^ (T - 1) ≤ ∑ v : Fin V, if acceptRow v.val then (A ^ T) ⟨start, hstart⟩ v else 0`.
* `Cslib.Circuits.Boolean.IntMatPow.totalGates_inSpace`, `outWire_inSpace`, `gateCode_inSpace`:
  linear-workspace certificates for `L`-uniformity via
  `MatrixSquaring.computableInLogSpace_encCircuit`.

## References

* [A. Borodin, S. Cook, N. Pippenger, *Parallel Computation for Well-Endowed Rings and
  Space-Bounded Probabilistic Machines*][BorodinCookPippenger1983]
* [A. K. Chandra, L. Stockmeyer, U. Vishkin, *Constant depth reducibility*]
  [ChandraStockmeyerVishkin1984]
* [R. E. Ladner, M. J. Fischer, *Parallel Prefix Computation*][LadnerFischer1980]
-/

public section

namespace Cslib.Circuits.Boolean.IntMatPow

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.MatrixSquaring
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

/-! ### Elementary unsigned binary word and carry arithmetic -/

private def wordVal (f : ℕ → Bool) (W : ℕ) : ℕ :=
  ∑ l ∈ Finset.range W, (f l).toNat * 2 ^ l

private theorem wordVal_congr {f g : ℕ → Bool} {W : ℕ} (h : ∀ l < W, f l = g l) :
    wordVal f W = wordVal g W :=
  Finset.sum_congr rfl fun l hl => by rw [h l (Finset.mem_range.mp hl)]

private theorem wordVal_false (W : ℕ) : wordVal (fun _ => false) W = 0 := by
  simp only [wordVal, Bool.toNat_false, zero_mul, Finset.sum_const_zero]

private theorem wordVal_lt (f : ℕ → Bool) (W : ℕ) : wordVal f W < 2 ^ W := by
  induction W with
  | zero => simp only [wordVal, Finset.range_zero, Finset.sum_empty, pow_zero, Nat.one_pos]
  | succ W ih =>
    rw [wordVal, Finset.sum_range_succ, pow_succ']
    have hb : (f W).toNat ≤ 1 := by cases f W <;> decide
    have hmul : (f W).toNat * 2 ^ W ≤ 2 ^ W := by
      simpa only [one_mul] using Nat.mul_le_mul_right (2 ^ W) hb
    change wordVal f W + (f W).toNat * 2 ^ W < 2 * 2 ^ W
    omega

private theorem wordVal_one_at_zero {W : ℕ} (hW : 1 ≤ W) :
    wordVal (fun l => decide (l = 0)) W = 1 := by
  cases W with
  | zero => omega
  | succ W =>
    rw [wordVal, Finset.sum_range_succ']
    have hrest : ∑ k ∈ Finset.range W, (decide (k + 1 = 0)).toNat * 2 ^ (k + 1) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false, Bool.toNat_false,
        zero_mul]
    rw [hrest, Nat.zero_add]
    decide

private theorem wordVal_two_bits {b0 b1 : Bool} {W : ℕ} (hW : 2 ≤ W) :
    wordVal (fun l => if l = 0 then b0 else if l = 1 then b1 else false) W =
      b0.toNat + 2 * b1.toNat := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hW
  rw [show 2 + m = m + 1 + 1 by omega, wordVal, Finset.sum_range_succ', Finset.sum_range_succ']
  have hrest : ∑ k ∈ Finset.range m,
      (if k + 1 + 1 = 0 then b0 else if k + 1 + 1 = 1 then b1 else false).toNat *
        2 ^ (k + 1 + 1) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have h0 : k + 1 + 1 ≠ 0 := by omega
    have h1 : k + 1 + 1 ≠ 1 := by omega
    simp only [h0, h1, ↓reduceIte, Bool.toNat_false, zero_mul]
  rw [hrest]
  simp only [Nat.zero_add, pow_zero, Nat.mul_one, pow_one, ↓reduceIte,
    show (1 : ℕ) ≠ 0 by decide]
  omega

private theorem ge_two_pow_pred_iff_or {f : ℕ → Bool} {T : ℕ} (hT : 1 ≤ T) :
    2 ^ (T - 1) ≤ wordVal f (T + 1) ↔ (f (T - 1) || f T) = true := by
  have hsplit : wordVal f (T + 1) =
      wordVal f (T - 1) + (f (T - 1)).toNat * 2 ^ (T - 1) + (f T).toNat * 2 ^ T := by
    have h1 : T + 1 = (T - 1) + 1 + 1 := by omega
    have h2 : T - 1 + 1 = T := by omega
    rw [wordVal, h1, Finset.sum_range_succ, Finset.sum_range_succ, h2]
    rfl
  have hlt : wordVal f (T - 1) < 2 ^ (T - 1) := wordVal_lt f (T - 1)
  have hpow : 2 ^ T = 2 * 2 ^ (T - 1) := by
    conv_lhs => rw [show T = T - 1 + 1 by omega, pow_succ']
  have hpos : 1 ≤ 2 ^ (T - 1) := Nat.one_le_two_pow
  rw [hsplit, hpow, Bool.or_eq_true]
  cases f (T - 1) <;> cases f T <;> simp only [Bool.toNat_false, Bool.toNat_true, zero_mul,
    one_mul, Bool.false_eq_true, or_self, or_true, true_or, iff_true, iff_false] <;> omega

private def majBit (a b c : Bool) : Bool :=
  (a && b) || (((a || b) && !(a && b)) && c)

private theorem toNat_fa (a b c : Bool) :
    (((a || b) && !(a && b)) ^^ c).toNat + 2 * (majBit a b c).toNat =
      a.toNat + b.toNat + c.toNat := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem fa_xor_eq (a b : Bool) : ((a || b) && !(a && b)) = (a ^^ b) := by
  cases a <;> cases b <;> rfl

private theorem wordVal_csa3_mod (a b c : ℕ → Bool) (W : ℕ) :
    (wordVal (fun l => (a l ^^ b l) ^^ c l) W +
      wordVal (fun l => if l = 0 then false else majBit (a (l - 1)) (b (l - 1)) (c (l - 1))) W) %
        2 ^ W = (wordVal a W + wordVal b W + wordVal c W) % 2 ^ W := by
  have key : ∀ k, wordVal (fun l => (a l ^^ b l) ^^ c l) k +
      wordVal (fun l => if l = 0 then false else majBit (a (l - 1)) (b (l - 1)) (c (l - 1))) k +
      (if k = 0 then 0 else (majBit (a (k - 1)) (b (k - 1)) (c (k - 1))).toNat * 2 ^ k) =
      wordVal a k + wordVal b k + wordVal c k := by
    intro k
    induction k with
    | zero =>
      simp only [wordVal, Finset.range_zero, Finset.sum_empty, ↓reduceIte, Nat.add_zero]
    | succ k ih =>
      rw [wordVal, Finset.sum_range_succ, wordVal, Finset.sum_range_succ,
        wordVal, Finset.sum_range_succ, wordVal, Finset.sum_range_succ,
        wordVal, Finset.sum_range_succ]
      change (wordVal (fun l => (a l ^^ b l) ^^ c l) k +
          ((a k ^^ b k) ^^ c k).toNat * 2 ^ k) +
        (wordVal (fun l => if l = 0 then false else majBit (a (l - 1)) (b (l - 1)) (c (l - 1))) k +
          (if k = 0 then false else majBit (a (k - 1)) (b (k - 1)) (c (k - 1))).toNat * 2 ^ k) +
        (if k + 1 = 0 then 0 else (majBit (a k) (b k) (c k)).toNat * 2 ^ (k + 1)) =
        (wordVal a k + (a k).toNat * 2 ^ k) + (wordVal b k + (b k).toNat * 2 ^ k) +
        (wordVal c k + (c k).toNat * 2 ^ k)
      have hbit := toNat_fa (a k) (b k) (c k)
      rw [fa_xor_eq] at hbit
      have hmul : ((a k ^^ b k) ^^ c k).toNat * 2 ^ k +
          (majBit (a k) (b k) (c k)).toNat * 2 ^ (k + 1) =
          (a k).toNat * 2 ^ k + (b k).toNat * 2 ^ k + (c k).toNat * 2 ^ k := by
        rw [pow_succ']
        have := congrArg (· * 2 ^ k) hbit
        linarith
      have hprev :
          (if k = 0 then false else majBit (a (k - 1)) (b (k - 1)) (c (k - 1))).toNat * 2 ^ k =
            if k = 0 then 0 else (majBit (a (k - 1)) (b (k - 1)) (c (k - 1))).toNat * 2 ^ k := by
        cases k <;> simp only [↓reduceIte, Bool.toNat_false, zero_mul, Nat.add_eq_zero_iff,
          one_ne_zero, and_false]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [hprev]
      linarith
  have hW := key W
  cases W with
  | zero => simp only [pow_zero, Nat.mod_one]
  | succ W =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hW
    rw [← hW, Nat.add_mul_mod_self_right]

private def addCarry (a b : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | l + 1 => (a l && b l) || ((a l || b l) && addCarry a b l)

private theorem wordVal_addCarry (a b : ℕ → Bool) (W : ℕ) :
    wordVal (fun l => (a l ^^ b l) ^^ addCarry a b l) W =
      (wordVal a W + wordVal b W) % 2 ^ W := by
  have key : ∀ k, wordVal (fun l => (a l ^^ b l) ^^ addCarry a b l) k +
      (addCarry a b k).toNat * 2 ^ k = wordVal a k + wordVal b k := by
    intro k
    induction k with
    | zero =>
      simp only [wordVal, Finset.range_zero, Finset.sum_empty, addCarry, Bool.toNat_false,
        zero_mul, Nat.add_zero]
    | succ k ih =>
      rw [wordVal, Finset.sum_range_succ, wordVal, Finset.sum_range_succ,
        wordVal, Finset.sum_range_succ]
      change (wordVal (fun l => (a l ^^ b l) ^^ addCarry a b l) k +
          ((a k ^^ b k) ^^ addCarry a b k).toNat * 2 ^ k) +
        (addCarry a b (k + 1)).toNat * 2 ^ (k + 1) =
        (wordVal a k + (a k).toNat * 2 ^ k) + (wordVal b k + (b k).toNat * 2 ^ k)
      have hbit : ((a k ^^ b k) ^^ addCarry a b k).toNat +
          2 * (addCarry a b (k + 1)).toNat =
          (a k).toNat + (b k).toNat + (addCarry a b k).toNat := by
        dsimp only [addCarry]
        cases a k <;> cases b k <;> cases addCarry a b k <;> rfl
      rw [pow_succ']
      have := congrArg (· * 2 ^ k) hbit
      linarith
  have hlt := wordVal_lt (fun l => (a l ^^ b l) ^^ addCarry a b l) W
  rw [← key W, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

private def gpCombine (hi lo : Bool × Bool) : Bool × Bool :=
  (hi.1 || (hi.2 && lo.1), hi.2 && lo.2)

private theorem gpCombine_assoc (x y z : Bool × Bool) :
    gpCombine (gpCombine x y) z = gpCombine x (gpCombine y z) := by
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  rcases z with ⟨z1, z2⟩
  cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases z1 <;> cases z2 <;> rfl

private theorem gpCombine_unit_left (x : Bool × Bool) : gpCombine (false, true) x = x := by
  rcases x with ⟨x1, x2⟩
  cases x1 <;> cases x2 <;> rfl

private theorem gpCombine_unit_right (x : Bool × Bool) : gpCombine x (false, true) = x := by
  rcases x with ⟨x1, x2⟩
  cases x1 <;> cases x2 <;> rfl

private def gpRange (row : ℕ → Bool × Bool) (start : ℕ) : ℕ → Bool × Bool
  | 0 => (false, true)
  | count + 1 => gpCombine (row start) (gpRange row (start + 1) count)

private theorem gpRange_add (row : ℕ → Bool × Bool) (start m n : ℕ) :
    gpRange row start (m + n) =
      gpCombine (gpRange row start m) (gpRange row (start + m) n) := by
  induction m generalizing start with
  | zero => simp only [Nat.zero_add, gpRange, gpCombine_unit_left, Nat.add_zero]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega, gpRange, ih, gpRange, gpCombine_assoc,
      show start + 1 + m = start + (m + 1) by omega]

private theorem gpRange_eq_unit (row : ℕ → Bool × Bool) {start : ℕ}
    (h : ∀ i, start ≤ i → row i = (false, true)) (count : ℕ) :
    gpRange row start count = (false, true) := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
    rw [gpRange, h start le_rfl, gpCombine_unit_left]
    exact ih (fun i hi => h i (by omega))

private theorem gpRange_fst_eq_addCarry (a b : ℕ → Bool) (W : ℕ) :
    let revRow (i : ℕ) : Bool × Bool :=
      if i < W then (a (W - 1 - i) && b (W - 1 - i), a (W - 1 - i) || b (W - 1 - i))
      else (false, true)
    ∀ l < W, (gpRange revRow (W - 1 - l) (l + 1)).1 = addCarry a b (l + 1) := by
  intro revRow l hl
  induction l with
  | zero =>
    have hlt : W - 1 - 0 < W := by omega
    simp only [gpRange, gpCombine_unit_right, revRow, hlt, ↓reduceIte,
      show W - 1 - (W - 1 - 0) = 0 by omega, addCarry, Bool.and_false, Bool.or_false]
  | succ l ih =>
    have hlt : W - 1 - (l + 1) < W := by omega
    have hstep : W - 1 - (l + 1) + 1 = W - 1 - l := by omega
    have hsub : W - 1 - (W - 1 - (l + 1)) = l + 1 := by omega
    rw [gpRange, hstep]
    simp only [gpCombine, revRow, hlt, ↓reduceIte, hsub, ih (by omega), addCarry]

private theorem wordVal_shift_mod (a : ℕ → Bool) (b : Bool) (W s : ℕ) (hs : s < W) :
    wordVal (fun l => if s ≤ l then a (l - s) && b else false) W % 2 ^ W =
      (wordVal a W * (b.toNat * 2 ^ s)) % 2 ^ W := by
  cases b with
  | false =>
    have h0 : wordVal (fun l => if s ≤ l then a (l - s) && false else false) W = 0 := by
      refine (wordVal_congr fun l _ => ?_).trans (wordVal_false W)
      simp only [Bool.and_false, ite_self]
    simp only [h0, Bool.toNat_false, zero_mul, mul_zero]
  | true =>
    simp only [Bool.and_true, Bool.toNat_true, one_mul]
    have hsplitW : W = s + (W - s) := by omega
    have hlhs : wordVal (fun l => if s ≤ l then a (l - s) else false) W =
        wordVal a (W - s) * 2 ^ s := by
      conv_lhs => rw [wordVal, hsplitW]
      rw [Finset.sum_range_add]
      have hlo : ∑ l ∈ Finset.range s,
          (if s ≤ l then a (l - s) else false).toNat * 2 ^ l = 0 := by
        refine Finset.sum_eq_zero fun l hl => ?_
        have hlt : ¬ s ≤ l := by
          have := Finset.mem_range.mp hl
          omega
        simp only [hlt, ↓reduceIte, Bool.toNat_false, zero_mul]
      rw [hlo, Nat.zero_add, wordVal, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left, pow_add]
      ring
    have hrhs : wordVal a W * 2 ^ s =
        wordVal a (W - s) * 2 ^ s +
          (∑ j ∈ Finset.range s, (a (W - s + j)).toNat * 2 ^ j) * 2 ^ W := by
      conv_lhs => rw [wordVal, show W = (W - s) + s by omega]
      rw [Finset.sum_range_add, Nat.add_mul]
      congr 1
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.mul_assoc, Nat.mul_assoc, ← pow_add, ← pow_add,
        show W - s + j + s = j + W by omega]
    rw [hlhs, hrhs, Nat.add_mul_mod_self_right]

private theorem sum_wordVal_shift_mod (a b : ℕ → Bool) (W : ℕ) :
    (∑ s ∈ Finset.range W,
        wordVal (fun l => if s ≤ l then a (l - s) && b s else false) W) % 2 ^ W =
      (wordVal a W * wordVal b W) % 2 ^ W := by
  have h1 : (∑ s ∈ Finset.range W,
      wordVal (fun l => if s ≤ l then a (l - s) && b s else false) W) % 2 ^ W =
      (∑ s ∈ Finset.range W, (wordVal a W * ((b s).toNat * 2 ^ s))) % 2 ^ W := by
    conv_lhs => rw [Finset.sum_nat_mod]
    conv_rhs => rw [Finset.sum_nat_mod]
    congr 1
    exact Finset.sum_congr rfl fun s hs => wordVal_shift_mod a (b s) W s (Finset.mem_range.mp hs)
  rw [h1, ← Finset.mul_sum]
  rfl

/-! ### Layout geometry -/

private def zeroWire (n : ℕ) : ℕ := n

private def oneWire (n : ℕ) : ℕ := n + 1

private def csa3Size (W : ℕ) : ℕ := 9 * W

private def csa4Size (W : ℕ) : ℕ := 18 * W

private def csaTreeSize (N W : ℕ) : ℕ := (leafCount N - 1) * csa4Size W

private def claSize (W : ℕ) : ℕ := 2 * W + Nat.size W * (3 * W) + 9 * W

private def sumBlockSize (N W : ℕ) : ℕ := csaTreeSize N W + claSize W

private def ppSize (V W : ℕ) : ℕ := V * W * W

private def matEntrySize (V W : ℕ) : ℕ := ppSize V W + sumBlockSize (V * W) W

private def matMulSize (V W : ℕ) : ℕ := V * V * matEntrySize V W

private def roundsOffset (V : ℕ) : ℕ := 2 + 2 * V * V

private def matMulOffset (V W s half : ℕ) : ℕ :=
  roundsOffset V + s * (2 * matMulSize V W) + half * matMulSize V W

private def matEntryOffset (V W base u v : ℕ) : ℕ :=
  base + (u * V + v) * matEntrySize V W

private def rowSumOffset (V T : ℕ) : ℕ :=
  roundsOffset V + Nat.size T * (2 * matMulSize V (T + 1))

private def threshIdx (V T : ℕ) : ℕ :=
  rowSumOffset V T + sumBlockSize (V * (T + 1)) (T + 1)

/-- Total number of De Morgan gates in the integer matrix-powering circuit for `V` vertices and
horizon `T` (word width `T + 1`). -/
def totalGates (V T : ℕ) : ℕ := threshIdx V T + 1

/-- Output wire number of the integer matrix-powering circuit on `n` inputs. -/
def outWire (n V T : ℕ) : ℕ := n + threshIdx V T

private def sumOutWire (baseW N W l : ℕ) : ℕ :=
  baseW + csaTreeSize N W + 2 * W + Nat.size W * (3 * W) + 9 * l + 7

private def matEntryOutWire (n V W base u v l : ℕ) : ℕ :=
  sumOutWire (n + matEntryOffset V W base u v + ppSize V W) (V * W) W l

private def baseWire (n V u v l : ℕ) : ℕ :=
  if l < 2 then n + 2 + (u * V + v) * 2 + l else zeroWire n

private def idWire (n u v l : ℕ) : ℕ :=
  if u = v ∧ l = 0 then oneWire n else zeroWire n

private def qWire (n V W s u v l : ℕ) : ℕ :=
  if s = 0 then idWire n u v l
  else matEntryOutWire n V W (matMulOffset V W (s - 1) 0) u v l

private def pWire (n V W s u v l : ℕ) : ℕ :=
  if s = 0 then baseWire n V u v l
  else matEntryOutWire n V W (matMulOffset V W (s - 1) 1) u v l

private def rowOutWire (n V T l : ℕ) : ℕ :=
  sumOutWire (n + rowSumOffset V T) (V * (T + 1)) (T + 1) l

private def csa3SumWire (stageW l : ℕ) : ℕ := stageW + 9 * l + 7

private def csa3CarryWire (zeroW stageW l : ℕ) : ℕ :=
  if l = 0 then zeroW else stageW + 9 * (l - 1) + 8

private def csa4SumWire (nodeW W l : ℕ) : ℕ := csa3SumWire (nodeW + csa3Size W) l

private def csa4CarryWire (zeroW nodeW W l : ℕ) : ℕ :=
  csa3CarryWire zeroW (nodeW + csa3Size W) l

private def treeRootSumWire (treeW N W l : ℕ) : ℕ :=
  csa4SumWire (treeW + (leafCount N - 2) * csa4Size W) W l

private def treeRootCarryWire (zeroW treeW N W l : ℕ) : ℕ :=
  csa4CarryWire zeroW (treeW + (leafCount N - 2) * csa4Size W) W l

private def claGWire (claW W s l : ℕ) : ℕ :=
  if s = 0 then claW + 2 * l else claW + 2 * W + (s - 1) * (3 * W) + 3 * l + 1

private def claPWire (claW W s l : ℕ) : ℕ :=
  if s = 0 then claW + 2 * l + 1 else claW + 2 * W + (s - 1) * (3 * W) + 3 * l + 2

/-! ### Closed-form modular gate emitters -/

private def faGate (baseW a b c k : ℕ) : Op × List ℕ :=
  if k = 0 then (Op.or, [a, b])
  else if k = 1 then (Op.and, [a, b])
  else if k = 2 then (Op.not, [baseW + 1])
  else if k = 3 then (Op.and, [baseW, baseW + 2])
  else if k = 4 then (Op.or, [baseW + 3, c])
  else if k = 5 then (Op.and, [baseW + 3, c])
  else if k = 6 then (Op.not, [baseW + 5])
  else if k = 7 then (Op.and, [baseW + 4, baseW + 6])
  else (Op.or, [baseW + 1, baseW + 5])

private def csa3GateCode (stageW : ℕ) (aW bW cW : ℕ → ℕ) (idx : ℕ) : Op × List ℕ :=
  let l := idx / 9
  let k := idx % 9
  faGate (stageW + 9 * l) (aW l) (bW l) (cW l) k

private def csa4GateCode (zeroW nodeW W : ℕ) (aW bW cW dW : ℕ → ℕ) (idx : ℕ) : Op × List ℕ :=
  if idx < csa3Size W then
    csa3GateCode nodeW aW bW cW idx
  else
    csa3GateCode (nodeW + csa3Size W) (csa3SumWire nodeW) (csa3CarryWire zeroW nodeW) dW
      (idx - csa3Size W)

private def csaTreeChildSum (treeW N W : ℕ) (leafW : ℕ → ℕ → ℕ) (c l : ℕ) : ℕ :=
  if c < leafCount N then leafW c l
  else csa4SumWire (treeW + (c - leafCount N) * csa4Size W) W l

private def csaTreeChildCarry (zeroW treeW N W : ℕ) (c l : ℕ) : ℕ :=
  if c < leafCount N then zeroW
  else csa4CarryWire zeroW (treeW + (c - leafCount N) * csa4Size W) W l

private def csaTreeGateCode (zeroW treeW N W : ℕ) (leafW : ℕ → ℕ → ℕ) (idx : ℕ) : Op × List ℕ :=
  let m := idx / csa4Size W
  let off := idx % csa4Size W
  let nodeW := treeW + m * csa4Size W
  csa4GateCode zeroW nodeW W
    (csaTreeChildSum treeW N W leafW (2 * m))
    (csaTreeChildCarry zeroW treeW N W (2 * m))
    (csaTreeChildSum treeW N W leafW (2 * m + 1))
    (csaTreeChildCarry zeroW treeW N W (2 * m + 1))
    off

private def claGateCode (zeroW claW W : ℕ) (aW bW : ℕ → ℕ) (idx : ℕ) : Op × List ℕ :=
  if idx < 2 * W then
    let l := idx / 2
    let k := idx % 2
    if k = 0 then (Op.and, [aW l, bW l]) else (Op.or, [aW l, bW l])
  else if idx < 2 * W + Nat.size W * (3 * W) then
    let rem := idx - 2 * W
    let s := rem / (3 * W)
    let off := rem % (3 * W)
    let l := off / 3
    let k := off % 3
    let dist := 2 ^ min s (Nat.size W)
    let gCur := claGWire claW W s l
    let pCur := claPWire claW W s l
    if dist ≤ l then
      if k = 0 then (Op.and, [pCur, claGWire claW W s (l - dist)])
      else if k = 1 then (Op.or, [gCur, claW + 2 * W + s * (3 * W) + 3 * l])
      else (Op.and, [pCur, claPWire claW W s (l - dist)])
    else
      if k = 0 then (Op.const false, [])
      else if k = 1 then (Op.or, [gCur, gCur])
      else (Op.or, [pCur, pCur])
  else
    let rem := idx - (2 * W + Nat.size W * (3 * W))
    csa3GateCode (claW + 2 * W + Nat.size W * (3 * W)) aW bW
      (fun l => if l = 0 then zeroW else claGWire claW W (Nat.size W) (l - 1)) rem

private def sumBlockGateCode (zeroW baseW N W : ℕ) (leafW : ℕ → ℕ → ℕ) (idx : ℕ) : Op × List ℕ :=
  if idx < csaTreeSize N W then
    csaTreeGateCode zeroW baseW N W leafW idx
  else
    claGateCode zeroW (baseW + csaTreeSize N W) W
      (treeRootSumWire baseW N W) (treeRootCarryWire zeroW baseW N W) (idx - csaTreeSize N W)

private def matEntryGateCode (zeroW entryW V W : ℕ)
    (aW bW : ℕ → ℕ → ℕ) (idx : ℕ) : Op × List ℕ :=
  if idx < ppSize V W then
    let p := idx / W
    let l := idx % W
    let k := p / W
    let s := p % W
    if s ≤ l then (Op.and, [aW k (l - s), bW k s]) else (Op.const false, [])
  else
    sumBlockGateCode zeroW (entryW + ppSize V W) (V * W) W
      (fun j l => if j < V * W then entryW + j * W + l else zeroW)
      (idx - ppSize V W)

private def matMulGateCode (n base V W : ℕ)
    (aMat bMat : ℕ → ℕ → ℕ → ℕ) (idx : ℕ) : Op × List ℕ :=
  let pairIdx := idx / matEntrySize V W
  let off := idx % matEntrySize V W
  let u := pairIdx / V
  let v := pairIdx % V
  let entryW := n + base + pairIdx * matEntrySize V W
  matEntryGateCode (zeroWire n) entryW V W (fun k l => aMat u k l) (fun k l => bMat k v l) off

private def bitAt (T s : ℕ) : Bool :=
  decide ((T / 2 ^ min s (Nat.size T)) % 2 = 1)

/-- Closed-form De Morgan gate at zero-based index `i` in the integer matrix-powering circuit. -/
def gateCode (n V T : ℕ) (baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ)
    (acceptRow : ℕ → Bool) (start : ℕ) (i : ℕ) : Op × List ℕ :=
  let W := T + 1
  if i = 0 then (Op.const false, [])
  else if i = 1 then (Op.const true, [])
  else if i < roundsOffset V then
    let rem := i - 2
    let pairIdx := rem / 2
    let b := rem % 2
    baseBitGate (pairIdx / V) (pairIdx % V) b
  else if i < rowSumOffset V T then
    let rem := i - roundsOffset V
    let s := rem / (2 * matMulSize V W)
    let inRound := rem % (2 * matMulSize V W)
    if inRound < matMulSize V W then
      matMulGateCode n (matMulOffset V W s 0) V W
        (qWire n V W s)
        (fun u v l => if bitAt T s then pWire n V W s u v l else idWire n u v l)
        inRound
    else
      matMulGateCode n (matMulOffset V W s 1) V W
        (pWire n V W s) (pWire n V W s) (inRound - matMulSize V W)
  else if i < threshIdx V T then
    sumBlockGateCode (zeroWire n) (n + rowSumOffset V T) (V * W) W
      (fun j l =>
        if j < V ∧ acceptRow j then qWire n V W (Nat.size T) start j l else zeroWire n)
      (i - rowSumOffset V T)
  else
    (Op.or, [rowOutWire n V T (T - 1), rowOutWire n V T T])

private def gates (n V T : ℕ) (baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ)
    (acceptRow : ℕ → Bool) (start : ℕ) : List (Op × List ℕ) :=
  (List.range (totalGates V T)).map (gateCode n V T baseBitGate acceptRow start)

private theorem length_gates (n V T : ℕ) (baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ)
    (acceptRow : ℕ → Bool) (start : ℕ) :
    (gates n V T baseBitGate acceptRow start).length = totalGates V T := by
  simp only [gates, List.length_map, List.length_range]

/-- Well-formedness hypothesis for a depth-1 two-bit base matrix gate specification on `n` inputs
and `V` vertices (`b ∈ {0, 1}`). -/
@[expose] def BaseBitGateWf (n V : ℕ) (baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ) : Prop :=
  ∀ u < V, ∀ v < V, ∀ b < 2,
    (baseBitGate u v b).2.length = signature.Arity (baseBitGate u v b).1 ∧
      ∀ w ∈ (baseBitGate u v b).2, w < n

/-! ### Arithmetic helpers and DAG well-formedness -/

private theorem two_le_leafCount {N : ℕ} (hN : 1 ≤ N) : 2 ≤ leafCount N := by
  have := Nat.lt_size_self N
  dsimp only [leafCount, roundCount]
  omega

private theorem csa4Size_pos {W : ℕ} (hW : 1 ≤ W) : 0 < csa4Size W := by
  dsimp only [csa4Size]
  omega

private theorem matEntrySize_pos {V W : ℕ} (hV : 1 ≤ V) (hW : 1 ≤ W) : 0 < matEntrySize V W := by
  have hpp : 0 < ppSize V W := Nat.mul_pos (Nat.mul_pos hV hW) hW
  dsimp only [matEntrySize]
  omega

private theorem matMulSize_pos {V W : ℕ} (hV : 1 ≤ V) (hW : 1 ≤ W) : 0 < matMulSize V W :=
  Nat.mul_pos (Nat.mul_pos hV hV) (matEntrySize_pos hV hW)

private theorem claSize_le {W : ℕ} (hW : 1 ≤ W) : claSize W ≤ 14 * W ^ 2 := by
  have hszW : Nat.size W ≤ W := Nat.size_le_self W
  have hmul : Nat.size W * (3 * W) ≤ W * (3 * W) := Nat.mul_le_mul_right _ hszW
  dsimp only [claSize]
  nlinarith

private theorem sumBlockSize_le {N W : ℕ} (hN : 1 ≤ N) (hW : 1 ≤ W) :
    sumBlockSize N W ≤ 36 * N * W + 14 * W ^ 2 := by
  have hP : leafCount N ≤ 2 * N := leafCount_le_two_mul hN
  have hcsa : csaTreeSize N W ≤ 36 * N * W := by
    dsimp only [csaTreeSize, csa4Size]
    have h1 : leafCount N - 1 ≤ 2 * N := by omega
    calc (leafCount N - 1) * (18 * W) ≤ 2 * N * (18 * W) := Nat.mul_le_mul_right _ h1
      _ = 36 * N * W := by ring
  have hcla : claSize W ≤ 14 * W ^ 2 := claSize_le hW
  dsimp only [sumBlockSize]
  linarith

private theorem sumBlockSize_VW_le {V W : ℕ} (hV : 1 ≤ V) (hW : 1 ≤ W) :
    sumBlockSize (V * W) W ≤ 50 * V * W ^ 2 := by
  have hsb := sumBlockSize_le (Nat.mul_pos hV hW) hW
  have hW2 : 14 * W ^ 2 ≤ 14 * V * W ^ 2 := by
    calc 14 * W ^ 2 = 14 * 1 * W ^ 2 := by ring
      _ ≤ 14 * V * W ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 14 hV)
  have h36 : 36 * (V * W) * W = 36 * V * W ^ 2 := by ring
  linarith

private theorem matMulSize_le {V W : ℕ} (hV : 1 ≤ V) (hW : 1 ≤ W) :
    matMulSize V W ≤ 51 * V ^ 3 * W ^ 2 := by
  have hsb := sumBlockSize_VW_le hV hW
  have hme : matEntrySize V W ≤ 51 * V * W ^ 2 := by
    dsimp only [matEntrySize, ppSize]
    have : V * W * W = V * W ^ 2 := by ring
    linarith
  dsimp only [matMulSize]
  calc V * V * matEntrySize V W ≤ V * V * (51 * V * W ^ 2) := Nat.mul_le_mul_left _ hme
    _ = 51 * V ^ 3 * W ^ 2 := by ring

private theorem binGate_wf {op : Op} {a b bound : ℕ}
    (hop : signature.Arity op = 2) (ha : a < bound) (hb : b < bound) :
    ((op, [a, b]) : Op × List ℕ).2.length = signature.Arity ((op, [a, b]) : Op × List ℕ).1 ∧
      ∀ w ∈ ((op, [a, b]) : Op × List ℕ).2, w < bound := by
  refine ⟨hop.symm, fun w hw => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact ha
  · exact hb

private theorem faGate_wf {baseW a b c k : ℕ} (ha : a < baseW) (hb : b < baseW) (hc : c < baseW)
    (hk : k < 9) :
    (faGate baseW a b c k).2.length = signature.Arity (faGate baseW a b c k).1 ∧
      ∀ w ∈ (faGate baseW a b c k).2, w < baseW + k := by
  dsimp only [faGate]
  split_ifs <;> refine ⟨rfl, fun w hw => ?_⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw <;>
    rcases hw with rfl | rfl <;> omega

private theorem csa3GateCode_wf {stageW W idx : ℕ} {aW bW cW : ℕ → ℕ}
    (ha : ∀ l < W, aW l < stageW) (hb : ∀ l < W, bW l < stageW) (hc : ∀ l < W, cW l < stageW)
    (hidx : idx < csa3Size W) :
    (csa3GateCode stageW aW bW cW idx).2.length =
        signature.Arity (csa3GateCode stageW aW bW cW idx).1 ∧
      ∀ w ∈ (csa3GateCode stageW aW bW cW idx).2, w < stageW + idx := by
  have hl : idx / 9 < W := Nat.div_lt_of_lt_mul (by simpa only [csa3Size] using hidx)
  have hk : idx % 9 < 9 := Nat.mod_lt idx (by decide)
  have hdiv : 9 * (idx / 9) + idx % 9 = idx := Nat.div_add_mod idx 9
  obtain ⟨hlen, hlt⟩ := faGate_wf (baseW := stageW + 9 * (idx / 9))
    ((ha _ hl).trans_le (Nat.le_add_right _ _))
    ((hb _ hl).trans_le (Nat.le_add_right _ _))
    ((hc _ hl).trans_le (Nat.le_add_right _ _)) hk
  exact ⟨hlen, fun w hw => by have := hlt w hw; omega⟩

private theorem csa4GateCode_wf {zeroW nodeW W idx : ℕ} {aW bW cW dW : ℕ → ℕ}
    (hz : zeroW < nodeW) (ha : ∀ l < W, aW l < nodeW) (hb : ∀ l < W, bW l < nodeW)
    (hc : ∀ l < W, cW l < nodeW) (hd : ∀ l < W, dW l < nodeW)
    (hidx : idx < csa4Size W) :
    (csa4GateCode zeroW nodeW W aW bW cW dW idx).2.length =
        signature.Arity (csa4GateCode zeroW nodeW W aW bW cW dW idx).1 ∧
      ∀ w ∈ (csa4GateCode zeroW nodeW W aW bW cW dW idx).2, w < nodeW + idx := by
  dsimp only [csa4GateCode]
  by_cases h1 : idx < csa3Size W
  · rw [ite_eq_left h1]
    exact csa3GateCode_wf ha hb hc h1
  · rw [ite_eq_right h1]
    have hrem : idx - csa3Size W < csa3Size W := by
      dsimp only [csa4Size, csa3Size] at *
      omega
    obtain ⟨hlen, hlt⟩ := csa3GateCode_wf (stageW := nodeW + csa3Size W) (W := W)
      (aW := csa3SumWire nodeW) (bW := csa3CarryWire zeroW nodeW) (cW := dW)
      (fun l hl => by dsimp only [csa3SumWire, csa3Size]; omega)
      (fun l hl => by dsimp only [csa3CarryWire, csa3Size]; split_ifs <;> omega)
      (fun l hl => (hd l hl).trans_le (Nat.le_add_right _ _)) hrem
    exact ⟨hlen, fun w hw => by have := hlt w hw; omega⟩

private theorem csaTreeChild_lt {zeroW treeW N W m c : ℕ} {leafW : ℕ → ℕ → ℕ}
    (hN : 1 ≤ N) (hz : zeroW < treeW)
    (hleaf : ∀ j < leafCount N, ∀ l < W, leafW j l < treeW)
    (hm : m < leafCount N - 1) (hc : c ≤ 2 * m + 1) :
    (∀ l < W, csaTreeChildSum treeW N W leafW c l < treeW + m * csa4Size W) ∧
      (∀ l < W, csaTreeChildCarry zeroW treeW N W c l < treeW + m * csa4Size W) := by
  have hP := two_le_leafCount hN
  constructor <;> intro l hl
  · dsimp only [csaTreeChildSum]
    by_cases hcP : c < leafCount N
    · rw [ite_eq_left hcP]
      exact (hleaf c hcP l hl).trans_le (Nat.le_add_right _ _)
    · rw [ite_eq_right hcP]
      have hltm : c - leafCount N + 1 ≤ m := by omega
      have hmul := Nat.mul_le_mul_right (csa4Size W) hltm
      dsimp only [csa4SumWire, csa3SumWire, csa4Size, csa3Size] at *
      nlinarith
  · dsimp only [csaTreeChildCarry]
    by_cases hcP : c < leafCount N
    · rw [ite_eq_left hcP]
      exact hz.trans_le (Nat.le_add_right _ _)
    · rw [ite_eq_right hcP]
      have hltm : c - leafCount N + 1 ≤ m := by omega
      have hmul := Nat.mul_le_mul_right (csa4Size W) hltm
      dsimp only [csa4CarryWire, csa3CarryWire, csa4Size, csa3Size] at *
      split_ifs
      · omega
      · have h9 : 9 * (l - 1) + 8 < 9 * W := by omega
        nlinarith

private theorem csaTreeGateCode_wf {zeroW treeW N W idx : ℕ} {leafW : ℕ → ℕ → ℕ}
    (hN : 1 ≤ N) (hW : 1 ≤ W) (hz : zeroW < treeW)
    (hleaf : ∀ j < leafCount N, ∀ l < W, leafW j l < treeW)
    (hidx : idx < csaTreeSize N W) :
    (csaTreeGateCode zeroW treeW N W leafW idx).2.length =
        signature.Arity (csaTreeGateCode zeroW treeW N W leafW idx).1 ∧
      ∀ w ∈ (csaTreeGateCode zeroW treeW N W leafW idx).2, w < treeW + idx := by
  have hc4 : 0 < csa4Size W := csa4Size_pos hW
  have hm : idx / csa4Size W < leafCount N - 1 :=
    Nat.div_lt_of_lt_mul (by simpa only [csaTreeSize, Nat.mul_comm] using hidx)
  have hoff : idx % csa4Size W < csa4Size W := Nat.mod_lt idx hc4
  have hdiv : idx / csa4Size W * csa4Size W + idx % csa4Size W = idx := by
    simpa only [Nat.mul_comm] using Nat.div_add_mod idx (csa4Size W)
  obtain ⟨h1s, h1c⟩ := csaTreeChild_lt (m := idx / csa4Size W) (c := 2 * (idx / csa4Size W))
    hN hz hleaf hm (by omega)
  obtain ⟨h2s, h2c⟩ := csaTreeChild_lt (m := idx / csa4Size W) (c := 2 * (idx / csa4Size W) + 1)
    hN hz hleaf hm le_rfl
  obtain ⟨hlen, hlt⟩ := csa4GateCode_wf (hz.trans_le (Nat.le_add_right _ _)) h1s h1c h2s h2c hoff
  exact ⟨hlen, fun w hw => by have := hlt w hw; omega⟩

private theorem claGPWire_lt {claW W s j : ℕ} (hj : j < W) :
    claGWire claW W s j < claW + 2 * W + s * (3 * W) ∧
      claPWire claW W s j < claW + 2 * W + s * (3 * W) := by
  cases s with
  | zero =>
    simp only [claGWire, claPWire, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
    omega
  | succ s =>
    simp only [claGWire, claPWire, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    have hstep : (s + 1) * (3 * W) = s * (3 * W) + 3 * W := by rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem claGateCode_scan_wf {zeroW claW W idx : ℕ} {aW bW : ℕ → ℕ}
    (hW : 1 ≤ W) (h1 : ¬ idx < 2 * W) (h2 : idx < 2 * W + Nat.size W * (3 * W)) :
    (claGateCode zeroW claW W aW bW idx).2.length =
        signature.Arity (claGateCode zeroW claW W aW bW idx).1 ∧
      ∀ w ∈ (claGateCode zeroW claW W aW bW idx).2, w < claW + idx := by
  dsimp only [claGateCode]
  rw [ite_eq_right h1, ite_eq_left h2]
  set rem := idx - 2 * W
  set s := rem / (3 * W)
  set off := rem % (3 * W)
  set l := off / 3
  have hoff : off < 3 * W := Nat.mod_lt rem (by omega)
  have hl : l < W := Nat.div_lt_of_lt_mul hoff
  have hdiv1 : s * (3 * W) + off = rem := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod rem (3 * W)
  have hdiv2 : 3 * l + off % 3 = off := Nat.div_add_mod off 3
  have hcur := claGPWire_lt (claW := claW) (s := s) hl
  have hlo := claGPWire_lt (claW := claW) (s := s)
    (j := l - 2 ^ min s (Nat.size W)) ((Nat.sub_le l _).trans_lt hl)
  split_ifs with hdist hk0 hk1 hk0' hk1'
  · exact binGate_wf rfl (by omega) (by omega)
  · exact binGate_wf rfl (by omega) (by omega)
  · exact binGate_wf rfl (by omega) (by omega)
  · exact ⟨rfl, fun _ h => by cases h⟩
  · exact binGate_wf rfl (by omega) (by omega)
  · exact binGate_wf rfl (by omega) (by omega)

private theorem claGateCode_wf {zeroW claW W idx : ℕ} {aW bW : ℕ → ℕ}
    (hW : 1 ≤ W) (hz : zeroW < claW) (ha : ∀ l < W, aW l < claW) (hb : ∀ l < W, bW l < claW)
    (hidx : idx < claSize W) :
    (claGateCode zeroW claW W aW bW idx).2.length =
        signature.Arity (claGateCode zeroW claW W aW bW idx).1 ∧
      ∀ w ∈ (claGateCode zeroW claW W aW bW idx).2, w < claW + idx := by
  by_cases h1 : idx < 2 * W
  · dsimp only [claGateCode]
    rw [ite_eq_left h1]
    have hl : idx / 2 < W := Nat.div_lt_of_lt_mul h1
    split_ifs <;> exact binGate_wf rfl
      ((ha _ hl).trans_le (Nat.le_add_right _ _)) ((hb _ hl).trans_le (Nat.le_add_right _ _))
  · by_cases h2 : idx < 2 * W + Nat.size W * (3 * W)
    · exact claGateCode_scan_wf hW h1 h2
    · dsimp only [claGateCode]
      rw [ite_eq_right h1, ite_eq_right h2]
      have hrem : idx - (2 * W + Nat.size W * (3 * W)) < csa3Size W := by
        dsimp only [claSize, csa3Size] at *
        omega
      have hszW : 1 ≤ Nat.size W := Nat.size_pos.mpr hW
      obtain ⟨hlen, hlt⟩ := csa3GateCode_wf (stageW := claW + 2 * W + Nat.size W * (3 * W))
        (W := W) (aW := aW) (bW := bW)
        (cW := fun l => if l = 0 then zeroW else claGWire claW W (Nat.size W) (l - 1))
        (fun l hl => (ha l hl).trans_le (by omega))
        (fun l hl => (hb l hl).trans_le (by omega))
        (fun l hl => by
          split_ifs with hl0
          · omega
          · exact (claGPWire_lt (claW := claW) (s := Nat.size W) (by omega : l - 1 < W)).1)
        hrem
      exact ⟨hlen, fun w hw => by have := hlt w hw; omega⟩

private theorem sumBlockGateCode_wf {zeroW baseW N W idx : ℕ} {leafW : ℕ → ℕ → ℕ}
    (hN : 1 ≤ N) (hW : 1 ≤ W) (hz : zeroW < baseW)
    (hleaf : ∀ j < leafCount N, ∀ l < W, leafW j l < baseW)
    (hidx : idx < sumBlockSize N W) :
    (sumBlockGateCode zeroW baseW N W leafW idx).2.length =
        signature.Arity (sumBlockGateCode zeroW baseW N W leafW idx).1 ∧
      ∀ w ∈ (sumBlockGateCode zeroW baseW N W leafW idx).2, w < baseW + idx := by
  dsimp only [sumBlockGateCode]
  by_cases h1 : idx < csaTreeSize N W
  · rw [ite_eq_left h1]
    exact csaTreeGateCode_wf hN hW hz hleaf h1
  · rw [ite_eq_right h1]
    have hrem : idx - csaTreeSize N W < claSize W := by
      dsimp only [sumBlockSize] at *
      omega
    have hP := two_le_leafCount hN
    have hts : csaTreeSize N W = (leafCount N - 2) * csa4Size W + csa4Size W := by
      dsimp only [csaTreeSize]
      calc (leafCount N - 1) * csa4Size W = (leafCount N - 2 + 1) * csa4Size W := by
            rw [show leafCount N - 2 + 1 = leafCount N - 1 by omega]
        _ = (leafCount N - 2) * csa4Size W + csa4Size W := by rw [Nat.add_mul, Nat.one_mul]
    obtain ⟨hlen, hlt⟩ := claGateCode_wf (zeroW := zeroW) (claW := baseW + csaTreeSize N W)
      (W := W) (aW := treeRootSumWire baseW N W) (bW := treeRootCarryWire zeroW baseW N W)
      hW (by omega)
      (fun l hl => by
        dsimp only [treeRootSumWire, csa4SumWire, csa3SumWire, csa4Size, csa3Size] at *
        omega)
      (fun l hl => by
        dsimp only [treeRootCarryWire, csa4CarryWire, csa3CarryWire, csa4Size, csa3Size] at *
        split_ifs <;> omega)
      hrem
    exact ⟨hlen, fun w hw => by have := hlt w hw; omega⟩

private theorem matEntryGateCode_wf {zeroW entryW V W idx : ℕ} {aW bW : ℕ → ℕ → ℕ}
    (hV : 1 ≤ V) (hW : 1 ≤ W) (hz : zeroW < entryW)
    (ha : ∀ k < V, ∀ l < W, aW k l < entryW) (hb : ∀ k < V, ∀ l < W, bW k l < entryW)
    (hidx : idx < matEntrySize V W) :
    (matEntryGateCode zeroW entryW V W aW bW idx).2.length =
        signature.Arity (matEntryGateCode zeroW entryW V W aW bW idx).1 ∧
      ∀ w ∈ (matEntryGateCode zeroW entryW V W aW bW idx).2, w < entryW + idx := by
  dsimp only [matEntryGateCode]
  by_cases h1 : idx < ppSize V W
  · rw [ite_eq_left h1]
    have hp : idx / W < V * W :=
      Nat.div_lt_of_lt_mul (by dsimp only [ppSize] at h1; rw [Nat.mul_comm]; exact h1)
    have hk : idx / W / W < V := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)
    have hs : idx / W % W < W := Nat.mod_lt _ hW
    have hl : idx % W < W := Nat.mod_lt _ hW
    by_cases hsl : idx / W % W ≤ idx % W
    · rw [ite_eq_left hsl]
      exact binGate_wf rfl ((ha _ hk _ (by omega)).trans_le (Nat.le_add_right _ _))
        ((hb _ hk _ hs).trans_le (Nat.le_add_right _ _))
    · rw [ite_eq_right hsl]
      exact ⟨rfl, fun _ h => by cases h⟩
  · rw [ite_eq_right h1]
    have hrem : idx - ppSize V W < sumBlockSize (V * W) W := by
      dsimp only [matEntrySize] at *
      omega
    obtain ⟨hlen, hlt⟩ := sumBlockGateCode_wf (zeroW := zeroW) (baseW := entryW + ppSize V W)
      (N := V * W) (W := W)
      (leafW := fun j l => if j < V * W then entryW + j * W + l else zeroW)
      (Nat.mul_pos hV hW) hW (by omega)
      (fun j _ l hl => by
        split_ifs with hj
        · dsimp only [ppSize]
          nlinarith
        · omega)
      hrem
    exact ⟨hlen, fun w hw => by have := hlt w hw; omega⟩

private theorem matEntryOutWire_lt {n V W base u v l : ℕ}
    (hu : u < V) (hv : v < V) (hl : l < W) :
    matEntryOutWire n V W base u v l < n + base + matMulSize V W := by
  have hpair : u * V + v + 1 ≤ V * V := by nlinarith
  have hmul : (u * V + v) * matEntrySize V W + matEntrySize V W ≤ matMulSize V W := by
    dsimp only [matMulSize]
    have := Nat.mul_le_mul_right (matEntrySize V W) hpair
    nlinarith
  have hme : matEntrySize V W = ppSize V W + csaTreeSize (V * W) W +
      (2 * W + Nat.size W * (3 * W) + 9 * W) := by
    dsimp only [matEntrySize, sumBlockSize, claSize]
    omega
  dsimp only [matEntryOutWire, sumOutWire, matEntryOffset]
  omega

private theorem matEntryOutWire_lt_next_round {n V W s half u v l : ℕ}
    (hhalf : half ≤ 1) (hu : u < V) (hv : v < V) (hl : l < W) :
    matEntryOutWire n V W (matMulOffset V W s half) u v l < n + matMulOffset V W (s + 1) 0 := by
  have h := matEntryOutWire_lt (n := n) (base := matMulOffset V W s half) hu hv hl
  dsimp only [matMulOffset] at h ⊢
  have hstep : (s + 1) * (2 * matMulSize V W) =
      s * (2 * matMulSize V W) + 2 * matMulSize V W := by
    rw [Nat.add_mul, Nat.one_mul]
  have hhm : half * matMulSize V W ≤ matMulSize V W := by
    simpa only [one_mul] using Nat.mul_le_mul_right (matMulSize V W) hhalf
  omega

private theorem qWire_lt {n V W s u v l : ℕ}
    (hu : u < V) (hv : v < V) (hl : l < W) :
    qWire n V W s u v l < n + matMulOffset V W s 0 := by
  cases s with
  | zero =>
    dsimp only [qWire, idWire, oneWire, zeroWire, matMulOffset, roundsOffset]
    split_ifs <;> omega
  | succ s =>
    simp only [qWire, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    exact matEntryOutWire_lt_next_round (by decide) hu hv hl

private theorem pWire_lt {n V W s u v l : ℕ}
    (hu : u < V) (hv : v < V) (hl : l < W) :
    pWire n V W s u v l < n + matMulOffset V W s 0 := by
  cases s with
  | zero =>
    simp only [pWire, baseWire, zeroWire, matMulOffset, roundsOffset, zero_mul, Nat.add_zero,
      ↓reduceIte]
    split_ifs with h
    · have : u * V + v + 1 ≤ V * V := by nlinarith
      nlinarith
    · omega
  | succ s =>
    simp only [pWire, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    exact matEntryOutWire_lt_next_round le_rfl hu hv hl

private theorem matMulGateCode_wf {n base V W idx : ℕ} {aMat bMat : ℕ → ℕ → ℕ → ℕ}
    (hV : 1 ≤ V) (hW : 1 ≤ W) (hbase : 1 ≤ base)
    (ha : ∀ u < V, ∀ v < V, ∀ l < W, aMat u v l < n + base)
    (hb : ∀ u < V, ∀ v < V, ∀ l < W, bMat u v l < n + base)
    (hidx : idx < matMulSize V W) :
    (matMulGateCode n base V W aMat bMat idx).2.length =
        signature.Arity (matMulGateCode n base V W aMat bMat idx).1 ∧
      ∀ w ∈ (matMulGateCode n base V W aMat bMat idx).2, w < n + base + idx := by
  have hme : 0 < matEntrySize V W := matEntrySize_pos hV hW
  have hpair : idx / matEntrySize V W < V * V :=
    Nat.div_lt_of_lt_mul (by simpa only [matMulSize, Nat.mul_comm] using hidx)
  have hoff : idx % matEntrySize V W < matEntrySize V W := Nat.mod_lt idx hme
  have hu : idx / matEntrySize V W / V < V := Nat.div_lt_of_lt_mul hpair
  have hv : idx / matEntrySize V W % V < V := Nat.mod_lt _ hV
  have hdiv : idx / matEntrySize V W * matEntrySize V W + idx % matEntrySize V W = idx := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod idx (matEntrySize V W)
  obtain ⟨hlen, hlt⟩ := matEntryGateCode_wf (zeroW := zeroWire n)
    (entryW := n + base + idx / matEntrySize V W * matEntrySize V W) (V := V) (W := W)
    (aW := fun k l => aMat (idx / matEntrySize V W / V) k l)
    (bW := fun k l => bMat k (idx / matEntrySize V W % V) l) hV hW
    (by dsimp only [zeroWire]; omega)
    (fun k hk l hl => (ha _ hu k hk l hl).trans_le (Nat.le_add_right _ _))
    (fun k hk l hl => (hb k hk _ hv l hl).trans_le (Nat.le_add_right _ _))
    hoff
  exact ⟨hlen, fun w hw => by have := hlt w hw; omega⟩

private theorem gateCode_base_wf {n V T i : ℕ} {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ}
    {acceptRow : ℕ → Bool} {start : ℕ}
    (hV : 1 ≤ V) (hbase : BaseBitGateWf n V baseBitGate)
    (hi0 : i ≠ 0) (hi1 : i ≠ 1) (hbase_i : i < roundsOffset V) :
    (gateCode n V T baseBitGate acceptRow start i).2.length =
        signature.Arity (gateCode n V T baseBitGate acceptRow start i).1 ∧
      ∀ w ∈ (gateCode n V T baseBitGate acceptRow start i).2, w < n + i := by
  dsimp only [gateCode]
  rw [ite_eq_right hi0, ite_eq_right hi1, ite_eq_left hbase_i]
  have hrem : i - 2 < 2 * (V * V) := by
    dsimp only [roundsOffset] at hbase_i
    rw [← Nat.mul_assoc]
    omega
  have hpair : (i - 2) / 2 < V * V := Nat.div_lt_of_lt_mul hrem
  have hu : (i - 2) / 2 / V < V := Nat.div_lt_of_lt_mul hpair
  have hv : (i - 2) / 2 % V < V := Nat.mod_lt _ hV
  have hb : (i - 2) % 2 < 2 := Nat.mod_lt _ (by decide)
  obtain ⟨hlen, hlt⟩ := hbase _ hu _ hv _ hb
  exact ⟨hlen, fun w hw => (hlt w hw).trans_le (Nat.le_add_right n i)⟩

private theorem gateCode_round_wf {n V T i : ℕ} {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ}
    {acceptRow : ℕ → Bool} {start : ℕ} (hV : 1 ≤ V)
    (hi0 : i ≠ 0) (hi1 : i ≠ 1) (hbase_i : ¬ i < roundsOffset V)
    (hround_i : i < rowSumOffset V T) :
    (gateCode n V T baseBitGate acceptRow start i).2.length =
        signature.Arity (gateCode n V T baseBitGate acceptRow start i).1 ∧
      ∀ w ∈ (gateCode n V T baseBitGate acceptRow start i).2, w < n + i := by
  dsimp only [gateCode]
  rw [ite_eq_right hi0, ite_eq_right hi1, ite_eq_right hbase_i, ite_eq_left hround_i]
  have hW1 : 1 ≤ T + 1 := Nat.succ_pos T
  have hmm : 0 < matMulSize V (T + 1) := matMulSize_pos hV hW1
  set rem := i - roundsOffset V
  set s := rem / (2 * matMulSize V (T + 1))
  set inR := rem % (2 * matMulSize V (T + 1))
  have hdiv : s * (2 * matMulSize V (T + 1)) + inR = rem := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod rem _
  have hinR_lt : inR < 2 * matMulSize V (T + 1) := Nat.mod_lt rem (by omega)
  have hmo0 : matMulOffset V (T + 1) s 0 = roundsOffset V + s * (2 * matMulSize V (T + 1)) := by
    simp only [matMulOffset, zero_mul, Nat.add_zero]
  have hidlt : ∀ u < V, ∀ v < V, ∀ l < T + 1,
      idWire n u v l < n + matMulOffset V (T + 1) s 0 := fun _ _ _ _ _ _ => by
    dsimp only [idWire, oneWire, zeroWire, matMulOffset, roundsOffset]
    split_ifs <;> omega
  by_cases hhalf : inR < matMulSize V (T + 1)
  · rw [ite_eq_left hhalf]
    obtain ⟨hlen, hlt⟩ := matMulGateCode_wf (n := n) (base := matMulOffset V (T + 1) s 0)
      (V := V) (W := T + 1) (aMat := qWire n V (T + 1) s)
      (bMat := fun u v l => if bitAt T s then pWire n V (T + 1) s u v l else idWire n u v l)
      hV hW1 (by dsimp only [matMulOffset, roundsOffset]; omega)
      (fun _ hu _ hv _ hl => qWire_lt hu hv hl)
      (fun u hu v hv l hl => by
        split_ifs
        · exact pWire_lt hu hv hl
        · exact hidlt u hu v hv l hl)
      hhalf
    exact ⟨hlen, fun w hw => by have := hlt w hw; omega⟩
  · rw [ite_eq_right hhalf]
    have hmo1 : matMulOffset V (T + 1) s 1 = matMulOffset V (T + 1) s 0 + matMulSize V (T + 1) := by
      simp only [matMulOffset, zero_mul, one_mul, Nat.add_zero]
    obtain ⟨hlen, hlt⟩ := matMulGateCode_wf (n := n) (base := matMulOffset V (T + 1) s 1)
      (V := V) (W := T + 1) (aMat := pWire n V (T + 1) s) (bMat := pWire n V (T + 1) s)
      hV hW1 (by dsimp only [matMulOffset, roundsOffset]; omega)
      (fun _ hu _ hv _ hl => (pWire_lt hu hv hl).trans_le (by omega))
      (fun _ hu _ hv _ hl => (pWire_lt hu hv hl).trans_le (by omega))
      (by omega : inR - matMulSize V (T + 1) < matMulSize V (T + 1))
    exact ⟨hlen, fun w hw => by have := hlt w hw; omega⟩

private theorem gateCode_rowSum_wf {n V T i : ℕ} {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ}
    {acceptRow : ℕ → Bool} {start : ℕ} (hV : 1 ≤ V) (hstart : start < V)
    (hi0 : i ≠ 0) (hi1 : i ≠ 1) (hbase_i : ¬ i < roundsOffset V)
    (hround_i : ¬ i < rowSumOffset V T) (hrow_i : i < threshIdx V T) :
    (gateCode n V T baseBitGate acceptRow start i).2.length =
        signature.Arity (gateCode n V T baseBitGate acceptRow start i).1 ∧
      ∀ w ∈ (gateCode n V T baseBitGate acceptRow start i).2, w < n + i := by
  dsimp only [gateCode]
  rw [ite_eq_right hi0, ite_eq_right hi1, ite_eq_right hbase_i, ite_eq_right hround_i,
    ite_eq_left hrow_i]
  have hW1 : 1 ≤ T + 1 := Nat.succ_pos T
  have hrem : i - rowSumOffset V T < sumBlockSize (V * (T + 1)) (T + 1) := by
    dsimp only [threshIdx] at hrow_i
    omega
  have hqfin : ∀ u < V, ∀ v < V, ∀ l < T + 1,
      qWire n V (T + 1) (Nat.size T) u v l < n + rowSumOffset V T := by
    intro u hu v hv l hl
    have h := qWire_lt (n := n) (s := Nat.size T) hu hv hl
    simpa only [matMulOffset, zero_mul, Nat.add_zero, rowSumOffset] using h
  obtain ⟨hlen, hlt⟩ := sumBlockGateCode_wf (zeroW := zeroWire n)
    (baseW := n + rowSumOffset V T) (N := V * (T + 1)) (W := T + 1)
    (leafW := fun j l =>
      if j < V ∧ acceptRow j then qWire n V (T + 1) (Nat.size T) start j l else zeroWire n)
    (Nat.mul_pos hV hW1) hW1
    (by dsimp only [zeroWire, rowSumOffset, roundsOffset]; omega)
    (fun j _ l hl => by
      split_ifs with hj
      · exact hqfin start hstart j hj.1 l hl
      · dsimp only [zeroWire, rowSumOffset, roundsOffset]; omega)
    hrem
  exact ⟨hlen, fun w hw => by have := hlt w hw; omega⟩

private theorem isCodeFrom_gates {n V T : ℕ} {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ}
    {acceptRow : ℕ → Bool} {start : ℕ}
    (hstart : start < V) (hbase : BaseBitGateWf n V baseBitGate) :
    Program.IsCodeFrom signature n 0 (gates n V T baseBitGate acceptRow start) := by
  have hV : 1 ≤ V := by omega
  refine Program.isCodeFrom_of_getElem fun i hi => ?_
  rw [length_gates] at hi
  simp only [gates, List.getElem_map, List.getElem_range, Nat.add_zero]
  by_cases hi0 : i = 0
  · dsimp only [gateCode]
    rw [ite_eq_left hi0]
    exact ⟨rfl, fun _ h => by cases h⟩
  · by_cases hi1 : i = 1
    · dsimp only [gateCode]
      rw [ite_eq_right hi0, ite_eq_left hi1]
      exact ⟨rfl, fun _ h => by cases h⟩
    · by_cases hbase_i : i < roundsOffset V
      · exact gateCode_base_wf hV hbase hi0 hi1 hbase_i
      · by_cases hround_i : i < rowSumOffset V T
        · exact gateCode_round_wf hV hi0 hi1 hbase_i hround_i
        · by_cases hrow_i : i < threshIdx V T
          · exact gateCode_rowSum_wf hV hstart hi0 hi1 hbase_i hround_i hrow_i
          · dsimp only [gateCode]
            rw [ite_eq_right hi0, ite_eq_right hi1, ite_eq_right hbase_i, ite_eq_right hround_i,
              ite_eq_right hrow_i]
            dsimp only [totalGates] at hi
            have hrow_lt : ∀ l < T + 1, rowOutWire n V T l < n + threshIdx V T := fun l hl => by
              dsimp only [rowOutWire, sumOutWire, threshIdx, sumBlockSize, claSize]
              omega
            exact binGate_wf rfl ((hrow_lt (T - 1) (by omega)).trans_le (by omega))
              ((hrow_lt T (by omega)).trans_le (by omega))

/-- **The integer matrix-powering De Morgan circuit** on `n` inputs, `V` vertices (`start < V`),
and horizon `T`. -/
def matPowCircuit (n V T : ℕ) (baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ)
    (acceptRow : ℕ → Bool) (start : ℕ) (hstart : start < V)
    (hbase : BaseBitGateWf n V baseBitGate) : Circuit signature n 1 :=
  (Circuit.ofCode n 1 (gates n V T baseBitGate acceptRow start, [outWire n V T])).get <| by
    rw [Circuit.isSome_ofCode_iff]
    refine ⟨isCodeFrom_gates hstart hbase, rfl, fun w hw => ?_⟩
    simp only [List.mem_singleton] at hw
    subst hw
    rw [length_gates, outWire, totalGates]
    omega

/-- Exact serialized code of `matPowCircuit`. -/
theorem code_matPowCircuit (n V T : ℕ) (baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ)
    (acceptRow : ℕ → Bool) (start : ℕ) (hstart : start < V)
    (hbase : BaseBitGateWf n V baseBitGate) :
    (matPowCircuit n V T baseBitGate acceptRow start hstart hbase).code =
      ((List.range (totalGates V T)).map (gateCode n V T baseBitGate acceptRow start),
        [outWire n V T]) :=
  Circuit.code_of_ofCode_eq_some (Option.some_get _).symm

/-- Exact gate count of `matPowCircuit`. -/
theorem size_matPowCircuit (n V T : ℕ) (baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ)
    (acceptRow : ℕ → Bool) (start : ℕ) (hstart : start < V)
    (hbase : BaseBitGateWf n V baseBitGate) :
    (matPowCircuit n V T baseBitGate acceptRow start hstart hbase).size = totalGates V T := by
  rw [← Circuit.length_code_fst, code_matPowCircuit, List.length_map, List.length_range]


/-! ### Gate-level evaluation, depth, and slice-indexing helpers -/

private abbrev evalW {n : ℕ} (gs : List (Op × List ℕ)) (x : BitString n) (w : ℕ) : Bool :=
  (evalCode interpretation false (List.ofFn x) gs).getD w false

private abbrev depthW (n : ℕ) (gs : List (Op × List ℕ)) (w : ℕ) : ℕ :=
  (wireDepthsCode n gs).getD w 0

private theorem depthInterp_const (b : Bool) (v : Fin (signature.Arity (Op.const b)) → ℕ) :
    depthInterpretation (σ := signature) 1 (Op.const b) v = 1 := rfl

private theorem depthInterp_not (v : Fin (signature.Arity Op.not) → ℕ) :
    depthInterpretation (σ := signature) 1 Op.not v = v ⟨0, by decide⟩ + 1 := by
  simp only [depthInterpretation, Pi.one_apply, Fin.foldl_succ_last, Fin.foldl_zero,
    Nat.zero_max]
  rfl

private theorem depthInterp_bin {op : Op} (h : signature.Arity op = 2)
    (v : Fin (signature.Arity op) → ℕ) :
    depthInterpretation (σ := signature) 1 op v =
      max (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) + 1 := by
  cases op with
  | const _ => cases h
  | not => cases h
  | and | or =>
    simp only [depthInterpretation, Pi.one_apply, Fin.foldl_succ_last, Fin.foldl_zero,
      Nat.zero_max]
    rfl

private theorem depth_gate_eval {n i : ℕ} {op : Op} {args : List ℕ} {gs : List (Op × List ℕ)}
    (hwf : Program.IsCodeFrom signature n 0 gs) (hg : gs[i]? = some (op, args)) :
    depthW n gs (n + i) = depthInterpretation (σ := signature) 1 op
      (fun a => (args[a.val]?.elim 0 fun w => depthW n gs w)) := by
  have h := getD_evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0)
    (by simpa only [List.length_replicate] using hwf) hg
  rwa [List.length_replicate] at h

private theorem depth_gate_const {n i : ℕ} {gs : List (Op × List ℕ)} {b : Bool}
    (hwf : Program.IsCodeFrom signature n 0 gs) (hg : gs[i]? = some (Op.const b, [])) :
    depthW n gs (n + i) = 1 :=
  (depth_gate_eval hwf hg).trans (depthInterp_const b _)

private theorem depth_gate_not {n i a : ℕ} {gs : List (Op × List ℕ)}
    (hwf : Program.IsCodeFrom signature n 0 gs) (hg : gs[i]? = some (Op.not, [a])) :
    depthW n gs (n + i) = depthW n gs a + 1 :=
  (depth_gate_eval hwf hg).trans (depthInterp_not _)

private theorem depth_gate_bin {n i a b : ℕ} {op : Op} {gs : List (Op × List ℕ)}
    (hop : signature.Arity op = 2)
    (hwf : Program.IsCodeFrom signature n 0 gs) (hg : gs[i]? = some (op, [a, b])) :
    depthW n gs (n + i) = max (depthW n gs a) (depthW n gs b) + 1 :=
  (depth_gate_eval hwf hg).trans (depthInterp_bin hop _)

private theorem depth_gate_and {n i a b : ℕ} {gs : List (Op × List ℕ)}
    (hwf : Program.IsCodeFrom signature n 0 gs) (hg : gs[i]? = some (Op.and, [a, b])) :
    depthW n gs (n + i) = max (depthW n gs a) (depthW n gs b) + 1 :=
  depth_gate_bin rfl hwf hg

private theorem depth_gate_or {n i a b : ℕ} {gs : List (Op × List ℕ)}
    (hwf : Program.IsCodeFrom signature n 0 gs) (hg : gs[i]? = some (Op.or, [a, b])) :
    depthW n gs (n + i) = max (depthW n gs a) (depthW n gs b) + 1 :=
  depth_gate_bin rfl hwf hg

private theorem eval_gate_const {n i : ℕ} {x : BitString n} {gs : List (Op × List ℕ)} {b : Bool}
    (hwf : Program.IsCodeFrom signature n 0 gs) (hg : gs[i]? = some (Op.const b, [])) :
    evalW gs x (n + i) = b := by
  have h := getD_evalCode interpretation false (List.ofFn x)
    (by simpa only [List.length_ofFn] using hwf) hg
  rw [List.length_ofFn] at h
  exact h

private theorem eval_gate_not {n i a : ℕ} {x : BitString n} {gs : List (Op × List ℕ)}
    (hwf : Program.IsCodeFrom signature n 0 gs) (hg : gs[i]? = some (Op.not, [a])) :
    evalW gs x (n + i) = !(evalW gs x a) := by
  have h := getD_evalCode interpretation false (List.ofFn x)
    (by simpa only [List.length_ofFn] using hwf) hg
  rw [List.length_ofFn] at h
  exact h

private theorem eval_gate_and {n i a b : ℕ} {x : BitString n} {gs : List (Op × List ℕ)}
    (hwf : Program.IsCodeFrom signature n 0 gs) (hg : gs[i]? = some (Op.and, [a, b])) :
    evalW gs x (n + i) = (evalW gs x a && evalW gs x b) := by
  have h := getD_evalCode interpretation false (List.ofFn x)
    (by simpa only [List.length_ofFn] using hwf) hg
  rw [List.length_ofFn] at h
  exact h

private theorem eval_gate_or {n i a b : ℕ} {x : BitString n} {gs : List (Op × List ℕ)}
    (hwf : Program.IsCodeFrom signature n 0 gs) (hg : gs[i]? = some (Op.or, [a, b])) :
    evalW gs x (n + i) = (evalW gs x a || evalW gs x b) := by
  have h := getD_evalCode interpretation false (List.ofFn x)
    (by simpa only [List.length_ofFn] using hwf) hg
  rw [List.length_ofFn] at h
  exact h

private theorem slice_csa3_fa {n gBase W l k : ℕ} {aW bW cW : ℕ → ℕ} {gs : List (Op × List ℕ)}
    (hslice : ∀ idx < csa3Size W, gs[gBase + idx]? = some (csa3GateCode (n + gBase) aW bW cW idx))
    (hl : l < W) (hk : k < 9) :
    gs[gBase + 9 * l + k]? = some (faGate (n + (gBase + 9 * l)) (aW l) (bW l) (cW l) k) := by
  have hidx : 9 * l + k < csa3Size W := by dsimp only [csa3Size]; omega
  have hget := hslice (9 * l + k) hidx
  rw [show gBase + (9 * l + k) = gBase + 9 * l + k by omega] at hget
  rw [hget]
  congr 1
  dsimp only [csa3GateCode]
  rw [show 9 * l + k = l * 9 + k by ring, Nat.mul_add_div_of_lt _ hk,
    Nat.mul_add_mod_of_lt hk, Nat.add_assoc]

private theorem slice_csa4_fst {n gBase zeroW W idx : ℕ} {aW bW cW dW : ℕ → ℕ}
    {gs : List (Op × List ℕ)}
    (hslice : ∀ idx < csa4Size W,
      gs[gBase + idx]? = some (csa4GateCode zeroW (n + gBase) W aW bW cW dW idx))
    (hidx : idx < csa3Size W) :
    gs[gBase + idx]? = some (csa3GateCode (n + gBase) aW bW cW idx) := by
  have hlt : idx < csa4Size W := by dsimp only [csa4Size, csa3Size] at *; omega
  rw [hslice idx hlt]
  simp only [csa4GateCode, hidx, ↓reduceIte]

private theorem slice_csa4_snd {n gBase zeroW W idx : ℕ} {aW bW cW dW : ℕ → ℕ}
    {gs : List (Op × List ℕ)}
    (hslice : ∀ idx < csa4Size W,
      gs[gBase + idx]? = some (csa4GateCode zeroW (n + gBase) W aW bW cW dW idx))
    (hidx : idx < csa3Size W) :
    gs[gBase + csa3Size W + idx]? = some (csa3GateCode (n + (gBase + csa3Size W))
      (csa3SumWire (n + gBase)) (csa3CarryWire zeroW (n + gBase)) dW idx) := by
  have hlt : csa3Size W + idx < csa4Size W := by dsimp only [csa4Size, csa3Size] at *; omega
  have hget := hslice (csa3Size W + idx) hlt
  rw [show gBase + (csa3Size W + idx) = gBase + csa3Size W + idx by omega] at hget
  rw [hget]
  simp only [csa4GateCode, show ¬ csa3Size W + idx < csa3Size W by omega, ↓reduceIte,
    Nat.add_sub_cancel_left, Nat.add_assoc]

private theorem slice_csaTree_node {n gBase zeroW N W m off : ℕ} {leafW : ℕ → ℕ → ℕ}
    {gs : List (Op × List ℕ)}
    (hslice : ∀ idx < csaTreeSize N W,
      gs[gBase + idx]? = some (csaTreeGateCode zeroW (n + gBase) N W leafW idx))
    (hm : m < leafCount N - 1) (hoff : off < csa4Size W) :
    gs[gBase + m * csa4Size W + off]? = some (csa4GateCode zeroW (n + (gBase + m * csa4Size W)) W
      (csaTreeChildSum (n + gBase) N W leafW (2 * m))
      (csaTreeChildCarry zeroW (n + gBase) N W (2 * m))
      (csaTreeChildSum (n + gBase) N W leafW (2 * m + 1))
      (csaTreeChildCarry zeroW (n + gBase) N W (2 * m + 1)) off) := by
  have hidx : m * csa4Size W + off < csaTreeSize N W := by
    dsimp only [csaTreeSize]
    have := Nat.mul_le_mul_right (csa4Size W) (Nat.succ_le_of_lt hm)
    nlinarith
  have hget := hslice (m * csa4Size W + off) hidx
  rw [show gBase + (m * csa4Size W + off) = gBase + m * csa4Size W + off by omega] at hget
  rw [hget]
  congr 1
  dsimp only [csaTreeGateCode]
  rw [Nat.mul_add_div_of_lt _ hoff, Nat.mul_add_mod_of_lt hoff, Nat.add_assoc]

private theorem slice_cla_init_g {n gBase zeroW W l : ℕ} {aW bW : ℕ → ℕ}
    {gs : List (Op × List ℕ)}
    (hslice : ∀ idx < claSize W,
      gs[gBase + idx]? = some (claGateCode zeroW (n + gBase) W aW bW idx))
    (hl : l < W) :
    gs[gBase + 2 * l]? = some (Op.and, [aW l, bW l]) := by
  rw [hslice (2 * l) (by dsimp only [claSize]; omega)]
  congr 1
  dsimp only [claGateCode]
  rw [ite_eq_left (by omega : 2 * l < 2 * W), show 2 * l = l * 2 + 0 by ring,
    Nat.mul_add_div_of_lt _ (by decide : 0 < 2), Nat.mul_add_mod_of_lt (by decide : 0 < 2),
    ite_eq_left rfl]

private theorem slice_cla_init_p {n gBase zeroW W l : ℕ} {aW bW : ℕ → ℕ}
    {gs : List (Op × List ℕ)}
    (hslice : ∀ idx < claSize W,
      gs[gBase + idx]? = some (claGateCode zeroW (n + gBase) W aW bW idx))
    (hl : l < W) :
    gs[gBase + (2 * l + 1)]? = some (Op.or, [aW l, bW l]) := by
  rw [hslice (2 * l + 1) (by dsimp only [claSize]; omega)]
  congr 1
  dsimp only [claGateCode]
  rw [ite_eq_left (by omega : 2 * l + 1 < 2 * W), show 2 * l + 1 = l * 2 + 1 by ring,
    Nat.mul_add_div_of_lt _ (by decide : 1 < 2), Nat.mul_add_mod_of_lt (by decide : 1 < 2),
    ite_eq_right (by decide : (1 : ℕ) ≠ 0)]

private theorem slice_cla_scan {n gBase zeroW W s l k : ℕ} {aW bW : ℕ → ℕ}
    {gs : List (Op × List ℕ)}
    (hslice : ∀ idx < claSize W,
      gs[gBase + idx]? = some (claGateCode zeroW (n + gBase) W aW bW idx))
    (hs : s < Nat.size W) (hl : l < W) (hk : k < 3) :
    gs[gBase + (2 * W + s * (3 * W) + (3 * l + k))]? =
      some (let dist := 2 ^ s
        let gCur := claGWire (n + gBase) W s l
        let pCur := claPWire (n + gBase) W s l
        if dist ≤ l then
          if k = 0 then (Op.and, [pCur, claGWire (n + gBase) W s (l - dist)])
          else if k = 1 then (Op.or, [gCur, n + gBase + 2 * W + s * (3 * W) + 3 * l])
          else (Op.and, [pCur, claPWire (n + gBase) W s (l - dist)])
        else
          if k = 0 then (Op.const false, [])
          else if k = 1 then (Op.or, [gCur, gCur])
          else (Op.or, [pCur, pCur])) := by
  have hrem_lt : s * (3 * W) + (3 * l + k) < Nat.size W * (3 * W) := by
    have := Nat.mul_le_mul_right (3 * W) (Nat.succ_le_of_lt hs)
    nlinarith
  rw [hslice _ (by dsimp only [claSize]; omega)]
  congr 1
  dsimp only [claGateCode]
  rw [ite_eq_right (by omega), ite_eq_left (by omega),
    show 2 * W + s * (3 * W) + (3 * l + k) - 2 * W = s * (3 * W) + (3 * l + k) by omega,
    Nat.mul_add_div_of_lt _ (by omega : 3 * l + k < 3 * W),
    Nat.mul_add_mod_of_lt (by omega : 3 * l + k < 3 * W),
    show 3 * l + k = l * 3 + k by ring, Nat.mul_add_div_of_lt _ hk, Nat.mul_add_mod_of_lt hk,
    Nat.min_eq_left hs.le]

private theorem slice_cla_final {n gBase zeroW W idx : ℕ} {aW bW : ℕ → ℕ}
    {gs : List (Op × List ℕ)}
    (hslice : ∀ idx < claSize W,
      gs[gBase + idx]? = some (claGateCode zeroW (n + gBase) W aW bW idx))
    (hidx : idx < csa3Size W) :
    gs[gBase + (2 * W + Nat.size W * (3 * W)) + idx]? =
      some (csa3GateCode (n + (gBase + (2 * W + Nat.size W * (3 * W)))) aW bW
        (fun l => if l = 0 then zeroW else claGWire (n + gBase) W (Nat.size W) (l - 1)) idx) := by
  have htot : 2 * W + Nat.size W * (3 * W) + idx < claSize W := by
    dsimp only [claSize, csa3Size] at *
    omega
  have hget := hslice _ htot
  rw [show gBase + (2 * W + Nat.size W * (3 * W) + idx) =
      gBase + (2 * W + Nat.size W * (3 * W)) + idx by omega] at hget
  rw [hget]
  congr 1
  dsimp only [claGateCode]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left,
    show n + (gBase + (2 * W + Nat.size W * (3 * W))) =
      n + gBase + 2 * W + Nat.size W * (3 * W) by omega]

private theorem slice_sumBlock_tree {n gBase zeroW N W idx : ℕ} {leafW : ℕ → ℕ → ℕ}
    {gs : List (Op × List ℕ)}
    (hslice : ∀ idx < sumBlockSize N W,
      gs[gBase + idx]? = some (sumBlockGateCode zeroW (n + gBase) N W leafW idx))
    (hidx : idx < csaTreeSize N W) :
    gs[gBase + idx]? = some (csaTreeGateCode zeroW (n + gBase) N W leafW idx) := by
  rw [hslice idx (by dsimp only [sumBlockSize]; omega)]
  simp only [sumBlockGateCode, hidx, ↓reduceIte]

private theorem slice_sumBlock_cla {n gBase zeroW N W idx : ℕ} {leafW : ℕ → ℕ → ℕ}
    {gs : List (Op × List ℕ)}
    (hslice : ∀ idx < sumBlockSize N W,
      gs[gBase + idx]? = some (sumBlockGateCode zeroW (n + gBase) N W leafW idx))
    (hidx : idx < claSize W) :
    gs[gBase + csaTreeSize N W + idx]? = some (claGateCode zeroW (n + (gBase + csaTreeSize N W)) W
      (treeRootSumWire (n + gBase) N W) (treeRootCarryWire zeroW (n + gBase) N W) idx) := by
  have htot : csaTreeSize N W + idx < sumBlockSize N W := by dsimp only [sumBlockSize]; omega
  have hget := hslice _ htot
  rw [show gBase + (csaTreeSize N W + idx) = gBase + csaTreeSize N W + idx by omega] at hget
  rw [hget]
  simp only [sumBlockGateCode, show ¬ csaTreeSize N W + idx < csaTreeSize N W by omega,
    ↓reduceIte, Nat.add_sub_cancel_left, Nat.add_assoc]

private theorem slice_matEntry_pp {n gBase zeroW V W j l : ℕ} {aW bW : ℕ → ℕ → ℕ}
    {gs : List (Op × List ℕ)}
    (hslice : ∀ idx < matEntrySize V W,
      gs[gBase + idx]? = some (matEntryGateCode zeroW (n + gBase) V W aW bW idx))
    (hj : j < V * W) (hl : l < W) :
    gs[gBase + (j * W + l)]? =
      some (if j % W ≤ l then (Op.and, [aW (j / W) (l - j % W), bW (j / W) (j % W)])
        else (Op.const false, [])) := by
  have hidx : j * W + l < ppSize V W := by
    dsimp only [ppSize]
    have := Nat.mul_le_mul_right W (Nat.succ_le_of_lt hj)
    nlinarith
  have hget := hslice (j * W + l) (by dsimp only [matEntrySize]; omega)
  dsimp only [matEntryGateCode] at hget
  rwa [ite_eq_left hidx, Nat.mul_add_div_of_lt _ hl, Nat.mul_add_mod_of_lt hl] at hget

private theorem slice_matEntry_sum {n gBase zeroW V W idx : ℕ} {aW bW : ℕ → ℕ → ℕ}
    {gs : List (Op × List ℕ)}
    (hslice : ∀ idx < matEntrySize V W,
      gs[gBase + idx]? = some (matEntryGateCode zeroW (n + gBase) V W aW bW idx))
    (hidx : idx < sumBlockSize (V * W) W) :
    gs[gBase + ppSize V W + idx]? =
      some (sumBlockGateCode zeroW (n + (gBase + ppSize V W)) (V * W) W
        (fun j l => if j < V * W then n + gBase + j * W + l else zeroW) idx) := by
  have htot : ppSize V W + idx < matEntrySize V W := by dsimp only [matEntrySize]; omega
  have hget := hslice _ htot
  rw [show gBase + (ppSize V W + idx) = gBase + ppSize V W + idx by omega] at hget
  rw [hget]
  simp only [matEntryGateCode, show ¬ ppSize V W + idx < ppSize V W by omega, ↓reduceIte,
    Nat.add_sub_cancel_left, Nat.add_assoc]

private theorem slice_matMul_entry {n base V W u v idx : ℕ} {aMat bMat : ℕ → ℕ → ℕ → ℕ}
    {gs : List (Op × List ℕ)}
    (hslice : ∀ idx < matMulSize V W,
      gs[base + idx]? = some (matMulGateCode n base V W aMat bMat idx))
    (hu : u < V) (hv : v < V) (hidx : idx < matEntrySize V W) :
    gs[matEntryOffset V W base u v + idx]? =
      some (matEntryGateCode (zeroWire n) (n + matEntryOffset V W base u v) V W
        (fun k l => aMat u k l) (fun k l => bMat k v l) idx) := by
  have hpair : u * V + v < V * V := by nlinarith
  have htot : (u * V + v) * matEntrySize V W + idx < matMulSize V W := by
    dsimp only [matMulSize]
    have := Nat.mul_le_mul_right (matEntrySize V W) (Nat.succ_le_of_lt hpair)
    nlinarith
  have hget := hslice _ htot
  rw [show base + ((u * V + v) * matEntrySize V W + idx) =
      matEntryOffset V W base u v + idx by dsimp only [matEntryOffset]; omega] at hget
  rw [hget]
  congr 1
  dsimp only [matMulGateCode, matEntryOffset]
  rw [Nat.mul_add_div_of_lt _ hidx, Nat.mul_add_mod_of_lt hidx, Nat.mul_add_div_of_lt _ hv,
    Nat.mul_add_mod_of_lt hv, Nat.add_assoc]

/-! ### Modular depth bounds on circuit slices -/

private theorem depth_fa_le {n gBase a b c D : ℕ} {gs : List (Op × List ℕ)}
    (hwf : Program.IsCodeFrom signature n 0 gs)
    (hslice : ∀ k < 9, gs[gBase + k]? = some (faGate (n + gBase) a b c k))
    (ha : depthW n gs a ≤ D) (hb : depthW n gs b ≤ D) (hc : depthW n gs c ≤ D) :
    depthW n gs (n + gBase + 7) ≤ D + 6 ∧ depthW n gs (n + gBase + 8) ≤ D + 5 := by
  have h0 : depthW n gs (n + gBase) = max (depthW n gs a) (depthW n gs b) + 1 := by
    simpa only [Nat.add_zero] using depth_gate_or hwf (hslice 0 (by decide))
  have h1 : depthW n gs (n + gBase + 1) = max (depthW n gs a) (depthW n gs b) + 1 := by
    simpa only [Nat.add_assoc] using depth_gate_and hwf (hslice 1 (by decide))
  have h2 : depthW n gs (n + gBase + 2) = depthW n gs (n + gBase + 1) + 1 := by
    simpa only [Nat.add_assoc] using depth_gate_not hwf (hslice 2 (by decide))
  have h3 : depthW n gs (n + gBase + 3) =
      max (depthW n gs (n + gBase)) (depthW n gs (n + gBase + 2)) + 1 := by
    simpa only [Nat.add_assoc] using depth_gate_and hwf (hslice 3 (by decide))
  have h4 : depthW n gs (n + gBase + 4) =
      max (depthW n gs (n + gBase + 3)) (depthW n gs c) + 1 := by
    simpa only [Nat.add_assoc] using depth_gate_or hwf (hslice 4 (by decide))
  have h5 : depthW n gs (n + gBase + 5) =
      max (depthW n gs (n + gBase + 3)) (depthW n gs c) + 1 := by
    simpa only [Nat.add_assoc] using depth_gate_and hwf (hslice 5 (by decide))
  have h6 : depthW n gs (n + gBase + 6) = depthW n gs (n + gBase + 5) + 1 := by
    simpa only [Nat.add_assoc] using depth_gate_not hwf (hslice 6 (by decide))
  have h7 : depthW n gs (n + gBase + 7) =
      max (depthW n gs (n + gBase + 4)) (depthW n gs (n + gBase + 6)) + 1 := by
    simpa only [Nat.add_assoc] using depth_gate_and hwf (hslice 7 (by decide))
  have h8 : depthW n gs (n + gBase + 8) =
      max (depthW n gs (n + gBase + 1)) (depthW n gs (n + gBase + 5)) + 1 := by
    simpa only [Nat.add_assoc] using depth_gate_or hwf (hslice 8 (by decide))
  omega

private theorem depth_csa3_le {n gBase zeroW W D : ℕ} {aW bW cW : ℕ → ℕ}
    {gs : List (Op × List ℕ)} (hwf : Program.IsCodeFrom signature n 0 gs)
    (hslice : ∀ idx < csa3Size W, gs[gBase + idx]? = some (csa3GateCode (n + gBase) aW bW cW idx))
    (hz : depthW n gs zeroW ≤ D)
    (ha : ∀ l < W, depthW n gs (aW l) ≤ D) (hb : ∀ l < W, depthW n gs (bW l) ≤ D)
    (hc : ∀ l < W, depthW n gs (cW l) ≤ D) :
    (∀ l < W, depthW n gs (csa3SumWire (n + gBase) l) ≤ D + 6) ∧
      (∀ l < W, depthW n gs (csa3CarryWire zeroW (n + gBase) l) ≤ D + 6) := by
  have hfa : ∀ l < W, depthW n gs (n + (gBase + 9 * l) + 7) ≤ D + 6 ∧
      depthW n gs (n + (gBase + 9 * l) + 8) ≤ D + 5 := fun l hl =>
    depth_fa_le hwf (fun _ hk => slice_csa3_fa hslice hl hk) (ha l hl) (hb l hl) (hc l hl)
  refine ⟨fun l hl => ?_, fun l hl => ?_⟩
  · simpa only [csa3SumWire, Nat.add_assoc] using (hfa l hl).1
  · dsimp only [csa3CarryWire]
    split_ifs with hl0
    · omega
    · have h := (hfa (l - 1) (by omega)).2
      have : n + gBase + 9 * (l - 1) + 8 = n + (gBase + 9 * (l - 1)) + 8 := by omega
      rw [this]
      omega

private theorem depth_csa4_le {n gBase zeroW W D : ℕ} {aW bW cW dW : ℕ → ℕ}
    {gs : List (Op × List ℕ)} (hwf : Program.IsCodeFrom signature n 0 gs)
    (hslice : ∀ idx < csa4Size W,
      gs[gBase + idx]? = some (csa4GateCode zeroW (n + gBase) W aW bW cW dW idx))
    (hz : depthW n gs zeroW ≤ D)
    (ha : ∀ l < W, depthW n gs (aW l) ≤ D) (hb : ∀ l < W, depthW n gs (bW l) ≤ D)
    (hc : ∀ l < W, depthW n gs (cW l) ≤ D) (hd : ∀ l < W, depthW n gs (dW l) ≤ D) :
    (∀ l < W, depthW n gs (csa4SumWire (n + gBase) W l) ≤ D + 12) ∧
      (∀ l < W, depthW n gs (csa4CarryWire zeroW (n + gBase) W l) ≤ D + 12) := by
  have h1 := depth_csa3_le (gBase := gBase) (zeroW := zeroW) hwf
    (fun _ hidx => slice_csa4_fst hslice hidx) hz ha hb hc
  have h2 := depth_csa3_le (gBase := gBase + csa3Size W) (zeroW := zeroW) (D := D + 6) hwf
    (fun _ hidx => slice_csa4_snd hslice hidx) (by omega) h1.1 h1.2
    (fun l hl => (hd l hl).trans (by omega))
  simpa only [csa4SumWire, csa4CarryWire, Nat.add_assoc] using h2

private def heapIdx (N lvl q : ℕ) : ℕ :=
  2 * leafCount N - 2 ^ (Nat.size N - lvl + 1) + q

private theorem heapIdx_zero (N q : ℕ) : heapIdx N 0 q = q := by
  dsimp only [heapIdx, leafCount, roundCount]
  rw [Nat.sub_zero, pow_succ']
  omega

private theorem heapIdx_top {N : ℕ} (hN : 1 ≤ N) :
    heapIdx N (Nat.size N) 0 = leafCount N + (leafCount N - 2) := by
  have := two_le_leafCount hN
  dsimp only [heapIdx]
  rw [Nat.sub_self, Nat.zero_add, pow_one, Nat.add_zero]
  omega

private theorem heapIdx_succ_ge {N lvl q : ℕ} (hlvl : lvl + 1 ≤ Nat.size N) :
    leafCount N ≤ heapIdx N (lvl + 1) q := by
  have hle : 2 ^ (Nat.size N - (lvl + 1) + 1) ≤ leafCount N :=
    Nat.pow_le_pow_right two_pos (by dsimp only [leafCount, roundCount]; omega)
  dsimp only [heapIdx]
  omega

private theorem heapIdx_succ_sub_lt {N lvl q : ℕ} (hN : 1 ≤ N)
    (hlvl : lvl + 1 ≤ Nat.size N) (hq : q < 2 ^ (Nat.size N - (lvl + 1))) :
    heapIdx N (lvl + 1) q - leafCount N < leafCount N - 1 := by
  have h2 : 2 ^ (Nat.size N - (lvl + 1) + 1) = 2 * 2 ^ (Nat.size N - (lvl + 1)) := pow_succ' _ _
  have hle : 2 ^ (Nat.size N - (lvl + 1) + 1) ≤ leafCount N :=
    Nat.pow_le_pow_right two_pos (by dsimp only [leafCount, roundCount]; omega)
  have hpos : 1 ≤ 2 ^ (Nat.size N - (lvl + 1)) := Nat.one_le_two_pow
  have hP := two_le_leafCount hN
  dsimp only [heapIdx]
  omega

private theorem two_mul_heapIdx_sub {N lvl q : ℕ} (hlvl : lvl + 1 ≤ Nat.size N) :
    2 * (heapIdx N (lvl + 1) q - leafCount N) = heapIdx N lvl (2 * q) := by
  have hle : 2 ^ (Nat.size N - (lvl + 1) + 1) ≤ leafCount N :=
    Nat.pow_le_pow_right two_pos (by dsimp only [leafCount, roundCount]; omega)
  have he : Nat.size N - lvl + 1 = (Nat.size N - (lvl + 1) + 1) + 1 := by omega
  have hp : 2 ^ (Nat.size N - lvl + 1) = 2 * 2 ^ (Nat.size N - (lvl + 1) + 1) := by
    rw [he, pow_succ']
  dsimp only [heapIdx]
  omega

private theorem heapIdx_succ_children {N lvl q : ℕ} (hN : 1 ≤ N)
    (hlvl : lvl + 1 ≤ Nat.size N) (hq : q < 2 ^ (Nat.size N - (lvl + 1))) :
    ¬ heapIdx N (lvl + 1) q < leafCount N ∧
      heapIdx N (lvl + 1) q - leafCount N < leafCount N - 1 ∧
      2 * (heapIdx N (lvl + 1) q - leafCount N) = heapIdx N lvl (2 * q) ∧
      2 * (heapIdx N (lvl + 1) q - leafCount N) + 1 = heapIdx N lvl (2 * q + 1) ∧
      2 * q + 1 < 2 ^ (Nat.size N - lvl) := by
  have h2m := two_mul_heapIdx_sub (N := N) (lvl := lvl) (q := q) hlvl
  refine ⟨Nat.not_lt.mpr (heapIdx_succ_ge hlvl), heapIdx_succ_sub_lt hN hlvl hq, h2m, ?_, ?_⟩
  · rw [h2m]
    dsimp only [heapIdx]
    omega
  · rw [show Nat.size N - lvl = Nat.size N - (lvl + 1) + 1 by omega, pow_succ']
    omega

private theorem depth_csaTree_level_le {n gBase zeroW N W D : ℕ} {leafW : ℕ → ℕ → ℕ}
    {gs : List (Op × List ℕ)} (hN : 1 ≤ N)
    (hwf : Program.IsCodeFrom signature n 0 gs)
    (hslice : ∀ idx < csaTreeSize N W,
      gs[gBase + idx]? = some (csaTreeGateCode zeroW (n + gBase) N W leafW idx))
    (hz : depthW n gs zeroW ≤ D)
    (hleaf : ∀ j < leafCount N, ∀ l < W, depthW n gs (leafW j l) ≤ D) :
    ∀ lvl ≤ Nat.size N, ∀ q < 2 ^ (Nat.size N - lvl),
      (∀ l < W, depthW n gs (csaTreeChildSum (n + gBase) N W leafW (heapIdx N lvl q) l) ≤
          D + 12 * lvl) ∧
      (∀ l < W, depthW n gs (csaTreeChildCarry zeroW (n + gBase) N W (heapIdx N lvl q) l) ≤
          D + 12 * lvl) := by
  intro lvl hlvl
  induction lvl with
  | zero =>
    intro q hq
    have hqP : q < leafCount N := by simpa only [Nat.sub_zero, leafCount, roundCount] using hq
    rw [heapIdx_zero]
    simp only [csaTreeChildSum, csaTreeChildCarry, hqP, ↓reduceIte, mul_zero, Nat.add_zero]
    exact ⟨hleaf q hqP, fun _ _ => hz⟩
  | succ lvl ih =>
    intro q hq
    obtain ⟨hnotlt, hmlt, h2m, h2m1, hq2⟩ := heapIdx_succ_children hN hlvl hq
    set m := heapIdx N (lvl + 1) q - leafCount N
    obtain ⟨h1s, h1c⟩ := ih (Nat.le_of_succ_le hlvl) (2 * q) (by omega)
    obtain ⟨h2s, h2c⟩ := ih (Nat.le_of_succ_le hlvl) (2 * q + 1) hq2
    rw [← h2m] at h1s h1c
    rw [← h2m1] at h2s h2c
    have hstep := depth_csa4_le (gBase := gBase + m * csa4Size W) (zeroW := zeroW)
      (D := D + 12 * lvl) hwf (fun _ hoff => slice_csaTree_node hslice hmlt hoff)
      (by omega) h1s h1c h2s h2c
    simp only [csaTreeChildSum, csaTreeChildCarry, hnotlt, ↓reduceIte]
    simpa only [Nat.add_assoc, show D + 12 * lvl + 12 = D + 12 * (lvl + 1) by omega] using hstep

private theorem depth_csaTree_le {n gBase zeroW N W D : ℕ} {leafW : ℕ → ℕ → ℕ}
    {gs : List (Op × List ℕ)} (hN : 1 ≤ N)
    (hwf : Program.IsCodeFrom signature n 0 gs)
    (hslice : ∀ idx < csaTreeSize N W,
      gs[gBase + idx]? = some (csaTreeGateCode zeroW (n + gBase) N W leafW idx))
    (hz : depthW n gs zeroW ≤ D)
    (hleaf : ∀ j < leafCount N, ∀ l < W, depthW n gs (leafW j l) ≤ D) :
    (∀ l < W, depthW n gs (treeRootSumWire (n + gBase) N W l) ≤ D + 12 * Nat.size N) ∧
      (∀ l < W, depthW n gs (treeRootCarryWire zeroW (n + gBase) N W l) ≤ D + 12 * Nat.size N) := by
  have htop := depth_csaTree_level_le hN hwf hslice hz hleaf (Nat.size N) le_rfl 0
    (by simp only [Nat.sub_self, pow_zero, Nat.one_pos])
  have hP := two_le_leafCount hN
  rw [heapIdx_top hN] at htop
  have hnotlt : ¬ leafCount N + (leafCount N - 2) < leafCount N := by omega
  simp only [csaTreeChildSum, csaTreeChildCarry, hnotlt, ↓reduceIte,
    Nat.add_sub_cancel_left] at htop
  exact htop

private theorem cla_scan_wire_eq (n gBase W s l k : ℕ) :
    n + (gBase + (2 * W + s * (3 * W) + (3 * l + k))) =
      n + gBase + 2 * W + s * (3 * W) + 3 * l + k := by
  omega

private theorem slice_cla_scan_ge {n gBase zeroW W s l : ℕ} {aW bW : ℕ → ℕ}
    {gs : List (Op × List ℕ)}
    (hslice : ∀ idx < claSize W,
      gs[gBase + idx]? = some (claGateCode zeroW (n + gBase) W aW bW idx))
    (hs : s < Nat.size W) (hl : l < W) (hdist : 2 ^ s ≤ l) :
    gs[gBase + (2 * W + s * (3 * W) + (3 * l + 0))]? =
        some (Op.and, [claPWire (n + gBase) W s l, claGWire (n + gBase) W s (l - 2 ^ s)]) ∧
      gs[gBase + (2 * W + s * (3 * W) + (3 * l + 1))]? =
        some (Op.or, [claGWire (n + gBase) W s l, n + gBase + 2 * W + s * (3 * W) + 3 * l]) ∧
      gs[gBase + (2 * W + s * (3 * W) + (3 * l + 2))]? =
        some (Op.and, [claPWire (n + gBase) W s l, claPWire (n + gBase) W s (l - 2 ^ s)]) := by
  have h10 : (1 : ℕ) ≠ 0 := by decide
  have h20 : (2 : ℕ) ≠ 0 := by decide
  have h21 : (2 : ℕ) ≠ 1 := by decide
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hdist, ↓reduceIte] using slice_cla_scan hslice hs hl (by decide : 0 < 3)
  · simpa only [hdist, ↓reduceIte, h10] using slice_cla_scan hslice hs hl (by decide : 1 < 3)
  · simpa only [hdist, ↓reduceIte, h20, h21] using slice_cla_scan hslice hs hl (by decide : 2 < 3)

private theorem slice_cla_scan_lt {n gBase zeroW W s l : ℕ} {aW bW : ℕ → ℕ}
    {gs : List (Op × List ℕ)}
    (hslice : ∀ idx < claSize W,
      gs[gBase + idx]? = some (claGateCode zeroW (n + gBase) W aW bW idx))
    (hs : s < Nat.size W) (hl : l < W) (hdist : ¬ 2 ^ s ≤ l) :
    gs[gBase + (2 * W + s * (3 * W) + (3 * l + 1))]? =
        some (Op.or, [claGWire (n + gBase) W s l, claGWire (n + gBase) W s l]) ∧
      gs[gBase + (2 * W + s * (3 * W) + (3 * l + 2))]? =
        some (Op.or, [claPWire (n + gBase) W s l, claPWire (n + gBase) W s l]) := by
  have h10 : (1 : ℕ) ≠ 0 := by decide
  have h20 : (2 : ℕ) ≠ 0 := by decide
  have h21 : (2 : ℕ) ≠ 1 := by decide
  refine ⟨?_, ?_⟩
  · simpa only [hdist, ↓reduceIte, h10] using slice_cla_scan hslice hs hl (by decide : 1 < 3)
  · simpa only [hdist, ↓reduceIte, h20, h21] using slice_cla_scan hslice hs hl (by decide : 2 < 3)

private theorem depth_cla_gp_succ_le {n gBase zeroW W D s l : ℕ} {aW bW : ℕ → ℕ}
    {gs : List (Op × List ℕ)}
    (hwf : Program.IsCodeFrom signature n 0 gs)
    (hslice : ∀ idx < claSize W,
      gs[gBase + idx]? = some (claGateCode zeroW (n + gBase) W aW bW idx))
    (hs : s < Nat.size W) (hl : l < W)
    (hih : ∀ j < W, depthW n gs (claGWire (n + gBase) W s j) ≤ D + 1 + 2 * s ∧
      depthW n gs (claPWire (n + gBase) W s j) ≤ D + 1 + 2 * s) :
    depthW n gs (claGWire (n + gBase) W (s + 1) l) ≤ D + 1 + 2 * (s + 1) ∧
      depthW n gs (claPWire (n + gBase) W (s + 1) l) ≤ D + 1 + 2 * (s + 1) := by
  have hcur := hih l hl
  simp only [claGWire, claPWire, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel]
  by_cases hdist : 2 ^ s ≤ l
  · obtain ⟨hg0, hg1, hg2⟩ := slice_cla_scan_ge hslice hs hl hdist
    have hlo := hih (l - 2 ^ s) ((Nat.sub_le l _).trans_lt hl)
    have h0 := depth_gate_and hwf hg0
    have h1 := depth_gate_or hwf hg1
    have h2 := depth_gate_and hwf hg2
    rw [cla_scan_wire_eq, Nat.add_zero] at h0
    rw [cla_scan_wire_eq] at h1 h2
    omega
  · obtain ⟨hg1, hg2⟩ := slice_cla_scan_lt hslice hs hl hdist
    have h1 := depth_gate_or hwf hg1
    have h2 := depth_gate_or hwf hg2
    rw [cla_scan_wire_eq] at h1 h2
    omega

private theorem depth_cla_gp_le {n gBase zeroW W D : ℕ} {aW bW : ℕ → ℕ}
    {gs : List (Op × List ℕ)}
    (hwf : Program.IsCodeFrom signature n 0 gs)
    (hslice : ∀ idx < claSize W,
      gs[gBase + idx]? = some (claGateCode zeroW (n + gBase) W aW bW idx))
    (ha : ∀ l < W, depthW n gs (aW l) ≤ D) (hb : ∀ l < W, depthW n gs (bW l) ≤ D) :
    ∀ s ≤ Nat.size W, ∀ l < W,
      depthW n gs (claGWire (n + gBase) W s l) ≤ D + 1 + 2 * s ∧
      depthW n gs (claPWire (n + gBase) W s l) ≤ D + 1 + 2 * s := by
  intro s hs
  induction s with
  | zero =>
    intro l hl
    have hdg := depth_gate_and hwf (slice_cla_init_g hslice hl)
    have hdp := depth_gate_or hwf (slice_cla_init_p hslice hl)
    have h1 := ha l hl
    have h2 := hb l hl
    simp only [claGWire, claPWire, ↓reduceIte, mul_zero, Nat.add_zero]
    rw [show n + gBase + 2 * l + 1 = n + (gBase + (2 * l + 1)) by omega,
      show n + gBase + 2 * l = n + (gBase + 2 * l) by omega]
    omega
  | succ s ih =>
    intro l hl
    exact depth_cla_gp_succ_le hwf hslice hs hl (ih (Nat.le_of_succ_le hs))

private theorem depth_cla_le {n gBase zeroW W D : ℕ} {aW bW : ℕ → ℕ}
    {gs : List (Op × List ℕ)}
    (hwf : Program.IsCodeFrom signature n 0 gs)
    (hslice : ∀ idx < claSize W,
      gs[gBase + idx]? = some (claGateCode zeroW (n + gBase) W aW bW idx))
    (hz : depthW n gs zeroW ≤ D)
    (ha : ∀ l < W, depthW n gs (aW l) ≤ D) (hb : ∀ l < W, depthW n gs (bW l) ≤ D) :
    ∀ l < W, depthW n gs (n + gBase + 2 * W + Nat.size W * (3 * W) + 9 * l + 7) ≤
      D + 2 * Nat.size W + 7 := by
  have hgp := depth_cla_gp_le hwf hslice ha hb (Nat.size W) le_rfl
  have hsum := depth_csa3_le (gBase := gBase + (2 * W + Nat.size W * (3 * W))) (zeroW := zeroW)
    (D := D + 1 + 2 * Nat.size W) hwf (fun _ hidx => slice_cla_final hslice hidx) (by omega)
    (fun l hl => (ha l hl).trans (by omega)) (fun l hl => (hb l hl).trans (by omega))
    (fun l hl => by
      split_ifs with hl0
      · omega
      · exact (hgp (l - 1) (by omega)).1)
  intro l hl
  have h := hsum.1 l hl
  dsimp only [csa3SumWire] at h
  rw [show n + gBase + 2 * W + Nat.size W * (3 * W) + 9 * l + 7 =
      n + (gBase + (2 * W + Nat.size W * (3 * W))) + 9 * l + 7 by omega]
  omega

private theorem depth_sumBlock_le {n gBase zeroW N W D : ℕ} {leafW : ℕ → ℕ → ℕ}
    {gs : List (Op × List ℕ)} (hN : 1 ≤ N)
    (hwf : Program.IsCodeFrom signature n 0 gs)
    (hslice : ∀ idx < sumBlockSize N W,
      gs[gBase + idx]? = some (sumBlockGateCode zeroW (n + gBase) N W leafW idx))
    (hz : depthW n gs zeroW ≤ D)
    (hleaf : ∀ j < leafCount N, ∀ l < W, depthW n gs (leafW j l) ≤ D) :
    ∀ l < W, depthW n gs (sumOutWire (n + gBase) N W l) ≤
      D + 12 * Nat.size N + 2 * Nat.size W + 7 := by
  have htree := depth_csaTree_le (N := N) (W := W) (leafW := leafW) hN hwf
    (fun _ hidx => slice_sumBlock_tree hslice hidx) hz hleaf
  have hcla := depth_cla_le (gBase := gBase + csaTreeSize N W) (zeroW := zeroW) (W := W)
    (aW := treeRootSumWire (n + gBase) N W) (bW := treeRootCarryWire zeroW (n + gBase) N W)
    (D := D + 12 * Nat.size N) hwf (fun _ hidx => slice_sumBlock_cla hslice hidx)
    (by omega) htree.1 htree.2
  intro l hl
  have h := hcla l hl
  dsimp only [sumOutWire]
  rw [show n + gBase + csaTreeSize N W + 2 * W + Nat.size W * (3 * W) + 9 * l + 7 =
      n + (gBase + csaTreeSize N W) + 2 * W + Nat.size W * (3 * W) + 9 * l + 7 by omega]
  omega

private theorem depth_matEntry_le {n gBase zeroW V W D : ℕ} {aW bW : ℕ → ℕ → ℕ}
    {gs : List (Op × List ℕ)} (hV : 1 ≤ V) (hW : 1 ≤ W)
    (hwf : Program.IsCodeFrom signature n 0 gs)
    (hslice : ∀ idx < matEntrySize V W,
      gs[gBase + idx]? = some (matEntryGateCode zeroW (n + gBase) V W aW bW idx))
    (hz : depthW n gs zeroW ≤ D)
    (ha : ∀ k < V, ∀ l < W, depthW n gs (aW k l) ≤ D)
    (hb : ∀ k < V, ∀ l < W, depthW n gs (bW k l) ≤ D) :
    ∀ l < W, depthW n gs (sumOutWire (n + gBase + ppSize V W) (V * W) W l) ≤
      D + 12 * Nat.size (V * W) + 2 * Nat.size W + 8 := by
  have hpp : ∀ j < leafCount (V * W), ∀ l < W,
      depthW n gs (if j < V * W then n + gBase + j * W + l else zeroW) ≤ D + 1 := by
    intro j _ l hl
    split_ifs with hj
    · have hget := slice_matEntry_pp hslice hj hl
      have hk : j / W < V := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hj)
      have hs : j % W < W := Nat.mod_lt j hW
      rw [show n + gBase + j * W + l = n + (gBase + (j * W + l)) by omega]
      by_cases hsl : j % W ≤ l
      · rw [ite_eq_left hsl] at hget
        have hd := depth_gate_and hwf hget
        have h1 := ha (j / W) hk (l - j % W) (by omega)
        have h2 := hb (j / W) hk (j % W) hs
        omega
      · rw [ite_eq_right hsl] at hget
        have hd := depth_gate_const hwf hget
        omega
    · omega
  have hsum := depth_sumBlock_le (gBase := gBase + ppSize V W) (zeroW := zeroW)
    (N := V * W) (W := W) (D := D + 1)
    (leafW := fun j l => if j < V * W then n + gBase + j * W + l else zeroW)
    (Nat.mul_pos hV hW) hwf (fun _ hidx => slice_matEntry_sum hslice hidx) (by omega) hpp
  intro l hl
  have h := hsum l hl
  rw [show n + gBase + ppSize V W = n + (gBase + ppSize V W) by omega]
  omega

private theorem depth_matMul_le {n base V W D : ℕ} {aMat bMat : ℕ → ℕ → ℕ → ℕ}
    {gs : List (Op × List ℕ)} (hV : 1 ≤ V) (hW : 1 ≤ W)
    (hwf : Program.IsCodeFrom signature n 0 gs)
    (hslice : ∀ idx < matMulSize V W,
      gs[base + idx]? = some (matMulGateCode n base V W aMat bMat idx))
    (hz : depthW n gs (zeroWire n) ≤ D)
    (ha : ∀ u < V, ∀ v < V, ∀ l < W, depthW n gs (aMat u v l) ≤ D)
    (hb : ∀ u < V, ∀ v < V, ∀ l < W, depthW n gs (bMat u v l) ≤ D) :
    ∀ u < V, ∀ v < V, ∀ l < W,
      depthW n gs (matEntryOutWire n V W base u v l) ≤
        D + 12 * Nat.size (V * W) + 2 * Nat.size W + 8 := fun _ hu _ hv =>
  depth_matEntry_le (gBase := matEntryOffset V W base _ _) hV hW hwf
    (fun _ hidx => slice_matMul_entry hslice hu hv hidx) hz (ha _ hu)
    (fun k hk l hl => hb k hk _ hv l hl)

/-! ### Top-level gate-list slices -/

private theorem getElem?_gates {n V T i : ℕ} {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ}
    {acceptRow : ℕ → Bool} {start : ℕ} (hi : i < totalGates V T) :
    (gates n V T baseBitGate acceptRow start)[i]? =
      some (gateCode n V T baseBitGate acceptRow start i) := by
  simp only [gates, List.getElem?_map, List.getElem?_range hi, Option.map_some]

private theorem getElem?_gates_zero {n V T : ℕ} {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ}
    {acceptRow : ℕ → Bool} {start : ℕ} :
    (gates n V T baseBitGate acceptRow start)[0]? = some (Op.const false, []) := by
  rw [getElem?_gates (by dsimp only [totalGates]; omega)]
  rfl

private theorem getElem?_gates_one {n V T : ℕ} {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ}
    {acceptRow : ℕ → Bool} {start : ℕ} :
    (gates n V T baseBitGate acceptRow start)[1]? = some (Op.const true, []) := by
  rw [getElem?_gates (by dsimp only [totalGates, threshIdx, rowSumOffset, roundsOffset]; omega)]
  rfl

private theorem getElem?_gates_base {n V T u v b : ℕ} {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ}
    {acceptRow : ℕ → Bool} {start : ℕ} (hu : u < V) (hv : v < V) (hb : b < 2) :
    (gates n V T baseBitGate acceptRow start)[2 + (u * V + v) * 2 + b]? =
      some (baseBitGate u v b) := by
  have hlt : 2 + (u * V + v) * 2 + b < roundsOffset V := by
    dsimp only [roundsOffset]
    nlinarith
  rw [getElem?_gates (by dsimp only [totalGates, threshIdx, rowSumOffset]; omega)]
  congr 1
  dsimp only [gateCode]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hlt,
    show 2 + (u * V + v) * 2 + b - 2 = (u * V + v) * 2 + b by omega,
    Nat.mul_add_div_of_lt _ hb, Nat.mul_add_mod_of_lt hb, Nat.mul_add_div_of_lt _ hv,
    Nat.mul_add_mod_of_lt hv]

private theorem getElem?_gates_round {n V T s half idx : ℕ}
    {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ} {acceptRow : ℕ → Bool} {start : ℕ}
    (hs : s < Nat.size T) (hhalf : half < 2) (hidx : idx < matMulSize V (T + 1)) :
    (gates n V T baseBitGate acceptRow start)[matMulOffset V (T + 1) s half + idx]? =
      some (if half = 0 then
        matMulGateCode n (matMulOffset V (T + 1) s 0) V (T + 1)
          (qWire n V (T + 1) s)
          (fun u v l => if bitAt T s then pWire n V (T + 1) s u v l else idWire n u v l) idx
      else
        matMulGateCode n (matMulOffset V (T + 1) s 1) V (T + 1)
          (pWire n V (T + 1) s) (pWire n V (T + 1) s) idx) := by
  set W := T + 1
  set mm := matMulSize V W
  have hrem_lt : s * (2 * mm) + (half * mm + idx) < Nat.size T * (2 * mm) := by
    have h1 := Nat.mul_le_mul_right (2 * mm) (Nat.succ_le_of_lt hs)
    have h2 : half * mm + idx < 2 * mm := by
      have : half ≤ 1 := by omega
      nlinarith
    nlinarith
  have hpos : roundsOffset V ≤ matMulOffset V W s half + idx := by
    dsimp only [matMulOffset]
    omega
  have hlt : matMulOffset V W s half + idx < rowSumOffset V T := by
    dsimp only [matMulOffset, rowSumOffset]
    change roundsOffset V + s * (2 * mm) + half * mm + idx < roundsOffset V + Nat.size T * (2 * mm)
    omega
  rw [getElem?_gates (by dsimp only [totalGates, threshIdx]; omega)]
  congr 1
  dsimp only [gateCode]
  have hn0 : matMulOffset V W s half + idx ≠ 0 := by
    dsimp only [matMulOffset, roundsOffset]
    omega
  have hn1 : matMulOffset V W s half + idx ≠ 1 := by
    dsimp only [matMulOffset, roundsOffset]
    omega
  have hsub : matMulOffset V W s half + idx - roundsOffset V = s * (2 * mm) + (half * mm + idx) :=
    by dsimp only [matMulOffset, mm, W]; omega
  have hinR : half * mm + idx < 2 * mm := by
    have : half ≤ 1 := by omega
    nlinarith
  rw [ite_eq_right hn0, ite_eq_right hn1, ite_eq_right (Nat.not_lt.mpr hpos), ite_eq_left hlt,
    hsub, Nat.mul_add_div_of_lt _ hinR, Nat.mul_add_mod_of_lt hinR]
  have hcases : half = 0 ∨ half = 1 := by omega
  rcases hcases with rfl | rfl
  · simp only [zero_mul, Nat.zero_add, ↓reduceIte]
    exact ite_eq_left hidx
  · simp only [one_mul, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
    rw [ite_eq_right (show ¬ mm + idx < matMulSize V (T + 1) by dsimp only [mm, W]; omega)]
    congr 1
    dsimp only [mm, W]
    omega

private theorem getElem?_gates_rowSum {n V T idx : ℕ} {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ}
    {acceptRow : ℕ → Bool} {start : ℕ}
    (hidx : idx < sumBlockSize (V * (T + 1)) (T + 1)) :
    (gates n V T baseBitGate acceptRow start)[rowSumOffset V T + idx]? =
      some (sumBlockGateCode (zeroWire n) (n + rowSumOffset V T) (V * (T + 1)) (T + 1)
        (fun j l =>
          if j < V ∧ acceptRow j then qWire n V (T + 1) (Nat.size T) start j l else zeroWire n)
        idx) := by
  have hlt : rowSumOffset V T + idx < threshIdx V T := by dsimp only [threshIdx]; omega
  rw [getElem?_gates (by dsimp only [totalGates]; omega)]
  congr 1
  dsimp only [gateCode]
  have hn0 : rowSumOffset V T + idx ≠ 0 := by dsimp only [rowSumOffset, roundsOffset]; omega
  have hn1 : rowSumOffset V T + idx ≠ 1 := by dsimp only [rowSumOffset, roundsOffset]; omega
  have hn2 : ¬ rowSumOffset V T + idx < roundsOffset V := by dsimp only [rowSumOffset]; omega
  have hn3 : ¬ rowSumOffset V T + idx < rowSumOffset V T := by omega
  rw [ite_eq_right hn0, ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn3, ite_eq_left hlt,
    Nat.add_sub_cancel_left]

private theorem getElem?_gates_thresh {n V T : ℕ} {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ}
    {acceptRow : ℕ → Bool} {start : ℕ} :
    (gates n V T baseBitGate acceptRow start)[threshIdx V T]? =
      some (Op.or, [rowOutWire n V T (T - 1), rowOutWire n V T T]) := by
  rw [getElem?_gates (by dsimp only [totalGates]; omega)]
  congr 1
  dsimp only [gateCode]
  have hn0 : threshIdx V T ≠ 0 := by dsimp only [threshIdx, rowSumOffset, roundsOffset]; omega
  have hn1 : threshIdx V T ≠ 1 := by dsimp only [threshIdx, rowSumOffset, roundsOffset]; omega
  have hn2 : ¬ threshIdx V T < roundsOffset V := by dsimp only [threshIdx, rowSumOffset]; omega
  have hn3 : ¬ threshIdx V T < rowSumOffset V T := by dsimp only [threshIdx]; omega
  have hn4 : ¬ threshIdx V T < threshIdx V T := by omega
  rw [ite_eq_right hn0, ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn3, ite_eq_right hn4]

/-! ### Top-level quadratic-logarithmic depth bound -/

private theorem depth_baseWire_le {n V T : ℕ} {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ}
    {acceptRow : ℕ → Bool} {start : ℕ}
    (hstart : start < V) (hbase : BaseBitGateWf n V baseBitGate) :
    ∀ u < V, ∀ v < V, ∀ l < T + 1,
      depthW n (gates n V T baseBitGate acceptRow start) (baseWire n V u v l) ≤ 1 := by
  set gs := gates n V T baseBitGate acceptRow start
  have hwf : Program.IsCodeFrom signature n 0 gs := isCodeFrom_gates hstart hbase
  have hdz : depthW n gs (zeroWire n) = 1 := by
    simpa only [zeroWire, Nat.add_zero] using depth_gate_const hwf getElem?_gates_zero
  intro u hu v hv l _
  dsimp only [baseWire]
  split_ifs with hl2
  · have hget := getElem?_gates_base (n := n) (T := T) (baseBitGate := baseBitGate)
      (acceptRow := acceptRow) (start := start) hu hv hl2
    have h := getD_evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0)
      (by simpa only [List.length_replicate] using hwf) hget
    rw [List.length_replicate] at h
    rw [show n + 2 + (u * V + v) * 2 + l = n + (2 + (u * V + v) * 2 + l) by omega]
    change (evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0) gs).getD
      (n + (2 + (u * V + v) * 2 + l)) 0 ≤ 1
    rw [h]
    simp only [depthInterpretation, Fin.foldl_max_eq_max_sup, Nat.zero_max, Pi.one_apply]
    refine Nat.add_le_add_right (Finset.sup_le fun a _ => ?_) 1
    rcases ha : (baseBitGate u v l).2[a.val]? with _ | w
    · exact le_rfl
    · have hw : w < n := (hbase u hu v hv l hl2).2 w (List.mem_of_getElem? ha)
      dsimp only [Option.elim]
      rw [getD_evalCode_of_lt _ _ _ _ (by simpa only [List.length_replicate] using hw)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hw, ↓reduceIte,
        Option.getD_some, le_rfl]
  · omega

private theorem depth_zeroWire_gates {n V T : ℕ} {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ}
    {acceptRow : ℕ → Bool} {start : ℕ} (hstart : start < V)
    (hbase : BaseBitGateWf n V baseBitGate) :
    depthW n (gates n V T baseBitGate acceptRow start) (zeroWire n) = 1 := by
  simpa only [zeroWire, Nat.add_zero] using
    depth_gate_const (isCodeFrom_gates hstart hbase) getElem?_gates_zero

private theorem depth_rounds_le {n V T : ℕ} {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ}
    {acceptRow : ℕ → Bool} {start : ℕ}
    (hstart : start < V) (hbase : BaseBitGateWf n V baseBitGate) :
    let gs := gates n V T baseBitGate acceptRow start
    let W := T + 1
    let stepD := 12 * Nat.size (V * W) + 2 * Nat.size W + 8
    ∀ s ≤ Nat.size T,
      (∀ u < V, ∀ v < V, ∀ l < W, depthW n gs (qWire n V W s u v l) ≤ 1 + s * stepD) ∧
      (∀ u < V, ∀ v < V, ∀ l < W, depthW n gs (pWire n V W s u v l) ≤ 1 + s * stepD) := by
  intro gs W stepD
  have hwf : Program.IsCodeFrom signature n 0 gs := isCodeFrom_gates hstart hbase
  have hdz : depthW n gs (zeroWire n) = 1 := depth_zeroWire_gates hstart hbase
  have hdo : depthW n gs (oneWire n) = 1 := depth_gate_const hwf getElem?_gates_one
  have hdid : ∀ u v l, depthW n gs (idWire n u v l) ≤ 1 := fun u v l => by
    dsimp only [idWire]
    split_ifs <;> omega
  intro s hs
  induction s with
  | zero =>
    simp only [qWire, pWire, ↓reduceIte, zero_mul, Nat.add_zero]
    exact ⟨fun u _ v _ l _ => hdid u v l, depth_baseWire_le hstart hbase⟩
  | succ s ih =>
    have hs_lt : s < Nat.size T := hs
    obtain ⟨ihQ, ihP⟩ := ih hs_lt.le
    have hQ := depth_matMul_le (D := 1 + s * stepD) (by omega) (Nat.succ_pos T) hwf
      (fun _ hidx => by simpa only [↓reduceIte] using
        getElem?_gates_round (half := 0) hs_lt (by decide) hidx)
      (by omega) ihQ (fun u hu v hv l hl => by
        split_ifs
        · exact ihP u hu v hv l hl
        · exact (hdid u v l).trans (by omega))
    have hP := depth_matMul_le (D := 1 + s * stepD) (by omega) (Nat.succ_pos T) hwf
      (fun _ hidx => by simpa only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] using
        getElem?_gates_round (half := 1) hs_lt (by decide) hidx)
      (by omega) ihP ihP
    simp only [qWire, pWire, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    have hstep : 1 + s * stepD + 12 * Nat.size (V * W) + 2 * Nat.size W + 8 =
        1 + (s + 1) * stepD := by
      dsimp only [stepD]
      rw [Nat.add_mul, Nat.one_mul]
      omega
    exact ⟨fun u hu v hv l hl => (hQ u hu v hv l hl).trans_eq hstep,
      fun u hu v hv l hl => (hP u hu v hv l hl).trans_eq hstep⟩

/-- **Quadratic-logarithmic depth bound**: `matPowCircuit` has depth at most
`(Nat.size T + 1) * (12 * Nat.size (V * (T + 1)) + 2 * Nat.size (T + 1) + 8) + 2`. -/
theorem depth_matPowCircuit_le (n V T : ℕ) (baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ)
    (acceptRow : ℕ → Bool) (start : ℕ) (hstart : start < V)
    (hbase : BaseBitGateWf n V baseBitGate) :
    (matPowCircuit n V T baseBitGate acceptRow start hstart hbase).depth ≤
      (Nat.size T + 1) * (12 * Nat.size (V * (T + 1)) + 2 * Nat.size (T + 1) + 8) + 2 := by
  rw [← depthCode_code, code_matPowCircuit]
  set gs := gates n V T baseBitGate acceptRow start
  set W := T + 1
  set stepD := 12 * Nat.size (V * W) + 2 * Nat.size W + 8
  have hwf : Program.IsCodeFrom signature n 0 gs := isCodeFrom_gates hstart hbase
  have hdz : depthW n gs (zeroWire n) = 1 := depth_zeroWire_gates hstart hbase
  obtain ⟨hQfin, -⟩ := depth_rounds_le (acceptRow := acceptRow) hstart hbase (Nat.size T) le_rfl
  have hrow := depth_sumBlock_le (gBase := rowSumOffset V T) (D := 1 + Nat.size T * stepD)
    (Nat.mul_pos (by omega) (by omega : 1 ≤ W)) hwf (fun _ hidx => getElem?_gates_rowSum hidx)
    (by omega) (fun j _ l hl => by
      split_ifs with hj
      · exact hQfin start hstart j hj.1 l hl
      · omega)
  have hth := depth_gate_or hwf
    (getElem?_gates_thresh (n := n) (V := V) (T := T) (baseBitGate := baseBitGate)
      (acceptRow := acceptRow) (start := start))
  have h1 := hrow (T - 1) (by omega)
  have h2 := hrow T (by omega)
  simp only [depthCode, List.foldl_cons, List.foldl_nil, Nat.zero_max]
  change depthW n gs (n + threshIdx V T) ≤ _
  rw [hth]
  dsimp only [rowOutWire, stepD, W] at h1 h2 ⊢
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-! ### Modular evaluation correctness on circuit slices -/

private theorem eval_fa {n gBase a b c : ℕ} {x : BitString n} {gs : List (Op × List ℕ)}
    (hwf : Program.IsCodeFrom signature n 0 gs)
    (hslice : ∀ k < 9, gs[gBase + k]? = some (faGate (n + gBase) a b c k)) :
    evalW gs x (n + gBase + 7) = ((evalW gs x a ^^ evalW gs x b) ^^ evalW gs x c) ∧
      evalW gs x (n + gBase + 8) = majBit (evalW gs x a) (evalW gs x b) (evalW gs x c) := by
  have h0 : evalW gs x (n + gBase) = (evalW gs x a || evalW gs x b) := by
    simpa only [Nat.add_zero] using eval_gate_or hwf (hslice 0 (by decide))
  have h1 : evalW gs x (n + gBase + 1) = (evalW gs x a && evalW gs x b) := by
    simpa only [Nat.add_assoc] using eval_gate_and hwf (hslice 1 (by decide))
  have h2 : evalW gs x (n + gBase + 2) = !(evalW gs x (n + gBase + 1)) := by
    simpa only [Nat.add_assoc] using eval_gate_not hwf (hslice 2 (by decide))
  have h3 : evalW gs x (n + gBase + 3) =
      (evalW gs x (n + gBase) && evalW gs x (n + gBase + 2)) := by
    simpa only [Nat.add_assoc] using eval_gate_and hwf (hslice 3 (by decide))
  have h4 : evalW gs x (n + gBase + 4) = (evalW gs x (n + gBase + 3) || evalW gs x c) := by
    simpa only [Nat.add_assoc] using eval_gate_or hwf (hslice 4 (by decide))
  have h5 : evalW gs x (n + gBase + 5) = (evalW gs x (n + gBase + 3) && evalW gs x c) := by
    simpa only [Nat.add_assoc] using eval_gate_and hwf (hslice 5 (by decide))
  have h6 : evalW gs x (n + gBase + 6) = !(evalW gs x (n + gBase + 5)) := by
    simpa only [Nat.add_assoc] using eval_gate_not hwf (hslice 6 (by decide))
  have h7 : evalW gs x (n + gBase + 7) =
      (evalW gs x (n + gBase + 4) && evalW gs x (n + gBase + 6)) := by
    simpa only [Nat.add_assoc] using eval_gate_and hwf (hslice 7 (by decide))
  have h8 : evalW gs x (n + gBase + 8) =
      (evalW gs x (n + gBase + 1) || evalW gs x (n + gBase + 5)) := by
    simpa only [Nat.add_assoc] using eval_gate_or hwf (hslice 8 (by decide))
  rw [h7, h8, h6, h5, h4, h3, h2, h1, h0]
  dsimp only [majBit]
  cases evalW gs x a <;> cases evalW gs x b <;> cases evalW gs x c <;> exact ⟨rfl, rfl⟩

private theorem eval_csa3_bits {n gBase zeroW W : ℕ} {aW bW cW : ℕ → ℕ}
    {x : BitString n} {gs : List (Op × List ℕ)} (hwf : Program.IsCodeFrom signature n 0 gs)
    (hslice : ∀ idx < csa3Size W, gs[gBase + idx]? = some (csa3GateCode (n + gBase) aW bW cW idx))
    (hz : evalW gs x zeroW = false) :
    (∀ l < W, evalW gs x (csa3SumWire (n + gBase) l) =
      ((evalW gs x (aW l) ^^ evalW gs x (bW l)) ^^ evalW gs x (cW l))) ∧
    (∀ l < W, evalW gs x (csa3CarryWire zeroW (n + gBase) l) =
      if l = 0 then false
      else majBit (evalW gs x (aW (l - 1))) (evalW gs x (bW (l - 1)))
        (evalW gs x (cW (l - 1)))) := by
  have hfa : ∀ l < W,
      evalW gs x (n + (gBase + 9 * l) + 7) =
        ((evalW gs x (aW l) ^^ evalW gs x (bW l)) ^^ evalW gs x (cW l)) ∧
      evalW gs x (n + (gBase + 9 * l) + 8) =
        majBit (evalW gs x (aW l)) (evalW gs x (bW l)) (evalW gs x (cW l)) := fun l hl =>
    eval_fa hwf fun _ hk => slice_csa3_fa hslice hl hk
  refine ⟨fun l hl => ?_, fun l hl => ?_⟩
  · simpa only [csa3SumWire, Nat.add_assoc] using (hfa l hl).1
  · dsimp only [csa3CarryWire]
    split_ifs with hl0
    · exact hz
    · simpa only [Nat.add_assoc] using (hfa (l - 1) (by omega)).2

private theorem eval_csa3_mod {n gBase zeroW W : ℕ} {aW bW cW : ℕ → ℕ}
    {x : BitString n} {gs : List (Op × List ℕ)} (hwf : Program.IsCodeFrom signature n 0 gs)
    (hslice : ∀ idx < csa3Size W, gs[gBase + idx]? = some (csa3GateCode (n + gBase) aW bW cW idx))
    (hz : evalW gs x zeroW = false) :
    (wordVal (fun l => evalW gs x (csa3SumWire (n + gBase) l)) W +
      wordVal (fun l => evalW gs x (csa3CarryWire zeroW (n + gBase) l)) W) % 2 ^ W =
      (wordVal (fun l => evalW gs x (aW l)) W + wordVal (fun l => evalW gs x (bW l)) W +
        wordVal (fun l => evalW gs x (cW l)) W) % 2 ^ W := by
  obtain ⟨hs, hc⟩ := eval_csa3_bits hwf hslice hz
  rw [wordVal_congr hs, wordVal_congr hc]
  exact wordVal_csa3_mod _ _ _ W

private theorem eval_csa4_mod {n gBase zeroW W : ℕ} {aW bW cW dW : ℕ → ℕ}
    {x : BitString n} {gs : List (Op × List ℕ)} (hwf : Program.IsCodeFrom signature n 0 gs)
    (hslice : ∀ idx < csa4Size W,
      gs[gBase + idx]? = some (csa4GateCode zeroW (n + gBase) W aW bW cW dW idx))
    (hz : evalW gs x zeroW = false) :
    (wordVal (fun l => evalW gs x (csa4SumWire (n + gBase) W l)) W +
      wordVal (fun l => evalW gs x (csa4CarryWire zeroW (n + gBase) W l)) W) % 2 ^ W =
      (wordVal (fun l => evalW gs x (aW l)) W + wordVal (fun l => evalW gs x (bW l)) W +
        wordVal (fun l => evalW gs x (cW l)) W + wordVal (fun l => evalW gs x (dW l)) W) %
        2 ^ W := by
  have h1 := eval_csa3_mod (gBase := gBase) (zeroW := zeroW) (W := W)
    (aW := aW) (bW := bW) (cW := cW) (x := x) hwf (fun _ hidx => slice_csa4_fst hslice hidx) hz
  have h2 := eval_csa3_mod (gBase := gBase + csa3Size W) (zeroW := zeroW) (W := W)
    (aW := csa3SumWire (n + gBase)) (bW := csa3CarryWire zeroW (n + gBase)) (cW := dW) (x := x) hwf
    (fun _ hidx => slice_csa4_snd hslice hidx) hz
  simp only [csa4SumWire, csa4CarryWire]
  rw [show n + gBase + csa3Size W = n + (gBase + csa3Size W) by omega]
  rw [h2, Nat.add_mod, h1, ← Nat.add_mod]

private theorem eval_csaTree_level_mod {n gBase zeroW N W : ℕ} {leafW : ℕ → ℕ → ℕ}
    {x : BitString n} {gs : List (Op × List ℕ)} (hN : 1 ≤ N)
    (hwf : Program.IsCodeFrom signature n 0 gs)
    (hslice : ∀ idx < csaTreeSize N W,
      gs[gBase + idx]? = some (csaTreeGateCode zeroW (n + gBase) N W leafW idx))
    (hz : evalW gs x zeroW = false) :
    ∀ lvl ≤ Nat.size N, ∀ q < 2 ^ (Nat.size N - lvl),
      (wordVal (fun l => evalW gs x (csaTreeChildSum (n + gBase) N W leafW (heapIdx N lvl q) l)) W +
        wordVal (fun l =>
          evalW gs x (csaTreeChildCarry zeroW (n + gBase) N W (heapIdx N lvl q) l)) W) % 2 ^ W =
      (∑ t ∈ Finset.range (2 ^ lvl),
        wordVal (fun l => evalW gs x (leafW (q * 2 ^ lvl + t) l)) W) % 2 ^ W := by
  intro lvl hlvl
  induction lvl with
  | zero =>
    intro q hq
    have hqP : q < leafCount N := by simpa only [Nat.sub_zero, leafCount, roundCount] using hq
    rw [heapIdx_zero]
    simp only [csaTreeChildSum, csaTreeChildCarry, hqP, ↓reduceIte, pow_zero, mul_one,
      Finset.range_one, Finset.sum_singleton, Nat.add_zero]
    rw [wordVal_congr (fun _ _ => hz), wordVal_false, Nat.add_zero]
  | succ lvl ih =>
    intro q hq
    obtain ⟨hnotlt, hmlt, h2m, h2m1, hq2⟩ := heapIdx_succ_children hN hlvl hq
    set m := heapIdx N (lvl + 1) q - leafCount N
    have h1 := ih (Nat.le_of_succ_le hlvl) (2 * q) (by omega)
    have h2 := ih (Nat.le_of_succ_le hlvl) (2 * q + 1) hq2
    rw [← h2m] at h1
    rw [← h2m1] at h2
    have hstep := eval_csa4_mod (gBase := gBase + m * csa4Size W) (zeroW := zeroW) (x := x) hwf
      (fun _ hoff => slice_csaTree_node hslice hmlt hoff) hz
    simp only [csaTreeChildSum, csaTreeChildCarry, hnotlt, ↓reduceIte]
    rw [show n + gBase + m * csa4Size W = n + (gBase + m * csa4Size W) by omega, hstep]
    have hassoc : ∀ a b c d : ℕ, (a + b + c + d) % 2 ^ W =
        ((a + b) % 2 ^ W + (c + d) % 2 ^ W) % 2 ^ W := fun a b c d => by
      rw [Nat.add_assoc (a + b) c d, Nat.add_mod (a + b) (c + d)]
    rw [hassoc, h1, h2, ← Nat.add_mod, pow_succ, Nat.mul_two, Finset.sum_range_add]
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun t _ => by
        rw [show q * (2 ^ lvl + 2 ^ lvl) + t = 2 * q * 2 ^ lvl + t by ring]
    · refine Finset.sum_congr rfl fun t _ => by
        rw [show q * (2 ^ lvl + 2 ^ lvl) + (2 ^ lvl + t) = (2 * q + 1) * 2 ^ lvl + t by ring]

private theorem eval_csaTree_mod {n gBase zeroW N W : ℕ} {leafW : ℕ → ℕ → ℕ}
    {x : BitString n} {gs : List (Op × List ℕ)} (hN : 1 ≤ N)
    (hwf : Program.IsCodeFrom signature n 0 gs)
    (hslice : ∀ idx < csaTreeSize N W,
      gs[gBase + idx]? = some (csaTreeGateCode zeroW (n + gBase) N W leafW idx))
    (hz : evalW gs x zeroW = false) :
    (wordVal (fun l => evalW gs x (treeRootSumWire (n + gBase) N W l)) W +
      wordVal (fun l => evalW gs x (treeRootCarryWire zeroW (n + gBase) N W l)) W) % 2 ^ W =
      (∑ j ∈ Finset.range (leafCount N), wordVal (fun l => evalW gs x (leafW j l)) W) % 2 ^ W := by
  have htop := eval_csaTree_level_mod hN hwf hslice hz (Nat.size N) le_rfl 0
    (by simp only [Nat.sub_self, pow_zero, Nat.one_pos])
  rw [heapIdx_top hN] at htop
  have hnotlt : ¬ leafCount N + (leafCount N - 2) < leafCount N := by
    have := two_le_leafCount hN
    omega
  simp only [csaTreeChildSum, csaTreeChildCarry, hnotlt, ↓reduceIte, Nat.add_sub_cancel_left,
    zero_mul, Nat.zero_add] at htop
  exact htop

private theorem eval_cla_gp_succ {n gBase zeroW W s l : ℕ} {aW bW : ℕ → ℕ}
    {x : BitString n} {gs : List (Op × List ℕ)}
    (hwf : Program.IsCodeFrom signature n 0 gs)
    (hslice : ∀ idx < claSize W,
      gs[gBase + idx]? = some (claGateCode zeroW (n + gBase) W aW bW idx))
    (hs : s < Nat.size W) (hl : l < W) :
    let revRow (i : ℕ) : Bool × Bool :=
      if i < W then
        (evalW gs x (aW (W - 1 - i)) && evalW gs x (bW (W - 1 - i)),
          evalW gs x (aW (W - 1 - i)) || evalW gs x (bW (W - 1 - i)))
      else (false, true)
    (∀ j < W,
      (evalW gs x (claGWire (n + gBase) W s j), evalW gs x (claPWire (n + gBase) W s j)) =
        gpRange revRow (W - 1 - j) (2 ^ s)) →
    (evalW gs x (claGWire (n + gBase) W (s + 1) l),
      evalW gs x (claPWire (n + gBase) W (s + 1) l)) =
      gpRange revRow (W - 1 - l) (2 ^ (s + 1)) := by
  intro revRow hih
  have hcur := hih l hl
  simp only [claGWire, claPWire, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel]
  rw [pow_succ, Nat.mul_two, gpRange_add]
  by_cases hdist : 2 ^ s ≤ l
  · obtain ⟨hg0, hg1, hg2⟩ := slice_cla_scan_ge hslice hs hl hdist
    have hlo := hih (l - 2 ^ s) ((Nat.sub_le l _).trans_lt hl)
    have h0 := eval_gate_and (x := x) hwf hg0
    have h1 := eval_gate_or (x := x) hwf hg1
    have h2 := eval_gate_and (x := x) hwf hg2
    rw [cla_scan_wire_eq, Nat.add_zero] at h0
    rw [cla_scan_wire_eq] at h1 h2
    have hsub_eq : W - 1 - l + 2 ^ s = W - 1 - (l - 2 ^ s) := by
      generalize 2 ^ s = d at hdist ⊢
      omega
    rw [h1, h0, h2, hsub_eq, ← hcur, ← hlo]
    rfl
  · obtain ⟨hg1, hg2⟩ := slice_cla_scan_lt hslice hs hl hdist
    have h1 := eval_gate_or (x := x) hwf hg1
    have h2 := eval_gate_or (x := x) hwf hg2
    rw [cla_scan_wire_eq] at h1 h2
    have htail : gpRange revRow (W - 1 - l + 2 ^ s) (2 ^ s) = (false, true) := by
      refine gpRange_eq_unit revRow (fun i hi => ?_) _
      have hge : ¬ i < W := by set d := 2 ^ s; omega
      simp only [revRow, hge, ↓reduceIte]
    rw [h1, h2, Bool.or_self, Bool.or_self, hcur, htail, gpCombine_unit_right]

private theorem eval_cla_gp {n gBase zeroW W : ℕ} {aW bW : ℕ → ℕ}
    {x : BitString n} {gs : List (Op × List ℕ)}
    (hwf : Program.IsCodeFrom signature n 0 gs)
    (hslice : ∀ idx < claSize W,
      gs[gBase + idx]? = some (claGateCode zeroW (n + gBase) W aW bW idx)) :
    let revRow (i : ℕ) : Bool × Bool :=
      if i < W then
        (evalW gs x (aW (W - 1 - i)) && evalW gs x (bW (W - 1 - i)),
          evalW gs x (aW (W - 1 - i)) || evalW gs x (bW (W - 1 - i)))
      else (false, true)
    ∀ s ≤ Nat.size W, ∀ l < W,
      (evalW gs x (claGWire (n + gBase) W s l), evalW gs x (claPWire (n + gBase) W s l)) =
        gpRange revRow (W - 1 - l) (2 ^ s) := by
  intro revRow s hs
  induction s with
  | zero =>
    intro l hl
    have heg := eval_gate_and (x := x) hwf (slice_cla_init_g hslice hl)
    have hep := eval_gate_or (x := x) hwf (slice_cla_init_p hslice hl)
    simp only [claGWire, claPWire, ↓reduceIte, pow_zero, gpRange, gpCombine_unit_right, revRow,
      show W - 1 - l < W by omega, show W - 1 - (W - 1 - l) = l by omega]
    rw [show n + gBase + 2 * l + 1 = n + (gBase + (2 * l + 1)) by omega,
      show n + gBase + 2 * l = n + (gBase + 2 * l) by omega, heg, hep]
  | succ s ih =>
    intro l hl
    exact eval_cla_gp_succ hwf hslice hs hl (ih (Nat.le_of_succ_le hs))

private theorem eval_cla_carry {n gBase zeroW W : ℕ} {aW bW : ℕ → ℕ}
    {x : BitString n} {gs : List (Op × List ℕ)}
    (hwf : Program.IsCodeFrom signature n 0 gs)
    (hslice : ∀ idx < claSize W,
      gs[gBase + idx]? = some (claGateCode zeroW (n + gBase) W aW bW idx))
    (hz : evalW gs x zeroW = false) :
    ∀ l < W,
      evalW gs x (if l = 0 then zeroW else claGWire (n + gBase) W (Nat.size W) (l - 1)) =
        addCarry (fun j => evalW gs x (aW j)) (fun j => evalW gs x (bW j)) l := by
  have hgp := eval_cla_gp (x := x) hwf hslice (Nat.size W) le_rfl
  intro l hl
  cases l with
  | zero => exact hz
  | succ l =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have h := congrArg Prod.fst (hgp l (by omega))
    have hlt : W < 2 ^ Nat.size W := Nat.lt_size_self W
    have hsplit : 2 ^ Nat.size W = (l + 1) + (2 ^ Nat.size W - (l + 1)) := by omega
    have htail : gpRange (fun i =>
        if i < W then
          (evalW gs x (aW (W - 1 - i)) && evalW gs x (bW (W - 1 - i)),
            evalW gs x (aW (W - 1 - i)) || evalW gs x (bW (W - 1 - i)))
        else (false, true)) (W - 1 - l + (l + 1)) (2 ^ Nat.size W - (l + 1)) = (false, true) := by
      refine gpRange_eq_unit _ (fun i hi => ?_) _
      have hge : ¬ i < W := by omega
      simp only [hge, ↓reduceIte]
    rw [hsplit, gpRange_add, htail, gpCombine_unit_right] at h
    exact h.trans (gpRange_fst_eq_addCarry (fun j => evalW gs x (aW j))
      (fun j => evalW gs x (bW j)) W l (by omega))

private theorem eval_cla {n gBase zeroW W : ℕ} {aW bW : ℕ → ℕ}
    {x : BitString n} {gs : List (Op × List ℕ)}
    (hwf : Program.IsCodeFrom signature n 0 gs)
    (hslice : ∀ idx < claSize W,
      gs[gBase + idx]? = some (claGateCode zeroW (n + gBase) W aW bW idx))
    (hz : evalW gs x zeroW = false) :
    wordVal (fun l => evalW gs x (n + gBase + 2 * W + Nat.size W * (3 * W) + 9 * l + 7)) W =
      (wordVal (fun l => evalW gs x (aW l)) W + wordVal (fun l => evalW gs x (bW l)) W) %
        2 ^ W := by
  have hcarry := eval_cla_carry hwf hslice hz
  have hsum := (eval_csa3_bits (gBase := gBase + (2 * W + Nat.size W * (3 * W)))
    (zeroW := zeroW) (W := W) (x := x) hwf (fun _ hidx => slice_cla_final hslice hidx) hz).1
  refine (wordVal_congr fun l hl => ?_).trans (wordVal_addCarry _ _ W)
  have h := hsum l hl
  dsimp only [csa3SumWire] at h
  rw [show n + gBase + 2 * W + Nat.size W * (3 * W) + 9 * l + 7 =
      n + (gBase + (2 * W + Nat.size W * (3 * W))) + 9 * l + 7 by omega, h, hcarry l hl]

private theorem eval_sumBlock {n gBase zeroW N W : ℕ} {leafW : ℕ → ℕ → ℕ}
    {x : BitString n} {gs : List (Op × List ℕ)} (hN : 1 ≤ N)
    (hwf : Program.IsCodeFrom signature n 0 gs)
    (hslice : ∀ idx < sumBlockSize N W,
      gs[gBase + idx]? = some (sumBlockGateCode zeroW (n + gBase) N W leafW idx))
    (hz : evalW gs x zeroW = false) :
    wordVal (fun l => evalW gs x (sumOutWire (n + gBase) N W l)) W =
      (∑ j ∈ Finset.range (leafCount N), wordVal (fun l => evalW gs x (leafW j l)) W) % 2 ^ W := by
  have htree := eval_csaTree_mod (N := N) (W := W) (leafW := leafW) (x := x) hN hwf
    (fun _ hidx => slice_sumBlock_tree hslice hidx) hz
  have hcla := eval_cla (gBase := gBase + csaTreeSize N W) (W := W)
    (aW := treeRootSumWire (n + gBase) N W) (bW := treeRootCarryWire zeroW (n + gBase) N W)
    (x := x) hwf (fun _ hidx => slice_sumBlock_cla hslice hidx) hz
  have heq : (fun l => evalW gs x (sumOutWire (n + gBase) N W l)) =
      fun l => evalW gs x
        (n + (gBase + csaTreeSize N W) + 2 * W + Nat.size W * (3 * W) + 9 * l + 7) := by
    funext l
    dsimp only [sumOutWire]
    congr 1
    omega
  rw [heq, hcla, htree]

private theorem eval_matEntry_pp {n gBase zeroW V W k s : ℕ} {aW bW : ℕ → ℕ → ℕ}
    {x : BitString n} {gs : List (Op × List ℕ)}
    (hwf : Program.IsCodeFrom signature n 0 gs)
    (hslice : ∀ idx < matEntrySize V W,
      gs[gBase + idx]? = some (matEntryGateCode zeroW (n + gBase) V W aW bW idx))
    (hk : k < V) (hs : s < W) :
    wordVal (fun l => evalW gs x
      (if k * W + s < V * W then n + gBase + (k * W + s) * W + l else zeroW)) W =
    wordVal (fun l => if s ≤ l then evalW gs x (aW k (l - s)) && evalW gs x (bW k s)
      else false) W := by
  have hkw : k * W + s < V * W := by nlinarith
  refine wordVal_congr fun l hl => ?_
  rw [ite_eq_left hkw]
  have hget := slice_matEntry_pp hslice hkw hl
  rw [Nat.mul_add_div_of_lt _ hs, Nat.mul_add_mod_of_lt hs] at hget
  rw [show n + gBase + (k * W + s) * W + l = n + (gBase + ((k * W + s) * W + l)) by omega]
  by_cases hsl : s ≤ l
  · rw [ite_eq_left hsl] at hget ⊢
    exact eval_gate_and hwf hget
  · rw [ite_eq_right hsl] at hget ⊢
    exact eval_gate_const hwf hget

private theorem eval_matEntry {n gBase zeroW V W : ℕ} {aW bW : ℕ → ℕ → ℕ}
    {x : BitString n} {gs : List (Op × List ℕ)} (hV : 1 ≤ V) (hW : 1 ≤ W)
    (hwf : Program.IsCodeFrom signature n 0 gs)
    (hslice : ∀ idx < matEntrySize V W,
      gs[gBase + idx]? = some (matEntryGateCode zeroW (n + gBase) V W aW bW idx))
    (hz : evalW gs x zeroW = false) :
    wordVal (fun l => evalW gs x (sumOutWire (n + gBase + ppSize V W) (V * W) W l)) W =
      (∑ k ∈ Finset.range V,
        wordVal (fun l => evalW gs x (aW k l)) W * wordVal (fun l => evalW gs x (bW k l)) W) %
        2 ^ W := by
  have hsum := eval_sumBlock (gBase := gBase + ppSize V W) (N := V * W) (W := W)
    (leafW := fun j l => if j < V * W then n + gBase + j * W + l else zeroW) (x := x)
    (Nat.mul_pos hV hW) hwf (fun _ hidx => slice_matEntry_sum hslice hidx) hz
  rw [show n + gBase + ppSize V W = n + (gBase + ppSize V W) by omega, hsum]
  have hltP : V * W < leafCount (V * W) := Nat.lt_size_self (V * W)
  rw [show leafCount (V * W) = V * W + (leafCount (V * W) - V * W) by omega, Finset.sum_range_add]
  have htail : ∑ j ∈ Finset.range (leafCount (V * W) - V * W),
      wordVal (fun l => evalW gs x
        (if V * W + j < V * W then n + gBase + (V * W + j) * W + l else zeroW)) W = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [show ¬ V * W + j < V * W by omega, ↓reduceIte]
    exact (wordVal_congr fun _ _ => hz).trans (wordVal_false W)
  rw [htail, Nat.add_zero]
  have hreindex : ∀ M ≤ V, ∑ p ∈ Finset.range (M * W),
      wordVal (fun l => evalW gs x
        (if p < V * W then n + gBase + p * W + l else zeroW)) W =
      ∑ k ∈ Finset.range M, ∑ s ∈ Finset.range W,
        wordVal (fun l => if s ≤ l then evalW gs x (aW k (l - s)) && evalW gs x (bW k s)
          else false) W := by
    intro M hM
    induction M with
    | zero => simp only [zero_mul, Finset.range_zero, Finset.sum_empty]
    | succ M ih =>
      rw [Nat.add_mul, Nat.one_mul, Finset.sum_range_add, Finset.sum_range_succ, ih (by omega)]
      congr 1
      exact Finset.sum_congr rfl fun s hs =>
        eval_matEntry_pp hwf hslice (by omega) (Finset.mem_range.mp hs)
  rw [hreindex V le_rfl]
  calc (∑ k ∈ Finset.range V, ∑ s ∈ Finset.range W,
          wordVal (fun l => if s ≤ l then evalW gs x (aW k (l - s)) && evalW gs x (bW k s)
            else false) W) % 2 ^ W
      = (∑ k ∈ Finset.range V, (∑ s ∈ Finset.range W,
          wordVal (fun l => if s ≤ l then evalW gs x (aW k (l - s)) && evalW gs x (bW k s)
            else false) W) % 2 ^ W) % 2 ^ W := Finset.sum_nat_mod ..
    _ = (∑ k ∈ Finset.range V,
          (wordVal (fun l => evalW gs x (aW k l)) W *
            wordVal (fun l => evalW gs x (bW k l)) W) % 2 ^ W) % 2 ^ W :=
        congrArg (· % 2 ^ W) (Finset.sum_congr rfl fun k _ =>
          sum_wordVal_shift_mod (fun l => evalW gs x (aW k l))
            (fun l => evalW gs x (bW k l)) W)
    _ = (∑ k ∈ Finset.range V,
          wordVal (fun l => evalW gs x (aW k l)) W *
            wordVal (fun l => evalW gs x (bW k l)) W) % 2 ^ W := (Finset.sum_nat_mod ..).symm

private theorem eval_matMul {n base V W : ℕ} {aMat bMat : ℕ → ℕ → ℕ → ℕ}
    {x : BitString n} {gs : List (Op × List ℕ)} (hV : 1 ≤ V) (hW : 1 ≤ W)
    (hwf : Program.IsCodeFrom signature n 0 gs)
    (hslice : ∀ idx < matMulSize V W,
      gs[base + idx]? = some (matMulGateCode n base V W aMat bMat idx))
    (hz : evalW gs x (zeroWire n) = false) (u v : Fin V) :
    wordVal (fun l => evalW gs x (matEntryOutWire n V W base u.val v.val l)) W =
      (∑ k : Fin V,
        wordVal (fun l => evalW gs x (aMat u.val k.val l)) W *
          wordVal (fun l => evalW gs x (bMat k.val v.val l)) W) % 2 ^ W := by
  have he := eval_matEntry (gBase := matEntryOffset V W base u.val v.val) (x := x) hV hW hwf
    (fun _ hidx => slice_matMul_entry hslice u.isLt v.isLt hidx) hz
  dsimp only [matEntryOutWire]
  rw [he, ← Fin.sum_univ_eq_sum_range]

/-! ### Top-level matrix-powering evaluation semantics -/

private theorem row_sum_pow_le {V : ℕ} {A : Matrix (Fin V) (Fin V) ℕ}
    (hrow : ∀ u : Fin V, ∑ v : Fin V, A u v ≤ 2) (t : ℕ) (u : Fin V) :
    ∑ v : Fin V, (A ^ t) u v ≤ 2 ^ t := by
  induction t generalizing u with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, le_rfl]
  | succ t ih =>
    rw [pow_succ, pow_succ]
    calc ∑ v : Fin V, ((A ^ t) * A) u v
        = ∑ v : Fin V, ∑ k : Fin V, (A ^ t) u k * A k v := rfl
      _ = ∑ k : Fin V, ∑ v : Fin V, (A ^ t) u k * A k v := Finset.sum_comm
      _ = ∑ k : Fin V, (A ^ t) u k * ∑ v : Fin V, A k v :=
          Finset.sum_congr rfl fun k _ => (Finset.mul_sum ..).symm
      _ ≤ ∑ k : Fin V, (A ^ t) u k * 2 :=
          Finset.sum_le_sum fun k _ => Nat.mul_le_mul_left _ (hrow k)
      _ = (∑ k : Fin V, (A ^ t) u k) * 2 := (Finset.sum_mul ..).symm
      _ ≤ 2 ^ t * 2 := Nat.mul_le_mul_right 2 (ih u)

private theorem entry_pow_lt_two_pow_succ {V T t : ℕ} {A : Matrix (Fin V) (Fin V) ℕ}
    (hrow : ∀ u : Fin V, ∑ v : Fin V, A u v ≤ 2) (ht : t ≤ T) (u v : Fin V) :
    (A ^ t) u v < 2 ^ (T + 1) := by
  have h1 : (A ^ t) u v ≤ ∑ z : Fin V, (A ^ t) u z :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  have h2 : ∑ z : Fin V, (A ^ t) u z ≤ 2 ^ t := row_sum_pow_le hrow t u
  have h3 : 2 ^ t ≤ 2 ^ T := Nat.pow_le_pow_right two_pos ht
  have h4 : 2 ^ T < 2 ^ (T + 1) := Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self T)
  omega

private theorem mod_two_pow_succ_eq {T s : ℕ} (hs : s < Nat.size T) :
    T % 2 ^ (s + 1) = T % 2 ^ s + if bitAt T s then 2 ^ s else 0 := by
  have hmin : min s (Nat.size T) = s := Nat.min_eq_left hs.le
  have hdiv : T = 2 ^ s * (T / 2 ^ s) + T % 2 ^ s := (Nat.div_add_mod T (2 ^ s)).symm
  have hdiv2 : T / 2 ^ s = 2 * (T / 2 ^ s / 2) + (T / 2 ^ s) % 2 :=
    (Nat.div_add_mod (T / 2 ^ s) 2).symm
  have hrem_lt : T % 2 ^ s < 2 ^ s := Nat.mod_lt T (Nat.two_pow_pos s)
  have hbit_lt : (T / 2 ^ s) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hcomb : T = 2 ^ (s + 1) * (T / 2 ^ s / 2) + ((T / 2 ^ s) % 2 * 2 ^ s + T % 2 ^ s) := by
    rw [pow_succ']
    calc T = 2 ^ s * (2 * (T / 2 ^ s / 2) + (T / 2 ^ s) % 2) + T % 2 ^ s := by
          conv_lhs => rw [hdiv, hdiv2]
      _ = 2 * 2 ^ s * (T / 2 ^ s / 2) + ((T / 2 ^ s) % 2 * 2 ^ s + T % 2 ^ s) := by ring
  have hlt_pow : (T / 2 ^ s) % 2 * 2 ^ s + T % 2 ^ s < 2 ^ (s + 1) := by
    have hm1 : (T / 2 ^ s) % 2 * 2 ^ s ≤ 1 * 2 ^ s := Nat.mul_le_mul_right _ (by omega)
    rw [pow_succ']
    omega
  have hmod : T % 2 ^ (s + 1) = (T / 2 ^ s) % 2 * 2 ^ s + T % 2 ^ s := by
    conv_lhs => rw [hcomb]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_pow]
  rw [hmod]
  simp only [bitAt, hmin]
  have hcases : (T / 2 ^ s) % 2 = 0 ∨ (T / 2 ^ s) % 2 = 1 := by omega
  rcases hcases with h0 | h1
  · simp only [h0, zero_mul, Nat.zero_add, zero_ne_one, decide_false, Bool.false_eq_true,
      ↓reduceIte, Nat.add_zero]
  · simp only [h1, one_mul, ↓reduceIte, decide_true]
    omega

private theorem two_pow_pred_size_le {T : ℕ} (hT : 1 ≤ T) : 2 ^ (Nat.size T - 1) ≤ T := by
  by_contra hlt
  push Not at hlt
  have hsz : Nat.size T ≤ Nat.size T - 1 := Nat.size_le.mpr hlt
  have hpos : 1 ≤ Nat.size T := Nat.size_pos.mpr hT
  omega

private theorem eval_idWire_wordVal {n V W : ℕ} {x : BitString n} {gs : List (Op × List ℕ)}
    (hW : 1 ≤ W) (hz : evalW gs x (zeroWire n) = false) (ho : evalW gs x (oneWire n) = true)
    (u v : Fin V) :
    wordVal (fun l => evalW gs x (idWire n u.val v.val l)) W =
      (1 : Matrix (Fin V) (Fin V) ℕ) u v := by
  by_cases huv : u = v
  · subst huv
    have hcongr : ∀ l < W, evalW gs x (idWire n u.val u.val l) = decide (l = 0) := by
      intro l _
      dsimp only [idWire]
      by_cases hl0 : l = 0
      · simp only [hl0, and_self, ↓reduceIte, decide_true, ho]
      · simp only [hl0, and_false, ↓reduceIte, decide_false, hz]
    rw [wordVal_congr hcongr, wordVal_one_at_zero hW, Matrix.one_apply_eq]
  · have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
    have hcongr : ∀ l < W, evalW gs x (idWire n u.val v.val l) = false := fun _ _ => by
      simp only [idWire, hne, false_and, ↓reduceIte, hz]
    rw [wordVal_congr hcongr, wordVal_false, Matrix.one_apply_ne huv]

private theorem eval_baseWire_wordVal {n V T : ℕ} {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ}
    {acceptRow : ℕ → Bool} {start : ℕ} (hT : 1 ≤ T) (hstart : start < V)
    (hbase : BaseBitGateWf n V baseBitGate) (x : BitString n) (u v : Fin V) :
    wordVal (fun l => evalW (gates n V T baseBitGate acceptRow start) x
        (baseWire n V u.val v.val l)) (T + 1) =
      (baseGateEval x (baseBitGate u.val v.val 0)).toNat +
        2 * (baseGateEval x (baseBitGate u.val v.val 1)).toNat := by
  set gs := gates n V T baseBitGate acceptRow start
  have hwf : Program.IsCodeFrom signature n 0 gs := isCodeFrom_gates hstart hbase
  have hz : evalW gs x (zeroWire n) = false := by
    simpa only [zeroWire, Nat.add_zero] using eval_gate_const (x := x) hwf getElem?_gates_zero
  have hbit : ∀ b < 2, evalW gs x (n + 2 + (u.val * V + v.val) * 2 + b) =
      baseGateEval x (baseBitGate u.val v.val b) := by
    intro b hb
    have hget := getElem?_gates_base (n := n) (T := T) (baseBitGate := baseBitGate)
      (acceptRow := acceptRow) (start := start) u.isLt v.isLt hb
    have h := getD_evalCode interpretation false (List.ofFn x)
      (by simpa only [List.length_ofFn] using hwf) hget
    rw [List.length_ofFn] at h
    rw [show n + 2 + (u.val * V + v.val) * 2 + b = n + (2 + (u.val * V + v.val) * 2 + b) by omega]
    change (evalCode interpretation false (List.ofFn x) gs).getD
      (n + (2 + (u.val * V + v.val) * 2 + b)) false = _
    rw [h]
    unfold baseGateEval
    congr 1 with a : 1
    rcases ha : (baseBitGate u.val v.val b).2[a.val]? with _ | w
    · rfl
    · have hw : w < (List.ofFn x).length := by
        rw [List.length_ofFn]
        exact (hbase u.val u.isLt v.val v.isLt b hb).2 w (List.mem_of_getElem? ha)
      dsimp only [Option.elim]
      exact getD_evalCode_of_lt _ _ _ _ hw
  have hcongr : ∀ l < T + 1, evalW gs x (baseWire n V u.val v.val l) =
      if l = 0 then baseGateEval x (baseBitGate u.val v.val 0)
      else if l = 1 then baseGateEval x (baseBitGate u.val v.val 1)
      else false := by
    intro l _
    dsimp only [baseWire]
    by_cases hl0 : l = 0
    · subst hl0
      simp only [show (0 : ℕ) < 2 by decide, ↓reduceIte, hbit 0 (by decide)]
    · by_cases hl1 : l = 1
      · subst hl1
        simp only [show (1 : ℕ) < 2 by decide, ↓reduceIte, hl0, hbit 1 (by decide)]
      · simp only [show ¬ l < 2 by omega, ↓reduceIte, hl0, hl1, hz]
  rw [wordVal_congr hcongr, wordVal_two_bits (by omega)]

private theorem eval_zeroWire_gates {n V T : ℕ} {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ}
    {acceptRow : ℕ → Bool} {start : ℕ} (hstart : start < V)
    (hbase : BaseBitGateWf n V baseBitGate) (x : BitString n) :
    evalW (gates n V T baseBitGate acceptRow start) x (zeroWire n) = false := by
  simpa only [zeroWire, Nat.add_zero] using
    eval_gate_const (x := x) (isCodeFrom_gates hstart hbase) getElem?_gates_zero

private theorem eval_oneWire_gates {n V T : ℕ} {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ}
    {acceptRow : ℕ → Bool} {start : ℕ} (hstart : start < V)
    (hbase : BaseBitGateWf n V baseBitGate) (x : BitString n) :
    evalW (gates n V T baseBitGate acceptRow start) x (oneWire n) = true :=
  eval_gate_const (x := x) (isCodeFrom_gates hstart hbase) getElem?_gates_one

private theorem eval_round_Q_step {n V T s : ℕ} {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ}
    {acceptRow : ℕ → Bool} {start : ℕ} (hstart : start < V)
    (hbase : BaseBitGateWf n V baseBitGate) (x : BitString n)
    {A : Matrix (Fin V) (Fin V) ℕ} (hrowA : ∀ u : Fin V, ∑ v : Fin V, A u v ≤ 2)
    (hs : s < Nat.size T)
    (ihQ : ∀ u v : Fin V, wordVal (fun l =>
      evalW (gates n V T baseBitGate acceptRow start) x (qWire n V (T + 1) s u.val v.val l))
        (T + 1) = (A ^ (T % 2 ^ s)) u v)
    (hPs : ∀ u v : Fin V, wordVal (fun l =>
      evalW (gates n V T baseBitGate acceptRow start) x (pWire n V (T + 1) s u.val v.val l))
        (T + 1) = (A ^ (2 ^ s)) u v) (u v : Fin V) :
    wordVal (fun l => evalW (gates n V T baseBitGate acceptRow start) x
        (qWire n V (T + 1) (s + 1) u.val v.val l)) (T + 1) =
      (A ^ (T % 2 ^ (s + 1))) u v := by
  set gs := gates n V T baseBitGate acceptRow start
  have hz := eval_zeroWire_gates (T := T) (acceptRow := acceptRow) hstart hbase x
  have ho := eval_oneWire_gates (T := T) (acceptRow := acceptRow) hstart hbase x
  have hm := eval_matMul (x := x) (by omega : 1 ≤ V) (Nat.succ_pos T)
    (isCodeFrom_gates hstart hbase)
    (fun _ hidx => by simpa only [↓reduceIte] using
      getElem?_gates_round (half := 0) hs (by decide) hidx) hz u v
  simp only [qWire, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  rw [hm, mod_two_pow_succ_eq hs]
  have hexp_le : T % 2 ^ s + (if bitAt T s then 2 ^ s else 0) ≤ T := by
    rw [← mod_two_pow_succ_eq hs]
    exact Nat.mod_le T _
  by_cases hbit : bitAt T s = true
  · simp only [hbit, ↓reduceIte]
    have hsum_eq : ∑ k : Fin V,
        wordVal (fun l => evalW gs x (qWire n V (T + 1) s u.val k.val l)) (T + 1) *
          wordVal (fun l => evalW gs x (pWire n V (T + 1) s k.val v.val l)) (T + 1) =
        (A ^ (T % 2 ^ s + 2 ^ s)) u v := by
      rw [pow_add]
      change _ = ∑ k : Fin V, (A ^ (T % 2 ^ s)) u k * (A ^ (2 ^ s)) k v
      exact Finset.sum_congr rfl fun k _ => by rw [ihQ u k, hPs k v]
    rw [hsum_eq]
    exact Nat.mod_eq_of_lt (entry_pow_lt_two_pow_succ hrowA
      (by simpa only [hbit, ↓reduceIte] using hexp_le) u v)
  · have hbf : bitAt T s = false := Bool.eq_false_iff.mpr hbit
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have hsum_eq : ∑ k : Fin V,
        wordVal (fun l => evalW gs x (qWire n V (T + 1) s u.val k.val l)) (T + 1) *
          wordVal (fun l => evalW gs x (idWire n k.val v.val l)) (T + 1) =
        (A ^ (T % 2 ^ s)) u v := by
      have hmul : (A ^ (T % 2 ^ s)) * (1 : Matrix (Fin V) (Fin V) ℕ) = A ^ (T % 2 ^ s) :=
        Matrix.mul_one _
      rw [← hmul]
      change _ = ∑ k : Fin V, (A ^ (T % 2 ^ s)) u k * (1 : Matrix (Fin V) (Fin V) ℕ) k v
      exact Finset.sum_congr rfl fun k _ => by
        rw [ihQ u k, eval_idWire_wordVal (Nat.succ_pos T) hz ho k v]
    rw [hsum_eq]
    exact Nat.mod_eq_of_lt (entry_pow_lt_two_pow_succ hrowA (Nat.mod_le T _) u v)

private theorem eval_round_P_step {n V T s : ℕ} {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ}
    {acceptRow : ℕ → Bool} {start : ℕ} (hT : 1 ≤ T) (hstart : start < V)
    (hbase : BaseBitGateWf n V baseBitGate) (x : BitString n)
    {A : Matrix (Fin V) (Fin V) ℕ} (hrowA : ∀ u : Fin V, ∑ v : Fin V, A u v ≤ 2)
    (hs1 : s + 1 < Nat.size T)
    (hPs : ∀ u v : Fin V, wordVal (fun l =>
      evalW (gates n V T baseBitGate acceptRow start) x (pWire n V (T + 1) s u.val v.val l))
        (T + 1) = (A ^ (2 ^ s)) u v) (u v : Fin V) :
    wordVal (fun l => evalW (gates n V T baseBitGate acceptRow start) x
        (pWire n V (T + 1) (s + 1) u.val v.val l)) (T + 1) =
      (A ^ (2 ^ (s + 1))) u v := by
  set gs := gates n V T baseBitGate acceptRow start
  have hwf : Program.IsCodeFrom signature n 0 gs := isCodeFrom_gates hstart hbase
  have hz : evalW gs x (zeroWire n) = false := by
    simpa only [zeroWire, Nat.add_zero] using eval_gate_const (x := x) hwf getElem?_gates_zero
  have hm := eval_matMul (x := x) (by omega : 1 ≤ V) (Nat.succ_pos T) hwf
    (fun _ hidx => by simpa only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] using
      getElem?_gates_round (half := 1) (by omega : s < Nat.size T) (by decide) hidx) hz u v
  simp only [pWire, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  rw [hm]
  have hsum_eq : ∑ k : Fin V,
      wordVal (fun l => evalW gs x (pWire n V (T + 1) s u.val k.val l)) (T + 1) *
        wordVal (fun l => evalW gs x (pWire n V (T + 1) s k.val v.val l)) (T + 1) =
      (A ^ (2 ^ (s + 1))) u v := by
    rw [pow_succ, Nat.mul_two, pow_add]
    change _ = ∑ k : Fin V, (A ^ (2 ^ s)) u k * (A ^ (2 ^ s)) k v
    exact Finset.sum_congr rfl fun k _ => by rw [hPs u k, hPs k v]
  have hpow_le : 2 ^ (s + 1) ≤ T :=
    (Nat.pow_le_pow_right two_pos (by omega : s + 1 ≤ Nat.size T - 1)).trans
      (two_pow_pred_size_le hT)
  rw [hsum_eq]
  exact Nat.mod_eq_of_lt (entry_pow_lt_two_pow_succ hrowA hpow_le u v)

private theorem eval_rounds_wordVal {n V T : ℕ} {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ}
    {acceptRow : ℕ → Bool} {start : ℕ} (hT : 1 ≤ T) (hstart : start < V)
    (hbase : BaseBitGateWf n V baseBitGate) (x : BitString n)
    (hrow : ∀ u : Fin V, ∑ v : Fin V,
      ((baseGateEval x (baseBitGate u.val v.val 0)).toNat +
        2 * (baseGateEval x (baseBitGate u.val v.val 1)).toNat) ≤ 2) :
    let A : Matrix (Fin V) (Fin V) ℕ := Matrix.of fun u w =>
      (baseGateEval x (baseBitGate u.val w.val 0)).toNat +
        2 * (baseGateEval x (baseBitGate u.val w.val 1)).toNat
    ∀ u v : Fin V, wordVal (fun l => evalW (gates n V T baseBitGate acceptRow start) x
        (qWire n V (T + 1) (Nat.size T) u.val v.val l)) (T + 1) = (A ^ T) u v := by
  intro A
  set gs := gates n V T baseBitGate acceptRow start
  have hz := eval_zeroWire_gates (T := T) (acceptRow := acceptRow) hstart hbase x
  have ho := eval_oneWire_gates (T := T) (acceptRow := acceptRow) hstart hbase x
  have hrounds : ∀ s ≤ Nat.size T,
      (∀ u v : Fin V, wordVal (fun l => evalW gs x (qWire n V (T + 1) s u.val v.val l)) (T + 1) =
        (A ^ (T % 2 ^ s)) u v) ∧
      (s < Nat.size T → ∀ u v : Fin V,
        wordVal (fun l => evalW gs x (pWire n V (T + 1) s u.val v.val l)) (T + 1) =
          (A ^ (2 ^ s)) u v) := by
    intro s hs
    induction s with
    | zero =>
      simp only [qWire, pWire, ↓reduceIte, pow_zero, Nat.mod_one, pow_one]
      exact ⟨fun u v => eval_idWire_wordVal (Nat.succ_pos T) hz ho u v,
        fun _ u v => eval_baseWire_wordVal hT hstart hbase x u v⟩
    | succ s ih =>
      obtain ⟨ihQ, ihP⟩ := ih (Nat.le_of_succ_le hs)
      exact ⟨fun u v => eval_round_Q_step hstart hbase x hrow hs ihQ (ihP hs) u v,
        fun hs1 u v => eval_round_P_step hT hstart hbase x hrow hs1 (ihP hs) u v⟩
  intro u v
  have h := (hrounds (Nat.size T) le_rfl).1 u v
  rwa [Nat.mod_eq_of_lt (Nat.lt_size_self T)] at h

private theorem eval_rowSum_wordVal {n V T : ℕ} {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ}
    {acceptRow : ℕ → Bool} {start : ℕ} (hT : 1 ≤ T) (hstart : start < V)
    (hbase : BaseBitGateWf n V baseBitGate) (x : BitString n)
    (hrow : ∀ u : Fin V, ∑ v : Fin V,
      ((baseGateEval x (baseBitGate u.val v.val 0)).toNat +
        2 * (baseGateEval x (baseBitGate u.val v.val 1)).toNat) ≤ 2) :
    let A : Matrix (Fin V) (Fin V) ℕ := Matrix.of fun u w =>
      (baseGateEval x (baseBitGate u.val w.val 0)).toNat +
        2 * (baseGateEval x (baseBitGate u.val w.val 1)).toNat
    wordVal (fun l => evalW (gates n V T baseBitGate acceptRow start) x (rowOutWire n V T l))
        (T + 1) =
      ∑ v : Fin V, if acceptRow v.val then (A ^ T) ⟨start, hstart⟩ v else 0 := by
  intro A
  set gs := gates n V T baseBitGate acceptRow start
  set W := T + 1
  have hV : 1 ≤ V := by omega
  have hW1 : 1 ≤ W := Nat.succ_pos T
  have hwf : Program.IsCodeFrom signature n 0 gs := isCodeFrom_gates hstart hbase
  have hz : evalW gs x (zeroWire n) = false := by
    simpa only [zeroWire, Nat.add_zero] using eval_gate_const (x := x) hwf getElem?_gates_zero
  have hQfin := eval_rounds_wordVal (acceptRow := acceptRow) hT hstart hbase x hrow
  have hrow_eval := eval_sumBlock (gBase := rowSumOffset V T) (x := x)
    (Nat.mul_pos hV hW1) hwf (fun _ hidx => getElem?_gates_rowSum hidx) hz
  dsimp only [rowOutWire]
  rw [hrow_eval]
  have hVlt : V < leafCount (V * W) :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right V hW1) (Nat.lt_size_self (V * W))
  rw [show leafCount (V * W) = V + (leafCount (V * W) - V) by omega, Finset.sum_range_add]
  have htail : ∑ j ∈ Finset.range (leafCount (V * W) - V),
      wordVal (fun l => evalW gs x (if V + j < V ∧ acceptRow (V + j) then
        qWire n V W (Nat.size T) start (V + j) l else zeroWire n)) W = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [show ¬ (V + j < V ∧ acceptRow (V + j)) by omega, ↓reduceIte]
    exact (wordVal_congr fun _ _ => hz).trans (wordVal_false W)
  rw [htail, Nat.add_zero, ← Fin.sum_univ_eq_sum_range]
  have hsum_eq : ∑ v : Fin V, wordVal (fun l => evalW gs x
      (if v.val < V ∧ acceptRow v.val then qWire n V W (Nat.size T) start v.val l
        else zeroWire n)) W =
      ∑ v : Fin V, if acceptRow v.val then (A ^ T) ⟨start, hstart⟩ v else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hacc : acceptRow v.val = true
    · simp only [v.isLt, hacc, and_self, ↓reduceIte]
      exact hQfin ⟨start, hstart⟩ v
    · have haccf : acceptRow v.val = false := Bool.eq_false_iff.mpr hacc
      simp only [haccf, Bool.false_eq_true, and_false, ↓reduceIte]
      exact (wordVal_congr fun _ _ => hz).trans (wordVal_false W)
  rw [hsum_eq]
  have hsum_lt : (∑ v : Fin V, if acceptRow v.val then (A ^ T) ⟨start, hstart⟩ v else 0) <
      2 ^ W := by
    calc (∑ v : Fin V, if acceptRow v.val then (A ^ T) ⟨start, hstart⟩ v else 0)
        ≤ ∑ v : Fin V, (A ^ T) ⟨start, hstart⟩ v := Finset.sum_le_sum fun v _ => by
            split_ifs <;> omega
      _ ≤ 2 ^ T := row_sum_pow_le hrow T ⟨start, hstart⟩
      _ < 2 ^ (T + 1) := Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self T)
  exact Nat.mod_eq_of_lt hsum_lt

/-- **Exact integer matrix-powering semantics of `matPowCircuit`**: whenever the base matrix `A`
induced by `baseBitGate` on `x` has row sums at most `2` and `1 ≤ T`, the circuit outputs `true`
iff the `acceptRow`-filtered row sum of `A ^ T` from `start` is at least `2 ^ (T - 1)`. -/
theorem eval_matPowCircuit_eq_true_iff (n V T : ℕ) (baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ)
    (acceptRow : ℕ → Bool) (start : ℕ) (hT : 1 ≤ T) (hstart : start < V)
    (hbase : BaseBitGateWf n V baseBitGate) (x : BitString n)
    (hrow : ∀ u : Fin V, ∑ v : Fin V,
      ((baseGateEval x (baseBitGate u.val v.val 0)).toNat +
        2 * (baseGateEval x (baseBitGate u.val v.val 1)).toNat) ≤ 2) :
    (matPowCircuit n V T baseBitGate acceptRow start hstart hbase).eval
        interpretation x 0 = true ↔
      2 ^ (T - 1) ≤ ∑ v : Fin V,
        if acceptRow v.val then
          ((Matrix.of fun u w : Fin V =>
              (baseGateEval x (baseBitGate u.val w.val 0)).toNat +
                2 * (baseGateEval x (baseBitGate u.val w.val 1)).toNat) ^ T) ⟨start, hstart⟩ v
        else 0 := by
  set gs := gates n V T baseBitGate acceptRow start
  have hwf : Program.IsCodeFrom signature n 0 gs := isCodeFrom_gates hstart hbase
  have hrow_val := eval_rowSum_wordVal (acceptRow := acceptRow) hT hstart hbase x hrow
  rw [Circuit.eval_eq_getD _ interpretation false x 0]
  have hout : ((matPowCircuit n V T baseBitGate acceptRow start hstart hbase).outputs 0).toNat
      = outWire n V T := by
    have hc := congrArg Prod.snd (code_matPowCircuit n V T baseBitGate acceptRow start hstart hbase)
    simp only [Circuit.code, List.ofFn_succ, List.ofFn_zero, Fin.isValue, List.cons.injEq,
      and_true] at hc
    exact hc
  have hcode1 : (matPowCircuit n V T baseBitGate acceptRow start hstart hbase).code.1 = gs :=
    congrArg Prod.fst (code_matPowCircuit n V T baseBitGate acceptRow start hstart hbase)
  rw [hout, hcode1]
  change evalW gs x (n + threshIdx V T) = true ↔ _
  rw [eval_gate_or hwf (getElem?_gates_thresh (n := n) (V := V) (T := T)
      (baseBitGate := baseBitGate) (acceptRow := acceptRow) (start := start)),
    ← ge_two_pow_pred_iff_or (f := fun l => evalW gs x (rowOutWire n V T l)) hT, hrow_val]

/-! ### Polynomial gate-count bound -/

/-- Coarse polynomial upper bound on `totalGates V T` for `1 ≤ V`. -/
theorem totalGates_le {V T : ℕ} (hV : 1 ≤ V) :
    totalGates V T ≤ 200 * V ^ 3 * (T + 1) ^ 3 := by
  set W := T + 1
  have hW : 1 ≤ W := Nat.succ_pos T
  have hszT : Nat.size T ≤ W := (Nat.size_le_self T).trans (by omega)
  have hsum : sumBlockSize (V * W) W ≤ 50 * V * W ^ 3 := by
    calc sumBlockSize (V * W) W ≤ 50 * V * W ^ 2 := sumBlockSize_VW_le hV hW
      _ = 50 * V * W ^ 2 * 1 := by ring
      _ ≤ 50 * V * W ^ 2 * W := Nat.mul_le_mul_left _ hW
      _ = 50 * V * W ^ 3 := by ring
  have hrounds : Nat.size T * (2 * matMulSize V W) ≤ 102 * V ^ 3 * W ^ 3 := by
    calc Nat.size T * (2 * matMulSize V W) ≤ W * (2 * (51 * V ^ 3 * W ^ 2)) :=
          Nat.mul_le_mul hszT (Nat.mul_le_mul_left 2 (matMulSize_le hV hW))
      _ = 102 * V ^ 3 * W ^ 3 := by ring
  have hV2 : V ^ 2 ≤ V ^ 3 := Nat.pow_le_pow_right hV (by decide)
  have hV1 : 1 ≤ V ^ 3 := Nat.one_le_pow 3 V hV
  have hW1 : 1 ≤ W ^ 3 := Nat.one_le_pow 3 W hW
  have hV13 : V ≤ V ^ 3 := Nat.le_self_pow (by decide) V
  have hVW_le : V * W ^ 3 ≤ V ^ 3 * W ^ 3 := Nat.mul_le_mul_right (W ^ 3) hV13
  have hV2W : V ^ 2 ≤ V ^ 3 * W ^ 3 := hV2.trans (Nat.le_mul_of_pos_right _ hW1)
  have h1VW : 1 ≤ V ^ 3 * W ^ 3 := Nat.mul_pos hV1 hW1
  dsimp only [totalGates, threshIdx, rowSumOffset, roundsOffset]
  have h2VV : 2 * V * V = 2 * V ^ 2 := by ring
  linarith

/-! ### Linear-workspace certificates -/

section Space

variable {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}

private theorem unaryGate_inSpace (op : Op) {a : α → ℕ}
    (ha : ComputableInSpace a encIn encNat Bs) :
    ComputableInSpace (fun x => (op, [a x])) encIn encGate Bs := by
  have hlist : ComputableInSpace (fun x => [a x]) encIn (encList encNat) Bs :=
    (budget_comp_linear (ComputableInSpace.delimit encNat) ha).of_enc_eq fun _ => by
      simp only [encList_cons, encList_nil, List.append_nil, encBits_apply]
  exact budget_prod (budget_const (encB := encOp) op) hlist

private theorem twoPowMinSize_inSpace {M e : α → ℕ}
    (hM : ComputableInSpace M encIn encNat Bs)
    (he : ComputableInSpace e encIn encNat Bs) :
    ComputableInSpace (fun x => 2 ^ min (e x) (Nat.size (M x))) encIn encNat Bs := by
  refine budget_twoPow (budget_natMin he (budget_comp_linear natSize hM)) ?_
  obtain ⟨c, hc⟩ := hM.length_le
  exact ⟨c, fun x => (Nat.min_le_right _ _).trans (by rw [← length_encNat_eq_size]; exact hc x)⟩

private theorem csa3Size_inSpace {W : α → ℕ} (hW : ComputableInSpace W encIn encNat Bs) :
    ComputableInSpace (fun x => csa3Size (W x)) encIn encNat Bs :=
  budget_natMul (budget_const 9) hW

private theorem csa4Size_inSpace {W : α → ℕ} (hW : ComputableInSpace W encIn encNat Bs) :
    ComputableInSpace (fun x => csa4Size (W x)) encIn encNat Bs :=
  budget_natMul (budget_const 18) hW

private theorem csaTreeSize_inSpace {N W : α → ℕ}
    (hN : ComputableInSpace N encIn encNat Bs) (hW : ComputableInSpace W encIn encNat Bs) :
    ComputableInSpace (fun x => csaTreeSize (N x) (W x)) encIn encNat Bs :=
  budget_natMul (budget_natSub (leafCount_inSpace hN) (budget_const 1)) (csa4Size_inSpace hW)

private theorem claSize_inSpace {W : α → ℕ} (hW : ComputableInSpace W encIn encNat Bs) :
    ComputableInSpace (fun x => claSize (W x)) encIn encNat Bs :=
  budget_natAdd
    (budget_natAdd (budget_natMul (budget_const 2) hW)
      (budget_natMul (budget_comp_linear natSize hW) (budget_natMul (budget_const 3) hW)))
    (budget_natMul (budget_const 9) hW)

private theorem sumBlockSize_inSpace {N W : α → ℕ}
    (hN : ComputableInSpace N encIn encNat Bs) (hW : ComputableInSpace W encIn encNat Bs) :
    ComputableInSpace (fun x => sumBlockSize (N x) (W x)) encIn encNat Bs :=
  budget_natAdd (csaTreeSize_inSpace hN hW) (claSize_inSpace hW)

private theorem ppSize_inSpace {V W : α → ℕ}
    (hV : ComputableInSpace V encIn encNat Bs) (hW : ComputableInSpace W encIn encNat Bs) :
    ComputableInSpace (fun x => ppSize (V x) (W x)) encIn encNat Bs :=
  budget_natMul (budget_natMul hV hW) hW

private theorem matEntrySize_inSpace {V W : α → ℕ}
    (hV : ComputableInSpace V encIn encNat Bs) (hW : ComputableInSpace W encIn encNat Bs) :
    ComputableInSpace (fun x => matEntrySize (V x) (W x)) encIn encNat Bs :=
  budget_natAdd (ppSize_inSpace hV hW) (sumBlockSize_inSpace (budget_natMul hV hW) hW)

private theorem matMulSize_inSpace {V W : α → ℕ}
    (hV : ComputableInSpace V encIn encNat Bs) (hW : ComputableInSpace W encIn encNat Bs) :
    ComputableInSpace (fun x => matMulSize (V x) (W x)) encIn encNat Bs :=
  budget_natMul (budget_natMul hV hV) (matEntrySize_inSpace hV hW)

private theorem roundsOffset_inSpace {V : α → ℕ} (hV : ComputableInSpace V encIn encNat Bs) :
    ComputableInSpace (fun x => roundsOffset (V x)) encIn encNat Bs :=
  budget_natAdd (budget_const 2) (budget_natMul (budget_natMul (budget_const 2) hV) hV)

private theorem matMulOffset_inSpace {V W s half : α → ℕ}
    (hV : ComputableInSpace V encIn encNat Bs) (hW : ComputableInSpace W encIn encNat Bs)
    (hs : ComputableInSpace s encIn encNat Bs) (hhalf : ComputableInSpace half encIn encNat Bs) :
    ComputableInSpace (fun x => matMulOffset (V x) (W x) (s x) (half x)) encIn encNat Bs :=
  budget_natAdd
    (budget_natAdd (roundsOffset_inSpace hV)
      (budget_natMul hs (budget_natMul (budget_const 2) (matMulSize_inSpace hV hW))))
    (budget_natMul hhalf (matMulSize_inSpace hV hW))

private theorem rowSumOffset_inSpace {V T : α → ℕ}
    (hV : ComputableInSpace V encIn encNat Bs) (hT : ComputableInSpace T encIn encNat Bs) :
    ComputableInSpace (fun x => rowSumOffset (V x) (T x)) encIn encNat Bs :=
  budget_natAdd (roundsOffset_inSpace hV)
    (budget_natMul (budget_comp_linear natSize hT)
      (budget_natMul (budget_const 2) (matMulSize_inSpace hV (budget_natAdd hT (budget_const 1)))))

private theorem threshIdx_inSpace {V T : α → ℕ}
    (hV : ComputableInSpace V encIn encNat Bs) (hT : ComputableInSpace T encIn encNat Bs) :
    ComputableInSpace (fun x => threshIdx (V x) (T x)) encIn encNat Bs :=
  let hW := budget_natAdd hT (budget_const 1)
  budget_natAdd (rowSumOffset_inSpace hV hT) (sumBlockSize_inSpace (budget_natMul hV hW) hW)

/-- Computing `totalGates (V x) (T x)` preserves a space budget. -/
theorem totalGates_inSpace {V T : α → ℕ}
    (hV : ComputableInSpace V encIn encNat Bs) (hT : ComputableInSpace T encIn encNat Bs) :
    ComputableInSpace (fun x => totalGates (V x) (T x)) encIn encNat Bs :=
  budget_natAdd (threshIdx_inSpace hV hT) (budget_const 1)

/-- Computing `outWire (n x) (V x) (T x)` preserves a space budget. -/
theorem outWire_inSpace {n V T : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs)
    (hV : ComputableInSpace V encIn encNat Bs) (hT : ComputableInSpace T encIn encNat Bs) :
    ComputableInSpace (fun x => outWire (n x) (V x) (T x)) encIn encNat Bs :=
  budget_natAdd hn (threshIdx_inSpace hV hT)

private theorem sumOutWire_inSpace {baseW N W l : α → ℕ}
    (hbase : ComputableInSpace baseW encIn encNat Bs)
    (hN : ComputableInSpace N encIn encNat Bs) (hW : ComputableInSpace W encIn encNat Bs)
    (hl : ComputableInSpace l encIn encNat Bs) :
    ComputableInSpace (fun x => sumOutWire (baseW x) (N x) (W x) (l x)) encIn encNat Bs :=
  budget_natAdd
    (budget_natAdd
      (budget_natAdd
        (budget_natAdd (budget_natAdd hbase (csaTreeSize_inSpace hN hW))
          (budget_natMul (budget_const 2) hW))
        (budget_natMul (budget_comp_linear natSize hW) (budget_natMul (budget_const 3) hW)))
      (budget_natMul (budget_const 9) hl))
    (budget_const 7)

private theorem matEntryOutWire_inSpace {n V W base u v l : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) (hV : ComputableInSpace V encIn encNat Bs)
    (hW : ComputableInSpace W encIn encNat Bs) (hbase : ComputableInSpace base encIn encNat Bs)
    (hu : ComputableInSpace u encIn encNat Bs) (hv : ComputableInSpace v encIn encNat Bs)
    (hl : ComputableInSpace l encIn encNat Bs) :
    ComputableInSpace
      (fun x => matEntryOutWire (n x) (V x) (W x) (base x) (u x) (v x) (l x)) encIn encNat Bs :=
  sumOutWire_inSpace
    (budget_natAdd
      (budget_natAdd hn
        (budget_natAdd hbase
          (budget_natMul (budget_natAdd (budget_natMul hu hV) hv) (matEntrySize_inSpace hV hW))))
      (ppSize_inSpace hV hW))
    (budget_natMul hV hW) hW hl

private theorem baseWire_inSpace {n V u v l : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) (hV : ComputableInSpace V encIn encNat Bs)
    (hu : ComputableInSpace u encIn encNat Bs) (hv : ComputableInSpace v encIn encNat Bs)
    (hl : ComputableInSpace l encIn encNat Bs) :
    ComputableInSpace (fun x => baseWire (n x) (V x) (u x) (v x) (l x)) encIn encNat Bs := by
  have h1 := budget_natAdd
    (budget_natAdd (budget_natAdd hn (budget_const 2))
      (budget_natMul (budget_natAdd (budget_natMul hu hV) hv) (budget_const 2))) hl
  simpa only [baseWire, zeroWire, decide_eq_true_eq] using
    budget_ite (budget_natLt hl (budget_const 2)) h1 hn

private theorem idWire_inSpace {n u v l : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) (hu : ComputableInSpace u encIn encNat Bs)
    (hv : ComputableInSpace v encIn encNat Bs) (hl : ComputableInSpace l encIn encNat Bs) :
    ComputableInSpace (fun x => idWire (n x) (u x) (v x) (l x)) encIn encNat Bs := by
  have hc := budget_boolAnd (budget_natEq hu hv) (budget_natEq hl (budget_const 0))
  simpa only [idWire, oneWire, zeroWire, Bool.and_eq_true, decide_eq_true_eq] using
    budget_ite hc (budget_natAdd hn (budget_const 1)) hn

private theorem qWire_inSpace {n V W s u v l : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) (hV : ComputableInSpace V encIn encNat Bs)
    (hW : ComputableInSpace W encIn encNat Bs) (hs : ComputableInSpace s encIn encNat Bs)
    (hu : ComputableInSpace u encIn encNat Bs) (hv : ComputableInSpace v encIn encNat Bs)
    (hl : ComputableInSpace l encIn encNat Bs) :
    ComputableInSpace (fun x => qWire (n x) (V x) (W x) (s x) (u x) (v x) (l x))
      encIn encNat Bs := by
  have h0 := idWire_inSpace hn hu hv hl
  have h1 := matEntryOutWire_inSpace hn hV hW
    (matMulOffset_inSpace hV hW (budget_natSub hs (budget_const 1)) (budget_const 0)) hu hv hl
  simpa only [qWire, decide_eq_true_eq] using budget_ite (budget_natEq hs (budget_const 0)) h0 h1

private theorem pWire_inSpace {n V W s u v l : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) (hV : ComputableInSpace V encIn encNat Bs)
    (hW : ComputableInSpace W encIn encNat Bs) (hs : ComputableInSpace s encIn encNat Bs)
    (hu : ComputableInSpace u encIn encNat Bs) (hv : ComputableInSpace v encIn encNat Bs)
    (hl : ComputableInSpace l encIn encNat Bs) :
    ComputableInSpace (fun x => pWire (n x) (V x) (W x) (s x) (u x) (v x) (l x))
      encIn encNat Bs := by
  have h0 := baseWire_inSpace hn hV hu hv hl
  have h1 := matEntryOutWire_inSpace hn hV hW
    (matMulOffset_inSpace hV hW (budget_natSub hs (budget_const 1)) (budget_const 1)) hu hv hl
  simpa only [pWire, decide_eq_true_eq] using budget_ite (budget_natEq hs (budget_const 0)) h0 h1

private theorem rowOutWire_inSpace {n V T l : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) (hV : ComputableInSpace V encIn encNat Bs)
    (hT : ComputableInSpace T encIn encNat Bs) (hl : ComputableInSpace l encIn encNat Bs) :
    ComputableInSpace (fun x => rowOutWire (n x) (V x) (T x) (l x)) encIn encNat Bs :=
  let hW := budget_natAdd hT (budget_const 1)
  sumOutWire_inSpace (budget_natAdd hn (rowSumOffset_inSpace hV hT)) (budget_natMul hV hW) hW hl

private theorem csa3SumWire_inSpace {stageW l : α → ℕ}
    (hs : ComputableInSpace stageW encIn encNat Bs) (hl : ComputableInSpace l encIn encNat Bs) :
    ComputableInSpace (fun x => csa3SumWire (stageW x) (l x)) encIn encNat Bs :=
  budget_natAdd (budget_natAdd hs (budget_natMul (budget_const 9) hl)) (budget_const 7)

private theorem csa3CarryWire_inSpace {zeroW stageW l : α → ℕ}
    (hz : ComputableInSpace zeroW encIn encNat Bs)
    (hs : ComputableInSpace stageW encIn encNat Bs) (hl : ComputableInSpace l encIn encNat Bs) :
    ComputableInSpace (fun x => csa3CarryWire (zeroW x) (stageW x) (l x)) encIn encNat Bs := by
  have h1 := budget_natAdd
    (budget_natAdd hs (budget_natMul (budget_const 9) (budget_natSub hl (budget_const 1))))
    (budget_const 8)
  simpa only [csa3CarryWire, decide_eq_true_eq] using
    budget_ite (budget_natEq hl (budget_const 0)) hz h1

private theorem csa4SumWire_inSpace {nodeW W l : α → ℕ}
    (hn : ComputableInSpace nodeW encIn encNat Bs) (hW : ComputableInSpace W encIn encNat Bs)
    (hl : ComputableInSpace l encIn encNat Bs) :
    ComputableInSpace (fun x => csa4SumWire (nodeW x) (W x) (l x)) encIn encNat Bs :=
  csa3SumWire_inSpace (budget_natAdd hn (csa3Size_inSpace hW)) hl

private theorem csa4CarryWire_inSpace {zeroW nodeW W l : α → ℕ}
    (hz : ComputableInSpace zeroW encIn encNat Bs) (hn : ComputableInSpace nodeW encIn encNat Bs)
    (hW : ComputableInSpace W encIn encNat Bs) (hl : ComputableInSpace l encIn encNat Bs) :
    ComputableInSpace (fun x => csa4CarryWire (zeroW x) (nodeW x) (W x) (l x)) encIn encNat Bs :=
  csa3CarryWire_inSpace hz (budget_natAdd hn (csa3Size_inSpace hW)) hl

private theorem claGWire_inSpace {claW W s l : α → ℕ}
    (hc : ComputableInSpace claW encIn encNat Bs) (hW : ComputableInSpace W encIn encNat Bs)
    (hs : ComputableInSpace s encIn encNat Bs) (hl : ComputableInSpace l encIn encNat Bs) :
    ComputableInSpace (fun x => claGWire (claW x) (W x) (s x) (l x)) encIn encNat Bs := by
  have h0 := budget_natAdd hc (budget_natMul (budget_const 2) hl)
  have h1 := budget_natAdd
    (budget_natAdd
      (budget_natAdd (budget_natAdd hc (budget_natMul (budget_const 2) hW))
        (budget_natMul (budget_natSub hs (budget_const 1)) (budget_natMul (budget_const 3) hW)))
      (budget_natMul (budget_const 3) hl))
    (budget_const 1)
  simpa only [claGWire, decide_eq_true_eq] using budget_ite (budget_natEq hs (budget_const 0)) h0 h1

private theorem claPWire_inSpace {claW W s l : α → ℕ}
    (hc : ComputableInSpace claW encIn encNat Bs) (hW : ComputableInSpace W encIn encNat Bs)
    (hs : ComputableInSpace s encIn encNat Bs) (hl : ComputableInSpace l encIn encNat Bs) :
    ComputableInSpace (fun x => claPWire (claW x) (W x) (s x) (l x)) encIn encNat Bs := by
  have h0 := budget_natAdd (budget_natAdd hc (budget_natMul (budget_const 2) hl)) (budget_const 1)
  have h1 := budget_natAdd
    (budget_natAdd
      (budget_natAdd (budget_natAdd hc (budget_natMul (budget_const 2) hW))
        (budget_natMul (budget_natSub hs (budget_const 1)) (budget_natMul (budget_const 3) hW)))
      (budget_natMul (budget_const 3) hl))
    (budget_const 2)
  simpa only [claPWire, decide_eq_true_eq] using budget_ite (budget_natEq hs (budget_const 0)) h0 h1

private theorem faGate_inSpace {baseW a b c k : α → ℕ}
    (hbase : ComputableInSpace baseW encIn encNat Bs)
    (ha : ComputableInSpace a encIn encNat Bs) (hb : ComputableInSpace b encIn encNat Bs)
    (hc : ComputableInSpace c encIn encNat Bs) (hk : ComputableInSpace k encIn encNat Bs) :
    ComputableInSpace (fun x => faGate (baseW x) (a x) (b x) (c x) (k x)) encIn encGate Bs := by
  have b1 := budget_natAdd hbase (budget_const 1)
  have b2 := budget_natAdd hbase (budget_const 2)
  have b3 := budget_natAdd hbase (budget_const 3)
  have b4 := budget_natAdd hbase (budget_const 4)
  have b5 := budget_natAdd hbase (budget_const 5)
  have b6 := budget_natAdd hbase (budget_const 6)
  have g0 := binaryGate_inSpace .or ha hb
  have g1 := binaryGate_inSpace .and ha hb
  have g2 := unaryGate_inSpace .not b1
  have g3 := binaryGate_inSpace .and hbase b2
  have g4 := binaryGate_inSpace .or b3 hc
  have g5 := binaryGate_inSpace .and b3 hc
  have g6 := unaryGate_inSpace .not b5
  have g7 := binaryGate_inSpace .and b4 b6
  have g8 := binaryGate_inSpace .or b1 b5
  simpa only [faGate, decide_eq_true_eq] using
    budget_ite (budget_natEq hk (budget_const 0)) g0
      (budget_ite (budget_natEq hk (budget_const 1)) g1
        (budget_ite (budget_natEq hk (budget_const 2)) g2
          (budget_ite (budget_natEq hk (budget_const 3)) g3
            (budget_ite (budget_natEq hk (budget_const 4)) g4
              (budget_ite (budget_natEq hk (budget_const 5)) g5
                (budget_ite (budget_natEq hk (budget_const 6)) g6
                  (budget_ite (budget_natEq hk (budget_const 7)) g7 g8)))))))

private theorem csa3GateCode_inSpace {stageW idx : α → ℕ} {aW bW cW : α → ℕ → ℕ}
    (hs : ComputableInSpace stageW encIn encNat Bs)
    (ha : ∀ {l}, ComputableInSpace l encIn encNat Bs →
      ComputableInSpace (fun x => aW x (l x)) encIn encNat Bs)
    (hb : ∀ {l}, ComputableInSpace l encIn encNat Bs →
      ComputableInSpace (fun x => bW x (l x)) encIn encNat Bs)
    (hc : ∀ {l}, ComputableInSpace l encIn encNat Bs →
      ComputableInSpace (fun x => cW x (l x)) encIn encNat Bs)
    (hidx : ComputableInSpace idx encIn encNat Bs) :
    ComputableInSpace (fun x => csa3GateCode (stageW x) (aW x) (bW x) (cW x) (idx x))
      encIn encGate Bs := by
  have hl := budget_natDiv hidx (budget_const 9)
  have hk := budget_natMod hidx (budget_const 9)
  exact faGate_inSpace (budget_natAdd hs (budget_natMul (budget_const 9) hl))
    (ha hl) (hb hl) (hc hl) hk

private theorem csa4GateCode_inSpace {zeroW nodeW W idx : α → ℕ} {aW bW cW dW : α → ℕ → ℕ}
    (hz : ComputableInSpace zeroW encIn encNat Bs)
    (hn : ComputableInSpace nodeW encIn encNat Bs) (hW : ComputableInSpace W encIn encNat Bs)
    (ha : ∀ {l}, ComputableInSpace l encIn encNat Bs →
      ComputableInSpace (fun x => aW x (l x)) encIn encNat Bs)
    (hb : ∀ {l}, ComputableInSpace l encIn encNat Bs →
      ComputableInSpace (fun x => bW x (l x)) encIn encNat Bs)
    (hc : ∀ {l}, ComputableInSpace l encIn encNat Bs →
      ComputableInSpace (fun x => cW x (l x)) encIn encNat Bs)
    (hd : ∀ {l}, ComputableInSpace l encIn encNat Bs →
      ComputableInSpace (fun x => dW x (l x)) encIn encNat Bs)
    (hidx : ComputableInSpace idx encIn encNat Bs) :
    ComputableInSpace
      (fun x => csa4GateCode (zeroW x) (nodeW x) (W x) (aW x) (bW x) (cW x) (dW x) (idx x))
      encIn encGate Bs := by
  have hc3 := csa3Size_inSpace hW
  have h1 := csa3GateCode_inSpace hn ha hb hc hidx
  have h2 := csa3GateCode_inSpace (budget_natAdd hn hc3)
    (fun hl => csa3SumWire_inSpace hn hl) (fun hl => csa3CarryWire_inSpace hz hn hl) hd
    (budget_natSub hidx hc3)
  simpa only [csa4GateCode, decide_eq_true_eq] using budget_ite (budget_natLt hidx hc3) h1 h2

private theorem csaTreeGateCode_inSpace {zeroW treeW N W idx : α → ℕ} {leafW : α → ℕ → ℕ → ℕ}
    (hz : ComputableInSpace zeroW encIn encNat Bs) (ht : ComputableInSpace treeW encIn encNat Bs)
    (hN : ComputableInSpace N encIn encNat Bs) (hW : ComputableInSpace W encIn encNat Bs)
    (hleaf : ∀ {j l}, ComputableInSpace j encIn encNat Bs → ComputableInSpace l encIn encNat Bs →
      ComputableInSpace (fun x => leafW x (j x) (l x)) encIn encNat Bs)
    (hidx : ComputableInSpace idx encIn encNat Bs) :
    ComputableInSpace
      (fun x => csaTreeGateCode (zeroW x) (treeW x) (N x) (W x) (leafW x) (idx x))
      encIn encGate Bs := by
  have hc4 := csa4Size_inSpace hW
  have hP := leafCount_inSpace hN
  have hm := budget_natDiv hidx hc4
  have hoff := budget_natMod hidx hc4
  have hnode := budget_natAdd ht (budget_natMul hm hc4)
  have hcsum : ∀ {c l}, ComputableInSpace c encIn encNat Bs → ComputableInSpace l encIn encNat Bs →
      ComputableInSpace (fun x => csaTreeChildSum (treeW x) (N x) (W x) (leafW x) (c x) (l x))
        encIn encNat Bs := fun hc hl => by
    have hprev := csa4SumWire_inSpace
      (budget_natAdd ht (budget_natMul (budget_natSub hc hP) hc4)) hW hl
    simpa only [csaTreeChildSum, decide_eq_true_eq] using
      budget_ite (budget_natLt hc hP) (hleaf hc hl) hprev
  have hccar : ∀ {c l}, ComputableInSpace c encIn encNat Bs → ComputableInSpace l encIn encNat Bs →
      ComputableInSpace (fun x => csaTreeChildCarry (zeroW x) (treeW x) (N x) (W x) (c x) (l x))
        encIn encNat Bs := fun hc hl => by
    have hprev := csa4CarryWire_inSpace hz
      (budget_natAdd ht (budget_natMul (budget_natSub hc hP) hc4)) hW hl
    simpa only [csaTreeChildCarry, decide_eq_true_eq] using
      budget_ite (budget_natLt hc hP) hz hprev
  have hc1 := budget_natMul (budget_const 2) hm
  have hc2 := budget_natAdd hc1 (budget_const 1)
  exact csa4GateCode_inSpace hz hnode hW (hcsum hc1) (hccar hc1) (hcsum hc2) (hccar hc2) hoff

private theorem claGateCode_scan_inSpace {claW W idx : α → ℕ}
    (hc : ComputableInSpace claW encIn encNat Bs) (hW : ComputableInSpace W encIn encNat Bs)
    (hidx : ComputableInSpace idx encIn encNat Bs) :
    ComputableInSpace (fun x =>
      let rem := idx x - 2 * W x
      let s := rem / (3 * W x)
      let off := rem % (3 * W x)
      let l := off / 3
      let k := off % 3
      let dist := 2 ^ min s (Nat.size (W x))
      let gCur := claGWire (claW x) (W x) s l
      let pCur := claPWire (claW x) (W x) s l
      if dist ≤ l then
        if k = 0 then (Op.and, [pCur, claGWire (claW x) (W x) s (l - dist)])
        else if k = 1 then (Op.or, [gCur, claW x + 2 * W x + s * (3 * W x) + 3 * l])
        else (Op.and, [pCur, claPWire (claW x) (W x) s (l - dist)])
      else
        if k = 0 then (Op.const false, [])
        else if k = 1 then (Op.or, [gCur, gCur])
        else (Op.or, [pCur, pCur])) encIn encGate Bs := by
  have h2W := budget_natMul (budget_const 2) hW
  have h3W := budget_natMul (budget_const 3) hW
  have hrem := budget_natSub hidx h2W
  have hs := budget_natDiv hrem h3W
  have hoff := budget_natMod hrem h3W
  have hl := budget_natDiv hoff (budget_const 3)
  have hk := budget_natMod hoff (budget_const 3)
  have hdist := twoPowMinSize_inSpace hW hs
  have hgCur := claGWire_inSpace hc hW hs hl
  have hpCur := claPWire_inSpace hc hW hs hl
  have hlo := budget_natSub hl hdist
  have htmpW := budget_natAdd
    (budget_natAdd (budget_natAdd hc h2W) (budget_natMul hs h3W))
    (budget_natMul (budget_const 3) hl)
  have hhi := budget_ite (budget_natEq hk (budget_const 0))
    (binaryGate_inSpace .and hpCur (claGWire_inSpace hc hW hs hlo))
    (budget_ite (budget_natEq hk (budget_const 1))
      (binaryGate_inSpace .or hgCur htmpW)
      (binaryGate_inSpace .and hpCur (claPWire_inSpace hc hW hs hlo)))
  have hlow := budget_ite (budget_natEq hk (budget_const 0))
    (budget_const (encB := encGate) (Op.const false, []))
    (budget_ite (budget_natEq hk (budget_const 1))
      (binaryGate_inSpace .or hgCur hgCur)
      (binaryGate_inSpace .or hpCur hpCur))
  simpa only [decide_eq_true_eq] using budget_ite (budget_natLe hdist hl) hhi hlow

private theorem claGateCode_inSpace {zeroW claW W idx : α → ℕ} {aW bW : α → ℕ → ℕ}
    (hz : ComputableInSpace zeroW encIn encNat Bs) (hc : ComputableInSpace claW encIn encNat Bs)
    (hW : ComputableInSpace W encIn encNat Bs)
    (ha : ∀ {l}, ComputableInSpace l encIn encNat Bs →
      ComputableInSpace (fun x => aW x (l x)) encIn encNat Bs)
    (hb : ∀ {l}, ComputableInSpace l encIn encNat Bs →
      ComputableInSpace (fun x => bW x (l x)) encIn encNat Bs)
    (hidx : ComputableInSpace idx encIn encNat Bs) :
    ComputableInSpace (fun x => claGateCode (zeroW x) (claW x) (W x) (aW x) (bW x) (idx x))
      encIn encGate Bs := by
  have h2W := budget_natMul (budget_const 2) hW
  have h3W := budget_natMul (budget_const 3) hW
  have hszW := budget_comp_linear natSize hW
  have hscanEnd := budget_natAdd h2W (budget_natMul hszW h3W)
  have hl1 := budget_natDiv hidx (budget_const 2)
  have hk1 := budget_natMod hidx (budget_const 2)
  have hbr1 := budget_ite (budget_natEq hk1 (budget_const 0))
    (binaryGate_inSpace .and (ha hl1) (hb hl1))
    (binaryGate_inSpace .or (ha hl1) (hb hl1))
  have hbr2 := claGateCode_scan_inSpace hc hW hidx
  have hbr3 := csa3GateCode_inSpace
    (cW := fun x l => if l = 0 then zeroW x else claGWire (claW x) (W x) (Nat.size (W x)) (l - 1))
    (budget_natAdd (budget_natAdd hc h2W) (budget_natMul hszW h3W)) ha hb
    (fun hl => by
      have hprev := claGWire_inSpace hc hW hszW (budget_natSub hl (budget_const 1))
      simpa only [decide_eq_true_eq] using budget_ite (budget_natEq hl (budget_const 0)) hz hprev)
    (budget_natSub hidx hscanEnd)
  simpa only [claGateCode, decide_eq_true_eq] using
    budget_ite (budget_natLt hidx h2W) hbr1 (budget_ite (budget_natLt hidx hscanEnd) hbr2 hbr3)

private theorem sumBlockGateCode_inSpace {zeroW baseW N W idx : α → ℕ} {leafW : α → ℕ → ℕ → ℕ}
    (hz : ComputableInSpace zeroW encIn encNat Bs) (hb : ComputableInSpace baseW encIn encNat Bs)
    (hN : ComputableInSpace N encIn encNat Bs) (hW : ComputableInSpace W encIn encNat Bs)
    (hleaf : ∀ {j l}, ComputableInSpace j encIn encNat Bs → ComputableInSpace l encIn encNat Bs →
      ComputableInSpace (fun x => leafW x (j x) (l x)) encIn encNat Bs)
    (hidx : ComputableInSpace idx encIn encNat Bs) :
    ComputableInSpace
      (fun x => sumBlockGateCode (zeroW x) (baseW x) (N x) (W x) (leafW x) (idx x))
      encIn encGate Bs := by
  have hts := csaTreeSize_inSpace hN hW
  have hP := leafCount_inSpace hN
  have hc4 := csa4Size_inSpace hW
  have hroot := budget_natAdd hb (budget_natMul (budget_natSub hP (budget_const 2)) hc4)
  have h1 := csaTreeGateCode_inSpace hz hb hN hW hleaf hidx
  have h2 := claGateCode_inSpace
    (aW := fun x l => treeRootSumWire (baseW x) (N x) (W x) l)
    (bW := fun x l => treeRootCarryWire (zeroW x) (baseW x) (N x) (W x) l)
    hz (budget_natAdd hb hts) hW
    (fun hl => csa4SumWire_inSpace hroot hW hl)
    (fun hl => csa4CarryWire_inSpace hz hroot hW hl)
    (budget_natSub hidx hts)
  simpa only [sumBlockGateCode, decide_eq_true_eq] using
    budget_ite (budget_natLt hidx hts) h1 h2

private theorem matEntryGateCode_inSpace {zeroW entryW V W idx : α → ℕ}
    {aW bW : α → ℕ → ℕ → ℕ}
    (hz : ComputableInSpace zeroW encIn encNat Bs)
    (he : ComputableInSpace entryW encIn encNat Bs)
    (hV : ComputableInSpace V encIn encNat Bs) (hW : ComputableInSpace W encIn encNat Bs)
    (ha : ∀ {k l}, ComputableInSpace k encIn encNat Bs → ComputableInSpace l encIn encNat Bs →
      ComputableInSpace (fun x => aW x (k x) (l x)) encIn encNat Bs)
    (hb : ∀ {k l}, ComputableInSpace k encIn encNat Bs → ComputableInSpace l encIn encNat Bs →
      ComputableInSpace (fun x => bW x (k x) (l x)) encIn encNat Bs)
    (hidx : ComputableInSpace idx encIn encNat Bs) :
    ComputableInSpace
      (fun x => matEntryGateCode (zeroW x) (entryW x) (V x) (W x) (aW x) (bW x) (idx x))
      encIn encGate Bs := by
  have hpp := ppSize_inSpace hV hW
  have hp := budget_natDiv hidx hW
  have hl := budget_natMod hidx hW
  have hk := budget_natDiv hp hW
  have hs := budget_natMod hp hW
  have hbr1 := budget_ite (budget_natLe hs hl)
    (binaryGate_inSpace .and (ha hk (budget_natSub hl hs)) (hb hk hs))
    (budget_const (encB := encGate) (Op.const false, []))
  have hVW := budget_natMul hV hW
  have hbr2 := sumBlockGateCode_inSpace
    (leafW := fun x j l => if j < V x * W x then entryW x + j * W x + l else zeroW x)
    hz (budget_natAdd he hpp) hVW hW
    (fun hj hl' => by
      have hw := budget_natAdd (budget_natAdd he (budget_natMul hj hW)) hl'
      simpa only [decide_eq_true_eq] using budget_ite (budget_natLt hj hVW) hw hz)
    (budget_natSub hidx hpp)
  simpa only [matEntryGateCode, decide_eq_true_eq] using
    budget_ite (budget_natLt hidx hpp) hbr1 hbr2

private theorem matMulGateCode_inSpace {n base V W idx : α → ℕ}
    {aMat bMat : α → ℕ → ℕ → ℕ → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) (hbase : ComputableInSpace base encIn encNat Bs)
    (hV : ComputableInSpace V encIn encNat Bs) (hW : ComputableInSpace W encIn encNat Bs)
    (ha : ∀ {u v l}, ComputableInSpace u encIn encNat Bs → ComputableInSpace v encIn encNat Bs →
      ComputableInSpace l encIn encNat Bs →
      ComputableInSpace (fun x => aMat x (u x) (v x) (l x)) encIn encNat Bs)
    (hb : ∀ {u v l}, ComputableInSpace u encIn encNat Bs → ComputableInSpace v encIn encNat Bs →
      ComputableInSpace l encIn encNat Bs →
      ComputableInSpace (fun x => bMat x (u x) (v x) (l x)) encIn encNat Bs)
    (hidx : ComputableInSpace idx encIn encNat Bs) :
    ComputableInSpace
      (fun x => matMulGateCode (n x) (base x) (V x) (W x) (aMat x) (bMat x) (idx x))
      encIn encGate Bs := by
  have hme := matEntrySize_inSpace hV hW
  have hpair := budget_natDiv hidx hme
  have hoff := budget_natMod hidx hme
  have hu := budget_natDiv hpair hV
  have hv := budget_natMod hpair hV
  have hentry := budget_natAdd (budget_natAdd hn hbase) (budget_natMul hpair hme)
  exact matEntryGateCode_inSpace hn hentry hV hW (ha hu) (fun hk hl => hb hk hv hl) hoff

private theorem bitAt_inSpace {T s : α → ℕ}
    (hT : ComputableInSpace T encIn encNat Bs) (hs : ComputableInSpace s encIn encNat Bs) :
    ComputableInSpace (fun x => bitAt (T x) (s x)) encIn encBool Bs :=
  budget_natEq (budget_natMod (budget_natDiv hT (twoPowMinSize_inSpace hT hs)) (budget_const 2))
    (budget_const 1)

private theorem gateCode_round_inSpace {n V T i : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) (hV : ComputableInSpace V encIn encNat Bs)
    (hT : ComputableInSpace T encIn encNat Bs) (hi : ComputableInSpace i encIn encNat Bs) :
    ComputableInSpace (fun x =>
      let W := T x + 1
      let rem := i x - roundsOffset (V x)
      let s := rem / (2 * matMulSize (V x) W)
      let inRound := rem % (2 * matMulSize (V x) W)
      if inRound < matMulSize (V x) W then
        matMulGateCode (n x) (matMulOffset (V x) W s 0) (V x) W
          (qWire (n x) (V x) W s)
          (fun u v l => if bitAt (T x) s then pWire (n x) (V x) W s u v l else idWire (n x) u v l)
          inRound
      else
        matMulGateCode (n x) (matMulOffset (V x) W s 1) (V x) W
          (pWire (n x) (V x) W s) (pWire (n x) (V x) W s) (inRound - matMulSize (V x) W))
      encIn encGate Bs := by
  have hW := budget_natAdd hT (budget_const 1)
  have hro := roundsOffset_inSpace hV
  have hmm := matMulSize_inSpace hV hW
  have h2mm := budget_natMul (budget_const 2) hmm
  have hrem := budget_natSub hi hro
  have hs := budget_natDiv hrem h2mm
  have hinR := budget_natMod hrem h2mm
  have hbit := bitAt_inSpace hT hs
  have hbrQ := matMulGateCode_inSpace
    (aMat := fun x u v l =>
      qWire (n x) (V x) (T x + 1) ((i x - roundsOffset (V x)) / (2 * matMulSize (V x) (T x + 1)))
        u v l)
    (bMat := fun x u v l =>
      if bitAt (T x) ((i x - roundsOffset (V x)) / (2 * matMulSize (V x) (T x + 1))) then
        pWire (n x) (V x) (T x + 1) ((i x - roundsOffset (V x)) / (2 * matMulSize (V x) (T x + 1)))
          u v l
      else idWire (n x) u v l)
    hn (matMulOffset_inSpace hV hW hs (budget_const 0)) hV hW
    (fun hu hv hl => qWire_inSpace hn hV hW hs hu hv hl)
    (fun hu hv hl => budget_ite hbit (pWire_inSpace hn hV hW hs hu hv hl)
      (idWire_inSpace hn hu hv hl))
    hinR
  have hbrP := matMulGateCode_inSpace
    (aMat := fun x u v l =>
      pWire (n x) (V x) (T x + 1) ((i x - roundsOffset (V x)) / (2 * matMulSize (V x) (T x + 1)))
        u v l)
    (bMat := fun x u v l =>
      pWire (n x) (V x) (T x + 1) ((i x - roundsOffset (V x)) / (2 * matMulSize (V x) (T x + 1)))
        u v l)
    hn (matMulOffset_inSpace hV hW hs (budget_const 1)) hV hW
    (fun hu hv hl => pWire_inSpace hn hV hW hs hu hv hl)
    (fun hu hv hl => pWire_inSpace hn hV hW hs hu hv hl)
    (budget_natSub hinR hmm)
  simpa only [decide_eq_true_eq] using budget_ite (budget_natLt hinR hmm) hbrQ hbrP

/-- **Linear-workspace certificate for `gateCode`**: whenever `n`, `V`, `T`, `start`, `i`, the base
matrix bit-gate generator, and the row-acceptance predicate are computable within budget `Bs`,
`gateCode` is computable within budget `Bs`. -/
theorem gateCode_inSpace {n V T start i : α → ℕ}
    {baseBitGate : ℕ → ℕ → ℕ → ℕ → Op × List ℕ} {acceptRow : ℕ → ℕ → Bool}
    (hn : ComputableInSpace n encIn encNat Bs) (hV : ComputableInSpace V encIn encNat Bs)
    (hT : ComputableInSpace T encIn encNat Bs) (hstart : ComputableInSpace start encIn encNat Bs)
    (hi : ComputableInSpace i encIn encNat Bs)
    (hbase : ComputableInSpace
      (fun x => baseBitGate (n x) ((i x - 2) / 2 / V x) ((i x - 2) / 2 % V x) ((i x - 2) % 2))
      encIn encGate Bs)
    (hacc : ∀ {j}, ComputableInSpace j encIn encNat Bs →
      ComputableInSpace (fun x => acceptRow (n x) (j x)) encIn encBool Bs) :
    ComputableInSpace
      (fun x => gateCode (n x) (V x) (T x) (baseBitGate (n x)) (acceptRow (n x)) (start x) (i x))
      encIn encGate Bs := by
  have hW := budget_natAdd hT (budget_const 1)
  have hro := roundsOffset_inSpace hV
  have hrso := rowSumOffset_inSpace hV hT
  have hth := threshIdx_inSpace hV hT
  have hbrRound := gateCode_round_inSpace hn hV hT hi
  have hszT := budget_comp_linear natSize hT
  have hbrRow := sumBlockGateCode_inSpace
    (leafW := fun x j l =>
      if j < V x ∧ acceptRow (n x) j then
        qWire (n x) (V x) (T x + 1) (Nat.size (T x)) (start x) j l
      else zeroWire (n x))
    hn (budget_natAdd hn hrso) (budget_natMul hV hW) hW
    (fun hj hl => by
      have hcond := budget_boolAnd (budget_natLt hj hV) (hacc hj)
      have hq := qWire_inSpace hn hV hW hszT hstart hj hl
      simpa only [zeroWire, Bool.and_eq_true, decide_eq_true_eq] using budget_ite hcond hq hn)
    (budget_natSub hi hrso)
  have hbrThresh := binaryGate_inSpace .or
    (rowOutWire_inSpace hn hV hT (budget_natSub hT (budget_const 1)))
    (rowOutWire_inSpace hn hV hT hT)
  simpa only [gateCode, zeroWire, decide_eq_true_eq] using
    budget_ite (budget_natEq hi (budget_const 0))
      (budget_const (encB := encGate) (Op.const false, []))
      (budget_ite (budget_natEq hi (budget_const 1))
        (budget_const (encB := encGate) (Op.const true, []))
        (budget_ite (budget_natLt hi hro) hbase
          (budget_ite (budget_natLt hi hrso) hbrRound
            (budget_ite (budget_natLt hi hth) hbrRow hbrThresh))))

end Space

end Cslib.Circuits.Boolean.IntMatPow
