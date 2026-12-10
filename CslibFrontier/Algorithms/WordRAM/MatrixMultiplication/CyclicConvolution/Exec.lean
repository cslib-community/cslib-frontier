/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Signed.Arithmetic
public import CslibFrontier.Foundations.RingTheory.CyclicIntRing.Coefficients
import CslibFrontier.Computability.GenericRAM.Signed.Fits
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Tactic.StrideOmega

/-!
# Native cyclic convolution of signed coefficient arrays

The fixed program computes each coefficient by a nested loop over two canonical signed arrays.
Addresses and length are unsigned; partner indices are computed by actual comparison and
subtraction, including wraparound; multiplication and addition use the existing signed kernels
without extending the instruction basis. Both input blocks are disjoint from the output in either
order (they may alias each other), output cells may start dirty, and every memory cell outside
the output is preserved.

This is the coefficient kernel needed by the native cyclic-ring Strassen counter in #1701;
it is not matrix multiplication or modular triangle counting by itself.

The algorithm adapts the cyclic-convolution loop in the pinned Anthropic source,
Programs/Sec3/Theorem17/Hashing/RingOps.lean, lines 174–196, at
16a5ce41304fcdaea4e0be7c132e1c361dc26da5. The encoded native implementation is original.

## Main definitions

* `program`: fixed Word-RAM program multiplying two signed cyclic coefficient arrays.
* `coefficient`, `term`: inner loop blocks for one output coefficient and one product term.
* `magnitudeBound`: natural envelope covering inputs, products, and all partial accumulators.

## Main results

* `exec`: quadratic-time correctness and memory/register framing for `program`.
* `exec_coefficient`: correctness and framing for one output coefficient.
* `exec_term`, `exec_selectPartner`: single-term and cyclic partner-index execution lemmas.
-/

public section

namespace Cslib.Algorithms.WordRAM.CyclicConvolution

open Cslib.WordRAM Cslib.WordRAM.Signed Cslib.CyclicIntRing

namespace Reg

/-- Base of the first canonical signed coefficient array. -/
abbrev inputA : Fin 32 := 9
/-- Base of the second canonical signed coefficient array. -/
abbrev inputB : Fin 32 := 10
/-- Base of the output coefficient array. -/
abbrev output : Fin 32 := 11
/-- Runtime number of coefficients. -/
abbrev length : Fin 32 := 12
/-- Current output coefficient. -/
abbrev coefficient : Fin 32 := 13
/-- Current summation index. -/
abbrev index : Fin 32 := 14
/-- Computed cyclic partner index. -/
abbrev partner : Fin 32 := 15
/-- Canonical signed partial sum. -/
abbrev accumulator : Fin 32 := 16
/-- Address-calculation scratch. -/
abbrev address : Fin 32 := 17
/-- Constant one, initialized by the program. -/
abbrev one : Fin 32 := 18

end Reg

/-- Compute the cyclic partner using unsigned arithmetic in the two disjoint cases. -/
@[expose] def selectPartner : Code .standard 32 :=
  .branch (.lt Reg.coefficient Reg.index)
    (ram[ Reg.partner ← Reg.coefficient + Reg.length;
      Reg.partner ← Reg.partner - Reg.index ])
    (ram[ Reg.partner ← Reg.coefficient - Reg.index ])

/-- Load the two actual signed coefficients at their computed addresses. -/
@[expose] def loadOperands : Code .standard 32 := ram[
  Reg.address ← Reg.inputA + Reg.index; Signed.left ← *Reg.address;
  Reg.address ← Reg.inputB + Reg.partner; Signed.right ← *Reg.address ]

/-- Compute one signed product from the actual input arrays. -/
@[expose] def productTerm : Code .standard 32 :=
  .seq selectPartner (.seq loadOperands Signed.multiply)

/-- Preserve the product as the right operand and load the partial sum as the left operand. -/
@[expose] def addArguments : Code .standard 32 := ram[
  Signed.right ← Signed.result; Signed.left ← Reg.accumulator ]

/-- Retain the new partial sum and advance the inner counter. -/
@[expose] def finishTerm : Code .standard 32 := ram[
  Reg.accumulator ← Signed.result; Reg.index ← Reg.index + Reg.one ]

/-- One real signed product followed by signed accumulation and index advancement. -/
@[expose] def term : Code .standard 32 :=
  .seq productTerm (.seq addArguments (.seq Signed.add finishTerm))

/-- Compute and store a complete coefficient, then advance the output index. -/
@[expose] def coefficient : Code .standard 32 :=
  .seq (ram[ Reg.index ← #0; Reg.accumulator ← #0 ])
    (.seq (.loop (.lt Reg.index Reg.length) term)
      (ram[ Reg.address ← Reg.output + Reg.coefficient; *Reg.address ← Reg.accumulator;
        Reg.coefficient ← Reg.coefficient + Reg.one ]))

/-- The entire coefficient multiplication uses a fixed register bank and actual nested loops. -/
@[expose] def program : Code .standard 32 :=
  .seq (ram[ Reg.coefficient ← #0; Reg.one ← #1 ])
    (.loop (.lt Reg.coefficient Reg.length) coefficient)

/-- The actual wrap comparison and both unsigned subtractions take at most three instructions. -/
theorem exec_selectPartner {w : ℕ} (x : Data 32)
    (hfit : Fits w (x.regs Reg.coefficient + x.regs Reg.length)) :
    ExecWithin w selectPartner x
      (x.set Reg.partner (subIndex (x.regs Reg.length)
        (x.regs Reg.coefficient) (x.regs Reg.index))) 3 := by
  unfold selectPartner subIndex
  wram_exec
  all_goals
    simp only [show x.regs Reg.index ≤ x.regs Reg.coefficient ↔
      ¬x.regs Reg.coefficient < x.regs Reg.index by omega, hc, not_true_eq_false,
      not_false_eq_true, ↓reduceIte, Data.set, Function.update_idem]

/-- Exactly the arithmetic scratch, cyclic partner, partial sum, address and inner counter. -/
def TermLocal (i : Fin 32) : Prop :=
  i.val < 9 ∨ i = Reg.partner ∨ i = Reg.accumulator ∨ i = Reg.address ∨ i = Reg.index

instance (i : Fin 32) : Decidable (TermLocal i) :=
  inferInstanceAs (Decidable
    (i.val < 9 ∨ i = Reg.partner ∨ i = Reg.accumulator ∨ i = Reg.address ∨ i = Reg.index))

private theorem term_preserves (i : Fin 32) :
    ¬TermLocal i → term.Preserves i := by decide +kernel +revert

/-- All index work, two loads, signed multiply/add and counter work take forty native
instructions. The memory is unchanged and every parameter register is preserved. -/
theorem exec_term {w : ℕ} (x : Data 32) (a b s : ℤ)
    (ha : GenericRAM.Signed.Fits w a) (hb : GenericRAM.Signed.Fits w b)
    (hp : GenericRAM.Signed.Fits w (a * b)) (hs : GenericRAM.Signed.Fits w s)
    (hwrap : Fits (w + 2) (x.regs Reg.coefficient + x.regs Reg.length))
    (haddrA : Fits (w + 2) (x.regs Reg.inputA + x.regs Reg.index))
    (haddrB : Fits (w + 2) (x.regs Reg.inputB +
      subIndex (x.regs Reg.length) (x.regs Reg.coefficient) (x.regs Reg.index)))
    (hnext : Fits (w + 2) (x.regs Reg.index + 1))
    (hreadA : x.mem (x.regs Reg.inputA + x.regs Reg.index) = encode a)
    (hreadB : x.mem (x.regs Reg.inputB +
      subIndex (x.regs Reg.length) (x.regs Reg.coefficient) (x.regs Reg.index)) = encode b)
    (hacc : x.regs Reg.accumulator = encode s) (hone : x.regs Reg.one = 1) :
    ∃ y, ExecWithin (w + 2) term x y 40 ∧
      y.regs Reg.accumulator = encode (s + a * b) ∧
      y.regs Reg.index = x.regs Reg.index + 1 ∧ y.mem = x.mem ∧
      ∀ i, ¬TermLocal i → y.regs i = x.regs i := by
  suffices ∃ y, ExecWithin (w + 2) term x y 40 ∧
      y.regs Reg.accumulator = encode (s + a * b) ∧
      y.regs Reg.index = x.regs Reg.index + 1 ∧ y.mem = x.mem by
    obtain ⟨y, hall, hacc', hidx', hmem'⟩ := this
    exact ⟨y, hall, hacc', hidx', hmem', fun i hi => hall.regs_eq (term_preserves i hi)⟩
  apply WP.exists_execWithin
  unfold term productTerm loadOperands addArguments finishTerm
  wram_call (exec_selectPartner x hwrap)
  wram_exec * [hreadA, hreadB]
  wram_call (Signed.exec_multiply (r := 23) ha hb hp _ (by wram_simp) (by wram_simp))
    with v ⟨hvresult, hvmem, _⟩
  have hvres : v.regs Signed.result = encode (a * b) := hvresult
  wram_exec *
  wram_call (Signed.exec_add (r := 23) hs hp _ (by wram_simp) (by wram_simp))
    with t ⟨htresult, htmem, _⟩
  have htres : t.regs Signed.result = encode (s + a * b) := htresult
  wram_exec *
  wram_simp * [htmem, hvmem]

section
/-- A natural envelope for both input coefficients, products and every partial accumulator. -/
@[expose] def magnitudeBound (p A B : ℕ) : ℕ := A + B + (p + 1) * (A * B) + 1

attribute [local wram_arith] magnitudeBound

/-- The envelope bounds the first input magnitude. -/
theorem le_magnitudeBound_left (p A B : ℕ) : A ≤ magnitudeBound p A B := by stride_omega

/-- The envelope bounds the second input magnitude. -/
theorem le_magnitudeBound_right (p A B : ℕ) : B ≤ magnitudeBound p A B := by stride_omega

private theorem product_le_bound (p A B : ℕ) : A * B ≤ magnitudeBound p A B := by stride_omega

private theorem partial_le_bound {p r k A B : ℕ} {u v : ℕ → ℤ}
    (hr : r < p) (hk : k ≤ p)
    (hu : ∀ i < p, (u i).natAbs ≤ A) (hv : ∀ i < p, (v i).natAbs ≤ B) :
    (partialConvolution p u v r k).natAbs ≤ magnitudeBound p A B := by
  have h := partialConvolution_natAbs_le hr hk hu hv
  stride_omega

/-- Compute the entire coefficient from the actual signed arrays. The bound includes the
initialization, every indexed product/addition, all loop control and the final store/increment.
The output may alias an input for this single coefficient: the store follows every read. -/
theorem exec_coefficient {w p r A B : ℕ} (x : Data 32) (u v : ℕ → ℤ)
    (hlen : x.regs Reg.length = p) (hrow : x.regs Reg.coefficient = r) (hr : r < p)
    (hone : x.regs Reg.one = 1)
    (hbound : GenericRAM.Signed.Fits w (magnitudeBound p A B : ℤ))
    (hu : ∀ i < p, (u i).natAbs ≤ A) (hv : ∀ i < p, (v i).natAbs ≤ B)
    (hA : ∀ i < p, x.mem (x.regs Reg.inputA + i) = encode (u i))
    (hB : ∀ i < p, x.mem (x.regs Reg.inputB + i) = encode (v i))
    (h2p : Fits (w + 2) (2 * p))
    (ha : Fits (w + 2) (x.regs Reg.inputA + p))
    (hb : Fits (w + 2) (x.regs Reg.inputB + p))
    (hout : Fits (w + 2) (x.regs Reg.output + r)) :
    ∃ y, ExecWithin (w + 2) coefficient x y (42 * p + 7) ∧
      y.regs Reg.coefficient = r + 1 ∧
      y.mem = Function.update x.mem (x.regs Reg.output + r) (encode (convolution p u v r)) ∧
      ∀ i, 9 ≤ i.val ∧ (i.val ≤ 12 ∨ 18 ≤ i.val) → y.regs i = x.regs i := by
  wram_exec [coefficient]
  wram_loop_count
    (fun j y => y.regs Reg.accumulator = encode (partialConvolution p u v r j) ∧ y.mem = x.mem)
    limit p cost 40 [hlen]
  · simp [encode]
  · intro i hlt vr m hi ⟨hacc, hmem⟩
    let j := subIndex p r i
    have hj : j < p := subIndex_lt hr hlt
    have huf : GenericRAM.Signed.Fits w (u i) :=
      hbound.of_natAbs_le ((hu i hlt).trans (le_magnitudeBound_left p A B))
    have hvf : GenericRAM.Signed.Fits w (v j) :=
      hbound.of_natAbs_le ((hv j hj).trans (le_magnitudeBound_right p A B))
    have hpf : GenericRAM.Signed.Fits w (u i * v j) := hbound.of_natAbs_le (by
      rw [Int.natAbs_mul]
      exact (Nat.mul_le_mul (hu i hlt) (hv j hj)).trans (product_le_bound p A B))
    have hsf : GenericRAM.Signed.Fits w (partialConvolution p u v r i) :=
      hbound.of_natAbs_le (partial_le_bound hr hlt.le hu hv)
    wram_call (exec_term _ (u i) (v j) (partialConvolution p u v r i) huf hvf hpf hsf
        (by
          wram_simp [hlen]
          fits)
        (by
          wram_simp [hi]
          fits)
        (by
          wram_simp [hlen, hrow, hi]
          fits [hj])
        (by
          wram_simp [hlen]
          fits)
        (by wram_simp [hi, hmem, hA i hlt])
        (by wram_simp [hlen, hrow, hi, hmem, j, hB j hj])
        (by wram_simp [hacc]) (by wram_simp [hone]))
      with z ⟨hzacc, hzi, hzmem, _⟩
    exact ⟨le_rfl, by wram_simp [hzi, hi], partialConvolution_succ .. ▸ hzacc,
      by wram_simp [hzmem, hmem]⟩
  · intro vr m _ ⟨hacc, hmem⟩
    have hza : vr Reg.accumulator = encode (convolution p u v r) := by
      simpa only [convolution] using hacc
    wram_exec * [hrow, hone, hza, hout]
    refine ⟨by wram_simp, by wram_simp [hmem], fun i hi => ?_⟩
    have hp : term.Preserves i := by
      revert i hi
      decide +kernel
    have hne : i ≠ Reg.index ∧ i ≠ Reg.accumulator ∧ i ≠ Reg.address ∧ i ≠ Reg.coefficient := by
      revert i hi
      decide +kernel
    wram_simp [Data.havoc_regs_of_preserves hp, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2]
end

/-- Multiply two actual signed coefficient arrays in quadratic native time. Both source
blocks and all memory outside the output are preserved; no zeroed scratch is required.
The bound excludes the final halt. -/
theorem exec {w p A B : ℕ} (x : Data 32) (u v : ℕ → ℤ)
    (hlen : x.regs Reg.length = p)
    (hbound : GenericRAM.Signed.Fits w (magnitudeBound p A B : ℤ))
    (hu : ∀ i < p, (u i).natAbs ≤ A) (hv : ∀ i < p, (v i).natAbs ≤ B)
    (hA : ∀ i < p, x.mem (x.regs Reg.inputA + i) = encode (u i))
    (hB : ∀ i < p, x.mem (x.regs Reg.inputB + i) = encode (v i))
    (h2p : Fits (w + 2) (2 * p))
    (ha : Fits (w + 2) (x.regs Reg.inputA + p))
    (hb : Fits (w + 2) (x.regs Reg.inputB + p))
    (hout : Fits (w + 2) (x.regs Reg.output + p))
    (hdisjA : x.regs Reg.inputA + p ≤ x.regs Reg.output ∨
      x.regs Reg.output + p ≤ x.regs Reg.inputA)
    (hdisjB : x.regs Reg.inputB + p ≤ x.regs Reg.output ∨
      x.regs Reg.output + p ≤ x.regs Reg.inputB) :
    ∃ y, ExecWithin (w + 2) program x y (42 * p * p + 9 * p + 4) ∧
      (∀ r < p, y.mem (x.regs Reg.output + r) = encode (convolution p u v r)) ∧
      (∀ a, a < x.regs Reg.output ∨ x.regs Reg.output + p ≤ a → y.mem a = x.mem a) ∧
      ∀ i, (9 ≤ i.val ∧ i.val ≤ 12) ∨ 19 ≤ i.val → y.regs i = x.regs i := by
  have h1 : Fits (w + 2) 1 := (show Fits 2 1 from by decide).mono (by omega)
  wram_exec [program, h1]
  wram_loop_count
    (fun j y =>
      (∀ r < j, y.mem (x.regs Reg.output + r) = encode (convolution p u v r)) ∧
      ∀ a, ¬(x.regs Reg.output ≤ a ∧ a < x.regs Reg.output + j) → y.mem a = x.mem a)
    limit p cost (42 * p + 7) [hlen]
  · intro j hlt vr m hj ⟨hvalues, hframe⟩
    have readA (i : ℕ) (hip : i < p) : m (x.regs Reg.inputA + i) = encode (u i) := by
      rw [hframe _ (by omega)]
      exact hA i hip
    have readB (i : ℕ) (hip : i < p) : m (x.regs Reg.inputB + i) = encode (v i) := by
      rw [hframe _ (by omega)]
      exact hB i hip
    wram_call (exec_coefficient _ u v (by wram_simp [hlen]) (by wram_simp [hj]) hlt (by wram_simp)
        hbound hu hv
        (fun i hi => by wram_simp [readA i hi]) (fun i hi => by wram_simp [readB i hi]) h2p
        (by wram_simp; exact ha) (by wram_simp; exact hb)
        (by wram_simp; exact hout.of_le (by omega)))
      with z ⟨hzrow, hzmem, _⟩
    wram_simp at hzmem
    exact ⟨le_rfl, hzrow, prefix_write_step (e := fun r => encode (convolution p u v r))
      hvalues hframe hzmem⟩
  · intro vr m _ ⟨hvalues, hframe⟩
    refine ⟨by nlinarith, hvalues, fun a ha' => hframe a (by omega), fun i hi => ?_⟩
    have hp : coefficient.Preserves i := by
      revert i hi
      decide +kernel
    have hne : i ≠ Reg.coefficient ∧ i ≠ Reg.one := by
      revert i hi
      decide +kernel
    wram_simp [Data.havoc_regs_of_preserves hp, hne.1, hne.2]

end Cslib.Algorithms.WordRAM.CyclicConvolution
