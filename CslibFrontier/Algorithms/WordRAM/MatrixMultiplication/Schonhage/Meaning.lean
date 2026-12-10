/-
Copyright (c) 2026 Anthropic, PBC, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.CoordinateTransform
public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Full
public import CslibFrontier.Computability.WordRAM.Copy
public import CslibFrontier.Computability.WordRAM.Signed.Arithmetic
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import Mathlib.Tactic.Ring

/-!
# Native shared tensor encoding: program, stage execution and meaning

The two fixed programs use unsigned addresses and counters, and sign-and-magnitude encoded
integer entries. Address 1 holds the depth; the `7^L` encoded entries begin at address 2.
The ordinary `State.init` length header is at address 0. Output and scratch are consecutive
blocks of `10^L` cells immediately after the input. Each coordinate transform reads the
previous stage and writes the other buffer. No initialization of unread scratch is needed.
A final charged copy puts the result in the first buffer, also at depth zero.

This module defines the digit dictionaries, fixed native code, form/cell/stage execution
bounds, and the agreement between the flat mixed-radix coordinate transform and the public
`encodingL`/`encodingR` semantics.

## Main definitions

* `Encoding.program`: fixed native code for either coefficient table.
* `Encoding.input`: concrete input for `State.init`, including the depth header.
* `Encoding.outputBase`, `Encoding.scratchBase`: disjoint output and scratch blocks.
* `Encoding.leafIndex`: the numbered output position of a term string.

## Main results

* `Encoding.exec_summand`: a coefficient in `{0, 1, -1}` takes at most 23 instructions.
* `Encoding.exec_cell`: charged index arithmetic, coefficient dispatch, signed linear form,
  output store and counter increment for one cell of a shared coordinate transform.
* `Encoding.exec_cells`: all cells in one shared coordinate transform, preserving the input
  and every memory cell outside the destination block.
* `Encoding.value_final_left`, `Encoding.value_final_right`: unchanged public encoding semantics.
* `Encoding.stageResult_value`: agreement of one native stage with the shared coordinate transform.

## References

The coordinate transform is a new iterative implementation of the linear forms in
[AlmanWilliams2026, Section 2.4.1]. The coefficients and mathematical encoding are selectively
adapted from Anthropic's formal-math revision `16a5ce41304fcdaea4e0be7c132e1c361dc26da5`,
[`Step`](https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/3sum-apsp/ThreeSumApsp/Programs/Sec2/Theorem5/Encode/Step.lean)
and [`Recursion`](https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/3sum-apsp/ThreeSumApsp/Programs/Sec2/Theorem5/Encode/Recursion.lean). The source's
recursive machine and execution semantics are not used.
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Encoding

open Cslib.WordRAM Cslib.WordRAM.Signed
open Cslib.Algorithms.MatrixMultiplication.Schonhage

/-! ### Digit dictionaries, layout and native encoder program -/

/-- Seven variable digits: the three outer variables, then the four inner variables. -/
def leftAt (s : Fin 7) : LeftVar :=
  if h : s.val < 3 then .x ⟨s.val, h⟩
  else .p ⟨(s.val - 3) / 2, by omega⟩ ⟨(s.val - 3) % 2, Nat.mod_lt _ (by decide)⟩

/-- Right-variable digits use the same order as the left-variable digits. -/
def rightAt (s : Fin 7) : RightVar :=
  if h : s.val < 3 then .y ⟨s.val, h⟩
  else .q ⟨(s.val - 3) / 2, by omega⟩ ⟨(s.val - 3) % 2, Nat.mod_lt _ (by decide)⟩

/-- Row-major order on the nine `P` terms, followed by `P0`. -/
def termAt (t : Fin 10) : Term :=
  if h : t.val < 9 then .P ⟨t.val / 3, by omega⟩ ⟨t.val % 3, Nat.mod_lt _ (by decide)⟩
  else .P0

/-- Executable flat address digits for the seven left variables. `LeftVar.equiv` instead
exposes their mathematical sum carrier `Fin 3 ⊕ (Fin 2 × Fin 2)`. This dictionary gives a
single `Fin 7` digit for each variable, for the native array layout. -/
def leftDigits : Fin 7 ≃ LeftVar where
  toFun := leftAt
  invFun
    | .x i => ⟨i.val, by omega⟩
    | .p i j => ⟨3 + 2 * i.val + j.val, by omega⟩
  left_inv := by decide
  right_inv := by decide

/-- Executable flat address digits for the seven right variables. `RightVar.equiv` instead
exposes their mathematical sum carrier `Fin 3 ⊕ (Fin 2 × Fin 2)`. This dictionary gives a
single `Fin 7` digit for each variable, in the same order as `leftDigits`. -/
def rightDigits : Fin 7 ≃ RightVar where
  toFun := rightAt
  invFun
    | .y j => ⟨j.val, by omega⟩
    | .q i j => ⟨3 + 2 * i.val + j.val, by omega⟩
  left_inv := by decide
  right_inv := by decide

/-- Executable flat address digits for all ten terms. `Term.equiv` instead exposes their
mathematical carrier `Option (Fin 3 × Fin 3)`. The native dictionary uses `Fin 10`, with
row-major `P i j` at digit `3*i+j` and `P0` at digit 9. -/
def termDigits : Fin 10 ≃ Term where
  toFun := termAt
  invFun
    | .P i j => ⟨3 * i.val + j.val, by omega⟩
    | .P0 => 9
  left_inv := by decide
  right_inv := by decide

/-- The left and right coefficient tables, with digits made explicit. -/
def coefficients (rightSide : Bool) (t : Fin 10) (s : Fin 7) : ℤ :=
  if rightSide then psi (termAt t) (rightAt s) else phi (termAt t) (leftAt s)

/-- Every actual coefficient is zero, one or minus one. -/
theorem coefficients_values (side : Bool) (t : Fin 10) (s : Fin 7) :
    coefficients side t s = 0 ∨ coefficients side t s = 1 ∨ coefficients side t s = -1 := by
  decide +revert

/-- The input block ends where the output block begins. -/
def outputBase (L : ℕ) : ℕ := 2 + 7 ^ L

/-- The scratch block immediately follows the entire output block. -/
def scratchBase (L : ℕ) : ℕ := outputBase L + 10 ^ L

/-- Concrete input: depth header followed by the signed input entries in flat order.
The caller encodes each integer with `Signed.encode` before passing the list to `State.init`.
The native unsigned length header is installed by `State.init` itself. -/
def input (L : ℕ) (a : Fin (7 ^ L) → ℤ) : List ℕ :=
  L :: List.ofFn (fun i => encode (a i))

/-- The concrete left-array input, using Mathlib's base-seven string numbering. -/
def inputL {L : ℕ} (a : LeftStr L → ℤ) : List ℕ :=
  input L fun i => a fun ℓ => leftAt (finFunctionFinEquiv.symm i ℓ)

/-- The concrete right-array input, in exactly the same flat memory layout. -/
def inputR {L : ℕ} (a : RightStr L → ℤ) : List ℕ :=
  input L fun i => a fun ℓ => rightAt (finFunctionFinEquiv.symm i ℓ)

/-- All thirty-two registers are fixed independently of depth and width. Registers 0–8
are precisely the existing signed-arithmetic workspace. -/
abbrev depth : Fin 32 := 9
@[inherit_doc depth] abbrev inputSize : Fin 32 := 10
@[inherit_doc depth] abbrev capacity : Fin 32 := 11
@[inherit_doc depth] abbrev src : Fin 32 := 12
@[inherit_doc depth] abbrev dst : Fin 32 := 13
@[inherit_doc depth] abbrev output : Fin 32 := 14
@[inherit_doc depth] abbrev scratch : Fin 32 := 15
@[inherit_doc depth] abbrev stride : Fin 32 := 16
@[inherit_doc depth] abbrev prefixes : Fin 32 := 17
@[inherit_doc depth] abbrev stage : Fin 32 := 18
@[inherit_doc depth] abbrev cell : Fin 32 := 19
@[inherit_doc depth] abbrev block : Fin 32 := 20
@[inherit_doc depth] abbrev term : Fin 32 := 21
@[inherit_doc depth] abbrev suffix : Fin 32 := 22
@[inherit_doc depth] abbrev address : Fin 32 := 23
@[inherit_doc depth] abbrev accumulator : Fin 32 := 24
@[inherit_doc depth] abbrev one : Fin 32 := 25
@[inherit_doc depth] abbrev seven : Fin 32 := 26
@[inherit_doc depth] abbrev ten : Fin 32 := 27
@[inherit_doc depth] abbrev group : Fin 32 := 28
@[inherit_doc depth] abbrev temporary : Fin 32 := 29
@[inherit_doc depth] abbrev stageSize : Fin 32 := 30

/-- One coefficient in `{0, 1, -1}` times one array entry. Zero coefficients cause no load.
Nonzero coefficients use the proved native signed addition or subtraction block. -/
def summand (s : Fin 7) (c : ℤ) : Code .standard 32 :=
  if c = 0 then ram[ accumulator ← accumulator ]
  else .seq (ram[
    temporary ← #s.val;
    address ← temporary * stride; address ← group + address;
    right ← *address; left ← accumulator ])
    (.seq (if c = 1 then add else subtract) (ram[ accumulator ← result ]))

/-- A finite unrolling of the seven coefficients. This recursion constructs code; it does
not recurse on the input depth. -/
def sumCode : List (Fin 7 × ℤ) → Code .standard 32
  | [] => ram[ accumulator ← accumulator ]
  | (s, c) :: rest => .seq (summand s c) (sumCode rest)

/-- One linear form, including accumulator initialization. -/
def form (side : Bool) (t : Fin 10) : Code .standard 32 :=
  .seq (ram[ accumulator ← #0 ])
    (sumCode (List.ofFn fun s => (s, coefficients side t s)))

/-- A fixed finite dispatch on the ten possible term digits. -/
def dispatch (side : Bool) : List (Fin 10) → Code .standard 32
  | [] => ram[ accumulator ← #0 ]
  | t :: rest => ram[
      temporary ← #t.val;
      if term = temporary then [ ⟪form side t⟫ ] else [ ⟪dispatch side rest⟫ ] ]

/-- Decode one flat output index into its mixed-radix coordinates and source group. -/
def cellSetup : Code .standard 32 := ram[
  temporary ← ten * stride;
  block ← cell / temporary;
  term ← cell / stride; term ← term % ten;
  suffix ← cell % stride;
  group ← block * seven; group ← group * stride;
  group ← group + suffix; group ← src + group ]

/-- Store the computed entry and advance the flat index. -/
def cellFinish : Code .standard 32 := ram[
  address ← dst + cell; *address ← accumulator;
  cell ← cell + one ]

/-- One output cell. The flat index is `(prefix * 10 + term) * stride + suffix`;
its seven source addresses are `(prefix * 7 + s) * stride + suffix`. -/
def cellBody (side : Bool) : Code .standard 32 :=
  .seq cellSetup (.seq (dispatch side (List.finRange 10)) cellFinish)

/-- Divide the suffix stride and compute the next stage size. -/
def stageHead : Code .standard 32 := ram[
  stride ← stride / seven;
  stageSize ← prefixes * ten; stageSize ← stageSize * stride;
  cell ← #0 ]

/-- Alternate the two buffers and advance the prefix and stage counters. -/
def stageTail : Code .standard 32 := ram[
  src ← dst;
  if dst = output then [ dst ← scratch ] else [ dst ← output ];
  prefixes ← prefixes * ten; stage ← stage + one ]

/-- Transform the next coordinate, then alternate the output buffers. -/
def stageBody (side : Bool) : Code .standard 32 :=
  .seq stageHead (.seq (.loop (.lt cell stageSize) (cellBody side)) stageTail)

/-- Load the actual depth header and initialize the power counters. -/
def setupHead : Code .standard 32 := ram[
  one ← #1; seven ← #7; ten ← #10;
  address ← #1; depth ← *address;
  inputSize ← #1; capacity ← #1; stage ← #0 ]

/-- One multiplication by each radix and one counter increment. Computing `7^L` and `10^L`
simultaneously in a single `stage < depth` loop charges `5 * L + 18` setup instructions and
shares one counter register, whereas two sequential `WordRAM.Power.program` loops would
duplicate the loop control and counter reset. -/
def powerBody : Code .standard 32 := ram[
  inputSize ← inputSize * seven; capacity ← capacity * ten; stage ← stage + one ]

/-- Compute the concrete buffer addresses from the powers and initialize the first stage. -/
def setupTail : Code .standard 32 := ram[
  temporary ← #2; output ← temporary + inputSize; scratch ← output + capacity;
  src ← #2; dst ← output; stride ← inputSize; prefixes ← #1; stage ← #0 ]

/-- Read the depth and compute both powers in a charged native loop. -/
def setup : Code .standard 32 :=
  .seq setupHead (.seq (.loop (.lt stage depth) powerBody) setupTail)

/-- Reuse the existing seven-register array copy inside the encoder's register file. -/
def copyRegisters : Fin 7 → Fin 32 := ![src, output, capacity, cell, address, accumulator, one]

/-- The seven copy registers are distinct. -/
theorem copyRegisters_injective : Function.Injective copyRegisters := by decide

/-- A charged copy into the fixed output block, permitting disjoint blocks in either order
or identical source and destination. -/
def copyOut : Code .standard 32 := ArrayCopy.program.rename copyRegisters

/-- The complete fixed native encoder, excluding its final halt. The returned `output`
register identifies the first output cell; the `capacity` register holds its length. -/
def program (side : Bool) : Code .standard 32 := ram[
  ⟪setup⟫;
  while stage < depth do [ ⟪stageBody side⟫ ];
  ⟪copyOut⟫ ]

/-- The code performs no word-width queries. -/
theorem program_readsWidth (side : Bool) : ¬(program side).ReadsWidth := by
  cases side <;> decide

/-! ### Native execution of the encoding forms -/

/-- Registers outside the signed workspace and the form's three local registers. -/
def FormFrame (x y : Data 32) : Prop :=
  y.mem = x.mem ∧ ∀ i, 9 ≤ i.val → i ≠ address → i ≠ accumulator → i ≠ temporary →
    y.regs i = x.regs i

/-- Form frames compose without changing any memory cell. -/
theorem FormFrame.trans {x y z : Data 32} (hxy : FormFrame x y) (hyz : FormFrame y z) :
    FormFrame x z :=
  ⟨hyz.1.trans hxy.1, fun i hi ha hc ht =>
    (hyz.2 i hi ha hc ht).trans (hxy.2 i hi ha hc ht)⟩

private theorem fits_of_abs_lt {w : ℕ} (hw : 0 < w) {a : ℤ}
    (ha : |a| < (2 : ℤ) ^ (w - 1)) : GenericRAM.Signed.Fits w a := by
  have h := abs_lt.mp ha
  exact ⟨hw, h.1.le, h.2⟩

/-- A single coefficient is executed by real loads and signed arithmetic. The seven address
computations fit whenever the one-past-end address fits. The two operands must fit the signed
source range; the sum itself may use the two extra target bits supplied by the arithmetic block. -/
theorem exec_summand {w : ℕ} (x : Data 32) (s : Fin 7) (c a v : ℤ) (base n : ℕ)
    (hc : c = 0 ∨ c = 1 ∨ c = -1)
    (hacc : x.regs accumulator = encode a) (hbase : x.regs group = base)
    (hn : x.regs stride = n) (hmem : x.mem (base + s.val * n) = encode v)
    (ha : GenericRAM.Signed.Fits w a) (hv : GenericRAM.Signed.Fits w v)
    (haddr : Fits (w + 2) (base + 7 * n)) (hseven : Fits (w + 2) 7) :
    ∃ y, ExecWithin (w + 2) (summand s c) x y 23 ∧
      y.regs accumulator = encode (a + c * v) ∧ FormFrame x y := by
  have hmul : Fits (w + 2) (s.val * n) := haddr.of_le (by nlinarith [s.isLt])
  have hsum : Fits (w + 2) (base + s.val * n) := haddr.of_le (by nlinarith [s.isLt])
  rcases hc with rfl | rfl | rfl
  · unfold summand
    simp only [↓reduceIte]
    wram_exec [hacc]
    exact ⟨by wram_simp; simp, rfl, fun i _ _ hi _ => by wram_simp⟩
  · unfold summand
    simp only [show ¬(1 : ℤ) = 0 by decide, ↓reduceIte]
    wram_exec [hn, hbase, hacc, hmem, hmul, hsum]
    wram_call (exec_add ha hv _ (by wram_simp) (by wram_simp)) with y ⟨hyr, hym, hyreg⟩
    wram_exec [hyr]
    refine ⟨by wram_simp; simp [GenericRAM.Signed.Arithmetic.eval], hym, fun i hi hia hic hit => ?_⟩
    wram_simp
    rw [hyreg i (Or.inr hi)]
    wram_simp
  · unfold summand
    simp only [show ¬(-1 : ℤ) = 0 by decide, show ¬(-1 : ℤ) = 1 by decide, ↓reduceIte]
    wram_exec [hn, hbase, hacc, hmem, hmul, hsum]
    wram_call (exec_subtract ha hv _ (by wram_simp) (by wram_simp)) with y ⟨hyr, hym, hyreg⟩
    wram_exec [hyr]
    refine ⟨by wram_simp; simp [GenericRAM.Signed.Arithmetic.eval, sub_eq_add_neg], hym,
      fun i hi hia hic hit => ?_⟩
    wram_simp
    rw [hyreg i (Or.inr hi)]
    wram_simp

/-- Execute any finite list of the fixed digit/coefficients. Partial sums are bounded by
`|a| + length * B`; the theorem derives each arithmetic operand's fit from that inequality. -/
theorem exec_sumCode {w : ℕ} (hw : 0 < w) (pairs : List (Fin 7 × ℤ))
    (x : Data 32) (a B : ℤ) (base n : ℕ) (v : Fin 7 → ℤ)
    (hc : ∀ sc ∈ pairs, sc.2 = 0 ∨ sc.2 = 1 ∨ sc.2 = -1)
    (hacc : x.regs accumulator = encode a) (hbase : x.regs group = base)
    (hn : x.regs stride = n) (hmem : ∀ s, x.mem (base + s.val * n) = encode (v s))
    (hB : 0 ≤ B) (hv : ∀ s, |v s| ≤ B) (hfitB : B < (2 : ℤ) ^ (w - 1))
    (hfit : |a| + pairs.length * B < (2 : ℤ) ^ (w - 1))
    (haddr : Fits (w + 2) (base + 7 * n)) (hseven : Fits (w + 2) 7) :
    ∃ y, ExecWithin (w + 2) (sumCode pairs) x y (23 * pairs.length + 1) ∧
      y.regs accumulator = encode (a + (pairs.map fun sc => sc.2 * v sc.1).sum) ∧
      FormFrame x y := by
  induction pairs generalizing x a with
  | nil =>
    wram_exec [sumCode, hacc]
    exact ⟨by wram_simp; simp, rfl, fun i _ _ hi _ => by wram_simp⟩
  | cons sc rest ih =>
    obtain ⟨s, c⟩ := sc
    have hc0 := hc (s, c) (by simp)
    have hcv : |c * v s| ≤ B := by
      rcases hc0 with rfl | rfl | rfl <;> simpa using (by first | exact hB | exact hv s)
    have ha : GenericRAM.Signed.Fits w a :=
      fits_of_abs_lt hw (by have := abs_nonneg a; simp only [List.length_cons,
        Nat.cast_add, Nat.cast_one] at hfit; nlinarith [Nat.cast_nonneg (α := ℤ) rest.length])
    have hvs := fits_of_abs_lt hw ((hv s).trans_lt hfitB)
    have hfit' : |a + c * v s| + rest.length * B < (2 : ℤ) ^ (w - 1) := by
      have ht := abs_add_le a (c * v s)
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hfit
      nlinarith
    refine WP.exists_execWithin ?_
    unfold sumCode
    wram_call (exec_summand x s c a (v s) base n hc0 hacc hbase hn (hmem s) ha hvs haddr hseven)
      with y ⟨hyacc, hym, hyr⟩
    wram_call (ih y (a + c * v s) (fun sc hsc => hc sc (by simp [hsc])) hyacc (by regs_frame)
      (by regs_frame) (fun s => by rw [hym]; exact hmem s) hfit') with z ⟨hzacc, hzframe⟩
    refine ⟨by simp only [List.length_cons]; omega, ?_, FormFrame.trans ⟨hym, hyr⟩ hzframe⟩
    simpa only [List.map_cons, List.sum_cons, add_assoc] using hzacc

/-- A complete coefficient row, including initialization, costs at most 163 instructions.
All seven entries have absolute value at most `B`, so every partial sum has magnitude at
most `7B`; this ordinary explicit width condition is sufficient for every signed operation. -/
theorem exec_form {w : ℕ} (hw : 0 < w) (side : Bool) (t : Fin 10)
    (x : Data 32) (B : ℤ) (base n : ℕ) (v : Fin 7 → ℤ)
    (hbase : x.regs group = base) (hn : x.regs stride = n)
    (hmem : ∀ s, x.mem (base + s.val * n) = encode (v s))
    (hB : 0 ≤ B) (hv : ∀ s, |v s| ≤ B) (hfit : 7 * B < (2 : ℤ) ^ (w - 1))
    (haddr : Fits (w + 2) (base + 7 * n)) (hseven : Fits (w + 2) 7) :
    ∃ y, ExecWithin (w + 2) (form side t) x y 163 ∧
      y.regs accumulator = encode (∑ s, coefficients side t s * v s) ∧ FormFrame x y := by
  wram_exec [form]
  wram_call (exec_sumCode hw (List.ofFn fun s => (s, coefficients side t s)) _ 0 B base n v
    (by intro sc hsc; obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hsc; exact coefficients_values side t s)
    (by wram_simp; rfl) (by wram_simp [hbase]) (by wram_simp [hn]) hmem
    hB hv (by linarith) (by simpa using hfit) haddr hseven) with y ⟨hacc, hym, hyr⟩
  simp only [List.length_ofFn]
  refine ⟨by omega, ?_, hym, fun i hi hia hic hit => ?_⟩
  · simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_apply, zero_add] using hacc
  · rw [hyr i hi hia hic hit]
    wram_simp

/-- The finite term dispatch costs at most three instructions per inspected row in addition
to the row's 163-instruction bound. All ten forms share the same native register file. -/
theorem exec_dispatch {w : ℕ} (hw : 0 < w) (side : Bool) (rows : List (Fin 10))
    (t : Fin 10) (ht : t ∈ rows) (x : Data 32) (B : ℤ) (base n : ℕ) (v : Fin 7 → ℤ)
    (hterm : x.regs term = t.val) (hbase : x.regs group = base) (hn : x.regs stride = n)
    (hmem : ∀ s, x.mem (base + s.val * n) = encode (v s))
    (hB : 0 ≤ B) (hv : ∀ s, |v s| ≤ B) (hfit : 7 * B < (2 : ℤ) ^ (w - 1))
    (haddr : Fits (w + 2) (base + 7 * n)) (hten : Fits (w + 2) 10) :
    ∃ y, ExecWithin (w + 2) (dispatch side rows) x y (3 * rows.length + 163) ∧
      y.regs accumulator = encode (∑ s, coefficients side t s * v s) ∧ FormFrame x y := by
  induction rows generalizing x with
  | nil => simp at ht
  | cons q rest ih =>
    have hqfit : Fits (w + 2) q.val := hten.of_le (by omega)
    wram_exec [dispatch, hterm, hqfit]
    · have hqt : t = q := Fin.ext hc
      subst hqt
      wram_call (exec_form hw side t _ B base n v (by wram_simp [hbase]) (by wram_simp [hn])
        hmem hB hv hfit haddr (hten.of_le (by decide))) with y ⟨hacc, hym, hyr⟩
      refine ⟨by simp only [List.length_cons]; omega, hacc, hym, fun i hi hia hic hit => ?_⟩
      rw [hyr i hi hia hic hit]
      wram_simp
    · have htrest : t ∈ rest :=
        (List.mem_cons.mp ht).resolve_left (fun h => hc (congrArg Fin.val h))
      wram_call (ih htrest _ (by wram_simp [hterm]) (by wram_simp [hbase]) (by wram_simp [hn])
        hmem) with y ⟨hacc, hym, hyr⟩
      refine ⟨by simp only [List.length_cons]; omega, hacc, hym, fun i hi hia hic hit => ?_⟩
      rw [hyr i hi hia hic hit]
      wram_simp

/-! ### Native mixed-radix encoding cell and stage loop -/

/-- The registers modified by a cell, apart from the nine signed-arithmetic scratch registers. -/
def CellLocal (i : Fin 32) : Prop :=
  i = cell ∨ i = block ∨ i = term ∨ i = suffix ∨ i = address ∨
    i = accumulator ∨ i = group ∨ i = temporary

instance (i : Fin 32) : Decidable (CellLocal i) :=
  inferInstanceAs (Decidable (i = cell ∨ i = block ∨ i = term ∨ i = suffix ∨
    i = address ∨ i = accumulator ∨ i = group ∨ i = temporary))

/-- One output entry, with all index arithmetic and the counter increment charged. A single
ordinary explicit natural-number bound covers the addresses and index products; no fit
condition is imposed on an unspecified intermediate machine state. -/
theorem exec_cell {w : ℕ} (hw : 0 < w) (side : Bool) (x : Data 32)
    (P n s d i : ℕ) (hP : 0 < P) (hnpos : 0 < n) (hi : i < 10 * P * n)
    (hsrc : x.regs src = s) (hdst : x.regs dst = d) (hcell : x.regs cell = i)
    (hn : x.regs stride = n) (hseven : x.regs seven = 7)
    (hten : x.regs ten = 10) (hone : x.regs one = 1)
    (v : Fin 7 → ℤ) (B : ℤ) (hB : 0 ≤ B) (hv : ∀ a, |v a| ≤ B)
    (hmem : ∀ a, x.mem (s + (i / (10 * n) * 7 + a.val) * n + i % n) = encode (v a))
    (hval : 7 * B < (2 : ℤ) ^ (w - 1))
    (haddr : Fits (w + 2) (s + d + 64 + 64 * P * n)) :
    ∃ y, ExecWithin (w + 2) (cellBody side) x y 205 ∧
      y.mem = Function.update x.mem (d + i)
        (encode (∑ a, coefficients side ⟨i / n % 10, Nat.mod_lt _ (by decide)⟩ a * v a)) ∧
      y.regs cell = i + 1 ∧
      (∀ a, 9 ≤ a.val → ¬CellLocal a → y.regs a = x.regs a) := by
  let p := i / (10 * n)
  let t : Fin 10 := ⟨i / n % 10, Nat.mod_lt _ (by decide)⟩
  let r := i % n
  have hp : p < P := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 10 * n)).mpr
    nlinarith only [hi]
  have hr : r < n := Nat.mod_lt _ hnpos
  have hzmem (a : Fin 7) : x.mem (s + (p * 7 * n + r) + a.val * n) = encode (v a) := by
    have hidx : s + (p * 7 * n + r) + a.val * n = s + (p * 7 + a.val) * n + r := by ring
    simpa only [hidx] using hmem a
  refine WP.exists_execWithin ?_
  unfold cellBody cellSetup cellFinish
  wram_exec [hsrc, hcell, hn, hseven, hten]
  wram_call (exec_dispatch hw side (List.finRange 10) t (List.mem_finRange _) _ B
    (s + (p * 7 * n + r)) n v (by wram_simp; rfl) (by wram_simp; rfl) (by wram_simp [hn]) hzmem
    hB hv hval (by fits) (by fits)) with u ⟨huacc, humem, hureg⟩
  wram_exec * [huacc]
  refine ⟨?_, by wram_simp, fun a ha hl => ?_⟩
  · wram_simp
    rw [humem]
    rfl
  · simp only [CellLocal, not_or] at hl
    rcases hl with ⟨hc, hb, ht', hs, had, hac, hg, htmp⟩
    wram_simp
    rw [hureg a ha had hac htmp]
    wram_simp

/-- The linear-form value at flat output position `i` of a stage with suffix stride `n`. -/
def stageResult (side : Bool) (n : ℕ) (v : ℕ → Fin 7 → ℤ) (i : ℕ) : ℤ :=
  ∑ a, coefficients side ⟨i / n % 10, Nat.mod_lt _ (by decide)⟩ a * v i a

/-- The complete cell loop has at most `207 * (10 * P * n) + 2` instructions. The seven
source entries for each output are shared values from the previous array, not separately
enumerated original input terms. Disjointness is permitted in either address order. -/
theorem exec_cells {w : ℕ} (hw : 0 < w) (side : Bool) (x : Data 32)
    (P n s d : ℕ) (hP : 0 < P) (hnpos : 0 < n)
    (hsrc : x.regs src = s) (hdst : x.regs dst = d) (hcell : x.regs cell = 0)
    (hn : x.regs stride = n) (hseven : x.regs seven = 7)
    (hten : x.regs ten = 10) (hone : x.regs one = 1)
    (hsize : x.regs stageSize = 10 * P * n)
    (v : ℕ → Fin 7 → ℤ) (B : ℤ) (hB : 0 ≤ B) (hv : ∀ i < 10 * P * n, ∀ a, |v i a| ≤ B)
    (hmem : ∀ i < 10 * P * n, ∀ a,
      x.mem (s + (i / (10 * n) * 7 + a.val) * n + i % n) = encode (v i a))
    (hval : 7 * B < (2 : ℤ) ^ (w - 1))
    (haddr : Fits (w + 2) (s + d + 64 + 64 * P * n))
    (hdisj : s + 7 * P * n ≤ d ∨ d + 10 * P * n ≤ s) :
    ∃ y, ExecWithin (w + 2) (.loop (.lt cell stageSize) (cellBody side)) x y
        (207 * (10 * P * n) + 2) ∧
      (∀ i < 10 * P * n, y.mem (d + i) = encode (stageResult side n v i)) ∧
      (∀ a, ¬(d ≤ a ∧ a < d + 10 * P * n) → y.mem a = x.mem a) ∧
      (∀ a, 9 ≤ a.val → ¬CellLocal a → y.regs a = x.regs a) := by
  let N := 10 * P * n
  let res := stageResult side n v
  have hpres (a : Fin 32) (ha : 9 ≤ a.val) (hl : ¬CellLocal a) : (cellBody side).Preserves a := by
    cases side <;> revert a ha hl <;> decide +kernel
  cases side
  all_goals
    wram_loop_count
      (fun j y => (∀ i < j, y.mem (d + i) = encode (res i)) ∧
        ∀ a, ¬(d ≤ a ∧ a < d + j) → y.mem a = x.mem a)
      limit N cost 205 [hsize, hcell]
    · intro idx hi v' m hidx ⟨hm, hf⟩
      have hyinput (a : Fin 7) :
          m (s + (idx / (10 * n) * 7 + a.val) * n + idx % n) = encode (v idx a) := by
        have hp : idx / (10 * n) < P :=
          (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by dsimp only [N] at hi; nlinarith)
        have hmod := Nat.mod_lt idx hnpos
        have hproduct : (idx / (10 * n) * 7 + a.val + 1) * n ≤ 7 * P * n :=
          Nat.mul_le_mul_right n (by omega)
        have hoff : (idx / (10 * n) * 7 + a.val) * n + idx % n < 7 * P * n := by
          nlinarith only [hproduct, hmod]
        rw [hf _ (by rcases hdisj with h | h <;> dsimp only [N] at hi <;> omega)]
        exact hmem _ hi a
      wram_call (exec_cell hw _ _ P n s d idx hP hnpos hi
          (by wram_simp [hsrc]) (by wram_simp [hdst]) (by wram_simp [hidx]) (by wram_simp [hn])
          (by wram_simp [hseven]) (by wram_simp [hten]) (by wram_simp [hone])
          (v idx) B hB (hv _ hi) (fun a => by wram_simp [hyinput a]) hval haddr)
        with z ⟨hzmem, hzcell, _⟩
      wram_simp at hzmem
      exact ⟨le_rfl, hzcell, prefix_write_step (e := fun i => encode (res i)) hm hf hzmem⟩
    · intro v' m _ ⟨hm, hf⟩
      refine ⟨by omega, hm, hf, fun a ha hl => ?_⟩
      wram_simp [Data.havoc_regs_of_preserves (hpres a ha hl)]

/-- Registers changed by the stage controller or its cell loop. -/
def StageLocal (i : Fin 32) : Prop :=
  CellLocal i ∨ i = stride ∨ i = stageSize ∨ i = src ∨ i = dst ∨ i = prefixes ∨ i = stage

instance (i : Fin 32) : Decidable (StageLocal i) :=
  inferInstanceAs (Decidable (CellLocal i ∨ i = stride ∨ i = stageSize ∨ i = src ∨
    i = dst ∨ i = prefixes ∨ i = stage))

/-- A complete coordinate stage, including stride division, stage-size arithmetic, both
cell-loop control instructions per entry, buffer alternation and the next-stage counters. -/
theorem exec_stageBody {w : ℕ} (hw : 0 < w) (side : Bool) (x : Data 32)
    (P n s d j o q : ℕ) (hP : 0 < P) (hnpos : 0 < n)
    (hsrc : x.regs src = s) (hdst : x.regs dst = d) (hj : x.regs stage = j)
    (hn : x.regs stride = 7 * n) (hp : x.regs prefixes = P)
    (hseven : x.regs seven = 7) (hten : x.regs ten = 10) (hone : x.regs one = 1)
    (hout : x.regs output = o) (hscratch : x.regs scratch = q)
    (v : ℕ → Fin 7 → ℤ) (B : ℤ) (hB : 0 ≤ B) (hv : ∀ i < 10 * P * n, ∀ a, |v i a| ≤ B)
    (hmem : ∀ i < 10 * P * n, ∀ a,
      x.mem (s + (i / (10 * n) * 7 + a.val) * n + i % n) = encode (v i a))
    (hval : 7 * B < (2 : ℤ) ^ (w - 1))
    (haddr : Fits (w + 2) (s + d + 64 + 64 * P * n)) (hjfit : Fits (w + 2) (j + 1))
    (hdisj : s + 7 * P * n ≤ d ∨ d + 10 * P * n ≤ s) :
    ∃ y, ExecWithin (w + 2) (stageBody side) x y (207 * (10 * P * n) + 12) ∧
      (∀ i < 10 * P * n, y.mem (d + i) = encode (stageResult side n v i)) ∧
      (∀ a, ¬(d ≤ a ∧ a < d + 10 * P * n) → y.mem a = x.mem a) ∧
      y.regs src = d ∧ y.regs dst = (if d = o then q else o) ∧
      y.regs stride = n ∧ y.regs prefixes = 10 * P ∧ y.regs stage = j + 1 ∧
      (∀ a, 9 ≤ a.val → ¬StageLocal a → y.regs a = x.regs a) := by
  have hPn : n ≤ P * n := by nlinarith
  have h10P : Fits (w + 2) (P * 10) := haddr.of_le (by nlinarith)
  have hN : Fits (w + 2) (P * 10 * n) := haddr.of_le (by nlinarith)
  have hnfit : Fits (w + 2) n := haddr.of_le (by nlinarith)
  unfold stageBody stageHead stageTail
  wram_exec [hn, hseven, hp, hten, Nat.mul_div_right n (by decide : 0 < 7), hnfit, h10P, hN]
  wram_call (exec_cells hw side _ P n s d hP hnpos (by wram_simp [hsrc]) (by wram_simp [hdst])
    (by wram_simp) (by wram_simp) (by wram_simp [hseven]) (by wram_simp [hten])
    (by wram_simp [hone]) (by wram_simp; ring) v B hB hv hmem hval haddr hdisj)
    with u ⟨hum, huf, hur⟩
  have un : u.regs stride = n := by
    rw [hur stride (by decide) (by decide)]
    wram_simp
  wram_exec * [h10P, hjfit]
  all_goals
    refine ⟨hum, huf, by wram_simp, by wram_simp; simp [hc], by wram_simp; exact un,
      by wram_simp; ring, by wram_simp, fun a ha hl => ?_⟩
    simp only [StageLocal, CellLocal, not_or] at hl
    rcases hl with ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, h9, h10, h11, h12, h13, h14⟩
    wram_simp
    rw [hur a ha (by simp [CellLocal, h1, h2, h3, h4, h5, h6, h7, h8])]
    wram_simp

/-! ### Agreement of the flat tensor transform with the public encodings -/

section Meaning

open CoordinateTransform

/-- The numbered output position of a term string. -/
def leafIndex {L : ℕ} (τ : Leaf L) : Fin (10 ^ L) :=
  finFunctionFinEquiv fun i => termDigits.symm (τ i)

private theorem value_final_alphabet {α : Type} [Fintype α] (e : Fin 7 ≃ α)
    (c : Term → α → ℤ) {L : ℕ} (a : (Fin L → α) → ℤ) (arr : ℕ → ℤ)
    (harr : ∀ u : Fin L → Fin 7, arr (finFunctionFinEquiv u) = a (fun i => e (u i)))
    (τ : Leaf L) :
    value (table (fun t s => c (termAt t) (e s))) L 0 arr (leafIndex τ) 0 =
      encodeWith c τ a := by
  rw [leafIndex, value_final (fun t s => c (termAt t) (e s)) L
    (fun u => a (fun i => e (u i))) arr harr, encodeWith]
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ : Fin L => e) _ _ fun u => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  exact congrFun (congrArg c (termDigits.apply_symm_apply (τ i))) (e (u i))

/-- The flat shared left transform equals the existing `encodingL` on every leaf. -/
theorem value_final_left {L : ℕ} (a : LeftStr L → ℤ) (arr : ℕ → ℤ)
    (harr : ∀ u : Fin L → Fin 7, arr (finFunctionFinEquiv u) = a (fun i => leftAt (u i)))
    (τ : Leaf L) :
    value (table (coefficients false)) L 0 arr (leafIndex τ) 0 = encodingL a τ :=
  value_final_alphabet leftDigits phi a arr harr τ

/-- The flat shared right transform equals the existing `encodingR` on every leaf. -/
theorem value_final_right {L : ℕ} (a : RightStr L → ℤ) (arr : ℕ → ℤ)
    (harr : ∀ u : Fin L → Fin 7, arr (finFunctionFinEquiv u) = a (fun i => rightAt (u i)))
    (τ : Leaf L) :
    value (table (coefficients true)) L 0 arr (leafIndex τ) 0 = encodingR a τ :=
  value_final_alphabet rightDigits psi a arr harr τ

/-- The native stage's row-wise specification is the next shared-prefix value. This includes
the quotient/remainder decomposition of its actual flat loop counter. -/
theorem stageResult_value (side : Bool) (j k i : ℕ) (arr : ℕ → ℤ) :
    stageResult side (7 ^ k)
      (fun i a => value (table (coefficients side)) j (k + 1) arr
        (i / (10 * 7 ^ k)) (a.val * 7 ^ k + i % 7 ^ k)) i =
      value (table (coefficients side)) (j + 1) k arr (i / 7 ^ k) (i % 7 ^ k) := by
  have hdiv : i / 7 ^ k / 10 = i / (10 * 7 ^ k) := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm (7 ^ k) 10]
  have hprefix : i / (10 * 7 ^ k) * 10 + i / 7 ^ k % 10 = i / 7 ^ k := by
    simpa only [hdiv, Nat.mul_comm] using Nat.div_add_mod (i / 7 ^ k) 10
  have he := value_step (table (coefficients side)) j k arr (i / (10 * 7 ^ k))
    (i % 7 ^ k) (Nat.mod_lt (i / 7 ^ k) (by decide : 0 < 10))
  rw [hprefix] at he
  unfold stageResult
  rw [he, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro a _
  simp only [table, Nat.mod_mod, Nat.mod_eq_of_lt a.isLt]

end Meaning

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Encoding
