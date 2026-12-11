/-
Copyright (c) 2026 Christian Reitwiessner, Ryan Anderson, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Ryan Anderson, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Heap
public import CslibFrontier.Computability.WordRAM.Structured
public import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop

/-!
# Uniform framed Word-RAM evaluators for the `4n - 9d` refuter

The refuter of issue `#4322` (Milestone 4) evaluates the hard function family
`f : ∀ n, BooleanFunction n` on its candidate points. The Word-RAM has no oracle instruction, so
`f` is given as one uniform program across all input lengths `n`. This module states the contract
such code must meet, in the library's Word-RAM cost model, and how a caller charges its calls. The
polynomial-time instantiation from `Turing.MultiTapeTM.ComputableInPolyTime` lives in
`CslibFrontier/Algorithms/WordRAM/Refuter4n/PolyTimeEvaluator.lean`.

**Packed input.** A point `x : BitString n` is passed as one word, `pointWord x`, its number in
the existing `BitString.equivFin n` (an abbreviation naming the calling convention, so the
`equivFin` lemmas such as `testBit_equivFin` apply to it directly). The word is below `2 ^ n`,
so it fits at every width `w ≥ n` (`Fits.mono (equivFin n x).isLt`).

**Contract.** A `FramedEvaluator f r` is one fixed standard-basis program `code` on `r` registers
for the whole Boolean function family `f : ∀ n, BooleanFunction n`, with a length register `len`,
an input register `inp`, a workspace base register `base`, a result register `out` (`len`, `inp`,
and `base` pairwise distinct), a workspace size function `space : ℕ → ℕ`, and a per-call
instruction bound `cost : ℕ → ℕ`. The certificate `exec` holds for every input length `n`, every
word width `w ≥ n + 1`, every point `x : BitString n`, and every data whose register `len` holds
`n`, register `inp` holds `pointWord x`, and register `base` holds an address `b` with
`Fits w (b + space n)`; the other registers and all memory, including the workspace window
`[b, b + space n)`, are arbitrary. From such data `code` runs within `cost n` instructions to data
satisfying `EvalPost`: `(f n x).toNat` in `out`, registers `len`, `inp`, and `base` unchanged, and
every memory cell outside the window unchanged. Window cells and the other registers are left
unspecified.

The admitted widths are fixed rather than chosen by the evaluator: every `w ≥ n + 1`, the
widths at which the packed point fits and, even for `n = 0`, so does the constant `1`. A caller
may run at any larger width its own addresses need. The workspace is at most the cost
(`space_le_cost`), the usual space-within-time bound (a call of `cost n` instructions accesses at
most `cost n` cells, though not necessarily contiguous ones). An evaluator that could choose its
widths could hide a `2 ^ n`-bit truth table of `f n` in one constant and answer within a constant
`cost n`; with these two conditions it must either work at width `n + 1` or have a window that
does not fit there, and then pay `cost n ≥ space n ≥ 2 ^ (n + 1)` per call.

Since the certificate starts from arbitrary window contents and scratch registers, a call needs
no reset before it, and any initialisation the code performs is part of `cost n`: every call,
with its setup, is charged by `cost n`. Since memory outside the window is arbitrary and the
result is fixed, the result cannot depend on it; since it is preserved, so is any refuter state
stored there. This is a stateless calling convention: unlike `SubroutineBase`, which carries a
representation invariant and whose dirty-memory initializer `initClear` zero-fills its block, an
evaluator keeps no state between calls and starts from dirty memory without any reset pass. It
also differs from `Program.ComputesInTime`, which certifies a flat program started from an input
list at the admitted widths its statement names: an evaluator is a structured `Code` run inside
a caller's registers and memory, so its certificate carries a frame and starts from arbitrary
data.

**Calls.** A caller runs `code` in an injective register bank `g` of its own register file
(`Code.rename`). The call postcondition `CallPost` is `EvalPost` read through the bank, plus
every caller register outside the bank kept.
`FramedEvaluator.exec_loop` runs a counting loop at input length `n` whose body is a charged
preparation, one call and a charged continuation (`ExecWithin.call`): from index `i₀` up to the
limit `N` it costs `(N - i₀) * (tPrep + cost n + tCont + 2) + 2` instructions, overhead plus the
number of calls times the cost of evaluation and setup.

**Instances.** Polynomial-time functions yield instances via `PolyTimeEvaluator.lean`; additional
small witnesses live in `CslibFrontierTests.Refuter4nEvaluator` (a uniform parity evaluator with
no workspace and a first-bit evaluator with a one-cell window).

## Main definitions

* `Cslib.Algorithms.WordRAM.Refuter4n.pointWord`: the packed word of a point.
* `Cslib.Algorithms.WordRAM.Refuter4n.EvalPost`: the postcondition of one evaluation.
* `Cslib.Algorithms.WordRAM.Refuter4n.FramedEvaluator`: one uniform Word-RAM program for a family
  `f : ∀ n, BooleanFunction n` with its calling convention, space/cost bounds, and execution
  certificate.
* `Cslib.Algorithms.WordRAM.Refuter4n.FramedEvaluator.CallPost`: the postcondition of one call
  in a caller's register bank.

## Main results

* `Cslib.Algorithms.WordRAM.Refuter4n.FramedEvaluator.exec_loop`: a counting loop with one call
  per iteration, every call charged.
-/

public section

namespace Cslib.Algorithms.WordRAM.Refuter4n

open Cslib.WordRAM Cslib.BitString

/-! ### Packed points -/

/-- The packed word of a point: its number in `BitString.equivFin n`, with `x i` at bit `i`
(`testBit_equivFin`). -/
abbrev pointWord {n : ℕ} (x : BitString n) : ℕ := (equivFin n x : ℕ)

/-! ### The evaluator contract -/

/-- The postcondition of one evaluation of `f` on `x`, from data `s` to data `t`, for the length
register `len`, the input register `inp`, the base register `base`, the result register `out` and
a window of `space` cells at the base held in `base`. The memory frame is `Modifies` on the
window's `Block.footprint` (`Modifies.block_iff` gives it cell by cell). -/
structure EvalPost {n r : ℕ} (f : BooleanFunction n) (len inp base out : Fin r) (space : ℕ)
    (x : BitString n) (s t : Data r) : Prop where
  /-- The result register holds `(f x).toNat`. -/
  result : t.regs out = (f x).toNat
  /-- The length register is kept. -/
  len_eq : t.regs len = s.regs len
  /-- The input register is kept. -/
  inp_eq : t.regs inp = s.regs inp
  /-- The base register is kept. -/
  base_eq : t.regs base = s.regs base
  /-- Every memory cell outside the window is kept. -/
  mem_eq : Modifies (Block.mk (s.regs base) space).footprint s.mem t.mem

/-- A **uniform framed Word-RAM evaluator** for a family `f : ∀ n, BooleanFunction n`: one fixed
standard-basis program on `r` registers with its calling convention, workspace size `space n`, and
per-call instruction bound `cost n`. The certificate `exec` holds for every input length `n`,
every width `w ≥ n + 1`, every point `x : BitString n`, and every data whose register `len` holds
`n`, register `inp` holds `pointWord x`, and register `base` holds a workspace base `b` with
`Fits w (b + space n)`, with all other registers and all memory arbitrary (the window
`[b, b + space n)` included). It computes `(f n x).toNat` into `out` within `cost n` instructions,
keeps `len`, `inp`, and `base`, and keeps every memory cell outside the window (`EvalPost`). -/
structure FramedEvaluator (f : ∀ n, BooleanFunction n) (r : ℕ) where
  /-- The fixed uniform program. -/
  code : Code .standard r
  /-- The register holding the input length `n`. -/
  len : Fin r
  /-- The register holding the packed point `pointWord x`. -/
  inp : Fin r
  /-- The register holding the base address `b` of the workspace window. -/
  base : Fin r
  /-- The register receiving `(f n x).toNat`. -/
  out : Fin r
  /-- The size of the workspace window `[b, b + space n)` at input length `n`. -/
  space : ℕ → ℕ
  /-- The instruction bound of one call at input length `n`, setup and reset included. -/
  cost : ℕ → ℕ
  /-- The length and input registers are distinct, so a caller can set both. -/
  len_ne_inp : len ≠ inp
  /-- The length and base registers are distinct, so a caller can set both. -/
  len_ne_base : len ≠ base
  /-- The input and base registers are distinct, so a caller can set both. -/
  inp_ne_base : inp ≠ base
  /-- The workspace is at most the cost, so a large window cannot raise the admitted widths for
  free. -/
  space_le_cost : ∀ n, space n ≤ cost n
  /-- The execution certificate, for every length `n`, width `w ≥ n + 1`, point and data whose
  window at the base held in `base` fits. -/
  exec : ∀ {w n : ℕ} (x : BitString n) (s : Data r), n + 1 ≤ w →
    Fits w (s.regs base + space n) → s.regs len = n → s.regs inp = pointWord x →
    ∃ t, ExecWithin w code s t (cost n) ∧ EvalPost (f n) len inp base out (space n) x s t

namespace FramedEvaluator

variable {f : ∀ n, BooleanFunction n} {r r' : ℕ} (E : FramedEvaluator f r)

/-- The postcondition of one call of `E` at input length `n` in the register bank `g` of a caller,
from caller data `s` on the point `x` to caller data `t`: `EvalPost` read through the bank (the
result in `g E.out`, `g E.len`, `g E.inp` and `g E.base` kept, memory outside the window kept),
and every caller register outside the bank kept. -/
structure CallPost {n : ℕ} (g : Fin r → Fin r') (x : BitString n) (s t : Data r') : Prop
    extends EvalPost (f n) E.len E.inp E.base E.out (E.space n) x (s.comap g) (t.comap g) where
  /-- Every caller register outside the bank is kept. -/
  regs_eq : ∀ i, (∀ j, g j ≠ i) → t.regs i = s.regs i

/-- **A counting loop with one call per iteration.** The body is a charged preparation `prep`,
one call of `E` in the bank `g` and a charged continuation `cont`, at input length `n` and width
`w ≥ n + 1`. At each iteration below `N`, the preparation reaches data at which the call is
admitted on some point of length `n`, and the continuation re-establishes the invariant at the next
index from any data satisfying `CallPost`. Then the loop runs within
`(N - i₀) * (tPrep + E.cost n + tCont + 2) + 2` instructions from index `i₀`: every call and its
setup is charged. -/
theorem exec_loop {n : ℕ} {g : Fin r → Fin r'} (hg : g.Injective) {w N tPrep tCont : ℕ}
    (hw : n + 1 ≤ w) {index limit : Fin r'} {prep cont : Code .standard r'}
    (P : ℕ → Data r' → Prop)
    (hlimit : ∀ y, P (y.regs index) y → y.regs limit = N)
    (hstep : ∀ y, P (y.regs index) y → y.regs index < N →
      ∃ (a : Data r') (x : BitString n), ExecWithin w prep y a tPrep ∧
        Fits w (a.regs (g E.base) + E.space n) ∧
        a.regs (g E.len) = n ∧ a.regs (g E.inp) = pointWord x ∧
        ∀ t, E.CallPost g x a t → ∃ z, ExecWithin w cont t z tCont ∧
          P (y.regs index + 1) z ∧ z.regs index = y.regs index + 1)
    {s : Data r'} (hle : s.regs index ≤ N) (hs : P (s.regs index) s) :
    ∃ y, ExecWithin w (.loop (.lt index limit) (.seq prep (.seq (E.code.rename g) cont))) s y
      ((N - s.regs index) * (tPrep + E.cost n + tCont + 2) + 2) ∧ P N y ∧ y.regs index = N :=
  ExecWithin.loop_count P hlimit (fun y hy hlt => by
    obtain ⟨a, x, hprep, hfit, hlen, hx, hcont⟩ := hstep y hy hlt
    exact ExecWithin.call hg hprep (E.exec x (a.comap g) hw hfit hlen hx)
      fun t hpost hframe => hcont t ⟨hpost, hframe⟩) hle hs

end FramedEvaluator

end Cslib.Algorithms.WordRAM.Refuter4n
