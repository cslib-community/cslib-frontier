/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Data.Matrix.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Polynomial-time access to binary matrix words

Rows and columns are supplied at runtime in unary. Entries are decoded from arbitrary raw words,
padding missing bits with `false`. The result uses binary natural encoding, so no conversion to a
unary value is required.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.matrixBinaryEntry`: uniform entry access with
  computed dimensions, indices and input word.
* `Turing.MultiTapeTM.ComputableInPolyTime.matrixBinaryRowDot`: row-by-row modular-ready raw
  dot product across two binary-encoded matrices.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- Read a fixed-width matrix entry from an arbitrary computed word. Dimensions and indices
are efficient unary values; the entry is returned in binary. -/
@[fun_prop]
theorem matrixBinaryEntry {α : Type} {input : α ↪ List Bool}
    {cols width row col : α → ℕ} {word : α → List Bool}
    (_hcols : ComputableInPolyTime cols input encUnary)
    (hwidth : ComputableInPolyTime width input encUnary)
    (hword : ComputableInPolyTime word input encBits)
    (_hrow : ComputableInPolyTime row input encUnary)
    (_hcol : ComputableInPolyTime col input encUnary) :
    ComputableInPolyTime
      (fun a => Cslib.Matrix.binaryEntry (cols a) (width a) (word a) (row a) (col a))
      input encNat :=
  bitsToNat.comp (bitsRowWithInput hwidth (by fun_prop) hword)

/-- Compute the raw natural dot product across `count a` columns between row `rowA a` starting
at `colOffsetA a` in one binary-encoded matrix and row `rowB a` in another. -/
@[fun_prop]
theorem matrixBinaryRowDot {α : Type} {input : α ↪ List Bool}
    {colsA colsB width rowA colOffsetA rowB count : α → ℕ}
    {wordA wordB : α → List Bool}
    (hcolsA : ComputableInPolyTime colsA input encUnary)
    (hcolsB : ComputableInPolyTime colsB input encUnary)
    (hwidth : ComputableInPolyTime width input encUnary)
    (hwordA : ComputableInPolyTime wordA input encBits)
    (hwordB : ComputableInPolyTime wordB input encBits)
    (hrowA : ComputableInPolyTime rowA input encUnary)
    (hcolOffsetA : ComputableInPolyTime colOffsetA input encUnary)
    (hrowB : ComputableInPolyTime rowB input encUnary)
    (hcount : ComputableInPolyTime count input encUnary) :
    ComputableInPolyTime
      (fun a => ((List.range (count a)).map fun j =>
        Cslib.Matrix.binaryEntry (colsA a) (width a) (wordA a) (rowA a) (j + colOffsetA a) *
          Cslib.Matrix.binaryEntry (colsB a) (width a) (wordB a) (rowB a) j).sum)
      input encNat := by
  have hp := id' (encIn := encProd input encUnary)
  have hcolA : ComputableInPolyTime (fun p : α × ℕ => p.2 + colOffsetA p.1)
      (encProd input encUnary) encUnary :=
    unary_add.comp (hp.snd'.prod (hcolOffsetA.comp hp.fst'))
  have htermA := matrixBinaryEntry (hcolsA.comp hp.fst') (hwidth.comp hp.fst')
    (hwordA.comp hp.fst') (hrowA.comp hp.fst') hcolA
  have htermB := matrixBinaryEntry (hcolsB.comp hp.fst') (hwidth.comp hp.fst')
    (hwordB.comp hp.fst') (hrowB.comp hp.fst') hp.snd'
  exact binary_sum.comp (mapWithInput (range.comp hcount) (binary_mul' htermA htermB))

end Turing.MultiTapeTM.ComputableInPolyTime
