/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

import CslibFrontier.Computability.WordRAM.Trace.RowPacking
public import CslibFrontier.Computability.WordRAM.Trace.RowSignals

/-!
# Parallel comparisons for chronological register rows

Each output bit checks one column against its guessed predecessor.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.RowAdjacency

open Circuits Circuits.Boolean BinaryChoice Jobs PublicControl

/-- A parallel gate bank for the supplied word comparisons. Connect a block of ten
input words for each status, PC/return value, or register coordinate to be checked. -/
private def bank (f : Family) (r k copies : ℕ) :
    Circuit signature (copies * (10 * k)) (copies * 1) :=
  (f.circuitry r k).replicate copies

/-- The output indexed by a copy is the physical wire tested by the path constraints. -/
private theorem eval_bank (f : Family) (r k copies : ℕ) (v : Fin copies → Fin 10 → ℕ)
    (j : Fin copies) :
    BitString.block ((bank f r k copies).eval interpretation
      (BitString.blocksEquiv.symm (fun i => encode k (v i)))) j =
      (f.circuitry r k).eval interpretation (encode k (v j)) := by
  simp only [bank, Circuit.eval_replicate, block_blockMap]
  exact congrArg ((f.circuitry r k).eval interpretation)
    (congrFun (BitString.blocksEquiv.apply_symm_apply (fun i => encode k (v i))) j)

private def guessedSignals {r k w : ℕ} (step : Option (Result r) → Slot w → Signals r) :
    (t : ℕ) → (Fin t → Slot w) → Option (Result r) →
      (Fin t → Column r → Fin (2 ^ k)) → Fin t → Signals r
  | 0, _, _, _ => Fin.elim0
  | t + 1, xs, start, ys => Fin.cons (step start (xs 0))
    (guessedSignals step t (Fin.tail xs) (readRow (ys 0)) (Fin.tail ys))

private theorem checksPath_all (f : Family) {r k w : ℕ}
    (step : Option (Result r) → Slot w → Signals r)
    (t : ℕ) (xs : Fin t → Slot w) (cur : Option (Result r)) (ys : Fin t → Column r → Fin (2 ^ k)) :
    ChecksPath f step t xs cur ys ↔ ∀ j, Checks f k (guessedSignals step t xs cur ys j) (ys j) := by
  induction t generalizing cur with
  | zero => simp [ChecksPath]
  | succ t ih => simp [ChecksPath, guessedSignals, Fin.forall_fin_succ, ih, Fin.tail]

/-- Input blocks of all comparisons in clock order, with one block per status, value and
register column. Later rows read their guessed predecessor. -/
private def bankInputs {r k w : ℕ} (step : Option (Result r) → Slot w → Signals r) (t : ℕ)
    (xs : Fin t → Slot w) (cur : Option (Result r)) (ys : Fin t → Column r → Fin (2 ^ k)) :
    Fin (t * (r + 2)) → Fin 10 → ℕ := fun i =>
  let pair := finProdFinEquiv.symm i
  let c := columnAt pair.2
  let z := guessedSignals step t xs cur ys pair.1
  input z.action z.current z.arithmetic z.fault c (ys pair.1 c).val

/-- Assert every actual output bit of the single parallel adjacency circuit. -/
def BankAccepts (f : Family) {r k w : ℕ} (step : Option (Result r) → Slot w → Signals r)
    (t : ℕ) (xs : Fin t → Slot w) (cur : Option (Result r))
    (ys : Fin t → Column r → Fin (2 ^ k)) : Prop :=
  let c := bank f r k (t * (r + 2))
  let v := bankInputs step t xs cur ys
  let bits := BitString.blocksEquiv.symm (fun i => encode k (v i))
  ∀ i, BitString.block (c.eval interpretation bits) i 0 = true

/-- The physical gate bank checks exactly the chained row constraints. -/
theorem bankAccepts_iff (f : Family) {r k w : ℕ} (step : Option (Result r) → Slot w → Signals r)
    (t : ℕ) (xs : Fin t → Slot w) (cur : Option (Result r)) (ys : Fin t → Column r → Fin (2 ^ k)) :
    BankAccepts f step t xs cur ys ↔ ChecksPath f step t xs cur ys := by
  rw [checksPath_all]
  simp only [BankAccepts, eval_bank]
  constructor
  · intro h j c
    obtain ⟨i, rfl⟩ := columnAt_surjective c
    simpa only [bankInputs, Equiv.symm_apply_apply] using h (finProdFinEquiv (j, i))
  · intro h i
    exact h (finProdFinEquiv.symm i).1 (columnAt (finProdFinEquiv.symm i).2)

end Cslib.WordRAM.RegisterTrace.Compiler.RowAdjacency
