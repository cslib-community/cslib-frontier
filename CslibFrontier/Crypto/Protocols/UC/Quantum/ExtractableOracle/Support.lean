/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.ExtractableOracle
import CslibFrontier.Crypto.Protocols.UC.Machine.Support

/-! # Possible results of the activations of the extractable oracle

The activations of the extractable oracle (`ExtractableOracle.lean`) are programs of device
operations ending in a reply and the updated bookkeeping. Whatever the device replies, the
bookkeeping is updated by the rules of `Book`: a query leaves it alone, a read of `x` with the
value `v` records the read (`Book.read`), and an extraction with the extracted address `ξ` records
the cut (`Book.extract`). This file states these facts on the possible results
(`OracleComp.support`), the form in which invariants of the bookkeeping are kept along a run.

## Main results

* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.mem_support_queryAct`: a query activation leaves
  the bookkeeping.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.mem_support_readAct`: a read activation records
  the read.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.mem_support_extractAct`: the extraction activation
  records the cut.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.mem_support_extractableOracle_extract`: `extract`
  of the extractable oracle records the cut, at the first call and at a later one.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.Extraction

variable {X : Type} [Fintype X] [LinearOrder X] {n a : ℕ}

/-- **A query activation** leaves the bookkeeping. -/
theorem mem_support_queryAct (addr : (Fin a → Bool) → Option X) (b : Book X n)
    {y : Unit × Book X n} (hy : y ∈ OracleComp.support (queryAct addr b)) : y.2 = b := by
  unfold queryAct at hy
  obtain ⟨_, hy⟩ := Cslib.OracleComp.mem_support_liftBind.mp hy
  have hy' : y = ((), b) := hy
  rw [hy']

/-- **A read activation** records the read: every result `(v, b')` has `b' = b.read x v`. -/
theorem mem_support_readAct (x : X) (b : Book X n) {y : (Fin n → Bool) × Book X n}
    (hy : y ∈ OracleComp.support (readAct x b)) : y.2 = b.read x y.1 := by
  unfold readAct DBLayout.readStep at hy
  obtain ⟨_, hy⟩ := Cslib.OracleComp.mem_support_liftBind.mp hy
  obtain ⟨v, hy⟩ := Cslib.OracleComp.mem_support_liftBind.mp hy
  obtain ⟨_, hy⟩ := Cslib.OracleComp.mem_support_liftBind.mp hy
  have hy' : y = (v, b.read x v) := hy
  rw [hy']

/-- **The extraction activation** records the cut: every result `(ξ, b')` has
`b' = b.extract t ξ`. -/
theorem mem_support_extractAct (t : Fin n → Bool) (b : Book X n) {y : Option X × Book X n}
    (hy : y ∈ OracleComp.support (extractAct t b)) : y.2 = b.extract t y.1 := by
  unfold extractAct at hy
  obtain ⟨_, hy⟩ := Cslib.OracleComp.mem_support_liftBind.mp hy
  obtain ⟨c, hy⟩ := Cslib.OracleComp.mem_support_liftBind.mp hy
  obtain ⟨_, hy⟩ := Cslib.OracleComp.mem_support_liftBind.mp hy
  have hy' : y = (optDecode c, b.extract t (optDecode c)) := hy
  rw [hy']

/-- **`extract` of the extractable oracle** records the cut: every result `(ξ, b')` has
`b' = b.extract t ξ`, both at the first `extract` and at a later one (which changes nothing). -/
theorem mem_support_extractableOracle_extract (addr : (Fin a → Bool) → Option X)
    (t : Fin n → Bool) (b : Book X n) {y : Option X × Book X n}
    (hy : y ∈ OracleComp.support (((ExtractableOracle n addr).handle (.extract t)).run b)) :
    y.2 = b.extract t y.1 := by
  obtain ⟨cut, log, bad⟩ := b
  cases cut with
  | none => exact mem_support_extractAct t _ hy
  | some c =>
    have hy' : y = (none, ⟨some c, log, bad⟩) := hy
    rw [hy']
    rfl

end Cslib.Crypto.Protocols.UC.Quantum.Extraction
