/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpHashProg

/-!
# Canonical Operation Encodings and Small-Regime Transition for `SuccinctWhp`

This module defines the shared wire encodings of `Dynamic.Op U` and `Option ℕ` (`encodeOpWhp`,
`encodeOptRes`), the pure small-regime transition `smallStepPure`, and the `c`-only small-regime
memory-cost bound `smallOpCostWhp` shared by the small-regime, fast-mode, and CSR fallback
`Memory.Prog` dispatchers.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.encodeOpWhp`, `encodeOptRes`: canonical word
  encodings of `Dynamic.Op U` and `Option ℕ`.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.smallOpCostWhp`: `c`-only worst-case
  `memoryCost` bound for small-regime operations (`n_max < whpThreshold c`).
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.smallStepPure`: pure small-regime transition
  matching `smallQuery`, `smallInsert`, and `smallDelete`.

## Implementation notes

The `(opTag, (u_val, v_val))` tag convention (`0` = `query`, `1` = `insert`, `2` = `delete`) and
`(resTag, resVal)` convention (`(0, 0)` = `none`, `(1, v)` = `some v`) are kept `@[expose]` so
downstream dispatchers (`SuccinctWhpEpochTickProg`, `SuccinctWhpTickHealProg.StepDispatch`, and
`SuccinctWhp`) reduce them directly by `dsimp`/`simp`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SuccinctWhp

/-- Canonical `(opTag, (u_val, v_val))` tuple for `op : Dynamic.Op U`
(`0` = `query`, `1` = `insert`, `2` = `delete`). -/
@[expose] def encodeOpWhp {U : ℕ} : Dynamic.Op U → ℕ × (ℕ × ℕ)
  | .query u => (0, (u.val, 0))
  | .insert u v => (1, (u.val, v))
  | .delete u => (2, (u.val, 0))

/-- Canonical `(resTag, resVal)` pair for `Option ℕ` (`(0, 0)` = `none`, `(1, v)` = `some v`). -/
@[expose] def encodeOptRes : Option ℕ → ℕ × ℕ
  | none => (0, 0)
  | some v => (1, v)

/-- `c`-only worst-case `memoryCost` bound for any small-regime operation
(`n_max < whpThreshold c`). -/
@[expose] def smallOpCostWhp (c : ℕ) : ℕ :=
  4 * whpThreshold c + 16

/-- Pure small-regime dictionary transition corresponding to `smallStepOpGenProg`. -/
@[expose] def smallStepPure {U : ℕ} (n_max : ℕ) (sm : SmallDictState) :
    Dynamic.Op U → SmallDictState × Option ℕ
  | .query u => (sm, smallQuery n_max sm u.val)
  | .insert u v => (smallInsert n_max sm u.val v, none)
  | .delete u => (smallDelete n_max sm u.val, none)

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
