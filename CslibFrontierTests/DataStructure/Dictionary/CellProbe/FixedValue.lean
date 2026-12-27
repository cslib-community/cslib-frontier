/-
Copyright (c) 2026 Cyrus White. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cyrus White (whiteshade15)
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.Dictionary.CellProbe.FixedValue

/-!
# Tests for the fixed-value translation

Boundary and non-vacuity witnesses for
`CslibFrontier.DataStructure.Dictionary.CellProbe.FixedValue`.
-/

public section

namespace CslibFrontierTests.DataStructure.Dictionary.CellProbe.FixedValue

open Cslib.CellProbe Cslib.DataStructure Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.CellProbe

/-- The translation rewrites insertion values and leaves queries and deletions alone. -/
example :
    ([.insert 0 0, .query 0, .delete 0, .insert 1 0] : List (Dynamic.Op 2)).map
        (Dynamic.Op.fixValue 7) =
      [.insert 0 7, .query 0, .delete 0, .insert 1 7] :=
  rfl

/-- A query answer `some v` becomes the membership answer `some 0`, and `none` stays `none`. -/
example : Dynamic.Op.fixValueResult 7 (.query (0 : Fin 2)) (some 7) = some 0 := rfl

example : Dynamic.Op.fixValueResult 7 (.query (0 : Fin 2)) none = none := rfl

/-- A one-cell scheme that really probes: every operation reads or writes cell `0`. It is not a
correct dictionary; it only witnesses the probe and memory accounting. -/
def oneCell : IndexedScheme (Dynamic.Op 2) Dynamic.Op.Result 1 8 where
  init := zeroMem 1 8
  step _ o :=
    match o with
    | .query _ => do
        let b ← ProbeTree.read 0
        pure (if b = 0 then none else some (b.toNat - 1))
    | .insert _ v => do
        let _ ← ProbeTree.read 0
        ProbeTree.write 0 (BitVec.ofNat 8 (v + 1))
    | .delete _ => ProbeTree.write 0 0

/-- A six-operation membership history. -/
def history : List (Dynamic.Op 2) :=
  [.insert 0 0, .query 0, .delete 0, .query 0, .insert 1 0, .query 1]

/-- Both sides of `seqProbes_fixValue` evaluate to `8` probes. -/
example : (fixValue 5 oneCell).seqProbes history = 8 := by decide

example : oneCell.seqProbes (history.map (Dynamic.Op.fixValue 5)) = 8 := by decide

/-- The translated run stores `v₀ + 1 = 6`, unlike the untranslated run, which stores `1`. -/
example : ((fixValue 5 oneCell).runSeq history).2 0 = 6#8 := by decide

example : (oneCell.runSeq history).2 0 = 1#8 := by decide

example (k : ℕ) :
    (fixValue 5 oneCell).seqProbes (history.take k) =
      oneCell.seqProbes ((history.map (Dynamic.Op.fixValue 5)).take k) :=
  seqProbes_take_fixValue 5 oneCell history k

/-- Non-vacuity of `validHistory_empty_of_forall_insert_mem`: capacity `1`, key `0` inserted twice
(an overwrite), while key `1` is only queried and deleted. -/
example :
    (Dynamic.spec 2 8 1).ValidHistory (empty 2)
      [.delete 1, .insert 0 3, .insert 0 5, .query 1, .delete 0] :=
  validHistory_empty_of_forall_insert_mem (K := {0}) (by decide) (by simp)

/-- Boundary: with capacity `1`, inserting two distinct keys is not admissible. -/
example :
    ¬ (Dynamic.spec 2 8 1).ValidHistory (empty 2) [.insert 0 3, .insert 1 5] := by
  rintro ⟨-, ⟨h | h, -⟩, -⟩
  · revert h; decide
  · revert h; decide

/-- The converse fails: capacity freed by a deletion can be reused by another key. -/
example :
    (Dynamic.spec 2 8 1).ValidHistory (empty 2) [.insert 0 3, .delete 0, .insert 1 3] := by
  refine ⟨⟨Or.inl (by decide), by decide⟩, trivial, ⟨Or.inl ?_, by decide⟩, trivial⟩
  decide

/-- Non-vacuity of `validHistory_map_fixValue`: an admissible membership history translates. -/
example :
    (Dynamic.spec 2 8 2).ValidHistory (empty 2) (history.map (Dynamic.Op.fixValue 7)) :=
  validHistory_map_fixValue (by decide)
    (validHistory_empty_of_forall_insert_mem (V := 1) (K := Finset.univ) (by decide)
      (by simp [history]))

/-- Boundary: `v₀ < V` is needed, since the value `v₀ = V` is not admissible. -/
example :
    ¬ (Dynamic.spec 2 3 2).ValidHistory (empty 2)
      (([.insert 0 0] : List (Dynamic.Op 2)).map (Dynamic.Op.fixValue 3)) := by
  rintro ⟨⟨-, h⟩, -⟩
  exact absurd h (by decide)

/-- The time-invariant translation `Scheme.comap` preserves memory and probes from any memory. -/
example (P : Scheme (Dynamic.Op 2) Dynamic.Op.Result 3 4) (m : Mem 3 4)
    (ops : List (Dynamic.Op 2)) :
    ((P.comap (Dynamic.Op.fixValue 7) (Dynamic.Op.fixValueResult 7)).runFrom m ops).2 =
        (P.runFrom m (ops.map (Dynamic.Op.fixValue 7))).2 ∧
      (P.comap (Dynamic.Op.fixValue 7) (Dynamic.Op.fixValueResult 7)).probesFrom m ops =
        P.probesFrom m (ops.map (Dynamic.Op.fixValue 7)) :=
  ⟨P.runFrom_comap_snd _ _ m ops, P.probesFrom_comap _ _ m ops⟩

/-- The translated transcript has the same length as the original one. -/
example (D : IndexedScheme (Dynamic.Op 2) Dynamic.Op.Result 3 4) (ops : List (Dynamic.Op 2)) :
    ((fixValue 7 D).runInterval 0 D.init ops).1.length =
      (D.runInterval 0 D.init (ops.map (Dynamic.Op.fixValue 7))).1.length :=
  (D.forall₂_runInterval_comap_fst _ _ 0 D.init ops).length_eq

end CslibFrontierTests.DataStructure.Dictionary.CellProbe.FixedValue
