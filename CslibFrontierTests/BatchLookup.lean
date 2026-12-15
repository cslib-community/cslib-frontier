/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- module: exempt (compiled #eval circuit checks)
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.BatchLookup
import CslibFrontier.Computability.Circuit.Boolean.BatchOr
import CslibFrontier.Computability.Circuit.Boolean.Broadcast
import CslibFrontier.Computability.Circuit.Boolean.KeyedSort
import CslibFrontier.Computability.Circuit.Evaluation
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontierTests.CircuitMaterialize

/-!
# Batched lookup, shared OR lookup, and record broadcast circuit tests

Consolidated exhaustive compiled `#eval` and boundary tests for batched lookup, shared OR
lookup, and record broadcast circuits.
-/
namespace CslibFrontierTests.Merged.BatchLookup

namespace CslibFrontierTests.BatchLookup

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open bitonicSortTraceCircuit CslibFrontierTests.CircuitMaterialize

example {k v : ℕ} (table : BitString k → BitString v) (requests : ℕ)
    (x : BitString (requests * k)) :
    (batchLookupCircuit table requests).eval interpretation x = blockMap table requests x := by
  simp

example {k v : ℕ} (table : BitString k → BitString v) (requests : ℕ) :
    complexity interpretation (blockMap table requests) ≤
      48 * (requests + 2 ^ k) * (Nat.clog 2 (requests + 2 ^ k) + 1) ^ 2 * (k + v + 1) :=
  complexity_blockMap_le_lookup table requests

example {k v requests padding d : ℕ} (table : BitString k → BitString v)
    (h : requests + (2 ^ k + padding) = BitonicSort.arity d) (cost : signature.Op → ℕ) :
    (batchLookupCircuit.withPadding table h).program.cost cost =
      (routeValuesCircuit Fin.castSucc (Fin.last k) d v).program.cost cost +
        cost (.const false) + cost (.const true) :=
  batchLookupCircuit.cost_program_withPadding table h cost

-- The substitution uses two constant gates even for an empty output.
example : (substituteCircuit (Fin.elim0 : Fin 0 → Fin 0 ⊕ Bool)).size = 2 := by
  simp

example (table : BitString 2 → BitString 1) : (batchLookupCircuit table 3).size = 1327 := by
  rw [batchLookupCircuit, batchLookupCircuit.size_withPadding]
  rfl

example (table : BitString 0 → BitString 0) : (batchLookupCircuit table 0).size = 3 := by
  rw [batchLookupCircuit, batchLookupCircuit.size_withPadding]
  rfl

-- All 16 Boolean tables on two-bit keys and all 64 triples of queries: 1024 cases.
/-- info: true -/
#guard_msgs in
#eval
  (List.finRange 16).all fun tableBits =>
    let table : BitString 2 → BitString 1 := fun key _ =>
      ((BitString.equivFin 4).symm tableBits) ((BitString.equivFin 2) key)
    let c := materialize (batchLookupCircuit table 3)
    (List.finRange 64).all fun raw =>
      let x := (BitString.equivFin 6).symm raw
      List.ofFn ((c.evalVector interpretation x).get) == List.ofFn (blockMap table 3 x)

-- All 16 two-bit-valued tables on a one-bit key and all query triples: 128 cases.
/-- info: true -/
#guard_msgs in
#eval
  (List.finRange 16).all fun rawTable =>
    let table : BitString 1 → BitString 2 := fun key bit =>
      ((BitString.equivFin 4).symm rawTable) (finProdFinEquiv ((BitString.equivFin 1) key, bit))
    let c := materialize (batchLookupCircuit table 3)
    (List.finRange 8).all fun raw =>
      let x := (BitString.equivFin 3).symm raw
      List.ofFn ((c.evalVector interpretation x).get) == List.ofFn (blockMap table 3 x)

-- Uniqueness is needed only to copy one source; destinations with several sources get their OR.
-- Check all 4096 four-record inputs against a direct search through the original rows.
/-- info: true -/
#guard_msgs in
#eval
  let c := materialize (routeValuesCircuit (Fin.castSucc : Fin 1 → Fin 2) (Fin.last 1) 2 1)
  (List.finRange 4096).all fun raw =>
    let x := (BitString.equivFin 12).symm raw
    let rows : Fin 4 → BitString 3 := BitString.block x
    let out := (c.evalVector interpretation x).get
    (List.finRange 4).all fun j =>
      !rows j 1 || (out j == (List.finRange 4).any fun i =>
        rows i 0 == rows j 0 && !rows i 1 && rows i 2)

-- Extra padding must not introduce another source, even for the all-zero address.
/-- info: true -/
#guard_msgs in
#eval
  let table : BitString 2 → BitString 2 := fun x => ![x 1, !x 0]
  let c := materialize (batchLookupCircuit.withPadding table
    (by decide : 3 + (2 ^ 2 + 9) = BitonicSort.arity 4))
  (List.finRange 64).all fun raw =>
    let x := (BitString.equivFin 6).symm raw
    List.ofFn ((c.evalVector interpretation x).get) == List.ofFn (blockMap table 3 x)

-- The one-address table (empty keys) supports arbitrary repetitions and zero requests.
/-- info: true -/
#guard_msgs in
#eval
  (List.finRange 4).all fun raw =>
    [0, 1, 3].all fun requests =>
      let table : BitString 0 → BitString 2 := fun _ => (BitString.equivFin 2).symm raw
      let c := batchLookupCircuit table requests
      let x : BitString (requests * 0) := fun i => False.elim (by simpa using i.isLt)
      List.ofFn ((c.evalVector interpretation x).get) == List.ofFn (blockMap table requests x)

-- Empty value fields and zero requests still produce the correct empty output.
/-- info: (true, true) -/
#guard_msgs in
#eval
  (((batchLookupCircuit (fun _ : BitString 2 => (Fin.elim0 : BitString 0)) 3).evalVector
      interpretation (fun _ => false)).toArray.isEmpty,
    ((batchLookupCircuit (fun x : BitString 2 => x) 0).evalVector
      interpretation Fin.elim0).toArray.isEmpty)

-- Actual gate counts agree with the exact formula; constants of different values have different
-- weights here, so accidentally duplicating or dropping one is visible.
/-- info: (1327, 18, #[true, false, true]) -/
#guard_msgs in
#eval
  let cost : signature.Op → ℕ := fun
    | .const false => 7
    | .const true => 11
    | .not => 5
    | .and => 2
    | .or => 3
  let ρ : Fin 3 → Fin 1 ⊕ Bool := ![.inr true, .inr false, .inr true]
  ((batchLookupCircuit (fun x : BitString 2 => fun _ : Fin 1 => x 0) 3).size,
    (substituteCircuit ρ).program.cost cost,
    ((substituteCircuit ρ).evalVector interpretation (fun _ => false)).toArray)

end CslibFrontierTests.BatchLookup

end CslibFrontierTests.Merged.BatchLookup

namespace CslibFrontierTests.Merged.BatchOr

namespace CslibFrontierTests.BatchOr

open Cslib Cslib.Circuits Cslib.Circuits.Boolean CslibFrontierTests.CircuitMaterialize

-- Two one-bit source keys, two two-bit values, and three one-bit queries: all 512 inputs.
/-- info: true -/
#guard_msgs in
#eval
  let sourceKeys : Fin 2 → Fin 1 → Fin 9 ⊕ Bool := fun i _ => .inl ⟨i.val, by lia⟩
  let sourceValues : Fin 2 → Fin 2 → Fin 9 ⊕ Bool := fun i bit =>
    .inl ⟨2 + 2 * i.val + bit.val, by lia⟩
  let queryKeys : Fin 3 → Fin 1 → Fin 9 ⊕ Bool := fun i _ => .inl ⟨6 + i.val, by lia⟩
  let c := materialize (batchOrCircuit sourceKeys sourceValues queryKeys)
  (List.finRange 512).all fun raw =>
    let x := (BitString.equivFin 9).symm raw
    let out := (c.evalVector interpretation x).get
    (List.finRange 3).all fun j => (List.finRange 2).all fun bit =>
      out (finProdFinEquiv (j, bit)) == (List.finRange 2).any fun i =>
        x ⟨i.val, by lia⟩ == x ⟨6 + j.val, by lia⟩ && x ⟨2 + 2 * i.val + bit.val, by lia⟩

-- Empty source arrays return false; padding destinations never become sources.
/-- info: true -/
#guard_msgs in
#eval
  let queryKeys : Fin 3 → Fin 1 → Fin 3 ⊕ Bool := fun i _ => .inl i
  let c := batchOrCircuit.withPadding
    (Fin.elim0 : Fin 0 → Fin 1 → Fin 3 ⊕ Bool)
    (Fin.elim0 : Fin 0 → Fin 2 → Fin 3 ⊕ Bool) queryKeys
    (by decide : 3 + (0 + 5) = BitonicSort.arity 3)
  (List.finRange 8).all fun raw =>
    ((c.evalVector interpretation ((BitString.equivFin 3).symm raw)).toArray).all (!·)

-- Empty keys match every source. All value assignments remain independent across bits.
/-- info: true -/
#guard_msgs in
#eval
  let sourceValues : Fin 2 → Fin 2 → Fin 4 ⊕ Bool := fun i bit =>
    .inl (finProdFinEquiv (i, bit))
  let c := batchOrCircuit (fun _ : Fin 2 => (Fin.elim0 : Fin 0 → Fin 4 ⊕ Bool))
    sourceValues (fun _ : Fin 3 => (Fin.elim0 : Fin 0 → Fin 4 ⊕ Bool))
  (List.finRange 16).all fun raw =>
    let x := (BitString.equivFin 4).symm raw
    let out := (c.evalVector interpretation x).get
    (List.finRange 3).all fun j => (List.finRange 2).all fun bit =>
      out (finProdFinEquiv (j, bit)) == (x (finProdFinEquiv ((0 : Fin 2), bit)) ||
        x (finProdFinEquiv ((1 : Fin 2), bit)))

-- Empty outputs and the entirely empty layout still have their charged preparation gates.
/-- info: (true, true, 3) -/
#guard_msgs in
#eval
  let noRequests := batchOrCircuit (fun _ : Fin 2 => (fun _ : Fin 1 => Sum.inr false))
    (fun _ : Fin 2 => (fun _ : Fin 1 => Sum.inr true))
    (Fin.elim0 : Fin 0 → Fin 1 → Fin 0 ⊕ Bool)
  let noValues := batchOrCircuit (fun _ : Fin 2 => (fun _ : Fin 1 => Sum.inr false))
    (fun _ : Fin 2 => (Fin.elim0 : Fin 0 → Fin 0 ⊕ Bool))
    (fun _ : Fin 3 => (fun _ : Fin 1 => Sum.inr false))
  let empty := batchOrCircuit (Fin.elim0 : Fin 0 → Fin 0 → Fin 0 ⊕ Bool)
    (Fin.elim0 : Fin 0 → Fin 0 → Fin 0 ⊕ Bool)
    (Fin.elim0 : Fin 0 → Fin 0 → Fin 0 ⊕ Bool)
  ((noRequests.evalVector interpretation Fin.elim0).toArray.isEmpty,
    (noValues.evalVector interpretation Fin.elim0).toArray.isEmpty, empty.size)

end CslibFrontierTests.BatchOr

end CslibFrontierTests.Merged.BatchOr

namespace CslibFrontierTests.Merged.Broadcast

namespace CslibFrontierTests.Broadcast

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open broadcastCircuit (header value)

private def weights : signature.Op → ℕ
  | .const false => 11
  | .const true => 13
  | .not => 7
  | .and => 3
  | .or => 5

-- Overlapping, repeated, and empty selectors for `Formula.equalBits`, and their weighted gate
-- costs.
example (x₀ : BitString 0) :
    (∀ x : BitString 3,
      (Formula.equalBits ![2, 0, 2] ![0, 0, 0]).eval interpretation x = true ↔ x 2 = x 0) ∧
    (Formula.equalBits (Fin.elim0 : Fin 0 → Fin 0) Fin.elim0).eval interpretation x₀ = true ∧
    (Formula.equalBits (![2, 0, 2] : Fin 3 → Fin 3) ![0, 0, 0]).cost weights = 97 ∧
    (Formula.equalBits (Fin.elim0 : Fin 0 → Fin 0) Fin.elim0).cost weights = 13 :=
  ⟨by decide +kernel, rfl, by decide +kernel, rfl⟩

private def key : Fin 1 → Fin 2 := fun _ => 0

-- A source sees only the preceding prefix; both destinations see the OR of both source values.
/-- info: true -/
#guard_msgs in
#eval ((broadcastCircuit key 1 4 2).evalVector interpretation
  ![false, false, true, false, false, false, false, true,
    false, true, false, false, false, true, false, true]).toArray ==
  #[false, false, true, false, false, false, true, true,
    false, true, true, true, false, true, true, true]

-- Destination payloads do not seed the scan, even when every input value is true.
/-- info: #[false, true, false, false, true, true, false, false] -/
#guard_msgs in
#eval ((broadcastCircuit key 1 2 2).evalVector interpretation
  ![false, true, true, true, true, true, true, true]).toArray

-- Metadata is first, tag second, key third; the missing key has no source.
private def metadataInput : BitString 15 :=
  ![true, false, false, true, false,
    false, true, false, false, true,
    true, true, true, true, true]

private def metadataKey : Fin 1 → Fin 3 := fun _ => 2

/-- info: true -/
#guard_msgs in
#eval ((broadcastCircuit metadataKey 1 3 2).evalVector interpretation metadataInput).toArray ==
  #[true, false, false, true, false, false, true, false,
    true, false, true, true, true, false, false]

-- The source-copy theorem applies to a concrete satisfiable sorted/unique-source contract.
example : value ((broadcastCircuit metadataKey 1 3 2).eval interpretation metadataInput)
    (1 : Fin 3) = value (headerWidth := 3) metadataInput (0 : Fin 3) := by
  apply eval_broadcastCircuit_value_of_unique_source (count := 3) (width := 2)
    metadataKey 1 metadataInput
    (source := 0) (destination := 1)
  · intro a b hab
    apply Pi.toLex_monotone
    revert a b
    decide +kernel
  all_goals decide +kernel

-- Empty keys give one segment, ordered only by tag.
/-- info: #[false, true, true, true, true, true] -/
#guard_msgs in
#eval ((broadcastCircuit (Fin.elim0 : Fin 0 → Fin 1) 0 3 1).evalVector interpretation
  ![false, true, true, false, true, false]).toArray

-- Empty value fields preserve every input bit while retaining shared key-test costs; weighted
-- costs and sizes match across empty/non-empty counts, widths, and keys.
example :
    (∀ x : BitString 8, (broadcastCircuit key 1 4 0).eval interpretation x = x) ∧
      (broadcastCircuit key 1 4 0).program.cost weights = 134 ∧
      (broadcastCircuit key 1 0 3).program.cost weights = 33 ∧
      (broadcastCircuit key 1 0 0).program.cost weights = 0 ∧
      (broadcastCircuit key 1 4 2).program.cost weights = 300 ∧
      (broadcastCircuit key 1 4 2).size = 56 ∧
      (broadcastCircuit (Fin.elim0 : Fin 0 → Fin 1) 0 3 2).program.cost weights = 167 := by
  refine ⟨?_, by decide +kernel, by decide +kernel, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel⟩
  intro x
  funext i
  obtain ⟨⟨record, bit⟩, rfl⟩ := (finProdFinEquiv (m := 4) (n := 2)).surjective i
  simpa only [header, BitString.block, Function.comp_apply, Fin.castAdd_zero,
    Fin.cast_refl, id_eq] using
    congrFun (eval_broadcastCircuit_header (width := 0) key 1 x record) bit

/-- info: #[] -/
#guard_msgs in
#eval ((broadcastCircuit key 1 0 3).evalVector interpretation Fin.elim0).toArray

-- A header key/tag projection is an ordinary wiring circuit; no new sorting wrapper is needed.
private def sortKey {h k : ℕ} (key : Fin k → Fin h) (tag : Fin h) (width : ℕ) :
    Circuit signature (h + width) (k + 1) :=
  Circuit.wiring signature (Fin.snoc (α := fun _ => Fin (h + width))
    (Fin.castAdd width ∘ key) (Fin.castAdd width tag))

example {h k width depth : ℕ} (key : Fin k → Fin h) (tag : Fin h)
    (x : BitString (BitonicSort.arity depth * (h + width)))
    (destination : Fin (BitonicSort.arity depth))
    (htag : header ((keyedSortCircuit (sortKey key tag width) depth true).eval interpretation x)
      destination tag = true) (bit : Fin width) :
    let sorted := (keyedSortCircuit (sortKey key tag width) depth true).eval interpretation x
    value ((broadcastCircuit key tag (BitonicSort.arity depth) width).eval interpretation sorted)
      destination bit = true ↔
      ∃ source, header sorted source ∘ key = header sorted destination ∘ key ∧
        header sorted source tag = false ∧ value sorted source bit = true := by
  dsimp only
  apply eval_broadcastCircuit_value_eq_true_iff key tag _ _ destination htag bit
  simpa only [sortKey, Circuit.eval_wiring, Fin.comp_snoc, Function.comp_assoc,
    Function.comp_apply, header] using
    monotone_keyedSortCircuit (sortKey key tag width) depth x

-- Compare the whole unsorted scan with a direct existential over constant-key intervals.
-- Also check the all-source OR specification whenever the input is sorted and tagged destination.
private def checkAll {h k : ℕ} (key : Fin k → Fin h) (tag : Fin h) (count width : ℕ) : Bool :=
  let circuit := broadcastCircuit key tag count width
  (List.finRange (2 ^ (count * (h + width)))).all fun raw =>
    let input := (BitString.equivFin (count * (h + width))).symm raw
    let output := (circuit.evalVector interpretation input).get
    let head := fun (record : Fin count) (bit : Fin h) =>
      input (finProdFinEquiv (record, Fin.castAdd width bit))
    let data := fun (record : Fin count) (bit : Fin width) =>
      input (finProdFinEquiv (record, Fin.natAdd h bit))
    let sameKey := fun a b => (List.finRange k).all fun i => head a (key i) == head b (key i)
    let ordered := (List.finRange count).all fun a => (List.finRange count).all fun b =>
      !decide (a ≤ b) ||
        compare (List.ofFn (Fin.snoc (α := fun _ => Bool) (head a ∘ key) (head a tag)))
          (List.ofFn (Fin.snoc (α := fun _ => Bool) (head b ∘ key) (head b tag))) != .gt
    (List.finRange count).all fun record =>
      ((List.finRange h).all fun bit =>
        output (finProdFinEquiv (record, Fin.castAdd width bit)) == head record bit) &&
      ((List.finRange width).all fun bit =>
        let expected := (List.finRange count).any fun source =>
          decide (source ≤ record) && !head source tag && data source bit &&
            ((List.finRange count).all fun i =>
              !decide (source ≤ i ∧ i ≤ record) || sameKey i record)
        let allSources := (List.finRange count).any fun source =>
          sameKey source record && !head source tag && data source bit
        output (finProdFinEquiv (record, Fin.natAdd h bit)) == expected &&
          (!(ordered && head record tag) || expected == allSources))

-- Three 4096-input families plus 64 empty-key inputs: 12,352 circuit evaluations.
/-- info: true -/
#guard_msgs in
#eval checkAll key 1 3 2 && checkAll key 1 4 1 &&
  checkAll (![2, 2] : Fin 2 → Fin 3) 1 3 1 &&
  checkAll (Fin.elim0 : Fin 0 → Fin 1) 0 3 1

end CslibFrontierTests.Broadcast

end CslibFrontierTests.Merged.Broadcast
