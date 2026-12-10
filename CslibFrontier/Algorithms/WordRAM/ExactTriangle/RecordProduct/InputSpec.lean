/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Product.Input

/-!
# Raw matrix spans, query decoding, and local product input specification

These readback lemmas connect native raw matrix spans, interleaved coordinate words, and the
five-word scalar header to the unchanged `QueriedProduct.input` `State.init` convention. The
query list `decodedQueries` is the finite mathematical reading of actual native coordinate words;
the adapter copies those words unchanged and performs no uncharged query decoding operation.

## Main definitions

* `RecordProduct.decodedQueries`: mathematical reading of an interleaved native query block.

## Main results

* `RecordProduct.decodedQueries_length`: decoded query list retains the occurrence count.
* `RecordProduct.decodedQueries_get_val`: in-range native query words are recovered verbatim.
* `RecordProduct.decodedQueries_words`: in-range query words match the queried-product input.
* `RecordProduct.raw_left_words`, `RecordProduct.raw_right_words`: native row-major matrix spans
  match the left and right queried-product input blocks.
* `RecordProduct.original_header`, `RecordProduct.header_readback`: five-word header readback
  agrees with `QueriedProduct.input`.
* `RecordProduct.local_input`: header and three copied spans identify the entire original input.
-/

public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.RecordProduct

open Cslib.WordRAM
open Cslib.Algorithms.MatrixMultiplication.Schonhage
open Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage

/-- Mathematical reading of an existing interleaved native query block. The modulo is only
a total specification; actual producer coordinates are proved in range before using it. -/
@[expose] def decodedQueries {n : ℕ} (hn : 0 < n) (mem : ℕ → ℕ) (q Q : ℕ) :
    List (Fin n × Fin n) :=
  List.ofFn fun i : Fin Q =>
    (⟨mem (q + 2 * i.val) % n, Nat.mod_lt _ hn⟩,
      ⟨mem (q + 2 * i.val + 1) % n, Nat.mod_lt _ hn⟩)

/-- Decoding retains exactly the original occurrence count. -/
theorem decodedQueries_length {n : ℕ} (hn : 0 < n) (mem : ℕ → ℕ) (q Q : ℕ) :
    (decodedQueries hn mem q Q).length = Q := List.length_ofFn

/-- In-range actual query words are exactly the original coordinate values in the decoded
occurrence. The total specification's modulo does not change valid producer words. -/
theorem decodedQueries_get_val {n : ℕ} (hn : 0 < n) (mem : ℕ → ℕ) (q Q : ℕ)
    (i : Fin (decodedQueries hn mem q Q).length)
    (ha : mem (q + 2 * i.val) < n) (hb : mem (q + 2 * i.val + 1) < n) :
    ((decodedQueries hn mem q Q).get i).1.val = mem (q + 2 * i.val) ∧
      ((decodedQueries hn mem q Q).get i).2.val = mem (q + 2 * i.val + 1) := by
  rw [List.get_eq_getElem]
  simp only [decodedQueries, List.getElem_ofFn]
  exact ⟨Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb⟩

/-- Every actual in-range coordinate word reappears unchanged in the ordinary callee input. -/
theorem decodedQueries_words {m n q Q : ℕ} (hn : 0 < n) (mem : ℕ → ℕ)
    (X : Matrix (Fin n) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin n) ℤ)
    (hcoord : ∀ i < Q, mem (q + 2 * i) < n ∧ mem (q + 2 * i + 1) < n) :
    ∀ a < 2 * Q, mem (q + a) =
      (State.init (QueriedProduct.input true (19 * m) X Y
        (decodedQueries hn mem q Q)) : State 160).data.mem (5 + 2 * (n * D m) + a) := by
  intro a ha
  have hi : a / 2 < Q := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by omega)
  let i : Fin (decodedQueries hn mem q Q).length := ⟨a / 2, by
    rw [decodedQueries_length]
    exact hi⟩
  let s : Fin 2 := ⟨a % 2, Nat.mod_lt _ (by decide)⟩
  have hw := QueriedProduct.input_query_word true (19 * m) X Y (decodedQueries hn mem q Q) i s
  change (State.init (QueriedProduct.input true (19 * m) X Y
    (decodedQueries hn mem q Q)) : State 160).data.mem
      (QueriedProduct.queryInputBase m n + 2 * (a / 2) + a % 2) = _ at hw
  rw [show QueriedProduct.queryInputBase m n + 2 * (a / 2) + a % 2 =
    5 + 2 * (n * D m) + a by unfold QueriedProduct.queryInputBase; omega] at hw
  rw [hw]
  have hc := hcoord (a / 2) hi
  simp only [decodedQueries, List.get_ofFn, i, Fin.val_cast]
  by_cases hzero : a % 2 = 0
  · simp only [show s = 0 from Fin.ext hzero, ↓reduceIte, Nat.mod_eq_of_lt hc.1]
    congr 1
    omega
  · simp only [show s ≠ 0 from fun h => hzero (congrArg Fin.val h), ↓reduceIte,
      Nat.mod_eq_of_lt hc.2]
    congr 1
    omega

/-- A native left-matrix span reads exactly as the ordinary product's original raw input. -/
theorem raw_left_words {m n s : ℕ} (mem : ℕ → ℕ)
    (X : Matrix (Fin n) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin n) ℤ)
    (qs : List (Fin n × Fin n))
    (hX : ∀ (i : Fin n) (k : Fin (D m)), mem (s + (i.val * D m + k.val)) = (X i k).toNat) :
    ∀ a < n * D m, mem (s + a) =
      (State.init (QueriedProduct.input true (19 * m) X Y qs) : State 160).data.mem (5 + a) := by
  intro a ha
  have hd : 0 < D m := by change 0 < 4 ^ m; positivity
  have hi : a / D m < n := (Nat.div_lt_iff_lt_mul hd).mpr ha
  have hk : a % D m < D m := Nat.mod_lt _ hd
  have hw := QueriedProduct.input_matrix_word (L := 19 * m) true X Y qs false
    (a / D m) (a % D m) hi hk
  have he : a / D m * D m + a % D m = a := Nat.div_add_mod' a (D m)
  simp only [BandPreparation.matrixOffset, Bool.false_eq_true, ↓reduceIte, he,
    BandPreparation.matrixValues, QueriedProduct.entryWord, hi, hk, ↓reduceDIte] at hw
  rw [show 5 + a = a + 5 by omega, hw]
  simpa only [he] using hX ⟨a / D m, hi⟩ ⟨a % D m, hk⟩

/-- The right original block retains its `D×n` row-major order. -/
theorem raw_right_words {m n t : ℕ} (hn : 0 < n) (mem : ℕ → ℕ)
    (X : Matrix (Fin n) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin n) ℤ)
    (qs : List (Fin n × Fin n))
    (hY : ∀ (k : Fin (D m)) (i : Fin n), mem (t + (k.val * n + i.val)) = (Y k i).toNat) :
    ∀ a < n * D m, mem (t + a) =
      (State.init (QueriedProduct.input true (19 * m) X Y qs) : State 160).data.mem
        (5 + n * D m + a) := by
  intro a ha
  have hi : a % n < n := Nat.mod_lt _ hn
  have hk : a / n < D m := (Nat.div_lt_iff_lt_mul hn).mpr (by simpa only [Nat.mul_comm] using ha)
  have hw := QueriedProduct.input_matrix_word (L := 19 * m) true X Y qs true
    (a % n) (a / n) hi hk
  have he : a / n * n + a % n = a := Nat.div_add_mod' a n
  simp only [BandPreparation.matrixOffset, ↓reduceIte, he,
    BandPreparation.matrixValues, QueriedProduct.entryWord, hi, hk, ↓reduceDIte] at hw
  rw [show 5 + n * D m + a = a + n * D m + 5 by omega, hw]
  simpa only [he] using hY ⟨a / n, hk⟩ ⟨a % n, hi⟩

/-- The original product's first five memory words, including its actual payload length. -/
theorem original_header {m n : ℕ}
    (X : Matrix (Fin n) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin n) ℤ)
    (qs : List (Fin n × Fin n)) :
    (Block.mk 0 5).Realizes
      (State.init (QueriedProduct.input true (19 * m) X Y qs) : State 160).data.mem
      ![4 + 2 * (n * D m) + 2 * qs.length, 19 * m, m, n, qs.length] := by
  intro j
  change (State.init (QueriedProduct.input true (19 * m) X Y qs) : State 160).data.mem
    (0 + j.val) = _
  fin_cases j
  · change (QueriedProduct.input true (19 * m) X Y qs).length = _
    have h := QueriedProduct.input_length true (19 * m) X Y qs
    unfold QueriedProduct.inputEnd at h
    dsimp only [Matrix.cons_val_zero']
    omega
  · rfl
  · rfl
  · rfl
  · rfl

/-- Any memory block realizing the five header words agrees with the original `QueriedProduct`
header at offsets below `5`. -/
theorem header_readback {m n b : ℕ}
    (X : Matrix (Fin n) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin n) ℤ)
    (qs : List (Fin n × Fin n)) (mem : ℕ → ℕ)
    (hhead : (Block.mk b 5).Realizes mem
      ![4 + 2 * (n * D m) + 2 * qs.length, 19 * m, m, n, qs.length])
    {a : ℕ} (ha : a < 5) :
    mem (b + a) =
      (State.init (QueriedProduct.input true (19 * m) X Y qs) : State 160).data.mem a := by
  simpa only [Block.read, Nat.zero_add] using
    (hhead ⟨a, ha⟩).trans (original_header X Y qs ⟨a, ha⟩).symm

/-- Exact readback of the five header words and three copied spans identifies the entire
unchanged original input. This is a pure consequence of those native stores and copies. -/
theorem local_input {m n b : ℕ}
    (X : Matrix (Fin n) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin n) ℤ)
    (qs : List (Fin n × Fin n)) (mem : ℕ → ℕ)
    (hhead : (Block.mk b 5).Realizes mem
      ![4 + 2 * (n * D m) + 2 * qs.length, 19 * m, m, n, qs.length])
    (hleft : ∀ a < n * D m, mem (b + 5 + a) =
      (State.init (QueriedProduct.input true (19 * m) X Y qs) : State 160).data.mem (5 + a))
    (hright : ∀ a < n * D m, mem (b + 5 + n * D m + a) =
      (State.init (QueriedProduct.input true (19 * m) X Y qs) : State 160).data.mem
        (5 + n * D m + a))
    (hqueries : ∀ a < 2 * qs.length, mem (b + 5 + 2 * (n * D m) + a) =
      (State.init (QueriedProduct.input true (19 * m) X Y qs) : State 160).data.mem
        (5 + 2 * (n * D m) + a)) :
    ∀ a, a < QueriedProduct.inputEnd m n qs.length → mem (b + a) =
      (State.init (QueriedProduct.input true (19 * m) X Y qs) : State 160).data.mem a := by
  intro a ha
  unfold QueriedProduct.inputEnd at ha
  by_cases h5 : a < 5
  · exact header_readback X Y qs mem hhead h5
  by_cases hl : a < 5 + n * D m
  · simpa only [Nat.add_assoc, Nat.add_sub_of_le (by omega : 5 ≤ a)] using
      hleft (a - 5) (by omega)
  by_cases hr : a < 5 + 2 * (n * D m)
  · simpa only [Nat.add_assoc, ← Nat.add_assoc 5 (n * D m),
      Nat.add_sub_of_le (by omega : 5 + n * D m ≤ a)] using
      hright (a - (5 + n * D m)) (by omega)
  · simpa only [Nat.add_assoc, ← Nat.add_assoc 5 (2 * (n * D m)),
      Nat.add_sub_of_le (by omega : 5 + 2 * (n * D m) ≤ a)] using
      hqueries (a - (5 + 2 * (n * D m))) (by omega)

end Cslib.Algorithms.WordRAM.ExactTriangle.RecordProduct
