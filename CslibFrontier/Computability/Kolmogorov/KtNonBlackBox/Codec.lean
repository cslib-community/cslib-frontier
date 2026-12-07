/-
Copyright (c) 2026 Nissan Hajaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Kolmogorov.Conditional
public import CslibFrontier.Computability.Kolmogorov.NisanWigderson
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.BitString.Enumeration

/-!
# Bit-packed Nisan–Wigderson reconstruction codec and universal test evaluation

This module builds the concrete, data-level machinery needed to execute Nisan–Wigderson
reconstruction inside `universalTM` and `condUniversalTM` without black-box advice:

1. **Exact bit-packed reconstruction encoding (`packReconstruction`):**
   Given a `Design ℓ n a m`, a list code size `L`, a `Reconstruction D`, and a candidate index
   `k : Fin L`, `packReconstruction D L R k` serializes `(R, k)` into a raw bit list of **exact**
   length `Nat.clog 2 m + reconstructionBits D R.pos + Nat.clog 2 L`.
2. **Polynomial-time packed guess evaluator (`evalPackedGuess`):**
   Given `m`, `L`, the overlap coordinate lists `ov : List (List ℕ)` for `R.pos`, an input
   `x : List Bool`, a packed witness `w : List Bool`, and a test `evalTest : List Bool → Bool`,
   `evalPackedGuess` unpacks `R.pos`, the overlap truth tables, the candidate bit `R.bit`, and the
   tail `R.tail` in polynomial time and agrees with `R.guess test` on every input `x`.
3. **Self-referential program test evaluator (`evalProgramTest`):**
   Evaluates a universal machine description `Π : List Bool` on `m`-bit inputs for `T` steps via
   `universalTMRunFor`, certified `ComputableInPolyTime`.

## Main definitions

* `Cslib.Kolmogorov.KtNonBlackBox.encOverlapCoords`: unary-framed encoding of `List (List ℕ)`
  overlap-coordinate lists.
* `Cslib.Kolmogorov.KtNonBlackBox.overlapCoords`: sorted list of overlap coordinates for
  `D.overlap pos j`.
* `Cslib.Kolmogorov.KtNonBlackBox.allOverlapCoords`: overlap-coordinate lists for all `j < i`.
* `Cslib.Kolmogorov.KtNonBlackBox.packReconstruction`: exact-length bit serialization of
  `(R : Reconstruction D, k : Fin L)`.
* `Cslib.Kolmogorov.KtNonBlackBox.evalPackedGuess`: polynomial-time reconstruction guess from a
  packed witness and overlap lists.
* `Cslib.Kolmogorov.KtNonBlackBox.unpackCandidateIndex`: extracts the candidate index `k < L` from
  a packed witness.
* `Cslib.Kolmogorov.KtNonBlackBox.evalProgramTest`: evaluates a program description `Π` with step
  budget `T` as a Boolean test on `Fin m → Bool`.

## Main results

* `Cslib.Kolmogorov.KtNonBlackBox.length_packReconstruction`: exact bit length
  `Nat.clog 2 m + reconstructionBits D R.pos + Nat.clog 2 L`.
* `Cslib.Kolmogorov.KtNonBlackBox.evalPackedGuess_packReconstruction`: exact semantic agreement
  with `R.guess test`.
* `Cslib.Kolmogorov.KtNonBlackBox.unpackCandidateIndex_packReconstruction`: exact recovery of `k`.
* `Cslib.Kolmogorov.KtNonBlackBox.computableInPolyTime_evalPackedGuess`,
  `Cslib.Kolmogorov.KtNonBlackBox.computableInPolyTime_unpackCandidateIndex`,
  `Cslib.Kolmogorov.KtNonBlackBox.computableInPolyTime_evalProgramTestList`: polynomial-time
  certificates for all unpacking and self-referential test-evaluation primitives.
-/

public section

namespace Cslib.Kolmogorov.KtNonBlackBox

open Cslib Cslib.BitString Cslib.Crypto.PRG.NisanWigderson Finset
open Cslib.Kolmogorov DescriptionMethod
open _root_.Turing _root_.Turing.MultiTapeTM Universal ComputableInPolyTime

/-- Encoding of a list of overlap-coordinate lists (`List (List ℕ)`), with each inner list
and its coordinate indices framed in unary. -/
abbrev encOverlapCoords : List (List ℕ) ↪ List Bool :=
  encList (encList encUnary)

/-! ### Overlap coordinates and exact-length reconstruction packing -/

/-- Canonical sorted list of input coordinates in `D.overlap i j` (as `ℕ` indices in `Fin n`). -/
@[expose] def overlapCoords {ℓ n a m : ℕ} (D : Design ℓ n a m) (i : Fin m) (j : Fin i) :
    List ℕ :=
  List.ofFn fun r : Fin #(D.overlap i (Fin.castLE i.isLt.le j)) =>
    ((D.overlap i (Fin.castLE i.isLt.le j)).orderEmbOfFin rfl r).val

/-- Length of `overlapCoords D i j` equals `#(D.overlap i j)`. -/
@[simp]
theorem length_overlapCoords {ℓ n a m : ℕ} (D : Design ℓ n a m) (i : Fin m) (j : Fin i) :
    (overlapCoords D i j).length = #(D.overlap i (Fin.castLE i.isLt.le j)) := by
  simp [overlapCoords]

/-- The list of overlap coordinate lists for all earlier positions `j < i`. -/
@[expose] def allOverlapCoords {ℓ n a m : ℕ} (D : Design ℓ n a m) (i : Fin m) : List (List ℕ) :=
  (List.finRange i).map (overlapCoords D i)

@[simp]
theorem length_allOverlapCoords {ℓ n a m : ℕ} (D : Design ℓ n a m) (i : Fin m) :
    (allOverlapCoords D i).length = i := by
  simp [allOverlapCoords]

/-- Serializes the `j`-th overlap table of `R` as a list of `2 ^ #(D.overlap R.pos j)` bits,
indexed by `BitString.binaryWord` (most significant bit first). -/
private def packTable {ℓ n a m : ℕ} {D : Design ℓ n a m} (R : Reconstruction D) (j : Fin R.pos) :
    List Bool :=
  let S := D.overlap R.pos (Fin.castLE R.pos.isLt.le j)
  List.ofFn fun idx : Fin (2 ^ #S) =>
    R.table j fun p =>
      (BitString.binaryWord #S idx.val).getD ((S.orderIsoOfFin rfl).symm p).val false

@[simp]
private theorem length_packTable {ℓ n a m : ℕ} {D : Design ℓ n a m} (R : Reconstruction D)
    (j : Fin R.pos) :
    (packTable R j).length = 2 ^ #(D.overlap R.pos (Fin.castLE R.pos.isLt.le j)) := by
  simp [packTable]

/-- Serializes all overlap tables `j < R.pos` of `R` in order. -/
private def packTables {ℓ n a m : ℕ} {D : Design ℓ n a m} (R : Reconstruction D) : List Bool :=
  (List.finRange R.pos).flatMap (packTable R)

private theorem length_packTables {ℓ n a m : ℕ} {D : Design ℓ n a m} (R : Reconstruction D) :
    (packTables R).length =
      ∑ j : Fin R.pos, 2 ^ #(D.overlap R.pos (Fin.castLE R.pos.isLt.le j)) := by
  rw [packTables, List.length_flatMap]
  simp only [length_packTable]
  rw [Fin.sum_univ_def]

/-- Serializes the tail bits `R.tail` after position `R.pos` in order. -/
private def packTail {ℓ n a m : ℕ} {D : Design ℓ n a m} (R : Reconstruction D) : List Bool :=
  List.ofFn fun t : Fin (m - 1 - R.pos) =>
    R.tail ⟨⟨(R.pos : ℕ) + 1 + t.val, by have := t.isLt; have := R.pos.isLt; omega⟩,
      by simp only [Fin.lt_def]; have := t.isLt; omega⟩

@[simp]
private theorem length_packTail {ℓ n a m : ℕ} {D : Design ℓ n a m} (R : Reconstruction D) :
    (packTail R).length = m - 1 - R.pos := by
  simp [packTail]

/-- Exact-length raw bit serialization of `(R : Reconstruction D, k : Fin L)`.
The layout is:
1. `Nat.clog 2 m` bits for `R.pos` (`binaryWord`),
2. `packTables R` (`∑ j < R.pos, 2 ^ #(D.overlap R.pos j)` bits),
3. `[R.bit]` (1 bit),
4. `packTail R` (`m - 1 - R.pos` bits),
5. `Nat.clog 2 L` bits for `k` (`binaryWord`). -/
def packReconstruction {ℓ n a m : ℕ} (D : Design ℓ n a m) (L : ℕ)
    (R : Reconstruction D) (k : Fin L) : List Bool :=
  BitString.binaryWord (Nat.clog 2 m) R.pos.val ++
    packTables R ++
    [R.bit] ++
    packTail R ++
    BitString.binaryWord (Nat.clog 2 L) k.val

/-- **Exact bit length of `packReconstruction`**: equals
`Nat.clog 2 m + reconstructionBits D R.pos + Nat.clog 2 L`. -/
theorem length_packReconstruction {ℓ n a m L : ℕ} (D : Design ℓ n a m)
    (R : Reconstruction D) (k : Fin L) :
    (packReconstruction D L R k).length =
      Nat.clog 2 m + reconstructionBits D R.pos + Nat.clog 2 L := by
  have hpos : (R.pos : ℕ) < 2 ^ Nat.clog 2 m :=
    R.pos.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two m)
  have hk : (k : ℕ) < 2 ^ Nat.clog 2 L :=
    k.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two L)
  have hm : (R.pos : ℕ) < m := R.pos.isLt
  simp only [packReconstruction, List.length_append, BitString.length_binaryWord hpos,
    BitString.length_binaryWord hk, length_packTables, List.length_singleton, length_packTail,
    reconstructionBits]
  omega

/-! ### Saturating bounded power-of-two helper and packed decoding -/

/-- Computes `min cap (2 ^ coords.length)` by folding over `coords` with saturation at `cap`.
Every intermediate accumulator is at most `max cap 1`, keeping the unary representation polynomial
in `cap` and `coords.length`. -/
private def cappedPow2 (cap : ℕ) (coords : List ℕ) : ℕ :=
  coords.foldl (fun acc _ => min cap (2 * acc)) 1

private theorem min_double_step (cap acc : ℕ) :
    min cap (2 * min cap acc) = min cap (2 * acc) := by
  by_cases h : acc ≤ cap
  · rw [Nat.min_eq_right h]
  · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]

private theorem cappedPow2_eq (cap : ℕ) (hcap : 1 ≤ cap) (coords : List ℕ) :
    cappedPow2 cap coords = min cap (2 ^ coords.length) := by
  have hfold : ∀ (l : List ℕ) (init : ℕ),
      l.foldl (fun acc _ => min cap (2 * acc)) (min cap init) =
        min cap (init * 2 ^ l.length) := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a l ih =>
      intro init
      simp only [List.foldl_cons, List.length_cons]
      rw [min_double_step, ih, pow_succ', ← mul_assoc, mul_comm init 2]
  simpa [cappedPow2, Nat.min_eq_right hcap] using hfold coords 1

/-- Extracts `pos < m` from the prefix of length `Nat.clog 2 m` of `w`. -/
def unpackPos (m : ℕ) (w : List Bool) : ℕ :=
  min (m - 1) (BitString.boundedBinaryValue m (w.take (Nat.clog 2 m)))

theorem unpackPos_packReconstruction {ℓ n a m L : ℕ} (D : Design ℓ n a m)
    (R : Reconstruction D) (k : Fin L) :
    unpackPos m (packReconstruction D L R k) = R.pos.val := by
  have hpos : (R.pos : ℕ) < 2 ^ Nat.clog 2 m :=
    R.pos.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two m)
  have hlen : (BitString.binaryWord (Nat.clog 2 m) R.pos.val).length = Nat.clog 2 m :=
    BitString.length_binaryWord hpos
  have htake : (packReconstruction D L R k).take (Nat.clog 2 m) =
      BitString.binaryWord (Nat.clog 2 m) R.pos.val := by
    simp only [packReconstruction, List.append_assoc]
    exact List.take_left' hlen
  rw [unpackPos, htake, BitString.boundedBinaryValue_eq, BitString.binaryValue_binaryWord]
  have hm : (R.pos : ℕ) ≤ m - 1 := Nat.le_pred_of_lt R.pos.isLt
  have hm' : (R.pos : ℕ) ≤ m := R.pos.isLt.le
  omega

/-- Single fold step over `ov : List (List ℕ)`: given input `x`, remaining bit tape `rest`, and
accumulated prefix bits `pref`, looks up the entry indexed by `x` restricted to `coords` and drops
that table's `2 ^ coords.length` bits from `rest`. -/
private def unpackTableStep (x : List Bool) (state : List Bool × List Bool) (coords : List ℕ) :
    List Bool × List Bool :=
  let cap := state.1.length + 1
  let sz := cappedPow2 cap coords
  let bits := coords.map fun c => x.getD c false
  let idx := BitString.boundedBinaryValue sz bits
  let b := state.1.getD idx false
  (state.1.drop sz, state.2 ++ [b])

/-- Unpacks the `R.pos` prefix bits, `R.bit`, and `R.tail`, evaluates `evalTest` on the resulting
`m`-bit vector, and returns the `nextBitGuess` prediction. -/
def evalPackedGuess (m : ℕ) (ov : List (List ℕ)) (evalTest : List Bool → Bool)
    (w x : List Bool) : Bool :=
  let pos := unpackPos m w
  let afterPos := w.drop (Nat.clog 2 m)
  let folded := ov.foldl (unpackTableStep x) (afterPos, [])
  let bit := folded.1.headD false
  let tail := folded.1.tail.take (m - 1 - pos)
  let input := folded.2 ++ [bit] ++ tail
  if evalTest input then bit else !bit

/-- Extracts the candidate index `k < L` from `w : List Bool`, given `m` and the overlap list `ov`
for `R.pos`. -/
def unpackCandidateIndex (m L : ℕ) (ov : List (List ℕ)) (w : List Bool) : ℕ :=
  let pos := unpackPos m w
  let afterPos := w.drop (Nat.clog 2 m)
  let folded := ov.foldl (unpackTableStep []) (afterPos, [])
  let kBits := (folded.1.tail.drop (m - 1 - pos)).take (Nat.clog 2 L)
  min (L - 1) (BitString.boundedBinaryValue L kBits)

/-! ### Exact semantic correctness of `evalPackedGuess` and `unpackCandidateIndex` -/

private theorem foldl_unpackTableStep_packTables {ℓ n a m : ℕ} {D : Design ℓ n a m}
    (R : Reconstruction D) (x : Fin n → Bool) (suffix : List Bool) (k : ℕ)
    (hk : k ≤ R.pos.val) :
    ((List.finRange R.pos).take k |>.map (overlapCoords D R.pos)).foldl
      (unpackTableStep (List.ofFn x))
      ((List.finRange R.pos).flatMap (packTable R) ++ suffix, []) =
      (((List.finRange R.pos).drop k).flatMap (packTable R) ++ suffix,
        List.ofFn fun j : Fin k =>
          R.table ⟨j.val, j.isLt.trans_le hk⟩ fun p => x p.val) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hk_le : k ≤ R.pos.val := Nat.le_of_succ_le hk
    have hk_lt : k < (List.finRange R.pos).length := by simpa using hk
    rw [List.take_succ_eq_append_getElem hk_lt, List.map_append, List.map_singleton,
      List.foldl_append, List.foldl_cons, List.foldl_nil, ih hk_le]
    set j : Fin R.pos := ⟨k, hk⟩
    have hdrop : (List.finRange R.pos).drop k = j :: (List.finRange R.pos).drop (k + 1) := by
      have := List.cons_getElem_drop_succ (h := hk_lt)
      simpa [j] using this.symm
    rw [hdrop, List.flatMap_cons, List.append_assoc]
    set rest :=
      packTable R j ++ (((List.finRange R.pos).drop (k + 1)).flatMap (packTable R) ++ suffix)
    have hlen_table : (packTable R j).length = 2 ^ (overlapCoords D R.pos j).length := by
      simp [length_packTable, length_overlapCoords]
    have hsz : 2 ^ (overlapCoords D R.pos j).length ≤ rest.length := by
      rw [← hlen_table]
      simp [rest]
    have hcap : 1 ≤ rest.length + 1 := Nat.le_add_left 1 _
    have hpow : cappedPow2 (rest.length + 1) (overlapCoords D R.pos j) =
        2 ^ (overlapCoords D R.pos j).length := by
      rw [cappedPow2_eq _ hcap, Nat.min_eq_right (hsz.trans (Nat.le_succ _))]
    have hrest_drop : rest.drop (2 ^ (overlapCoords D R.pos j).length) =
        ((List.finRange R.pos).drop (k + 1)).flatMap (packTable R) ++ suffix := by
      dsimp only [rest]
      rw [← hlen_table, List.drop_left]
    set S := D.overlap R.pos (Fin.castLE R.pos.isLt.le j)
    set bits := (overlapCoords D R.pos j).map fun c => (List.ofFn x).getD c false
    have hbits_len : bits.length = #S := by
      simp [bits, overlapCoords, S]
    have hbits_lt : BitString.binaryValue bits < 2 ^ #S := by
      rw [← hbits_len]
      exact BitString.binaryValue_lt_two_pow bits
    have hidx : BitString.boundedBinaryValue (2 ^ (overlapCoords D R.pos j).length) bits =
        BitString.binaryValue bits := by
      rw [BitString.boundedBinaryValue_eq, length_overlapCoords]
      exact Nat.min_eq_right hbits_lt.le
    have hword_eq : BitString.binaryWord #S (BitString.binaryValue bits) = bits := by
      apply BitString.binaryValue_injective_of_length_eq
      · rw [BitString.length_binaryWord hbits_lt, hbits_len]
      · exact BitString.binaryValue_binaryWord #S (BitString.binaryValue bits)
    have hbit_val : rest.getD (BitString.binaryValue bits) false =
        R.table j (fun p => x p.val) := by
      dsimp only [rest]
      have hidx_lt : BitString.binaryValue bits < (packTable R j).length := by
        simpa [length_packTable] using hbits_lt
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hidx_lt,
        List.getElem?_eq_getElem hidx_lt, Option.getD_some]
      simp only [packTable, List.getElem_ofFn]
      congr 1
      funext p
      have hp_lt : ((S.orderIsoOfFin rfl).symm p).val < #S :=
        ((S.orderIsoOfFin rfl).symm p).isLt
      have hbit_idx : ((S.orderIsoOfFin rfl).symm p).val < bits.length := hbits_len.symm ▸ hp_lt
      rw [hword_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbit_idx, Option.getD_some]
      simp only [bits, overlapCoords, List.getElem_map, List.getElem_ofFn]
      have hx_lt : ((S.orderEmbOfFin rfl) ((S.orderIsoOfFin rfl).symm p)).val < n :=
        ((S.orderEmbOfFin rfl) ((S.orderIsoOfFin rfl).symm p)).isLt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp),
        Option.getD_some, List.getElem_ofFn]
      have hord : (S.orderEmbOfFin rfl) ((S.orderIsoOfFin rfl).symm p) = p.val := by
        rw [← Finset.coe_orderIsoOfFin_apply S rfl, OrderIso.apply_symm_apply]
      rw [hord]
    have hj_eq : (List.finRange R.pos)[k] = j := by simp [j]
    refine Prod.ext ?_ ?_
    · rw [hj_eq]
      dsimp only [unpackTableStep]
      rw [hpow, hrest_drop]
    · rw [hj_eq]
      dsimp only [unpackTableStep]
      rw [hpow, length_overlapCoords, ← length_overlapCoords D R.pos j, hidx, hbit_val]
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
      simp only [List.length_append, List.length_ofFn, List.length_singleton] at hi₁ hi₂
      by_cases hik : i < k
      · rw [List.getElem_append_left (by simpa using hik)]
        simp only [List.getElem_ofFn]
      · obtain rfl : i = k := by omega
        rw [List.getElem_append_right (by simp)]
        simp only [List.length_ofFn, Nat.sub_self, List.getElem_singleton, List.getElem_ofFn]
        rfl

private theorem drop_clog_packReconstruction {ℓ n a m L : ℕ} (D : Design ℓ n a m)
    (R : Reconstruction D) (k : Fin L) :
    (packReconstruction D L R k).drop (Nat.clog 2 m) =
      packTables R ++ ([R.bit] ++ packTail R ++ BitString.binaryWord (Nat.clog 2 L) k.val) := by
  have hpos_lt : (R.pos : ℕ) < 2 ^ Nat.clog 2 m :=
    R.pos.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two m)
  have hlen_pos : (BitString.binaryWord (Nat.clog 2 m) R.pos.val).length = Nat.clog 2 m :=
    BitString.length_binaryWord hpos_lt
  simp only [packReconstruction, List.append_assoc]
  exact List.drop_left' hlen_pos

/-- **Exact correctness of `evalPackedGuess`**: on `packReconstruction D L R k` and input `x`,
`evalPackedGuess` computes `R.guess test x` whenever `evalTest` agrees with `test` on `m`-bit
lists. -/
theorem evalPackedGuess_packReconstruction {ℓ n a m L : ℕ} {D : Design ℓ n a m}
    (R : Reconstruction D) (k : Fin L) (test : (Fin m → Bool) → Bool)
    (evalTest : List Bool → Bool)
    (heval : ∀ y : Fin m → Bool, evalTest (List.ofFn y) = test y)
    (x : Fin n → Bool) :
    evalPackedGuess m (allOverlapCoords D R.pos) evalTest
      (packReconstruction D L R k) (List.ofFn x) = R.guess test x := by
  have hdrop_pos := drop_clog_packReconstruction D R k
  have hfold := foldl_unpackTableStep_packTables R x
    ([R.bit] ++ packTail R ++ BitString.binaryWord (Nat.clog 2 L) k.val) R.pos.val le_rfl
  have hall_eq : allOverlapCoords D R.pos =
      ((List.finRange R.pos).take R.pos.val).map (overlapCoords D R.pos) := by
    simp [allOverlapCoords]
  have hdrop_all : (List.finRange R.pos).drop R.pos.val = [] := by
    simp
  simp only [evalPackedGuess, unpackPos_packReconstruction, hdrop_pos, hall_eq, packTables]
  rw [hfold, hdrop_all, List.flatMap_nil, List.nil_append]
  have hbit : ([R.bit] ++ packTail R ++ BitString.binaryWord (Nat.clog 2 L) k.val).headD false =
      R.bit := by
    rfl
  have htail : (([R.bit] ++ packTail R ++ BitString.binaryWord (Nat.clog 2 L) k.val).tail.take
      (m - 1 - R.pos.val)) = packTail R := by
    change (packTail R ++ BitString.binaryWord (Nat.clog 2 L) k.val).take (m - 1 - R.pos.val) =
      packTail R
    exact List.take_left' (length_packTail R)
  rw [hbit, htail]
  have hinput_eq :
      (List.ofFn fun j : Fin R.pos.val =>
        R.table ⟨j.val, j.isLt⟩ fun p => x p.val) ++ ([R.bit] ++ packTail R) =
      List.ofFn fun j : Fin m =>
        if hlt : (j : ℕ) < R.pos then R.table ⟨j, hlt⟩ fun p => x p.val
        else if j = R.pos then R.bit else R.pad j := by
    refine List.ext_getElem ?_ fun i hi₁ hi₂ => ?_
    · have hm : (R.pos : ℕ) < m := R.pos.isLt
      simp only [List.length_append, List.length_ofFn, List.length_singleton, length_packTail]
      omega
    · simp only [List.length_ofFn] at hi₂
      simp only [List.getElem_ofFn]
      by_cases hlt : i < R.pos.val
      · have hlt' : i < (List.ofFn fun j : Fin R.pos.val =>
            R.table ⟨j.val, j.isLt⟩ fun p => x p.val).length := by simpa using hlt
        rw [List.getElem_append_left hlt']
        simp [hlt]
      · have hge : R.pos.val ≤ i := Nat.le_of_not_lt hlt
        rw [List.getElem_append_right (by simpa using hge)]
        by_cases heq : i = R.pos.val
        · subst heq
          simp
        · have hgt : R.pos.val < i := Nat.lt_of_le_of_ne hge (Ne.symm heq)
          have hne : (⟨i, hi₂⟩ : Fin m) ≠ R.pos := fun h => heq (congrArg Fin.val h)
          rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_singleton, packTail, List.getElem_ofFn, hlt, ↓reduceDIte,
            Reconstruction.pad, show R.pos < ⟨i, hi₂⟩ from hgt, hne, ↓reduceIte]
          congr 1
          ext
          dsimp
          rw [List.length_ofFn]
          omega
  rw [← List.append_assoc] at hinput_eq
  rw [hinput_eq, heval]
  rfl

/-- **Exact recovery of the candidate index `k`** from `packReconstruction D L R k`. -/
theorem unpackCandidateIndex_packReconstruction {ℓ n a m L : ℕ} (D : Design ℓ n a m)
    (R : Reconstruction D) (k : Fin L) :
    unpackCandidateIndex m L (allOverlapCoords D R.pos) (packReconstruction D L R k) = k.val := by
  have hdrop_pos := drop_clog_packReconstruction D R k
  have hfold := foldl_unpackTableStep_packTables R (fun _ => false)
    ([R.bit] ++ packTail R ++ BitString.binaryWord (Nat.clog 2 L) k.val) R.pos.val le_rfl
  have hofFn_false : List.ofFn (fun _ : Fin n => false) = List.replicate n false := by
    simp [List.ofFn_const]
  -- `unpackTableStep []` agrees with `unpackTableStep (List.replicate n false)` since `getD false`
  -- returns `false` on both `[]` and `List.replicate n false`.
  have hstep_eq : unpackTableStep [] = unpackTableStep (List.replicate n false) := by
    funext state coords
    have hmap_empty :
        List.map (fun c => ([] : List Bool).getD c false) coords =
          List.map (fun c => (List.replicate n false).getD c false) coords :=
      List.map_congr_left fun c _ => by simp [List.getD_eq_getElem?_getD]
    simp only [unpackTableStep, hmap_empty]
  have hall_eq : allOverlapCoords D R.pos =
      ((List.finRange R.pos).take R.pos.val).map (overlapCoords D R.pos) := by
    simp [allOverlapCoords]
  have hdrop_all : (List.finRange R.pos).drop R.pos.val = [] := by simp
  simp only [unpackCandidateIndex, unpackPos_packReconstruction, hdrop_pos, hall_eq, hstep_eq,
    ← hofFn_false, packTables]
  rw [hfold, hdrop_all, List.flatMap_nil, List.nil_append]
  have htail_drop :
      (([R.bit] ++ packTail R ++ BitString.binaryWord (Nat.clog 2 L) k.val).tail.drop
        (m - 1 - R.pos.val)) = BitString.binaryWord (Nat.clog 2 L) k.val := by
    change (packTail R ++ BitString.binaryWord (Nat.clog 2 L) k.val).drop (m - 1 - R.pos.val) =
      BitString.binaryWord (Nat.clog 2 L) k.val
    exact List.drop_left' (length_packTail R)
  have hk_lt : (k : ℕ) < 2 ^ Nat.clog 2 L :=
    k.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two L)
  have hkbits : (BitString.binaryWord (Nat.clog 2 L) k.val).take (Nat.clog 2 L) =
      BitString.binaryWord (Nat.clog 2 L) k.val :=
    List.take_of_length_le (BitString.length_binaryWord hk_lt).le
  rw [htail_drop, hkbits, BitString.boundedBinaryValue_eq, BitString.binaryValue_binaryWord]
  have hk_le : (k : ℕ) ≤ L - 1 := Nat.le_pred_of_lt k.isLt
  have hk_le' : (k : ℕ) ≤ L := k.isLt.le
  omega

/-! ### Self-referential universal program test evaluator -/

/-- Evaluates a universal machine description `prog : List Bool` on a Boolean vector `y : List Bool`
with step budget `T : ℕ`, returning `true` iff
`universalTMRunFor (frame prog ++ y) T = some [true]`. -/
@[expose] def evalProgramTestList (prog : List Bool) (T : ℕ) (y : List Bool) : Bool :=
  universalTMRunFor (delimit prog ++ y) T == some [true]

/-- Curried `Fin m → Bool` view of `evalProgramTestList`. -/
@[expose] def evalProgramTest {m : ℕ} (prog : List Bool) (T : ℕ) (y : Fin m → Bool) : Bool :=
  evalProgramTestList prog T (List.ofFn y)

/-- If machine description `prog` outputs `[test y]` on `y` within `T` steps under `universalTM`
(i.e. `[test y] ∈ universalTMRunFor (frame prog ++ List.ofFn y) T`), then
`evalProgramTest prog T = test`. -/
theorem evalProgramTest_eq {m : ℕ} {prog : List Bool} {T : ℕ} {test : (Fin m → Bool) → Bool}
    (hprog : ∀ y : Fin m → Bool, [test y] ∈ universalTMRunFor (delimit prog ++ List.ofFn y) T) :
    evalProgramTest prog T = test := by
  funext y
  have hmem := Option.mem_def.mp (hprog y)
  simp only [evalProgramTest, evalProgramTestList, hmem]
  cases test y <;> simp

/-- In particular, if a finite-state multi-tape Turing machine `tm` computes
`List.ofFn y ↦ [test y]` within `T` steps, then its machine header `eDesc (desc eS eBit tm)`
satisfies the premise of `evalProgramTest_eq`. -/
theorem evalProgramTest_eq_of_multiTapeTM {k m : ℕ} {State : Type} [Fintype State]
    (eS : State ↪ ℕ) (tm : MultiTapeTM k Bool State) {T : ℕ}
    {test : (Fin m → Bool) → Bool}
    (htm : ∀ y : Fin m → Bool,
      tm.RunsInTime (List.ofFn y) T ∧ tm.Computes (List.ofFn y) [test y]) :
    evalProgramTest (eDesc (desc eS eBit tm)) T = test := by
  refine evalProgramTest_eq fun y => ?_
  rw [universalTMRunFor_delimit_eDesc_append]
  have hmem := (DescriptionMethod.mem_ofMultiTapeTM_runFor_iff).mpr (htm y)
  exact hmem

/-! ### Polynomial-time certificates for all codec primitives -/

private theorem computableInPolyTime_singletonBit {γ : Type} {encIn : γ ↪ List Bool}
    {b : γ → Bool} (hb : ComputableInPolyTime b encIn encBool) :
    ComputableInPolyTime (fun a => [b a]) encIn encBits :=
  (ite' hb (const (encOut := encBits) [true]) (const (encOut := encBits) [false])).of_enc_eq
    fun a => by cases b a <;> rfl

/-- `cappedPow2` is computable in polynomial time when `cap` is given in unary. -/
private theorem computableInPolyTime_cappedPow2 {γ : Type} {encIn : γ ↪ List Bool}
    {cap : γ → ℕ} {coords : γ → List ℕ}
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hcoords : ComputableInPolyTime coords encIn (encList encUnary)) :
    ComputableInPolyTime (fun a => cappedPow2 (cap a) (coords a)) encIn encUnary := by
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => min p.1.1 (2 * p.1.2))
      (encProd (encProd encUnary encUnary) encUnary) encUnary := by
    have h1 := (fst encUnary encUnary).comp (fst (encProd encUnary encUnary) encUnary)
    have h2 := (snd encUnary encUnary).comp (fst (encProd encUnary encUnary) encUnary)
    have h2x := unary_mul.comp ((const (encIn := encProd (encProd encUnary encUnary) encUnary)
      (encOut := encUnary) 2).prod h2)
    exact unary_min.comp (h1.prod h2x)
  obtain ⟨cc, dc, hc⟩ := hcap.polyBounded_length.exists_le
  refine foldlWith (encA := encUnary) (encB := encUnary) (encL := encList encUnary)
    (encP := encUnary) hcap hcoords (const 1) (step := fun c acc _ => min c (2 * acc)) hstep
    (B := fun a => max (cap a) 1 + 1) ?_ fun a i _ => ?_
  · refine PolyBounded.of_forall_le (cc + 2) dc fun a => ?_
    have ha := hc a
    simp only [encUnary_apply, List.length_replicate] at ha
    have h1 : 1 ≤ ((encIn a).length + 1) ^ dc := Nat.one_le_pow _ _ (Nat.succ_pos _)
    calc max (cap a) 1 + 1 ≤ cap a + 2 := by omega
      _ ≤ cc * ((encIn a).length + 1) ^ dc + 2 * 1 := Nat.add_le_add ha (by omega)
      _ ≤ cc * ((encIn a).length + 1) ^ dc + 2 * ((encIn a).length + 1) ^ dc :=
        Nat.add_le_add_left (Nat.mul_le_mul_left 2 h1) _
      _ = (cc + 2) * ((encIn a).length + 1) ^ dc := by ring
  · simp only [encUnary_apply, List.length_replicate]
    induction (coords a).take i using List.reverseRecOn with
    | nil => simp
    | append_singleton l b ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      have := Nat.min_le_left (cap a) (2 * l.foldl (fun acc _ => min (cap a) (2 * acc)) 1)
      omega

/-- `unpackPos` is computable in polynomial time when `m` is given in unary. -/
@[fun_prop]
theorem computableInPolyTime_unpackPos {γ : Type} {encIn : γ ↪ List Bool}
    {m : γ → ℕ} {w : γ → List Bool}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun a => unpackPos (m a) (w a)) encIn encUnary := by
  unfold unpackPos
  have hclog : ComputableInPolyTime (fun a => Nat.clog 2 (m a)) encIn encUnary :=
    (unary_clog_const 2).comp hm
  have htake : ComputableInPolyTime (fun a => (w a).take (Nat.clog 2 (m a))) encIn encBits :=
    bitsTakeWithInput hw hclog
  have hval := bitsBoundedBinaryValueWithInput hm htake
  exact unary_min.comp ((hm.unary_sub' (const 1)).prod hval)

/-- `unpackTableStep` is computable in polynomial time. -/
private theorem computableInPolyTime_unpackTableStep :
    ComputableInPolyTime
      (fun p : (List Bool × (List Bool × List Bool)) × List ℕ =>
        unpackTableStep p.1.1 p.1.2 p.2)
      (encProd (encProd encBits (encProd encBits encBits)) (encList encUnary))
      (encProd encBits encBits) := by
  have hp1 := fst (encProd encBits (encProd encBits encBits)) (encList encUnary)
  have hcoords := snd (encProd encBits (encProd encBits encBits)) (encList encUnary)
  have hx := (fst encBits (encProd encBits encBits)).comp hp1
  have hst := (snd encBits (encProd encBits encBits)).comp hp1
  have hrest := (fst encBits encBits).comp hst
  have hpref := (snd encBits encBits).comp hst
  have hcap := (length_bits.comp hrest).unary_add' (const 1)
  have hsz := computableInPolyTime_cappedPow2 hcap hcoords
  have hbits : ComputableInPolyTime
      (fun p : (List Bool × (List Bool × List Bool)) × List ℕ =>
        p.2.map fun c => p.1.1.getD c false)
      (encProd (encProd encBits (encProd encBits encBits)) (encList encUnary))
      encBits :=
    listToBits.comp (mapWith
      (bitsGetDWithInput (fst encBits encUnary) (snd encBits encUnary) false)
      hx hcoords)
  have hidx := bitsBoundedBinaryValueWithInput hsz hbits
  have hb := bitsGetDWithInput hrest hidx false
  have hdrop := bitsDropWithInput hrest hsz
  have hpref' := bitsAppend hpref (computableInPolyTime_singletonBit hb)
  exact hdrop.prod hpref'

/-- `evalProgramTestList` is computable in polynomial time in `(prog, T, y)`. -/
@[fun_prop]
theorem computableInPolyTime_evalProgramTestList {γ : Type} {encIn : γ ↪ List Bool}
    {prog : γ → List Bool} {T : γ → ℕ} {y : γ → List Bool}
    (hprog : ComputableInPolyTime prog encIn encBits)
    (hT : ComputableInPolyTime T encIn encUnary)
    (hy : ComputableInPolyTime y encIn encBits) :
    ComputableInPolyTime (fun a => evalProgramTestList (prog a) (T a) (y a)) encIn encBool := by
  unfold evalProgramTestList
  have hin := bitsAppend (delimit.comp hprog) hy
  have hrun := computableInPolyTime_universalTMRunFor.comp (hin.prod hT)
  exact (hrun.decide_eq' ((optionSome encBits).comp (const [true]))).of_enc_eq fun a =>
    congrArg encBool (Bool.eq_iff_iff.mpr (beq_iff_eq.trans decide_eq_true_iff.symm))

/-- Folding `unpackTableStep x` over `ov` is computable in polynomial time. -/
private theorem computableInPolyTime_foldl_unpackTableStep {γ : Type} {encIn : γ ↪ List Bool}
    {x : γ → List Bool} {ov : γ → List (List ℕ)} {init : γ → List Bool}
    (hx : ComputableInPolyTime x encIn encBits)
    (hov : ComputableInPolyTime ov encIn encOverlapCoords)
    (hinit : ComputableInPolyTime init encIn encBits) :
    ComputableInPolyTime
      (fun a => (ov a).foldl (unpackTableStep (x a)) (init a, []))
      encIn (encProd encBits encBits) := by
  obtain ⟨cI, dI, hI⟩ := hinit.polyBounded_length.exists_le
  obtain ⟨cO, dO, hO⟩ := hov.polyBounded_length.exists_le
  have hstep_len (x0 : List Bool) (st : List Bool × List Bool) (coords : List ℕ) :
      (unpackTableStep x0 st coords).1.length ≤ st.1.length ∧
      (unpackTableStep x0 st coords).2.length = st.2.length + 1 := by
    simp only [unpackTableStep, List.length_drop, List.length_append, List.length_singleton]
    exact ⟨Nat.sub_le _ _, trivial⟩
  have hfold_len (x0 : List Bool) (l : List (List ℕ)) (r0 p0 : List Bool) :
      (l.foldl (unpackTableStep x0) (r0, p0)).1.length ≤ r0.length ∧
      (l.foldl (unpackTableStep x0) (r0, p0)).2.length = p0.length + l.length := by
    induction l generalizing r0 p0 with
    | nil => simp
    | cons c l ih =>
      simp only [List.foldl_cons, List.length_cons]
      have h1 := hstep_len x0 (r0, p0) c
      dsimp only at h1
      have h2 := ih (unpackTableStep x0 (r0, p0) c).1 (unpackTableStep x0 (r0, p0) c).2
      rw [Prod.eta] at h2
      omega
  have hov_len_le (l : List (List ℕ)) :
      l.length ≤ (encOverlapCoords l).length :=
    SizedListEncoding.length_le (encA := encList encUnary) (encL := encOverlapCoords) l
  refine foldlWith (encA := encList encUnary) (encB := encProd encBits encBits)
    (encL := encOverlapCoords) (encP := encBits)
    hx hov (hinit.prod (const [])) computableInPolyTime_unpackTableStep
    (B := fun a => 2 * (cI * ((encIn a).length + 1) ^ dI +
      cO * ((encIn a).length + 1) ^ dO) + 1)
    ?_ fun a i _ => ?_
  · refine PolyBounded.of_forall_le (2 * (cI + cO) + 1) (max dI dO) fun a => ?_
    have h1 : 1 ≤ ((encIn a).length + 1) ^ max dI dO := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hdI : ((encIn a).length + 1) ^ dI ≤ ((encIn a).length + 1) ^ max dI dO :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
    have hdO : ((encIn a).length + 1) ^ dO ≤ ((encIn a).length + 1) ^ max dI dO :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
    nlinarith
  · rcases hfold_len (x a) ((ov a).take i) (init a) [] with ⟨hf1, hf2⟩
    have htake : ((ov a).take i).length ≤ (encOverlapCoords (ov a)).length := by
      rw [List.length_take]
      exact (Nat.min_le_right _ _).trans (hov_len_le (ov a))
    have h1 := hI a
    have h2 := hO a
    simp only [length_encProd, encBits_apply, List.length_nil, zero_add] at hf2 h1 ⊢
    omega

/-- `evalPackedGuess` is computable in polynomial time whenever `m`, `ov`, `w`, `x`, and
`evalTest` are computable in polynomial time. -/
theorem computableInPolyTime_evalPackedGuess {γ : Type} {encIn : γ ↪ List Bool}
    {m : γ → ℕ} {ov : γ → List (List ℕ)} {w x : γ → List Bool}
    {evalTest : γ → List Bool → Bool}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hov : ComputableInPolyTime ov encIn encOverlapCoords)
    (hw : ComputableInPolyTime w encIn encBits)
    (hx : ComputableInPolyTime x encIn encBits)
    (heval : ComputableInPolyTime (fun p : γ × List Bool => evalTest p.1 p.2)
      (encProd encIn encBits) encBool) :
    ComputableInPolyTime
      (fun a => evalPackedGuess (m a) (ov a) (evalTest a) (w a) (x a)) encIn encBool := by
  unfold evalPackedGuess
  have hpos := computableInPolyTime_unpackPos hm hw
  have hclog := (unary_clog_const 2).comp hm
  have hafter := bitsDropWithInput hw hclog
  have hfold := computableInPolyTime_foldl_unpackTableStep hx hov hafter
  have hrest := hfold.fst'
  have hpref := hfold.snd'
  have hbit := (headD (encA := encBool) (encL := encBits) false).comp hrest
  have htailLen := (hm.unary_sub' (const 1)).unary_sub' hpos
  have htail := bitsTakeWithInput (bitsTail.comp hrest) htailLen
  have hinput := bitsAppend (bitsAppend hpref (computableInPolyTime_singletonBit hbit)) htail
  have hres := heval.comp (id'.prod hinput)
  exact ite' hres hbit (bool_not.comp hbit)

/-- `unpackCandidateIndex` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_unpackCandidateIndex {γ : Type} {encIn : γ ↪ List Bool}
    {m L : γ → ℕ} {ov : γ → List (List ℕ)} {w : γ → List Bool}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hL : ComputableInPolyTime L encIn encUnary)
    (hov : ComputableInPolyTime ov encIn encOverlapCoords)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime
      (fun a => unpackCandidateIndex (m a) (L a) (ov a) (w a)) encIn encUnary := by
  unfold unpackCandidateIndex
  have hpos := computableInPolyTime_unpackPos hm hw
  have hclogm := (unary_clog_const 2).comp hm
  have hclogL := (unary_clog_const 2).comp hL
  have hafter := bitsDropWithInput hw hclogm
  have hfold := computableInPolyTime_foldl_unpackTableStep (const []) hov hafter
  have hrest := hfold.fst'
  have htailLen := (hm.unary_sub' (const 1)).unary_sub' hpos
  have hkBits := bitsTakeWithInput (bitsDropWithInput (bitsTail.comp hrest) htailLen) hclogL
  have hval := bitsBoundedBinaryValueWithInput hL hkBits
  exact unary_min.comp ((hL.unary_sub' (const 1)).prod hval)

/-- Decoding `n.bits.reverse` with a power-of-two cap `2 ^ k` recovers `n` whenever
`n.bits.length ≤ k`. -/
theorem boundedBinaryValue_two_pow_bits_reverse {n k : ℕ} (hk : n.bits.length ≤ k) :
    BitString.boundedBinaryValue (2 ^ k) n.bits.reverse = n := by
  have hlt : n < 2 ^ k := by
    refine (Nat.lt_size_self n).trans_le ?_
    rw [← Nat.size_eq_bits_len]
    exact Nat.pow_le_pow_right two_pos hk
  rw [BitString.boundedBinaryValue_eq, BitString.binaryValue_reverse_bits,
    Nat.min_eq_right hlt.le]

/-- Shared padding-to-`timeBoundedAt` helper: turns a polynomial-time certificate on padded pairs
`(a, 2 ^ ν a)` into a `timeBoundedAt` bound with universal-TM simulation overhead. -/
theorem exists_timeBoundedAt_le_of_computableInO_pad {α : Type} {encIn : α ↪ List Bool}
    {f : α × ℕ → List Bool} {ν : α → ℕ}
    (hf : ComputableInPolyTime f (encProd encIn encUnary) encBits)
    (hν : ComputableInPolyTime ν encIn encUnary) :
    ∃ (C D c : ℕ), 1 ≤ C ∧ 1 ≤ D ∧
      ∀ a : α,
        timeBoundedAt (C * (2 ^ ν a) ^ D * ((encIn a).length + 1) ^ D) (f (a, 2 ^ ν a)) ≤
          ((encIn a).length + c : ℕ) := by
  obtain ⟨C, D, hO⟩ := hf.exists_computableInO_pad hν
  obtain ⟨c₀, ⟨k, State, hfin, tm, htm⟩, _⟩ := hO
  obtain ⟨c_sim, hsim⟩ := exists_etimeBoundedComplexity_universalTM_le_ofMultiTapeTM tm
  refine ⟨max (c₀ * C + c₀) 1, max D 1, c_sim, le_max_right _ _, le_max_right _ _, fun a => ?_⟩
  have hcomp := htm a
  have htm_le :
      (ofMultiTapeTM tm).etimeBoundedComplexity
          (c₀ * (C * 2 ^ (D * ν a) * ((encIn a).length + 1) ^ D + 1)) (f (a, 2 ^ ν a)) ≤
        ((encIn a).length : ℕ∞) :=
    etimeBoundedComplexity_ofMultiTapeTM_le hcomp.2.1 hcomp.1
  have h1 : 1 ≤ (2 ^ ν a) ^ max D 1 * ((encIn a).length + 1) ^ max D 1 :=
    Nat.mul_pos (Nat.pow_pos Nat.one_le_two_pow) (Nat.pow_pos (Nat.succ_pos _))
  have hT_le :
      c₀ * (C * 2 ^ (D * ν a) * ((encIn a).length + 1) ^ D + 1) ≤
        max (c₀ * C + c₀) 1 * (2 ^ ν a) ^ max D 1 * ((encIn a).length + 1) ^ max D 1 := by
    rw [Nat.mul_comm D (ν a), pow_mul]
    have hprod :
        C * (2 ^ ν a) ^ D * ((encIn a).length + 1) ^ D ≤
          C * ((2 ^ ν a) ^ max D 1 * ((encIn a).length + 1) ^ max D 1) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left C (Nat.mul_le_mul
        (Nat.pow_le_pow_right Nat.one_le_two_pow (le_max_left _ _))
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
    have hc1 : c₀ * (C * 1 + 1) ≤ max (c₀ * C + c₀) 1 := by
      have : c₀ * (C * 1 + 1) = c₀ * C + c₀ := by ring
      omega
    calc c₀ * (C * (2 ^ ν a) ^ D * ((encIn a).length + 1) ^ D + 1)
        ≤ c₀ * (C * ((2 ^ ν a) ^ max D 1 * ((encIn a).length + 1) ^ max D 1) +
            1 * ((2 ^ ν a) ^ max D 1 * ((encIn a).length + 1) ^ max D 1)) := by
          gcongr
          simpa using h1
      _ = (c₀ * C + c₀) * ((2 ^ ν a) ^ max D 1 * ((encIn a).length + 1) ^ max D 1) := by ring
      _ ≤ max (c₀ * C + c₀) 1 * (2 ^ ν a) ^ max D 1 * ((encIn a).length + 1) ^ max D 1 := by
          rw [mul_assoc]
          gcongr
          exact le_max_left _ _
  calc timeBoundedAt (max (c₀ * C + c₀) 1 * (2 ^ ν a) ^ max D 1 * ((encIn a).length + 1) ^ max D 1)
          (f (a, 2 ^ ν a))
      ≤ timeBoundedAt (c₀ * (C * 2 ^ (D * ν a) * ((encIn a).length + 1) ^ D + 1))
          (f (a, 2 ^ ν a)) := timeBoundedAt_anti hT_le
    _ ≤ (ofMultiTapeTM tm).etimeBoundedComplexity _ (f (a, 2 ^ ν a)) + c_sim := hsim _ _
    _ ≤ ((encIn a).length : ℕ∞) + c_sim := add_le_add_left htm_le _
    _ = ((encIn a).length + c_sim : ℕ) := by rw [Nat.cast_add]

end Cslib.Kolmogorov.KtNonBlackBox
