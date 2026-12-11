/-
Copyright (c) 2026 Nissan Hajaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Kolmogorov.Conditional
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.Reconstruction
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Bit-packed Nisan–Wigderson reconstruction codec and universal test evaluation

This module builds the concrete, data-level machinery needed to execute Nisan–Wigderson
reconstruction inside `universalTM` and `condUniversalTM` without black-box advice:

1. **Exact bit-packed reconstruction encoding (`packReconstruction`):**
   Given a `Design ℓ n a m`, a list code size `L`, a `Reconstruction D`, and a candidate index
   `k : Fin L`, `packReconstruction D L R k` serializes `(R, k)` into a raw bit list of **exact**
   length `Nat.clog 2 m + reconstructionBits D R.pos + Nat.clog 2 L`.
2. **Polynomial-time packed guess evaluator (`evalPackedGuess`):**
   Given `m`, the overlap coordinate lists `ov : List (List ℕ)` for `R.pos`, a test
   `evalTest : List Bool → Bool`, a packed witness `w : List Bool`, and an input `x : List Bool`,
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

private theorem length_binaryWord_pos {ℓ n a m : ℕ} {D : Design ℓ n a m}
    (R : Reconstruction D) :
    (BitString.binaryWord (Nat.clog 2 m) R.pos.val).length = Nat.clog 2 m :=
  BitString.length_binaryWord (R.pos.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two m))

/-- **Exact bit length of `packReconstruction`**: equals
`Nat.clog 2 m + reconstructionBits D R.pos + Nat.clog 2 L`. -/
theorem length_packReconstruction {ℓ n a m L : ℕ} (D : Design ℓ n a m)
    (R : Reconstruction D) (k : Fin L) :
    (packReconstruction D L R k).length =
      Nat.clog 2 m + reconstructionBits D R.pos + Nat.clog 2 L := by
  have hk : (k : ℕ) < 2 ^ Nat.clog 2 L :=
    k.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two L)
  have hm : (R.pos : ℕ) < m := R.pos.isLt
  simp only [packReconstruction, List.length_append, length_binaryWord_pos R,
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
  have htake : (packReconstruction D L R k).take (Nat.clog 2 m) =
      BitString.binaryWord (Nat.clog 2 m) R.pos.val := by
    simp only [packReconstruction, List.append_assoc]
    exact List.take_left' (length_binaryWord_pos R)
  rw [unpackPos, htake, BitString.boundedBinaryValue_eq, BitString.binaryValue_binaryWord]
  have hm : (R.pos : ℕ) < m := R.pos.isLt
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

private theorem unpackTableStep_packTable {ℓ n a m : ℕ} {D : Design ℓ n a m}
    (R : Reconstruction D) (x : Fin n → Bool) (j : Fin R.pos) (rest pref : List Bool) :
    unpackTableStep (List.ofFn x) (packTable R j ++ rest, pref) (overlapCoords D R.pos j) =
      (rest, pref ++ [R.table j fun p => x p.val]) := by
  set S := D.overlap R.pos (Fin.castLE R.pos.isLt.le j)
  set bits := (overlapCoords D R.pos j).map fun c => (List.ofFn x).getD c false
  have hlen : (packTable R j).length = 2 ^ #S := length_packTable R j
  have hpow : cappedPow2 ((packTable R j ++ rest).length + 1) (overlapCoords D R.pos j) =
      2 ^ #S := by
    have hle : 2 ^ #S ≤ (packTable R j ++ rest).length + 1 := by
      rw [List.length_append, hlen]
      omega
    rw [cappedPow2_eq _ (Nat.le_add_left 1 _), length_overlapCoords, Nat.min_eq_right hle]
  have hbits_len : bits.length = #S := by simp [bits, overlapCoords, S]
  have hbits_lt : BitString.binaryValue bits < 2 ^ #S :=
    hbits_len ▸ BitString.binaryValue_lt_two_pow bits
  have hidx : BitString.boundedBinaryValue (2 ^ #S) bits = BitString.binaryValue bits := by
    rw [BitString.boundedBinaryValue_eq, Nat.min_eq_right hbits_lt.le]
  have hword : BitString.binaryWord #S (BitString.binaryValue bits) = bits :=
    BitString.binaryValue_injective_of_length_eq
      (by rw [BitString.length_binaryWord hbits_lt, hbits_len])
      (BitString.binaryValue_binaryWord _ _)
  have hbit : (packTable R j ++ rest).getD (BitString.binaryValue bits) false =
      R.table j (fun p => x p.val) := by
    have hidx_lt : BitString.binaryValue bits < (packTable R j).length := hlen.symm ▸ hbits_lt
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hidx_lt,
      List.getElem?_eq_getElem hidx_lt, Option.getD_some]
    simp only [packTable, List.getElem_ofFn]
    congr 1
    funext p
    have hbit_idx : ((S.orderIsoOfFin rfl).symm p).val < bits.length :=
      hbits_len.symm ▸ ((S.orderIsoOfFin rfl).symm p).isLt
    rw [hword, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbit_idx, Option.getD_some]
    simp only [bits, overlapCoords, List.getElem_map, List.getElem_ofFn]
    rw [← Finset.coe_orderIsoOfFin_apply S rfl, OrderIso.apply_symm_apply,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
      List.getElem_ofFn]
  dsimp only [unpackTableStep]
  rw [hpow, show (packTable R j ++ rest).drop (2 ^ #S) = rest from hlen ▸ List.drop_left,
    hidx, hbit]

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
  | zero => simp
  | succ k ih =>
    have hk_lt : k < (List.finRange R.pos).length := by simpa using hk
    rw [List.take_succ_eq_append_getElem hk_lt, List.map_append, List.map_singleton,
      List.foldl_append, List.foldl_cons, List.foldl_nil, ih (Nat.le_of_succ_le hk)]
    set j : Fin R.pos := ⟨k, hk⟩
    have hdrop : (List.finRange R.pos).drop k = j :: (List.finRange R.pos).drop (k + 1) := by
      simpa [j] using (List.cons_getElem_drop_succ (h := hk_lt)).symm
    rw [hdrop, List.flatMap_cons, List.append_assoc,
      show (List.finRange R.pos)[k] = j by simp [j], unpackTableStep_packTable]
    congr 1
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
  simp only [packReconstruction, List.append_assoc]
  exact List.drop_left' (length_binaryWord_pos R)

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
`universalTMRunFor (delimit prog ++ y) T = some [true]`. -/
@[expose] def evalProgramTestList (prog : List Bool) (T : ℕ) (y : List Bool) : Bool :=
  universalTMRunFor (delimit prog ++ y) T == some [true]

/-- Curried `Fin m → Bool` view of `evalProgramTestList`. -/
@[expose] def evalProgramTest {m : ℕ} (prog : List Bool) (T : ℕ) (y : Fin m → Bool) : Bool :=
  evalProgramTestList prog T (List.ofFn y)

/-- If machine description `prog` outputs `[test y]` on `y` within `T` steps under `universalTM`
(i.e. `[test y] ∈ universalTMRunFor (delimit prog ++ List.ofFn y) T`), then
`evalProgramTest prog T = test`. -/
theorem evalProgramTest_eq {m : ℕ} {prog : List Bool} {T : ℕ} {test : (Fin m → Bool) → Bool}
    (hprog : ∀ y : Fin m → Bool, [test y] ∈ universalTMRunFor (delimit prog ++ List.ofFn y) T) :
    evalProgramTest prog T = test := by
  funext y
  have hmem := Option.mem_def.mp (hprog y)
  simp only [evalProgramTest, evalProgramTestList, hmem]
  cases test y <;> simp

/-! ### Polynomial-time certificates for all codec primitives -/

@[fun_prop]
private theorem computableInPolyTime_singletonBit {γ : Type} {encIn : γ ↪ List Bool}
    {b : γ → Bool} (hb : ComputableInPolyTime b encIn encBool) :
    ComputableInPolyTime (fun a => [b a]) encIn encBits :=
  (ite' hb (const (encOut := encBits) [true]) (const (encOut := encBits) [false])).of_enc_eq
    fun a => by cases b a <;> rfl

/-- `cappedPow2` is computable in polynomial time when `cap` is given in unary. -/
@[fun_prop]
private theorem computableInPolyTime_cappedPow2 {γ : Type} {encIn : γ ↪ List Bool}
    {cap : γ → ℕ} {coords : γ → List ℕ}
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hcoords : ComputableInPolyTime coords encIn (encList encUnary)) :
    ComputableInPolyTime (fun a => cappedPow2 (cap a) (coords a)) encIn encUnary := by
  obtain ⟨cc, dc, hc⟩ := hcap.polyBounded_length.exists_le
  refine foldlWith (encA := encUnary) (encB := encUnary) (encL := encList encUnary)
    (encP := encUnary) hcap hcoords (const 1) (step := fun c acc _ => min c (2 * acc))
    (by polytime) (B := fun a => max (cap a) 1 + 1) ?_ fun a i _ => ?_
  · refine PolyBounded.of_forall_le (cc + 2) dc fun a => ?_
    have ha := hc a
    simp only [encUnary_apply, List.length_replicate] at ha
    have h1 : 1 ≤ ((encIn a).length + 1) ^ dc := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hmax : max (cap a) 1 + 1 ≤ cap a + 2 := by omega
    nlinarith
  · simp only [encUnary_apply, List.length_replicate]
    induction (coords a).take i using List.reverseRecOn with
    | nil => simp
    | append_singleton l b _ =>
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
  polytime [unpackPos]

/-- `unpackTableStep` is computable in polynomial time. -/
private theorem computableInPolyTime_unpackTableStep :
    ComputableInPolyTime
      (fun p : (List Bool × (List Bool × List Bool)) × List ℕ =>
        unpackTableStep p.1.1 p.1.2 p.2)
      (encProd (encProd encBits (encProd encBits encBits)) (encList encUnary))
      (encProd encBits encBits) := by
  polytime [unpackTableStep]

/-- `evalProgramTestList` is computable in polynomial time in `(prog, T, y)`. -/
@[fun_prop]
theorem computableInPolyTime_evalProgramTestList {γ : Type} {encIn : γ ↪ List Bool}
    {prog : γ → List Bool} {T : γ → ℕ} {y : γ → List Bool}
    (hprog : ComputableInPolyTime prog encIn encBits)
    (hT : ComputableInPolyTime T encIn encUnary)
    (hy : ComputableInPolyTime y encIn encBits) :
    ComputableInPolyTime (fun a => evalProgramTestList (prog a) (T a) (y a)) encIn encBool := by
  have h : ComputableInPolyTime
      (fun a => decide (universalTMRunFor (delimit (prog a) ++ y a) (T a) = some [true]))
      encIn encBool := by
    polytime
  exact h.of_enc_eq fun a =>
    congrArg encBool (Bool.eq_iff_iff.mpr (beq_iff_eq.trans decide_eq_true_iff.symm))

/-- Folding `unpackTableStep x` over `ov` is computable in polynomial time. -/
@[fun_prop]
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
  have hfold_len (x0 : List Bool) (l : List (List ℕ)) (r0 p0 : List Bool) :
      (l.foldl (unpackTableStep x0) (r0, p0)).1.length ≤ r0.length ∧
      (l.foldl (unpackTableStep x0) (r0, p0)).2.length = p0.length + l.length := by
    induction l generalizing r0 p0 with
    | nil => simp
    | cons c l ih =>
      simp only [List.foldl_cons, List.length_cons]
      have h1 : (unpackTableStep x0 (r0, p0) c).1.length ≤ r0.length ∧
          (unpackTableStep x0 (r0, p0) c).2.length = p0.length + 1 := by
        simp [unpackTableStep]
      have h2 := ih (unpackTableStep x0 (r0, p0) c).1 (unpackTableStep x0 (r0, p0) c).2
      rw [Prod.eta] at h2
      omega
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
    have htake : ((ov a).take i).length ≤ (encOverlapCoords (ov a)).length :=
      (List.length_take ▸ Nat.min_le_right _ _).trans
        (SizedListEncoding.length_le (encA := encList encUnary) (encL := encOverlapCoords) (ov a))
    have h1 := hI a
    have h2 := hO a
    enc_len at h1 hf2 ⊢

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
  have heval' : ∀ {y : γ → List Bool}, ComputableInPolyTime y encIn encBits →
      ComputableInPolyTime (fun a => evalTest a (y a)) encIn encBool := fun hy =>
    heval.comp (id'.prod hy)
  polytime [evalPackedGuess]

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
  polytime [unpackCandidateIndex]

end Cslib.Kolmogorov.KtNonBlackBox
