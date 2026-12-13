/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListToBits
public import CslibFrontier.Foundations.Data.BitString.List.Operations
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Foundations.Data.BitString.Enumeration
public import CslibFrontier.Foundations.Data.BitString.WordCount
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Padding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Polynomial-time bit-list operations

Raw bit strings and framed lists share the list and iteration calculus. Captured traversals,
Boolean folds, pointwise operations, majority and selected mask sums have compositional
certificates. Runtime dimensions are computed in unary. Enumeration additionally requires a
polynomial bound on the complete encoded output. The operations are total on empty and short lists.

## Main results

* `Turing.MultiTapeTM.ofBits_reverse`: agreement of the two binary-word conventions.
* `Turing.MultiTapeTM.ComputableInPolyTime.bitsBinaryValue`: binary-valued word decoding.
* `Turing.MultiTapeTM.ComputableInPolyTime.bitsLow`: fixed-width low-order binary digits.
* `Turing.MultiTapeTM.ComputableInPolyTime.bitsToList`, `.listToBits`: encoding conversion.
* `Turing.MultiTapeTM.ComputableInPolyTime.bitsFlatten`: concatenate computed raw words.
* `Turing.MultiTapeTM.ComputableInPolyTime.flatMapToBitsWithInput`: concatenate captured
  words over a framed list.
* `Turing.MultiTapeTM.ComputableInPolyTime.bitsFrame`, `.bitsPadWord`: self-delimiting
  framing and bounded padding, including arbitrary encoded inputs and overlong words.
* `Turing.MultiTapeTM.ComputableInPolyTime.bitsGetElem?`: optional lookup in raw bits.
* `Turing.MultiTapeTM.ComputableInPolyTime.mapToBitsWithInput`, `.bitsFilterWithInput`,
  `.bitsAnyWithInput`, `.bitsFoldlWithInput`, `.bitsZipWithInput`, and
  `Turing.MultiTapeTM.ComputableInPolyTime.bitsAllWithInput`: compositional bit operations.
* `Turing.MultiTapeTM.ComputableInPolyTime.bitsStrictMajority`, `.bitsSingle`, `.bitsSingles`,
  `.bitsXorSelected`, `.bitsXorWithInput`: finite-mask algorithms.
* `Turing.MultiTapeTM.ComputableInPolyTime.bitsCountPWithInput`,
  `Turing.MultiTapeTM.ComputableInPolyTime.bitsCountWithInput`: unary counts under captured
  predicates or computed labels.
* `Turing.MultiTapeTM.ComputableInPolyTime.bitsNonpositiveMarginWithInput`: compare the
  correct-vote count with the word length.
* `Turing.MultiTapeTM.ComputableInPolyTime.bitsEnumList`: output-bounded enumeration.
* `Turing.MultiTapeTM.ComputableInPolyTime.bitsEnumList_of_polyBounded`: enumeration of the words
  of a computed length `ℓ` when `2 ^ ℓ` is polynomially bounded.
* `Turing.MultiTapeTM.ComputableInPolyTime.bitsBoundedBinaryValue`: capped binary decoding
  to unary, with every intermediate accumulator bounded by the supplied cap.
* `Turing.MultiTapeTM.ComputableInPolyTime.bitsReplicate`: repeat a fixed bit.
* `Turing.MultiTapeTM.ComputableInPolyTime.bitsWordLt`: lexicographic word comparison.
* `Turing.MultiTapeTM.ComputableInPolyTime.bitsRowWithInput`: read one fixed-width row.
* `Turing.MultiTapeTM.ComputableInPolyTime.bitsRowsWithInput`: read a runtime number of rows.

## References

Adapted from Computability/Probabilistic/BitString.lean and
Computability/Probabilistic/UniformNat.lean and
Crypto/Computational/GoldreichLevin/WordDecoder.lean on the cslib `crypto` branch at
`5ff69ca93402e7c947208dc56396d6d86203ccd8`, using its machine-level kernel; derived certificates
here use plain independent resource bounds.
-/

public section

namespace Turing.MultiTapeTM

/-- Reversing a most-significant-first word gives its little-endian binary decoding. -/
theorem ofBits_reverse (w : List Bool) : ofBits w.reverse = Cslib.BitString.binaryValue w := by
  rw [ofBits, List.foldr_reverse, Cslib.BitString.binaryValue]
  congr 1 with v b : 2
  rw [Nat.bit_val]

/-- The encoding charges every bit and every delimiter in the enumerated words. -/
theorem length_encList_enumList (count : ℕ) :
    (encList encBits (Cslib.BitString.enumList count)).length =
      2 ^ count * (2 * count + 1) := by
  simp [encList, Cslib.BitString.enumList_eq_map_ofFn, List.length_flatMap, List.map_map,
    Function.comp_def]

namespace ComputableInPolyTime

/-- Frame the existing input encoding, charging every delimiter. -/
@[fun_prop]
theorem bitsFrame {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun a => Cslib.Encoding.delimit (enc a)) enc encBits :=
  delimit.comp (of_eq (f := enc) (encOut := encBits) fun _ => rfl)

/-- Saturating binary decoding to unary is polynomial time on arbitrary input words. -/
@[fun_prop]
theorem bitsBoundedBinaryValue : ComputableInPolyTime
    (fun p : ℕ × List Bool => Cslib.BitString.boundedBinaryValue p.1 p.2)
    (encProd encUnary encBits) encUnary := by
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × Bool => min p.1.1 (2 * p.1.2 + p.2.toNat))
      (encProd (encProd encUnary encUnary) encBool) encUnary :=
    unary_min.comp <|
      (fst' (fst' id')).prod
        (unary_add' (unary_mul' (const 2) (snd' (fst' id')))
          ((of_finite Bool.toNat).comp (snd' id')))
  apply foldlWith (encA := encBool) (encL := encBits) (encP := encUnary)
    (par := Prod.fst) (list := Prod.snd)
    (step := fun cap value bit => min cap (2 * value + bit.toNat))
    (fst encUnary encBits) (snd encUnary encBits) (const 0) hstep
    (B := fun p => p.1)
  · simpa only [encUnary_apply, List.length_replicate] using
      (fst encUnary encBits).polyBounded_length
  · intro p i _
    simpa only [encUnary_apply, List.length_replicate, Cslib.BitString.boundedBinaryValue] using
      Cslib.BitString.boundedBinaryValue_le p.1 (p.2.take i)

/-- Decode computed bits under a computed unary cap, fixing both intermediate encodings. -/
@[fun_prop]
theorem bitsBoundedBinaryValueWithInput {α : Type} {input : α ↪ List Bool}
    {cap : α → ℕ} {word : α → List Bool}
    (hcap : ComputableInPolyTime cap input encUnary)
    (hword : ComputableInPolyTime word input encBits) :
    ComputableInPolyTime (fun a => Cslib.BitString.boundedBinaryValue (cap a) (word a))
      input encUnary := bitsBoundedBinaryValue.comp (hcap.prod hword)

/-- Convert a binary value to unary under a computed unary bound. -/
theorem binary_to_unary_bounded {α : Type} {input : α ↪ List Bool} {value bound : α → ℕ}
    (hvalue : ComputableInPolyTime value input encNat)
    (hbound : ComputableInPolyTime bound input encUnary)
    (hle : ∀ a, value a ≤ bound a) :
    ComputableInPolyTime value input encUnary := by
  have hbits := (of_eq (f := encNat) (encOut := encBits) fun _ => rfl).comp hvalue
  have h := bitsBoundedBinaryValueWithInput hbound (bitsReverse.comp hbits)
  convert h using 1
  funext a
  simp only [Function.comp_apply, encNat_apply, Cslib.BitString.boundedBinaryValue_eq,
    Cslib.BitString.binaryValue_reverse_bits, Nat.min_eq_right (hle a)]

/-- Convert a raw bit string to the framed list encoding. -/
@[fun_prop]
theorem bitsToList : ComputableInPolyTime (fun l => l) encBits (encList encBool) :=
  ComputableInDegree.bitsToList.computableInPolyTime

/-- Optional lookup in a raw bit string, fixing the representation of the returned bit. -/
@[fun_prop]
theorem bitsGetElem? {α : Type} {input : α ↪ List Bool}
    {list : α → List Bool} {index : α → ℕ}
    (hlist : ComputableInPolyTime list input encBits)
    (hindex : ComputableInPolyTime index input encUnary) :
    ComputableInPolyTime (fun x => (list x)[index x]?) input (encSilentOption encBool) :=
  getElem? hlist hindex

/-- Repeat a fixed bit a unary number of times. -/
@[fun_prop]
theorem bitsReplicate (bit : Bool) :
    ComputableInPolyTime (fun n => List.replicate n bit) encUnary encBits := by
  have h (n : ℕ) : (List.cons bit)^[n] [] = List.replicate n bit := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, List.replicate_succ]
  simpa only [h, id_eq] using iterate_of_bounded_growth (count := id) (init := fun _ : ℕ => [])
    (step := List.cons bit) id' (const []) (bitsAppend (const [bit]) id') (growth := 1)
    (fun _ => by simp only [encBits_apply, List.length_cons, Nat.le_refl])

variable {α : Type} {input : α ↪ List Bool}

/-- Concatenate computed raw words, fixing the intermediate list encoding before proof search. -/
@[fun_prop]
theorem bitsFlatten {words : α → List (List Bool)}
    (hwords : ComputableInPolyTime words input (encList encBits)) :
    ComputableInPolyTime (fun a => (words a).flatten) input encBits := by
  simpa only [Function.comp_def, List.map_id_fun', id_eq] using
    listToBits.comp ((flatten encBool).comp ((map bitsToList).comp hwords))

/-- Self-delimiting padding uses ordinary framing and unary arithmetic. -/
@[fun_prop]
theorem bitsPadWord {bound : α → ℕ} {word : α → List Bool}
    (hbound : ComputableInPolyTime bound input encUnary)
    (hword : ComputableInPolyTime word input encBits) :
    ComputableInPolyTime (fun a => Cslib.BitString.padWord (bound a) (word a))
      input encBits :=
  bitsAppend (delimit.comp hword)
    ((bitsReplicate false).comp (unary_mul' (const 2) (unary_sub' hbound (length_bits_comp hword))))

/-- Map a captured Boolean-valued function over a framed list, emitting a raw bit string. -/
@[fun_prop]
theorem mapToBitsWithInput {β : Type} {enc : β ↪ List Bool} {list : α → List β}
    {f : α → β → Bool}
    (hlist : ComputableInPolyTime list input (encList enc))
    (hf : ComputableInPolyTime (fun p : α × β => f p.1 p.2)
      (encProd input enc) encBool) :
    ComputableInPolyTime (fun a => (list a).map (f a)) input encBits :=
  listToBits.comp (mapWithInput hlist hf)

/-- Concatenate captured raw bit strings over a framed list. The complete intermediate words
and their framing are charged before concatenation. Apply this rule explicitly: registering both
raw and framed `flatMap` outputs makes existing enumeration proof search exceed its limit. -/
theorem flatMapToBitsWithInput {β : Type} {enc : β ↪ List Bool} {list : α → List β}
    {f : α → β → List Bool}
    (hlist : ComputableInPolyTime list input (encList enc))
    (hf : ComputableInPolyTime (fun p : α × β => f p.1 p.2)
      (encProd input enc) encBits) :
    ComputableInPolyTime (fun a => (list a).flatMap (f a)) input encBits := by
  simpa only [List.flatten_eq_flatMap, List.flatMap_map, id_eq] using
    bitsFlatten (mapWithInput hlist hf)

/-- Emit a computed unary number of low-order digits of a computed binary natural. The width
charges every output bit, including leading zero digits. -/
@[fun_prop]
theorem bitsLow {width value : α → ℕ}
    (hwidth : ComputableInPolyTime width input encUnary)
    (hvalue : ComputableInPolyTime value input encNat) :
    ComputableInPolyTime (fun a => Cslib.BitString.lowBits (width a) (value a))
      input encBits :=
  mapToBitsWithInput (range.comp hwidth)
    (binary_testBit (hvalue.comp (fst' id')) (snd' id'))

/-- Map a captured Boolean operation over a raw bit string. -/
@[fun_prop]
theorem bitsMapWithInput {list : α → List Bool} {f : α → Bool → Bool}
    (hlist : ComputableInPolyTime list input encBits)
    (hf : ComputableInPolyTime (fun p : α × Bool => f p.1 p.2)
      (encProd input encBool) encBool) :
    ComputableInPolyTime (fun a => (list a).map (f a)) input encBits :=
  mapToBitsWithInput (bitsToList.comp hlist) hf

/-- Filter a raw bit string with a predicate that may capture its original input. -/
@[fun_prop]
theorem bitsFilterWithInput {list : α → List Bool} {test : α → Bool → Bool}
    (hlist : ComputableInPolyTime list input encBits)
    (htest : ComputableInPolyTime (fun p : α × Bool => test p.1 p.2)
      (encProd input encBool) encBool) :
    ComputableInPolyTime (fun a => (list a).filter (test a)) input encBits :=
  listToBits.comp (filterWithInput (bitsToList.comp hlist) htest)

/-- Count occurrences of a computed bit in a raw bit string. -/
@[fun_prop]
theorem bitsCountWithInput {list : α → List Bool} {value : α → Bool}
    (hlist : ComputableInPolyTime list input encBits)
    (hvalue : ComputableInPolyTime value input encBool) :
    ComputableInPolyTime (fun x => (list x).count (value x)) input encUnary := by
  simp only [List.count_eq_countP]
  exact countPWith (encA := encBool) (test := fun p : α × Bool => p.2 == value p.1)
    ((of_finite (fun p : Bool × Bool => p.1 == p.2)).comp
      ((snd' id').prod (hvalue.comp (fst' id'))))
    id' hlist

/-- Test whether any bit satisfies a captured predicate. -/
@[fun_prop]
theorem bitsAnyWithInput {list : α → List Bool} {test : α → Bool → Bool}
    (hlist : ComputableInPolyTime list input encBits)
    (htest : ComputableInPolyTime (fun p : α × Bool => test p.1 p.2)
      (encProd input encBool) encBool) :
    ComputableInPolyTime (fun a => (list a).any (test a)) input encBool :=
  anyWithEncoding htest id' hlist

/-- A Boolean fold has constant-sized state, so no separate state bound is needed. -/
@[fun_prop]
theorem bitsFoldlWithInput (op : Bool → Bool → Bool) {list : α → List Bool} {init : α → Bool}
    (hlist : ComputableInPolyTime list input encBits)
    (hinit : ComputableInPolyTime init input encBool) :
    ComputableInPolyTime (fun a => (list a).foldl op (init a)) input encBool :=
  foldl' (encA := encBool) hlist hinit (of_finite (fun p : Bool × Bool => op p.1 p.2))
    (.const 1) (fun _ _ _ => by simp)

/-- Apply a fixed Boolean operation pointwise, stopping at the shorter word. -/
@[fun_prop]
theorem bitsZipWith (op : Bool → Bool → Bool) :
    ComputableInPolyTime (fun p : List Bool × List Bool => p.1.zipWith op p.2)
      (encProd encBits encBits) encBits := by
  have hop : ComputableInPolyTime (fun p : Bool × Bool => op p.1 p.2)
      (encProd encBool encBool) encBool := of_finite _
  have h : ComputableInPolyTime (fun p : List Bool × List Bool =>
      (List.range (min p.1.length p.2.length)).map
        (fun i => op (p.1.getD i false) (p.2.getD i false)))
      (encProd encBits encBits) encBits :=
    mapToBitsWithInput
      (range.comp (unary_min.comp
        ((length_bits_comp (fst' id')).prod (length_bits_comp (snd' id')))))
      (hop.comp ((bitsGetDWithInput (fst' (fst' id')) (snd' id') false).prod
        (bitsGetDWithInput (snd' (fst' id')) (snd' id') false)))
  convert h using 1
  funext p
  apply List.ext_getElem (by simp only [List.length_zipWith, List.length_map, List.length_range])
  intro i hleft hright
  simp only [List.length_zipWith, Nat.lt_min] at hleft
  simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range, List.getD,
    List.getElem?_eq_getElem hleft.1, List.getElem?_eq_getElem hleft.2, Option.getD_some]

/-- Pointwise operations on computed words, with both intermediate encodings fixed. -/
@[fun_prop]
theorem bitsZipWithInput (op : Bool → Bool → Bool) {left right : α → List Bool}
    (hleft : ComputableInPolyTime left input encBits)
    (hright : ComputableInPolyTime right input encBits) :
    ComputableInPolyTime (fun a => (left a).zipWith op (right a)) input encBits :=
  (bitsZipWith op).comp (hleft.prod hright)

/-- Strict majority uses filtering, length, unary multiplication and comparison. -/
@[fun_prop]
theorem bitsStrictMajority : ComputableInPolyTime Cslib.BitString.listStrictMajority
    encBits encBool :=
  unary_lt' length_bits
    (unary_mul' (const 2) (length_bits_comp (bitsFilterWithInput id' (snd' id'))))

/-- Strict majority of computed votes fixes the intermediate raw-word encoding. -/
@[fun_prop]
theorem bitsStrictMajorityWithInput {votes : α → List Bool}
    (hvotes : ComputableInPolyTime votes input encBits) :
    ComputableInPolyTime (fun a => Cslib.BitString.listStrictMajority (votes a))
      input encBool :=
  bitsStrictMajority.comp hvotes

/-- Generate one coordinate mask from its unary width and index. -/
@[fun_prop]
theorem bitsSingle : ComputableInPolyTime
    (fun p : ℕ × ℕ => Cslib.BitString.listSingle p.1 p.2)
    (encProd encUnary encUnary) encBits :=
  mapToBitsWithInput (range.comp (fst' id')) (unary_beq (snd' (fst' id')) (snd' id'))

/-- Generate all coordinate masks, charging for their quadratic total size. -/
@[fun_prop]
theorem bitsSingles : ComputableInPolyTime Cslib.BitString.listSingles
    encUnary (encList encBits) :=
  mapWithInput range (bitsSingle.comp ((fst' id').prod (snd' id')))

/-- Sum selected rows with a shrinking selector and an accumulator that never grows. -/
@[fun_prop]
theorem bitsXorSelected : ComputableInPolyTime
    (fun p : ℕ × List Bool × List (List Bool) =>
      Cslib.BitString.listXorSelected p.1 p.2.1 p.2.2)
    (encProd encUnary (encProd encBits (encList encBits))) encBits := by
  have hstep : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × List Bool =>
        Cslib.BitString.listXorSelectedStep p.1 p.2)
      (encProd (encProd encBits encBits) encBits) (encProd encBits encBits) :=
    (bitsTail.comp (fst' (fst' id'))).prod
      (ite' ((headD (encA := encBool) (encL := encBits) false).comp (fst' (fst' id')))
        (bitsZipWithInput Bool.xor (snd' (fst' id')) (snd' id')) (snd' (fst' id')))
  have hfold : ComputableInPolyTime
      (fun p : ℕ × List Bool × List (List Bool) =>
        p.2.2.foldl Cslib.BitString.listXorSelectedStep (p.2.1, List.replicate p.1 false))
      (encProd encUnary (encProd encBits (encList encBits))) (encProd encBits encBits) := by
    apply foldl_of_bounded_growth (encA := encBits) (encL := encList encBits) (growth := 0)
    · exact snd' (snd' id')
    · exact (fst' (snd' id')).prod ((bitsReplicate false).comp (fst' id'))
    · exact hstep
    · intro state row
      have hvalue := Cslib.BitString.length_listXorSelectedStep_le state row
      simp only [length_encProd, encBits_apply, Nat.add_zero]
      have htail : (Cslib.BitString.listXorSelectedStep state row).1.length ≤ state.1.length := by
        change state.1.tail.length ≤ _
        rw [List.length_tail]
        exact Nat.sub_le _ _
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 htail) 1) hvalue
  exact hfold.snd'

/-- Enumerate words only when their complete encoded size is polynomially bounded.
This does not claim polynomial time in the number of enumerated bits. -/
theorem bitsEnumList {count : α → ℕ}
    (hcount : ComputableInPolyTime count input encUnary)
    {size : ℕ → ℕ} (hsize : Cslib.PolynomiallyBounded size)
    (hbudget : ∀ a, 2 ^ count a * (2 * count a + 1) ≤ size (input a).length) :
    ComputableInPolyTime (fun a => Cslib.BitString.enumList (count a))
      input (encList encBits) := by
  let extend (values : List (List Bool)) :=
    values.flatMap (fun word => [false :: word, true :: word])
  have hstep : ComputableInPolyTime extend (encList encBits) (encList encBits) :=
    flatMapWithInput id'
      ((cons encBits).comp ((bitsAppend (const [false]) (snd' id')).prod
        ((cons encBits).comp ((bitsAppend (const [true]) (snd' id')).prod (const [])))))
  have hiterate (n : ℕ) : extend^[n] [[]] = Cslib.BitString.enumList n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, Cslib.BitString.enumList_succ]
  have h := iterate (init := fun _ => [[]]) hcount (const [[]]) hstep
    (.of_polynomiallyBounded _ hsize) (fun a index hi => by
      rw [hiterate, length_encList_enumList]
      exact (Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hi)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hi) 1)).trans (hbudget a))
  simpa only [hiterate] using h

/-- Read a row of a computed word, including the cost of padding a short word. -/
@[fun_prop]
theorem bitsRowWithInput {width row : α → ℕ} {word : α → List Bool}
    (hwidth : ComputableInPolyTime width input encUnary)
    (hrow : ComputableInPolyTime row input encUnary)
    (hword : ComputableInPolyTime word input encBits) :
    ComputableInPolyTime (fun a => Cslib.BitString.listRow (width a) (row a) (word a))
      input encBits :=
  bitsTakeWithInput
    (bitsAppend (bitsDropWithInput hword (unary_mul' hrow hwidth))
      ((bitsReplicate false).comp hwidth))
    hwidth

/-- Extract rows from a word with polynomial-time unary dimensions. -/
@[fun_prop]
theorem bitsRowsWithInput {count width : α → ℕ} {word : α → List Bool}
    (hcount : ComputableInPolyTime count input encUnary)
    (hwidth : ComputableInPolyTime width input encUnary)
    (hword : ComputableInPolyTime word input encBits) :
    ComputableInPolyTime (fun a => Cslib.BitString.listRows (count a) (width a) (word a))
      input (encList encBits) :=
  mapWithInput (range.comp hcount)
    (bitsRowWithInput (hwidth.comp (fst' id')) (snd' id') (hword.comp (fst' id')))

/-- Variable-width XOR uses runtime lookup and ordinary Boolean folds. -/
@[fun_prop]
theorem bitsXorWithInput {α : Type} {input : α ↪ List Bool}
    {width : α → ℕ} {words : α → List (List Bool)}
    (hwidth : ComputableInPolyTime width input encUnary)
    (hwords : ComputableInPolyTime words input (encList encBits)) :
    ComputableInPolyTime (fun a => Cslib.BitString.listXor (width a) (words a))
      input encBits :=
  mapToBitsWithInput (range.comp hwidth)
    (bitsFoldlWithInput Bool.xor
      (mapToBitsWithInput (hwords.comp (fst' id'))
        (optionGetDWithInput (bitsGetElem? (snd' id') (snd' (fst' id'))) (const false)))
      (const false))

/-- Lexicographic comparison of equal-length words is polynomial-time. -/
@[fun_prop]
theorem bitsWordLt {α : Type} {input : α ↪ List Bool} {x y : α → List Bool}
    (hx : ComputableInPolyTime x input encBits)
    (hy : ComputableInPolyTime y input encBits) :
    ComputableInPolyTime (fun c => Cslib.BitString.wordLt (x c) (y c)) input encBool :=
  anyWithInput (range.comp (length_bits_comp hx))
    ((of_finite (fun p : Bool × Bool × Bool => p.1 && (!p.2.1 && p.2.2))).comp
      ((allWith
        ((of_finite (fun p : Bool × Bool => p.1 == p.2)).comp
          ((bitsGetDWithInput (hx.comp (fst' (fst' id'))) (snd' id') false).prod
            (bitsGetDWithInput (hy.comp (fst' (fst' id'))) (snd' id') false)))
        id' (range.comp (snd' id'))).prod
      ((bitsGetDWithInput (hx.comp (fst' id')) (snd' id') false).prod
        (bitsGetDWithInput (hy.comp (fst' id')) (snd' id') false))))


/-- Decode arbitrary most-significant-first bit words to binary naturals. -/
@[fun_prop]
theorem bitsBinaryValue :
    ComputableInPolyTime Cslib.BitString.binaryValue encBits encNat := by
  simpa only [Function.comp_def, ofBits_reverse] using bitsToNat.comp bitsReverse

/-- Count predicate matches in a raw bit string, including a captured input. -/
@[fun_prop]
theorem bitsCountPWithInput {list : α → List Bool} {test : α → Bool → Bool}
    (hlist : ComputableInPolyTime list input encBits)
    (htest : ComputableInPolyTime (fun p : α × Bool => test p.1 p.2)
      (encProd input encBool) encBool) :
    ComputableInPolyTime (fun x => (list x).countP (test x)) input encUnary :=
  countPWith htest .id' hlist

/-- Test whether every bit satisfies a captured predicate. -/
@[fun_prop]
theorem bitsAllWithInput {list : α → List Bool} {test : α → Bool → Bool}
    (hlist : ComputableInPolyTime list input encBits)
    (htest : ComputableInPolyTime (fun p : α × Bool => test p.1 p.2)
      (encProd input encBool) encBool) :
    ComputableInPolyTime (fun a => (list a).all (test a)) input encBool :=
  allWithEncoding htest .id' hlist

/-- The training test is polynomial time in the vote list and its supplied label. -/
@[fun_prop]
theorem bitsNonpositiveMarginWithInput
    {votes : α → List Bool} {truth : α → Bool}
    (hvotes : ComputableInPolyTime votes input encBits)
    (htruth : ComputableInPolyTime truth input encBool) :
    ComputableInPolyTime (fun a => Cslib.BitString.listNonpositiveMargin (votes a) (truth a))
      input encBool :=
  unary_le' (unary_mul' (const 2) (bitsCountWithInput hvotes htruth)) (length_bits_comp hvotes)

/-- Enumerate the words of a computed length `count a` that is at most logarithmic in the input
length, `count a ≤ c * (Nat.log 2 (input a).length + 1)`. -/
theorem bitsEnumList_of_le_mul_log {count : α → ℕ} {c : ℕ}
    (hcount : ComputableInPolyTime count input encUnary)
    (hle : ∀ a, count a ≤ c * (Nat.log 2 (input a).length + 1)) :
    ComputableInPolyTime (fun a => Cslib.BitString.enumList (count a)) input
      (encList encBits) := by
  apply bitsEnumList hcount
    (size := fun n => 2 ^ (c * (Nat.log 2 n + 1)) * (2 * (c * (Nat.log 2 n + 1)) + 1))
  · exact (Cslib.polynomiallyBounded_two_pow_mul_log c).mul
      (((Cslib.PolynomiallyBounded.const 2).mul
        ((Cslib.PolynomiallyBounded.const c).mul
          ((Cslib.PolynomiallyBounded.id.log 2).add (.const 1)))).add (.const 1))
  · intro a
    have ha := hle a
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ha)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 ha) 1)

/-- Enumerate the words of a computed length `count x` when `2 ^ count x` is polynomially
bounded. -/
theorem bitsEnumList_of_polyBounded {count : α → ℕ}
    (hcount : ComputableInPolyTime count input encUnary)
    (hbudget : PolyBounded (fun x => (input x).length) fun x => 2 ^ count x) :
    ComputableInPolyTime (fun x => Cslib.BitString.enumList (count x)) input
      (encList encBits) := by
  obtain ⟨c, d, h⟩ := hbudget.exists_le
  refine bitsEnumList hcount
    (size := fun n => 3 * (c * (n + 1) ^ d) ^ 2)
    ((Cslib.PolynomiallyBounded.const 3).mul
      ((Cslib.PolynomiallyBounded.of_forall_le c d fun _ => le_rfl).pow 2)) fun x => ?_
  have h₁ : 2 * count x + 1 ≤ 3 * 2 ^ count x :=
    (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.le_of_lt Nat.lt_two_pow_self))
      Nat.one_le_two_pow).trans_eq (by rw [← Nat.succ_mul])
  exact ((Nat.mul_le_mul_left _ h₁).trans_eq (by rw [sq, Nat.mul_left_comm])).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (h x) 2))

end ComputableInPolyTime

end Turing.MultiTapeTM
