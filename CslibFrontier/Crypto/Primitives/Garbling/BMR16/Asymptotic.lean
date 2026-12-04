/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Computability.Probabilistic.Oracle.Codec
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Computational.PseudorandomFunction
public import CslibFrontier.Crypto.Computational.TwoStage
public import CslibFrontier.Crypto.Negligible.Basic
public import CslibFrontier.Crypto.Primitives.Garbling.BMR16
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Languages.Probabilistic.Repeat
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Adaptive
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Foundations.Data.BitString.List.LowBits
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime

/-!
# Asymptotic mixed-modulus circular correlation robustness and BMR16 privacy

This module builds the asymptotic mixed-modulus word interfaces, strict-PPT simulator, strict
oracle-PPT CCR reduction, and novel asymptotic mixed-modulus circular correlation robustness
assumption `MixedModulusCCR` for the BMR16 garbling scheme
(`Cslib.Crypto.Garbling.BMR16`, after Ball, Malkin, and Rosulek [BallMalkinRosulek2016]).

## Parameter schedules and labels

At security parameter `k : ℕ`, a sort schedule consists of lists `moduli k : List ℕ` and
`keyLens k : List ℕ`, both computable in unary polynomial time (`encList encUnary`). Sort `i` has
modulus `sortModuli (moduli k) i = max 2 ((moduli k)[i]) ≥ 2` and key dimension
`sortKeyLens (keyLens k) i = (keyLens k).getD i 0`. A label of sort `i` is encoded as a list of
`ℓ i + 1` unary residues modulo `μ i`, with the colour in the last position.

## Word hash and `MixedModulusCCR`

`MixedModulusCCR moduli keyLens hash` is novel to this library. It strengthens
[BallMalkinRosulek2016], Definition 1 (§4.3, p. 7) in using the relaxed legality condition
`CCRAdversary.IsLegal` of `Cslib.Crypto.Garbling.MixedModulus` (needed for BMR16's `(μ i - 1)`
queries per projection gate under one tweak), in requiring uniform strict oracle-PPT distinguishers
and polynomial-time computable schedules `(moduli, keyLens)` and `hash`, and in fixing canonical
word encodings (`bmrCodec` and `hashAt`). See `MixedModulus` on composite moduli: plausibility
requires `(Nat.minFac (μ k i)) ^ (-ℓ k i)` to be negligible across active sorts.

## Main definitions

* `Cslib.Crypto.Garbling.BMR16.sortModuli`, `Cslib.Crypto.Garbling.BMR16.sortKeyLens`:
  sort moduli and key dimensions from parameter lists.
* `Cslib.Crypto.Garbling.BMR16.hashAt`: typed `MixedModulusHash` backed by a word hash family.
* `Cslib.Crypto.Garbling.BMR16.bmrCodec`: canonical word codec for mixed-modulus CCR queries.
* `Cslib.Crypto.Garbling.BMR16.MixedModulusCCR`: novel asymptotic mixed-modulus CCR assumption.
* `Cslib.Crypto.Garbling.BMR16.simulateWord`: strict-PPT uniform word-level BMR16 simulator.
* `Cslib.Crypto.Garbling.BMR16.bmr16Reduction`: strict oracle-PPT CCR reduction for BMR16.

## Main results

* `Cslib.Crypto.Garbling.BMR16.MixedModulusCCR.negligible_advantage`: helper reading
  `MixedModulusCCR` at `MixedModulus.ccrAdvantage`.
* `Cslib.Crypto.Garbling.BMR16.isPPTOn_simulateWord`: `simulateWord` is strict-PPT.
* `Cslib.Crypto.Garbling.BMR16.isOraclePPT_bmr16Reduction`: `bmr16Reduction` is strict oracle-PPT.
* `Cslib.Crypto.Garbling.BMR16.isLegal_bmr16Reduction`: `bmr16Reduction` makes legal queries under
  `bmrCodec`.
* `Cslib.Crypto.Garbling.BMR16.MixedModulusCCR.negligible_bmr16Advantage`: negligible simulation
  advantage under `MixedModulusCCR`.
* `Cslib.Crypto.Garbling.BMR16.MixedModulusCCR.bmr16Secure`: step toward
  [BallMalkinRosulek2016] Theorem 1 (simulation security of word-level BMR16 under
  `MixedModulusCCR`).
* `Cslib.Crypto.Garbling.BMR16.not_mixedModulusCCR_constEmpty`: non-vacuity witness ruling out the
  constant empty hash under `MixedModulusCCR`.

## References

* [M. Ball, T. Malkin, M. Rosulek, *Garbling Gadgets for Boolean and Arithmetic
  Circuits*][BallMalkinRosulek2016]
-/

public section

namespace Cslib.Crypto.Garbling.BMR16

open MixedModulus Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Sort schedules and residue vectors -/

section Words

/-- The modulus of sort `i` in `ms`, clamped below at `2`. -/
@[expose] def sortModAt (ms : List ℕ) (i : ℕ) : ℕ :=
  max 2 (ms.getD i 2)

/-- The modulus of typed sort `i : Fin ms.length`, at least `2`. -/
@[expose] def sortModuli (ms : List ℕ) (i : Fin ms.length) : ℕ :=
  max 2 ms[i]

instance instNeZeroSortModuli (ms : List ℕ) (i : Fin ms.length) : NeZero (sortModuli ms i) :=
  ⟨by unfold sortModuli; omega⟩

theorem two_le_sortModAt (ms : List ℕ) (i : ℕ) : 2 ≤ sortModAt ms i :=
  le_max_left _ _

theorem sortModAt_pos (ms : List ℕ) (i : ℕ) : 0 < sortModAt ms i :=
  lt_of_lt_of_le (by decide) (two_le_sortModAt ms i)

theorem sortModAt_ne_zero (ms : List ℕ) (i : ℕ) : sortModAt ms i ≠ 0 :=
  (sortModAt_pos ms i).ne'

theorem sortModuli_eq (ms : List ℕ) (i : Fin ms.length) :
    sortModuli ms i = sortModAt ms i.val := by
  simp only [sortModuli, sortModAt, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem i.isLt, Option.getD_some]
  rfl

theorem two_le_sortModuli (ms : List ℕ) (i : Fin ms.length) : 2 ≤ sortModuli ms i := by
  rw [sortModuli_eq]
  exact two_le_sortModAt ms i.val

/-- The key dimension of sort `i` in `ks`. -/
@[expose] def sortKeyLenAt (ks : List ℕ) (i : ℕ) : ℕ :=
  ks.getD i 0

/-- The key dimension of typed sort `i`. -/
@[expose] def sortKeyLens (ks : List ℕ) {n : ℕ} (i : Fin n) : ℕ :=
  sortKeyLenAt ks i.val

/-- Encode a typed label as `ℓ i + 1` natural residues `< μ i`, colour last. -/
@[expose] def labelToWord {ms ks : List ℕ} (i : Fin ms.length)
    (L : Label (sortModuli ms) (sortKeyLens ks) i) : List ℕ :=
  List.ofFn (fun r : Fin (sortKeyLens ks i) => (L.1 r).val) ++ [L.2.val]

/-- Decode a word of natural residues into a typed label modulo `sortModuli ms i`. -/
@[expose] def wordToLabel (ms ks : List ℕ) (i : Fin ms.length) (w : List ℕ) :
    Label (sortModuli ms) (sortKeyLens ks) i :=
  (fun r : Fin (sortKeyLens ks i) => (w.getD r.val 0 : ZMod (sortModuli ms i)),
    (w.getD (sortKeyLens ks i) 0 : ZMod (sortModuli ms i)))

theorem length_labelToWord {ms ks : List ℕ} (i : Fin ms.length)
    (L : Label (sortModuli ms) (sortKeyLens ks) i) :
    (labelToWord i L).length = sortKeyLens ks i + 1 := by
  simp [labelToWord]

theorem mem_labelToWord_lt {ms ks : List ℕ} (i : Fin ms.length)
    (L : Label (sortModuli ms) (sortKeyLens ks) i) {x : ℕ} (hx : x ∈ labelToWord i L) :
    x < sortModuli ms i := by
  simp only [labelToWord, List.mem_append, List.mem_ofFn, List.mem_singleton] at hx
  rcases hx with ⟨r, rfl⟩ | rfl <;> exact ZMod.val_lt _

@[simp] theorem wordToLabel_labelToWord {ms ks : List ℕ} (i : Fin ms.length)
    (L : Label (sortModuli ms) (sortKeyLens ks) i) :
    wordToLabel ms ks i (labelToWord i L) = L := by
  ext r
  · have hr : (r : ℕ) < (List.ofFn fun j : Fin (sortKeyLens ks i) => (L.1 j).val).length := by
      simp
    have hlt : (r : ℕ) <
        ((List.ofFn fun j : Fin (sortKeyLens ks i) => (L.1 j).val) ++ [L.2.val]).length := by
      simp
    simp only [wordToLabel, labelToWord, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt, List.getElem_append_left hr, List.getElem_ofFn,
      Option.getD_some, ZMod.natCast_zmod_val]
  · simp only [wordToLabel, labelToWord]
    have hlen : (List.ofFn fun r : Fin (sortKeyLens ks i) => (L.1 r).val).length =
        sortKeyLens ks i := by simp
    simp [List.getD_eq_getElem?_getD, hlen]

theorem labelToWord_wordToLabel {ms ks : List ℕ} (i : Fin ms.length) (w : List ℕ)
    (hlen : w.length = sortKeyLens ks i + 1)
    (hlt : ∀ x ∈ w, x < sortModuli ms i) :
    labelToWord i (wordToLabel ms ks i w) = w := by
  apply List.ext_getElem (by rw [length_labelToWord, hlen])
  intro r hr₁ hr₂
  dsimp only [labelToWord] at hr₁ ⊢
  by_cases hr : r < sortKeyLens ks i
  · rw [List.getElem_append_left (by simp [hr])]
    simp only [wordToLabel, List.getElem_ofFn, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hr₂, Option.getD_some, ZMod.val_natCast,
      Nat.mod_eq_of_lt (hlt _ (List.getElem_mem _))]
  · have hreq : r = sortKeyLens ks i := by
      simp only [List.length_append, List.length_ofFn, List.length_singleton] at hr₁
      omega
    subst hreq
    rw [List.getElem_append_right (by simp)]
    simp only [List.length_ofFn, Nat.sub_self, List.getElem_singleton, wordToLabel,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr₂, Option.getD_some,
      ZMod.val_natCast, Nat.mod_eq_of_lt (hlt _ (List.getElem_mem _))]

/-- Zero label word of key dimension `len`. -/
@[expose] def zeroModVec (len : ℕ) : List ℕ :=
  List.replicate (len + 1) 0

/-- Componentwise addition modulo `m` truncated to `len + 1` coordinates. -/
@[expose] def addModVec (m len : ℕ) (a b : List ℕ) : List ℕ :=
  (List.range (len + 1)).map fun r => (a.getD r 0 + b.getD r 0) % m

/-- Componentwise negation modulo `m` truncated to `len + 1` coordinates. -/
@[expose] def negModVec (m len : ℕ) (a : List ℕ) : List ℕ :=
  (List.range (len + 1)).map fun r => (m - a.getD r 0 % m) % m

/-- Componentwise subtraction modulo `m` truncated to `len + 1` coordinates. -/
@[expose] def subModVec (m len : ℕ) (a b : List ℕ) : List ℕ :=
  (List.range (len + 1)).map fun r => (a.getD r 0 + (m - b.getD r 0 % m)) % m

/-- Componentwise scalar multiplication modulo `m` truncated to `len + 1` coordinates. -/
@[expose] def smulModVec (m len c : ℕ) (a : List ℕ) : List ℕ :=
  (List.range (len + 1)).map fun r => (c * a.getD r 0) % m

private theorem natCast_sub_mod {m : ℕ} [NeZero m] (a b : ℕ) :
    (((a + (m - b % m)) % m : ℕ) : ZMod m) = (a : ZMod m) - (b : ZMod m) := by
  have hm : b % m < m := Nat.mod_lt b (NeZero.pos m)
  rw [ZMod.natCast_mod, Nat.cast_add]
  have hneg : ((m - b % m : ℕ) : ZMod m) = -(b : ZMod m) := by
    rw [eq_neg_iff_add_eq_zero, ← ZMod.natCast_mod b m, ← Nat.cast_add,
      Nat.sub_add_cancel hm.le, ZMod.natCast_self]
  rw [hneg, sub_eq_add_neg]

@[simp] theorem wordToLabel_zeroModVec (ms ks : List ℕ) (i : Fin ms.length) :
    wordToLabel ms ks i (zeroModVec (sortKeyLens ks i)) = 0 := by
  ext r
  · simp [wordToLabel, zeroModVec, List.getD_eq_getElem?_getD]
  · simp [wordToLabel, zeroModVec, List.getD_eq_getElem?_getD]

theorem wordToLabel_addModVec (ms ks : List ℕ) (i : Fin ms.length) (a b : List ℕ) :
    wordToLabel ms ks i (addModVec (sortModuli ms i) (sortKeyLens ks i) a b) =
      wordToLabel ms ks i a + wordToLabel ms ks i b := by
  ext r <;> simp [wordToLabel, addModVec, List.getD_eq_getElem?_getD, ZMod.natCast_mod]

theorem wordToLabel_subModVec (ms ks : List ℕ) (i : Fin ms.length) (a b : List ℕ) :
    wordToLabel ms ks i (subModVec (sortModuli ms i) (sortKeyLens ks i) a b) =
      wordToLabel ms ks i a - wordToLabel ms ks i b := by
  ext r
  · simpa [wordToLabel, subModVec, List.getD_eq_getElem?_getD, r.isLt] using
      natCast_sub_mod (m := sortModuli ms i) (a.getD r.val 0) (b.getD r.val 0)
  · simpa [wordToLabel, subModVec, List.getD_eq_getElem?_getD] using
      natCast_sub_mod (m := sortModuli ms i) (a.getD (sortKeyLens ks i) 0)
        (b.getD (sortKeyLens ks i) 0)

theorem wordToLabel_negModVec (ms ks : List ℕ) (i : Fin ms.length) (a : List ℕ) :
    wordToLabel ms ks i (negModVec (sortModuli ms i) (sortKeyLens ks i) a) =
      -wordToLabel ms ks i a := by
  ext r
  · simpa [wordToLabel, negModVec, List.getD_eq_getElem?_getD, r.isLt] using
      natCast_sub_mod (m := sortModuli ms i) 0 (a.getD r.val 0)
  · simpa [wordToLabel, negModVec, List.getD_eq_getElem?_getD] using
      natCast_sub_mod (m := sortModuli ms i) 0 (a.getD (sortKeyLens ks i) 0)

theorem wordToLabel_smulModVec (ms ks : List ℕ) (i : Fin ms.length) (c : ℕ) (a : List ℕ) :
    wordToLabel ms ks i (smulModVec (sortModuli ms i) (sortKeyLens ks i) c a) =
      (c : ZMod (sortModuli ms i)) • wordToLabel ms ks i a := by
  ext r <;> simp [wordToLabel, smulModVec, List.getD_eq_getElem?_getD, ZMod.natCast_mod,
    smul_eq_mul]

end Words

/-! ### Word hash and oracle codec -/

section Codec

/-- Encoding of the left argument `(t, i, x)` passed to a word hash family: `k`-bit tweak `t`,
source sort `i`, and label residue list `x`. -/
abbrev encHashLeft : (List Bool × ℕ × List ℕ) ↪ List Bool :=
  encProd encBits (encProd encUnary (encList encUnary))

/-- Encoding of the right context `(k, j, μ j, ℓ j)` passed to a word hash family. -/
abbrev encHashRight : (ℕ × ℕ × ℕ × ℕ) ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd encUnary encUnary))

/-- Read `len + 1` residues modulo `m` from a hash digest bit string. -/
@[expose] def digestToWord (k m len : ℕ) (digest : List Bool) : List ℕ :=
  (List.range (len + 1)).map fun r =>
    BitString.binaryValue (BitString.listRow (k + m) r digest) % m

/-- Word-level hash evaluation at parameter `k`, sort schedule `(ms, ks)`, tweak word `t`, source
sort `i`, input label word `x`, and target sort `j`. -/
@[expose] def hashWordAt (hash : List Bool → List Bool → List Bool) (k : ℕ) (ms ks : List ℕ)
    (t : List Bool) (i : ℕ) (x : List ℕ) (j : ℕ) : List ℕ :=
  let m := sortModAt ms j
  let len := sortKeyLenAt ks j
  digestToWord k m len
    (hash (encHashLeft (t, i, x)) (encHashRight (k, j, m, len)))

/-- Typed `MixedModulusHash` backed by a word hash family `hash` at parameter `k`, over `k`-bit
tweaks `BitString k`. -/
@[expose] def hashAt (hash : List Bool → List Bool → List Bool) (k : ℕ) (ms ks : List ℕ) :
    MixedModulusHash (BitString k) (sortModuli ms) (sortKeyLens ks) :=
  fun t i X j => wordToLabel ms ks j
    (hashWordAt hash k ms ks (List.ofFn t) i.val (labelToWord i X) j.val)

theorem hashAt_const_empty (k : ℕ) (ms ks : List ℕ) (t : BitString k) (i : Fin ms.length)
    (X : Label (sortModuli ms) (sortKeyLens ks) i) (j : Fin ms.length) :
    hashAt (fun _ _ => []) k ms ks t i X j = 0 := by
  have hrow (r : ℕ) :
      BitString.binaryValue (BitString.listRow (k + sortModAt ms j.val) r []) = 0 := by
    simp [BitString.listRow, BitString.binaryValue_replicate_false]
  ext r
  · simp only [hashAt, hashWordAt, digestToWord, wordToLabel, hrow, Nat.zero_mod,
      List.map_const', List.length_range, Prod.fst_zero, Pi.zero_apply,
      List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> simp
  · simp only [hashAt, hashWordAt, digestToWord, wordToLabel, hrow, Nat.zero_mod,
      List.map_const', List.length_range, Prod.snd_zero, List.getD_eq_getElem?_getD,
      List.getElem?_replicate]
    split_ifs <;> simp

/-- Word representation of a mixed-modulus CCR oracle query `(t, i, j, X, a, b)`. -/
structure BMRCCRQueryWord where
  /-- The `k`-bit gate tweak `t`. -/
  tweak : List Bool
  /-- The source sort index `i`. -/
  source : ℕ
  /-- The target sort index `j`. -/
  target : ℕ
  /-- The input label coordinates `X`. -/
  label : List ℕ
  /-- The input-offset multiplier `a`. -/
  a : ℕ
  /-- The output-offset multiplier `b`. -/
  b : ℕ
  deriving DecidableEq

/-- Framed encoding of a mixed-modulus CCR query word. -/
enc_structure encBMRCCRQueryWord : BMRCCRQueryWord where
  tweak : encBits, source : encUnary, target : encUnary,
  label : (encList encUnary), a : encUnary, b : encUnary

/-- Validity of a decoded `BMRCCRQueryWord` against parameter `k` and sort schedule `(ms, ks)`. -/
@[expose] def validBMRQueryWord (k : ℕ) (ms ks : List ℕ) (q : BMRCCRQueryWord) : Bool :=
  decide (q.tweak.length = k) &&
    decide (q.source < ms.length) && decide (q.target < ms.length) &&
    decide (q.label.length = sortKeyLenAt ks q.source + 1) &&
    q.label.all (fun v => decide (v < sortModAt ms q.source)) &&
    decide (q.a < sortModAt ms q.source) &&
    decide (q.b < sortModAt ms q.target)

private noncomputable def bmrQueryPartialDecoder : PartialDecoder encBMRCCRQueryWord :=
  PartialDecoder.checked
    (fun word =>
      ((PartialDecoder.pair (.ofDecoder .bits)
        (PartialDecoder.pair (.ofDecoder .unary)
          (PartialDecoder.pair (.ofDecoder .unary)
            (PartialDecoder.pair (.list (.ofDecoder .unary))
              (PartialDecoder.pair (.ofDecoder .unary) (.ofDecoder .unary)))))).decode
        word).map fun (t, i, j, lbl, a, b) => ⟨t, i, j, lbl, a, b⟩)
    (fun q => by
      have h : encBMRCCRQueryWord q = encProd encBits (encProd encUnary (encProd encUnary
          (encProd (encList encUnary) (encProd encUnary encUnary))))
          (q.tweak, q.source, q.target, q.label, q.a, q.b) := rfl
      rw [h, PartialDecoder.decode_enc]
      rfl)
    (by
      have hd := (PartialDecoder.pair (.ofDecoder .bits)
        (PartialDecoder.pair (.ofDecoder .unary)
          (PartialDecoder.pair (.ofDecoder .unary)
            (PartialDecoder.pair (.list (.ofDecoder .unary))
              (PartialDecoder.pair (.ofDecoder .unary) (.ofDecoder .unary)))))).computable
      fun_prop)

private theorem validBMRQueryWord_of_typed (k : ℕ) (ms ks : List ℕ)
    (t : BitString k) (q : CCRInput (sortModuli ms) (sortKeyLens ks)) :
    validBMRQueryWord k ms ks ⟨List.ofFn t, q.source.val, q.target.val,
      labelToWord q.source q.label, q.a.val, q.b.val⟩ = true := by
  simp only [validBMRQueryWord, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨by simp, q.source.isLt⟩, q.target.isLt⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact length_labelToWord q.source q.label
  · intro v hv
    rw [← sortModuli_eq]
    exact mem_labelToWord_lt q.source q.label hv
  · rw [← sortModuli_eq]
    exact ZMod.val_lt q.a
  · rw [← sortModuli_eq]
    exact ZMod.val_lt q.b

private noncomputable def decodeBMRQuery (k : ℕ) (ms ks : List ℕ) (req : Unit × List Bool) :
    Option (BitString k × CCRInput (sortModuli ms) (sortKeyLens ks)) :=
  (bmrQueryPartialDecoder.decode req.2).bind fun q =>
    if h : validBMRQueryWord k ms ks q = true then
      have hs : q.source < ms.length := by
        simp only [validBMRQueryWord, Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.1.1.1.1.1.2
      have ht : q.target < ms.length := by
        simp only [validBMRQueryWord, Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.1.1.1.1.2
      some (BitString.ofList k q.tweak, ⟨⟨q.source, hs⟩, ⟨q.target, ht⟩,
        wordToLabel ms ks ⟨q.source, hs⟩ q.label,
        (q.a : ZMod (sortModuli ms ⟨q.source, hs⟩)),
        (q.b : ZMod (sortModuli ms ⟨q.target, ht⟩))⟩)
    else none

private theorem decodeBMRQuery_eq_some_iff (k : ℕ) (ms ks : List ℕ) (req : Unit × List Bool)
    (tq : BitString k × CCRInput (sortModuli ms) (sortKeyLens ks)) :
    decodeBMRQuery k ms ks req = some tq ↔
      ((), encBMRCCRQueryWord ⟨List.ofFn tq.1, tq.2.source.val, tq.2.target.val,
        labelToWord tq.2.source tq.2.label, tq.2.a.val, tq.2.b.val⟩) = req := by
  obtain ⟨⟨⟩, word⟩ := req
  obtain ⟨t, i, j, X, a, b⟩ := tq
  constructor
  · intro h
    simp only [decodeBMRQuery, Option.bind_eq_some_iff] at h
    obtain ⟨q, hdec, hvalid⟩ := h
    rw [bmrQueryPartialDecoder.decode_eq_some_iff] at hdec
    split_ifs at hvalid with hv
    have htw : q.tweak.length = k := by
      simp only [validBMRQueryWord, Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.1.1.1.1.1.1
    have hs : q.source < ms.length := by
      simp only [validBMRQueryWord, Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.1.1.1.1.1.2
    have ht : q.target < ms.length := by
      simp only [validBMRQueryWord, Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.1.1.1.1.2
    have hlen : q.label.length = sortKeyLens ks ⟨q.source, hs⟩ + 1 := by
      simp only [validBMRQueryWord, Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.1.1.1.2
    have hltX : ∀ v ∈ q.label, v < sortModuli ms ⟨q.source, hs⟩ := by
      simp only [validBMRQueryWord, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
      intro v hmem; rw [sortModuli_eq]; exact hv.1.1.2 v hmem
    have hlta : q.a < sortModuli ms ⟨q.source, hs⟩ := by
      simp only [validBMRQueryWord, Bool.and_eq_true, decide_eq_true_eq] at hv
      rw [sortModuli_eq]; exact hv.1.2
    have hltb : q.b < sortModuli ms ⟨q.target, ht⟩ := by
      simp only [validBMRQueryWord, Bool.and_eq_true, decide_eq_true_eq] at hv
      rw [sortModuli_eq]; exact hv.2
    obtain ⟨rfl⟩ := Option.some.inj hvalid
    rw [Prod.mk.injEq]
    refine ⟨rfl, ?_⟩
    rw [← hdec]
    cases q
    simp [CCRInput.a, CCRInput.b, CCRInput.source, CCRInput.target, BitString.ofFn_ofList htw,
      labelToWord_wordToLabel _ _ hlen hltX, Nat.mod_eq_of_lt hlta, Nat.mod_eq_of_lt hltb]
  · intro h
    cases h
    simp only [decodeBMRQuery, bmrQueryPartialDecoder.decode_enc, Option.bind_some,
      validBMRQueryWord_of_typed, ↓reduceDIte, Option.some.injEq]
    refine Prod.ext (BitString.ofList_ofFn _) (Sigma.ext (Fin.ext rfl) (heq_of_eq ?_))
    dsimp only
    simp [wordToLabel_labelToWord]

private theorem labelToWord_injective {ms ks : List ℕ} (i : Fin ms.length) :
    Function.Injective (labelToWord (ms := ms) (ks := ks) i) := fun L L' h => by
  have h' := congrArg (wordToLabel ms ks i) h
  simpa only [wordToLabel_labelToWord] using h'

/-- Canonical word codec for mixed-modulus CCR queries at parameter `k` and schedule
`(ms, ks)`. -/
noncomputable def bmrCodec (k : ℕ) (ms ks : List ℕ) :
    OracleCodec Unit (BitString k × CCRInput (sortModuli ms) (sortKeyLens ks))
      fun q => Label (sortModuli ms) (sortKeyLens ks) q.2.target where
  encodeQuery q := ((), encBMRCCRQueryWord ⟨List.ofFn q.1, q.2.source.val, q.2.target.val,
    labelToWord q.2.source q.2.label, q.2.a.val, q.2.b.val⟩)
  decodeQuery := decodeBMRQuery k ms ks
  decodeQuery_eq_some_iff := decodeBMRQuery_eq_some_iff k ms ks
  encodeReply q := ⟨fun L => encList encUnary (labelToWord q.2.target L),
    fun _ _ h => labelToWord_injective q.2.target ((encList encUnary).injective h)⟩

private theorem encodeReply_bmrCodec (k : ℕ) (ms ks : List ℕ)
    (q : BitString k × CCRInput (sortModuli ms) (sortKeyLens ks))
    (L : Label (sortModuli ms) (sortKeyLens ks) q.2.target) :
    (bmrCodec k ms ks).encodeReply q L = encList encUnary (labelToWord q.2.target L) :=
  rfl

end Codec

/-! ### Novel asymptotic mixed-modulus CCR assumption -/

/-- **Mixed-modulus circular correlation robustness (`MixedModulusCCR`)** for a parameter
schedule `(moduli, keyLens)` and word hash family `hash`.

This assumption is **novel to this library**. Its closest source is Ball, Malkin, and Rosulek
[BallMalkinRosulek2016], Definition 1 (§4.3, p. 7), from which it differs in four respects:
1. **Relaxed legality:** Distinguishers satisfy `CCRAdversary.IsLegal` of
   `Cslib.Crypto.Garbling.MixedModulus` at every parameter `k` (no `a = 0` queries, and queries
   sharing `(t, source, label, a)` agree on `(target, b)`). Unlike Definition 1, which forbids
   repeating a tweak `t`, this admits multiple queries per tweak—required by BMR16 projection gates
   and strictly stronger than Definition 1 (`MixedModulus` docstring).
2. **Schedule parameterization:** Sort moduli `sortModuli (moduli k)` (`≥ 2`) and key dimensions
   `sortKeyLens (keyLens k)` are deterministic unary polynomial-time schedules with
   `0 < (moduli k).length`, and `hash` is computable in polynomial time (`encProd encBits encBits`
   to `encBits`). Plausibility requires `(Nat.minFac (μ k i)) ^ (-ℓ k i)` to be negligible on
   active sorts so the composite-modulus zero-divisor attack in `MixedModulus` is negligible.
3. **Uniform strict PPT adversaries:** Distinguishers are uniform strict oracle-PPT word programs
   (`IsOraclePPT encBool`) rather than non-uniform polynomial-time adversaries.
4. **Canonical word encoding:** Queries use `k`-bit tweaks `BitString k` and pass through
   `bmrCodec k` and `hashAt`. -/
structure MixedModulusCCR (moduli keyLens : ℕ → List ℕ)
    (hash : List Bool → List Bool → List Bool) : Prop where
  /-- The modulus list schedule is computable in polynomial time in unary. -/
  polyTime_moduli : ComputableInPolyTime moduli encUnary (encList encUnary)
  /-- The key-dimension schedule is computable in polynomial time in unary. -/
  polyTime_keyLens : ComputableInPolyTime keyLens encUnary (encList encUnary)
  /-- One deterministic machine evaluates `hash` in polynomial time on word inputs. -/
  polyTime_hash : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
    (encProd encBits encBits) encBits
  /-- Every parameter level provides at least one wire sort. -/
  nonempty_sorts : ∀ k, 0 < (moduli k).length
  /-- Real and ideal mixed-modulus CCR experiments are indistinguishable through `bmrCodec`. -/
  secure : Game.Indistinguishable
    (fun W k => ccrRealGame (hashAt hash k (moduli k) (keyLens k))
      ((bmrCodec k (moduli k) (keyLens k)).adapt (W k [])))
    (fun W k => ccrIdealGame ((bmrCodec k (moduli k) (keyLens k)).adapt (W k [])))
    (fun W : OracleDistinguisher => IsOraclePPT encBool W ∧
      ∀ k, CCRAdversary.IsLegal ((bmrCodec k (moduli k) (keyLens k)).adapt (W k [])))

/-- Helper reading `MixedModulusCCR` at `MixedModulus.ccrAdvantage` for every uniform strict
oracle-PPT word distinguisher that is legal at every security parameter. -/
theorem MixedModulusCCR.negligible_advantage {moduli keyLens : ℕ → List ℕ}
    {hash : List Bool → List Bool → List Bool} (h : MixedModulusCCR moduli keyLens hash)
    {W : OracleDistinguisher} (hW : IsOraclePPT encBool W)
    (hlegal : ∀ k, CCRAdversary.IsLegal ((bmrCodec k (moduli k) (keyLens k)).adapt (W k []))) :
    Negligible fun k =>
      ccrAdvantage (hashAt hash k (moduli k) (keyLens k))
        ((bmrCodec k (moduli k) (keyLens k)).adapt (W k [])) :=
  h.secure W ⟨hW, hlegal⟩

/-! ### Word circuit AST, admissibility, and evaluation -/

section Circuits

/-- Word representation of one mixed-modulus circuit gate (`kind = 0`: add, `1`: mul, `2`: proj).
Wire references use 0-based de Bruijn indexing (`0` is the newest wire). -/
structure WordBMRGate where
  /-- Gate kind (`0` = add, `1` = mul, `2` = proj). -/
  kind : ℕ
  /-- Target sort index (`add` sort or `proj` output sort). -/
  targetSort : ℕ
  /-- Argument wire references for `add`. -/
  args : List ℕ
  /-- Scalar multiplier for `mul`. -/
  coeff : ℕ
  /-- Argument wire reference for `mul` or `proj`. -/
  arg : ℕ
  /-- Explicit truth table `[φ(0).val, ..., φ(m-1).val]` for `proj`. -/
  projTable : List ℕ
  deriving DecidableEq

/-- Framed encoding of a mixed-modulus word gate. -/
enc_structure encWordBMRGate : WordBMRGate where
  kind : encUnary, targetSort : encUnary, args : (encList encUnary),
  coeff : encUnary, arg : encUnary, projTable : (encList encUnary)

/-- Simulator side information for one gate (projection truth table erased). -/
structure WordBMRShapeGate where
  /-- Gate kind (`0` = add, `1` = mul, `2` = proj). -/
  kind : ℕ
  /-- Target sort index. -/
  targetSort : ℕ
  /-- Argument wire references for `add`. -/
  args : List ℕ
  /-- Scalar multiplier for `mul`. -/
  coeff : ℕ
  /-- Argument wire reference for `mul` or `proj`. -/
  arg : ℕ
  deriving DecidableEq

/-- Framed encoding of a mixed-modulus gate shape. -/
enc_structure encWordBMRShapeGate : WordBMRShapeGate where
  kind : encUnary, targetSort : encUnary, args : (encList encUnary),
  coeff : encUnary, arg : encUnary

/-- Erase projection tables from a gate. -/
@[expose] def WordBMRGate.toShape (g : WordBMRGate) : WordBMRShapeGate :=
  ⟨g.kind, g.targetSort, g.args, g.coeff, g.arg⟩

/-- Word representation of a mixed-modulus circuit, newest wire first. -/
structure WordBMRCircuit where
  /-- Input wire sort indices, newest wire first. -/
  inputSorts : List ℕ
  /-- Gates in evaluation order. -/
  gates : List WordBMRGate
  /-- Output wire references in the final context, newest first. -/
  outputs : List ℕ
  deriving DecidableEq

/-- Framed encoding of a mixed-modulus word circuit. -/
enc_structure encWordBMRCircuit : WordBMRCircuit where
  inputSorts : (encList encUnary), gates : (encList encWordBMRGate),
  outputs : (encList encUnary)

/-- Side information revealed to the BMR16 simulator (topology without projection tables). -/
structure WordBMRShape where
  /-- Input wire sort indices, newest wire first. -/
  inputSorts : List ℕ
  /-- Gate shapes in evaluation order. -/
  gates : List WordBMRShapeGate
  /-- Output wire references in the final context, newest first. -/
  outputs : List ℕ
  deriving DecidableEq

/-- Framed encoding of a mixed-modulus circuit shape. -/
enc_structure encWordBMRShape : WordBMRShape where
  inputSorts : (encList encUnary), gates : (encList encWordBMRShapeGate),
  outputs : (encList encUnary)

/-- Side information of a word circuit: erase every projection truth table. -/
@[expose] def WordBMRCircuit.shape (C : WordBMRCircuit) : WordBMRShape :=
  ⟨C.inputSorts, C.gates.map WordBMRGate.toShape, C.outputs⟩

/-- Challenge `(circuit, input)` chosen by stage 1 of a BMR16 privacy adversary. -/
structure BMRChallenge where
  /-- The mixed-modulus word circuit. -/
  circuit : WordBMRCircuit
  /-- Input residues modulo each input wire's sort modulus. -/
  input : List ℕ
  deriving DecidableEq

/-- Framed encoding of a BMR16 garbling challenge. -/
enc_structure encBMRChallenge : BMRChallenge where
  circuit : encWordBMRCircuit, input : (encList encUnary)

/-- Garbled view `(tables, inputLabels, decoding)` seen by stage 2 of a BMR16 adversary. -/
structure BMRView where
  /-- For each projection gate, `μ i - 1` label words for non-zero colours `1, ..., μ i - 1`. -/
  tables : List (List (List ℕ))
  /-- Active label words for the input wires. -/
  inputLabels : List (List ℕ)
  /-- Decoding residue for each output wire. -/
  decoding : List ℕ
  deriving DecidableEq

/-- Framed encoding of a BMR16 garbled view. -/
enc_structure encBMRView : BMRView where
  tables : (encList (encList (encList encUnary))),
  inputLabels : (encList (encList encUnary)),
  decoding : (encList encUnary)

/-- Encoding of the simulator input `(1^k, outVals, shape)`. -/
abbrev encBMRSimInput : (ℕ × List ℕ × WordBMRShape) ↪ List Bool :=
  encProd encUnary (encProd (encList encUnary) encWordBMRShape)

/-- Two-stage privacy adversary choosing a `BMRChallenge` and distinguishing `Option BMRView`. -/
abbrev BMRAdversary (σ : Type) :=
  TwoStage Unit BMRChallenge (Option BMRView) Bool σ

/-- Output sort index produced by gate `g` in context `sorts`. -/
@[expose] def gateOutSort (sorts : List ℕ) (g : WordBMRGate) : ℕ :=
  if g.kind = 1 then sorts.getD g.arg 0 else g.targetSort

/-- Prepend gate `g`'s output sort to context `sorts`. -/
@[expose] def stepGateSorts (sorts : List ℕ) (g : WordBMRGate) : List ℕ :=
  gateOutSort sorts g :: sorts

/-- Check well-typedness of gate `g` in wire sort context `sorts` under moduli `ms`. -/
@[expose] def admissibleGate (ms sorts : List ℕ) (g : WordBMRGate) : Bool :=
  if g.kind = 0 then
    decide (g.targetSort < ms.length) &&
      g.args.all (fun r => decide (r < sorts.length) && decide (sorts.getD r 0 = g.targetSort))
  else if g.kind = 1 then
    decide (g.arg < sorts.length) && decide (g.coeff < sortModAt ms (sorts.getD g.arg 0))
  else if g.kind = 2 then
    decide (g.arg < sorts.length) && decide (g.targetSort < ms.length) &&
      decide (g.projTable.length = sortModAt ms (sorts.getD g.arg 0)) &&
      g.projTable.all (fun v => decide (v < sortModAt ms g.targetSort))
  else false

/-- Admissibility fold step over `(ok, sorts)`. -/
@[expose] def admissibleGateStep (ms : List ℕ) (st : Bool × List ℕ) (g : WordBMRGate) :
    Bool × List ℕ :=
  if st.1 && admissibleGate ms st.2 g then (true, stepGateSorts st.2 g) else (false, st.2)

/-- Fold admissibility and final wire sort context across `gates`. -/
@[expose] def admissibleGates (ms inputSorts : List ℕ) (gates : List WordBMRGate) :
    Bool × List ℕ :=
  gates.foldl (admissibleGateStep ms)
    (inputSorts.all (fun s => decide (s < ms.length)), inputSorts)

/-- Admissibility of circuit `C` at parameter `k` (`C.gates.length < 2 ^ k`) and moduli `ms`. -/
@[expose] def admissibleCircuit (k : ℕ) (ms : List ℕ) (C : WordBMRCircuit) : Bool :=
  let res := admissibleGates ms C.inputSorts C.gates
  res.1 && decide (C.gates.length < 2 ^ k) &&
    C.outputs.all (fun r => decide (r < res.2.length))

/-- Admissibility of challenge input residues against `inputSorts` and moduli `ms`. -/
@[expose] def admissibleInput (ms inputSorts inp : List ℕ) : Bool :=
  decide (inp.length = inputSorts.length) &&
    (List.range inp.length).all fun idx =>
      decide (inp.getD idx 0 < sortModAt ms (inputSorts.getD idx 0))

/-- Full challenge admissibility predicate checked by the real game, simulator game, and
reduction. -/
@[expose] def admissibleBMR (k : ℕ) (ms : List ℕ) (ch : BMRChallenge) : Bool :=
  admissibleCircuit k ms ch.circuit && admissibleInput ms ch.circuit.inputSorts ch.input

/-- Plaintext output residue of gate `g` in context `(sorts, vals)` under moduli `ms`. -/
@[expose] def evalGateVal (ms sorts vals : List ℕ) (g : WordBMRGate) : ℕ :=
  if g.kind = 0 then
    (g.args.foldl (fun acc r => acc + vals.getD r 0) 0) % sortModAt ms g.targetSort
  else if g.kind = 1 then
    (g.coeff * vals.getD g.arg 0) % sortModAt ms (sorts.getD g.arg 0)
  else
    g.projTable.getD (vals.getD g.arg 0) 0 % sortModAt ms g.targetSort

/-- Evaluate all wires `(sorts, vals)` along `gates` starting from `(inputSorts, inp)`. -/
@[expose] def evalCircuitState (ms inputSorts inp : List ℕ) (gates : List WordBMRGate) :
    List ℕ × List ℕ :=
  gates.foldl (fun st g => (stepGateSorts st.1 g, evalGateVal ms st.1 st.2 g :: st.2))
    (inputSorts, inp)

/-- Output residue list obtained by evaluating challenge `ch` under moduli `ms`. -/
@[expose] def evalOutputsWord (ms : List ℕ) (ch : BMRChallenge) : List ℕ :=
  let st := evalCircuitState ms ch.circuit.inputSorts ch.input ch.circuit.gates
  ch.circuit.outputs.map fun r => st.2.getD r 0

end Circuits

/-! ### Polynomial-time certificates for word circuit operations -/

section CircuitPolyTime

@[local fun_prop]
private theorem sortModAt_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {ms : γ → List ℕ} {i : γ → ℕ}
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => sortModAt (ms x) (i x)) encIn encUnary := by
  polytime [sortModAt]

@[local fun_prop]
private theorem sortKeyLenAt_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {ks : γ → List ℕ} {i : γ → ℕ}
    (hks : ComputableInPolyTime ks encIn (encList encUnary))
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => sortKeyLenAt (ks x) (i x)) encIn encUnary := by
  polytime [sortKeyLenAt]

@[local fun_prop]
private theorem gateOutSort_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {sorts : γ → List ℕ} {g : γ → WordBMRGate}
    (hsorts : ComputableInPolyTime sorts encIn (encList encUnary))
    (hg : ComputableInPolyTime g encIn encWordBMRGate) :
    ComputableInPolyTime (fun x => gateOutSort (sorts x) (g x)) encIn encUnary := by
  polytime [gateOutSort]

@[local fun_prop]
private theorem listGetD_polyTime {α γ : Type} {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {list : γ → List α} {index : γ → ℕ} {fallback : α}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hindex : ComputableInPolyTime index encIn encUnary) :
    ComputableInPolyTime (fun x => (list x).getD (index x) fallback) encIn encA :=
  ComputableInPolyTime.listGetDWithInput hlist hindex fallback

@[local fun_prop]
private theorem getElem?_getD_polyTime {α γ : Type} {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {list : γ → List α} {index : γ → ℕ} {fallback : α}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hindex : ComputableInPolyTime index encIn encUnary) :
    ComputableInPolyTime (fun x => (list x)[index x]?.getD fallback) encIn encA := by
  have hfun : (fun x => (list x)[index x]?.getD fallback) =
      (fun x => (list x).getD (index x) fallback) :=
    funext fun _ => List.getD_eq_getElem?_getD.symm
  rw [hfun]
  exact ComputableInPolyTime.listGetDWithInput hlist hindex fallback

theorem list_getD_mem {α : Type} (l : List α) {i : ℕ} (hi : i < l.length) (d : α) :
    l.getD i d ∈ l := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

@[local fun_prop]
private theorem admissibleGate_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {ms sorts : γ → List ℕ} {g : γ → WordBMRGate}
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hsorts : ComputableInPolyTime sorts encIn (encList encUnary))
    (hg : ComputableInPolyTime g encIn encWordBMRGate) :
    ComputableInPolyTime (fun x => admissibleGate (ms x) (sorts x) (g x)) encIn encBool := by
  have hall0 : ComputableInPolyTime (fun x => (g x).args.all fun r =>
      decide (r < (sorts x).length) && decide ((sorts x).getD r 0 = (g x).targetSort))
      encIn encBool := by polytime
  have h0 : ComputableInPolyTime (fun x => decide ((g x).targetSort < (ms x).length) &&
      (g x).args.all fun r => decide (r < (sorts x).length) &&
        decide ((sorts x).getD r 0 = (g x).targetSort)) encIn encBool :=
    ComputableInPolyTime.bool_and' (by polytime) hall0
  have h1 : ComputableInPolyTime (fun x => decide ((g x).arg < (sorts x).length) &&
      decide ((g x).coeff < sortModAt (ms x) ((sorts x).getD (g x).arg 0))) encIn encBool := by
    polytime
  have hlen2 : ComputableInPolyTime (fun x =>
      decide ((g x).projTable.length = sortModAt (ms x) ((sorts x).getD (g x).arg 0)))
      encIn encBool :=
    ComputableInPolyTime.decide_eq' (by polytime)
      (sortModAt_polyTime hms (ComputableInPolyTime.listGetDWithInput hsorts (by polytime) 0))
  have hall2 : ComputableInPolyTime (fun x => (g x).projTable.all fun v =>
      decide (v < sortModAt (ms x) (g x).targetSort)) encIn encBool := by polytime
  have h2 : ComputableInPolyTime (fun x =>
      decide ((g x).arg < (sorts x).length) && decide ((g x).targetSort < (ms x).length) &&
      decide ((g x).projTable.length = sortModAt (ms x) ((sorts x).getD (g x).arg 0)) &&
      (g x).projTable.all fun v => decide (v < sortModAt (ms x) (g x).targetSort))
      encIn encBool :=
    ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' (by polytime) (by polytime))
        hlen2) hall2
  have hc0 : ComputableInPolyTime (fun x => decide ((g x).kind = 0)) encIn encBool := by polytime
  have hc1 : ComputableInPolyTime (fun x => decide ((g x).kind = 1)) encIn encBool := by polytime
  have hc2 : ComputableInPolyTime (fun x => decide ((g x).kind = 2)) encIn encBool := by polytime
  convert hc0.ite' h0 (hc1.ite' h1
    (hc2.ite' h2 (ComputableInPolyTime.const false))) using 1
  ext x
  simp only [admissibleGate, decide_eq_true_eq]

private theorem targetSort_le_length_encWordBMRGate (g : WordBMRGate) :
    g.targetSort ≤ (encWordBMRGate g).length := by
  simp only [encWordBMRGate_apply, encWordBMRGateFields, length_encProd, encUnary_apply,
    List.length_replicate]
  omega

private theorem sortModAt_le_length_encList (ms : List ℕ) (i : ℕ) :
    sortModAt ms i ≤ 2 + (encList encUnary ms).length := by
  dsimp only [sortModAt]
  by_cases hi : i < ms.length
  · have hmem := list_getD_mem ms hi 2
    have hle := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary) ms
      (ms.getD i 2) hmem
    simp only [encUnary_apply, List.length_replicate] at hle
    omega
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
      Option.getD_none]
    omega

private theorem admissibleGateStep_preserve {ms inputSorts : List ℕ}
    {gates consumed : List WordBMRGate} {acc : Bool × List ℕ} {a : WordBMRGate} {S : ℕ}
    (_hpre : consumed ++ [a] <+: gates)
    (hms_le : ms.length ≤ S) (_ha_le : (encWordBMRGate a).length ≤ S)
    (hacc : acc.2.length ≤ inputSorts.length + consumed.length ∧ ∀ s ∈ acc.2, s ≤ S) :
    (admissibleGateStep ms acc a).2.length ≤ inputSorts.length + (consumed ++ [a]).length ∧
      ∀ s ∈ (admissibleGateStep ms acc a).2, s ≤ S := by
  dsimp only [admissibleGateStep]
  split_ifs with h
  · obtain ⟨_, hadm⟩ := Bool.and_eq_true _ _ |>.mp h
    refine ⟨by simp [stepGateSorts]; omega, fun s hs => ?_⟩
    simp only [stepGateSorts, List.mem_cons] at hs
    rcases hs with rfl | hs
    · dsimp only [gateOutSort]
      split_ifs with hkind
      · dsimp only [admissibleGate] at hadm
        split_ifs at hadm with hk0
        · omega
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hadm
          exact hacc.2 _ (list_getD_mem acc.2 hadm.1 0)
      · dsimp only [admissibleGate] at hadm
        split_ifs at hadm
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hadm
          exact hadm.1.le.trans hms_le
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hadm
          exact hadm.1.1.2.le.trans hms_le
    · exact hacc.2 s hs
  · exact ⟨hacc.1.trans (by simp), hacc.2⟩

@[local fun_prop]
private theorem admissibleGates_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {ms inputSorts : γ → List ℕ} {gates : γ → List WordBMRGate}
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hin : ComputableInPolyTime inputSorts encIn (encList encUnary))
    (hgates : ComputableInPolyTime gates encIn (encList encWordBMRGate)) :
    ComputableInPolyTime (fun x => admissibleGates (ms x) (inputSorts x) (gates x)) encIn
      (encProd encBool (encList encUnary)) := by
  let S (x : γ) :=
    (encList encUnary (inputSorts x)).length + (encList encWordBMRGate (gates x)).length +
      (encList encUnary (ms x)).length
  let inv (x : γ) (consumed : List WordBMRGate) (st : Bool × List ℕ) : Prop :=
    st.2.length ≤ (inputSorts x).length + consumed.length ∧ ∀ s ∈ st.2, s ≤ S x
  have hstep : ComputableInPolyTime
      (fun p : (List ℕ × (Bool × List ℕ)) × WordBMRGate => admissibleGateStep p.1.1 p.1.2 p.2)
      (encProd (encProd (encList encUnary) (encProd encBool (encList encUnary))) encWordBMRGate)
      (encProd encBool (encList encUnary)) := by polytime [admissibleGateStep, stepGateSorts]
  refine (ComputableInPolyTime.foldlWith_spec hms hgates (by polytime) hstep inv ?_ ?_
    ((PolyBounded.const 3).add ((hin.polyBounded_length.add hgates.polyBounded_length).add
      hms.polyBounded_length |>.mul (((PolyBounded.const 2).mul
        ((hin.polyBounded_length.add hgates.polyBounded_length).add
          hms.polyBounded_length)).add (PolyBounded.const 1)))) ?_).1
  · intro x
    refine ⟨Nat.le_add_right _ _, fun s hs => ?_⟩
    have hsle := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
      (inputSorts x) s hs
    simp only [encUnary_apply, List.length_replicate] at hsle
    dsimp only [S]; omega
  · intro x consumed acc a hpre hacc
    have hms_le := length_le_length_encList encUnary (ms x)
    have ha_le := SizedListEncoding.length_elem_le (encA := encWordBMRGate)
      (encL := encList encWordBMRGate) (gates x) a (hpre.subset (by simp))
    dsimp only [inv, S] at hacc ⊢
    exact admissibleGateStep_preserve hpre (by omega) (by omega) hacc
  · intro x consumed st hpre hst
    have hlen1 := length_le_length_encList encUnary (inputSorts x)
    have hlen2 := hpre.length_le.trans (length_le_length_encList encWordBMRGate (gates x))
    have hlist := length_encList_unary_le (n := S x) (b := S x)
      (by dsimp only [S]; omega) hst.2
    dsimp only [S] at hlist
    simp only [length_encProd, encBool_apply, List.length_singleton]
    omega

@[local fun_prop]
private theorem admissibleCircuit_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {k : γ → ℕ} {ms : γ → List ℕ} {C : γ → WordBMRCircuit}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hC : ComputableInPolyTime C encIn encWordBMRCircuit) :
    ComputableInPolyTime (fun x => admissibleCircuit (k x) (ms x) (C x)) encIn encBool := by
  have hlt : ComputableInPolyTime (fun x => decide ((C x).gates.length < 2 ^ k x)) encIn encBool :=
    ComputableInPolyTime.unary_lt_two_pow' hk (by polytime)
  polytime [admissibleCircuit]

@[local fun_prop]
private theorem admissibleInput_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {ms inputSorts inp : γ → List ℕ}
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hinS : ComputableInPolyTime inputSorts encIn (encList encUnary))
    (hinp : ComputableInPolyTime inp encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => admissibleInput (ms x) (inputSorts x) (inp x)) encIn
      encBool := by
  polytime [admissibleInput]

@[local fun_prop]
private theorem admissibleBMR_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {k : γ → ℕ} {ms : γ → List ℕ} {ch : γ → BMRChallenge}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hch : ComputableInPolyTime ch encIn encBMRChallenge) :
    ComputableInPolyTime (fun x => admissibleBMR (k x) (ms x) (ch x)) encIn encBool := by
  polytime [admissibleBMR]

private theorem sumGateArgs_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {vals args : γ → List ℕ}
    (hvals : ComputableInPolyTime vals encIn (encList encUnary))
    (hargs : ComputableInPolyTime args encIn (encList encUnary)) :
    ComputableInPolyTime
      (fun x => (args x).foldl (fun acc r => acc + (vals x).getD r 0) 0) encIn encUnary := by
  have hstep : ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × ℕ => p.1.2 + p.1.1.getD p.2 0)
      (encProd (encProd (encList encUnary) encUnary) encUnary) encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.fst _ _).snd'
      (ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.fst _ _).fst'
        (ComputableInPolyTime.snd _ _) 0)
  refine (ComputableInPolyTime.foldlWith_spec
    (step := fun vs acc r => acc + vs.getD r 0) hvals hargs (ComputableInPolyTime.const 0) hstep
    (fun x consumed acc => acc ≤ consumed.length * (encList encUnary (vals x)).length)
    (fun _ => Nat.zero_le _) ?_
    (hargs.polyBounded_length.mul hvals.polyBounded_length) ?_).1
  · intro x consumed acc r _ hacc
    have hr : (vals x).getD r 0 ≤ (encList encUnary (vals x)).length := by
      by_cases hlt : r < (vals x).length
      · have hle := SizedListEncoding.length_elem_le (encA := encUnary)
          (encL := encList encUnary) (vals x) ((vals x).getD r 0) (list_getD_mem (vals x) hlt 0)
        simpa only [encUnary_apply, List.length_replicate] using hle
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt),
          Option.getD_none]
        exact Nat.zero_le _
    simp only [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
    omega
  · intro x consumed acc hpre hacc
    have hlen := hpre.length_le.trans (length_le_length_encList encUnary (args x))
    simpa only [encUnary_apply, List.length_replicate] using
      hacc.trans (Nat.mul_le_mul_right _ hlen)

@[local fun_prop]
private theorem evalGateVal_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {ms sorts vals : γ → List ℕ} {g : γ → WordBMRGate}
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hsorts : ComputableInPolyTime sorts encIn (encList encUnary))
    (hvals : ComputableInPolyTime vals encIn (encList encUnary))
    (hg : ComputableInPolyTime g encIn encWordBMRGate) :
    ComputableInPolyTime (fun x => evalGateVal (ms x) (sorts x) (vals x) (g x)) encIn encUnary := by
  have hsum : ComputableInPolyTime
      (fun x => (g x).args.foldl (fun acc r => acc + (vals x).getD r 0) 0) encIn encUnary :=
    sumGateArgs_polyTime hvals (by polytime)
  have h0 : ComputableInPolyTime
      (fun x => ((g x).args.foldl (fun acc r => acc + (vals x).getD r 0) 0) %
        sortModAt (ms x) (g x).targetSort) encIn encUnary :=
    ComputableInPolyTime.unary_mod' hsum (sortModAt_polyTime hms (by polytime))
  have h1 : ComputableInPolyTime
      (fun x => ((g x).coeff * (vals x).getD (g x).arg 0) %
        sortModAt (ms x) ((sorts x).getD (g x).arg 0)) encIn encUnary :=
    ComputableInPolyTime.unary_mod'
      (ComputableInPolyTime.unary_mul' (by polytime)
        (ComputableInPolyTime.listGetDWithInput hvals (by polytime) 0))
      (sortModAt_polyTime hms (ComputableInPolyTime.listGetDWithInput hsorts (by polytime) 0))
  have h2 : ComputableInPolyTime
      (fun x => (g x).projTable.getD ((vals x).getD (g x).arg 0) 0 %
        sortModAt (ms x) (g x).targetSort) encIn encUnary :=
    ComputableInPolyTime.unary_mod'
      (ComputableInPolyTime.listGetDWithInput (by polytime)
        (ComputableInPolyTime.listGetDWithInput hvals (by polytime) 0) 0)
      (sortModAt_polyTime hms (by polytime))
  have hc0 : ComputableInPolyTime (fun x => decide ((g x).kind = 0)) encIn encBool := by polytime
  have hc1 : ComputableInPolyTime (fun x => decide ((g x).kind = 1)) encIn encBool := by polytime
  convert hc0.ite' h0 (hc1.ite' h1 h2) using 1
  ext x
  simp only [evalGateVal, decide_eq_true_eq]

private theorem evalGateVal_lt_sortMod (ms sorts vals : List ℕ) (g : WordBMRGate) :
    evalGateVal ms sorts vals g ≤ 2 + (encList encUnary ms).length := by
  dsimp only [evalGateVal]
  split_ifs
  · exact (Nat.mod_lt _ (by have := two_le_sortModAt ms g.targetSort; omega)).le.trans
      (sortModAt_le_length_encList ms _)
  · exact (Nat.mod_lt _ (by have := two_le_sortModAt ms (sorts.getD g.arg 0); omega)).le.trans
      (sortModAt_le_length_encList ms _)
  · exact (Nat.mod_lt _ (by have := two_le_sortModAt ms g.targetSort; omega)).le.trans
      (sortModAt_le_length_encList ms _)

@[local fun_prop]
private theorem evalCircuitState_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {ms inputSorts inp : γ → List ℕ} {gates : γ → List WordBMRGate}
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hin : ComputableInPolyTime inputSorts encIn (encList encUnary))
    (hinp : ComputableInPolyTime inp encIn (encList encUnary))
    (hgates : ComputableInPolyTime gates encIn (encList encWordBMRGate)) :
    ComputableInPolyTime (fun x => evalCircuitState (ms x) (inputSorts x) (inp x) (gates x))
      encIn (encProd (encList encUnary) (encList encUnary)) := by
  let S (x : γ) :=
    (encList encUnary (inputSorts x)).length + (encList encUnary (inp x)).length +
      (encList encWordBMRGate (gates x)).length + (encList encUnary (ms x)).length + 2
  let inv (x : γ) (consumed : List WordBMRGate) (st : List ℕ × List ℕ) : Prop :=
    st.1.length ≤ (inputSorts x).length + consumed.length ∧
      st.2.length ≤ (inp x).length + consumed.length ∧
      (∀ s ∈ st.1, s ≤ S x) ∧ (∀ v ∈ st.2, v ≤ S x)
  have hS : PolyBounded (fun x => (encIn x).length) S :=
    (((hin.polyBounded_length.add hinp.polyBounded_length).add hgates.polyBounded_length).add
      hms.polyBounded_length).add (PolyBounded.const 2)
  have hstep : ComputableInPolyTime
      (fun p : (List ℕ × (List ℕ × List ℕ)) × WordBMRGate =>
        (stepGateSorts p.1.2.1 p.2, evalGateVal p.1.1 p.1.2.1 p.1.2.2 p.2 :: p.1.2.2))
      (encProd (encProd (encList encUnary) (encProd (encList encUnary) (encList encUnary)))
        encWordBMRGate)
      (encProd (encList encUnary) (encList encUnary)) := by polytime [stepGateSorts]
  refine (ComputableInPolyTime.foldlWith_spec
    (step := fun ms st g => (stepGateSorts st.1 g, evalGateVal ms st.1 st.2 g :: st.2))
    hms hgates (hin.prod hinp) hstep inv ?_ ?_
    (((PolyBounded.const 3).mul (hS.mul (((PolyBounded.const 2).mul hS).add
      (PolyBounded.const 1)))).add (PolyBounded.const 1)) ?_).1
  · intro x
    refine ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, fun s hs => ?_, fun v hv => ?_⟩
    · have := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
        (inputSorts x) s hs
      simp only [encUnary_apply, List.length_replicate] at this
      dsimp only [S]; omega
    · have := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
        (inp x) v hv
      simp only [encUnary_apply, List.length_replicate] at this
      dsimp only [S]; omega
  · intro x consumed st g hpre ⟨hs1, hs2, hms1, hms2⟩
    have hg_le := SizedListEncoding.length_elem_le (encA := encWordBMRGate)
      (encL := encList encWordBMRGate) (gates x) g (hpre.subset (by simp))
    have ht_le := (targetSort_le_length_encWordBMRGate g).trans hg_le
    refine ⟨by simp [stepGateSorts]; omega, by simp; omega, fun s hs => ?_, fun v hv => ?_⟩
    · simp only [stepGateSorts, List.mem_cons] at hs
      rcases hs with rfl | hs
      · dsimp only [gateOutSort]
        split_ifs
        · by_cases ha : g.arg < st.1.length
          · exact hms1 _ (list_getD_mem st.1 ha 0)
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt ha),
              Option.getD_none]
            exact Nat.zero_le _
        · dsimp only [S]; omega
      · exact hms1 s hs
    · simp only [List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact (evalGateVal_lt_sortMod (ms x) st.1 st.2 g).trans (by dsimp only [S]; omega)
      · exact hms2 v hv
  · intro x consumed st hpre ⟨hs1, hs2, hms1, hms2⟩
    have hlen1 := length_le_length_encList encUnary (inputSorts x)
    have hlen2 := length_le_length_encList encUnary (inp x)
    have hlen3 := hpre.length_le.trans (length_le_length_encList encWordBMRGate (gates x))
    have hl1 := length_encList_unary_le (n := S x) (b := S x) (by dsimp only [S]; omega) hms1
    have hl2 := length_encList_unary_le (n := S x) (b := S x) (by dsimp only [S]; omega) hms2
    dsimp only [S] at hl1 hl2 ⊢
    rw [length_encProd]; omega

@[local fun_prop]
private theorem evalOutputsWord_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {ms : γ → List ℕ} {ch : γ → BMRChallenge}
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hch : ComputableInPolyTime ch encIn encBMRChallenge) :
    ComputableInPolyTime (fun x => evalOutputsWord (ms x) (ch x)) encIn (encList encUnary) := by
  polytime [evalOutputsWord]

@[local fun_prop]
private theorem WordBMRGate.toShape_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → WordBMRGate} (hg : ComputableInPolyTime g encIn encWordBMRGate) :
    ComputableInPolyTime (fun x => (g x).toShape) encIn encWordBMRShapeGate := by
  polytime [WordBMRGate.toShape]

@[local fun_prop]
private theorem WordBMRCircuit.shape_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {C : γ → WordBMRCircuit} (hC : ComputableInPolyTime C encIn encWordBMRCircuit) :
    ComputableInPolyTime (fun x => (C x).shape) encIn encWordBMRShape := by
  polytime [WordBMRCircuit.shape]

end CircuitPolyTime

/-! ### Word-level garbling, evaluation, and simulation -/

section WordGarbling

/-- Sum a list of label words componentwise modulo `m`, truncated to `len + 1` coordinates. -/
@[expose] def sumModVec (m len : ℕ) (xs : List (List ℕ)) : List ℕ :=
  xs.foldl (addModVec m len) (zeroModVec len)

/-- Read the table row for colour `c` modulo `m` (zero label word for colour `0`, otherwise index
`c % m - 1` in `table`). -/
@[expose] def rowWord (m len : ℕ) (table : List (List ℕ)) (c : ℕ) : List ℕ :=
  if c % m = 0 then zeroModVec len else table.getD (c % m - 1) (zeroModVec len)

/-- Word representation of the offset vector `Δ_i = (δ_i, 1)` of sort `i`. -/
@[expose] def offsetWord (ms ks : List ℕ) (i : ℕ) (δs : List (List ℕ)) : List ℕ :=
  (List.range (sortKeyLenAt ks i)).map
    (fun r => (δs.getD i []).getD r 0 % sortModAt ms i) ++ [1 % sortModAt ms i]

/-- Decode output residues `(Y_r.colour - d_r) mod μ(s_r)`. -/
@[expose] def decodeWord (ms ks outSorts : List ℕ) (outLabels : List (List ℕ))
    (d : List ℕ) : List ℕ :=
  (List.range outSorts.length).map fun idx =>
    let s := outSorts.getD idx 0
    let m := sortModAt ms s
    let col := (outLabels.getD idx []).getD (sortKeyLenAt ks s) 0
    (col % m + (m - d.getD idx 0 % m)) % m

/-- Extract the active colour modulo `sortModAt ms s` of each label in `labels`. -/
@[expose] def coloursWord (ms ks sorts : List ℕ) (labels : List (List ℕ)) : List ℕ :=
  (List.range sorts.length).map fun idx =>
    let s := sorts.getD idx 0
    (labels.getD idx []).getD (sortKeyLenAt ks s) 0 % sortModAt ms s

/-- Encode input residues `inp` against zero labels `zeroLabels` and offsets `δs`. -/
@[expose] def encodeWord (ms ks inputSorts : List ℕ) (zeroLabels δs : List (List ℕ))
    (inp : List ℕ) : List (List ℕ) :=
  (List.range inputSorts.length).map fun idx =>
    let s := inputSorts.getD idx 0
    let m := sortModAt ms s
    let len := sortKeyLenAt ks s
    addModVec m len (zeroLabels.getD idx [])
      (smulModVec m len (inp.getD idx 0) (offsetWord ms ks s δs))

/-- Output sort index produced by shape gate `g` in sort context `sorts`. -/
@[expose] def shapeGateOutSort (sorts : List ℕ) (g : WordBMRShapeGate) : ℕ :=
  if g.kind = 1 then sorts.getD g.arg 0 else g.targetSort

/-- Prepend shape gate `g`'s output sort to `sorts`. -/
@[expose] def stepShapeSorts (sorts : List ℕ) (g : WordBMRShapeGate) : List ℕ :=
  shapeGateOutSort sorts g :: sorts

/-- Collect `(sourceSort, targetSort)` pairs for every projection gate (`kind = 2`) in `gates`. -/
@[expose] def projSortPairs (inputSorts : List ℕ) (gates : List WordBMRShapeGate) :
    List (ℕ × ℕ) :=
  (gates.foldl (fun st g =>
    let pairsRev := if g.kind = 2 then (st.1.getD g.arg 0, g.targetSort) :: st.2 else st.2
    (stepShapeSorts st.1 g, pairsRev)) (inputSorts, [])).2.reverse

/-- Single gate evaluation step over `(gateIdx, sorts, remTables, labels)` on `WordBMRShapeGate`. -/
@[expose] def evalShapeStep (hash : List Bool → List Bool → List Bool) (k : ℕ)
    (ms ks : List ℕ) (st : ℕ × List ℕ × List (List (List ℕ)) × List (List ℕ))
    (g : WordBMRShapeGate) : ℕ × List ℕ × List (List (List ℕ)) × List (List ℕ) :=
  let (idx, sorts, tbls, labels) := st
  if g.kind = 0 then
    let L := sumModVec (sortModAt ms g.targetSort) (sortKeyLenAt ks g.targetSort)
      (g.args.map fun r => labels.getD r [])
    (idx + 1, stepShapeSorts sorts g, tbls, L :: labels)
  else if g.kind = 1 then
    let i := sorts.getD g.arg 0
    let L := smulModVec (sortModAt ms i) (sortKeyLenAt ks i) g.coeff (labels.getD g.arg [])
    (idx + 1, stepShapeSorts sorts g, tbls, L :: labels)
  else
    let i := sorts.getD g.arg 0
    let j := g.targetSort
    let W := labels.getD g.arg []
    let c := W.getD (sortKeyLenAt ks i) 0
    let rW := rowWord (sortModAt ms i) (sortKeyLenAt ks j) (tbls.headD []) c
    let hw := hashWordAt hash k ms ks (BitString.lowBits k idx) i W j
    let L := subModVec (sortModAt ms j) (sortKeyLenAt ks j) rW hw
    (idx + 1, stepShapeSorts sorts g, tbls.tail, L :: labels)

/-- Evaluate all output wire sorts and active labels from a `WordBMRShape`, projection `tables`,
and `inputLabels`. -/
@[expose] def evalShapeState (hash : List Bool → List Bool → List Bool) (k : ℕ)
    (ms ks : List ℕ) (shape : WordBMRShape) (tables : List (List (List ℕ)))
    (inputLabels : List (List ℕ)) : List ℕ × List (List ℕ) :=
  let (_, finalSorts, _, allLabels) :=
    shape.gates.foldl (evalShapeStep hash k ms ks) (0, shape.inputSorts, tables, inputLabels)
  (shape.outputs.map fun r => finalSorts.getD r 0, shape.outputs.map fun r => allLabels.getD r [])

/-- Evaluate a `BMRView` on a `WordBMRShape` and decode the output residues. -/
@[expose] def evalGarbledWord (hash : List Bool → List Bool → List Bool) (k : ℕ)
    (ms ks : List ℕ) (shape : WordBMRShape) (v : BMRView) : List ℕ :=
  let out := evalShapeState hash k ms ks shape v.tables v.inputLabels
  decodeWord ms ks out.1 out.2 v.decoding

/-- One row entry `H(t, W_0 + x Δ_i) + φ(x) Δ_j` during word garbling of a projection gate. -/
@[expose] def garbleProjRow (hash : List Bool → List Bool → List Bool) (k : ℕ)
    (ms ks : List ℕ) (idx i j : ℕ) (W₀ : List ℕ) (δs : List (List ℕ))
    (projTable : List ℕ) (x : ℕ) : List ℕ :=
  let mᵢ := sortModAt ms i
  let mⱼ := sortModAt ms j
  let ℓᵢ := sortKeyLenAt ks i
  let ℓⱼ := sortKeyLenAt ks j
  let inpLbl := addModVec mᵢ ℓᵢ W₀ (smulModVec mᵢ ℓᵢ x (offsetWord ms ks i δs))
  let hLbl := hashWordAt hash k ms ks (BitString.lowBits k idx) i inpLbl j
  let y := projTable.getD (x % mᵢ) 0
  addModVec mⱼ ℓⱼ hLbl (smulModVec mⱼ ℓⱼ y (offsetWord ms ks j δs))

/-- Word garbling fold step over `(idx, sorts, zeroLabels, tablesRev)` on `WordBMRGate`. -/
@[expose] def garbleStep (hash : List Bool → List Bool → List Bool) (k : ℕ)
    (ms ks : List ℕ) (δs : List (List ℕ))
    (st : ℕ × List ℕ × List (List ℕ) × List (List (List ℕ))) (g : WordBMRGate) :
    ℕ × List ℕ × List (List ℕ) × List (List (List ℕ)) :=
  let (idx, sorts, zeroLbls, tablesRev) := st
  if g.kind = 0 then
    let L := sumModVec (sortModAt ms g.targetSort) (sortKeyLenAt ks g.targetSort)
      (g.args.map fun r => zeroLbls.getD r [])
    (idx + 1, stepGateSorts sorts g, L :: zeroLbls, tablesRev)
  else if g.kind = 1 then
    let i := sorts.getD g.arg 0
    let L := smulModVec (sortModAt ms i) (sortKeyLenAt ks i) g.coeff (zeroLbls.getD g.arg [])
    (idx + 1, stepGateSorts sorts g, L :: zeroLbls, tablesRev)
  else
    let i := sorts.getD g.arg 0
    let j := g.targetSort
    let mᵢ := sortModAt ms i
    let mⱼ := sortModAt ms j
    let ℓᵢ := sortKeyLenAt ks i
    let ℓⱼ := sortKeyLenAt ks j
    let W₀ := zeroLbls.getD g.arg []
    let negTau := (mᵢ - W₀.getD ℓᵢ 0 % mᵢ) % mᵢ
    let uNegTau := garbleProjRow hash k ms ks idx i j W₀ δs g.projTable negTau
    let outZero := negModVec mⱼ ℓⱼ uNegTau
    let tbl := (List.range (mᵢ - 1)).map fun r =>
      let row := garbleProjRow hash k ms ks idx i j W₀ δs g.projTable ((r + 1 + negTau) % mᵢ)
      subModVec mⱼ ℓⱼ row uNegTau
    (idx + 1, stepGateSorts sorts g, outZero :: zeroLbls, tbl :: tablesRev)

/-- Deterministic word garbled view from sampled offsets `δs` and input zero labels `E`. -/
@[expose] def garbleViewFromCoins (hash : List Bool → List Bool → List Bool) (k : ℕ)
    (ms ks : List ℕ) (ch : BMRChallenge) (δs E : List (List ℕ)) : BMRView :=
  let (_, outSortsWord, outZerosWord, tablesRev) :=
    ch.circuit.gates.foldl (garbleStep hash k ms ks δs) (0, ch.circuit.inputSorts, E, [])
  let outSorts := ch.circuit.outputs.map fun r => outSortsWord.getD r 0
  let outZeros := ch.circuit.outputs.map fun r => outZerosWord.getD r []
  ⟨tablesRev.reverse, encodeWord ms ks ch.circuit.inputSorts E δs ch.input,
    coloursWord ms ks outSorts outZeros⟩

/-- Approximately uniform residue `< m` sampled in `k + m` fair coin bits (`2 ≤ m`). -/
@[expose] noncomputable def sampleRes (k m : ℕ) : ProbComp ℕ :=
  (fun r => min r m) <$> ProbComp.sampleModNat (k + m) m

/-- Sample one word label of modulus `m` and key dimension `len`. -/
@[expose] noncomputable def sampleLabelWord (k m len : ℕ) : ProbComp (List ℕ) := do
  let key ← OracleComp.replicate len (sampleRes k m)
  let col ← sampleRes k m
  return key ++ [col]

/-- Sample independent label words for all wire sorts in `sorts`. -/
@[expose] noncomputable def sampleInputLabels (k : ℕ) (ms ks sorts : List ℕ) :
    ProbComp (List (List ℕ)) :=
  sorts.mapM fun s => sampleLabelWord k (sortModAt ms s) (sortKeyLenAt ks s)

/-- Sample offset vectors `δs` for all sorts in `ms`. -/
@[expose] noncomputable def sampleOffsets (k : ℕ) (ms ks : List ℕ) : ProbComp (List (List ℕ)) :=
  (List.range ms.length).mapM fun i =>
    OracleComp.replicate (sortKeyLenAt ks i) (sampleRes k (sortModAt ms i))

/-- Word-level strict-PPT garbling view sampler for challenge `ch`. -/
@[expose] noncomputable def garbleWord (hash : List Bool → List Bool → List Bool) (k : ℕ)
    (ms ks : List ℕ) (ch : BMRChallenge) : ProbComp BMRView := do
  let δs ← sampleOffsets k ms ks
  let E ← sampleInputLabels k ms ks ch.circuit.inputSorts
  return garbleViewFromCoins hash k ms ks ch δs E

/-- Sample uniform random projection tables matching a shape's `(sourceSort, targetSort)` list. -/
@[expose] noncomputable def sampleSimTables (k : ℕ) (ms ks : List ℕ) (pairs : List (ℕ × ℕ)) :
    ProbComp (List (List (List ℕ))) :=
  pairs.mapM fun p =>
    OracleComp.replicate (sortModAt ms p.1 - 1)
      (sampleLabelWord k (sortModAt ms p.2) (sortKeyLenAt ks p.2))

/-- Uniform strict-PPT simulator reading only `(k, outVals, shape)` without projection truth
tables. -/
@[expose] noncomputable def simulateWord (hash : List Bool → List Bool → List Bool)
    (moduli keyLens : ℕ → List ℕ) (x : ℕ × List ℕ × WordBMRShape) : ProbComp BMRView := do
  let (k, outVals, shape) := x
  let ms := moduli k
  let ks := keyLens k
  let A ← sampleInputLabels k ms ks shape.inputSorts
  let R ← sampleSimTables k ms ks (projSortPairs shape.inputSorts shape.gates)
  let out := evalShapeState hash k ms ks shape R A
  return ⟨R, A, decodeWord ms ks out.1 out.2 outVals⟩

end WordGarbling

/-! ### Polynomial-time certificates for word garbling and simulation -/

section WordGarblingPolyTime

attribute [local fun_prop] sortModAt_polyTime sortKeyLenAt_polyTime listGetD_polyTime
  getElem?_getD_polyTime

@[local fun_prop]
private theorem bmrView_mk_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {t : γ → List (List (List ℕ))} {a : γ → List (List ℕ)} {d : γ → List ℕ}
    (ht : ComputableInPolyTime t encIn (encList (encList (encList encUnary))))
    (ha : ComputableInPolyTime a encIn (encList (encList encUnary)))
    (hd : ComputableInPolyTime d encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => (⟨t x, a x, d x⟩ : BMRView)) encIn encBMRView :=
  ComputableInPolyTime.of_enc_eq (ht.prod (ha.prod hd)) fun _ => rfl

@[local fun_prop]
private theorem zeroModVec_polyTime {γ : Type} {encIn : γ ↪ List Bool} {len : γ → ℕ}
    (hlen : ComputableInPolyTime len encIn encUnary) :
    ComputableInPolyTime (fun x => zeroModVec (len x)) encIn (encList encUnary) := by
  polytime [zeroModVec]

@[local fun_prop]
private theorem addModVec_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {m len : γ → ℕ} {a b : γ → List ℕ}
    (hm : ComputableInPolyTime m encIn encUnary) (hlen : ComputableInPolyTime len encIn encUnary)
    (ha : ComputableInPolyTime a encIn (encList encUnary))
    (hb : ComputableInPolyTime b encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => addModVec (m x) (len x) (a x) (b x)) encIn
      (encList encUnary) := by
  dsimp only [addModVec]
  exact ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_add' hlen (by polytime)))
    (ComputableInPolyTime.unary_mod' (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.listGetDWithInput (ha.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _) 0)
      (ComputableInPolyTime.listGetDWithInput (hb.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _) 0)) (hm.comp (ComputableInPolyTime.fst _ _)))

@[local fun_prop]
private theorem negModVec_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {m len : γ → ℕ} {a : γ → List ℕ}
    (hm : ComputableInPolyTime m encIn encUnary) (hlen : ComputableInPolyTime len encIn encUnary)
    (ha : ComputableInPolyTime a encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => negModVec (m x) (len x) (a x)) encIn (encList encUnary) := by
  dsimp only [negModVec]
  exact ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_add' hlen (by polytime)))
    (ComputableInPolyTime.unary_mod' (ComputableInPolyTime.unary_sub'
      (hm.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.unary_mod'
        (ComputableInPolyTime.listGetDWithInput (ha.comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.snd _ _) 0)
        (hm.comp (ComputableInPolyTime.fst _ _))))
      (hm.comp (ComputableInPolyTime.fst _ _)))

@[local fun_prop]
private theorem subModVec_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {m len : γ → ℕ} {a b : γ → List ℕ}
    (hm : ComputableInPolyTime m encIn encUnary) (hlen : ComputableInPolyTime len encIn encUnary)
    (ha : ComputableInPolyTime a encIn (encList encUnary))
    (hb : ComputableInPolyTime b encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => subModVec (m x) (len x) (a x) (b x)) encIn
      (encList encUnary) := by
  dsimp only [subModVec]
  exact ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_add' hlen (by polytime)))
    (ComputableInPolyTime.unary_mod' (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.listGetDWithInput (ha.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _) 0)
      (ComputableInPolyTime.unary_sub' (hm.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.unary_mod'
          (ComputableInPolyTime.listGetDWithInput (hb.comp (ComputableInPolyTime.fst _ _))
            (ComputableInPolyTime.snd _ _) 0)
          (hm.comp (ComputableInPolyTime.fst _ _)))))
      (hm.comp (ComputableInPolyTime.fst _ _)))

@[local fun_prop]
private theorem smulModVec_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {m len c : γ → ℕ} {a : γ → List ℕ}
    (hm : ComputableInPolyTime m encIn encUnary) (hlen : ComputableInPolyTime len encIn encUnary)
    (hc : ComputableInPolyTime c encIn encUnary)
    (ha : ComputableInPolyTime a encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => smulModVec (m x) (len x) (c x) (a x)) encIn
      (encList encUnary) := by
  dsimp only [smulModVec]
  exact ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_add' hlen (by polytime)))
    (ComputableInPolyTime.unary_mod' (ComputableInPolyTime.unary_mul'
      (hc.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.listGetDWithInput (ha.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _) 0)) (hm.comp (ComputableInPolyTime.fst _ _)))

@[local fun_prop]
private theorem sumModVec_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {m len : γ → ℕ} {xs : γ → List (List ℕ)}
    (hm : ComputableInPolyTime m encIn encUnary) (hlen : ComputableInPolyTime len encIn encUnary)
    (hxs : ComputableInPolyTime xs encIn (encList (encList encUnary)))
    (hm_pos : ∀ x, 0 < m x) :
    ComputableInPolyTime (fun x => sumModVec (m x) (len x) (xs x)) encIn (encList encUnary) := by
  let inv (x : γ) (_ : List (List ℕ)) (acc : List ℕ) : Prop :=
    acc.length = len x + 1 ∧ ∀ v ∈ acc, v ≤ m x
  have hstep : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List ℕ) × List ℕ => addModVec p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encUnary encUnary) (encList encUnary)) (encList encUnary))
      (encList encUnary) := by polytime
  have hlenPB : PolyBounded (fun x => (encIn x).length) (fun x => len x + 1) :=
    (hlen.polyBounded_length.add (PolyBounded.const 1)).mono fun _ => by
      simp [encUnary_apply]
  have hmPB : PolyBounded (fun x => (encIn x).length) m :=
    hm.polyBounded_length.mono fun _ => by simp [encUnary_apply]
  refine (ComputableInPolyTime.foldlWith_spec
    (step := fun p acc v => addModVec p.1 p.2 acc v)
    (hm.prod hlen) hxs (zeroModVec_polyTime hlen) hstep inv ?_ ?_
    (hlenPB.mul (((PolyBounded.const 2).mul hmPB).add (PolyBounded.const 1))) ?_).1
  · intro x
    refine ⟨by simp [zeroModVec], fun v hv => ?_⟩
    simp only [zeroModVec, List.mem_replicate] at hv
    omega
  · intro x _ _ v _ _
    refine ⟨by simp [addModVec], fun w hw => ?_⟩
    simp only [addModVec, List.mem_map] at hw
    obtain ⟨r, _, rfl⟩ := hw
    exact (Nat.mod_lt _ (hm_pos x)).le
  · intro x _ acc _ ⟨hl, hv⟩
    exact length_encList_unary_le hl.le hv

@[local fun_prop]
private theorem rowWord_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {m len c : γ → ℕ} {tbl : γ → List (List ℕ)}
    (hm : ComputableInPolyTime m encIn encUnary) (hlen : ComputableInPolyTime len encIn encUnary)
    (htbl : ComputableInPolyTime tbl encIn (encList (encList encUnary)))
    (hc : ComputableInPolyTime c encIn encUnary) :
    ComputableInPolyTime (fun x => rowWord (m x) (len x) (tbl x) (c x)) encIn
      (encList encUnary) := by
  have hcond : ComputableInPolyTime
      (fun x => decide (c x % m x ≠ 0) && decide (c x % m x - 1 < (tbl x).length))
      encIn encBool :=
    ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.decide_ne (ComputableInPolyTime.unary_mod' hc hm) (by polytime))
      (ComputableInPolyTime.unary_lt'
        (ComputableInPolyTime.unary_sub' (ComputableInPolyTime.unary_mod' hc hm) (by polytime))
        (by polytime))
  have hthen : ComputableInPolyTime (fun x => (tbl x).getD (c x % m x - 1) []) encIn
      (encList encUnary) :=
    ComputableInPolyTime.listGetDWithInput htbl
      (ComputableInPolyTime.unary_sub' (ComputableInPolyTime.unary_mod' hc hm) (by polytime)) []
  have helse : ComputableInPolyTime (fun x => zeroModVec (len x)) encIn (encList encUnary) :=
    by polytime
  convert hcond.ite' hthen helse using 1
  ext x
  by_cases h0 : c x % m x = 0 <;> by_cases hlt : c x % m x - 1 < (tbl x).length <;>
    simp [rowWord, h0, hlt, List.getD_eq_getElem?_getD]

@[local fun_prop]
private theorem offsetWord_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {ms ks : γ → List ℕ} {i : γ → ℕ} {δs : γ → List (List ℕ)}
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hks : ComputableInPolyTime ks encIn (encList encUnary))
    (hi : ComputableInPolyTime i encIn encUnary)
    (hδs : ComputableInPolyTime δs encIn (encList (encList encUnary))) :
    ComputableInPolyTime (fun x => offsetWord (ms x) (ks x) (i x) (δs x)) encIn
      (encList encUnary) := by
  dsimp only [offsetWord]
  have hmap : ComputableInPolyTime (fun x => (List.range (sortKeyLenAt (ks x) (i x))).map
      (fun r => ((δs x).getD (i x) []).getD r 0 % sortModAt (ms x) (i x)))
      encIn (encList encUnary) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp (by polytime))
      (ComputableInPolyTime.unary_mod'
        (ComputableInPolyTime.listGetDWithInput
          (ComputableInPolyTime.listGetDWithInput (hδs.comp (ComputableInPolyTime.fst _ _))
            (hi.comp (ComputableInPolyTime.fst _ _)) [])
          (ComputableInPolyTime.snd _ _) 0)
        (sortModAt_polyTime (hms.comp (ComputableInPolyTime.fst _ _))
          (hi.comp (ComputableInPolyTime.fst _ _))))
  have htail : ComputableInPolyTime (fun x => [1 % sortModAt (ms x) (i x)])
      encIn (encList encUnary) :=
    ComputableInPolyTime.cons' (ComputableInPolyTime.unary_mod' (by polytime) (by polytime))
      (by polytime)
  exact ComputableInPolyTime.listAppend' hmap htail

@[local fun_prop]
private theorem decodeWord_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {ms ks outSorts d : γ → List ℕ} {outLbls : γ → List (List ℕ)}
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hks : ComputableInPolyTime ks encIn (encList encUnary))
    (hout : ComputableInPolyTime outSorts encIn (encList encUnary))
    (hlbls : ComputableInPolyTime outLbls encIn (encList (encList encUnary)))
    (hd : ComputableInPolyTime d encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => decodeWord (ms x) (ks x) (outSorts x) (outLbls x) (d x))
      encIn (encList encUnary) := by
  dsimp only [decodeWord]
  exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp (by polytime))
    (ComputableInPolyTime.unary_mod' (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mod'
        (ComputableInPolyTime.listGetDWithInput
          (ComputableInPolyTime.listGetDWithInput (hlbls.comp (ComputableInPolyTime.fst _ _))
            (ComputableInPolyTime.snd _ _) [])
          (sortKeyLenAt_polyTime (hks.comp (ComputableInPolyTime.fst _ _))
            (ComputableInPolyTime.listGetDWithInput (hout.comp (ComputableInPolyTime.fst _ _))
              (ComputableInPolyTime.snd _ _) 0)) 0)
        (sortModAt_polyTime (hms.comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.listGetDWithInput (hout.comp (ComputableInPolyTime.fst _ _))
            (ComputableInPolyTime.snd _ _) 0)))
      (ComputableInPolyTime.unary_sub'
        (sortModAt_polyTime (hms.comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.listGetDWithInput (hout.comp (ComputableInPolyTime.fst _ _))
            (ComputableInPolyTime.snd _ _) 0))
        (ComputableInPolyTime.unary_mod'
          (ComputableInPolyTime.listGetDWithInput (hd.comp (ComputableInPolyTime.fst _ _))
            (ComputableInPolyTime.snd _ _) 0)
          (sortModAt_polyTime (hms.comp (ComputableInPolyTime.fst _ _))
            (ComputableInPolyTime.listGetDWithInput (hout.comp (ComputableInPolyTime.fst _ _))
              (ComputableInPolyTime.snd _ _) 0)))))
      (sortModAt_polyTime (hms.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.listGetDWithInput (hout.comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.snd _ _) 0)))

@[local fun_prop]
private theorem coloursWord_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {ms ks sorts : γ → List ℕ} {lbls : γ → List (List ℕ)}
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hks : ComputableInPolyTime ks encIn (encList encUnary))
    (hsorts : ComputableInPolyTime sorts encIn (encList encUnary))
    (hlbls : ComputableInPolyTime lbls encIn (encList (encList encUnary))) :
    ComputableInPolyTime (fun x => coloursWord (ms x) (ks x) (sorts x) (lbls x))
      encIn (encList encUnary) := by
  dsimp only [coloursWord]
  exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp (by polytime))
    (ComputableInPolyTime.unary_mod'
      (ComputableInPolyTime.listGetDWithInput
        (ComputableInPolyTime.listGetDWithInput (hlbls.comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.snd _ _) [])
        (sortKeyLenAt_polyTime (hks.comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.listGetDWithInput (hsorts.comp (ComputableInPolyTime.fst _ _))
            (ComputableInPolyTime.snd _ _) 0)) 0)
      (sortModAt_polyTime (hms.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.listGetDWithInput (hsorts.comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.snd _ _) 0)))

@[local fun_prop]
private theorem encodeWord_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {ms ks inputSorts inp : γ → List ℕ} {zeroLbls δs : γ → List (List ℕ)}
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hks : ComputableInPolyTime ks encIn (encList encUnary))
    (hsorts : ComputableInPolyTime inputSorts encIn (encList encUnary))
    (hE : ComputableInPolyTime zeroLbls encIn (encList (encList encUnary)))
    (hδs : ComputableInPolyTime δs encIn (encList (encList encUnary)))
    (hinp : ComputableInPolyTime inp encIn (encList encUnary)) :
    ComputableInPolyTime
      (fun x => encodeWord (ms x) (ks x) (inputSorts x) (zeroLbls x) (δs x) (inp x))
      encIn (encList (encList encUnary)) := by
  dsimp only [encodeWord]
  exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp (by polytime))
    (by polytime)

private theorem digestToWord_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {k m len : γ → ℕ} {digest : γ → List Bool}
    (hk : ComputableInPolyTime k encIn encUnary) (hm : ComputableInPolyTime m encIn encUnary)
    (hlen : ComputableInPolyTime len encIn encUnary)
    (hd : ComputableInPolyTime digest encIn encBits) (hm_pos : ∀ x, 0 < m x) :
    ComputableInPolyTime (fun x => digestToWord (k x) (m x) (len x) (digest x)) encIn
      (encList encUnary) := by
  dsimp only [digestToWord]
  have hval : ComputableInPolyTime (fun p : γ × ℕ =>
      BitString.binaryValue (BitString.listRow (k p.1 + m p.1) p.2 (digest p.1)) % m p.1)
      (encProd encIn encUnary) encUnary :=
    ComputableInPolyTime.binary_to_unary_bounded
      (ComputableInPolyTime.binary_mod' (by fun_prop)
        (ComputableInPolyTime.unary_to_binary.comp (hm.comp (ComputableInPolyTime.fst _ _))))
      (hm.comp (ComputableInPolyTime.fst _ _))
      fun p => (Nat.mod_lt _ (hm_pos p.1)).le
  exact ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_add' hlen (by polytime))) hval

@[local fun_prop]
private theorem hashWordAt_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {hash : List Bool → List Bool → List Bool}
    (hhash : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
      (encProd encBits encBits) encBits)
    {k i j : γ → ℕ} {ms ks w : γ → List ℕ} {t : γ → List Bool}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hks : ComputableInPolyTime ks encIn (encList encUnary))
    (ht : ComputableInPolyTime t encIn encBits) (hi : ComputableInPolyTime i encIn encUnary)
    (hw : ComputableInPolyTime w encIn (encList encUnary))
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime
      (fun x => hashWordAt hash (k x) (ms x) (ks x) (t x) (i x) (w x) (j x)) encIn
      (encList encUnary) := by
  dsimp only [hashWordAt]
  have hL : ComputableInPolyTime (fun x => encHashLeft (t x, i x, w x)) encIn encBits :=
    ComputableInPolyTime.encoding_comp (ht.prod (hi.prod hw))
  have hR : ComputableInPolyTime (fun x =>
      encHashRight (k x, j x, sortModAt (ms x) (j x), sortKeyLenAt (ks x) (j x)))
      encIn encBits :=
    ComputableInPolyTime.encoding_comp (by polytime)
  exact digestToWord_polyTime hk (sortModAt_polyTime hms hj) (sortKeyLenAt_polyTime hks hj)
    (hhash.comp (hL.prod hR)) fun x => sortModAt_pos (ms x) (j x)

private theorem shapeGateOutSort_le {sorts : List ℕ} {g : WordBMRShapeGate} {B : ℕ}
    (hs : ∀ s ∈ sorts, s ≤ B) (hg : (encWordBMRShapeGate g).length ≤ B) :
    shapeGateOutSort sorts g ≤ B := by
  dsimp only [shapeGateOutSort]
  split_ifs
  · by_cases ha : g.arg < sorts.length
    · exact hs _ (list_getD_mem sorts ha 0)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt ha),
        Option.getD_none]
      exact Nat.zero_le _
  · have hle : g.targetSort ≤ (encWordBMRShapeGate g).length := by
      simp only [encWordBMRShapeGate_apply, encWordBMRShapeGateFields, length_encProd,
        encUnary_apply, List.length_replicate]
      omega
    exact hle.trans hg

private theorem projSortPairs_inv_step {γ : Type}
    (gates : γ → List WordBMRShapeGate) (inputSorts : γ → List ℕ)
    (S : γ → ℕ) (hSin : ∀ x, (encList encUnary (inputSorts x)).length ≤ S x)
    (hSgt : ∀ x, (encList encWordBMRShapeGate (gates x)).length ≤ S x)
    (x : γ) (consumed : List WordBMRShapeGate) (st : List ℕ × List (ℕ × ℕ))
    (g : WordBMRShapeGate) (hpre : consumed ++ [g] <+: gates x)
    (hinv : st.1.length ≤ (inputSorts x).length + consumed.length ∧
      st.2.length ≤ consumed.length ∧
      (∀ s ∈ st.1, s ≤ S x) ∧ ∀ p ∈ st.2, p.1 ≤ S x ∧ p.2 ≤ S x) :
    let st' := (stepShapeSorts st.1 g,
      if g.kind = 2 then (st.1.getD g.arg 0, g.targetSort) :: st.2 else st.2)
    st'.1.length ≤ (inputSorts x).length + (consumed ++ [g]).length ∧
      st'.2.length ≤ (consumed ++ [g]).length ∧
      (∀ s ∈ st'.1, s ≤ S x) ∧ ∀ p ∈ st'.2, p.1 ≤ S x ∧ p.2 ≤ S x := by
  obtain ⟨h1, h2, h3, h4⟩ := hinv
  have hg := SizedListEncoding.length_elem_le (encA := encWordBMRShapeGate)
    (encL := encList encWordBMRShapeGate) (gates x) g (hpre.subset (by simp))
  have ht : g.targetSort ≤ S x := by
    have : g.targetSort ≤ (encWordBMRShapeGate g).length := by
      simp only [encWordBMRShapeGate_apply, encWordBMRShapeGateFields, length_encProd,
        encUnary_apply, List.length_replicate]; omega
    have := hSgt x; omega
  refine ⟨by simp [stepShapeSorts]; omega, ?_, fun s hs => ?_, fun p hp => ?_⟩
  · split_ifs <;> simp <;> omega
  · simp only [stepShapeSorts, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact shapeGateOutSort_le h3 (by have := hSin x; have := hSgt x; omega)
    · exact h3 s hs
  · split_ifs at hp
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · by_cases ha : g.arg < st.1.length
        · exact ⟨h3 _ (list_getD_mem st.1 ha 0), ht⟩
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt ha),
            Option.getD_none]
          exact ⟨Nat.zero_le _, ht⟩
      · exact h4 p hp
    · exact h4 p hp

@[local fun_prop]
private theorem projSortPairs_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {inputSorts : γ → List ℕ} {gates : γ → List WordBMRShapeGate}
    (hin : ComputableInPolyTime inputSorts encIn (encList encUnary))
    (hgates : ComputableInPolyTime gates encIn (encList encWordBMRShapeGate)) :
    ComputableInPolyTime (fun x => projSortPairs (inputSorts x) (gates x)) encIn
      (encList (encProd encUnary encUnary)) := by
  let S (x : γ) :=
    (encList encUnary (inputSorts x)).length + (encList encWordBMRShapeGate (gates x)).length
  let inv (x : γ) (consumed : List WordBMRShapeGate) (st : List ℕ × List (ℕ × ℕ)) : Prop :=
    st.1.length ≤ (inputSorts x).length + consumed.length ∧
      st.2.length ≤ consumed.length ∧
      (∀ s ∈ st.1, s ≤ S x) ∧ ∀ p ∈ st.2, p.1 ≤ S x ∧ p.2 ≤ S x
  have hstep : ComputableInPolyTime
      (fun q : (List ℕ × List (ℕ × ℕ)) × WordBMRShapeGate =>
        (stepShapeSorts q.1.1 q.2,
          if q.2.kind = 2 then (q.1.1.getD q.2.arg 0, q.2.targetSort) :: q.1.2 else q.1.2))
      (encProd (encProd (encList encUnary) (encList (encProd encUnary encUnary)))
        encWordBMRShapeGate)
      (encProd (encList encUnary) (encList (encProd encUnary encUnary))) := by
    polytime [stepShapeSorts, shapeGateOutSort]
  have hS : PolyBounded (fun x => (encIn x).length) S :=
    hin.polyBounded_length.add hgates.polyBounded_length
  have hfold := (ComputableInPolyTime.foldl_spec
    (step := fun st g => (stepShapeSorts st.1 g,
      if g.kind = 2 then (st.1.getD g.arg 0, g.targetSort) :: st.2 else st.2))
    hgates (hin.prod (ComputableInPolyTime.const []))
    hstep inv ?_ ?_ (((PolyBounded.const 2).mul (hS.mul (((PolyBounded.const 6).mul hS).add
      (PolyBounded.const 6)))).add (PolyBounded.const 2)) ?_).1
  · dsimp only [projSortPairs]
    exact ComputableInPolyTime.listReverseWithInput hfold.snd'
  · intro x
    refine ⟨Nat.le_add_right _ _, Nat.zero_le _, fun s hs => ?_, fun _ hp => by simp at hp⟩
    have := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
      (inputSorts x) s hs
    simp only [encUnary_apply, List.length_replicate] at this
    dsimp only [S]; omega
  · exact fun x consumed st g hpre hinv =>
      projSortPairs_inv_step gates inputSorts S (fun _ => Nat.le_add_right _ _)
        (fun _ => Nat.le_add_left _ _) x consumed st g hpre hinv
  · intro x consumed st hpre ⟨h1, h2, h3, h4⟩
    have hlen1 := length_le_length_encList encUnary (inputSorts x)
    have hlen2 : consumed.length ≤ (gates x).length := hpre.length_le
    have hlen3 := length_le_length_encList encWordBMRShapeGate (gates x)
    have hst1 : st.1.length ≤ S x := by dsimp only [S]; omega
    have hst2 : st.2.length ≤ S x := by dsimp only [S]; omega
    have hl1 := length_encList_unary_le hst1 h3
    have hl2 := length_encList_le_mul (encProd encUnary encUnary)
      (b := 3 * S x + 1) hst2 fun p hp => by
      obtain ⟨hp1, hp2⟩ := h4 p hp
      simp only [length_encProd, encUnary_apply, List.length_replicate]
      omega
    have hquad : 2 * (S x * (2 * S x + 1)) + S x * (2 * (3 * S x + 1) + 1) ≤
        2 * (S x * (6 * S x + 6)) := by
      nlinarith
    dsimp only [S] at hl1 hl2 hquad ⊢
    rw [length_encProd]; omega

private theorem length_le_subModVec (m len : ℕ) (a b : List ℕ) :
    (subModVec m len a b).length = len + 1 := by simp [subModVec]

private theorem mem_subModVec_lt {m len : ℕ} (hm : 0 < m) (a b : List ℕ) {v : ℕ}
    (hv : v ∈ subModVec m len a b) : v < m := by
  simp only [subModVec, List.mem_map] at hv
  obtain ⟨r, _, rfl⟩ := hv
  exact Nat.mod_lt _ hm

private theorem mem_sumModVec_lt {m len : ℕ} (hm : 0 < m) (xs : List (List ℕ)) {v : ℕ}
    (hv : v ∈ sumModVec m len xs) : v < m := by
  dsimp only [sumModVec] at hv
  induction xs using List.reverseRecOn with
  | nil =>
    simp only [List.foldl_nil, zeroModVec, List.mem_replicate] at hv
    omega
  | append_singleton ys y _ =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, addModVec, List.mem_map] at hv
    obtain ⟨r, _, rfl⟩ := hv
    exact Nat.mod_lt _ hm

private theorem length_sumModVec (m len : ℕ) (xs : List (List ℕ)) :
    (sumModVec m len xs).length = len + 1 := by
  dsimp only [sumModVec]
  induction xs using List.reverseRecOn with
  | nil => simp [zeroModVec]
  | append_singleton _ _ _ =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, addModVec, List.length_map,
      List.length_range]

private theorem sortKeyLenAt_le_length_encList (ks : List ℕ) (idx : ℕ) :
    sortKeyLenAt ks idx ≤ (encList encUnary ks).length := by
  dsimp only [sortKeyLenAt]
  by_cases hlt : idx < ks.length
  · have hle := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
      ks (ks.getD idx 0) (list_getD_mem ks hlt 0)
    simpa only [encUnary_apply, List.length_replicate] using hle
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt),
      Option.getD_none]
    exact Nat.zero_le _

private theorem mem_smulModVec_lt {m len c : ℕ} (hm : 0 < m) (a : List ℕ) {v : ℕ}
    (hv : v ∈ smulModVec m len c a) : v < m := by
  simp only [smulModVec, List.mem_map] at hv
  obtain ⟨r, _, rfl⟩ := hv
  exact Nat.mod_lt _ hm

private theorem evalShapeStep_head_bound (hash : List Bool → List Bool → List Bool)
    (k : ℕ) (ms ks : List ℕ)
    (st : ℕ × List ℕ × List (List (List ℕ)) × List (List ℕ)) (g : WordBMRShapeGate) :
    let L := (evalShapeStep hash k ms ks st g).2.2.2.headD []
    L.length ≤ (encList encUnary ks).length + 1 ∧
      ∀ v ∈ L, v ≤ 2 + (encList encUnary ms).length := by
  rcases st with ⟨idx, sorts, tbls, labels⟩
  dsimp only [evalShapeStep]
  split_ifs
  · refine ⟨?_, fun v hv => ?_⟩
    · rw [List.headD_cons, length_sumModVec]
      exact Nat.add_le_add_right (sortKeyLenAt_le_length_encList ks _) 1
    · rw [List.headD_cons] at hv
      exact (mem_sumModVec_lt (sortModAt_pos ms _) _ hv).le.trans
        (sortModAt_le_length_encList ms _)
  · refine ⟨?_, fun v hv => ?_⟩
    · simp only [List.headD_cons, smulModVec, List.length_map, List.length_range]
      exact Nat.add_le_add_right (sortKeyLenAt_le_length_encList ks _) 1
    · rw [List.headD_cons] at hv
      exact (mem_smulModVec_lt (sortModAt_pos ms _) _ hv).le.trans
        (sortModAt_le_length_encList ms _)
  · refine ⟨?_, fun v hv => ?_⟩
    · simp only [List.headD_cons, subModVec, List.length_map, List.length_range]
      exact Nat.add_le_add_right (sortKeyLenAt_le_length_encList ks _) 1
    · rw [List.headD_cons] at hv
      exact (mem_subModVec_lt (sortModAt_pos ms _) _ _ hv).le.trans
        (sortModAt_le_length_encList ms _)

@[local fun_prop]
private theorem listHeadD_polyTime {α γ : Type} {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {list : γ → List α} (fallback : α)
    (hlist : ComputableInPolyTime list encIn (encList encA)) :
    ComputableInPolyTime (fun x => (list x).headD fallback) encIn encA := by
  have hfun : (fun x => (list x).headD fallback) = fun x => (list x).getD 0 fallback :=
    funext fun x => by cases list x <;> rfl
  rw [hfun]
  exact ComputableInPolyTime.listGetDWithInput hlist (ComputableInPolyTime.const 0) fallback

@[local fun_prop]
private theorem evalShapeStep_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {hash : List Bool → List Bool → List Bool}
    (hhash : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
      (encProd encBits encBits) encBits)
    {k : γ → ℕ} {ms ks : γ → List ℕ}
    {st : γ → ℕ × List ℕ × List (List (List ℕ)) × List (List ℕ)} {g : γ → WordBMRShapeGate}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hks : ComputableInPolyTime ks encIn (encList encUnary))
    (hst : ComputableInPolyTime st encIn (encProd encUnary (encProd (encList encUnary)
      (encProd (encList (encList (encList encUnary))) (encList (encList encUnary))))))
    (hg : ComputableInPolyTime g encIn encWordBMRShapeGate) :
    ComputableInPolyTime (fun x => evalShapeStep hash (k x) (ms x) (ks x) (st x) (g x)) encIn
      (encProd encUnary (encProd (encList encUnary)
        (encProd (encList (encList (encList encUnary))) (encList (encList encUnary))))) := by
  let encSt : (ℕ × List ℕ × List (List (List ℕ)) × List (List ℕ)) ↪ List Bool :=
    encProd encUnary (encProd (encList encUnary)
      (encProd (encList (encList (encList encUnary))) (encList (encList encUnary))))
  have hargs : ComputableInPolyTime
      (fun x => (g x).args.map fun r => (st x).2.2.2.getD r []) encIn
      (encList (encList encUnary)) :=
    ComputableInPolyTime.mapWithInput (by polytime) (by polytime)
  have hsum : ComputableInPolyTime (fun x => sumModVec (sortModAt (ms x) (g x).targetSort)
      (sortKeyLenAt (ks x) (g x).targetSort)
      ((g x).args.map fun r => (st x).2.2.2.getD r [])) encIn (encList encUnary) :=
    sumModVec_polyTime (by polytime) (by polytime) hargs fun x => sortModAt_pos (ms x) _
  have hb0 : ComputableInPolyTime (fun x =>
      ((st x).1 + 1, stepShapeSorts (st x).2.1 (g x), (st x).2.2.1,
        sumModVec (sortModAt (ms x) (g x).targetSort) (sortKeyLenAt (ks x) (g x).targetSort)
          ((g x).args.map fun r => (st x).2.2.2.getD r []) :: (st x).2.2.2)) encIn encSt := by
    polytime [stepShapeSorts, shapeGateOutSort]
  have hb1 : ComputableInPolyTime (fun x =>
      ((st x).1 + 1, stepShapeSorts (st x).2.1 (g x), (st x).2.2.1,
        smulModVec (sortModAt (ms x) ((st x).2.1.getD (g x).arg 0))
          (sortKeyLenAt (ks x) ((st x).2.1.getD (g x).arg 0)) (g x).coeff
          ((st x).2.2.2.getD (g x).arg []) :: (st x).2.2.2)) encIn encSt := by
    polytime [stepShapeSorts, shapeGateOutSort]
  have hhw : ComputableInPolyTime (fun x =>
      let i := (st x).2.1.getD (g x).arg 0
      let W := (st x).2.2.2.getD (g x).arg []
      hashWordAt hash (k x) (ms x) (ks x) (BitString.lowBits (k x) (st x).1) i W
        (g x).targetSort) encIn (encList encUnary) :=
    hashWordAt_polyTime hhash hk hms hks
      (ComputableInPolyTime.bitsLow hk (ComputableInPolyTime.unary_to_binary.comp (by polytime)))
      (by polytime) (by polytime) (by polytime)
  have hb2 : ComputableInPolyTime (fun x =>
      let i := (st x).2.1.getD (g x).arg 0
      let j := (g x).targetSort
      let W := (st x).2.2.2.getD (g x).arg []
      let c := W.getD (sortKeyLenAt (ks x) i) 0
      let rW := rowWord (sortModAt (ms x) i) (sortKeyLenAt (ks x) j) ((st x).2.2.1.headD []) c
      let hw := hashWordAt hash (k x) (ms x) (ks x) (BitString.lowBits (k x) (st x).1) i W j
      ((st x).1 + 1, stepShapeSorts (st x).2.1 (g x), (st x).2.2.1.tail,
        subModVec (sortModAt (ms x) j) (sortKeyLenAt (ks x) j) rW hw :: (st x).2.2.2)) encIn
      encSt := by
    polytime [stepShapeSorts, shapeGateOutSort]
  have hc0 : ComputableInPolyTime (fun x => decide ((g x).kind = 0)) encIn encBool := by polytime
  have hc1 : ComputableInPolyTime (fun x => decide ((g x).kind = 1)) encIn encBool := by polytime
  convert hc0.ite' hb0 (hc1.ite' hb1 hb2) using 1
  funext x
  rcases st x with ⟨idx, sorts, tbls, labels⟩
  simp only [evalShapeStep, decide_eq_true_eq]

private theorem evalShapeState_preserve (hash : List Bool → List Bool → List Bool)
    (k : ℕ) (ms ks inputSorts : List ℕ) (inputLabels : List (List ℕ))
    (tables0 : List (List (List ℕ))) (gates consumed : List WordBMRShapeGate)
    (st : ℕ × List ℕ × List (List (List ℕ)) × List (List ℕ)) (g : WordBMRShapeGate)
    (S K M G : ℕ)
    (hK : (encList encUnary ks).length + 1 ≤ K) (hM : 2 + (encList encUnary ms).length ≤ M)
    (hG : 2 * (K * (2 * M + 1)) + 1 ≤ G)
    (_hpre : consumed ++ [g] <+: gates)
    (hS_g : (encWordBMRShapeGate g).length ≤ S)
    (h1 : st.1 ≤ consumed.length) (h2 : st.2.1.length ≤ inputSorts.length + consumed.length)
    (h3 : ∀ s ∈ st.2.1, s ≤ S) (h4 : st.2.2.1 <:+ tables0)
    (h5 : (encList (encList encUnary) st.2.2.2).length ≤
      (encList (encList encUnary) inputLabels).length + consumed.length * G) :
    let st' := evalShapeStep hash k ms ks st g
    st'.1 ≤ (consumed ++ [g]).length ∧
      st'.2.1.length ≤ inputSorts.length + (consumed ++ [g]).length ∧
      (∀ s ∈ st'.2.1, s ≤ S) ∧ st'.2.2.1 <:+ tables0 ∧
      (encList (encList encUnary) st'.2.2.2).length ≤
        (encList (encList encUnary) inputLabels).length + (consumed ++ [g]).length * G := by
  rcases st with ⟨idx, sorts, tbls, labels⟩
  dsimp only at h1 h2 h3 h4 h5
  have hout := evalShapeStep_head_bound hash k ms ks (idx, sorts, tbls, labels) g
  have hlen := length_encList_unary_le hout.1 hout.2
  have hsorts : ∀ s ∈ stepShapeSorts sorts g, s ≤ S := by
    intro s hs
    simp only [stepShapeSorts, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact shapeGateOutSort_le h3 hS_g
    · exact h3 s hs
  have hpush (h : List ℕ)
      (hle : (encList encUnary h).length ≤
        ((encList encUnary ks).length + 1) * (2 * (2 + (encList encUnary ms).length) + 1)) :
      (encList (encList encUnary) (h :: labels)).length ≤
        (encList (encList encUnary) inputLabels).length + (consumed ++ [g]).length * G := by
    have hKle : ((encList encUnary ks).length + 1) * (2 * (2 + (encList encUnary ms).length) + 1)
        ≤ K * (2 * M + 1) :=
      Nat.mul_le_mul hK (by omega)
    have hhead : (encList encUnary h).length ≤ K * (2 * M + 1) := hle.trans hKle
    simp only [encList_cons, List.length_append, length_delimit, List.length_singleton,
      Nat.add_mul, Nat.one_mul]
    omega
  dsimp only [evalShapeStep] at hlen ⊢
  split_ifs at hlen ⊢
  all_goals simp only [List.headD_cons] at hlen
  · exact ⟨by simp; omega, by simp [stepShapeSorts]; omega, hsorts, h4, hpush _ hlen⟩
  · exact ⟨by simp; omega, by simp [stepShapeSorts]; omega, hsorts, h4, hpush _ hlen⟩
  · exact ⟨by simp; omega, by simp [stepShapeSorts]; omega, hsorts,
      (List.tail_suffix _).trans h4, hpush _ hlen⟩

private theorem evalShapeState_size_le {γ : Type}
    (ks : γ → List ℕ) (ms : γ → List ℕ) (shape : γ → WordBMRShape)
    (tables : γ → List (List (List ℕ))) (inputLabels : γ → List (List ℕ))
    (x : γ) (consumed : List WordBMRShapeGate)
    (st : ℕ × List ℕ × List (List (List ℕ)) × List (List ℕ))
    (hpre : consumed <+: (shape x).gates)
    (h1 : st.1 ≤ consumed.length)
    (h2 : st.2.1.length ≤ (shape x).inputSorts.length + consumed.length)
    (h3 : ∀ s ∈ st.2.1, s ≤ (encList encUnary (shape x).inputSorts).length +
      (encList encWordBMRShapeGate (shape x).gates).length)
    (h4 : st.2.2.1 <:+ tables x)
    (h5 : (encList (encList encUnary) st.2.2.2).length ≤
      (encList (encList encUnary) (inputLabels x)).length + consumed.length *
        (2 * (((encList encUnary (ks x)).length + 1) *
          (2 * (2 + (encList encUnary (ms x)).length) + 1)) + 1)) :
    (encProd encUnary (encProd (encList encUnary) (encProd
        (encList (encList (encList encUnary))) (encList (encList encUnary)))) st).length ≤
      8 * ((shape x).gates.length +
        ((encList encUnary (shape x).inputSorts).length +
          (encList encWordBMRShapeGate (shape x).gates).length) *
          (2 * ((encList encUnary (shape x).inputSorts).length +
            (encList encWordBMRShapeGate (shape x).gates).length) + 1) +
        (encList (encList (encList encUnary)) (tables x)).length +
        ((encList (encList encUnary) (inputLabels x)).length + (shape x).gates.length *
          (2 * (((encList encUnary (ks x)).length + 1) *
            (2 * (2 + (encList encUnary (ms x)).length) + 1)) + 1))) + 16 := by
  let S := (encList encUnary (shape x).inputSorts).length +
    (encList encWordBMRShapeGate (shape x).gates).length
  let G := 2 * (((encList encUnary (ks x)).length + 1) *
    (2 * (2 + (encList encUnary (ms x)).length) + 1)) + 1
  have hlen1 := length_le_length_encList encUnary (shape x).inputSorts
  have hlen2 : consumed.length ≤ (shape x).gates.length := hpre.length_le
  have hlen3 := length_le_length_encList encWordBMRShapeGate (shape x).gates
  have hls := length_encList_unary_le (n := S) (b := S) (by dsimp only [S]; omega) h3
  have hlt := length_encList_sublist (encList (encList encUnary)) h4.sublist
  have hc := Nat.mul_le_mul_right G hpre.length_le
  simp only [length_encProd, encUnary_apply, List.length_replicate]
  dsimp only [S, G] at hls h5 hc ⊢
  omega

private theorem evalShapeState_polyBound {γ : Type} {encIn : γ ↪ List Bool}
    {ms ks : γ → List ℕ} {shape : γ → WordBMRShape}
    {tables : γ → List (List (List ℕ))} {inputLabels : γ → List (List ℕ)}
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hks : ComputableInPolyTime ks encIn (encList encUnary))
    (hshape : ComputableInPolyTime shape encIn encWordBMRShape)
    (htbls : ComputableInPolyTime tables encIn (encList (encList (encList encUnary))))
    (hA : ComputableInPolyTime inputLabels encIn (encList (encList encUnary))) :
    let S (x : γ) := (encList encUnary (shape x).inputSorts).length +
      (encList encWordBMRShapeGate (shape x).gates).length
    let K (x : γ) := (encList encUnary (ks x)).length + 1
    let M (x : γ) := 2 + (encList encUnary (ms x)).length
    let G (x : γ) := 2 * (K x * (2 * M x + 1)) + 1
    PolyBounded (fun x => (encIn x).length) (fun x =>
      8 * ((shape x).gates.length + S x * (2 * S x + 1) +
        (encList (encList (encList encUnary)) (tables x)).length +
        ((encList (encList encUnary) (inputLabels x)).length +
          (shape x).gates.length * G x)) + 16) := by
  intro S K M G
  have hinS : ComputableInPolyTime (fun x => (shape x).inputSorts) encIn (encList encUnary) :=
    by polytime
  have hgt : ComputableInPolyTime (fun x => (shape x).gates) encIn (encList encWordBMRShapeGate) :=
    by polytime
  have hS := hinS.polyBounded_length.add hgt.polyBounded_length
  have hG : PolyBounded (fun x => (encIn x).length) G :=
    ((PolyBounded.const 2).mul ((hks.polyBounded_length.add (PolyBounded.const 1)).mul
      (((PolyBounded.const 2).mul ((PolyBounded.const 2).add hms.polyBounded_length)).add
        (PolyBounded.const 1)))).add (PolyBounded.const 1)
  exact ((PolyBounded.const 8).mul ((((hgt.polyBounded_length.mono fun x =>
    length_le_length_encList _ _).add (hS.mul (((PolyBounded.const 2).mul hS).add
      (PolyBounded.const 1)))).add htbls.polyBounded_length).add
    (hA.polyBounded_length.add ((hgt.polyBounded_length.mono fun x =>
      length_le_length_encList _ _).mul hG)))).add (PolyBounded.const 16)

private theorem evalShapeState_foldl_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {hash : List Bool → List Bool → List Bool}
    (hhash : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
      (encProd encBits encBits) encBits)
    {k : γ → ℕ} {ms ks : γ → List ℕ} {shape : γ → WordBMRShape}
    {tables : γ → List (List (List ℕ))} {inputLabels : γ → List (List ℕ)}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hks : ComputableInPolyTime ks encIn (encList encUnary))
    (hshape : ComputableInPolyTime shape encIn encWordBMRShape)
    (htbls : ComputableInPolyTime tables encIn (encList (encList (encList encUnary))))
    (hA : ComputableInPolyTime inputLabels encIn (encList (encList encUnary))) :
    ComputableInPolyTime
      (fun x => (shape x).gates.foldl (evalShapeStep hash (k x) (ms x) (ks x))
        (0, (shape x).inputSorts, tables x, inputLabels x))
      encIn (encProd encUnary (encProd (encList encUnary)
        (encProd (encList (encList (encList encUnary))) (encList (encList encUnary))))) := by
  let S (x : γ) := (encList encUnary (shape x).inputSorts).length +
    (encList encWordBMRShapeGate (shape x).gates).length
  let K (x : γ) := (encList encUnary (ks x)).length + 1
  let M (x : γ) := 2 + (encList encUnary (ms x)).length
  let G (x : γ) := 2 * (K x * (2 * M x + 1)) + 1
  let inv (x : γ) (consumed : List WordBMRShapeGate)
      (st : ℕ × List ℕ × List (List (List ℕ)) × List (List ℕ)) : Prop :=
    st.1 ≤ consumed.length ∧ st.2.1.length ≤ (shape x).inputSorts.length + consumed.length ∧
      (∀ s ∈ st.2.1, s ≤ S x) ∧ st.2.2.1 <:+ tables x ∧
      (encList (encList encUnary) st.2.2.2).length ≤
        (encList (encList encUnary) (inputLabels x)).length + consumed.length * G x
  have hinS : ComputableInPolyTime (fun x => (shape x).inputSorts) encIn (encList encUnary) :=
    by polytime
  have hgt : ComputableInPolyTime (fun x => (shape x).gates) encIn (encList encWordBMRShapeGate) :=
    by polytime
  have hstep : ComputableInPolyTime
      (fun p : ((ℕ × List ℕ × List ℕ) ×
          (ℕ × List ℕ × List (List (List ℕ)) × List (List ℕ))) × WordBMRShapeGate =>
        evalShapeStep hash p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2)
      (encProd (encProd (encProd encUnary (encProd (encList encUnary) (encList encUnary)))
        (encProd encUnary (encProd (encList encUnary)
          (encProd (encList (encList (encList encUnary))) (encList (encList encUnary))))))
        encWordBMRShapeGate)
      (encProd encUnary (encProd (encList encUnary)
        (encProd (encList (encList (encList encUnary))) (encList (encList encUnary))))) :=
    evalShapeStep_polyTime hhash (by polytime) (by polytime) (by polytime) (by polytime)
      (by polytime)
  refine (ComputableInPolyTime.foldlWith_spec
    (step := fun (par : ℕ × List ℕ × List ℕ) st g =>
      evalShapeStep hash par.1 par.2.1 par.2.2 st g)
    (hk.prod (hms.prod hks)) hgt
    (ComputableInPolyTime.const 0 |>.prod (hinS.prod (htbls.prod hA))) hstep inv ?_ ?_
    (evalShapeState_polyBound hms hks hshape htbls hA) ?_).1
  · intro x
    refine ⟨Nat.zero_le _, Nat.le_add_right _ _, fun s hs => ?_, List.suffix_refl _, by simp⟩
    have := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
      (shape x).inputSorts s hs
    simp only [encUnary_apply, List.length_replicate] at this; dsimp only [S]; omega
  · intro x consumed st g hpre ⟨h1, h2, h3, h4, h5⟩
    have hg := SizedListEncoding.length_elem_le (encA := encWordBMRShapeGate)
      (encL := encList encWordBMRShapeGate) (shape x).gates g (hpre.subset (by simp))
    exact evalShapeState_preserve hash (k x) (ms x) (ks x) (shape x).inputSorts (inputLabels x)
      (tables x) (shape x).gates consumed st g (S x) (K x) (M x) (G x) le_rfl le_rfl le_rfl
      hpre (by dsimp only [S]; omega) h1 h2 h3 h4 h5
  · exact fun x consumed st hpre ⟨h1, h2, h3, h4, h5⟩ =>
      evalShapeState_size_le ks ms shape tables inputLabels x consumed st hpre h1 h2 h3 h4 h5

@[local fun_prop]
private theorem evalShapeState_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {hash : List Bool → List Bool → List Bool}
    (hhash : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
      (encProd encBits encBits) encBits)
    {k : γ → ℕ} {ms ks : γ → List ℕ} {shape : γ → WordBMRShape}
    {tables : γ → List (List (List ℕ))} {inputLabels : γ → List (List ℕ)}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hks : ComputableInPolyTime ks encIn (encList encUnary))
    (hshape : ComputableInPolyTime shape encIn encWordBMRShape)
    (htbls : ComputableInPolyTime tables encIn (encList (encList (encList encUnary))))
    (hA : ComputableInPolyTime inputLabels encIn (encList (encList encUnary))) :
    ComputableInPolyTime
      (fun x => evalShapeState hash (k x) (ms x) (ks x) (shape x) (tables x) (inputLabels x))
      encIn (encProd (encList encUnary) (encList (encList encUnary))) := by
  have heq :
      (fun x =>
        evalShapeState hash (k x) (ms x) (ks x) (shape x) (tables x) (inputLabels x)) =
      fun x =>
        let fin := (shape x).gates.foldl (evalShapeStep hash (k x) (ms x) (ks x))
          (0, (shape x).inputSorts, tables x, inputLabels x)
        ((shape x).outputs.map fun r => fin.2.1.getD r 0,
          (shape x).outputs.map fun r => fin.2.2.2.getD r []) := rfl
  rw [heq]
  have hfin := evalShapeState_foldl_polyTime hhash hk hms hks hshape htbls hA
  have houts : ComputableInPolyTime (fun x => (shape x).outputs) encIn (encList encUnary) :=
    by polytime
  have hfin' := hfin.comp (ComputableInPolyTime.fst encIn encUnary)
  exact (ComputableInPolyTime.mapWithInput houts
    (ComputableInPolyTime.listGetDWithInput hfin'.snd'.fst'
      (ComputableInPolyTime.snd _ _) 0)).prod
    (ComputableInPolyTime.mapWithInput houts
    (ComputableInPolyTime.listGetDWithInput hfin'.snd'.snd'.snd'
      (ComputableInPolyTime.snd _ _) []))

@[local fun_prop]
private theorem evalGarbledWord_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {hash : List Bool → List Bool → List Bool}
    (hhash : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
      (encProd encBits encBits) encBits)
    {k : γ → ℕ} {ms ks : γ → List ℕ} {shape : γ → WordBMRShape} {v : γ → BMRView}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hks : ComputableInPolyTime ks encIn (encList encUnary))
    (hshape : ComputableInPolyTime shape encIn encWordBMRShape)
    (hv : ComputableInPolyTime v encIn encBMRView) :
    ComputableInPolyTime (fun x => evalGarbledWord hash (k x) (ms x) (ks x) (shape x) (v x))
      encIn (encList encUnary) := by
  polytime [evalGarbledWord]

@[local fun_prop]
private theorem isPPTOn_sampleRes {γ : Type} {encIn : γ ↪ List Bool} {k m : γ → ℕ}
    (hk : ComputableInPolyTime k encIn encUnary) (hm : ComputableInPolyTime m encIn encUnary) :
    IsPPTOn encIn encUnary (fun x => sampleRes (k x) (m x)) := by
  have hs := isPPTOn_sampleModNat (ComputableInPolyTime.unary_add' hk hm)
    (ComputableInPolyTime.unary_to_binary.comp hm)
  have hmap := hs.map_with (f := fun x r => min (m x) r)
    (ComputableInPolyTime.binary_min_unary'
      (hm.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _))
  exact hmap.congr fun x => by simp [sampleRes, Nat.min_comm]

@[local fun_prop]
private theorem isPPTOn_sampleLabelWord {γ : Type} {encIn : γ ↪ List Bool} {k m len : γ → ℕ}
    (hk : ComputableInPolyTime k encIn encUnary) (hm : ComputableInPolyTime m encIn encUnary)
    (hlen : ComputableInPolyTime len encIn encUnary) :
    IsPPTOn encIn (encList encUnary) (fun x => sampleLabelWord (k x) (m x) (len x)) := by
  have hrep : IsPPTOn encIn (encList encUnary)
      (fun x => OracleComp.replicate (len x) (sampleRes (k x) (m x))) :=
    (isPPTOn_sampleRes hk hm).replicate hlen
  have hcol : IsPPTOn (encProd encIn (encList encUnary)) encUnary
      (fun p => sampleRes (k p.1) (m p.1)) :=
    isPPTOn_sampleRes (hk.comp (ComputableInPolyTime.fst _ _))
      (hm.comp (ComputableInPolyTime.fst _ _))
  exact (hrep.bind_with (second := fun a ks => (fun col => ks ++ [col]) <$> sampleRes (k a) (m a))
    (hcol.map_with (ComputableInPolyTime.listAppend (enc := encUnary) |>.comp
      ((ComputableInPolyTime.fst _ _).snd'.prod
        (ComputableInPolyTime.cons (enc := encUnary) |>.comp
          ((ComputableInPolyTime.snd _ _).prod (ComputableInPolyTime.const []))))))).congr
    fun x => by simp [sampleLabelWord, bind_pure_comp]

@[local fun_prop]
private theorem isPPTOn_sampleInputLabels {γ : Type} {encIn : γ ↪ List Bool}
    {k : γ → ℕ} {ms ks sorts : γ → List ℕ}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hks : ComputableInPolyTime ks encIn (encList encUnary))
    (hsorts : ComputableInPolyTime sorts encIn (encList encUnary)) :
    IsPPTOn encIn (encList (encList encUnary))
      (fun x => sampleInputLabels (k x) (ms x) (ks x) (sorts x)) :=
  (isPPTOn_sampleLabelWord (hk.comp (ComputableInPolyTime.fst _ _))
    (sortModAt_polyTime (hms.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _))
    (sortKeyLenAt_polyTime (hks.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _))).mapMWith hsorts

@[local fun_prop]
private theorem isPPTOn_sampleOffsets {γ : Type} {encIn : γ ↪ List Bool}
    {k : γ → ℕ} {ms ks : γ → List ℕ}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hks : ComputableInPolyTime ks encIn (encList encUnary)) :
    IsPPTOn encIn (encList (encList encUnary)) (fun x => sampleOffsets (k x) (ms x) (ks x)) :=
  ((isPPTOn_sampleRes (hk.comp (ComputableInPolyTime.fst _ _))
    (sortModAt_polyTime (hms.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _))).replicate
    (sortKeyLenAt_polyTime (hks.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _))).mapMWith (ComputableInPolyTime.range.comp (by polytime))

@[local fun_prop]
private theorem isPPTOn_sampleSimTables {γ : Type} {encIn : γ ↪ List Bool}
    {k : γ → ℕ} {ms ks : γ → List ℕ} {pairs : γ → List (ℕ × ℕ)}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hks : ComputableInPolyTime ks encIn (encList encUnary))
    (hpairs : ComputableInPolyTime pairs encIn (encList (encProd encUnary encUnary))) :
    IsPPTOn encIn (encList (encList (encList encUnary)))
      (fun x => sampleSimTables (k x) (ms x) (ks x) (pairs x)) :=
  ((isPPTOn_sampleLabelWord (hk.comp (ComputableInPolyTime.fst _ _))
    (sortModAt_polyTime (hms.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _).snd')
    (sortKeyLenAt_polyTime (hks.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _).snd')).replicate
    (ComputableInPolyTime.unary_sub'
      (sortModAt_polyTime (hms.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _).fst')
      (ComputableInPolyTime.const 1))).mapMWith hpairs

/-- **The word simulator `simulateWord` is uniform strict PPT** on `(1^k, outVals, shape)`. -/
theorem isPPTOn_simulateWord {moduli keyLens : ℕ → List ℕ}
    {hash : List Bool → List Bool → List Bool}
    (hmod : ComputableInPolyTime moduli encUnary (encList encUnary))
    (hkl : ComputableInPolyTime keyLens encUnary (encList encUnary))
    (hhash : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
      (encProd encBits encBits) encBits) :
    IsPPTOn encBMRSimInput encBMRView (simulateWord hash moduli keyLens) := by
  have hk : ComputableInPolyTime (fun x : ℕ × List ℕ × WordBMRShape => x.1) encBMRSimInput
      encUnary := by polytime
  have hms := hmod.comp hk
  have hks := hkl.comp hk
  have hA : IsPPTOn encBMRSimInput (encList (encList encUnary))
      (fun x => sampleInputLabels x.1 (moduli x.1) (keyLens x.1) x.2.2.inputSorts) :=
    isPPTOn_sampleInputLabels hk hms hks
      (by polytime : ComputableInPolyTime (fun x : ℕ × List ℕ × WordBMRShape => x.2.2.inputSorts)
        encBMRSimInput (encList encUnary))
  have hR : IsPPTOn (encProd encBMRSimInput (encList (encList encUnary)))
      (encList (encList (encList encUnary)))
      (fun p => sampleSimTables p.1.1 (moduli p.1.1) (keyLens p.1.1)
        (projSortPairs p.1.2.2.inputSorts p.1.2.2.gates)) :=
    isPPTOn_sampleSimTables (hk.comp (ComputableInPolyTime.fst _ _))
      (hms.comp (ComputableInPolyTime.fst _ _)) (hks.comp (ComputableInPolyTime.fst _ _))
      (projSortPairs_polyTime (by polytime) (by polytime))
  have hout : ComputableInPolyTime (fun q : ((ℕ × List ℕ × WordBMRShape) × List (List ℕ)) ×
      List (List (List ℕ)) =>
      let x := q.1.1; let A := q.1.2; let R := q.2
      let out := evalShapeState hash x.1 (moduli x.1) (keyLens x.1) x.2.2 R A
      (⟨R, A, decodeWord (moduli x.1) (keyLens x.1) out.1 out.2 x.2.1⟩ : BMRView))
      (encProd (encProd encBMRSimInput (encList (encList encUnary)))
        (encList (encList (encList encUnary)))) encBMRView := by
    polytime
  exact (hA.bind_with
    (second := fun x A => (fun R =>
      let out := evalShapeState hash x.1 (moduli x.1) (keyLens x.1) x.2.2 R A
      (⟨R, A, decodeWord (moduli x.1) (keyLens x.1) out.1 out.2 x.2.1⟩ : BMRView)) <$>
        sampleSimTables x.1 (moduli x.1) (keyLens x.1)
          (projSortPairs x.2.2.inputSorts x.2.2.gates))
    (hR.map_with (f := fun p R =>
      let out := evalShapeState hash p.1.1 (moduli p.1.1) (keyLens p.1.1) p.1.2.2 R p.2
      (⟨R, p.2, decodeWord (moduli p.1.1) (keyLens p.1.1) out.1 out.2 p.1.2.1⟩ : BMRView))
      hout)).congr
    fun x => by
      rcases x with ⟨k, outVals, shape⟩
      simp [simulateWord, bind_pure_comp]

end WordGarblingPolyTime

/-! ### Bridge to typed `BMR16` and statistical closeness -/

section TypedBridge

/-- Tweak schedule mapping gate index `idx` to its `k`-bit binary word. -/
@[expose] def bmrTweak (k : ℕ) (idx : ℕ) : BitString k :=
  BitString.ofList k (BitString.lowBits k idx)

@[simp] theorem list_ofFn_bmrTweak (k idx : ℕ) :
    List.ofFn (bmrTweak k idx) = BitString.lowBits k idx :=
  BitString.ofFn_ofList (BitString.length_lowBits k idx)

theorem bmrTweak_injOn {k n : ℕ} (hn : n ≤ 2 ^ k) : Set.InjOn (bmrTweak k) (Set.Iio n) :=
  fun _ ha _ hb h =>
    BitString.lowBits_injective_of_lt (lt_of_lt_of_le ha hn) (lt_of_lt_of_le hb hn)
      (by simpa only [list_ofFn_bmrTweak] using congrArg List.ofFn h)

/-- Recursive admissibility check along a gate list starting at sort context `sorts`. -/
@[expose] def gatesOk (ms : List ℕ) (sorts : List ℕ) : List WordBMRGate → Bool
  | [] => true
  | g :: gs => admissibleGate ms sorts g && gatesOk ms (stepGateSorts sorts g) gs

private theorem foldl_admissibleGateStep_false (ms sorts : List ℕ) (gates : List WordBMRGate) :
    (gates.foldl (admissibleGateStep ms) (false, sorts)).1 = false := by
  induction gates generalizing sorts with
  | nil => rfl
  | cons g gs ih =>
    simpa only [List.foldl_cons, admissibleGateStep, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte] using ih sorts

theorem foldl_admissibleGateStep_true_iff (ms sorts : List ℕ) (gates : List WordBMRGate) :
    (gates.foldl (admissibleGateStep ms) (true, sorts)).1 = true ↔
      gatesOk ms sorts gates = true := by
  induction gates generalizing sorts with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons, admissibleGateStep, Bool.true_and, gatesOk, Bool.and_eq_true]
    cases h : admissibleGate ms sorts g
    · simp [foldl_admissibleGateStep_false]
    · simpa only [↓reduceIte, true_and] using ih (stepGateSorts sorts g)

theorem foldl_admissibleGateStep_snd (ms sorts : List ℕ) (gates : List WordBMRGate)
    (h : gatesOk ms sorts gates = true) :
    (gates.foldl (admissibleGateStep ms) (true, sorts)).2 = gates.foldl stepGateSorts sorts := by
  induction gates generalizing sorts with
  | nil => rfl
  | cons g gs ih =>
    simp only [gatesOk, Bool.and_eq_true] at h
    simp only [List.foldl_cons, admissibleGateStep, h.1, Bool.true_and, ↓reduceIte]
    exact ih (stepGateSorts sorts g) h.2

theorem admissibleGates_spec (ms inputSorts : List ℕ) (gates : List WordBMRGate) :
    (admissibleGates ms inputSorts gates).1 = true ↔
      (∀ s ∈ inputSorts, s < ms.length) ∧ gatesOk ms inputSorts gates = true := by
  dsimp only [admissibleGates]
  cases h : inputSorts.all (fun s => decide (s < ms.length))
  · simp only [foldl_admissibleGateStep_false, Bool.false_eq_true, false_iff, not_and]
    intro hs
    have : inputSorts.all (fun s => decide (s < ms.length)) = true :=
      List.all_eq_true.mpr fun s hs' => decide_eq_true (hs s hs')
    rw [h] at this; contradiction
  · simp only [List.all_eq_true, decide_eq_true_eq] at h
    rw [foldl_admissibleGateStep_true_iff]
    exact ⟨fun hg => ⟨h, hg⟩, fun ⟨_, hg⟩ => hg⟩

theorem admissibleGates_snd {ms inputSorts : List ℕ} {gates : List WordBMRGate}
    (h : (admissibleGates ms inputSorts gates).1 = true) :
    (admissibleGates ms inputSorts gates).2 = gates.foldl stepGateSorts inputSorts := by
  have ⟨hs, hg⟩ := (admissibleGates_spec ms inputSorts gates).mp h
  have hall : inputSorts.all (fun s => decide (s < ms.length)) = true :=
    List.all_eq_true.mpr fun s hs' => decide_eq_true (hs s hs')
  dsimp only [admissibleGates]
  rw [hall]
  exact foldl_admissibleGateStep_snd ms inputSorts gates hg

theorem admissibleGate_kind0 {ms sorts : List ℕ} {g : WordBMRGate} (h0 : g.kind = 0)
    (hg : admissibleGate ms sorts g = true) :
    g.targetSort < ms.length ∧
      ∀ r ∈ g.args, r < sorts.length ∧ sorts.getD r 0 = g.targetSort := by
  simpa only [admissibleGate, h0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] using hg

theorem admissibleGate_kind1 {ms sorts : List ℕ} {g : WordBMRGate} (h0 : g.kind ≠ 0)
    (h1 : g.kind = 1) (hg : admissibleGate ms sorts g = true) :
    g.arg < sorts.length ∧ g.coeff < sortModAt ms (sorts.getD g.arg 0) := by
  simp only [admissibleGate, h0, ↓reduceIte] at hg
  simpa only [h1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] using hg

theorem admissibleGate_kind2 {ms sorts : List ℕ} {g : WordBMRGate} (h0 : g.kind ≠ 0)
    (h1 : g.kind ≠ 1) (hg : admissibleGate ms sorts g = true) :
    g.kind = 2 ∧ g.arg < sorts.length ∧ g.targetSort < ms.length ∧
      g.projTable.length = sortModAt ms (sorts.getD g.arg 0) ∧
      ∀ v ∈ g.projTable, v < sortModAt ms g.targetSort := by
  simp only [admissibleGate, h0, h1, ↓reduceIte] at hg
  split_ifs at hg with h2
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hg
  exact ⟨h2, hg.1.1.1, hg.1.1.2, hg.1.2, hg.2⟩

theorem admissibleGate_gateOutSort_lt {ms sorts : List ℕ} {g : WordBMRGate}
    (hs : ∀ s ∈ sorts, s < ms.length) (hg : admissibleGate ms sorts g = true) :
    gateOutSort sorts g < ms.length := by
  by_cases h0 : g.kind = 0
  · have hne : g.kind ≠ 1 := by omega
    simp only [gateOutSort, hne, ↓reduceIte]
    exact (admissibleGate_kind0 h0 hg).1
  · by_cases h1 : g.kind = 1
    · simp only [gateOutSort, h1, ↓reduceIte]
      exact hs _ (list_getD_mem sorts (admissibleGate_kind1 h0 h1 hg).1 0)
    · simp only [gateOutSort, h1, ↓reduceIte]
      exact (admissibleGate_kind2 h0 h1 hg).2.2.1

theorem foldl_stepGateSorts_lt {ms sorts : List ℕ} {gates : List WordBMRGate}
    (hs : ∀ s ∈ sorts, s < ms.length) (hg : gatesOk ms sorts gates = true) :
    ∀ s ∈ gates.foldl stepGateSorts sorts, s < ms.length := by
  induction gates generalizing sorts with
  | nil => exact hs
  | cons g gs ih =>
    simp only [gatesOk, Bool.and_eq_true] at hg
    refine ih (fun s hs' => ?_) hg.2
    simp only [stepGateSorts, List.mem_cons] at hs'
    rcases hs' with rfl | hs'
    · exact admissibleGate_gateOutSort_lt hs hg.1
    · exact hs s hs'

/-- Convert a list of bounded sort indices into typed `Fin ms.length` indices. -/
@[expose] def toTypedSorts (ms : List ℕ) :
    (sorts : List ℕ) → (∀ s ∈ sorts, s < ms.length) → List (Fin ms.length)
  | [], _ => []
  | s :: ss, hs => ⟨s, hs s (by simp)⟩ :: toTypedSorts ms ss fun t ht => hs t (by simp [ht])

theorem outSorts_lt {ms sorts : List ℕ} {gates : List WordBMRGate} {outs : List ℕ}
    (hs : ∀ s ∈ sorts, s < ms.length) (hg : gatesOk ms sorts gates = true)
    (ho : ∀ r ∈ outs, r < (gates.foldl stepGateSorts sorts).length) :
    ∀ s ∈ outs.map fun r => (gates.foldl stepGateSorts sorts).getD r 0, s < ms.length := by
  intro s hs'
  rw [List.mem_map] at hs'
  obtain ⟨r, hr, rfl⟩ := hs'
  exact foldl_stepGateSorts_lt hs hg _ (list_getD_mem _ (ho r hr) 0)

/-- Transport a `Ref` across an index equality. -/
@[expose] def castRef {ms : List ℕ} {Γ : List (Fin ms.length)} {i j : Fin ms.length}
    (h : i = j) (r : Ref Γ i) : Ref Γ j :=
  match h with
  | rfl => r

/-- Construct a typed wire reference from a bounded index `r < sorts.length`. -/
@[expose] def toTypedRefRaw (ms : List ℕ) :
    (sorts : List ℕ) → (hs : ∀ s ∈ sorts, s < ms.length) → (r : ℕ) → (hr : r < sorts.length) →
      Ref (toTypedSorts ms sorts hs) ⟨sorts.getD r 0, hs _ (list_getD_mem sorts hr 0)⟩
  | _ :: _, _, 0, _ => .here
  | _ :: ss, hs, r + 1, hr =>
    .there (toTypedRefRaw ms ss (fun t ht => hs t (by simp [ht])) r (Nat.lt_of_succ_lt_succ hr))

/-- Construct a typed wire reference targeting sort `i` using `sorts.getD r 0 = i.val`. -/
@[expose] def toTypedRef (ms : List ℕ) (sorts : List ℕ) (hs : ∀ s ∈ sorts, s < ms.length)
    (r : ℕ) (hr : r < sorts.length) (i : Fin ms.length) (hi : sorts.getD r 0 = i.val) :
    Ref (toTypedSorts ms sorts hs) i :=
  castRef (Fin.ext hi) (toTypedRefRaw ms sorts hs r hr)

/-- Construct output wire references for `outs` in context `sorts`. -/
@[expose] def toTypedOutRefs (ms sorts : List ℕ) (hs : ∀ s ∈ sorts, s < ms.length) :
    (outs : List ℕ) → (ho : ∀ r ∈ outs, r < sorts.length) →
      Env (Ref (toTypedSorts ms sorts hs))
        (toTypedSorts ms (outs.map fun r => sorts.getD r 0)
          (fun s hs' => by
            rw [List.mem_map] at hs'; obtain ⟨r, hr, rfl⟩ := hs'
            exact hs _ (list_getD_mem sorts (ho r hr) 0)))
  | [], _ => ()
  | r :: rs, ho =>
    (toTypedRefRaw ms sorts hs r (ho r (by simp)),
      toTypedOutRefs ms sorts hs rs fun t ht => ho t (by simp [ht]))

/-- Typed projection function backed by an explicit truth table `tbl`. -/
@[expose] def toTypedProj (ms : List ℕ) (i j : Fin ms.length) (tbl : List ℕ) :
    Projection (sortModuli ms) i j :=
  fun x => (tbl.getD x.val 0 : ZMod (sortModuli ms j))

/-- Construct an addition gate when the step output sort equals the gate target sort. -/
@[expose] def mkAddCircuit {ms : List ℕ} {Γ Θ : List (Fin ms.length)} {i j : Fin ms.length}
    (h : i = j) (args : List (Ref Γ j))
    (next : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) (i :: Γ) Θ) :
    MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) Γ Θ :=
  match h with
  | rfl => .add args next

/-- Construct a scalar multiplication gate when the step output sort matches the source sort. -/
@[expose] def mkMulCircuit {ms : List ℕ} {Γ Θ : List (Fin ms.length)} {i j : Fin ms.length}
    (h : i = j) (c : ZMod (sortModuli ms j)) (arg : Ref Γ j)
    (next : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) (i :: Γ) Θ) :
    MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) Γ Θ :=
  match h with
  | rfl => .mul c arg next

/-- Construct a projection gate when the step output sort matches the projection target sort. -/
@[expose] def mkProjCircuit {ms : List ℕ} {Γ Θ : List (Fin ms.length)} {i i' j : Fin ms.length}
    (h : i = i') (arg : Ref Γ j) (φ : Projection (sortModuli ms) j i')
    (next : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) (i :: Γ) Θ) :
    MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) Γ Θ :=
  match h with
  | rfl => .proj arg φ next

/-- Build typed wire references for `add` arguments targeting sort `j`. -/
@[expose] def toTypedArgs (ms sorts : List ℕ) (hs : ∀ s ∈ sorts, s < ms.length)
    (j : Fin ms.length) :
    (args : List ℕ) → (∀ r ∈ args, r < sorts.length ∧ sorts.getD r 0 = j.val) →
      List (Ref (toTypedSorts ms sorts hs) j)
  | [], _ => []
  | r :: rs, h =>
    toTypedRef ms sorts hs r (h r (by simp)).1 j (h r (by simp)).2 ::
      toTypedArgs ms sorts hs j rs fun t ht => h t (by simp [ht])

/-- Convert an admissible suffix `gates` and output wires `outs` into a typed
`MixedModulusCircuit`. -/
@[expose] def toTypedCircuitFrom (ms sorts : List ℕ) (hs : ∀ s ∈ sorts, s < ms.length) :
    (gates : List WordBMRGate) → (hg : gatesOk ms sorts gates = true) → (outs : List ℕ) →
    (ho : ∀ r ∈ outs, r < (gates.foldl stepGateSorts sorts).length) →
      MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms))
        (toTypedSorts ms sorts hs)
        (toTypedSorts ms (outs.map fun r => (gates.foldl stepGateSorts sorts).getD r 0)
          (outSorts_lt hs hg ho))
  | [], _, outs, ho => .output (toTypedOutRefs ms sorts hs outs ho)
  | g :: gs, hg, outs, ho =>
    let hga : admissibleGate ms sorts g = true := by
      simp only [gatesOk, Bool.and_eq_true] at hg; exact hg.1
    let hgs : gatesOk ms (stepGateSorts sorts g) gs = true := by
      simp only [gatesOk, Bool.and_eq_true] at hg; exact hg.2
    let hs' : ∀ s ∈ stepGateSorts sorts g, s < ms.length := fun s hs' =>
      (List.mem_cons.mp hs').elim (fun heq => heq ▸ admissibleGate_gateOutSort_lt hs hga)
        (hs s)
    let next := toTypedCircuitFrom ms (stepGateSorts sorts g) hs' gs hgs outs ho
    let outIdx : Fin ms.length := ⟨gateOutSort sorts g, admissibleGate_gateOutSort_lt hs hga⟩
    if h0 : g.kind = 0 then
      let hadm := admissibleGate_kind0 h0 hga
      let j : Fin ms.length := ⟨g.targetSort, hadm.1⟩
      have heq : outIdx = j :=
        Fin.ext (by dsimp only [outIdx, j, gateOutSort]; simp [show g.kind ≠ 1 by omega])
      mkAddCircuit heq (toTypedArgs ms sorts hs j g.args hadm.2) next
    else if h1 : g.kind = 1 then
      let hadm := admissibleGate_kind1 h0 h1 hga
      let j : Fin ms.length := ⟨sorts.getD g.arg 0, hs _ (list_getD_mem sorts hadm.1 0)⟩
      have heq : outIdx = j :=
        Fin.ext (by dsimp only [outIdx, j, gateOutSort]; simp [h1])
      mkMulCircuit heq (g.coeff : ZMod (sortModuli ms j))
        (toTypedRefRaw ms sorts hs g.arg hadm.1) next
    else
      let hadm := admissibleGate_kind2 h0 h1 hga
      let j : Fin ms.length := ⟨sorts.getD g.arg 0, hs _ (list_getD_mem sorts hadm.2.1 0)⟩
      let i' : Fin ms.length := ⟨g.targetSort, hadm.2.2.1⟩
      have heq : outIdx = i' :=
        Fin.ext (by dsimp only [outIdx, i', gateOutSort]; simp [h1])
      mkProjCircuit heq (toTypedRefRaw ms sorts hs g.arg hadm.2.1)
        (toTypedProj ms j i' g.projTable) next

private theorem size_mkAddCircuit {ms : List ℕ} {Γ Θ : List (Fin ms.length)}
    {i j : Fin ms.length} (h : i = j) (args : List (Ref Γ j))
    (next : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) (i :: Γ) Θ) :
    (mkAddCircuit h args next).size = next.size + 1 := by
  cases h; rfl

private theorem size_mkMulCircuit {ms : List ℕ} {Γ Θ : List (Fin ms.length)}
    {i j : Fin ms.length} (h : i = j) (c : ZMod (sortModuli ms j)) (arg : Ref Γ j)
    (next : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) (i :: Γ) Θ) :
    (mkMulCircuit h c arg next).size = next.size + 1 := by
  cases h; rfl

private theorem size_mkProjCircuit {ms : List ℕ} {Γ Θ : List (Fin ms.length)}
    {i i' j : Fin ms.length} (h : i = i') (arg : Ref Γ j) (φ : Projection (sortModuli ms) j i')
    (next : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) (i :: Γ) Θ) :
    (mkProjCircuit h arg φ next).size = next.size + 1 := by
  cases h; rfl

theorem size_toTypedCircuitFrom {ms sorts : List ℕ} {hs : ∀ s ∈ sorts, s < ms.length}
    {gates : List WordBMRGate} {hg : gatesOk ms sorts gates = true} {outs : List ℕ}
    {ho : ∀ r ∈ outs, r < (gates.foldl stepGateSorts sorts).length} :
    (toTypedCircuitFrom ms sorts hs gates hg outs ho).size = gates.length := by
  induction gates generalizing sorts with
  | nil => rfl
  | cons g gs ih =>
    dsimp only [toTypedCircuitFrom, List.length_cons]
    split_ifs
    · exact (size_mkAddCircuit _ _ _).trans (congrArg (· + 1) ih)
    · exact (size_mkMulCircuit _ _ _ _).trans (congrArg (· + 1) ih)
    · exact (size_mkProjCircuit _ _ _ _).trans (congrArg (· + 1) ih)

/-- Convert residue environment to a list of natural numbers `< sortModAt`. -/
@[expose] def residueEnvToWord {ms : List ℕ} :
    {Γ : List (Fin ms.length)} → Env (Residue (sortModuli ms)) Γ → List ℕ
  | [], () => []
  | _ :: _, (x, rest) => x.val :: residueEnvToWord rest

/-- Convert input residue list into a typed `Env (Residue (sortModuli ms))`. -/
@[expose] def wordToResidueEnv (ms : List ℕ) :
    (sorts : List ℕ) → (hs : ∀ s ∈ sorts, s < ms.length) → List ℕ →
      Env (Residue (sortModuli ms)) (toTypedSorts ms sorts hs)
  | [], _, _ => ()
  | s :: ss, hs, xs =>
    ((xs.headD 0 : ZMod (sortModuli ms ⟨s, hs s (by simp)⟩)),
      wordToResidueEnv ms ss (fun t ht => hs t (by simp [ht])) xs.tail)

/-- Convert label environment to a list of label words. -/
@[expose] def labelEnvToWord {ms ks : List ℕ} :
    {Γ : List (Fin ms.length)} → Env (Label (sortModuli ms) (sortKeyLens ks)) Γ → List (List ℕ)
  | [], () => []
  | i :: _, (W, rest) => labelToWord i W :: labelEnvToWord rest

/-- Convert a list of label words into a typed `Env (Label (sortModuli ms) (sortKeyLens ks))`. -/
@[expose] def wordToLabelEnv (ms ks : List ℕ) :
    (sorts : List ℕ) → (hs : ∀ s ∈ sorts, s < ms.length) → List (List ℕ) →
      Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts hs)
  | [], _, _ => ()
  | s :: ss, hs, ws =>
    (wordToLabel ms ks ⟨s, hs s (by simp)⟩ (ws.headD []),
      wordToLabelEnv ms ks ss (fun t ht => hs t (by simp [ht])) ws.tail)

/-- Convert typed offsets `δ` into word list representation. -/
@[expose] def offsetsToWord (ms ks : List ℕ)
    (δ : ∀ i : Fin ms.length, Fin (sortKeyLens ks i) → ZMod (sortModuli ms i)) :
    List (List ℕ) :=
  (List.range ms.length).map fun i =>
    (List.range (sortKeyLenAt ks i)).map fun r =>
      if h : i < ms.length ∧ r < sortKeyLenAt ks i then (δ ⟨i, h.1⟩ ⟨r, h.2⟩).val else 0

/-- Convert a list of offset words into typed `δ`. -/
@[expose] def wordToOffsets (ms ks : List ℕ) (δs : List (List ℕ)) :
    ∀ i : Fin ms.length, Fin (sortKeyLens ks i) → ZMod (sortModuli ms i) :=
  fun i r => ((δs.getD i.val []).getD r.val 0 : ZMod (sortModuli ms i))

theorem nzMod_cast_ne_zero {m r : ℕ} (hm : 2 ≤ m) (hr : r < m - 1) :
    ((r + 1 : ℕ) : ZMod m) ≠ 0 := by
  have : NeZero m := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
  omega

/-- Convert typed garbled projection tables into word tables in evaluation order. -/
@[expose] def tablesToWord {ms ks : List ℕ} :
    {Γ Θ : List (Fin ms.length)} →
    {C : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) Γ Θ} →
    Tables (sortKeyLens ks) C → List (List (List ℕ))
  | _, _, .output _, _ => []
  | _, _, .add _ next, R => tablesToWord (C := next) R
  | _, _, .mul _ _ next, R => tablesToWord (C := next) R
  | _, _, @MixedModulusCircuit.proj _ _ _ _ _ i j _ _ next, R =>
    ((List.range (sortModAt ms i.val - 1)).map fun r =>
      if hr : r < sortModAt ms i.val - 1 then
        labelToWord j (R.1 ⟨((r + 1 : ℕ) : ZMod (sortModuli ms i)),
          nzMod_cast_ne_zero (two_le_sortModuli ms i) (by rwa [sortModuli_eq])⟩)
      else []) :: tablesToWord (C := next) R.2
termination_by _ _ C _ => sizeOf C

private theorem tablesToWord_output {ms ks : List ℕ} {Γ Θ : List (Fin ms.length)}
    (o : Env (Ref Γ) Θ) (R : Tables (sortKeyLens ks) (.output o)) :
    tablesToWord (C := .output o) R = [] := by
  simp [tablesToWord]

private theorem tablesToWord_add {ms ks : List ℕ} {Γ Θ : List (Fin ms.length)}
    {i : Fin ms.length} (args : List (Ref Γ i))
    (next : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) (i :: Γ) Θ)
    (R : Tables (sortKeyLens ks) (.add args next)) :
    tablesToWord (C := .add args next) R = tablesToWord (C := next) R := by
  simp [tablesToWord]

private theorem tablesToWord_mul {ms ks : List ℕ} {Γ Θ : List (Fin ms.length)}
    {i : Fin ms.length} (c : ZMod (sortModuli ms i)) (arg : Ref Γ i)
    (next : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) (i :: Γ) Θ)
    (R : Tables (sortKeyLens ks) (.mul c arg next)) :
    tablesToWord (C := .mul c arg next) R = tablesToWord (C := next) R := by
  simp [tablesToWord]

private theorem tablesToWord_proj {ms ks : List ℕ} {Γ Θ : List (Fin ms.length)}
    {i j : Fin ms.length} (arg : Ref Γ j) (φ : Projection (sortModuli ms) j i)
    (next : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) (i :: Γ) Θ)
    (R : Tables (sortKeyLens ks) (.proj arg φ next)) :
    tablesToWord (C := .proj arg φ next) R =
      ((List.range (sortModAt ms j.val - 1)).map fun r =>
        if hr : r < sortModAt ms j.val - 1 then
          labelToWord i (R.1 ⟨((r + 1 : ℕ) : ZMod (sortModuli ms j)),
            nzMod_cast_ne_zero (two_le_sortModuli ms j) (by rwa [sortModuli_eq])⟩)
        else []) :: tablesToWord (C := next) R.2 := by
  simp [tablesToWord]

/-- Convert a typed `BMR16.View` into a `BMRView`. -/
@[expose] def viewToWord (ms ks : List ℕ) {Γ Θ : List (Fin ms.length)}
    {C : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) Γ Θ}
    (V : View (sortKeyLens ks) C) : BMRView :=
  ⟨tablesToWord V.tables, labelEnvToWord V.input, residueEnvToWord V.decoding⟩

private theorem getD_residueEnvToWord {ms : List ℕ} {sorts : List ℕ}
    {hs : ∀ s ∈ sorts, s < ms.length} (V : Env (Residue (sortModuli ms)) (toTypedSorts ms sorts hs))
    (r : ℕ) (hr : r < sorts.length) :
    (residueEnvToWord V).getD r 0 = (V.get (toTypedRefRaw ms sorts hs r hr)).val := by
  induction sorts generalizing r with
  | nil => simp at hr
  | cons s ss ih =>
    rcases V with ⟨x, rest⟩
    cases r with
    | zero => rfl
    | succ r => exact ih rest r (Nat.lt_of_succ_lt_succ hr)

private theorem get_castRef {ms : List ℕ} {Γ : List (Fin ms.length)} {X : Fin ms.length → Type}
    {i j : Fin ms.length} (h : i = j) (V : Env X Γ) (r : Ref Γ i) :
    V.get (castRef h r) = h ▸ V.get r := by
  cases h; rfl

private theorem val_cast_residue {ms : List ℕ} {i j : Fin ms.length} (h : i = j)
    (x : ZMod (sortModuli ms i)) :
    ((h ▸ x : ZMod (sortModuli ms j))).val = x.val := by
  cases h; rfl

private theorem getD_residueEnvToWord_eq {ms : List ℕ} {sorts : List ℕ}
    {hs : ∀ s ∈ sorts, s < ms.length} (V : Env (Residue (sortModuli ms)) (toTypedSorts ms sorts hs))
    (r : ℕ) (hr : r < sorts.length) (i : Fin ms.length) (hi : sorts.getD r 0 = i.val) :
    (residueEnvToWord V).getD r 0 = (V.get (toTypedRef ms sorts hs r hr i hi)).val := by
  rw [getD_residueEnvToWord, toTypedRef, get_castRef, val_cast_residue]

private theorem getD_labelEnvToWord {ms ks : List ℕ} {sorts : List ℕ}
    {hs : ∀ s ∈ sorts, s < ms.length}
    (E : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts hs))
    (r : ℕ) (hr : r < sorts.length) :
    (labelEnvToWord E).getD r [] =
      labelToWord ⟨sorts.getD r 0, hs _ (list_getD_mem sorts hr 0)⟩
        (E.get (toTypedRefRaw ms sorts hs r hr)) := by
  induction sorts generalizing r with
  | nil => simp at hr
  | cons s ss ih =>
    rcases E with ⟨W, rest⟩
    cases r with
    | zero => rfl
    | succ r => exact ih rest r (Nat.lt_of_succ_lt_succ hr)

private theorem labelToWord_cast {ms ks : List ℕ} {i j : Fin ms.length} (h : i = j)
    (W : Label (sortModuli ms) (sortKeyLens ks) i) :
    labelToWord j (h ▸ W) = labelToWord i W := by
  cases h; rfl

private theorem getD_labelEnvToWord_eq {ms ks : List ℕ} {sorts : List ℕ}
    {hs : ∀ s ∈ sorts, s < ms.length}
    (E : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts hs))
    (r : ℕ) (hr : r < sorts.length) (i : Fin ms.length) (hi : sorts.getD r 0 = i.val) :
    (labelEnvToWord E).getD r [] = labelToWord i (E.get (toTypedRef ms sorts hs r hr i hi)) := by
  rw [getD_labelEnvToWord, toTypedRef, get_castRef, labelToWord_cast]

private theorem residueEnvToWord_wordToResidueEnv {ms : List ℕ} (sorts inp : List ℕ)
    (hs : ∀ s ∈ sorts, s < ms.length) (hadm : admissibleInput ms sorts inp = true) :
    residueEnvToWord (wordToResidueEnv ms sorts hs inp) = inp := by
  induction sorts generalizing inp with
  | nil =>
    dsimp only [admissibleInput] at hadm
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_nil] at hadm
    cases inp with
    | nil => rfl
    | cons _ _ => simp at hadm
  | cons s ss ih =>
    dsimp only [admissibleInput] at hadm
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hadm
    obtain ⟨hlen, hlt⟩ := hadm
    cases inp with
    | nil => simp at hlen
    | cons v vs =>
      have hv : v < sortModAt ms s := by
        simpa [List.getD_eq_getElem?_getD] using hlt 0 (List.mem_range.mpr (by simp))
      have htail : admissibleInput ms ss vs = true := by
        dsimp only [admissibleInput]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        refine ⟨by simpa using hlen, fun idx hidx => ?_⟩
        rw [List.mem_range] at hidx
        simpa [List.getD_eq_getElem?_getD] using
          hlt (idx + 1) (List.mem_range.mpr (by simp only [List.length_cons]; omega))
      simp only [wordToResidueEnv, List.headD_cons, List.tail_cons]
      refine congrArg₂ (· :: ·) ?_ (ih vs _ htail)
      rw [ZMod.val_natCast, sortModuli_eq, Nat.mod_eq_of_lt hv]

private theorem residueEnvToWord_gather {ms : List ℕ} {sorts : List ℕ}
    {hs : ∀ s ∈ sorts, s < ms.length}
    (V : Env (Residue (sortModuli ms)) (toTypedSorts ms sorts hs))
    (outs : List ℕ) (ho : ∀ r ∈ outs, r < sorts.length) :
    residueEnvToWord (V.gather (toTypedOutRefs ms sorts hs outs ho)) =
      outs.map fun r => (residueEnvToWord V).getD r 0 := by
  induction outs with
  | nil => rfl
  | cons r rs ih =>
    simp only [toTypedOutRefs, List.map_cons]
    exact congrArg₂ (· :: ·) (getD_residueEnvToWord V r (ho r (by simp))).symm
      (ih fun t ht => ho t (by simp [ht]))

private theorem labelEnvToWord_gather {ms ks : List ℕ} {sorts : List ℕ}
    {hs : ∀ s ∈ sorts, s < ms.length}
    (E : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts hs))
    (outs : List ℕ) (ho : ∀ r ∈ outs, r < sorts.length) :
    labelEnvToWord (E.gather (toTypedOutRefs ms sorts hs outs ho)) =
      outs.map fun r => (labelEnvToWord E).getD r [] := by
  induction outs with
  | nil => rfl
  | cons r rs ih =>
    simp only [toTypedOutRefs, List.map_cons]
    exact congrArg₂ (· :: ·) (getD_labelEnvToWord E r (ho r (by simp))).symm
      (ih fun t ht => ho t (by simp [ht]))

private theorem labelToWord_zero {ms ks : List ℕ} (i : Fin ms.length) :
    labelToWord (ms := ms) (ks := ks) i 0 = zeroModVec (sortKeyLens ks i) := by
  have hm : 0 < sortModuli ms i := by rw [sortModuli_eq]; exact sortModAt_pos ms i.val
  have h := labelToWord_wordToLabel (ms := ms) (ks := ks) i (zeroModVec (sortKeyLens ks i))
    (by simp [zeroModVec]) (fun x hx => by
      simp only [zeroModVec, List.mem_replicate] at hx; rw [hx.2]; exact hm)
  simpa only [wordToLabel_zeroModVec ms ks i] using h

private theorem labelToWord_add {ms ks : List ℕ} (i : Fin ms.length)
    (a b : Label (sortModuli ms) (sortKeyLens ks) i) :
    labelToWord i (a + b) =
      addModVec (sortModuli ms i) (sortKeyLens ks i) (labelToWord i a) (labelToWord i b) := by
  have hm := NeZero.pos (sortModuli ms i)
  have hlen : (addModVec (sortModuli ms i) (sortKeyLens ks i)
      (labelToWord i a) (labelToWord i b)).length = sortKeyLens ks i + 1 := by
    simp [addModVec]
  have hlt : ∀ x ∈ addModVec (sortModuli ms i) (sortKeyLens ks i)
      (labelToWord i a) (labelToWord i b), x < sortModuli ms i := by
    intro x hx; simp only [addModVec, List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx
    exact Nat.mod_lt _ hm
  have h := labelToWord_wordToLabel i _ hlen hlt
  rwa [wordToLabel_addModVec, wordToLabel_labelToWord, wordToLabel_labelToWord] at h

private theorem labelToWord_sub {ms ks : List ℕ} (i : Fin ms.length)
    (a b : Label (sortModuli ms) (sortKeyLens ks) i) :
    labelToWord i (a - b) =
      subModVec (sortModuli ms i) (sortKeyLens ks i) (labelToWord i a) (labelToWord i b) := by
  have hm := NeZero.pos (sortModuli ms i)
  have hlen : (subModVec (sortModuli ms i) (sortKeyLens ks i)
      (labelToWord i a) (labelToWord i b)).length = sortKeyLens ks i + 1 := by
    simp [subModVec]
  have hlt : ∀ x ∈ subModVec (sortModuli ms i) (sortKeyLens ks i)
      (labelToWord i a) (labelToWord i b), x < sortModuli ms i := by
    intro x hx; simp only [subModVec, List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx
    exact Nat.mod_lt _ hm
  have h := labelToWord_wordToLabel i _ hlen hlt
  rwa [wordToLabel_subModVec, wordToLabel_labelToWord, wordToLabel_labelToWord] at h

private theorem labelToWord_neg {ms ks : List ℕ} (i : Fin ms.length)
    (a : Label (sortModuli ms) (sortKeyLens ks) i) :
    labelToWord i (-a) = negModVec (sortModuli ms i) (sortKeyLens ks i) (labelToWord i a) := by
  have hm := NeZero.pos (sortModuli ms i)
  have hlen : (negModVec (sortModuli ms i) (sortKeyLens ks i) (labelToWord i a)).length =
      sortKeyLens ks i + 1 := by
    simp [negModVec]
  have hlt : ∀ x ∈ negModVec (sortModuli ms i) (sortKeyLens ks i) (labelToWord i a),
      x < sortModuli ms i := by
    intro x hx; simp only [negModVec, List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx
    exact Nat.mod_lt _ hm
  have h := labelToWord_wordToLabel i _ hlen hlt
  rwa [wordToLabel_negModVec, wordToLabel_labelToWord] at h

private theorem labelToWord_smul {ms ks : List ℕ} (i : Fin ms.length)
    (c : ZMod (sortModuli ms i)) (a : Label (sortModuli ms) (sortKeyLens ks) i) :
    labelToWord i (c • a) =
      smulModVec (sortModuli ms i) (sortKeyLens ks i) c.val (labelToWord i a) := by
  have hm := NeZero.pos (sortModuli ms i)
  have hlen : (smulModVec (sortModuli ms i) (sortKeyLens ks i) c.val (labelToWord i a)).length =
      sortKeyLens ks i + 1 := by
    simp [smulModVec]
  have hlt : ∀ x ∈ smulModVec (sortModuli ms i) (sortKeyLens ks i) c.val (labelToWord i a),
      x < sortModuli ms i := by
    intro x hx; simp only [smulModVec, List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx
    exact Nat.mod_lt _ hm
  have h := labelToWord_wordToLabel i _ hlen hlt
  rwa [wordToLabel_smulModVec, wordToLabel_labelToWord, ZMod.natCast_zmod_val] at h

private theorem labelToWord_sum {ms ks : List ℕ} (i : Fin ms.length)
    (xs : List (Label (sortModuli ms) (sortKeyLens ks) i)) :
    labelToWord i xs.sum =
      sumModVec (sortModuli ms i) (sortKeyLens ks i) (xs.map (labelToWord i)) := by
  have heq : ∀ L : List (List ℕ), ∀ z : List ℕ,
      wordToLabel ms ks i (L.foldl (addModVec (sortModuli ms i) (sortKeyLens ks i)) z) =
        wordToLabel ms ks i z + (L.map (wordToLabel ms ks i)).sum := by
    intro L
    induction L with
    | nil => intro z; simp
    | cons y ys ihL =>
      intro z
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ihL, wordToLabel_addModVec, add_assoc]
  have hw := heq (xs.map (labelToWord i)) (zeroModVec (sortKeyLens ks i))
  rw [wordToLabel_zeroModVec, zero_add, List.map_map, Function.comp_def] at hw
  have hid : List.map (fun a => wordToLabel ms ks i (labelToWord i a)) xs = xs := by
    simp [wordToLabel_labelToWord]
  rw [hid] at hw
  have hlen : (sumModVec (sortModuli ms i) (sortKeyLens ks i) (xs.map (labelToWord i))).length =
      sortKeyLens ks i + 1 := by
    simpa [sumModVec] using length_sumModVec (sortModuli ms i) (sortKeyLens ks i) _
  have hlt : ∀ v ∈ sumModVec (sortModuli ms i) (sortKeyLens ks i) (xs.map (labelToWord i)),
      v < sortModuli ms i := by
    intro v hv; rw [sortModuli_eq] at hv ⊢; exact mem_sumModVec_lt (sortModAt_pos ms i.val) _ hv
  have hwrap := labelToWord_wordToLabel i _ hlen hlt
  dsimp only [sumModVec] at hw hwrap ⊢
  rwa [hw] at hwrap

private theorem labelToWord_hashAt {hash : List Bool → List Bool → List Bool}
    {k : ℕ} {ms ks : List ℕ} (t : BitString k) (i j : Fin ms.length)
    (X : Label (sortModuli ms) (sortKeyLens ks) i) :
    labelToWord j (hashAt hash k ms ks t i X j) =
      hashWordAt hash k ms ks (List.ofFn t) i.val (labelToWord i X) j.val := by
  have hm : 0 < sortModuli ms j := by rw [sortModuli_eq]; exact sortModAt_pos ms j.val
  have hlen : (hashWordAt hash k ms ks (List.ofFn t) i.val (labelToWord i X) j.val).length =
      sortKeyLens ks j + 1 := by
    simp [hashWordAt, digestToWord, sortKeyLens]
  have hlt : ∀ v ∈ hashWordAt hash k ms ks (List.ofFn t) i.val (labelToWord i X) j.val,
      v < sortModuli ms j := by
    intro v hv
    simp only [hashWordAt, digestToWord, List.mem_map] at hv
    obtain ⟨_, _, rfl⟩ := hv
    rw [sortModuli_eq]
    exact Nat.mod_lt _ (sortModAt_pos ms j.val)
  have h := labelToWord_wordToLabel j _ hlen hlt
  simpa only [hashAt] using h

private theorem evalGateVal_add_eq {ms sorts : List ℕ} {hs : ∀ s ∈ sorts, s < ms.length}
    (V : Env (Residue (sortModuli ms)) (toTypedSorts ms sorts hs))
    {g : WordBMRGate} (h0 : g.kind = 0)
    (hadm : g.targetSort < ms.length ∧
      ∀ r ∈ g.args, r < sorts.length ∧ sorts.getD r 0 = g.targetSort) :
    evalGateVal ms sorts (residueEnvToWord V) g =
      (((toTypedArgs ms sorts hs ⟨g.targetSort, hadm.1⟩ g.args hadm.2).map V.get).sum).val := by
  have hfold : ∀ (args : List ℕ)
      (h : ∀ r ∈ args, r < sorts.length ∧ sorts.getD r 0 = g.targetSort) (acc : ℕ),
      (args.foldl (fun a r => a + (residueEnvToWord V).getD r 0) acc) % sortModAt ms g.targetSort =
        ((acc : ZMod (sortModuli ms ⟨g.targetSort, hadm.1⟩)) +
          ((toTypedArgs ms sorts hs ⟨g.targetSort, hadm.1⟩ args h).map V.get).sum).val := by
    intro args
    induction args with
    | nil => intro _ acc; simp [toTypedArgs, ZMod.val_natCast, sortModuli_eq]
    | cons r rs ih =>
      intro hr acc
      have hr' := hr r (by simp)
      simp only [List.foldl_cons, toTypedArgs, List.map_cons, List.sum_cons]
      have hres := getD_residueEnvToWord_eq V r hr'.1 ⟨g.targetSort, hadm.1⟩ hr'.2
      rw [ih (fun t ht => hr t (by simp [ht])) (acc + (residueEnvToWord V).getD r 0)]
      rw [hres, Nat.cast_add, ZMod.natCast_zmod_val, add_assoc]
  simpa only [evalGateVal, h0, ↓reduceIte, Nat.cast_zero, zero_add] using
    hfold g.args hadm.2 0

private def castResidue {ms : List ℕ} {i j : Fin ms.length} (h : i = j)
    (x : ZMod (sortModuli ms i)) : ZMod (sortModuli ms j) :=
  match h with
  | rfl => x

private theorem eval_mkAddCircuit {ms : List ℕ} {Γ Θ : List (Fin ms.length)}
    {i j : Fin ms.length} (h : i = j) (args : List (Ref Γ j))
    (next : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) (i :: Γ) Θ)
    (V : Env (Residue (sortModuli ms)) Γ) :
    residueEnvToWord ((mkAddCircuit h args next).eval V) =
      residueEnvToWord (next.eval (Env.cons (castResidue h.symm (args.map V.get).sum) V)) := by
  cases h; rfl

private theorem eval_mkMulCircuit {ms : List ℕ} {Γ Θ : List (Fin ms.length)}
    {i j : Fin ms.length} (h : i = j) (c : ZMod (sortModuli ms j)) (arg : Ref Γ j)
    (next : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) (i :: Γ) Θ)
    (V : Env (Residue (sortModuli ms)) Γ) :
    residueEnvToWord ((mkMulCircuit h c arg next).eval V) =
      residueEnvToWord (next.eval (Env.cons (castResidue h.symm (c * V.get arg)) V)) := by
  cases h; rfl

private theorem eval_mkProjCircuit {ms : List ℕ} {Γ Θ : List (Fin ms.length)}
    {i i' j : Fin ms.length} (h : i = i') (arg : Ref Γ j) (φ : Projection (sortModuli ms) j i')
    (next : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) (i :: Γ) Θ)
    (V : Env (Residue (sortModuli ms)) Γ) :
    residueEnvToWord ((mkProjCircuit h arg φ next).eval V) =
      residueEnvToWord (next.eval (Env.cons (castResidue h.symm (φ (V.get arg))) V)) := by
  cases h; rfl

private def castResEnv {ms : List ℕ} {Γ₁ Γ₂ : List (Fin ms.length)} (h : Γ₁ = Γ₂)
    (V : Env (Residue (sortModuli ms)) Γ₁) : Env (Residue (sortModuli ms)) Γ₂ :=
  match h with
  | rfl => V

private theorem gatesOk_head {ms sorts : List ℕ} {g : WordBMRGate} {gs : List WordBMRGate}
    (hg : gatesOk ms sorts (g :: gs) = true) : admissibleGate ms sorts g = true :=
  (Bool.and_eq_true _ _ |>.mp hg).1

private theorem gatesOk_tail {ms sorts : List ℕ} {g : WordBMRGate} {gs : List WordBMRGate}
    (hg : gatesOk ms sorts (g :: gs) = true) :
    gatesOk ms (stepGateSorts sorts g) gs = true :=
  (Bool.and_eq_true _ _ |>.mp hg).2

private theorem stepGateSorts_mem_lt {ms sorts : List ℕ} {g : WordBMRGate}
    (hs : ∀ s ∈ sorts, s < ms.length) (hga : admissibleGate ms sorts g = true) :
    ∀ s ∈ stepGateSorts sorts g, s < ms.length := fun _ hs' =>
  (List.mem_cons.mp hs').elim (fun heq => heq ▸ admissibleGate_gateOutSort_lt hs hga) (hs _)

private theorem foldl_stepGateSorts_tail_lt {sorts : List ℕ} {g : WordBMRGate}
    {gs : List WordBMRGate} {outs : List ℕ}
    (ho : ∀ r ∈ outs, r < ((g :: gs).foldl stepGateSorts sorts).length) :
    ∀ r ∈ outs, r < (gs.foldl stepGateSorts (stepGateSorts sorts g)).length :=
  ho

private theorem toTypedSorts_stepGateSorts {ms : List ℕ} {sorts : List ℕ}
    {g : WordBMRGate} (hs : ∀ s ∈ sorts, s < ms.length)
    (hga : admissibleGate ms sorts g = true) :
    toTypedSorts ms (stepGateSorts sorts g) (stepGateSorts_mem_lt hs hga) =
      ⟨gateOutSort sorts g, admissibleGate_gateOutSort_lt hs hga⟩ :: toTypedSorts ms sorts hs :=
  rfl

private theorem toTypedOutSorts_tail {ms sorts : List ℕ} {g : WordBMRGate}
    {gs : List WordBMRGate} {outs : List ℕ}
    (hs : ∀ s ∈ sorts, s < ms.length) (hg : gatesOk ms sorts (g :: gs) = true)
    (ho : ∀ r ∈ outs, r < ((g :: gs).foldl stepGateSorts sorts).length) :
    toTypedSorts ms
        (outs.map fun r => (gs.foldl stepGateSorts (stepGateSorts sorts g)).getD r 0)
        (outSorts_lt (stepGateSorts_mem_lt hs (gatesOk_head hg)) (gatesOk_tail hg)
          (foldl_stepGateSorts_tail_lt ho)) =
      toTypedSorts ms
        (outs.map fun r => ((g :: gs).foldl stepGateSorts sorts).getD r 0)
        (outSorts_lt hs hg ho) :=
  rfl

private def castCircuit {ms : List ℕ} {Γ₁ Γ₂ Θ₁ Θ₂ : List (Fin ms.length)}
    (hΓ : Γ₁ = Γ₂) (hΘ : Θ₁ = Θ₂)
    (C : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) Γ₁ Θ₁) :
    MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) Γ₂ Θ₂ :=
  match hΓ, hΘ with
  | rfl, rfl => C

private theorem eval_castCircuit {ms : List ℕ} {Γ₁ Γ₂ Θ₁ Θ₂ : List (Fin ms.length)}
    (hΓ : Γ₁ = Γ₂) (hΘ : Θ₁ = Θ₂)
    (C : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) Γ₁ Θ₁)
    (V : Env (Residue (sortModuli ms)) Γ₂) :
    residueEnvToWord ((castCircuit hΓ hΘ C).eval V) =
      residueEnvToWord (C.eval (castResEnv hΓ.symm V)) := by
  cases hΓ; cases hΘ; rfl

private theorem toTypedCircuitFrom_cons_kind0 {ms sorts : List ℕ}
    {hs : ∀ s ∈ sorts, s < ms.length} {g : WordBMRGate} {gs : List WordBMRGate}
    {hg : gatesOk ms sorts (g :: gs) = true} {outs : List ℕ}
    {ho : ∀ r ∈ outs, r < ((g :: gs).foldl stepGateSorts sorts).length} (h0 : g.kind = 0) :
    let hga := gatesOk_head hg
    let hgs := gatesOk_tail hg
    let hs' := stepGateSorts_mem_lt hs hga
    let hadm := admissibleGate_kind0 h0 hga
    let outIdx : Fin ms.length := ⟨gateOutSort sorts g, admissibleGate_gateOutSort_lt hs hga⟩
    let j : Fin ms.length := ⟨g.targetSort, hadm.1⟩
    let heq : outIdx = j :=
      Fin.ext (by dsimp only [outIdx, j, gateOutSort]; simp [show g.kind ≠ 1 by omega])
    toTypedCircuitFrom ms sorts hs (g :: gs) hg outs ho =
      mkAddCircuit heq (toTypedArgs ms sorts hs j g.args hadm.2)
        (castCircuit (toTypedSorts_stepGateSorts hs hga) (toTypedOutSorts_tail hs hg ho)
          (toTypedCircuitFrom ms (stepGateSorts sorts g) hs' gs hgs outs
            (foldl_stepGateSorts_tail_lt ho))) := by
  intro hga hgs hs' hadm outIdx j heq
  simp only [toTypedCircuitFrom, h0, ↓reduceDIte]
  have hΓ : toTypedSorts_stepGateSorts hs hga = rfl := Subsingleton.elim _ _
  have hΘ : toTypedOutSorts_tail hs hg ho = rfl := Subsingleton.elim _ _
  rw [hΓ, hΘ]
  rfl

private theorem toTypedCircuitFrom_cons_kind1 {ms sorts : List ℕ}
    {hs : ∀ s ∈ sorts, s < ms.length} {g : WordBMRGate} {gs : List WordBMRGate}
    {hg : gatesOk ms sorts (g :: gs) = true} {outs : List ℕ}
    {ho : ∀ r ∈ outs, r < ((g :: gs).foldl stepGateSorts sorts).length}
    (h0 : g.kind ≠ 0) (h1 : g.kind = 1) :
    let hga := gatesOk_head hg
    let hgs := gatesOk_tail hg
    let hs' := stepGateSorts_mem_lt hs hga
    let hadm := admissibleGate_kind1 h0 h1 hga
    let outIdx : Fin ms.length := ⟨gateOutSort sorts g, admissibleGate_gateOutSort_lt hs hga⟩
    let j : Fin ms.length := ⟨sorts.getD g.arg 0, hs _ (list_getD_mem sorts hadm.1 0)⟩
    let heq : outIdx = j := Fin.ext (by dsimp only [outIdx, j, gateOutSort]; simp [h1])
    toTypedCircuitFrom ms sorts hs (g :: gs) hg outs ho =
      mkMulCircuit heq (g.coeff : ZMod (sortModuli ms j))
        (toTypedRefRaw ms sorts hs g.arg hadm.1)
        (castCircuit (toTypedSorts_stepGateSorts hs hga) (toTypedOutSorts_tail hs hg ho)
          (toTypedCircuitFrom ms (stepGateSorts sorts g) hs' gs hgs outs
            (foldl_stepGateSorts_tail_lt ho))) := by
  intro hga hgs hs' hadm outIdx j heq
  simp only [toTypedCircuitFrom, h0, ↓reduceDIte]
  simp only [h1, ↓reduceDIte]
  have hΓ : toTypedSorts_stepGateSorts hs hga = rfl := Subsingleton.elim _ _
  have hΘ : toTypedOutSorts_tail hs hg ho = rfl := Subsingleton.elim _ _
  rw [hΓ, hΘ]
  rfl

private theorem toTypedCircuitFrom_cons_kind2 {ms sorts : List ℕ}
    {hs : ∀ s ∈ sorts, s < ms.length} {g : WordBMRGate} {gs : List WordBMRGate}
    {hg : gatesOk ms sorts (g :: gs) = true} {outs : List ℕ}
    {ho : ∀ r ∈ outs, r < ((g :: gs).foldl stepGateSorts sorts).length}
    (h0 : g.kind ≠ 0) (h1 : g.kind ≠ 1) :
    let hga := gatesOk_head hg
    let hgs := gatesOk_tail hg
    let hs' := stepGateSorts_mem_lt hs hga
    let hadm := admissibleGate_kind2 h0 h1 hga
    let outIdx : Fin ms.length := ⟨gateOutSort sorts g, admissibleGate_gateOutSort_lt hs hga⟩
    let j : Fin ms.length := ⟨sorts.getD g.arg 0, hs _ (list_getD_mem sorts hadm.2.1 0)⟩
    let i' : Fin ms.length := ⟨g.targetSort, hadm.2.2.1⟩
    let heq : outIdx = i' := Fin.ext (by dsimp only [outIdx, i', gateOutSort]; simp [h1])
    toTypedCircuitFrom ms sorts hs (g :: gs) hg outs ho =
      mkProjCircuit heq (toTypedRefRaw ms sorts hs g.arg hadm.2.1)
        (toTypedProj ms j i' g.projTable)
        (castCircuit (toTypedSorts_stepGateSorts hs hga) (toTypedOutSorts_tail hs hg ho)
          (toTypedCircuitFrom ms (stepGateSorts sorts g) hs' gs hgs outs
            (foldl_stepGateSorts_tail_lt ho))) := by
  intro hga hgs hs' hadm outIdx j i' heq
  simp only [toTypedCircuitFrom, h0, ↓reduceDIte]
  simp only [h1, ↓reduceDIte]
  have hΓ : toTypedSorts_stepGateSorts hs hga = rfl := Subsingleton.elim _ _
  have hΘ : toTypedOutSorts_tail hs hg ho = rfl := Subsingleton.elim _ _
  rw [hΓ, hΘ]
  rfl

private theorem residueEnvToWord_castResEnv_cons {ms : List ℕ} {Γ₁ : List (Fin ms.length)}
    {i j : Fin ms.length} {Γ₂ : List (Fin ms.length)} (hΓ : j :: Γ₁ = Γ₂) (h : i = j)
    (x : ZMod (sortModuli ms i)) (V : Env (Residue (sortModuli ms)) Γ₁) :
    residueEnvToWord (castResEnv hΓ (Env.cons (castResidue h x) V)) =
      x.val :: residueEnvToWord V := by
  subst hΓ; cases h; rfl

private theorem eval_toTypedCircuitFrom_step {ms sorts : List ℕ}
    {hs : ∀ s ∈ sorts, s < ms.length} {g : WordBMRGate} {gs : List WordBMRGate}
    {hg : gatesOk ms sorts (g :: gs) = true} {outs : List ℕ}
    {ho : ∀ r ∈ outs, r < ((g :: gs).foldl stepGateSorts sorts).length}
    (V : Env (Residue (sortModuli ms)) (toTypedSorts ms sorts hs)) :
    let hga := gatesOk_head hg
    let hgs := gatesOk_tail hg
    let hs' := stepGateSorts_mem_lt hs hga
    ∃ V' : Env (Residue (sortModuli ms)) (toTypedSorts ms (stepGateSorts sorts g) hs'),
      residueEnvToWord V' =
        evalGateVal ms sorts (residueEnvToWord V) g :: residueEnvToWord V ∧
      residueEnvToWord ((toTypedCircuitFrom ms sorts hs (g :: gs) hg outs ho).eval V) =
        residueEnvToWord
          ((toTypedCircuitFrom ms (stepGateSorts sorts g) hs' gs hgs outs
            (foldl_stepGateSorts_tail_lt ho)).eval V') := by
  intro hga hgs hs'
  let outIdx : Fin ms.length := ⟨gateOutSort sorts g, admissibleGate_gateOutSort_lt hs hga⟩
  by_cases h0 : g.kind = 0
  · let hadm := admissibleGate_kind0 h0 hga
    let j : Fin ms.length := ⟨g.targetSort, hadm.1⟩
    have heq : outIdx = j :=
      Fin.ext (by dsimp only [outIdx, j, gateOutSort]; simp [show g.kind ≠ 1 by omega])
    let raw := ((toTypedArgs ms sorts hs j g.args hadm.2).map V.get).sum
    refine ⟨castResEnv (toTypedSorts_stepGateSorts hs hga).symm
      (Env.cons (castResidue heq.symm raw) V), ?_, ?_⟩
    · exact (residueEnvToWord_castResEnv_cons _ heq.symm raw V).trans
        (congrArg (· :: _) (evalGateVal_add_eq V h0 hadm).symm)
    · rw [toTypedCircuitFrom_cons_kind0 h0]
      exact (eval_mkAddCircuit _ _ _ V).trans (eval_castCircuit _ _ _ _)
  · by_cases h1 : g.kind = 1
    · let hadm := admissibleGate_kind1 h0 h1 hga
      let j : Fin ms.length := ⟨sorts.getD g.arg 0, hs _ (list_getD_mem sorts hadm.1 0)⟩
      have heq : outIdx = j := Fin.ext (by dsimp only [outIdx, j, gateOutSort]; simp [h1])
      let raw : ZMod (sortModuli ms j) :=
        (g.coeff : ZMod (sortModuli ms j)) * V.get (toTypedRefRaw ms sorts hs g.arg hadm.1)
      refine ⟨castResEnv (toTypedSorts_stepGateSorts hs hga).symm
        (Env.cons (castResidue heq.symm raw) V), ?_, ?_⟩
      · refine (residueEnvToWord_castResEnv_cons _ heq.symm raw V).trans ?_
        simp only [raw, ZMod.val_mul, ZMod.val_natCast, ← getD_residueEnvToWord V g.arg hadm.1,
          evalGateVal, h0, ↓reduceIte]
        simp only [h1, ↓reduceIte, sortModuli_eq, Nat.mod_mul_mod]
        rfl
      · rw [toTypedCircuitFrom_cons_kind1 h0 h1]
        exact (eval_mkMulCircuit _ _ _ _ V).trans (eval_castCircuit _ _ _ _)
    · let hadm := admissibleGate_kind2 h0 h1 hga
      let j : Fin ms.length := ⟨sorts.getD g.arg 0, hs _ (list_getD_mem sorts hadm.2.1 0)⟩
      let i' : Fin ms.length := ⟨g.targetSort, hadm.2.2.1⟩
      have heq : outIdx = i' := Fin.ext (by dsimp only [outIdx, i', gateOutSort]; simp [h1])
      let argVal := V.get (toTypedRefRaw ms sorts hs g.arg hadm.2.1)
      let raw := toTypedProj ms j i' g.projTable argVal
      refine ⟨castResEnv (toTypedSorts_stepGateSorts hs hga).symm
        (Env.cons (castResidue heq.symm raw) V), ?_, ?_⟩
      · refine (residueEnvToWord_castResEnv_cons _ heq.symm raw V).trans ?_
        simp only [raw, argVal, toTypedProj, ZMod.val_natCast,
          ← getD_residueEnvToWord V g.arg hadm.2.1, evalGateVal, h0, ↓reduceIte]
        simp only [h1, ↓reduceIte, sortModuli_eq, show (i' : ℕ) = g.targetSort from rfl]
      · rw [toTypedCircuitFrom_cons_kind2 h0 h1]
        exact (eval_mkProjCircuit _ _ _ _ V).trans (eval_castCircuit _ _ _ _)

private theorem eval_toTypedCircuitFrom {ms : List ℕ} :
    ∀ (gates : List WordBMRGate) (sorts : List ℕ) (hs : ∀ s ∈ sorts, s < ms.length)
      (hg : gatesOk ms sorts gates = true) (outs : List ℕ)
      (ho : ∀ r ∈ outs, r < (gates.foldl stepGateSorts sorts).length)
      (V : Env (Residue (sortModuli ms)) (toTypedSorts ms sorts hs)) (vals : List ℕ),
      residueEnvToWord V = vals →
      residueEnvToWord ((toTypedCircuitFrom ms sorts hs gates hg outs ho).eval V) =
        outs.map fun r => (evalCircuitState ms sorts vals gates).2.getD r 0 := by
  intro gates
  induction gates with
  | nil =>
    intro sorts hs hg outs ho V vals hvals
    rw [← hvals]
    simpa only [toTypedCircuitFrom, MixedModulusCircuit.eval, evalCircuitState, List.foldl_nil]
      using residueEnvToWord_gather V outs ho
  | cons g gs ih =>
    intro sorts hs hg outs ho V vals hvals
    obtain ⟨V', hV', hev⟩ := eval_toTypedCircuitFrom_step (hg := hg) (ho := ho) V
    rw [hev, evalCircuitState, List.foldl_cons, ← hvals]
    exact ih (stepGateSorts sorts g) _ _ outs (foldl_stepGateSorts_tail_lt ho) V' _ hV'

theorem evalOutputsWord_eq {ms : List ℕ} (ch : BMRChallenge)
    (hadm : (admissibleGates ms ch.circuit.inputSorts ch.circuit.gates).1 = true)
    (hinp : admissibleInput ms ch.circuit.inputSorts ch.input = true)
    (ho : ∀ r ∈ ch.circuit.outputs,
      r < (ch.circuit.gates.foldl stepGateSorts ch.circuit.inputSorts).length) :
    let hs := ((admissibleGates_spec ms ch.circuit.inputSorts ch.circuit.gates).mp hadm).1
    let hg := ((admissibleGates_spec ms ch.circuit.inputSorts ch.circuit.gates).mp hadm).2
    let C := toTypedCircuitFrom ms ch.circuit.inputSorts hs
      ch.circuit.gates hg ch.circuit.outputs ho
    let x := wordToResidueEnv ms ch.circuit.inputSorts hs ch.input
    evalOutputsWord ms ch = residueEnvToWord (C.eval x) := by
  intro hs hg C x
  dsimp only [evalOutputsWord]
  exact (eval_toTypedCircuitFrom ch.circuit.gates ch.circuit.inputSorts hs hg ch.circuit.outputs ho
    x ch.input (residueEnvToWord_wordToResidueEnv _ _ hs hinp)).symm

private theorem delta_congr {ms ks : List ℕ}
    (δ : ∀ i : Fin ms.length, Fin (sortKeyLens ks i) → ZMod (sortModuli ms i))
    {i₁ i₂ : Fin ms.length} (hi : i₁ = i₂) {r₁ : Fin (sortKeyLens ks i₁)}
    {r₂ : Fin (sortKeyLens ks i₂)} (hr : r₁.val = r₂.val) :
    (δ i₁ r₁).val = (δ i₂ r₂).val := by
  subst hi; exact congrArg (fun r => (δ i₁ r).val) (Fin.ext hr)

private theorem offsetWord_offsetsToWord {ms ks : List ℕ}
    (δ : ∀ i : Fin ms.length, Fin (sortKeyLens ks i) → ZMod (sortModuli ms i))
    (i : Fin ms.length) :
    offsetWord ms ks i.val (offsetsToWord ms ks δ) = labelToWord i (offset δ i) := by
  apply List.ext_getElem
  · simp [offsetWord, labelToWord, sortKeyLens]
  · intro r hr₁ hr₂
    dsimp only [offsetWord, labelToWord] at hr₁ hr₂ ⊢
    by_cases hr : r < sortKeyLens ks i
    · have hr' : r < sortKeyLenAt ks i.val := hr
      have hlen1 : i.val < (offsetsToWord ms ks δ).length := by simp [offsetsToWord]
      have hlen2 : r < (offsetsToWord ms ks δ)[i.val].length := by
        simp [offsetsToWord, hr']
      have hmem : i.val < ms.length ∧ r < sortKeyLenAt ks i.val := ⟨i.isLt, hr'⟩
      rw [List.getElem_append_left (by simp only [List.length_map, List.length_range]; exact hr'),
        List.getElem_append_left (by simp [hr]), List.getElem_map, List.getElem_range,
        List.getD_eq_getElem?_getD (l := offsetsToWord ms ks δ), List.getElem?_eq_getElem hlen1,
        Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen2,
        Option.getD_some]
      simp only [offsetsToWord, List.getElem_map, List.getElem_range, List.getElem_ofFn, offset]
      split_ifs
      have hi_range : i.val < (List.range ms.length).length := by
        rw [List.length_range]; exact i.isLt
      have hi_eq : (⟨(List.range ms.length)[i.val], by
          rw [List.getElem_range hi_range]; exact i.isLt⟩ : Fin ms.length) = i :=
        Fin.ext (List.getElem_range hi_range)
      exact (congrArg (· % sortModAt ms i.val)
        (delta_congr δ hi_eq (r₂ := ⟨r, hr⟩) rfl)).trans
        (Nat.mod_eq_of_lt ((ZMod.val_lt _).trans_eq (sortModuli_eq ms i)))
    · have hreq : r = sortKeyLens ks i := by
        simp only [List.length_append, List.length_map, List.length_range,
          List.length_singleton] at hr₁
        have hk : sortKeyLens ks i = sortKeyLenAt ks i.val := rfl
        omega
      subst hreq
      have hl : (List.map (fun r => ((offsetsToWord ms ks δ).getD i.val []).getD r 0 %
          sortModAt ms i.val) (List.range (sortKeyLenAt ks i.val))).length ≤
          sortKeyLens ks i := by simp [sortKeyLens]
      rw [List.getElem_append_right hl, List.getElem_append_right (by simp)]
      have hm := two_le_sortModAt ms i.val
      simp only [List.getElem_singleton, offset]
      rw [← Nat.cast_one (R := ZMod (sortModuli ms i)), ZMod.val_natCast, sortModuli_eq,
        Nat.mod_eq_of_lt (by omega : 1 < sortModAt ms i.val)]

private theorem labelEnvToWord_toTypedSorts_cons {ms ks : List ℕ} {s : ℕ} {ss : List ℕ}
    {hs : ∀ t ∈ s :: ss, t < ms.length}
    (E : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms (s :: ss) hs)) :
    labelEnvToWord E = labelToWord ⟨s, hs s (by simp)⟩ E.1 :: labelEnvToWord E.2 := rfl

private theorem residueEnvToWord_toTypedSorts_cons {ms : List ℕ} {s : ℕ} {ss : List ℕ}
    {hs : ∀ t ∈ s :: ss, t < ms.length}
    (V : Env (Residue (sortModuli ms)) (toTypedSorts ms (s :: ss) hs)) :
    residueEnvToWord V = V.1.val :: residueEnvToWord V.2 := rfl

private theorem encode_toTypedSorts_head {ms ks : List ℕ} {s : ℕ} {ss : List ℕ}
    {hs : ∀ t ∈ s :: ss, t < ms.length}
    (δ : ∀ i : Fin ms.length, Fin (sortKeyLens ks i) → ZMod (sortModuli ms i))
    (E : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms (s :: ss) hs))
    (V : Env (Residue (sortModuli ms)) (toTypedSorts ms (s :: ss) hs)) :
    (labelEnvToWord (BMR16.encode δ E V)).getD 0 [] =
      labelToWord ⟨s, hs s (by simp)⟩ (E.1 + V.1 • offset δ ⟨s, hs s (by simp)⟩) := rfl

private theorem encode_toTypedSorts_succ {ms ks : List ℕ} {s : ℕ} {ss : List ℕ}
    {hs : ∀ t ∈ s :: ss, t < ms.length}
    (δ : ∀ i : Fin ms.length, Fin (sortKeyLens ks i) → ZMod (sortModuli ms i))
    (E : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms (s :: ss) hs))
    (V : Env (Residue (sortModuli ms)) (toTypedSorts ms (s :: ss) hs)) (k : ℕ) :
    (labelEnvToWord (BMR16.encode δ E V)).getD (k + 1) [] =
      (labelEnvToWord (BMR16.encode δ E.2 V.2)).getD k [] := rfl

private theorem labelEnvToWord_length {ms ks : List ℕ} :
    ∀ (sorts : List ℕ) (hs : ∀ s ∈ sorts, s < ms.length)
      (E : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts hs)),
      (labelEnvToWord E).length = sorts.length
  | [], _, _ => rfl
  | _ :: ss, hs, E => congrArg (· + 1)
      (labelEnvToWord_length ss (fun t ht => hs t (by simp [ht])) E.2)

private theorem residueEnvToWord_length {ms : List ℕ} :
    ∀ (sorts : List ℕ) (hs : ∀ s ∈ sorts, s < ms.length)
      (V : Env (Residue (sortModuli ms)) (toTypedSorts ms sorts hs)),
      (residueEnvToWord V).length = sorts.length
  | [], _, _ => rfl
  | _ :: ss, hs, V => congrArg (· + 1)
      (residueEnvToWord_length ss (fun t ht => hs t (by simp [ht])) V.2)

private theorem encodeWord_eq {ms ks : List ℕ} {sorts : List ℕ}
    {hs : ∀ s ∈ sorts, s < ms.length}
    (E : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts hs))
    (δ : ∀ i : Fin ms.length, Fin (sortKeyLens ks i) → ZMod (sortModuli ms i))
    (inp : List ℕ) (hadm : admissibleInput ms sorts inp = true) :
    encodeWord ms ks sorts (labelEnvToWord E) (offsetsToWord ms ks δ) inp =
      labelEnvToWord (BMR16.encode δ E (wordToResidueEnv ms sorts hs inp)) := by
  have hres := residueEnvToWord_wordToResidueEnv sorts inp hs hadm
  have hencl : ∀ (sorts' : List ℕ) (hs' : ∀ s ∈ sorts', s < ms.length)
      (E' : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts' hs'))
      (V' : Env (Residue (sortModuli ms)) (toTypedSorts ms sorts' hs')) (idx : ℕ)
      (hidx : idx < sorts'.length),
      let s := sorts'.getD idx 0
      addModVec (sortModAt ms s) (sortKeyLenAt ks s) ((labelEnvToWord E').getD idx [])
        (smulModVec (sortModAt ms s) (sortKeyLenAt ks s) ((residueEnvToWord V').getD idx 0)
          (offsetWord ms ks s (offsetsToWord ms ks δ))) =
      (labelEnvToWord (BMR16.encode δ E' V')).getD idx [] := by
    intro sorts' hs' E' V'
    induction sorts' with
    | nil => intro idx hidx; simp at hidx
    | cons s ss ih =>
      intro idx hidx
      cases idx with
      | zero =>
        dsimp only
        have hE0 : (labelEnvToWord E').getD 0 [] = labelToWord ⟨s, hs' s (by simp)⟩ E'.1 := rfl
        have hV0 : (residueEnvToWord V').getD 0 0 = V'.1.val := rfl
        rw [List.getD_cons_zero, hE0, hV0, encode_toTypedSorts_head]
        rw [show offsetWord ms ks s (offsetsToWord ms ks δ) =
          offsetWord ms ks (⟨s, hs' s (by simp)⟩ : Fin ms.length).val (offsetsToWord ms ks δ)
          from rfl, offsetWord_offsetsToWord, ← sortModuli_eq ms ⟨s, hs' s (by simp)⟩,
          show sortKeyLenAt ks s = sortKeyLens ks ⟨s, hs' s (by simp)⟩ from rfl,
          ← labelToWord_smul ⟨s, hs' s (by simp)⟩ V'.1 (offset δ _),
          ← labelToWord_add ⟨s, hs' s (by simp)⟩ E'.1 _]
      | succ k =>
        rw [encode_toTypedSorts_succ, labelEnvToWord_toTypedSorts_cons E',
          residueEnvToWord_toTypedSorts_cons V', List.getD_cons_succ, List.getD_cons_succ]
        exact ih _ E'.2 V'.2 k (Nat.lt_of_succ_lt_succ hidx)
  have hlen_eq : (encodeWord ms ks sorts (labelEnvToWord E) (offsetsToWord ms ks δ) inp).length =
      (labelEnvToWord (BMR16.encode δ E (wordToResidueEnv ms sorts hs inp))).length := by
    simp [encodeWord, labelEnvToWord_length]
  apply List.ext_getElem hlen_eq
  intro idx hi₁ hi₂
  simp only [encodeWord, List.getElem_map, List.getElem_range]
  have hidx : idx < sorts.length := by simpa [encodeWord] using hi₁
  have hget := hencl sorts hs E (wordToResidueEnv ms sorts hs inp) idx hidx
  rw [hres] at hget
  rw [hget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂, Option.getD_some]

private theorem residueEnvToWord_colours_cons {ms ks : List ℕ} {s : ℕ} {ss : List ℕ}
    {hs : ∀ t ∈ s :: ss, t < ms.length}
    (Z : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms (s :: ss) hs)) :
    residueEnvToWord (BMR16.colours Z) =
      Z.1.2.val :: residueEnvToWord (BMR16.colours Z.2) := rfl

private theorem residueEnvToWord_decode_cons {ms ks : List ℕ} {s : ℕ} {ss : List ℕ}
    {hs : ∀ t ∈ s :: ss, t < ms.length}
    (d : Env (Residue (sortModuli ms)) (toTypedSorts ms (s :: ss) hs))
    (Y : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms (s :: ss) hs)) :
    residueEnvToWord (BMR16.decode d Y) =
      (Y.1.2 - d.1).val :: residueEnvToWord (BMR16.decode d.2 Y.2) := rfl

private theorem coloursWord_eq {ms ks : List ℕ} {sorts : List ℕ}
    {hs : ∀ s ∈ sorts, s < ms.length}
    (Z : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts hs)) :
    coloursWord ms ks sorts (labelEnvToWord Z) = residueEnvToWord (BMR16.colours Z) := by
  induction sorts with
  | nil => rfl
  | cons s ss ih =>
    have hlen_eq : (coloursWord ms ks (s :: ss) (labelEnvToWord Z)).length =
        (residueEnvToWord (BMR16.colours Z)).length := by
      simp [coloursWord, residueEnvToWord_length]
    apply List.ext_getElem hlen_eq
    intro idx hi₁ hi₂
    have he₁ : (coloursWord ms ks (s :: ss) (labelEnvToWord Z))[idx] =
        (coloursWord ms ks (s :: ss) (labelEnvToWord Z)).getD idx 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁, Option.getD_some]
    have he₂ : (residueEnvToWord (BMR16.colours Z))[idx] =
        (residueEnvToWord (BMR16.colours Z)).getD idx 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂, Option.getD_some]
    rw [he₁, he₂]
    cases idx with
    | zero =>
      dsimp only [coloursWord]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
        List.getElem_map, List.getElem_range]
      rw [labelEnvToWord_toTypedSorts_cons Z, residueEnvToWord_colours_cons Z]
      simp only [List.getD_cons_zero, labelToWord]
      have hlen : (List.ofFn fun r : Fin (sortKeyLens ks ⟨s, hs s (by simp)⟩) =>
          (Z.1.1 r).val).length = sortKeyLenAt ks s := by simp [sortKeyLens]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hlen.le, hlen, Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some]
      exact Nat.mod_eq_of_lt ((ZMod.val_lt _).trans_eq (sortModuli_eq ms ⟨s, hs s (by simp)⟩))
    | succ k =>
      have hk : k < ss.length := by simp [coloursWord] at hi₁; omega
      dsimp only [coloursWord]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
        Option.getD_some, List.getElem_map, List.getElem_range]
      rw [labelEnvToWord_toTypedSorts_cons Z, residueEnvToWord_colours_cons Z]
      simp only [List.getD_cons_succ]
      have hget := congrArg (fun l : List ℕ => l.getD k 0) (ih Z.2)
      dsimp only [coloursWord] at hget
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
        Option.getD_some, List.getElem_map, List.getElem_range] at hget
      exact hget

private theorem natCast_sub_mod_eq {m n : ℕ} [NeZero m] (hm : m = n) (a b : ZMod m) :
    (a.val + (n - b.val % n)) % n = (a - b).val := by
  subst hm
  have hv := congrArg ZMod.val (natCast_sub_mod (m := m) a.val b.val)
  rw [ZMod.val_natCast, Nat.mod_mod, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hv
  exact hv

private theorem decodeWord_eq {ms ks : List ℕ} {sorts : List ℕ}
    {hs : ∀ s ∈ sorts, s < ms.length}
    (Y : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts hs))
    (d : Env (Residue (sortModuli ms)) (toTypedSorts ms sorts hs)) :
    decodeWord ms ks sorts (labelEnvToWord Y) (residueEnvToWord d) =
      residueEnvToWord (BMR16.decode d Y) := by
  induction sorts with
  | nil => rfl
  | cons s ss ih =>
    have hlen_eq : (decodeWord ms ks (s :: ss) (labelEnvToWord Y) (residueEnvToWord d)).length =
        (residueEnvToWord (BMR16.decode d Y)).length := by
      simp [decodeWord, residueEnvToWord_length]
    apply List.ext_getElem hlen_eq
    intro idx hi₁ hi₂
    have he₁ : (decodeWord ms ks (s :: ss) (labelEnvToWord Y) (residueEnvToWord d))[idx] =
        (decodeWord ms ks (s :: ss) (labelEnvToWord Y) (residueEnvToWord d)).getD idx 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁, Option.getD_some]
    have he₂ : (residueEnvToWord (BMR16.decode d Y))[idx] =
        (residueEnvToWord (BMR16.decode d Y)).getD idx 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂, Option.getD_some]
    rw [he₁, he₂]
    cases idx with
    | zero =>
      dsimp only [decodeWord]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
        List.getElem_map, List.getElem_range]
      rw [labelEnvToWord_toTypedSorts_cons Y, residueEnvToWord_toTypedSorts_cons d,
        residueEnvToWord_decode_cons d Y]
      simp only [List.getD_cons_zero, labelToWord]
      have hlen : (List.ofFn fun r : Fin (sortKeyLens ks ⟨s, hs s (by simp)⟩) =>
          (Y.1.1 r).val).length = sortKeyLenAt ks s := by simp [sortKeyLens]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hlen.le, hlen, Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some,
        Nat.mod_eq_of_lt ((ZMod.val_lt Y.1.2).trans_eq (sortModuli_eq ms ⟨s, hs s (by simp)⟩))]
      exact natCast_sub_mod_eq (sortModuli_eq ms ⟨s, hs s (by simp)⟩) Y.1.2 d.1
    | succ k =>
      have hk : k < ss.length := by simp [decodeWord] at hi₁; omega
      dsimp only [decodeWord]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
        Option.getD_some, List.getElem_map, List.getElem_range]
      rw [labelEnvToWord_toTypedSorts_cons Y, residueEnvToWord_toTypedSorts_cons d,
        residueEnvToWord_decode_cons d Y]
      simp only [List.getD_cons_succ]
      have hget := congrArg (fun l : List ℕ => l.getD k 0) (ih Y.2 d.2)
      dsimp only [decodeWord] at hget
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
        Option.getD_some, List.getElem_map, List.getElem_range] at hget
      exact hget

private theorem garbleProjRow_eq {hash : List Bool → List Bool → List Bool} {k : ℕ}
    {ms ks : List ℕ} {sorts : List ℕ} {hs : ∀ s ∈ sorts, s < ms.length}
    (E : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts hs))
    (δ : ∀ i : Fin ms.length, Fin (sortKeyLens ks i) → ZMod (sortModuli ms i))
    {idx : ℕ} {g : WordBMRGate} (h0 : g.kind ≠ 0) (h1 : g.kind ≠ 1)
    (hg : admissibleGate ms sorts g = true) :
    let hadm := admissibleGate_kind2 h0 h1 hg
    let i : Fin ms.length := ⟨sorts.getD g.arg 0, hs _ (list_getD_mem sorts hadm.2.1 0)⟩
    let j : Fin ms.length := ⟨g.targetSort, hadm.2.2.1⟩
    let a := toTypedRefRaw ms sorts hs g.arg hadm.2.1
    let φ := toTypedProj ms i j g.projTable
    ∀ x : ℕ, x < sortModAt ms i.val →
      garbleProjRow hash k ms ks idx i.val j.val ((labelEnvToWord E).getD g.arg [])
        (offsetsToWord ms ks δ) g.projTable x =
      labelToWord j (hashAt hash k ms ks (bmrTweak k idx) i
        (E.get a + (x : ZMod (sortModuli ms i)) • offset δ i) j +
        φ (x : ZMod (sortModuli ms i)) • offset δ j) := by
  intro hadm i j a φ x hx
  rw [getD_labelEnvToWord E g.arg hadm.2.1]
  dsimp only [garbleProjRow]
  have h1' : addModVec (sortModAt ms i.val) (sortKeyLenAt ks i.val)
      (labelToWord i (E.get a))
      (smulModVec (sortModAt ms i.val) (sortKeyLenAt ks i.val) x
        (offsetWord ms ks i.val (offsetsToWord ms ks δ))) =
      labelToWord i (E.get a + (x : ZMod (sortModuli ms i)) • offset δ i) := by
    have hvx : (x : ZMod (sortModuli ms i)).val = x := by
      rw [ZMod.val_natCast, sortModuli_eq, Nat.mod_eq_of_lt hx]
    rw [offsetWord_offsetsToWord]
    have hsm : smulModVec (sortModAt ms i.val) (sortKeyLenAt ks i.val) x
        (labelToWord i (offset δ i)) =
        labelToWord i ((x : ZMod (sortModuli ms i)) • offset δ i) :=
      (congrArg (fun m => smulModVec m (sortKeyLens ks i) x (labelToWord i (offset δ i)))
        (sortModuli_eq ms i).symm).trans (by
          conv_lhs => rw [← hvx]
          exact (labelToWord_smul i (x : ZMod _) (offset δ i)).symm)
    rw [hsm]
    exact (congrArg (fun m => addModVec m (sortKeyLens ks i) (labelToWord i (E.get a))
      (labelToWord i ((x : ZMod (sortModuli ms i)) • offset δ i)))
      (sortModuli_eq ms i).symm).trans
      ((labelToWord_add i (E.get a) ((x : ZMod (sortModuli ms i)) • offset δ i)).symm)
  conv_lhs =>
    rw [h1', ← list_ofFn_bmrTweak k idx, ← labelToWord_hashAt (bmrTweak k idx) i j]
  have hy : g.projTable.getD (x % sortModAt ms i.val) 0 =
      (φ (x : ZMod (sortModuli ms i))).val := by
    have hvx : (x : ZMod (sortModuli ms i)).val = x := by
      rw [ZMod.val_natCast, sortModuli_eq, Nat.mod_eq_of_lt hx]
    rw [Nat.mod_eq_of_lt hx]
    dsimp only [φ, toTypedProj]
    rw [hvx]
    have hmem : g.projTable.getD x 0 < sortModAt ms j.val := by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (hx.trans_eq hadm.2.2.2.1.symm), Option.getD_some]
      exact hadm.2.2.2.2 _ (List.getElem_mem _)
    have hmem' : g.projTable.getD x 0 < sortModuli ms j := hmem.trans_eq (sortModuli_eq ms j).symm
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hmem']
  rw [hy, offsetWord_offsetsToWord]
  have hsm : smulModVec (sortModAt ms j.val) (sortKeyLenAt ks j.val)
      (φ (x : ZMod (sortModuli ms i))).val (labelToWord j (offset δ j)) =
      labelToWord j (φ (x : ZMod (sortModuli ms i)) • offset δ j) :=
    (congrArg (fun m => smulModVec m (sortKeyLens ks j)
      (φ (x : ZMod (sortModuli ms i))).val (labelToWord j (offset δ j)))
      (sortModuli_eq ms j).symm).trans
      ((labelToWord_smul j (φ (x : ZMod (sortModuli ms i))) (offset δ j)).symm)
  rw [hsm]
  exact (congrArg (fun m => addModVec m (sortKeyLens ks j)
    (labelToWord j (hashAt hash k ms ks (bmrTweak k idx) i _ j))
    (labelToWord j (φ (x : ZMod (sortModuli ms i)) • offset δ j)))
    (sortModuli_eq ms j).symm).trans ((labelToWord_add j _ _).symm)

private theorem garbleStep_proj_col {ms ks : List ℕ} {sorts : List ℕ}
    {hs : ∀ s ∈ sorts, s < ms.length} (E : Env (Label (sortModuli ms) (sortKeyLens ks))
      (toTypedSorts ms sorts hs)) {g : WordBMRGate} (hr : g.arg < sorts.length) :
    let i : Fin ms.length := ⟨sorts.getD g.arg 0, hs _ (list_getD_mem sorts hr 0)⟩
    ((labelEnvToWord E).getD g.arg []).getD (sortKeyLenAt ks i.val) 0 % sortModAt ms i.val =
      (E.get (toTypedRefRaw ms sorts hs g.arg hr)).2.val := by
  intro i
  rw [getD_labelEnvToWord E g.arg hr]
  dsimp only [labelToWord]
  have hlen : (List.ofFn fun r : Fin (sortKeyLens ks i) =>
      ((E.get (toTypedRefRaw ms sorts hs g.arg hr)).1 r).val).length =
      sortKeyLenAt ks i.val := by simp [sortKeyLens]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hlen.le, hlen, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]
  have hlt : (E.get (toTypedRefRaw ms sorts hs g.arg hr)).2.val < sortModAt ms i.val :=
    (ZMod.val_lt _).trans_eq (sortModuli_eq ms i)
  exact Nat.mod_eq_of_lt hlt

private theorem natCast_mod_eq {m n : ℕ} (h : m = n) (x : ℕ) :
    ((x % n : ℕ) : ZMod m) = (x : ZMod m) := by
  cases h; exact ZMod.natCast_mod x m

private theorem garbleStep_proj_eq {hash : List Bool → List Bool → List Bool} {k : ℕ}
    {ms ks : List ℕ} {sorts : List ℕ} {hs : ∀ s ∈ sorts, s < ms.length}
    (E : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts hs))
    (δ : ∀ i : Fin ms.length, Fin (sortKeyLens ks i) → ZMod (sortModuli ms i))
    {idx : ℕ} {g : WordBMRGate} (h0 : g.kind ≠ 0) (h1 : g.kind ≠ 1)
    (hg : admissibleGate ms sorts g = true) :
    let hadm := admissibleGate_kind2 h0 h1 hg
    let i : Fin ms.length := ⟨sorts.getD g.arg 0, hs _ (list_getD_mem sorts hadm.2.1 0)⟩
    let j : Fin ms.length := ⟨g.targetSort, hadm.2.2.1⟩
    let a := toTypedRefRaw ms sorts hs g.arg hadm.2.1
    let φ := toTypedProj ms i j g.projTable
    let G := BMR16.reduceRows (fun x => hashAt hash k ms ks (bmrTweak k idx) i
      (E.get a + x • offset δ i) j + φ x • offset δ j) (E.get a).2
    let step := garbleStep hash k ms ks (offsetsToWord ms ks δ)
      (idx, sorts, labelEnvToWord E, []) g
    step.2.2.1 = labelToWord j G.2 :: labelEnvToWord E ∧
      step.2.2.2.headD [] = (List.range (sortModAt ms i.val - 1)).map fun r =>
        if hr : r < sortModAt ms i.val - 1 then
          labelToWord j (G.1 ⟨((r + 1 : ℕ) : ZMod (sortModuli ms i)),
            nzMod_cast_ne_zero (two_le_sortModuli ms i) (by rwa [sortModuli_eq])⟩)
        else [] := by
  intro hadm i j a φ G step
  have hcol := garbleStep_proj_col E hadm.2.1
  have hlt_c : (E.get a).2.val < sortModAt ms i.val :=
    (ZMod.val_lt _).trans_eq (sortModuli_eq ms i)
  have hnegTau : (((sortModAt ms i.val - ((labelEnvToWord E).getD g.arg []).getD
      (sortKeyLenAt ks i.val) 0 % sortModAt ms i.val) % sortModAt ms i.val : ℕ) :
      ZMod (sortModuli ms i)) = -(E.get a).2 := by
    rw [hcol]
    have hlt := natCast_sub_mod (m := sortModuli ms i) 0 (E.get a).2.val
    simpa only [Nat.cast_zero, zero_sub, ZMod.natCast_zmod_val, sortModuli_eq,
      Nat.mod_eq_of_lt hlt_c, Nat.zero_add] using hlt
  have hnegLt : (sortModAt ms i.val - ((labelEnvToWord E).getD g.arg []).getD
      (sortKeyLenAt ks i.val) 0 % sortModAt ms i.val) % sortModAt ms i.val < sortModAt ms i.val :=
    Nat.mod_lt _ (sortModAt_pos ms i.val)
  have hu := garbleProjRow_eq (hash := hash) (k := k) (idx := idx) E δ h0 h1 hg _ hnegLt
  rw [hnegTau] at hu
  refine ⟨?_, ?_⟩
  · dsimp only [step, garbleStep]
    simp only [h0, h1, ↓reduceIte]
    rw [hu]
    refine congrArg (· :: labelEnvToWord E) ?_
    simp only [show g.targetSort = j.val from rfl, ← sortModuli_eq ms j,
      show sortKeyLenAt ks j.val = sortKeyLens ks j from rfl]
    exact (labelToWord_neg j _).symm
  · dsimp only [step, garbleStep]
    simp only [h0, h1, ↓reduceIte, List.headD_cons]
    apply List.ext_getElem (by dsimp only [i]; simp)
    intro r hr₁ hr₂
    have hr : r < sortModAt ms i.val - 1 := by
      simpa only [List.length_map, List.length_range] using hr₁
    simp only [List.getElem_map, List.getElem_range, hr, ↓reduceDIte]
    have hrl : (r + 1 + (sortModAt ms i.val - ((labelEnvToWord E).getD g.arg []).getD
        (sortKeyLenAt ks i.val) 0 % sortModAt ms i.val) % sortModAt ms i.val) %
        sortModAt ms i.val < sortModAt ms i.val := Nat.mod_lt _ (sortModAt_pos ms i.val)
    have hru := garbleProjRow_eq (hash := hash) (k := k) (idx := idx) E δ h0 h1 hg _ hrl
    have harg : ((((r + 1 + (sortModAt ms i.val - ((labelEnvToWord E).getD g.arg []).getD
        (sortKeyLenAt ks i.val) 0 % sortModAt ms i.val) % sortModAt ms i.val) %
        sortModAt ms i.val : ℕ) : ZMod (sortModuli ms i))) =
        ((r + 1 : ℕ) : ZMod (sortModuli ms i)) - (E.get a).2 := by
      rw [natCast_mod_eq (sortModuli_eq ms i), Nat.cast_add, hnegTau, sub_eq_add_neg]
    rw [harg] at hru
    rw [hru, hu]
    simp only [show g.targetSort = j.val from rfl, ← sortModuli_eq ms j,
      show sortKeyLenAt ks j.val = sortKeyLens ks j from rfl]
    exact (labelToWord_sub j _ _).symm

private def castLabel {ms ks : List ℕ} {i j : Fin ms.length} (h : i = j)
    (W : Label (sortModuli ms) (sortKeyLens ks) i) :
    Label (sortModuli ms) (sortKeyLens ks) j :=
  match h with
  | rfl => W

private theorem garbleWith_mkAddCircuit {hash : List Bool → List Bool → List Bool} {k : ℕ}
    {ms ks : List ℕ} {Γ Θ : List (Fin ms.length)} {i j : Fin ms.length} (h : i = j)
    (args : List (Ref Γ j))
    (next : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) (i :: Γ) Θ)
    (δ : ∀ s : Fin ms.length, Fin (sortKeyLens ks s) → ZMod (sortModuli ms s)) (idx : ℕ)
    (E : Env (Label (sortModuli ms) (sortKeyLens ks)) Γ) :
    let res := BMR16.garbleWith (hashAt hash k ms ks) (bmrTweak k) δ idx
      (mkAddCircuit h args next) E
    let res' := BMR16.garbleWith (hashAt hash k ms ks) (bmrTweak k) δ (idx + 1) next
      (Env.cons (castLabel h.symm (args.map E.get).sum) E)
    tablesToWord res.1 = tablesToWord res'.1 ∧ labelEnvToWord res.2 = labelEnvToWord res'.2 := by
  cases h
  simp only [BMR16.garbleWith, mkAddCircuit, castLabel]
  exact ⟨tablesToWord_add _ _ _, trivial⟩

private theorem garbleWith_mkMulCircuit {hash : List Bool → List Bool → List Bool} {k : ℕ}
    {ms ks : List ℕ} {Γ Θ : List (Fin ms.length)} {i j : Fin ms.length} (h : i = j)
    (c : ZMod (sortModuli ms j)) (arg : Ref Γ j)
    (next : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) (i :: Γ) Θ)
    (δ : ∀ s : Fin ms.length, Fin (sortKeyLens ks s) → ZMod (sortModuli ms s)) (idx : ℕ)
    (E : Env (Label (sortModuli ms) (sortKeyLens ks)) Γ) :
    let res := BMR16.garbleWith (hashAt hash k ms ks) (bmrTweak k) δ idx
      (mkMulCircuit h c arg next) E
    let res' := BMR16.garbleWith (hashAt hash k ms ks) (bmrTweak k) δ (idx + 1) next
      (Env.cons (castLabel h.symm (c • E.get arg)) E)
    tablesToWord res.1 = tablesToWord res'.1 ∧ labelEnvToWord res.2 = labelEnvToWord res'.2 := by
  cases h
  simp only [BMR16.garbleWith, mkMulCircuit, castLabel]
  exact ⟨tablesToWord_mul _ _ _ _, trivial⟩

private theorem garbleWith_mkProjCircuit {hash : List Bool → List Bool → List Bool} {k : ℕ}
    {ms ks : List ℕ} {Γ Θ : List (Fin ms.length)} {i i' j : Fin ms.length} (h : i = i')
    (arg : Ref Γ j) (φ : Projection (sortModuli ms) j i')
    (next : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) (i :: Γ) Θ)
    (δ : ∀ s : Fin ms.length, Fin (sortKeyLens ks s) → ZMod (sortModuli ms s)) (idx : ℕ)
    (E : Env (Label (sortModuli ms) (sortKeyLens ks)) Γ) :
    let G := BMR16.reduceRows (fun x => hashAt hash k ms ks (bmrTweak k idx) j
      (E.get arg + x • offset δ j) i' + φ x • offset δ i') (E.get arg).2
    let res := BMR16.garbleWith (hashAt hash k ms ks) (bmrTweak k) δ idx
      (mkProjCircuit h arg φ next) E
    let res' := BMR16.garbleWith (hashAt hash k ms ks) (bmrTweak k) δ (idx + 1) next
      (Env.cons (castLabel h.symm G.2) E)
    tablesToWord res.1 = ((List.range (sortModAt ms j.val - 1)).map fun r =>
      if hr : r < sortModAt ms j.val - 1 then
        labelToWord i' (G.1 ⟨((r + 1 : ℕ) : ZMod (sortModuli ms j)),
          nzMod_cast_ne_zero (two_le_sortModuli ms j) (by rwa [sortModuli_eq])⟩)
      else []) :: tablesToWord res'.1 ∧ labelEnvToWord res.2 = labelEnvToWord res'.2 := by
  cases h
  simp only [BMR16.garbleWith, mkProjCircuit]
  exact ⟨tablesToWord_proj arg φ next _, by simp [castLabel]⟩

private theorem foldl_garbleStep_add_eq {ms ks sorts : List ℕ}
    {hs : ∀ s ∈ sorts, s < ms.length}
    (E : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts hs))
    (j : Fin ms.length) (args : List ℕ)
    (h : ∀ r ∈ args, r < sorts.length ∧ sorts.getD r 0 = j.val) :
    sumModVec (sortModAt ms j.val) (sortKeyLenAt ks j.val)
      (args.map fun r => (labelEnvToWord E).getD r []) =
      labelToWord j ((toTypedArgs ms sorts hs j args h).map E.get).sum := by
  rw [labelToWord_sum, List.map_map, ← sortModuli_eq ms j]
  congr 1
  induction args with
  | nil => rfl
  | cons r rs ih =>
    exact congrArg₂ (· :: ·)
      (getD_labelEnvToWord_eq E r (h r (by simp)).1 j (h r (by simp)).2)
      (ih fun t ht => h t (by simp [ht]))

private def castLabelEnv {ms ks : List ℕ} {Γ₁ Γ₂ : List (Fin ms.length)} (h : Γ₁ = Γ₂)
    (E : Env (Label (sortModuli ms) (sortKeyLens ks)) Γ₁) :
    Env (Label (sortModuli ms) (sortKeyLens ks)) Γ₂ :=
  match h with
  | rfl => E

private theorem labelEnvToWord_castLabelEnv_cons {ms ks : List ℕ} {Γ₁ : List (Fin ms.length)}
    {i j : Fin ms.length} {Γ₂ : List (Fin ms.length)} (hΓ : j :: Γ₁ = Γ₂) (h : i = j)
    (W : Label (sortModuli ms) (sortKeyLens ks) i)
    (E : Env (Label (sortModuli ms) (sortKeyLens ks)) Γ₁) :
    labelEnvToWord (castLabelEnv hΓ (Env.cons (castLabel h W) E)) =
      labelToWord i W :: labelEnvToWord E := by
  subst hΓ; cases h; rfl

private theorem garbleWith_castCircuit {hash : List Bool → List Bool → List Bool} {k : ℕ}
    {ms ks : List ℕ} {Γ₁ Γ₂ Θ₁ Θ₂ : List (Fin ms.length)}
    (hΓ : Γ₁ = Γ₂) (hΘ : Θ₁ = Θ₂)
    (C : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) Γ₁ Θ₁)
    (δ : ∀ s : Fin ms.length, Fin (sortKeyLens ks s) → ZMod (sortModuli ms s)) (idx : ℕ)
    (E : Env (Label (sortModuli ms) (sortKeyLens ks)) Γ₂) :
    let r := BMR16.garbleWith (hashAt hash k ms ks) (bmrTweak k) δ idx
      (castCircuit hΓ hΘ C) E
    let r' := BMR16.garbleWith (hashAt hash k ms ks) (bmrTweak k) δ idx C
      (castLabelEnv hΓ.symm E)
    tablesToWord r.1 = tablesToWord r'.1 ∧ labelEnvToWord r.2 = labelEnvToWord r'.2 := by
  cases hΓ; cases hΘ; exact ⟨rfl, rfl⟩

private theorem foldl_garbleStep_kind0 {hash : List Bool → List Bool → List Bool} {k : ℕ}
    {ms ks : List ℕ} {sorts : List ℕ} {hs : ∀ s ∈ sorts, s < ms.length}
    {g : WordBMRGate} {gs : List WordBMRGate} {hg : gatesOk ms sorts (g :: gs) = true}
    {outs : List ℕ} {ho : ∀ r ∈ outs, r < ((g :: gs).foldl stepGateSorts sorts).length}
    (h0 : g.kind = 0)
    (E : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts hs))
    (δ : ∀ i : Fin ms.length, Fin (sortKeyLens ks i) → ZMod (sortModuli ms i))
    (idx : ℕ) (tblsRev : List (List (List ℕ))) :
    let hga := gatesOk_head hg
    let hgs := gatesOk_tail hg
    let hs' := stepGateSorts_mem_lt hs hga
    let st := garbleStep hash k ms ks (offsetsToWord ms ks δ)
      (idx, sorts, labelEnvToWord E, tblsRev) g
    let res := BMR16.garbleWith (hashAt hash k ms ks) (bmrTweak k) δ idx
      (toTypedCircuitFrom ms sorts hs (g :: gs) hg outs ho) E
    ∃ (E' : Env (Label (sortModuli ms) (sortKeyLens ks))
        (toTypedSorts ms (stepGateSorts sorts g) hs')),
      let res' := BMR16.garbleWith (hashAt hash k ms ks) (bmrTweak k) δ (idx + 1)
        (toTypedCircuitFrom ms (stepGateSorts sorts g) hs' gs hgs outs
          (foldl_stepGateSorts_tail_lt ho)) E'
      st = (idx + 1, stepGateSorts sorts g, labelEnvToWord E', st.2.2.2) ∧
        tblsRev.reverse ++ tablesToWord res.1 = st.2.2.2.reverse ++ tablesToWord res'.1 ∧
        labelEnvToWord res.2 = labelEnvToWord res'.2 := by
  intro hga hgs hs' st res
  let nextC := toTypedCircuitFrom ms (stepGateSorts sorts g) hs' gs hgs outs
    (foldl_stepGateSorts_tail_lt ho)
  let nextC' := castCircuit (toTypedSorts_stepGateSorts hs hga) (toTypedOutSorts_tail hs hg ho)
    nextC
  let outIdx : Fin ms.length := ⟨gateOutSort sorts g, admissibleGate_gateOutSort_lt hs hga⟩
  let hadm := admissibleGate_kind0 h0 hga
  let j : Fin ms.length := ⟨g.targetSort, hadm.1⟩
  have heq : outIdx = j :=
    Fin.ext (by dsimp only [outIdx, j, gateOutSort]; simp [show g.kind ≠ 1 by omega])
  let val₀ := ((toTypedArgs ms sorts hs j g.args hadm.2).map E.get).sum
  have hgr :=
    garbleWith_mkAddCircuit (hash := hash) (k := k) heq
      (toTypedArgs ms sorts hs j g.args hadm.2) nextC' δ idx E
  have hcast := garbleWith_castCircuit (hash := hash) (k := k)
    (toTypedSorts_stepGateSorts hs hga) (toTypedOutSorts_tail hs hg ho)
    nextC δ (idx + 1) (Env.cons (castLabel heq.symm val₀) E)
  refine ⟨castLabelEnv (toTypedSorts_stepGateSorts hs hga).symm
    (Env.cons (castLabel heq.symm val₀) E), ?_, ?_, ?_⟩
  · dsimp only [st, garbleStep]
    simp only [h0, ↓reduceIte]
    rw [labelEnvToWord_castLabelEnv_cons, foldl_garbleStep_add_eq E j g.args hadm.2]
  · dsimp only [res]
    rw [toTypedCircuitFrom_cons_kind0 (hg := hg) (ho := ho) h0, hgr.1, hcast.1]
    dsimp [st, garbleStep, nextC]; simp only [h0, ↓reduceIte]
  · dsimp only [res]
    rw [toTypedCircuitFrom_cons_kind0 (hg := hg) (ho := ho) h0]
    exact hgr.2.trans hcast.2

private theorem foldl_garbleStep_kind1 {hash : List Bool → List Bool → List Bool} {k : ℕ}
    {ms ks : List ℕ} {sorts : List ℕ} {hs : ∀ s ∈ sorts, s < ms.length}
    {g : WordBMRGate} {gs : List WordBMRGate} {hg : gatesOk ms sorts (g :: gs) = true}
    {outs : List ℕ} {ho : ∀ r ∈ outs, r < ((g :: gs).foldl stepGateSorts sorts).length}
    (h0 : g.kind ≠ 0) (h1 : g.kind = 1)
    (E : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts hs))
    (δ : ∀ i : Fin ms.length, Fin (sortKeyLens ks i) → ZMod (sortModuli ms i))
    (idx : ℕ) (tblsRev : List (List (List ℕ))) :
    let hga := gatesOk_head hg
    let hgs := gatesOk_tail hg
    let hs' := stepGateSorts_mem_lt hs hga
    let st := garbleStep hash k ms ks (offsetsToWord ms ks δ)
      (idx, sorts, labelEnvToWord E, tblsRev) g
    let res := BMR16.garbleWith (hashAt hash k ms ks) (bmrTweak k) δ idx
      (toTypedCircuitFrom ms sorts hs (g :: gs) hg outs ho) E
    ∃ (E' : Env (Label (sortModuli ms) (sortKeyLens ks))
        (toTypedSorts ms (stepGateSorts sorts g) hs')),
      let res' := BMR16.garbleWith (hashAt hash k ms ks) (bmrTweak k) δ (idx + 1)
        (toTypedCircuitFrom ms (stepGateSorts sorts g) hs' gs hgs outs
          (foldl_stepGateSorts_tail_lt ho)) E'
      st = (idx + 1, stepGateSorts sorts g, labelEnvToWord E', st.2.2.2) ∧
        tblsRev.reverse ++ tablesToWord res.1 = st.2.2.2.reverse ++ tablesToWord res'.1 ∧
        labelEnvToWord res.2 = labelEnvToWord res'.2 := by
  intro hga hgs hs' st res
  let nextC := toTypedCircuitFrom ms (stepGateSorts sorts g) hs' gs hgs outs
    (foldl_stepGateSorts_tail_lt ho)
  let nextC' := castCircuit (toTypedSorts_stepGateSorts hs hga) (toTypedOutSorts_tail hs hg ho)
    nextC
  let outIdx : Fin ms.length := ⟨gateOutSort sorts g, admissibleGate_gateOutSort_lt hs hga⟩
  let hadm := admissibleGate_kind1 h0 h1 hga
  let j : Fin ms.length := ⟨sorts.getD g.arg 0, hs _ (list_getD_mem sorts hadm.1 0)⟩
  have heq : outIdx = j := Fin.ext (by dsimp only [outIdx, j, gateOutSort]; simp [h1])
  let val₁ : Label (sortModuli ms) (sortKeyLens ks) j :=
    (g.coeff : ZMod (sortModuli ms j)) • E.get (toTypedRefRaw ms sorts hs g.arg hadm.1)
  have hgr :=
    garbleWith_mkMulCircuit (hash := hash) (k := k) heq
      (g.coeff : ZMod (sortModuli ms j)) (toTypedRefRaw ms sorts hs g.arg hadm.1)
      nextC' δ idx E
  have hcast := garbleWith_castCircuit (hash := hash) (k := k)
    (toTypedSorts_stepGateSorts hs hga) (toTypedOutSorts_tail hs hg ho)
    nextC δ (idx + 1) (Env.cons (castLabel heq.symm val₁) E)
  refine ⟨castLabelEnv (toTypedSorts_stepGateSorts hs hga).symm
    (Env.cons (castLabel heq.symm val₁) E), ?_, ?_, ?_⟩
  · dsimp only [st, garbleStep]
    simp only [h0, ↓reduceIte]
    rw [labelEnvToWord_castLabelEnv_cons]
    simp only [h1, ↓reduceIte, stepGateSorts, gateOutSort]
    dsimp only [val₁]
    rw [getD_labelEnvToWord E g.arg hadm.1, labelToWord_smul, ZMod.val_natCast,
      sortModuli_eq, Nat.mod_eq_of_lt hadm.2]
    rfl
  · dsimp only [res]
    rw [toTypedCircuitFrom_cons_kind1 (hg := hg) (ho := ho) h0 h1, hgr.1, hcast.1]
    dsimp [st, garbleStep, nextC]; simp only [h0, ↓reduceIte]; simp only [h1, ↓reduceIte]
  · dsimp only [res]
    rw [toTypedCircuitFrom_cons_kind1 (hg := hg) (ho := ho) h0 h1]
    exact hgr.2.trans hcast.2

private theorem foldl_garbleStep_kind2 {hash : List Bool → List Bool → List Bool} {k : ℕ}
    {ms ks : List ℕ} {sorts : List ℕ} {hs : ∀ s ∈ sorts, s < ms.length}
    {g : WordBMRGate} {gs : List WordBMRGate} {hg : gatesOk ms sorts (g :: gs) = true}
    {outs : List ℕ} {ho : ∀ r ∈ outs, r < ((g :: gs).foldl stepGateSorts sorts).length}
    (h0 : g.kind ≠ 0) (h1 : g.kind ≠ 1)
    (E : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts hs))
    (δ : ∀ i : Fin ms.length, Fin (sortKeyLens ks i) → ZMod (sortModuli ms i))
    (idx : ℕ) (tblsRev : List (List (List ℕ))) :
    let hga := gatesOk_head hg
    let hgs := gatesOk_tail hg
    let hs' := stepGateSorts_mem_lt hs hga
    let st := garbleStep hash k ms ks (offsetsToWord ms ks δ)
      (idx, sorts, labelEnvToWord E, tblsRev) g
    let res := BMR16.garbleWith (hashAt hash k ms ks) (bmrTweak k) δ idx
      (toTypedCircuitFrom ms sorts hs (g :: gs) hg outs ho) E
    ∃ (E' : Env (Label (sortModuli ms) (sortKeyLens ks))
        (toTypedSorts ms (stepGateSorts sorts g) hs')),
      let res' := BMR16.garbleWith (hashAt hash k ms ks) (bmrTweak k) δ (idx + 1)
        (toTypedCircuitFrom ms (stepGateSorts sorts g) hs' gs hgs outs
          (foldl_stepGateSorts_tail_lt ho)) E'
      st = (idx + 1, stepGateSorts sorts g, labelEnvToWord E', st.2.2.2) ∧
        tblsRev.reverse ++ tablesToWord res.1 = st.2.2.2.reverse ++ tablesToWord res'.1 ∧
        labelEnvToWord res.2 = labelEnvToWord res'.2 := by
  intro hga hgs hs' st res
  let nextC := toTypedCircuitFrom ms (stepGateSorts sorts g) hs' gs hgs outs
    (foldl_stepGateSorts_tail_lt ho)
  let nextC' := castCircuit (toTypedSorts_stepGateSorts hs hga) (toTypedOutSorts_tail hs hg ho)
    nextC
  let outIdx : Fin ms.length := ⟨gateOutSort sorts g, admissibleGate_gateOutSort_lt hs hga⟩
  let hadm := admissibleGate_kind2 h0 h1 hga
  let j : Fin ms.length := ⟨sorts.getD g.arg 0, hs _ (list_getD_mem sorts hadm.2.1 0)⟩
  let i' : Fin ms.length := ⟨g.targetSort, hadm.2.2.1⟩
  have heq : outIdx = i' := Fin.ext (by dsimp only [outIdx, i', gateOutSort]; simp [h1])
  let G := BMR16.reduceRows (fun x => hashAt hash k ms ks (bmrTweak k idx) j
    (E.get (toTypedRefRaw ms sorts hs g.arg hadm.2.1) + x • offset δ j) i' +
    toTypedProj ms j i' g.projTable x • offset δ i')
    (E.get (toTypedRefRaw ms sorts hs g.arg hadm.2.1)).2
  have hgr :=
    garbleWith_mkProjCircuit (hash := hash) (k := k) heq
      (toTypedRefRaw ms sorts hs g.arg hadm.2.1) (toTypedProj ms j i' g.projTable)
      nextC' δ idx E
  have hcast := garbleWith_castCircuit (hash := hash) (k := k)
    (toTypedSorts_stepGateSorts hs hga) (toTypedOutSorts_tail hs hg ho)
    nextC δ (idx + 1) (Env.cons (castLabel heq.symm G.2) E)
  obtain ⟨hsp1, hsp2⟩ := garbleStep_proj_eq (hash := hash) (k := k) (idx := idx) E δ h0 h1 hga
  simp only [garbleStep, h0, ↓reduceIte] at hsp1 hsp2
  simp only [h1, ↓reduceIte, List.headD_cons] at hsp1 hsp2
  refine ⟨castLabelEnv (toTypedSorts_stepGateSorts hs hga).symm
    (Env.cons (castLabel heq.symm G.2) E), ?_, ?_, ?_⟩
  · dsimp only [st, garbleStep]
    simp only [h0, ↓reduceIte]
    simp only [h1, ↓reduceIte]
    rw [labelEnvToWord_castLabelEnv_cons, hsp1]
  · dsimp only [res, st, garbleStep]
    simp only [h0, ↓reduceIte]
    simp only [h1, ↓reduceIte]
    rw [toTypedCircuitFrom_cons_kind2 (hg := hg) (ho := ho) h0 h1, hgr.1, hsp2,
      List.reverse_cons, List.append_assoc, hcast.1]
    dsimp only [nextC]; rfl
  · dsimp only [res]
    rw [toTypedCircuitFrom_cons_kind2 (hg := hg) (ho := ho) h0 h1]
    exact hgr.2.trans hcast.2

private theorem foldl_garbleStep_step {hash : List Bool → List Bool → List Bool} {k : ℕ}
    {ms ks : List ℕ} {sorts : List ℕ} {hs : ∀ s ∈ sorts, s < ms.length}
    {g : WordBMRGate} {gs : List WordBMRGate} {hg : gatesOk ms sorts (g :: gs) = true}
    {outs : List ℕ} {ho : ∀ r ∈ outs, r < ((g :: gs).foldl stepGateSorts sorts).length}
    (E : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts hs))
    (δ : ∀ i : Fin ms.length, Fin (sortKeyLens ks i) → ZMod (sortModuli ms i))
    (idx : ℕ) (tblsRev : List (List (List ℕ))) :
    let hga := gatesOk_head hg
    let hgs := gatesOk_tail hg
    let hs' := stepGateSorts_mem_lt hs hga
    let st := garbleStep hash k ms ks (offsetsToWord ms ks δ)
      (idx, sorts, labelEnvToWord E, tblsRev) g
    let res := BMR16.garbleWith (hashAt hash k ms ks) (bmrTweak k) δ idx
      (toTypedCircuitFrom ms sorts hs (g :: gs) hg outs ho) E
    ∃ (E' : Env (Label (sortModuli ms) (sortKeyLens ks))
        (toTypedSorts ms (stepGateSorts sorts g) hs')),
      let res' := BMR16.garbleWith (hashAt hash k ms ks) (bmrTweak k) δ (idx + 1)
        (toTypedCircuitFrom ms (stepGateSorts sorts g) hs' gs hgs outs
          (foldl_stepGateSorts_tail_lt ho)) E'
      st = (idx + 1, stepGateSorts sorts g, labelEnvToWord E', st.2.2.2) ∧
        tblsRev.reverse ++ tablesToWord res.1 = st.2.2.2.reverse ++ tablesToWord res'.1 ∧
        labelEnvToWord res.2 = labelEnvToWord res'.2 := by
  by_cases h0 : g.kind = 0
  · exact foldl_garbleStep_kind0 h0 E δ idx tblsRev
  · by_cases h1 : g.kind = 1
    · exact foldl_garbleStep_kind1 h0 h1 E δ idx tblsRev
    · exact foldl_garbleStep_kind2 h0 h1 E δ idx tblsRev

private theorem foldl_garbleStep_eq {hash : List Bool → List Bool → List Bool} {k : ℕ}
    {ms ks : List ℕ} :
    ∀ (gates : List WordBMRGate) (sorts : List ℕ) (hs : ∀ s ∈ sorts, s < ms.length)
      (hg : gatesOk ms sorts gates = true) (outs : List ℕ)
      (ho : ∀ r ∈ outs, r < (gates.foldl stepGateSorts sorts).length)
      (E : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts hs))
      (δ : ∀ i : Fin ms.length, Fin (sortKeyLens ks i) → ZMod (sortModuli ms i))
      (idx : ℕ) (tblsRev : List (List (List ℕ))),
    let C := toTypedCircuitFrom ms sorts hs gates hg outs ho
    let fin := gates.foldl (garbleStep hash k ms ks (offsetsToWord ms ks δ))
      (idx, sorts, labelEnvToWord E, tblsRev)
    let res := BMR16.garbleWith (hashAt hash k ms ks) (bmrTweak k) δ idx C E
    fin.2.1 = gates.foldl stepGateSorts sorts ∧
      fin.2.2.2.reverse = tblsRev.reverse ++ tablesToWord res.1 ∧
      outs.map (fun r => fin.2.2.1.getD r []) = labelEnvToWord res.2 := by
  intro gates
  induction gates with
  | nil =>
    intro sorts hs hg outs ho E δ idx tblsRev
    refine ⟨rfl, ?_, (labelEnvToWord_gather E outs ho).symm⟩
    rw [show toTypedCircuitFrom ms sorts hs [] hg outs ho =
        .output (toTypedOutRefs ms sorts hs outs ho) from rfl]
    dsimp only [BMR16.garbleWith]
    exact ((congrArg (tblsRev.reverse ++ ·)
      (tablesToWord_output (toTypedOutRefs ms sorts hs outs ho) ())).trans
      (List.append_nil _)).symm
  | cons g gs ih =>
    intro sorts hs hg outs ho E δ idx tblsRev
    obtain ⟨E', hstep, htbl, hlbl⟩ := foldl_garbleStep_step (hash := hash) (k := k) E δ idx tblsRev
    have ih' := ih (stepGateSorts sorts g) (stepGateSorts_mem_lt hs (gatesOk_head hg))
      (gatesOk_tail hg) outs (foldl_stepGateSorts_tail_lt ho) E' δ (idx + 1)
      (garbleStep hash k ms ks (offsetsToWord ms ks δ)
        (idx, sorts, labelEnvToWord E, tblsRev) g).2.2.2
    simp only [List.foldl_cons]
    rw [hstep]
    exact ⟨ih'.1, ih'.2.1.trans htbl.symm, ih'.2.2.trans hlbl.symm⟩

theorem garbleViewFromCoins_eq {hash : List Bool → List Bool → List Bool} {k : ℕ}
    {ms ks : List ℕ} (ch : BMRChallenge)
    (hadm : (admissibleGates ms ch.circuit.inputSorts ch.circuit.gates).1 = true)
    (hinp : admissibleInput ms ch.circuit.inputSorts ch.input = true)
    (ho : ∀ r ∈ ch.circuit.outputs,
      r < (ch.circuit.gates.foldl stepGateSorts ch.circuit.inputSorts).length)
    (δ : ∀ i : Fin ms.length, Fin (sortKeyLens ks i) → ZMod (sortModuli ms i))
    (E : Env (Label (sortModuli ms) (sortKeyLens ks))
      (toTypedSorts ms ch.circuit.inputSorts
        ((admissibleGates_spec ms ch.circuit.inputSorts ch.circuit.gates).mp hadm).1)) :
    let hs := ((admissibleGates_spec ms ch.circuit.inputSorts ch.circuit.gates).mp hadm).1
    let hg := ((admissibleGates_spec ms ch.circuit.inputSorts ch.circuit.gates).mp hadm).2
    let C := toTypedCircuitFrom ms ch.circuit.inputSorts hs
      ch.circuit.gates hg ch.circuit.outputs ho
    let x := wordToResidueEnv ms ch.circuit.inputSorts hs ch.input
    garbleViewFromCoins hash k ms ks ch (offsetsToWord ms ks δ) (labelEnvToWord E) =
      viewToWord ms ks
        ((BMR16.Garbled.ofKeys (hashAt hash k ms ks) (bmrTweak k) δ C E).view x) := by
  intro hs hg C x
  have hfold := foldl_garbleStep_eq (hash := hash) (k := k) ch.circuit.gates ch.circuit.inputSorts
    hs hg ch.circuit.outputs ho E δ 0 []
  rcases hfold_tup :
    ch.circuit.gates.foldl (garbleStep hash k ms ks (offsetsToWord ms ks δ))
      (0, ch.circuit.inputSorts, labelEnvToWord E, []) with ⟨idxF, sortsF, zerosF, tblsF⟩
  have hfold' := hfold
  rw [hfold_tup] at hfold'
  dsimp only at hfold'
  dsimp only [garbleViewFromCoins, viewToWord, BMR16.Garbled.view, BMR16.Garbled.ofKeys,
    BMR16.Garbled.encode]
  rw [hfold_tup]
  dsimp only
  rw [hfold'.2.1, List.reverse_nil, List.nil_append, encodeWord_eq E δ ch.input hinp]
  congr 1
  rw [hfold'.2.2, hfold'.1]
  exact coloursWord_eq (ms := ms) (ks := ks) (hs := outSorts_lt hs hg ho)
    (BMR16.garbleWith (hashAt hash k ms ks) (bmrTweak k) δ 0 C E).2

private theorem rowWord_eq {ms ks : List ℕ} (i j : Fin ms.length)
    (R : {c : ZMod (sortModuli ms i) // c ≠ 0} → Label (sortModuli ms) (sortKeyLens ks) j)
    (c : ZMod (sortModuli ms i)) :
    rowWord (sortModAt ms i.val) (sortKeyLenAt ks j.val)
      ((List.range (sortModAt ms i.val - 1)).map fun r =>
        if hr : r < sortModAt ms i.val - 1 then
          labelToWord j (R ⟨((r + 1 : ℕ) : ZMod (sortModuli ms i)),
            nzMod_cast_ne_zero (two_le_sortModuli ms i) (by rwa [sortModuli_eq])⟩)
        else [])
      c.val = labelToWord j (BMR16.row R c) := by
  have hm := two_le_sortModAt ms i.val
  have hlt_c : c.val < sortModAt ms i.val := by rw [← sortModuli_eq ms i]; exact ZMod.val_lt c
  dsimp only [rowWord, BMR16.row]
  rw [Nat.mod_eq_of_lt hlt_c]
  by_cases hc : c.val = 0
  · have hc0 : c = 0 := ZMod.val_injective _ (by simpa [ZMod.val_zero] using hc)
    simp [hc0, labelToWord_zero, sortKeyLens]
  · have hc0 : c ≠ 0 := fun h => hc (by simp [h])
    have hlt : c.val - 1 < sortModAt ms i.val - 1 := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlt]), Option.getD_some,
      List.getElem_map, List.getElem_range]
    simp only [hc, ↓reduceIte, hc0, hlt, ↓reduceDIte]
    have hcast : (((c.val - 1 + 1 : ℕ) : ZMod (sortModuli ms i))) = c := by
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hc), ZMod.natCast_zmod_val]
    exact congrArg (fun x => labelToWord j (R x)) (Subtype.ext (p := (· ≠ 0)) hcast)

private def unpackAddTables {ms ks : List ℕ} {Γ Θ : List (Fin ms.length)}
    {i j : Fin ms.length} (h : i = j) {args : List (Ref Γ j)}
    {next : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) (i :: Γ) Θ}
    (R : Tables (sortKeyLens ks) (mkAddCircuit h args next)) : Tables (sortKeyLens ks) next :=
  match h with
  | rfl => R

private def unpackMulTables {ms ks : List ℕ} {Γ Θ : List (Fin ms.length)}
    {i j : Fin ms.length} (h : i = j) {c : ZMod (sortModuli ms j)} {arg : Ref Γ j}
    {next : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) (i :: Γ) Θ}
    (R : Tables (sortKeyLens ks) (mkMulCircuit h c arg next)) : Tables (sortKeyLens ks) next :=
  match h with
  | rfl => R

private def unpackProjTables {ms ks : List ℕ} {Γ Θ : List (Fin ms.length)}
    {i i' j : Fin ms.length} (h : i = i') {arg : Ref Γ j}
    {φ : Projection (sortModuli ms) j i'}
    {next : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) (i :: Γ) Θ}
    (R : Tables (sortKeyLens ks) (mkProjCircuit h arg φ next)) :
    ({c : ZMod (sortModuli ms j) // c ≠ 0} → Label (sortModuli ms) (sortKeyLens ks) i') ×
      Tables (sortKeyLens ks) next :=
  match h with
  | rfl => R

private theorem evaluate_mkAddCircuit {hash : List Bool → List Bool → List Bool} {k : ℕ}
    {ms ks : List ℕ} {Γ Θ : List (Fin ms.length)} {i j : Fin ms.length} (h : i = j)
    (args : List (Ref Γ j))
    (next : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) (i :: Γ) Θ)
    (idx : ℕ) (R : Tables (sortKeyLens ks) (mkAddCircuit h args next))
    (A : Env (Label (sortModuli ms) (sortKeyLens ks)) Γ) :
    tablesToWord R = tablesToWord (unpackAddTables h R) ∧
      BMR16.evaluate (hashAt hash k ms ks) (bmrTweak k) idx (mkAddCircuit h args next) R A =
        BMR16.evaluate (hashAt hash k ms ks) (bmrTweak k) (idx + 1) next
          (unpackAddTables h R) (Env.cons (castLabel h.symm (args.map A.get).sum) A) := by
  cases h; exact ⟨tablesToWord_add args next R, rfl⟩

private theorem evaluate_mkMulCircuit {hash : List Bool → List Bool → List Bool} {k : ℕ}
    {ms ks : List ℕ} {Γ Θ : List (Fin ms.length)} {i j : Fin ms.length} (h : i = j)
    (c : ZMod (sortModuli ms j)) (arg : Ref Γ j)
    (next : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) (i :: Γ) Θ)
    (idx : ℕ) (R : Tables (sortKeyLens ks) (mkMulCircuit h c arg next))
    (A : Env (Label (sortModuli ms) (sortKeyLens ks)) Γ) :
    tablesToWord R = tablesToWord (unpackMulTables h R) ∧
      BMR16.evaluate (hashAt hash k ms ks) (bmrTweak k) idx (mkMulCircuit h c arg next) R A =
        BMR16.evaluate (hashAt hash k ms ks) (bmrTweak k) (idx + 1) next
          (unpackMulTables h R) (Env.cons (castLabel h.symm (c • A.get arg)) A) := by
  cases h; exact ⟨tablesToWord_mul c arg next R, rfl⟩

private theorem evaluate_mkProjCircuit {hash : List Bool → List Bool → List Bool} {k : ℕ}
    {ms ks : List ℕ} {Γ Θ : List (Fin ms.length)} {i i' j : Fin ms.length} (h : i = i')
    (arg : Ref Γ j) (φ : Projection (sortModuli ms) j i')
    (next : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) (i :: Γ) Θ)
    (idx : ℕ) (R : Tables (sortKeyLens ks) (mkProjCircuit h arg φ next))
    (A : Env (Label (sortModuli ms) (sortKeyLens ks)) Γ) :
    let p := unpackProjTables h R
    tablesToWord R = ((List.range (sortModAt ms j.val - 1)).map fun r =>
      if hr : r < sortModAt ms j.val - 1 then
        labelToWord i' (p.1 ⟨((r + 1 : ℕ) : ZMod (sortModuli ms j)),
          nzMod_cast_ne_zero (two_le_sortModuli ms j) (by rwa [sortModuli_eq])⟩)
      else []) :: tablesToWord p.2 ∧
      BMR16.evaluate (hashAt hash k ms ks) (bmrTweak k) idx (mkProjCircuit h arg φ next) R A =
        BMR16.evaluate (hashAt hash k ms ks) (bmrTweak k) (idx + 1) next p.2
          (Env.cons (castLabel h.symm
            (BMR16.row p.1 (A.get arg).2 -
              hashAt hash k ms ks (bmrTweak k idx) j (A.get arg) i')) A) := by
  cases h; exact ⟨tablesToWord_proj arg φ next R, rfl⟩

private theorem evalShapeStep_add_eq {ms ks sorts : List ℕ} {hs : ∀ s ∈ sorts, s < ms.length}
    (A : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts hs))
    (j : Fin ms.length) (args : List ℕ)
    (h : ∀ r ∈ args, r < sorts.length ∧ sorts.getD r 0 = j.val) :
    sumModVec (sortModAt ms j.val) (sortKeyLenAt ks j.val)
      (args.map fun r => (labelEnvToWord A).getD r []) =
      labelToWord j ((toTypedArgs ms sorts hs j args h).map A.get).sum := by
  rw [labelToWord_sum, List.map_map, ← sortModuli_eq ms j]
  congr 1
  induction args with
  | nil => rfl
  | cons r rs ihr =>
    exact congrArg₂ (· :: ·)
      (getD_labelEnvToWord_eq A r (h r (by simp)).1 j (h r (by simp)).2)
      (ihr fun t ht => h t (by simp [ht]))

private def castTables {ms ks : List ℕ} {Γ Θ : List (Fin ms.length)}
    {C₁ C₂ : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) Γ Θ}
    (h : C₁ = C₂) (R : Tables (sortKeyLens ks) C₁) : Tables (sortKeyLens ks) C₂ :=
  match h with
  | rfl => R

private theorem tablesToWord_castTables {ms ks : List ℕ} {Γ Θ : List (Fin ms.length)}
    {C₁ C₂ : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) Γ Θ}
    (h : C₁ = C₂) (R : Tables (sortKeyLens ks) C₁) :
    tablesToWord (castTables h R) = tablesToWord R := by
  cases h; rfl

private theorem evaluate_castTables {hash : List Bool → List Bool → List Bool} {k : ℕ}
    {ms ks : List ℕ} {Γ Θ : List (Fin ms.length)}
    {C₁ C₂ : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) Γ Θ}
    (h : C₁ = C₂) (idx : ℕ) (R : Tables (sortKeyLens ks) C₁)
    (A : Env (Label (sortModuli ms) (sortKeyLens ks)) Γ) :
    BMR16.evaluate (hashAt hash k ms ks) (bmrTweak k) idx C₂ (castTables h R) A =
      BMR16.evaluate (hashAt hash k ms ks) (bmrTweak k) idx C₁ R A := by
  cases h; rfl

private theorem evaluate_castCircuit {hash : List Bool → List Bool → List Bool} {k : ℕ}
    {ms ks : List ℕ} {Γ₁ Γ₂ Θ₁ Θ₂ : List (Fin ms.length)}
    (hΓ : Γ₁ = Γ₂) (hΘ : Θ₁ = Θ₂)
    (C : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) Γ₁ Θ₁)
    (idx : ℕ) (R : Tables (sortKeyLens ks) (castCircuit hΓ hΘ C))
    (A : Env (Label (sortModuli ms) (sortKeyLens ks)) Γ₂) :
    ∃ R' : Tables (sortKeyLens ks) C, tablesToWord R' = tablesToWord R ∧
      labelEnvToWord (BMR16.evaluate (hashAt hash k ms ks) (bmrTweak k) idx
        (castCircuit hΓ hΘ C) R A) =
        labelEnvToWord (BMR16.evaluate (hashAt hash k ms ks) (bmrTweak k) idx C R'
          (castLabelEnv hΓ.symm A)) := by
  cases hΓ; cases hΘ; exact ⟨R, rfl, rfl⟩

private theorem foldl_evalShapeStep_kind0 {hash : List Bool → List Bool → List Bool} {k : ℕ}
    {ms ks : List ℕ} {sorts : List ℕ} {hs : ∀ s ∈ sorts, s < ms.length}
    {g : WordBMRGate} {gs : List WordBMRGate} {hg : gatesOk ms sorts (g :: gs) = true}
    {outs : List ℕ} {ho : ∀ r ∈ outs, r < ((g :: gs).foldl stepGateSorts sorts).length}
    (h0 : g.kind = 0)
    (R : Tables (sortKeyLens ks) (toTypedCircuitFrom ms sorts hs (g :: gs) hg outs ho))
    (A : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts hs))
    (idx : ℕ) :
    let hga := gatesOk_head hg
    let hgs := gatesOk_tail hg
    let hs' := stepGateSorts_mem_lt hs hga
    let nextC := toTypedCircuitFrom ms (stepGateSorts sorts g) hs' gs hgs outs
      (foldl_stepGateSorts_tail_lt ho)
    ∃ (R' : Tables (sortKeyLens ks) nextC)
      (A' : Env (Label (sortModuli ms) (sortKeyLens ks))
        (toTypedSorts ms (stepGateSorts sorts g) hs')),
      evalShapeStep hash k ms ks (idx, sorts, tablesToWord R, labelEnvToWord A) g.toShape =
        (idx + 1, stepGateSorts sorts g, tablesToWord R', labelEnvToWord A') ∧
      labelEnvToWord (BMR16.evaluate (hashAt hash k ms ks) (bmrTweak k) idx
          (toTypedCircuitFrom ms sorts hs (g :: gs) hg outs ho) R A) =
        labelEnvToWord (BMR16.evaluate (hashAt hash k ms ks) (bmrTweak k) (idx + 1)
          nextC R' A') := by
  intro hga hgs hs' nextC
  let nextC' := castCircuit (toTypedSorts_stepGateSorts hs hga) (toTypedOutSorts_tail hs hg ho)
    nextC
  let outIdx : Fin ms.length := ⟨gateOutSort sorts g, admissibleGate_gateOutSort_lt hs hga⟩
  let hadm := admissibleGate_kind0 h0 hga
  let j : Fin ms.length := ⟨g.targetSort, hadm.1⟩
  have heq : outIdx = j :=
    Fin.ext (by dsimp only [outIdx, j, gateOutSort]; simp [show g.kind ≠ 1 by omega])
  let R₀ := castTables (toTypedCircuitFrom_cons_kind0 h0) R
  let val₀ := ((toTypedArgs ms sorts hs j g.args hadm.2).map A.get).sum
  have hev := evaluate_mkAddCircuit (hash := hash) (k := k) heq
    (toTypedArgs ms sorts hs j g.args hadm.2) nextC' idx R₀ A
  obtain ⟨R', hR', hce⟩ := evaluate_castCircuit (hash := hash) (k := k)
    (toTypedSorts_stepGateSorts hs hga) (toTypedOutSorts_tail hs hg ho)
    nextC (idx + 1) (unpackAddTables heq R₀) (Env.cons (castLabel heq.symm val₀) A)
  refine ⟨R', castLabelEnv (toTypedSorts_stepGateSorts hs hga).symm
    (Env.cons (castLabel heq.symm val₀) A), ?_,
    (congrArg labelEnvToWord ((evaluate_castTables _ idx R A).symm.trans hev.2)).trans hce⟩
  have h01 : (0 = 1) = False := by decide
  have hadd : sumModVec (sortModAt ms g.targetSort) (sortKeyLenAt ks g.targetSort)
      (g.args.map fun r => (labelEnvToWord A).getD r []) = labelToWord j val₀ :=
    evalShapeStep_add_eq A j g.args hadm.2
  have htbl : tablesToWord R₀ = tablesToWord R' := hev.1.trans hR'.symm
  dsimp only [evalShapeStep, WordBMRGate.toShape]
  simp only [h0, ↓reduceIte, h01, stepShapeSorts, shapeGateOutSort]
  rw [hadd, labelEnvToWord_castLabelEnv_cons,
    ← tablesToWord_castTables (toTypedCircuitFrom_cons_kind0 h0) R,
    show tablesToWord (castTables (toTypedCircuitFrom_cons_kind0 h0) R) =
      tablesToWord R' from htbl]
  simp only [stepGateSorts, gateOutSort, h0, h01, ↓reduceIte]

private theorem foldl_evalShapeStep_kind1 {hash : List Bool → List Bool → List Bool} {k : ℕ}
    {ms ks : List ℕ} {sorts : List ℕ} {hs : ∀ s ∈ sorts, s < ms.length}
    {g : WordBMRGate} {gs : List WordBMRGate} {hg : gatesOk ms sorts (g :: gs) = true}
    {outs : List ℕ} {ho : ∀ r ∈ outs, r < ((g :: gs).foldl stepGateSorts sorts).length}
    (h0 : g.kind ≠ 0) (h1 : g.kind = 1)
    (R : Tables (sortKeyLens ks) (toTypedCircuitFrom ms sorts hs (g :: gs) hg outs ho))
    (A : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts hs))
    (idx : ℕ) :
    let hga := gatesOk_head hg
    let hgs := gatesOk_tail hg
    let hs' := stepGateSorts_mem_lt hs hga
    let nextC := toTypedCircuitFrom ms (stepGateSorts sorts g) hs' gs hgs outs
      (foldl_stepGateSorts_tail_lt ho)
    ∃ (R' : Tables (sortKeyLens ks) nextC)
      (A' : Env (Label (sortModuli ms) (sortKeyLens ks))
        (toTypedSorts ms (stepGateSorts sorts g) hs')),
      evalShapeStep hash k ms ks (idx, sorts, tablesToWord R, labelEnvToWord A) g.toShape =
        (idx + 1, stepGateSorts sorts g, tablesToWord R', labelEnvToWord A') ∧
      labelEnvToWord (BMR16.evaluate (hashAt hash k ms ks) (bmrTweak k) idx
          (toTypedCircuitFrom ms sorts hs (g :: gs) hg outs ho) R A) =
        labelEnvToWord (BMR16.evaluate (hashAt hash k ms ks) (bmrTweak k) (idx + 1)
          nextC R' A') := by
  intro hga hgs hs' nextC
  let nextC' := castCircuit (toTypedSorts_stepGateSorts hs hga) (toTypedOutSorts_tail hs hg ho)
    nextC
  let outIdx : Fin ms.length := ⟨gateOutSort sorts g, admissibleGate_gateOutSort_lt hs hga⟩
  let hadm := admissibleGate_kind1 h0 h1 hga
  let j : Fin ms.length := ⟨sorts.getD g.arg 0, hs _ (list_getD_mem sorts hadm.1 0)⟩
  have heq : outIdx = j := Fin.ext (by dsimp only [outIdx, j, gateOutSort]; simp [h1])
  let R₁ := castTables (toTypedCircuitFrom_cons_kind1 h0 h1) R
  let val₁ : Label (sortModuli ms) (sortKeyLens ks) j :=
    (g.coeff : ZMod (sortModuli ms j)) • A.get (toTypedRefRaw ms sorts hs g.arg hadm.1)
  have hev := evaluate_mkMulCircuit (hash := hash) (k := k) heq
    (g.coeff : ZMod (sortModuli ms j)) (toTypedRefRaw ms sorts hs g.arg hadm.1)
    nextC' idx R₁ A
  obtain ⟨R', hR', hce⟩ := evaluate_castCircuit (hash := hash) (k := k)
    (toTypedSorts_stepGateSorts hs hga) (toTypedOutSorts_tail hs hg ho)
    nextC (idx + 1) (unpackMulTables heq R₁) (Env.cons (castLabel heq.symm val₁) A)
  refine ⟨R', castLabelEnv (toTypedSorts_stepGateSorts hs hga).symm
    (Env.cons (castLabel heq.symm val₁) A), ?_,
    (congrArg labelEnvToWord ((evaluate_castTables _ idx R A).symm.trans hev.2)).trans hce⟩
  have htbl : tablesToWord R₁ = tablesToWord R' := hev.1.trans hR'.symm
  dsimp only [evalShapeStep, WordBMRGate.toShape]
  simp only [h0, ↓reduceIte]
  simp only [h1, ↓reduceIte, stepShapeSorts, shapeGateOutSort]
  rw [labelEnvToWord_castLabelEnv_cons,
    ← tablesToWord_castTables (toTypedCircuitFrom_cons_kind1 h0 h1) R,
    show tablesToWord (castTables (toTypedCircuitFrom_cons_kind1 h0 h1) R) =
      tablesToWord R' from htbl]
  simp only [stepGateSorts, gateOutSort, h1, ↓reduceIte]
  dsimp only [val₁]
  rw [getD_labelEnvToWord A g.arg hadm.1, labelToWord_smul, ZMod.val_natCast,
    sortModuli_eq, Nat.mod_eq_of_lt hadm.2]
  rfl

private theorem foldl_evalShapeStep_kind2 {hash : List Bool → List Bool → List Bool} {k : ℕ}
    {ms ks : List ℕ} {sorts : List ℕ} {hs : ∀ s ∈ sorts, s < ms.length}
    {g : WordBMRGate} {gs : List WordBMRGate} {hg : gatesOk ms sorts (g :: gs) = true}
    {outs : List ℕ} {ho : ∀ r ∈ outs, r < ((g :: gs).foldl stepGateSorts sorts).length}
    (h0 : g.kind ≠ 0) (h1 : g.kind ≠ 1)
    (R : Tables (sortKeyLens ks) (toTypedCircuitFrom ms sorts hs (g :: gs) hg outs ho))
    (A : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts hs))
    (idx : ℕ) :
    let hga := gatesOk_head hg
    let hgs := gatesOk_tail hg
    let hs' := stepGateSorts_mem_lt hs hga
    let nextC := toTypedCircuitFrom ms (stepGateSorts sorts g) hs' gs hgs outs
      (foldl_stepGateSorts_tail_lt ho)
    ∃ (R' : Tables (sortKeyLens ks) nextC)
      (A' : Env (Label (sortModuli ms) (sortKeyLens ks))
        (toTypedSorts ms (stepGateSorts sorts g) hs')),
      evalShapeStep hash k ms ks (idx, sorts, tablesToWord R, labelEnvToWord A) g.toShape =
        (idx + 1, stepGateSorts sorts g, tablesToWord R', labelEnvToWord A') ∧
      labelEnvToWord (BMR16.evaluate (hashAt hash k ms ks) (bmrTweak k) idx
          (toTypedCircuitFrom ms sorts hs (g :: gs) hg outs ho) R A) =
        labelEnvToWord (BMR16.evaluate (hashAt hash k ms ks) (bmrTweak k) (idx + 1)
          nextC R' A') := by
  intro hga hgs hs' nextC
  let nextC' := castCircuit (toTypedSorts_stepGateSorts hs hga) (toTypedOutSorts_tail hs hg ho)
    nextC
  let outIdx : Fin ms.length := ⟨gateOutSort sorts g, admissibleGate_gateOutSort_lt hs hga⟩
  let hadm := admissibleGate_kind2 h0 h1 hga
  let j : Fin ms.length := ⟨sorts.getD g.arg 0, hs _ (list_getD_mem sorts hadm.2.1 0)⟩
  let i' : Fin ms.length := ⟨g.targetSort, hadm.2.2.1⟩
  have heq : outIdx = i' := Fin.ext (by dsimp only [outIdx, i', gateOutSort]; simp [h1])
  let R₂ := castTables (toTypedCircuitFrom_cons_kind2 h0 h1) R
  let val₂ : Label (sortModuli ms) (sortKeyLens ks) i' :=
    BMR16.row (unpackProjTables heq R₂).1
      (A.get (toTypedRefRaw ms sorts hs g.arg hadm.2.1)).2 -
      hashAt hash k ms ks (bmrTweak k idx) j
        (A.get (toTypedRefRaw ms sorts hs g.arg hadm.2.1)) i'
  have hev := evaluate_mkProjCircuit (hash := hash) (k := k) heq
    (toTypedRefRaw ms sorts hs g.arg hadm.2.1) (toTypedProj ms j i' g.projTable)
    nextC' idx R₂ A
  obtain ⟨R', hR', hce⟩ := evaluate_castCircuit (hash := hash) (k := k)
    (toTypedSorts_stepGateSorts hs hga) (toTypedOutSorts_tail hs hg ho)
    nextC (idx + 1) (unpackProjTables heq R₂).2 (Env.cons (castLabel heq.symm val₂) A)
  refine ⟨R', castLabelEnv (toTypedSorts_stepGateSorts hs hga).symm
    (Env.cons (castLabel heq.symm val₂) A), ?_,
    (congrArg labelEnvToWord ((evaluate_castTables _ idx R A).symm.trans hev.2)).trans hce⟩
  have hW := getD_labelEnvToWord A g.arg hadm.2.1
  have hc : ((labelEnvToWord A).getD g.arg []).getD (sortKeyLenAt ks j.val) 0 =
      (A.get (toTypedRefRaw ms sorts hs g.arg hadm.2.1)).2.val := by
    rw [hW, labelToWord, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by dsimp only [j]; simp [sortKeyLens])]
    dsimp only [j]; simp [sortKeyLens]
  have hh := labelToWord_hashAt (hash := hash) (k := k) (bmrTweak k idx) j i'
    (A.get (toTypedRefRaw ms sorts hs g.arg hadm.2.1))
  dsimp only [j, i'] at hh
  dsimp only [evalShapeStep, WordBMRGate.toShape]
  simp only [h0, ↓reduceIte]
  simp only [h1, ↓reduceIte, stepShapeSorts, shapeGateOutSort]
  rw [← tablesToWord_castTables (toTypedCircuitFrom_cons_kind2 h0 h1) R]
  have htbl : tablesToWord (castTables (toTypedCircuitFrom_cons_kind2 (hg := hg) (ho := ho)
      h0 h1) R) = _ := hev.1
  rw [htbl, hR', List.headD_cons, List.tail_cons, labelEnvToWord_castLabelEnv_cons, hc, hW,
    rowWord_eq _ _ (unpackProjTables heq R₂).1, ← list_ofFn_bmrTweak k idx, ← hh]
  dsimp only [val₂]
  have hsmod : ∀ x y,
      subModVec (sortModAt ms g.targetSort) (sortKeyLenAt ks g.targetSort) x y =
        subModVec (sortModuli ms i') (sortKeyLens ks i') x y :=
    fun x y => congrArg₂ (fun m l => subModVec m l x y) (sortModuli_eq ms i').symm rfl
  rw [labelToWord_sub i', hsmod]
  simp only [stepGateSorts, gateOutSort, h1, ↓reduceIte]
  rfl

private theorem foldl_evalShapeStep_step {hash : List Bool → List Bool → List Bool} {k : ℕ}
    {ms ks : List ℕ} {sorts : List ℕ} {hs : ∀ s ∈ sorts, s < ms.length}
    {g : WordBMRGate} {gs : List WordBMRGate} {hg : gatesOk ms sorts (g :: gs) = true}
    {outs : List ℕ} {ho : ∀ r ∈ outs, r < ((g :: gs).foldl stepGateSorts sorts).length}
    (R : Tables (sortKeyLens ks) (toTypedCircuitFrom ms sorts hs (g :: gs) hg outs ho))
    (A : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts hs))
    (idx : ℕ) :
    let hga := gatesOk_head hg
    let hgs := gatesOk_tail hg
    let hs' := stepGateSorts_mem_lt hs hga
    let nextC := toTypedCircuitFrom ms (stepGateSorts sorts g) hs' gs hgs outs
      (foldl_stepGateSorts_tail_lt ho)
    ∃ (R' : Tables (sortKeyLens ks) nextC)
      (A' : Env (Label (sortModuli ms) (sortKeyLens ks))
        (toTypedSorts ms (stepGateSorts sorts g) hs')),
      evalShapeStep hash k ms ks (idx, sorts, tablesToWord R, labelEnvToWord A) g.toShape =
        (idx + 1, stepGateSorts sorts g, tablesToWord R', labelEnvToWord A') ∧
      labelEnvToWord (BMR16.evaluate (hashAt hash k ms ks) (bmrTweak k) idx
          (toTypedCircuitFrom ms sorts hs (g :: gs) hg outs ho) R A) =
        labelEnvToWord (BMR16.evaluate (hashAt hash k ms ks) (bmrTweak k) (idx + 1)
          nextC R' A') := by
  by_cases h0 : g.kind = 0
  · exact foldl_evalShapeStep_kind0 h0 R A idx
  · by_cases h1 : g.kind = 1
    · exact foldl_evalShapeStep_kind1 h0 h1 R A idx
    · exact foldl_evalShapeStep_kind2 h0 h1 R A idx

private theorem foldl_evalShapeStep_cons (hash : List Bool → List Bool → List Bool) (k : ℕ)
    (ms ks : List ℕ) (g : WordBMRShapeGate) (gs : List WordBMRShapeGate)
    (st : ℕ × List ℕ × List (List (List ℕ)) × List (List ℕ)) :
    (g :: gs).foldl (evalShapeStep hash k ms ks) st =
      gs.foldl (evalShapeStep hash k ms ks) (evalShapeStep hash k ms ks st g) := rfl

private theorem foldl_evalShapeStep_eq {hash : List Bool → List Bool → List Bool} {k : ℕ}
    {ms ks : List ℕ} :
    ∀ (gates : List WordBMRGate) (sorts : List ℕ) (hs : ∀ s ∈ sorts, s < ms.length)
      (hg : gatesOk ms sorts gates = true) (outs : List ℕ)
      (ho : ∀ r ∈ outs, r < (gates.foldl stepGateSorts sorts).length)
      (R : Tables (sortKeyLens ks)
        (toTypedCircuitFrom ms sorts hs gates hg outs ho))
      (A : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts hs))
      (idx : ℕ),
    let C := toTypedCircuitFrom ms sorts hs gates hg outs ho
    let fin := (gates.map WordBMRGate.toShape).foldl (evalShapeStep hash k ms ks)
      (idx, sorts, tablesToWord R, labelEnvToWord A)
    let res := BMR16.evaluate (hashAt hash k ms ks) (bmrTweak k) idx C R A
    fin.2.1 = gates.foldl stepGateSorts sorts ∧
      outs.map (fun r => fin.2.2.2.getD r []) = labelEnvToWord res := by
  intro gates
  induction gates with
  | nil =>
    intro sorts hs hg outs ho R A idx
    refine ⟨rfl, ?_⟩
    simpa [BMR16.evaluate, toTypedCircuitFrom] using (labelEnvToWord_gather A outs ho).symm
  | cons g gs ih =>
    intro sorts hs hg outs ho R A idx
    obtain ⟨R', A', hstep, hev⟩ := foldl_evalShapeStep_step (hash := hash) (k := k) R A idx
    have ih' := ih (stepGateSorts sorts g) _ _ outs (foldl_stepGateSorts_tail_lt ho) R' A' (idx + 1)
    rw [List.map_cons, foldl_evalShapeStep_cons]
    refine ⟨by rw [hstep]; exact ih'.1, ?_⟩
    rw [hstep]
    exact ih'.2.trans hev.symm

theorem simulateWithWord_eq {hash : List Bool → List Bool → List Bool} {k : ℕ}
    {ms ks : List ℕ} (ch : BMRChallenge)
    (hadm : (admissibleGates ms ch.circuit.inputSorts ch.circuit.gates).1 = true)
    (hinp : admissibleInput ms ch.circuit.inputSorts ch.input = true)
    (ho : ∀ r ∈ ch.circuit.outputs,
      r < (ch.circuit.gates.foldl stepGateSorts ch.circuit.inputSorts).length)
    (A : Env (Label (sortModuli ms) (sortKeyLens ks))
      (toTypedSorts ms ch.circuit.inputSorts
        ((admissibleGates_spec ms ch.circuit.inputSorts ch.circuit.gates).mp hadm).1))
    (R : Tables (sortKeyLens ks) (toTypedCircuitFrom ms ch.circuit.inputSorts
      ((admissibleGates_spec ms ch.circuit.inputSorts ch.circuit.gates).mp hadm).1
      ch.circuit.gates ((admissibleGates_spec ms ch.circuit.inputSorts ch.circuit.gates).mp hadm).2
      ch.circuit.outputs ho)) :
    let hs := ((admissibleGates_spec ms ch.circuit.inputSorts ch.circuit.gates).mp hadm).1
    let hg := ((admissibleGates_spec ms ch.circuit.inputSorts ch.circuit.gates).mp hadm).2
    let C := toTypedCircuitFrom ms ch.circuit.inputSorts hs
      ch.circuit.gates hg ch.circuit.outputs ho
    let x := wordToResidueEnv ms ch.circuit.inputSorts hs ch.input
    let out := evalShapeState hash k ms ks ch.circuit.shape (tablesToWord R) (labelEnvToWord A)
    (⟨tablesToWord R, labelEnvToWord A,
        decodeWord ms ks out.1 out.2 (evalOutputsWord ms ch)⟩ : BMRView) =
      viewToWord ms ks
        (BMR16.simulateWith (hashAt hash k ms ks) (bmrTweak k) C (C.eval x) A R) := by
  intro hs hg C x out
  have hfold := foldl_evalShapeStep_eq (hash := hash) (k := k) ch.circuit.gates
    ch.circuit.inputSorts hs hg ch.circuit.outputs ho R A 0
  have hev := evalOutputsWord_eq ch hadm hinp ho
  dsimp only [out, evalShapeState, WordBMRCircuit.shape, BMR16.simulateWith, viewToWord]
  rw [hev, hfold.1, hfold.2, decodeWord_eq]

private def projPairsRec (sorts : List ℕ) : List WordBMRShapeGate → List (ℕ × ℕ)
  | [] => []
  | g :: gs =>
    if g.kind = 2 then
      (sorts.getD g.arg 0, g.targetSort) :: projPairsRec (stepShapeSorts sorts g) gs
    else projPairsRec (stepShapeSorts sorts g) gs

private theorem projSortPairs_eq_rec (sorts : List ℕ) (gates : List WordBMRShapeGate) :
    projSortPairs sorts gates = projPairsRec sorts gates := by
  have hgen : ∀ acc, (gates.foldl (fun st g =>
      (stepShapeSorts st.1 g,
        if g.kind = 2 then (st.1.getD g.arg 0, g.targetSort) :: st.2 else st.2))
      (sorts, acc)).2.reverse = acc.reverse ++ projPairsRec sorts gates := by
    induction gates generalizing sorts with
    | nil => intro acc; simp [projPairsRec]
    | cons g gs ih =>
      intro acc
      simp only [List.foldl_cons, projPairsRec]
      split_ifs
      · rw [ih]; simp [List.reverse_cons, List.append_assoc]
      · exact ih (stepShapeSorts sorts g) acc
  simpa [projSortPairs] using hgen []

end TypedBridge

section GamesAndCloseness

private noncomputable def idealRes (m : ℕ) [NeZero m] : PMF ℕ :=
  (PMF.uniformOfFintype (ZMod m)).map ZMod.val

private theorem idealRes_congr {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (h : m₁ = m₂) :
    idealRes m₁ = idealRes m₂ := by
  subst h; rfl

private theorem closeTo_idealRes_sampleRes (k m : ℕ) (hm : 0 < m) :
    CloseTo (@idealRes m ⟨hm.ne'⟩) (ProbComp.eval (sampleRes k m)) (1 / 2 ^ k) := by
  have : NeZero m := ⟨hm.ne'⟩
  have heq : ProbComp.eval (sampleRes k m) =
      ((ProbComp.eval (ProbComp.sampleModNat (k + m) m)).map (Nat.cast : ℕ → ZMod m)).map
        ZMod.val := by
    simp only [sampleRes, ProbComp.eval_map, PMF.map_comp]
    rw [ProbComp.eval_sampleModNat, PMF.map_comp, PMF.map_comp]
    congr 1; ext x
    have hx : x.val % m < m := Nat.mod_lt _ hm
    simp [Function.comp_def, min_eq_left hx.le, ZMod.val_natCast, Nat.mod_eq_of_lt hx]
  rw [heq]
  refine ((closeTo_uniform_sampleModNat (k + m) m).map ZMod.val).mono ?_
  have hm_pow : (m : ℝ≥0∞) ≤ 2 ^ m := by
    exact_mod_cast (Nat.lt_pow_self (by omega : 1 < 2)).le
  have hk0 : ((2 : ℝ≥0∞) ^ k) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hkt : ((2 : ℝ≥0∞) ^ k) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have hm0 : ((2 : ℝ≥0∞) ^ m) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hmt : ((2 : ℝ≥0∞) ^ m) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  rw [pow_add, one_div]
  calc (m : ℝ≥0∞) / (2 ^ k * 2 ^ m)
      = (2 ^ k)⁻¹ * ((m : ℝ≥0∞) / 2 ^ m) := by
          rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hk0) (Or.inl hkt),
            mul_left_comm, ← div_eq_mul_inv]
    _ ≤ (2 ^ k)⁻¹ * 1 := by
          gcongr
          rw [ENNReal.div_le_iff hm0 hmt, one_mul]
          exact hm_pow
    _ = (2 ^ k)⁻¹ := mul_one _

private noncomputable def pmfReplicate {α : Type} : ℕ → PMF α → PMF (List α)
  | 0, _ => pure []
  | n + 1, p => p.bind fun x => (pmfReplicate n p).map (x :: ·)

private theorem eval_replicate_eq {α : Type} (n : ℕ) (p : ProbComp α) :
    ProbComp.eval (OracleComp.replicate n p) = pmfReplicate n (ProbComp.eval p) := by
  induction n with
  | zero => simp [pmfReplicate]
  | succ n ih =>
    simp only [OracleComp.replicate_succ, ProbComp.eval_bind, ProbComp.eval_map, ih, pmfReplicate]

private theorem closeTo_pmfReplicate {α : Type} (n : ℕ) {p q : PMF α} {δ : ℝ≥0∞}
    (h : CloseTo p q δ) : CloseTo (pmfReplicate n p) (pmfReplicate n q) (n * δ) := by
  induction n with
  | zero => simp only [pmfReplicate, Nat.cast_zero, zero_mul, CloseTo.refl]
  | succ n ih =>
    simp only [pmfReplicate, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm (n * δ) δ]
    exact h.bind fun _ _ => ih.map _

private noncomputable def pmfMapM {α β : Type} (f : α → PMF β) : List α → PMF (List β)
  | [] => pure []
  | a :: as => (f a).bind fun b => (pmfMapM f as).map (b :: ·)

private theorem eval_mapM_eq {α β : Type} (f : α → ProbComp β) (l : List α) :
    ProbComp.eval (l.mapM f) = pmfMapM (fun a => ProbComp.eval (f a)) l := by
  induction l with
  | nil => simp [pmfMapM]
  | cons a as ih =>
    simp only [List.mapM_cons, ProbComp.eval_bind, ih, pmfMapM]
    rfl

private theorem closeTo_pmfMapM {α β : Type} {f g : α → PMF β} {d : α → ℝ≥0∞} (l : List α)
    (h : ∀ a ∈ l, CloseTo (f a) (g a) (d a)) :
    CloseTo (pmfMapM f l) (pmfMapM g l) (l.map d).sum := by
  induction l with
  | nil => simp [pmfMapM]
  | cons a as ih =>
    simp only [pmfMapM, List.map_cons, List.sum_cons]
    exact (h a (by simp)).bind fun _ _ => (ih fun b hb => h b (by simp [hb])).map _

private theorem list_map_div_two_pow {α : Type} (f : α → ℕ) (l : List α) (k : ℕ) :
    (l.map fun a => ((f a : ℝ≥0∞) / 2 ^ k)).sum = ((l.map f).sum : ℝ≥0∞) / 2 ^ k := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih, Nat.cast_add, ENNReal.add_div]

private noncomputable def idealLabelWord (m len : ℕ) [NeZero m] : PMF (List ℕ) :=
  (pmfReplicate len (idealRes m)).bind fun key =>
    (idealRes m).map fun col => key ++ [col]

private theorem idealLabelWord_congr {m₁ m₂ len : ℕ} [NeZero m₁] [NeZero m₂] (h : m₁ = m₂) :
    idealLabelWord m₁ len = idealLabelWord m₂ len := by
  subst h; rfl

private noncomputable def idealInputLabels (ms ks sorts : List ℕ) : PMF (List (List ℕ)) :=
  pmfMapM (fun s => @idealLabelWord (sortModAt ms s) (sortKeyLenAt ks s)
    ⟨sortModAt_ne_zero ms s⟩) sorts

private noncomputable def idealOffsets (ms ks : List ℕ) : PMF (List (List ℕ)) :=
  pmfMapM (fun i => pmfReplicate (sortKeyLenAt ks i)
    (@idealRes (sortModAt ms i) ⟨sortModAt_ne_zero ms i⟩)) (List.range ms.length)

private noncomputable def idealSimTables (ms ks : List ℕ) (pairs : List (ℕ × ℕ)) :
    PMF (List (List (List ℕ))) :=
  pmfMapM (fun p => pmfReplicate (sortModAt ms p.1 - 1)
    (@idealLabelWord (sortModAt ms p.2) (sortKeyLenAt ks p.2)
      ⟨sortModAt_ne_zero ms p.2⟩)) pairs

private theorem closeTo_idealLabelWord_sampleLabelWord (k m len : ℕ) (hm : 0 < m) :
    CloseTo (@idealLabelWord m len ⟨hm.ne'⟩) (ProbComp.eval (sampleLabelWord k m len))
      (((len + 1 : ℕ) : ℝ≥0∞) / 2 ^ k) := by
  have : NeZero m := ⟨hm.ne'⟩
  have hev : ProbComp.eval (sampleLabelWord k m len) =
      (pmfReplicate len (ProbComp.eval (sampleRes k m))).bind fun key =>
        (ProbComp.eval (sampleRes k m)).map fun col => key ++ [col] := by
    simp [sampleLabelWord, eval_replicate_eq]
  rw [hev]
  have h1 := closeTo_pmfReplicate len (closeTo_idealRes_sampleRes k m hm)
  have h2 := closeTo_idealRes_sampleRes k m hm
  refine (h1.bind fun _ _ => h2.map _).mono ?_
  rw [Nat.cast_add, Nat.cast_one, ENNReal.add_div, mul_one_div]

private theorem closeTo_idealInputLabels_sampleInputLabels (k : ℕ) (ms ks sorts : List ℕ) :
    CloseTo (idealInputLabels ms ks sorts) (ProbComp.eval (sampleInputLabels k ms ks sorts))
      (((sorts.map fun s => sortKeyLenAt ks s + 1).sum : ℕ) / 2 ^ k) := by
  rw [sampleInputLabels, eval_mapM_eq]
  refine (closeTo_pmfMapM sorts fun s _ =>
    closeTo_idealLabelWord_sampleLabelWord k (sortModAt ms s) (sortKeyLenAt ks s)
      (sortModAt_pos ms s)).mono ?_
  rw [list_map_div_two_pow]

private theorem closeTo_idealOffsets_sampleOffsets (k : ℕ) (ms ks : List ℕ) :
    CloseTo (idealOffsets ms ks) (ProbComp.eval (sampleOffsets k ms ks))
      ((((List.range ms.length).map fun i => sortKeyLenAt ks i).sum : ℕ) / 2 ^ k) := by
  rw [sampleOffsets, eval_mapM_eq]
  refine (closeTo_pmfMapM (List.range ms.length) fun i _ => by
    rw [eval_replicate_eq]
    exact closeTo_pmfReplicate _ (closeTo_idealRes_sampleRes k (sortModAt ms i)
      (sortModAt_pos ms i))).mono ?_
  simp only [mul_one_div]
  rw [list_map_div_two_pow]

private theorem closeTo_idealSimTables_sampleSimTables (k : ℕ) (ms ks : List ℕ)
    (pairs : List (ℕ × ℕ)) :
    CloseTo (idealSimTables ms ks pairs) (ProbComp.eval (sampleSimTables k ms ks pairs))
      (((pairs.map fun p => (sortModAt ms p.1 - 1) * (sortKeyLenAt ks p.2 + 1)).sum : ℕ) /
        2 ^ k) := by
  rw [sampleSimTables, eval_mapM_eq]
  refine (closeTo_pmfMapM pairs fun p _ => by
    rw [eval_replicate_eq]
    exact closeTo_pmfReplicate _ (closeTo_idealLabelWord_sampleLabelWord k (sortModAt ms p.2)
      (sortKeyLenAt ks p.2) (sortModAt_pos ms p.2))).mono ?_
  have hmul (p : ℕ × ℕ) : ↑(sortModAt ms p.1 - 1) * (↑(sortKeyLenAt ks p.2 + 1) / (2 : ℝ≥0∞) ^ k) =
      ↑((sortModAt ms p.1 - 1) * (sortKeyLenAt ks p.2 + 1)) / 2 ^ k := by
    rw [Nat.cast_mul, mul_div_assoc]
  simp only [hmul, list_map_div_two_pow, le_rfl]

private theorem uniformOfFintype_unique_map {α β : Type} [Fintype α] [Unique α] (f : α → β) :
    (PMF.uniformOfFintype α).map f = PMF.pure (f default) := by
  ext b
  rw [PMF.map_apply, tsum_eq_single default]
  · simp [PMF.uniformOfFintype_apply, Fintype.card_unique]
  · intro a ha; exact absurd (Subsingleton.elim a default) ha

private theorem map_pmfReplicate_fin {n m : ℕ} [NeZero m] :
    (PMF.uniformOfFintype (Fin n → ZMod m)).map
        (fun f => List.ofFn fun r : Fin n => (f r).val) =
      pmfReplicate n (idealRes m) := by
  induction n with
  | zero =>
    rw [uniformOfFintype_unique_map]
    simp [pmfReplicate, List.ofFn_zero]
  | succ n ih =>
    let e : ZMod m × (Fin n → ZMod m) ≃ (Fin (n + 1) → ZMod m) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, Fin.tail f)
        left_inv := fun p => by ext <;> simp
        right_inv := fun f => Fin.cons_self_tail f }
    rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv e, PMF.map_comp,
      ← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def, List.ofFn_succ, e, Equiv.coe_fn_mk,
      Fin.cons_zero, Fin.cons_succ, pmfReplicate]
    rw [show (idealRes m).bind (fun x => (pmfReplicate n (idealRes m)).map (x :: ·)) =
        ((PMF.uniformOfFintype (ZMod m)).map ZMod.val).bind
          (fun x => (pmfReplicate n (idealRes m)).map (x :: ·)) from rfl, PMF.bind_map]
    congr 1; funext x
    dsimp only [Function.comp_def]
    rw [← ih, PMF.map_comp]
    rfl

private theorem map_labelToWord_uniform {ms ks : List ℕ} (i : Fin ms.length) :
    (PMF.uniformOfFintype (Label (sortModuli ms) (sortKeyLens ks) i)).map (labelToWord i) =
      @idealLabelWord (sortModAt ms i.val) (sortKeyLenAt ks i.val)
        ⟨sortModAt_ne_zero ms i.val⟩ := by
  have : NeZero (sortModAt ms i.val) := ⟨sortModAt_ne_zero ms i.val⟩
  rw [← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def]
  have h1 := map_pmfReplicate_fin (n := sortKeyLens ks i) (m := sortModuli ms i)
  have hbind : ((PMF.uniformOfFintype (Fin (sortKeyLens ks i) → ZMod (sortModuli ms i))).bind
      fun key => (PMF.uniformOfFintype (ZMod (sortModuli ms i))).map
        fun col => labelToWord i (key, col)) =
      idealLabelWord (sortModuli ms i) (sortKeyLens ks i) := by
    dsimp only [idealLabelWord]
    rw [← h1, PMF.bind_map]
    simp only [Function.comp_def]
    congr 1; funext key
    dsimp only [idealRes]
    rw [PMF.map_comp]
    rfl
  rw [hbind]
  exact idealLabelWord_congr (sortModuli_eq ms i)

private theorem idealInputLabels_cons (ms ks : List ℕ) (s : ℕ) (ss : List ℕ) :
    idealInputLabels ms ks (s :: ss) =
      (@idealLabelWord (sortModAt ms s) (sortKeyLenAt ks s) ⟨sortModAt_ne_zero ms s⟩).bind
        fun b => (idealInputLabels ms ks ss).map (b :: ·) := rfl

private theorem map_labelEnvToWord_uniform {ms ks : List ℕ}
    (sorts : List ℕ) (hs : ∀ s ∈ sorts, s < ms.length) :
    (PMF.uniformOfFintype
        (Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts hs))).map
        labelEnvToWord =
      idealInputLabels ms ks sorts := by
  induction sorts with
  | nil =>
    let eNil : PUnit ≃
        Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms [] hs) :=
      { toFun := fun _ => ()
        invFun := fun _ => ()
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv eNil, uniformOfFintype_unique_map,
      PMF.pure_map]
    rfl
  | cons s ss ih =>
    let eEnv : Label (sortModuli ms) (sortKeyLens ks) ⟨s, hs s (by simp)⟩ ×
        Env (Label (sortModuli ms) (sortKeyLens ks))
          (toTypedSorts ms ss fun t ht => hs t (by simp [ht])) ≃
        Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms (s :: ss) hs) :=
      { toFun := fun p => p
        invFun := fun E => (E.1, E.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [idealInputLabels_cons, ← Cslib.Probability.PMF.uniformOfFintype_map_equiv eEnv,
      PMF.map_comp, ← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind,
      ← map_labelToWord_uniform ⟨s, hs s (by simp)⟩, PMF.bind_map]
    simp only [PMF.map_comp, Function.comp_def]
    congr 1; funext W
    rw [← ih (fun t ht => hs t (by simp [ht])), PMF.map_comp]
    rfl

private theorem map_fin_pi_ofFn {n : ℕ} (m k : Fin n → ℕ) [∀ i, NeZero (m i)] :
    (PMF.uniformOfFintype (∀ i : Fin n, Fin (k i) → ZMod (m i))).map
        (fun δ => List.ofFn fun i : Fin n => List.ofFn fun r : Fin (k i) => (δ i r).val) =
      pmfMapM (fun i : Fin n => pmfReplicate (k i) (idealRes (m i))) (List.finRange n) := by
  induction n with
  | zero =>
    rw [uniformOfFintype_unique_map]
    simp [pmfMapM, List.ofFn_zero]
  | succ n ih =>
    let e : (Fin (k 0) → ZMod (m 0)) × (∀ i : Fin n, Fin (k i.succ) → ZMod (m i.succ)) ≃
        (∀ i : Fin (n + 1), Fin (k i) → ZMod (m i)) :=
      { toFun := fun p => Fin.cases p.1 p.2
        invFun := fun δ => (δ 0, fun i => δ i.succ)
        left_inv := fun ⟨_, _⟩ => Prod.ext (funext fun _ => rfl)
          (funext fun _ => funext fun _ => rfl)
        right_inv := fun δ => funext fun i => by cases i using Fin.cases <;> rfl }
    rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv e, PMF.map_comp,
      ← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def, List.finRange_succ, pmfMapM, List.ofFn_succ, e,
      Equiv.coe_fn_mk, Fin.cases_zero, Fin.cases_succ]
    rw [← map_pmfReplicate_fin (n := k 0) (m := m 0), PMF.bind_map]
    simp only [Function.comp_def]
    congr 1; funext a
    have hmapM : pmfMapM (fun i : Fin n => pmfReplicate (k i.succ) (idealRes (m i.succ)))
          (List.finRange n) =
        pmfMapM (fun i : Fin (n + 1) => pmfReplicate (k i) (idealRes (m i)))
          (List.map Fin.succ (List.finRange n)) := by
      clear e ih a
      induction List.finRange n with
      | nil => rfl
      | cons x xs ihs => simp [pmfMapM, ihs]
    rw [← hmapM, ← ih (fun i => m i.succ) (fun i => k i.succ), PMF.map_comp]
    rfl

private theorem map_offsetsToWord_uniform (ms ks : List ℕ) :
    (PMF.uniformOfFintype
        (∀ j : Fin ms.length, Fin (sortKeyLens ks j) → ZMod (sortModuli ms j))).map
        (offsetsToWord ms ks) =
      idealOffsets ms ks := by
  have hres := map_fin_pi_ofFn (sortModuli ms) (sortKeyLens ks)
  have heq_map : (fun δ : ∀ i : Fin ms.length, Fin (sortKeyLens ks i) → ZMod (sortModuli ms i) =>
      List.ofFn fun i : Fin ms.length => List.ofFn fun r : Fin (sortKeyLens ks i) =>
        (δ i r).val) = offsetsToWord ms ks := by
    funext δ
    apply List.ext_getElem (by simp [offsetsToWord])
    intro i hi₁ hi₂
    have hi : i < ms.length := by simpa using hi₁
    simp only [offsetsToWord, List.getElem_ofFn, List.getElem_map, List.getElem_range]
    apply List.ext_getElem (by simp [sortKeyLens])
    intro r hr₁ hr₂
    have hr : r < sortKeyLenAt ks i := by simpa [sortKeyLens] using hr₁
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    split_ifs with h
    · exact delta_congr δ (Fin.ext (by simp)) rfl
    · exact absurd ⟨hi, hr⟩ h
  have hcongr (j : Fin ms.length) : pmfReplicate (sortKeyLens ks j) (idealRes (sortModuli ms j)) =
      pmfReplicate (sortKeyLenAt ks j.val)
        (@idealRes (sortModAt ms j.val) ⟨sortModAt_ne_zero ms j.val⟩) := by
    have : NeZero (sortModAt ms j.val) := ⟨sortModAt_ne_zero ms j.val⟩
    exact congrArg (pmfReplicate (sortKeyLens ks j)) (idealRes_congr (sortModuli_eq ms j))
  have hfin : (List.finRange ms.length).map Fin.val = List.range ms.length := by
    apply List.ext_getElem (by simp)
    intro i hi₁ hi₂; simp
  have heq_pmf : pmfMapM (fun j : Fin ms.length => pmfReplicate (sortKeyLens ks j)
      (idealRes (sortModuli ms j))) (List.finRange ms.length) = idealOffsets ms ks := by
    dsimp only [idealOffsets]
    rw [← hfin]
    clear hres heq_map hfin
    induction List.finRange ms.length with
    | nil => rfl
    | cons x xs ih => simp [pmfMapM, hcongr x, ih]
  rwa [heq_map, heq_pmf] at hres

private theorem map_fin_labelFun_uniform {ms ks : List ℕ} (j : Fin ms.length) (n : ℕ) :
    (PMF.uniformOfFintype (Fin n → Label (sortModuli ms) (sortKeyLens ks) j)).map
        (fun f => List.ofFn fun r : Fin n => labelToWord j (f r)) =
      pmfReplicate n (@idealLabelWord (sortModAt ms j.val) (sortKeyLenAt ks j.val)
        ⟨sortModAt_ne_zero ms j.val⟩) := by
  induction n with
  | zero =>
    rw [uniformOfFintype_unique_map]
    simp [pmfReplicate, List.ofFn_zero]
  | succ n ihn =>
    let eFin : Label (sortModuli ms) (sortKeyLens ks) j ×
        (Fin n → Label (sortModuli ms) (sortKeyLens ks) j) ≃
        (Fin (n + 1) → Label (sortModuli ms) (sortKeyLens ks) j) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, Fin.tail f)
        left_inv := fun p => by ext <;> simp
        right_inv := fun f => Fin.cons_self_tail f }
    rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv eFin, PMF.map_comp,
      ← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def, List.ofFn_succ, eFin, Equiv.coe_fn_mk,
      Fin.cons_zero, Fin.cons_succ, pmfReplicate]
    have hstep (L : Label (sortModuli ms) (sortKeyLens ks) j) :
        (PMF.uniformOfFintype (Fin n → Label (sortModuli ms) (sortKeyLens ks) j)).map
          (fun x => labelToWord j L :: List.ofFn fun i => labelToWord j (x i)) =
        (pmfReplicate n (@idealLabelWord (sortModAt ms j.val) (sortKeyLenAt ks j.val)
          ⟨sortModAt_ne_zero ms j.val⟩)).map (labelToWord j L :: ·) := by
      rw [← ihn, PMF.map_comp]
      rfl
    simp only [hstep]
    rw [← map_labelToWord_uniform j, PMF.bind_map]
    rfl

private theorem zmod_natCast_val_lt {m x : ℕ} (h : x < m) : ((x : ZMod m)).val = x := by
  have : NeZero m := ⟨by omega⟩
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt h]

private theorem map_nzModTable_uniform {ms ks : List ℕ} (i j : Fin ms.length) :
    (PMF.uniformOfFintype ({c : ZMod (sortModuli ms i) // c ≠ 0} →
        Label (sortModuli ms) (sortKeyLens ks) j)).map
      (fun R => (List.range (sortModAt ms i.val - 1)).map fun r =>
        if hr : r < sortModAt ms i.val - 1 then
          labelToWord j (R ⟨((r + 1 : ℕ) : ZMod (sortModuli ms i)),
            nzMod_cast_ne_zero (two_le_sortModuli ms i) (by rwa [sortModuli_eq])⟩)
        else []) =
      pmfReplicate (sortModAt ms i.val - 1) (@idealLabelWord (sortModAt ms j.val)
        (sortKeyLenAt ks j.val) ⟨sortModAt_ne_zero ms j.val⟩) := by
  have hm := two_le_sortModAt ms i.val
  let e : (Fin (sortModAt ms i.val - 1) → Label (sortModuli ms) (sortKeyLens ks) j) ≃
      ({c : ZMod (sortModuli ms i) // c ≠ 0} → Label (sortModuli ms) (sortKeyLens ks) j) :=
    { toFun := fun f c => f ⟨c.val.val - 1, by
        have hc0 : c.val.val ≠ 0 :=
          fun h => c.property (ZMod.val_injective _ (by simpa [ZMod.val_zero] using h))
        have hlt : c.val.val < sortModAt ms i.val := by
          rw [← sortModuli_eq ms i]; exact ZMod.val_lt c.val
        omega⟩
      invFun := fun R r => R ⟨((r.val + 1 : ℕ) : ZMod (sortModuli ms i)),
        nzMod_cast_ne_zero (two_le_sortModuli ms i) (by rw [sortModuli_eq]; exact r.isLt)⟩
      left_inv := fun f => funext fun r =>
        congrArg f (Fin.ext (by
          dsimp only [Fin.val_mk]
          rw [zmod_natCast_val_lt (by rw [sortModuli_eq]; omega), Nat.add_sub_cancel]))
      right_inv := fun R => funext fun c => by
        have hc0 : c.val.val ≠ 0 :=
          fun h => c.property (ZMod.val_injective _ (by simpa [ZMod.val_zero] using h))
        refine congrArg R (Subtype.ext ?_)
        simp [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hc0)] }
  rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
  have hf : (fun f : Fin (sortModAt ms i.val - 1) → Label (sortModuli ms) (sortKeyLens ks) j =>
      (List.range (sortModAt ms i.val - 1)).map fun r =>
        if hr : r < sortModAt ms i.val - 1 then
          labelToWord j (e f ⟨((r + 1 : ℕ) : ZMod (sortModuli ms i)),
            nzMod_cast_ne_zero (two_le_sortModuli ms i) (by rwa [sortModuli_eq])⟩)
        else []) =
      fun f => List.ofFn fun r : Fin (sortModAt ms i.val - 1) => labelToWord j (f r) := by
    funext f
    apply List.ext_getElem (by simp)
    intro r hr₁ hr₂
    have hr : r < sortModAt ms i.val - 1 := by simpa using hr₁
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, hr, ↓reduceDIte]
    have hlt : r + 1 < sortModAt ms i.val := by omega
    refine congrArg (labelToWord j) (congrArg f (Fin.ext ?_))
    dsimp only [Fin.val_mk]
    rw [zmod_natCast_val_lt (hlt.trans_eq (sortModuli_eq ms i).symm), Nat.add_sub_cancel]
  dsimp only [Function.comp_def]
  rw [hf]
  exact map_fin_labelFun_uniform j (sortModAt ms i.val - 1)

private theorem map_tablesToWord_mkAdd {ms ks : List ℕ} {Γ Θ : List (Fin ms.length)}
    {i j : Fin ms.length} (h : i = j) (args : List (Ref Γ j))
    (next : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) (i :: Γ) Θ) :
    (PMF.uniformOfFintype (Tables (sortKeyLens ks) (mkAddCircuit h args next))).map tablesToWord =
      (PMF.uniformOfFintype (Tables (sortKeyLens ks) next)).map tablesToWord := by
  cases h
  exact congrArg₂ PMF.map (funext fun R => tablesToWord_add args next R) (by congr 1)

private theorem map_tablesToWord_mkMul {ms ks : List ℕ} {Γ Θ : List (Fin ms.length)}
    {i j : Fin ms.length} (h : i = j) (c : ZMod (sortModuli ms j)) (arg : Ref Γ j)
    (next : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) (i :: Γ) Θ) :
    (PMF.uniformOfFintype (Tables (sortKeyLens ks) (mkMulCircuit h c arg next))).map
        tablesToWord =
      (PMF.uniformOfFintype (Tables (sortKeyLens ks) next)).map tablesToWord := by
  cases h
  exact congrArg₂ PMF.map (funext fun R => tablesToWord_mul c arg next R) (by congr 1)

private theorem map_tablesToWord_mkProj {ms ks : List ℕ} {Γ Θ : List (Fin ms.length)}
    {i i' j : Fin ms.length} (h : i = i') (arg : Ref Γ j)
    (φ : Projection (sortModuli ms) j i')
    (next : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) (i :: Γ) Θ) :
    (PMF.uniformOfFintype (Tables (sortKeyLens ks) (mkProjCircuit h arg φ next))).map
        tablesToWord =
      (PMF.uniformOfFintype (({c : ZMod (sortModuli ms j) // c ≠ 0} →
          Label (sortModuli ms) (sortKeyLens ks) i') × Tables (sortKeyLens ks) next)).map
        fun p => ((List.range (sortModAt ms j.val - 1)).map fun r =>
          if hr : r < sortModAt ms j.val - 1 then
            labelToWord i' (p.1 ⟨((r + 1 : ℕ) : ZMod (sortModuli ms j)),
              nzMod_cast_ne_zero (two_le_sortModuli ms j) (by rwa [sortModuli_eq])⟩)
          else []) :: tablesToWord p.2 := by
  cases h
  exact congrArg₂ PMF.map (funext fun R => tablesToWord_proj arg φ next R) (by congr 1)

private theorem map_tablesToWord_output {ms ks : List ℕ} {Γ Θ : List (Fin ms.length)}
    (o : Env (Ref Γ) Θ) :
    (PMF.uniformOfFintype (Tables (sortKeyLens ks) (.output o))).map tablesToWord =
      PMF.pure [] := by
  let C : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) Γ Θ := .output o
  have hc : Fintype.card (Tables (sortKeyLens ks) C) = 1 := by
    have he : Tables (sortKeyLens ks) C = PUnit := BMR16.Tables.eq_1 _ _ _ o
    exact (Fintype.card_congr (Equiv.cast he)).trans Fintype.card_punit
  obtain ⟨u, hu⟩ := Fintype.card_eq_one_iff.mp hc
  ext y
  rw [PMF.map_apply, tsum_eq_single u]
  · simp [C, PMF.uniformOfFintype_apply, tablesToWord_output, hc]
  · intro x hx; exact absurd (hu x) hx

private theorem map_tablesToWord_congr {ms ks : List ℕ} {Γ Θ : List (Fin ms.length)}
    {C₁ C₂ : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) Γ Θ}
    (hC : C₁ = C₂) :
    (PMF.uniformOfFintype (Tables (sortKeyLens ks) C₁)).map tablesToWord =
      (PMF.uniformOfFintype (Tables (sortKeyLens ks) C₂)).map tablesToWord := by
  cases hC; rfl

private theorem map_tablesToWord_castCircuit {ms ks : List ℕ} {Γ₁ Γ₂ Θ₁ Θ₂ : List (Fin ms.length)}
    (hΓ : Γ₁ = Γ₂) (hΘ : Θ₁ = Θ₂)
    (C : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) Γ₁ Θ₁) :
    (PMF.uniformOfFintype (Tables (sortKeyLens ks) (castCircuit hΓ hΘ C))).map tablesToWord =
      (PMF.uniformOfFintype (Tables (sortKeyLens ks) C)).map tablesToWord := by
  cases hΓ; cases hΘ; rfl

private theorem map_tablesToWord_uniform {ms ks : List ℕ} :
    ∀ (gates : List WordBMRGate) (sorts : List ℕ) (hs : ∀ s ∈ sorts, s < ms.length)
      (hg : gatesOk ms sorts gates = true) (outs : List ℕ)
      (ho : ∀ r ∈ outs, r < (gates.foldl stepGateSorts sorts).length),
    (PMF.uniformOfFintype (Tables (sortKeyLens ks)
        (toTypedCircuitFrom ms sorts hs gates hg outs ho))).map tablesToWord =
      idealSimTables ms ks (projSortPairs sorts (gates.map WordBMRGate.toShape)) := by
  intro gates
  induction gates with
  | nil =>
    intro sorts hs hg outs ho
    have h1 : toTypedCircuitFrom ms sorts hs [] hg outs ho =
        .output (toTypedOutRefs ms sorts hs outs ho) := rfl
    exact (map_tablesToWord_congr h1).trans ((map_tablesToWord_output _).trans
      (by simp [projSortPairs_eq_rec, projPairsRec, idealSimTables, pmfMapM]))
  | cons g gs ih =>
    intro sorts hs hg outs ho
    have hga := gatesOk_head hg
    have hgs := gatesOk_tail hg
    rw [projSortPairs_eq_rec, List.map_cons, projPairsRec]
    have hshape : stepShapeSorts sorts g.toShape = stepGateSorts sorts g := by
      simp [stepShapeSorts, shapeGateOutSort, stepGateSorts, gateOutSort, WordBMRGate.toShape]
    have hkind : g.toShape.kind = g.kind := rfl
    by_cases h0 : g.kind = 0
    · refine (map_tablesToWord_congr (toTypedCircuitFrom_cons_kind0 h0)).trans
        ((map_tablesToWord_mkAdd _ _ _).trans ((map_tablesToWord_castCircuit _ _ _).trans ?_))
      have hne2 : g.kind ≠ 2 := by omega
      simp only [hkind, hne2, hshape, ↓reduceIte]
      exact (ih (stepGateSorts sorts g) _ hgs outs (foldl_stepGateSorts_tail_lt ho)).trans
        (by rw [projSortPairs_eq_rec])
    · by_cases h1 : g.kind = 1
      · refine (map_tablesToWord_congr (toTypedCircuitFrom_cons_kind1 h0 h1)).trans
          ((map_tablesToWord_mkMul _ _ _ _).trans ((map_tablesToWord_castCircuit _ _ _).trans ?_))
        have hne2 : g.kind ≠ 2 := by omega
        simp only [hkind, hne2, hshape, ↓reduceIte]
        exact (ih (stepGateSorts sorts g) _ hgs outs (foldl_stepGateSorts_tail_lt ho)).trans
          (by rw [projSortPairs_eq_rec])
      · have h2 := (admissibleGate_kind2 h0 h1 hga).1
        refine (map_tablesToWord_congr (toTypedCircuitFrom_cons_kind2 h0 h1)).trans
          ((map_tablesToWord_mkProj _ _ _ _).trans ?_)
        have harg : g.toShape.arg = g.arg := rfl
        have hts : g.toShape.targetSort = g.targetSort := rfl
        simp only [hkind, h2, ↓reduceIte, idealSimTables, pmfMapM, hshape, harg, hts]
        rw [← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind,
          ← map_nzModTable_uniform
            ⟨sorts.getD g.arg 0, hs _ (list_getD_mem sorts (admissibleGate_kind2 h0 h1 hga).2.1 0)⟩
            ⟨g.targetSort, (admissibleGate_kind2 h0 h1 hga).2.2.1⟩,
          PMF.bind_map]
        simp only [PMF.map_comp, Function.comp_def]
        congr 1; funext a
        have hrest := ih (stepGateSorts sorts g) (stepGateSorts_mem_lt hs hga) hgs outs
          (foldl_stepGateSorts_tail_lt ho)
        rw [projSortPairs_eq_rec] at hrest
        exact (PMF.map_comp tablesToWord (PMF.uniformOfFintype _) _).symm.trans
          (congrArg (PMF.map _) ((map_tablesToWord_castCircuit _ _ _).trans hrest))

/-- The real asymptotic BMR16 garbling game at security parameter `k`. -/
@[expose] noncomputable def bmr16RealGame (hash : List Bool → List Bool → List Bool)
    (moduli keyLens : ℕ → List ℕ) {σ : Type} (B : ℕ → BMRAdversary σ) (k : ℕ) : Game :=
  ProbComp.eval do
    let (ch, st) ← (B k).choose ()
    if admissibleBMR k (moduli k) ch then
      let view ← garbleWord hash k (moduli k) (keyLens k) ch
      (B k).guess st (some view)
    else
      (B k).guess st none

/-- The simulated asymptotic BMR16 garbling game at security parameter `k` using simulator `S`. -/
@[expose] noncomputable def bmr16SimGame (moduli : ℕ → List ℕ)
    (S : (ℕ × List ℕ × WordBMRShape) → ProbComp BMRView) {σ : Type} (B : ℕ → BMRAdversary σ)
    (k : ℕ) : Game :=
  ProbComp.eval do
    let (ch, st) ← (B k).choose ()
    if admissibleBMR k (moduli k) ch then
      let outVals := evalOutputsWord (moduli k) ch
      let view ← S (k, outVals, ch.circuit.shape)
      (B k).guess st (some view)
    else
      (B k).guess st none

/-- The asymptotic BMR16 simulation-privacy advantage of `B` against `S` at parameter `k`. -/
@[expose] noncomputable def bmr16Advantage (hash : List Bool → List Bool → List Bool)
    (moduli keyLens : ℕ → List ℕ) (S : (ℕ × List ℕ × WordBMRShape) → ProbComp BMRView)
    {σ : Type} (B : ℕ → BMRAdversary σ) (k : ℕ) : ℝ≥0 :=
  Game.advantage (bmr16RealGame hash moduli keyLens B k) (bmr16SimGame moduli S B k)

theorem sum_keyLens_le (ks sorts : List ℕ) :
    (sorts.map fun s => sortKeyLenAt ks s + 1).sum ≤
      sorts.length * ((encList encUnary ks).length + 1) := by
  induction sorts with
  | nil => simp
  | cons s ss ih =>
    have hle := sortKeyLenAt_le_length_encList ks s
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem sum_range_keyLens_le (ms ks : List ℕ) :
    ((List.range ms.length).map fun i => sortKeyLenAt ks i).sum ≤
      ms.length * (encList encUnary ks).length := by
  have hgen : ∀ l : List ℕ, (l.map fun i => sortKeyLenAt ks i).sum ≤
      l.length * (encList encUnary ks).length := by
    intro l
    induction l with
    | nil => simp
    | cons i is ih =>
      have hle := sortKeyLenAt_le_length_encList ks i
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega
  simpa using hgen (List.range ms.length)

theorem sum_projTables_le (ms ks : List ℕ) (pairs : List (ℕ × ℕ)) :
    (pairs.map fun p => (sortModAt ms p.1 - 1) * (sortKeyLenAt ks p.2 + 1)).sum ≤
      pairs.length * ((2 + (encList encUnary ms).length) * ((encList encUnary ks).length + 1)) := by
  induction pairs with
  | nil => simp
  | cons p ps ih =>
    have hm := sortModAt_le_length_encList ms p.1
    have hk := sortKeyLenAt_le_length_encList ks p.2
    have hmul : (sortModAt ms p.1 - 1) * (sortKeyLenAt ks p.2 + 1) ≤
        (2 + (encList encUnary ms).length) * ((encList encUnary ks).length + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem length_projSortPairs_le (sorts : List ℕ) (gates : List WordBMRShapeGate) :
    (projSortPairs sorts gates).length ≤ gates.length := by
  rw [projSortPairs_eq_rec]
  induction gates generalizing sorts with
  | nil => simp [projPairsRec]
  | cons g gs ih =>
    simp only [projPairsRec, List.length_cons]
    split_ifs
    · exact Nat.succ_le_succ (ih _)
    · exact (ih _).trans (Nat.le_succ _)

private theorem admissibleBMR_parts {k : ℕ} {ms : List ℕ} {ch : BMRChallenge}
    (h : admissibleBMR k ms ch = true) :
    (admissibleGates ms ch.circuit.inputSorts ch.circuit.gates).1 = true ∧
      ch.circuit.gates.length < 2 ^ k ∧
      (∀ r ∈ ch.circuit.outputs,
        r < (ch.circuit.gates.foldl stepGateSorts ch.circuit.inputSorts).length) ∧
      admissibleInput ms ch.circuit.inputSorts ch.input = true := by
  dsimp only [admissibleBMR, admissibleCircuit] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hadm := h.1.1.1
  refine ⟨hadm, h.1.1.2, ?_, h.2⟩
  intro r hr
  rw [← admissibleGates_snd hadm]
  exact h.1.2 r hr

/-- Noncomputable typed reference version of `bmr16RealGame` at parameter `k`. -/
private noncomputable def bmr16RealGameTyped (hash : List Bool → List Bool → List Bool)
    (moduli keyLens : ℕ → List ℕ) {σ : Type} (B : ℕ → BMRAdversary σ) (k : ℕ) : Game :=
  (ProbComp.eval ((B k).choose ())).bind fun (ch, st) =>
    if h : admissibleBMR k (moduli k) ch then
      let parts := admissibleBMR_parts h
      let hs := ((admissibleGates_spec (moduli k) ch.circuit.inputSorts ch.circuit.gates).mp
        parts.1).1
      let hg := ((admissibleGates_spec (moduli k) ch.circuit.inputSorts ch.circuit.gates).mp
        parts.1).2
      let C := toTypedCircuitFrom (moduli k) ch.circuit.inputSorts hs ch.circuit.gates hg
        ch.circuit.outputs parts.2.2.1
      let x := wordToResidueEnv (moduli k) ch.circuit.inputSorts hs ch.input
      BMR16.realGame (hashAt hash k (moduli k) (keyLens k)) (bmrTweak k) C x
        (fun V => (B k).guess st (some (viewToWord (moduli k) (keyLens k) V)))
    else
      ProbComp.eval ((B k).guess st none)

/-- Noncomputable typed reference version of `bmr16SimGame` at parameter `k`. -/
private noncomputable def bmr16SimGameTyped (hash : List Bool → List Bool → List Bool)
    (moduli keyLens : ℕ → List ℕ) {σ : Type} (B : ℕ → BMRAdversary σ) (k : ℕ) : Game :=
  (ProbComp.eval ((B k).choose ())).bind fun (ch, st) =>
    if h : admissibleBMR k (moduli k) ch then
      let parts := admissibleBMR_parts h
      let hs := ((admissibleGates_spec (moduli k) ch.circuit.inputSorts ch.circuit.gates).mp
        parts.1).1
      let hg := ((admissibleGates_spec (moduli k) ch.circuit.inputSorts ch.circuit.gates).mp
        parts.1).2
      let C := toTypedCircuitFrom (moduli k) ch.circuit.inputSorts hs ch.circuit.gates hg
        ch.circuit.outputs parts.2.2.1
      let x := wordToResidueEnv (moduli k) ch.circuit.inputSorts hs ch.input
      BMR16.simGame (hashAt hash k (moduli k) (keyLens k)) (bmrTweak k) C x
        (fun V => (B k).guess st (some (viewToWord (moduli k) (keyLens k) V)))
    else
      ProbComp.eval ((B k).guess st none)

private theorem bmr16_choose_size_polyBounded {moduli keyLens : ℕ → List ℕ}
    (hmod : ComputableInPolyTime moduli encUnary (encList encUnary))
    (hkl : ComputableInPolyTime keyLens encUnary (encList encUnary))
    {σ : Type} {encσ : σ ↪ List Bool} {B : ℕ → BMRAdversary σ}
    (hchoose : IsPPTOn (encProd encUnary encUnit) (encProd encBMRChallenge encσ)
      fun x : ℕ × Unit => (B x.1).choose x.2) :
    ∃ c d : ℕ, ∀ k ch st, (ch, st) ∈ (ProbComp.eval ((B k).choose ())).support →
      (moduli k).length * (encList encUnary (keyLens k)).length +
        (2 + (encList encUnary (moduli k)).length + ch.circuit.gates.length) *
          ((encList encUnary (keyLens k)).length + 1) *
          (ch.circuit.inputSorts.length + ch.circuit.gates.length + 1) ≤ c * (k + 1) ^ d := by
  obtain ⟨c0, d0, hc0⟩ := hchoose.length_le
  obtain ⟨bm, hbm_poly, hbm⟩ := hmod.polyBounded_length
  obtain ⟨bk, hbk_poly, hbk⟩ := hkl.polyBounded_length
  obtain ⟨cm, dm, hcm⟩ := polynomiallyBounded_iff_le.mp hbm_poly
  obtain ⟨ck, dk, hck⟩ := polynomiallyBounded_iff_le.mp hbk_poly
  have hp : PolynomiallyBounded fun k =>
      (cm * (k + 1) ^ dm) * (ck * (k + 1) ^ dk) +
        (2 + cm * (k + 1) ^ dm + c0 * (2 * (k + 4)) ^ d0) * (ck * (k + 1) ^ dk + 1) *
          (c0 * (2 * (k + 4)) ^ d0 + c0 * (2 * (k + 4)) ^ d0 + 1) := by
    fun_prop
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hp
  refine ⟨c, d, fun k ch st hmem => ?_⟩
  have hlen := hc0 (k, ()) (ch, st) hmem
  have hencl : (encProd encUnary encUnit (k, ())).length + 1 ≤ 2 * (k + 4) := by
    enc_len [encUnit_apply]
  have hch_le : (encBMRChallenge ch).length ≤ c0 * (2 * (k + 4)) ^ d0 := by
    have h1 : (encBMRChallenge ch).length ≤ (encProd encBMRChallenge encσ (ch, st)).length := by
      enc_len
    exact h1.trans (hlen.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hencl _)))
  have hm_enc : (encList encUnary (moduli k)).length ≤ cm * (k + 1) ^ dm :=
    (hbm k).trans (by simpa [encUnary_apply, List.length_replicate] using hcm k)
  have hk_enc : (encList encUnary (keyLens k)).length ≤ ck * (k + 1) ^ dk :=
    (hbk k).trans (by simpa [encUnary_apply, List.length_replicate] using hck k)
  have hms_len : (moduli k).length ≤ cm * (k + 1) ^ dm :=
    (length_le_length_encList encUnary _).trans hm_enc
  have hin_le : ch.circuit.inputSorts.length ≤ c0 * (2 * (k + 4)) ^ d0 :=
    (length_le_length_encList encUnary ch.circuit.inputSorts).trans <|
      (show (encList encUnary ch.circuit.inputSorts).length ≤ (encBMRChallenge ch).length by
        simp [encBMRChallenge_apply, encBMRChallengeFields, encWordBMRCircuit_apply,
          encWordBMRCircuitFields]; omega).trans hch_le
  have hg_le : ch.circuit.gates.length ≤ c0 * (2 * (k + 4)) ^ d0 :=
    (length_le_length_encList encWordBMRGate ch.circuit.gates).trans <|
      (show (encList encWordBMRGate ch.circuit.gates).length ≤ (encBMRChallenge ch).length by
        simp [encBMRChallenge_apply, encBMRChallengeFields, encWordBMRCircuit_apply,
          encWordBMRCircuitFields]; omega).trans hch_le
  calc _ ≤ (cm * (k + 1) ^ dm) * (ck * (k + 1) ^ dk) +
        (2 + cm * (k + 1) ^ dm + c0 * (2 * (k + 4)) ^ d0) * (ck * (k + 1) ^ dk + 1) *
          (c0 * (2 * (k + 4)) ^ d0 + c0 * (2 * (k + 4)) ^ d0 + 1) :=
        Nat.add_le_add (Nat.mul_le_mul hms_len hk_enc)
          (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
    _ ≤ c * (k + 1) ^ d := hcd k

private theorem bmr16RealGame_pointwise_closeTo {hash : List Bool → List Bool → List Bool}
    (ms ks : List ℕ) (k : ℕ) {σ : Type} (B : ℕ → BMRAdversary σ) (st : σ) (ch : BMRChallenge)
    (hadm : admissibleBMR k ms ch = true) :
    let parts := admissibleBMR_parts hadm
    let hs := ((admissibleGates_spec ms ch.circuit.inputSorts ch.circuit.gates).mp parts.1).1
    let hg := ((admissibleGates_spec ms ch.circuit.inputSorts ch.circuit.gates).mp parts.1).2
    let C := toTypedCircuitFrom ms ch.circuit.inputSorts hs ch.circuit.gates hg ch.circuit.outputs
      parts.2.2.1
    let x := wordToResidueEnv ms ch.circuit.inputSorts hs ch.input
    CloseTo (BMR16.realGame (hashAt hash k ms ks) (bmrTweak k) C x
        (fun V => (B k).guess st (some (viewToWord ms ks V))))
      (ProbComp.eval do
        let view ← garbleWord hash k ms ks ch
        (B k).guess st (some view))
      (((ms.length * (encList encUnary ks).length +
          (2 + (encList encUnary ms).length + ch.circuit.gates.length) *
            ((encList encUnary ks).length + 1) *
            (ch.circuit.inputSorts.length + ch.circuit.gates.length + 1) : ℕ) : ℝ≥0∞) / 2 ^ k) := by
  intro parts hs hg C x
  have hδ := closeTo_idealOffsets_sampleOffsets k ms ks
  have hE := closeTo_idealInputLabels_sampleInputLabels k ms ks ch.circuit.inputSorts
  have hreal : BMR16.realGame (hashAt hash k ms ks) (bmrTweak k) C x
        (fun V => (B k).guess st (some (viewToWord ms ks V))) =
      ((idealOffsets ms ks).bind fun δs =>
        (idealInputLabels ms ks ch.circuit.inputSorts).bind fun Es =>
          ProbComp.eval ((B k).guess st (some (garbleViewFromCoins hash k ms ks ch δs Es)))) := by
    simp only [BMR16.realGame, BMR16.garble, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_uniform, bind_assoc, PMF.pure_bind]
    rw [← map_offsetsToWord_uniform ms ks, PMF.bind_map]
    refine congrArg₂ PMF.bind rfl (funext fun δ => ?_)
    dsimp only [Function.comp_def]
    rw [← map_labelEnvToWord_uniform ch.circuit.inputSorts hs, PMF.bind_map]
    refine congrArg₂ PMF.bind rfl (funext fun E => ?_)
    dsimp only [Function.comp_def]
    rw [garbleViewFromCoins_eq ch parts.1 parts.2.2.2 parts.2.2.1 δ E]
  have hword : ProbComp.eval (do
        let view ← garbleWord hash k ms ks ch; (B k).guess st (some view)) =
      ((ProbComp.eval (sampleOffsets k ms ks)).bind fun δs =>
        (ProbComp.eval (sampleInputLabels k ms ks ch.circuit.inputSorts)).bind fun Es =>
          ProbComp.eval ((B k).guess st (some (garbleViewFromCoins hash k ms ks ch δs Es)))) := by
    simp [garbleWord, ProbComp.eval_bind]
  rw [hreal, hword]
  refine (hδ.bind fun _ _ => hE.bind fun _ _ => CloseTo.refl _).mono ?_
  rw [add_zero, ← ENNReal.add_div]
  refine ENNReal.div_le_div_right ?_ _
  have h1 := sum_range_keyLens_le ms ks
  have h2 := sum_keyLens_le ks ch.circuit.inputSorts
  have ha : ch.circuit.inputSorts.length ≤
      (2 + (encList encUnary ms).length + ch.circuit.gates.length) *
        (ch.circuit.inputSorts.length + ch.circuit.gates.length + 1) := by nlinarith
  exact_mod_cast (Nat.add_le_add h1
    (h2.trans (Nat.mul_le_mul_right ((encList encUnary ks).length + 1) ha))).trans_eq (by ring)

private theorem simGame_sum_bound (ms ks : List ℕ) (ch : BMRChallenge)
    (pairs : List (ℕ × ℕ)) (hp_le : pairs.length ≤ ch.circuit.gates.length) :
    (ch.circuit.inputSorts.map fun s => sortKeyLenAt ks s + 1).sum +
        (pairs.map fun p => (sortModAt ms p.1 - 1) * (sortKeyLenAt ks p.2 + 1)).sum ≤
      ms.length * (encList encUnary ks).length +
        (2 + (encList encUnary ms).length + ch.circuit.gates.length) *
          ((encList encUnary ks).length + 1) *
          (ch.circuit.inputSorts.length + ch.circuit.gates.length + 1) := by
  have h1 := sum_keyLens_le ks ch.circuit.inputSorts
  have h2 := (sum_projTables_le ms ks pairs).trans
    (Nat.mul_le_mul_right ((2 + (encList encUnary ms).length) * ((encList encUnary ks).length + 1))
      hp_le)
  have ha : ch.circuit.inputSorts.length +
      ch.circuit.gates.length * (2 + (encList encUnary ms).length) ≤
      (2 + (encList encUnary ms).length + ch.circuit.gates.length) *
        (ch.circuit.inputSorts.length + ch.circuit.gates.length + 1) := by nlinarith
  calc _ ≤ ch.circuit.inputSorts.length * ((encList encUnary ks).length + 1) +
        ch.circuit.gates.length * ((2 + (encList encUnary ms).length) *
          ((encList encUnary ks).length + 1)) := Nat.add_le_add h1 h2
    _ = (ch.circuit.inputSorts.length +
          ch.circuit.gates.length * (2 + (encList encUnary ms).length)) *
          ((encList encUnary ks).length + 1) := by ring
    _ ≤ (2 + (encList encUnary ms).length + ch.circuit.gates.length) *
          (ch.circuit.inputSorts.length + ch.circuit.gates.length + 1) *
          ((encList encUnary ks).length + 1) := Nat.mul_le_mul_right _ ha
    _ ≤ ms.length * (encList encUnary ks).length +
          (2 + (encList encUnary ms).length + ch.circuit.gates.length) *
            ((encList encUnary ks).length + 1) *
            (ch.circuit.inputSorts.length + ch.circuit.gates.length + 1) := by
        rw [mul_right_comm]; exact Nat.le_add_left _ _

private theorem bmr16SimGame_pointwise_closeTo {hash : List Bool → List Bool → List Bool}
    (ms ks : List ℕ) (k : ℕ) {σ : Type} (B : ℕ → BMRAdversary σ) (st : σ) (ch : BMRChallenge)
    (hadm : admissibleBMR k ms ch = true) :
    let parts := admissibleBMR_parts hadm
    let hs := ((admissibleGates_spec ms ch.circuit.inputSorts ch.circuit.gates).mp parts.1).1
    let hg := ((admissibleGates_spec ms ch.circuit.inputSorts ch.circuit.gates).mp parts.1).2
    let C := toTypedCircuitFrom ms ch.circuit.inputSorts hs ch.circuit.gates hg ch.circuit.outputs
      parts.2.2.1
    let x := wordToResidueEnv ms ch.circuit.inputSorts hs ch.input
    CloseTo (BMR16.simGame (hashAt hash k ms ks) (bmrTweak k) C x
        (fun V => (B k).guess st (some (viewToWord ms ks V))))
      (ProbComp.eval do
        let outVals := evalOutputsWord ms ch
        let view ← simulateWord hash (fun _ => ms) (fun _ => ks) (k, outVals, ch.circuit.shape)
        (B k).guess st (some view))
      (((ms.length * (encList encUnary ks).length +
          (2 + (encList encUnary ms).length + ch.circuit.gates.length) *
            ((encList encUnary ks).length + 1) *
            (ch.circuit.inputSorts.length + ch.circuit.gates.length + 1) : ℕ) : ℝ≥0∞) / 2 ^ k) := by
  intro parts hs hg C x
  let pairs := projSortPairs ch.circuit.shape.inputSorts ch.circuit.shape.gates
  have hA := closeTo_idealInputLabels_sampleInputLabels k ms ks ch.circuit.inputSorts
  have hR := closeTo_idealSimTables_sampleSimTables k ms ks pairs
  have hsim : BMR16.simGame (hashAt hash k ms ks) (bmrTweak k) C x
        (fun V => (B k).guess st (some (viewToWord ms ks V))) =
      ((idealInputLabels ms ks ch.circuit.inputSorts).bind fun A =>
        (idealSimTables ms ks pairs).bind fun R =>
          let out := evalShapeState hash k ms ks ch.circuit.shape R A
          ProbComp.eval ((B k).guess st (some ⟨R, A, decodeWord ms ks out.1 out.2
            (evalOutputsWord ms ch)⟩))) := by
    simp only [BMR16.simGame, BMR16.simulate, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_uniform, bind_assoc, PMF.pure_bind]
    rw [← map_labelEnvToWord_uniform ch.circuit.inputSorts hs, PMF.bind_map]
    refine congrArg₂ PMF.bind rfl (funext fun A => ?_)
    dsimp only [Function.comp_def]
    have hpairs : pairs = projSortPairs ch.circuit.inputSorts
        (ch.circuit.gates.map WordBMRGate.toShape) := rfl
    rw [hpairs, ← map_tablesToWord_uniform ch.circuit.gates ch.circuit.inputSorts hs hg
      ch.circuit.outputs parts.2.2.1, PMF.bind_map]
    refine congrArg₂ PMF.bind rfl (funext fun R => ?_)
    dsimp only [Function.comp_def]
    rw [simulateWithWord_eq ch parts.1 parts.2.2.2 parts.2.2.1 A R]
  have hword : ProbComp.eval (do
        let outVals := evalOutputsWord ms ch
        let view ← simulateWord hash (fun _ => ms) (fun _ => ks) (k, outVals, ch.circuit.shape)
        (B k).guess st (some view)) =
      ((ProbComp.eval (sampleInputLabels k ms ks ch.circuit.inputSorts)).bind fun A =>
        (ProbComp.eval (sampleSimTables k ms ks pairs)).bind fun R =>
          let out := evalShapeState hash k ms ks ch.circuit.shape R A
          ProbComp.eval ((B k).guess st (some ⟨R, A, decodeWord ms ks out.1 out.2
            (evalOutputsWord ms ch)⟩))) := by
    simp [simulateWord, ProbComp.eval_bind, WordBMRCircuit.shape, pairs]
  rw [hsim, hword]
  refine (hA.bind fun _ _ => hR.bind fun _ _ => CloseTo.refl _).mono ?_
  rw [add_zero, ← ENNReal.add_div]
  refine ENNReal.div_le_div_right ?_ _
  have hp_le : pairs.length ≤ ch.circuit.gates.length := by
    simpa [pairs, WordBMRCircuit.shape] using
      length_projSortPairs_le ch.circuit.inputSorts (ch.circuit.gates.map WordBMRGate.toShape)
  exact_mod_cast simGame_sum_bound ms ks ch pairs hp_le

private theorem bmr16RealGame_closeTo {hash : List Bool → List Bool → List Bool}
    {moduli keyLens : ℕ → List ℕ}
    (hmod : ComputableInPolyTime moduli encUnary (encList encUnary))
    (hkl : ComputableInPolyTime keyLens encUnary (encList encUnary))
    {σ : Type} {encσ : σ ↪ List Bool} {B : ℕ → BMRAdversary σ}
    (hchoose : IsPPTOn (encProd encUnary encUnit) (encProd encBMRChallenge encσ)
      fun x : ℕ × Unit => (B x.1).choose x.2) :
    ∃ P : ℕ → ℕ, PolynomiallyBounded P ∧ ∀ k,
      CloseTo (bmr16RealGameTyped hash moduli keyLens B k)
        (bmr16RealGame hash moduli keyLens B k) ((P k : ℝ≥0∞) / 2 ^ k) := by
  obtain ⟨c, d, hcd⟩ := bmr16_choose_size_polyBounded hmod hkl hchoose
  refine ⟨fun k => c * (k + 1) ^ d, by fun_prop, fun k => ?_⟩
  simp only [bmr16RealGameTyped, bmr16RealGame, ProbComp.eval_bind]
  refine CloseTo.bind_right (ε := ((c * (k + 1) ^ d : ℕ) : ℝ≥0∞) / 2 ^ k)
    (ProbComp.eval ((B k).choose ())) fun ⟨ch, st⟩ hmem => ?_
  dsimp only
  by_cases hadm : admissibleBMR k (moduli k) ch
  · simp only [hadm, ↓reduceDIte, ↓reduceIte]
    exact (bmr16RealGame_pointwise_closeTo (moduli k) (keyLens k) k B st ch hadm).mono
      (ENNReal.div_le_div_right (by exact_mod_cast hcd k ch st hmem) _)
  · simp only [hadm, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
    exact (CloseTo.refl _).mono bot_le

private theorem bmr16SimGame_closeTo {hash : List Bool → List Bool → List Bool}
    {moduli keyLens : ℕ → List ℕ}
    (hmod : ComputableInPolyTime moduli encUnary (encList encUnary))
    (hkl : ComputableInPolyTime keyLens encUnary (encList encUnary))
    {σ : Type} {encσ : σ ↪ List Bool} {B : ℕ → BMRAdversary σ}
    (hchoose : IsPPTOn (encProd encUnary encUnit) (encProd encBMRChallenge encσ)
      fun x : ℕ × Unit => (B x.1).choose x.2) :
    ∃ P : ℕ → ℕ, PolynomiallyBounded P ∧ ∀ k,
      CloseTo (bmr16SimGameTyped hash moduli keyLens B k)
        (bmr16SimGame moduli (simulateWord hash moduli keyLens) B k)
        ((P k : ℝ≥0∞) / 2 ^ k) := by
  obtain ⟨c, d, hcd⟩ := bmr16_choose_size_polyBounded hmod hkl hchoose
  refine ⟨fun k => c * (k + 1) ^ d, by fun_prop, fun k => ?_⟩
  simp only [bmr16SimGameTyped, bmr16SimGame, ProbComp.eval_bind]
  refine CloseTo.bind_right (ε := ((c * (k + 1) ^ d : ℕ) : ℝ≥0∞) / 2 ^ k)
    (ProbComp.eval ((B k).choose ())) fun ⟨ch, st⟩ hmem => ?_
  dsimp only
  by_cases hadm : admissibleBMR k (moduli k) ch
  · simp only [hadm, ↓reduceDIte, ↓reduceIte]
    refine (bmr16SimGame_pointwise_closeTo (moduli k) (keyLens k) k B st ch hadm).mono
      (ENNReal.div_le_div_right (by exact_mod_cast hcd k ch st hmem) _)
  · simp only [hadm, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
    exact (CloseTo.refl _).mono bot_le

end GamesAndCloseness

section ReductionAndSecurity

open Turing.MultiTapeTM

@[local fun_prop]
private theorem sortModAt_funProp {γ : Type} {encIn : γ ↪ List Bool}
    {ms : γ → List ℕ} {i : γ → ℕ}
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => sortModAt (ms x) (i x)) encIn encUnary :=
  sortModAt_polyTime hms hi

@[local fun_prop]
private theorem sortKeyLenAt_funProp {γ : Type} {encIn : γ ↪ List Bool}
    {ks : γ → List ℕ} {i : γ → ℕ}
    (hks : ComputableInPolyTime ks encIn (encList encUnary))
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => sortKeyLenAt (ks x) (i x)) encIn encUnary :=
  sortKeyLenAt_polyTime hks hi

@[local fun_prop]
private theorem evalCircuitState_funProp {γ : Type} {encIn : γ ↪ List Bool}
    {ms inputSorts inp : γ → List ℕ} {gates : γ → List WordBMRGate}
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hin : ComputableInPolyTime inputSorts encIn (encList encUnary))
    (hinp : ComputableInPolyTime inp encIn (encList encUnary))
    (hgates : ComputableInPolyTime gates encIn (encList encWordBMRGate)) :
    ComputableInPolyTime (fun x => evalCircuitState (ms x) (inputSorts x) (inp x) (gates x))
      encIn (encProd (encList encUnary) (encList encUnary)) :=
  evalCircuitState_polyTime hms hin hinp hgates

@[local fun_prop]
private theorem evalOutputsWord_funProp {γ : Type} {encIn : γ ↪ List Bool}
    {ms : γ → List ℕ} {ch : γ → BMRChallenge}
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hch : ComputableInPolyTime ch encIn encBMRChallenge) :
    ComputableInPolyTime (fun x => evalOutputsWord (ms x) (ch x)) encIn (encList encUnary) :=
  evalOutputsWord_polyTime hms hch

@[local fun_prop]
private theorem zeroModVec_funProp {γ : Type} {encIn : γ ↪ List Bool} {len : γ → ℕ}
    (hlen : ComputableInPolyTime len encIn encUnary) :
    ComputableInPolyTime (fun x => zeroModVec (len x)) encIn (encList encUnary) :=
  zeroModVec_polyTime hlen

@[local fun_prop]
private theorem negModVec_funProp {γ : Type} {encIn : γ ↪ List Bool}
    {m len : γ → ℕ} {a : γ → List ℕ}
    (hm : ComputableInPolyTime m encIn encUnary) (hlen : ComputableInPolyTime len encIn encUnary)
    (ha : ComputableInPolyTime a encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => negModVec (m x) (len x) (a x)) encIn (encList encUnary) :=
  negModVec_polyTime hm hlen ha

@[local fun_prop]
private theorem subModVec_funProp {γ : Type} {encIn : γ ↪ List Bool}
    {m len : γ → ℕ} {a b : γ → List ℕ}
    (hm : ComputableInPolyTime m encIn encUnary) (hlen : ComputableInPolyTime len encIn encUnary)
    (ha : ComputableInPolyTime a encIn (encList encUnary))
    (hb : ComputableInPolyTime b encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => subModVec (m x) (len x) (a x) (b x)) encIn
      (encList encUnary) :=
  subModVec_polyTime hm hlen ha hb

@[local fun_prop]
private theorem smulModVec_funProp {γ : Type} {encIn : γ ↪ List Bool}
    {m len c : γ → ℕ} {a : γ → List ℕ}
    (hm : ComputableInPolyTime m encIn encUnary) (hlen : ComputableInPolyTime len encIn encUnary)
    (hc : ComputableInPolyTime c encIn encUnary)
    (ha : ComputableInPolyTime a encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => smulModVec (m x) (len x) (c x) (a x)) encIn
      (encList encUnary) :=
  smulModVec_polyTime hm hlen hc ha

@[local fun_prop]
private theorem decodeWord_funProp {γ : Type} {encIn : γ ↪ List Bool}
    {ms ks outSorts d : γ → List ℕ} {outLbls : γ → List (List ℕ)}
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hks : ComputableInPolyTime ks encIn (encList encUnary))
    (hout : ComputableInPolyTime outSorts encIn (encList encUnary))
    (hlbls : ComputableInPolyTime outLbls encIn (encList (encList encUnary)))
    (hd : ComputableInPolyTime d encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => decodeWord (ms x) (ks x) (outSorts x) (outLbls x) (d x))
      encIn (encList encUnary) :=
  decodeWord_polyTime hms hks hout hlbls hd

@[local fun_prop]
private theorem bmrView_mk_funProp {γ : Type} {encIn : γ ↪ List Bool}
    {tables : γ → List (List (List ℕ))} {inputLabels : γ → List (List ℕ)} {decoding : γ → List ℕ}
    (ht : ComputableInPolyTime tables encIn (encList (encList (encList encUnary))))
    (hi : ComputableInPolyTime inputLabels encIn (encList (encList encUnary)))
    (hd : ComputableInPolyTime decoding encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => BMRView.mk (tables x) (inputLabels x) (decoding x))
      encIn encBMRView :=
  bmrView_mk_polyTime ht hi hd

@[local fun_prop]
private theorem admissibleBMR_funProp {γ : Type} {encIn : γ ↪ List Bool}
    {k : γ → ℕ} {ms : γ → List ℕ} {ch : γ → BMRChallenge}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hch : ComputableInPolyTime ch encIn encBMRChallenge) :
    ComputableInPolyTime (fun x => admissibleBMR (k x) (ms x) (ch x)) encIn encBool :=
  admissibleBMR_polyTime hk hms hch

@[local fun_prop]
private theorem bitsLow_funProp {γ : Type} {encIn : γ ↪ List Bool} {k n : γ → ℕ}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun x => BitString.lowBits (k x) (n x)) encIn encBits :=
  ComputableInPolyTime.bitsLow hk (ComputableInPolyTime.unary_to_binary.comp hn)

/-! ### Strict oracle-PPT CCR reduction (`bmr16Reduction`) -/

private def replyCapWord (m len : ℕ) : ℕ :=
  (2 * m + 1) * (len + 1)

@[local fun_prop]
private theorem replyCapWord_polyTime {γ : Type} {encIn : γ ↪ List Bool} {m len : γ → ℕ}
    (hm : ComputableInPolyTime m encIn encUnary) (hlen : ComputableInPolyTime len encIn encUnary) :
    ComputableInPolyTime (fun x => replyCapWord (m x) (len x)) encIn encUnary := by
  polytime [replyCapWord]

private theorem length_encList_bounded {α : Type} (enc : α ↪ List Bool) {B L : ℕ} {w : List α}
    (hlen : w.length ≤ L) (hmem : ∀ x ∈ w, (enc x).length ≤ B) :
    (encList enc w).length ≤ (2 * B + 1) * L := by
  rw [Turing.MultiTapeTM.length_encList]
  have hsum : (w.map fun a => 2 * (enc a).length + 1).sum ≤ w.length * (2 * B + 1) := by
    induction w with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have ha := hmem a (by simp)
      have hl := ih (Nat.le_of_succ_le hlen) (fun z hz => hmem z (by simp [hz]))
      nlinarith
  exact hsum.trans (by nlinarith)

private theorem length_encList_encUnary_le {M K : ℕ} {w : List ℕ}
    (hlen : w.length ≤ K) (hmem : ∀ x ∈ w, x ≤ M) :
    (encList encUnary w).length ≤ (2 * M + 1) * K :=
  length_encList_bounded encUnary hlen fun x hx => by
    simpa only [encUnary_apply, List.length_replicate] using hmem x hx

private theorem length_encList_labelToWord_le {k : ℕ} {ms ks : List ℕ}
    (q : BitString k × CCRInput (sortModuli ms) (sortKeyLens ks))
    (L : Label (sortModuli ms) (sortKeyLens ks) q.2.target) :
    ((bmrCodec k ms ks).encodeReply q L).length ≤
      replyCapWord (sortModAt ms q.2.target.val) (sortKeyLenAt ks q.2.target.val) := by
  dsimp only [bmrCodec, replyCapWord, Function.Embedding.coeFn_mk]
  refine length_encList_encUnary_le ?_ ?_
  · rw [length_labelToWord, sortKeyLenAt]; exact le_rfl
  · intro x hx
    have hlt := mem_labelToWord_lt q.2.target L hx
    rw [sortModuli_eq] at hlt
    exact hlt.le

private def bmrQueryXs (m v : ℕ) : List ℕ :=
  List.range v ++ (List.range (m - v - 1)).map (· + (v + 1))

private theorem mem_bmrQueryXs_iff {m v x : ℕ} (hv : v < m) :
    x ∈ bmrQueryXs m v ↔ x < m ∧ x ≠ v := by
  simp only [bmrQueryXs, List.mem_append, List.mem_range, List.mem_map]
  constructor
  · rintro (hx | ⟨y, hy, rfl⟩) <;> omega
  · rintro ⟨hx, hne⟩
    by_cases hxv : x < v
    · exact Or.inl hxv
    · exact Or.inr ⟨x - (v + 1), by omega, by omega⟩

private theorem bmrQueryXs_getElem? {m v x : ℕ} (hv : v < m) (hx : x < m) (hne : x ≠ v) :
    (bmrQueryXs m v)[if x < v then x else x - 1]? = some x := by
  dsimp only [bmrQueryXs]
  split_ifs with hxv
  · rw [List.getElem?_append_left (by simp [hxv]), List.getElem?_range hxv]
  · have hle : (List.range v).length ≤ x - 1 := by simp; omega
    have hlt : x - 1 - (List.range v).length < m - v - 1 := by simp; omega
    rw [List.getElem?_append_right hle, List.getElem?_map, List.getElem?_range hlt]
    simp only [List.length_range, Option.map_some, Option.some.injEq]
    omega

@[local fun_prop]
private theorem bmrQueryXs_polyTime {γ : Type} {encIn : γ ↪ List Bool} {m v : γ → ℕ}
    (hm : ComputableInPolyTime m encIn encUnary) (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x => bmrQueryXs (m x) (v x)) encIn (encList encUnary) := by
  dsimp only [bmrQueryXs]
  have h1 : ComputableInPolyTime (fun x => List.range (v x)) encIn (encList encUnary) := by
    polytime
  have h2 : ComputableInPolyTime
      (fun x => (List.range (m x - v x - 1)).map (· + (v x + 1))) encIn (encList encUnary) :=
    ComputableInPolyTime.mapWithInput (by polytime) (by polytime)
  exact ComputableInPolyTime.listAppend' h1 h2

private def bmrQueryWord (k : ℕ) (ms : List ℕ) (idx i j : ℕ)
    (W : List ℕ) (v : ℕ) (projTable : List ℕ) (x : ℕ) : BMRCCRQueryWord :=
  let mᵢ := sortModAt ms i
  let mⱼ := sortModAt ms j
  { tweak := BitString.lowBits k idx
    source := i
    target := j
    label := W
    a := (x + mᵢ - v) % mᵢ
    b := (projTable.getD x 0 % mⱼ + mⱼ - projTable.getD v 0 % mⱼ) % mⱼ }

private def bmrQueryList (k : ℕ) (ms : List ℕ) (idx i j : ℕ)
    (W : List ℕ) (v : ℕ) (projTable : List ℕ) : List (List Bool) :=
  (bmrQueryXs (sortModAt ms i) v).map fun x =>
    encBMRCCRQueryWord (bmrQueryWord k ms idx i j W v projTable x)

@[local fun_prop]
private theorem bmrQueryList_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {k idx i j v : γ → ℕ} {ms W tbl : γ → List ℕ}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hidx : ComputableInPolyTime idx encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary)
    (hW : ComputableInPolyTime W encIn (encList encUnary))
    (hv : ComputableInPolyTime v encIn encUnary)
    (htbl : ComputableInPolyTime tbl encIn (encList encUnary)) :
    ComputableInPolyTime
      (fun p => bmrQueryList (k p) (ms p) (idx p) (i p) (j p) (W p) (v p) (tbl p))
      encIn (encList encBits) := by
  dsimp only [bmrQueryList]
  refine ComputableInPolyTime.mapWithInput (by polytime) ?_
  have hmk : ComputableInPolyTime
      (fun p : γ × ℕ => bmrQueryWord (k p.1) (ms p.1) (idx p.1) (i p.1) (j p.1) (W p.1) (v p.1)
        (tbl p.1) p.2)
      (encProd encIn encUnary) encBMRCCRQueryWord := by
    polytime [bmrQueryWord]
  exact ComputableInPolyTime.encoding_comp hmk

private def reduceProjRowAt (mᵢ v : ℕ) (hW : List ℕ) (rows : List (List ℕ)) (x : ℕ) : List ℕ :=
  let xm := x % mᵢ
  if xm = v then hW else rows.getD (if xm < v then xm else xm - 1) []

@[local fun_prop]
private theorem reduceProjRowAt_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {mᵢ v x : γ → ℕ} {hW : γ → List ℕ} {rows : γ → List (List ℕ)}
    (hm : ComputableInPolyTime mᵢ encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary)
    (hhW : ComputableInPolyTime hW encIn (encList encUnary))
    (hrows : ComputableInPolyTime rows encIn (encList (encList encUnary)))
    (hx : ComputableInPolyTime x encIn encUnary) :
    ComputableInPolyTime
      (fun a => reduceProjRowAt (mᵢ a) (v a) (hW a) (rows a) (x a))
      encIn (encList encUnary) := by
  polytime [reduceProjRowAt]

private def reduceProjNegTau (ms ks : List ℕ) (i v : ℕ) (W : List ℕ) : ℕ :=
  (v + sortModAt ms i - W.getD (sortKeyLenAt ks i) 0 % sortModAt ms i) % sortModAt ms i

@[local fun_prop]
private theorem reduceProjNegTau_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {ms ks W : γ → List ℕ} {i v : γ → ℕ}
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hks : ComputableInPolyTime ks encIn (encList encUnary))
    (hi : ComputableInPolyTime i encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary)
    (hW : ComputableInPolyTime W encIn (encList encUnary)) :
    ComputableInPolyTime
      (fun a => reduceProjNegTau (ms a) (ks a) (i a) (v a) (W a)) encIn encUnary := by
  polytime [reduceProjNegTau]

private def reduceProjDecode (ms ks : List ℕ) (i j v : ℕ)
    (W hW : List ℕ) (oracleRows : List (List ℕ)) : List ℕ × List (List ℕ) :=
  let mᵢ := sortModAt ms i
  let mⱼ := sortModAt ms j
  let ℓⱼ := sortKeyLenAt ks j
  let negTau := reduceProjNegTau ms ks i v W
  let uNegTau := reduceProjRowAt mᵢ v hW oracleRows negTau
  let outZero := negModVec mⱼ ℓⱼ uNegTau
  let tbl := (List.range (mᵢ - 1)).map fun r =>
    subModVec mⱼ ℓⱼ (reduceProjRowAt mᵢ v hW oracleRows ((r + 1 + negTau) % mᵢ)) uNegTau
  (outZero, tbl)

@[local fun_prop]
private theorem reduceProjDecode_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {ms ks W hWword : γ → List ℕ} {i j v : γ → ℕ} {rows : γ → List (List ℕ)}
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hks : ComputableInPolyTime ks encIn (encList encUnary))
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary)
    (hW : ComputableInPolyTime W encIn (encList encUnary))
    (hhW : ComputableInPolyTime hWword encIn (encList encUnary))
    (hrows : ComputableInPolyTime rows encIn (encList (encList encUnary))) :
    ComputableInPolyTime
      (fun x => reduceProjDecode (ms x) (ks x) (i x) (j x) (v x) (W x) (hWword x) (rows x))
      encIn (encProd (encList encUnary) (encList (encList encUnary))) := by
  dsimp only [reduceProjDecode]
  have hout : ComputableInPolyTime
      (fun x => negModVec (sortModAt (ms x) (j x)) (sortKeyLenAt (ks x) (j x))
        (reduceProjRowAt (sortModAt (ms x) (i x)) (v x) (hWword x) (rows x)
          (reduceProjNegTau (ms x) (ks x) (i x) (v x) (W x))))
      encIn (encList encUnary) := by
    polytime
  have htbl : ComputableInPolyTime
      (fun x => (List.range (sortModAt (ms x) (i x) - 1)).map fun r =>
        subModVec (sortModAt (ms x) (j x)) (sortKeyLenAt (ks x) (j x))
          (reduceProjRowAt (sortModAt (ms x) (i x)) (v x) (hWword x) (rows x)
            ((r + 1 + reduceProjNegTau (ms x) (ks x) (i x) (v x) (W x)) % sortModAt (ms x) (i x)))
          (reduceProjRowAt (sortModAt (ms x) (i x)) (v x) (hWword x) (rows x)
            (reduceProjNegTau (ms x) (ks x) (i x) (v x) (W x))))
      encIn (encList (encList encUnary)) :=
    ComputableInPolyTime.mapWithInput (by polytime) (by polytime)
  exact hout.prod htbl

private def reduceProjStepWord (hash : List Bool → List Bool → List Bool)
    (k : ℕ) (ms ks : List ℕ) (idx i j : ℕ) (W : List ℕ) (v : ℕ) (projTable : List ℕ) :
    WordOracleComp Unit (List ℕ × List (List ℕ)) := do
  let qwords := bmrQueryList k ms idx i j W v projTable
  let cap := replyCapWord (sortModAt ms j) (sortKeyLenAt ks j)
  let rawReplies ← qwords.mapM fun req => List.take cap <$> ProbOracleComp.query ((), req)
  let oracleRows := rawReplies.map (Decoder.list Decoder.unary).decode
  let hW := hashWordAt hash k ms ks (BitString.lowBits k idx) i W j
  pure (reduceProjDecode ms ks i j v W hW oracleRows)

private theorem reduceProjStepWord_eq_map (hash : List Bool → List Bool → List Bool)
    (k : ℕ) (ms ks : List ℕ) (idx i j : ℕ) (W : List ℕ) (v : ℕ) (projTable : List ℕ) :
    ((fun rawReplies => reduceProjDecode ms ks i j v W
        (hashWordAt hash k ms ks (BitString.lowBits k idx) i W j)
        (rawReplies.map (Decoder.list Decoder.unary).decode)) <$>
      (bmrQueryList k ms idx i j W v projTable).mapM fun req =>
        List.take (replyCapWord (sortModAt ms j) (sortKeyLenAt ks j)) <$>
          ProbOracleComp.query ((), req)) =
    reduceProjStepWord hash k ms ks idx i j W v projTable := by
  dsimp only [reduceProjStepWord]
  exact map_eq_pure_bind _ _

private theorem reduceProjStepWord_isOraclePPTOn {hash : List Bool → List Bool → List Bool}
    (hhash : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
      (encProd encBits encBits) encBits) :
    IsOraclePPTOn
      (encProd
        (encProd encUnary (encProd (encList encUnary) (encProd (encList encUnary) encUnary)))
        (encProd encUnary (encProd encUnary (encProd (encList encUnary)
          (encProd encUnary (encList encUnary))))))
      (encProd (encList encUnary) (encList (encList encUnary)))
      fun p => reduceProjStepWord hash p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2
        p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by
  let P := (ℕ × List ℕ × List ℕ × ℕ) × (ℕ × ℕ × List ℕ × ℕ × List ℕ)
  let projEnc : P ↪ List Bool := encProd
    (encProd encUnary (encProd (encList encUnary) (encProd (encList encUnary) encUnary)))
    (encProd encUnary (encProd encUnary (encProd (encList encUnary)
      (encProd encUnary (encList encUnary)))))
  have hk : ComputableInPolyTime (fun p : P => p.1.1) projEnc encUnary := by polytime
  have hms : ComputableInPolyTime (fun p : P => p.1.2.1) projEnc (encList encUnary) := by polytime
  have hks : ComputableInPolyTime (fun p : P => p.1.2.2.1) projEnc (encList encUnary) := by
    polytime
  have hidx : ComputableInPolyTime (fun p : P => p.1.2.2.2) projEnc encUnary := by polytime
  have hi : ComputableInPolyTime (fun p : P => p.2.1) projEnc encUnary := by polytime
  have hj : ComputableInPolyTime (fun p : P => p.2.2.1) projEnc encUnary := by polytime
  have hW : ComputableInPolyTime (fun p : P => p.2.2.2.1) projEnc (encList encUnary) := by polytime
  have hv : ComputableInPolyTime (fun p : P => p.2.2.2.2.1) projEnc encUnary := by polytime
  have htbl : ComputableInPolyTime (fun p : P => p.2.2.2.2.2) projEnc (encList encUnary) := by
    polytime
  have hqry : IsOraclePPTOn projEnc (encList encBits) fun p =>
      (bmrQueryList p.1.1 p.1.2.1 p.1.2.2.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
        p.2.2.2.2.2).mapM fun req =>
          List.take (replyCapWord (sortModAt p.1.2.1 p.2.2.1) (sortKeyLenAt p.1.2.2.1 p.2.2.1)) <$>
            ProbOracleComp.query ((), req) :=
    IsOraclePPTOn.mapM_query_take () (bmrQueryList_polyTime hk hms hidx hi hj hW hv htbl)
      (replyCapWord_polyTime (sortModAt_polyTime hms hj) (sortKeyLenAt_polyTime hks hj))
  have hfst : ComputableInPolyTime (fun p : P × List (List Bool) => p.1)
      (encProd projEnc (encList encBits)) projEnc := ComputableInPolyTime.fst _ _
  have hhW : ComputableInPolyTime (fun p : P × List (List Bool) => hashWordAt hash p.1.1.1
      p.1.1.2.1 p.1.1.2.2.1 (BitString.lowBits p.1.1.1 p.1.1.2.2.2) p.1.2.1 p.1.2.2.2.1 p.1.2.2.1)
      (encProd projEnc (encList encBits)) (encList encUnary) :=
    hashWordAt_polyTime hhash (hk.comp hfst) (hms.comp hfst) (hks.comp hfst)
      (bitsLow_funProp (hk.comp hfst) (hidx.comp hfst))
      (hi.comp hfst) (hW.comp hfst) (hj.comp hfst)
  have hrows : ComputableInPolyTime (fun p : P × List (List Bool) =>
        p.2.map (Decoder.list Decoder.unary).decode)
      (encProd projEnc (encList encBits)) (encList (encList encUnary)) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.snd _ _)
      ((Decoder.list Decoder.unary).computableInPolyTime.comp (ComputableInPolyTime.snd _ _))
  have hdec := reduceProjDecode_polyTime (hms.comp hfst) (hks.comp hfst) (hi.comp hfst)
    (hj.comp hfst) (hv.comp hfst) (hW.comp hfst) hhW hrows
  have hmap := hqry.map_with
    (f := fun x raw => reduceProjDecode x.1.2.1 x.1.2.2.1 x.2.1 x.2.2.1 x.2.2.2.2.1 x.2.2.2.1
      (hashWordAt hash x.1.1 x.1.2.1 x.1.2.2.1 (BitString.lowBits x.1.1 x.1.2.2.2)
        x.2.1 x.2.2.2.1 x.2.2.1)
      (raw.map (Decoder.list Decoder.unary).decode))
    hdec
  exact hmap.congr fun x State oracle s =>
    congrArg (fun p => ProbOracleComp.runWith oracle p s)
      (reduceProjStepWord_eq_map hash x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2
        x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)

private def reduceStepKind0 (ms ks : List ℕ) (g : WordBMRGate)
    (st : ℕ × List (List ℕ) × List (List (List ℕ))) :
    ℕ × List (List ℕ) × List (List (List ℕ)) :=
  let L := sumModVec (sortModAt ms g.targetSort) (sortKeyLenAt ks g.targetSort)
    (g.args.map fun r => st.2.1.getD r [])
  (st.1 + 1, L :: st.2.1, st.2.2)

private theorem reduceStepKind0_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {ms ks : γ → List ℕ} {g : γ → WordBMRGate}
    {st : γ → ℕ × List (List ℕ) × List (List (List ℕ))}
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hks : ComputableInPolyTime ks encIn (encList encUnary))
    (hg : ComputableInPolyTime g encIn encWordBMRGate)
    (hst : ComputableInPolyTime st encIn
      (encProd encUnary (encProd (encList (encList encUnary))
        (encList (encList (encList encUnary)))))) :
    ComputableInPolyTime (fun x => reduceStepKind0 (ms x) (ks x) (g x) (st x)) encIn
      (encProd encUnary (encProd (encList (encList encUnary))
        (encList (encList (encList encUnary))))) := by
  dsimp only [reduceStepKind0]
  have hargs : ComputableInPolyTime
      (fun x => (g x).args.map fun r => (st x).2.1.getD r [])
      encIn (encList (encList encUnary)) :=
    ComputableInPolyTime.mapWithInput (by polytime) (by polytime)
  have hsum : ComputableInPolyTime
      (fun x => sumModVec (sortModAt (ms x) (g x).targetSort) (sortKeyLenAt (ks x) (g x).targetSort)
        ((g x).args.map fun r => (st x).2.1.getD r []))
      encIn (encList encUnary) :=
    sumModVec_polyTime (sortModAt_polyTime hms (by polytime))
      (sortKeyLenAt_polyTime hks (by polytime)) hargs (fun _ => sortModAt_pos _ _)
  polytime

private def reduceStepKind1 (ms ks : List ℕ) (sorts : List ℕ) (g : WordBMRGate)
    (st : ℕ × List (List ℕ) × List (List (List ℕ))) :
    ℕ × List (List ℕ) × List (List (List ℕ)) :=
  let i := sorts.getD g.arg 0
  let L := smulModVec (sortModAt ms i) (sortKeyLenAt ks i) g.coeff (st.2.1.getD g.arg [])
  (st.1 + 1, L :: st.2.1, st.2.2)

private theorem reduceStepKind1_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {ms ks sorts : γ → List ℕ} {g : γ → WordBMRGate}
    {st : γ → ℕ × List (List ℕ) × List (List (List ℕ))}
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hks : ComputableInPolyTime ks encIn (encList encUnary))
    (hsorts : ComputableInPolyTime sorts encIn (encList encUnary))
    (hg : ComputableInPolyTime g encIn encWordBMRGate)
    (hst : ComputableInPolyTime st encIn
      (encProd encUnary (encProd (encList (encList encUnary))
        (encList (encList (encList encUnary)))))) :
    ComputableInPolyTime (fun x => reduceStepKind1 (ms x) (ks x) (sorts x) (g x) (st x)) encIn
      (encProd encUnary (encProd (encList (encList encUnary))
        (encList (encList (encList encUnary))))) := by
  polytime [reduceStepKind1]

private def reduceStepWord (hash : List Bool → List Bool → List Bool)
    (k : ℕ) (ms ks : List ℕ) (ch : BMRChallenge)
    (st : ℕ × List (List ℕ) × List (List (List ℕ))) :
    WordOracleComp Unit (ℕ × List (List ℕ) × List (List (List ℕ))) :=
  let g := ch.circuit.gates.getD st.1 ⟨0, 0, [], 0, 0, []⟩
  let cs := evalCircuitState ms ch.circuit.inputSorts ch.input (ch.circuit.gates.take st.1)
  if g.kind = 0 then
    pure (reduceStepKind0 ms ks g st)
  else if g.kind = 1 then
    pure (reduceStepKind1 ms ks cs.1 g st)
  else
    let i := cs.1.getD g.arg 0
    let j := g.targetSort
    let W := smulModVec (sortModAt ms i) (sortKeyLenAt ks i) 1 (st.2.1.getD g.arg [])
    let v := cs.2.getD g.arg 0 % sortModAt ms i
    (fun p => (st.1 + 1, p.1 :: st.2.1, p.2 :: st.2.2)) <$>
      reduceProjStepWord hash k ms ks st.1 i j W v g.projTable

private theorem reduceStepWord_isOraclePPTOn {hash : List Bool → List Bool → List Bool}
    (hhash : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
      (encProd encBits encBits) encBits) :
    IsOraclePPTOn
      (encProd
        (encProd encUnary (encProd (encList encUnary) (encProd (encList encUnary)
          (encProd encBMRChallenge (encList (encList encUnary))))))
        (encProd encUnary (encProd (encList (encList encUnary))
          (encList (encList (encList encUnary))))))
      (encProd encUnary (encProd (encList (encList encUnary))
        (encList (encList (encList encUnary)))))
      fun p => reduceStepWord hash p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.2 := by
  let inEnc := encProd
    (encProd encUnary (encProd (encList encUnary) (encProd (encList encUnary)
      (encProd encBMRChallenge (encList (encList encUnary))))))
    (encProd encUnary (encProd (encList (encList encUnary))
      (encList (encList (encList encUnary)))))
  dsimp only [reduceStepWord]
  have hcond0 : ComputableInPolyTime
      (fun p : (ℕ × List ℕ × List ℕ × BMRChallenge × List (List ℕ)) ×
          (ℕ × List (List ℕ) × List (List (List ℕ))) =>
        decide ((p.1.2.2.2.1.circuit.gates.getD p.2.1 ⟨0, 0, [], 0, 0, []⟩).kind = 0))
      inEnc encBool := by polytime
  have hcond1 : ComputableInPolyTime
      (fun p : (ℕ × List ℕ × List ℕ × BMRChallenge × List (List ℕ)) ×
          (ℕ × List (List ℕ) × List (List (List ℕ))) =>
        decide ((p.1.2.2.2.1.circuit.gates.getD p.2.1 ⟨0, 0, [], 0, 0, []⟩).kind = 1))
      inEnc encBool := by polytime
  have hb0 := ComputableInPolyTime.isOraclePPTOn (Operation := Unit)
    (reduceStepKind0_polyTime (by polytime) (by polytime) (by polytime) (by polytime) :
      ComputableInPolyTime
        (fun p : (ℕ × List ℕ × List ℕ × BMRChallenge × List (List ℕ)) ×
            (ℕ × List (List ℕ) × List (List (List ℕ))) =>
          reduceStepKind0 p.1.2.1 p.1.2.2.1
            (p.1.2.2.2.1.circuit.gates.getD p.2.1 ⟨0, 0, [], 0, 0, []⟩) p.2)
        inEnc _)
  have hb1 := ComputableInPolyTime.isOraclePPTOn (Operation := Unit)
    (reduceStepKind1_polyTime (by polytime) (by polytime) (by polytime) (by polytime)
        (by polytime) :
      ComputableInPolyTime
        (fun p : (ℕ × List ℕ × List ℕ × BMRChallenge × List (List ℕ)) ×
            (ℕ × List (List ℕ) × List (List (List ℕ))) =>
          reduceStepKind1 p.1.2.1 p.1.2.2.1
            (evalCircuitState p.1.2.1 p.1.2.2.2.1.circuit.inputSorts p.1.2.2.2.1.input
              (p.1.2.2.2.1.circuit.gates.take p.2.1)).1
            (p.1.2.2.2.1.circuit.gates.getD p.2.1 ⟨0, 0, [], 0, 0, []⟩) p.2)
        inEnc _)
  refine IsOraclePPTOn.ite hcond0 hb0 (IsOraclePPTOn.ite hcond1 hb1 ?_)
  · have hprep : ComputableInPolyTime
        (fun p : (ℕ × List ℕ × List ℕ × BMRChallenge × List (List ℕ)) ×
            (ℕ × List (List ℕ) × List (List (List ℕ))) =>
          let cs := evalCircuitState p.1.2.1 p.1.2.2.2.1.circuit.inputSorts
            p.1.2.2.2.1.input (p.1.2.2.2.1.circuit.gates.take p.2.1)
          let g := p.1.2.2.2.1.circuit.gates.getD p.2.1 ⟨0, 0, [], 0, 0, []⟩
          let i := cs.1.getD g.arg 0
          let W := smulModVec (sortModAt p.1.2.1 i) (sortKeyLenAt p.1.2.2.1 i) 1
            (p.2.2.1.getD g.arg [])
          let v := cs.2.getD g.arg 0 % sortModAt p.1.2.1 i
          ((p.1.1, p.1.2.1, p.1.2.2.1, p.2.1), (i, g.targetSort, W, v, g.projTable)))
        inEnc
        (encProd
          (encProd encUnary (encProd (encList encUnary) (encProd (encList encUnary) encUnary)))
          (encProd encUnary (encProd encUnary (encProd (encList encUnary)
            (encProd encUnary (encList encUnary)))))) := by
      polytime
    have hp := (reduceProjStepWord_isOraclePPTOn hhash).preprocess hprep
    exact hp.map_with
      (f := fun p (res : List ℕ × List (List ℕ)) =>
        (p.2.1 + 1, res.1 :: p.2.2.1, res.2 :: p.2.2.2))
      (by polytime)

private theorem reduceProjDecode_bounds {ms ks : List ℕ} {i j v : ℕ}
    {W hW : List ℕ} {oracleRows : List (List ℕ)} :
    let out := reduceProjDecode ms ks i j v W hW oracleRows
    (out.1.length = sortKeyLenAt ks j + 1 ∧ ∀ x ∈ out.1, x < sortModAt ms j) ∧
    (out.2.length = sortModAt ms i - 1 ∧
      ∀ row ∈ out.2, row.length = sortKeyLenAt ks j + 1 ∧ ∀ x ∈ row, x < sortModAt ms j) := by
  dsimp only [reduceProjDecode]
  have hm := sortModAt_pos ms j
  refine ⟨⟨by simp [negModVec], fun x hx => ?_⟩,
    ⟨by simp, fun row hrow => ?_⟩⟩
  · simp only [negModVec, List.mem_map] at hx
    rcases hx with ⟨r, _, rfl⟩
    exact Nat.mod_lt _ hm
  · simp only [List.mem_map, List.mem_range] at hrow
    rcases hrow with ⟨r, _, rfl⟩
    exact ⟨length_le_subModVec _ _ _ _, fun x hx => mem_subModVec_lt hm _ _ hx⟩

private theorem reduceStepWord_proj_growth (hash : List Bool → List Bool → List Bool)
    (a : ℕ × List ℕ × List ℕ × BMRChallenge × List (List ℕ))
    (st next : ℕ × List (List ℕ) × List (List (List ℕ)))
    (g : WordBMRGate) (_hgdef : g = a.2.2.2.1.circuit.gates.getD st.1 ⟨0, 0, [], 0, 0, []⟩)
    (cs : List ℕ × List ℕ)
    (_hcsdef : cs = evalCircuitState a.2.1 a.2.2.2.1.circuit.inputSorts a.2.2.2.1.input
      (a.2.2.2.1.circuit.gates.take st.1))
    (i : ℕ) (_hidef : i = cs.1.getD g.arg 0)
    (W : List ℕ)
    (_hWdef : W = smulModVec (sortModAt a.2.1 i) (sortKeyLenAt a.2.2.1 i) 1 (st.2.1.getD g.arg []))
    (v : ℕ) (_hvdef : v = cs.2.getD g.arg 0 % sortModAt a.2.1 i)
    (hnext : next ∈ OracleComp.support
      ((fun p => (st.1 + 1, p.1 :: st.2.1, p.2 :: st.2.2)) <$>
        reduceProjStepWord hash a.1 a.2.1 a.2.2.1 st.1 i g.targetSort W v g.projTable)) :
    let ms := a.2.1; let ks := a.2.2.1
    let M := 2 + (encList encUnary ms).length
    let K := (encList encUnary ks).length
    let L := (2 * M + 1) * (K + 1)
    let stEnc := encProd encUnary (encProd (encList (encList encUnary))
      (encList (encList (encList encUnary))))
    (stEnc next).length ≤
      (stEnc st).length + (2 + 2 * (2 * L + 1) + (2 * (M * (2 * L + 1)) + 1)) := by
  intro ms ks M K L stEnc
  have hlabel_le : ∀ {s : ℕ} {vec : List ℕ},
      vec.length = sortKeyLenAt ks s + 1 → (∀ z ∈ vec, z < sortModAt ms s) →
      (encList encUnary vec).length ≤ L := fun hlen hlt =>
    length_encList_encUnary_le (hlen ▸ Nat.add_le_add_right (sortKeyLenAt_le_length_encList ks _) 1)
      fun z hz => (lt_of_lt_of_le (hlt z hz) (sortModAt_le_length_encList ms _)).le
  have hcons : ∀ {α : Type} (e : α ↪ List Bool) (a : α) (l : List α),
      (encList e (a :: l)).length = 2 * (e a).length + 1 + (encList e l).length := by
    intro α e a l
    simp only [Turing.MultiTapeTM.length_encList, List.map_cons, List.sum_cons]
  obtain ⟨p, hp, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
  dsimp only [reduceProjStepWord] at hp
  rw [OracleComp.mem_supportWith_bind_iff] at hp
  obtain ⟨raw, _, hraw⟩ := hp
  obtain rfl := OracleComp.eq_of_mem_supportWith_pure hraw
  let hW := hashWordAt hash a.1 a.2.1 a.2.2.1 (BitString.lowBits a.1 st.1) i W g.targetSort
  let p := reduceProjDecode ms ks i g.targetSort v W hW
    (raw.map (Decoder.list Decoder.unary).decode)
  have hb := reduceProjDecode_bounds (ms := ms) (ks := ks) (i := i) (j := g.targetSort)
    (v := v) (W := W) (hW := hW) (oracleRows := raw.map (Decoder.list Decoder.unary).decode)
  have hl := hlabel_le (s := g.targetSort) hb.1.1 hb.1.2
  have htbl : (encList (encList encUnary) p.2).length ≤ M * (2 * L + 1) := by
    have hlen : p.2.length ≤ M :=
      (hb.2.1 ▸ Nat.sub_le _ _).trans (sortModAt_le_length_encList ms _)
    have hbd := length_encList_bounded (encList encUnary) hlen
      fun row hrow => hlabel_le (s := g.targetSort) (hb.2.2 row hrow).1 (hb.2.2 row hrow).2
    nlinarith
  dsimp only [p, ms, ks, hW] at hl htbl
  simp only [stEnc, length_encProd, hcons, encUnary_apply, List.length_replicate]
  omega

private theorem reduceStepWord_growth (hash : List Bool → List Bool → List Bool)
    (a : ℕ × List ℕ × List ℕ × BMRChallenge × List (List ℕ))
    (st next : ℕ × List (List ℕ) × List (List (List ℕ)))
    (hnext : next ∈ OracleComp.support (reduceStepWord hash a.1 a.2.1 a.2.2.1 a.2.2.2.1 st)) :
    let ms := a.2.1; let ks := a.2.2.1
    let M := 2 + (encList encUnary ms).length
    let K := (encList encUnary ks).length
    let L := (2 * M + 1) * (K + 1)
    let stEnc := encProd encUnary (encProd (encList (encList encUnary))
      (encList (encList (encList encUnary))))
    (stEnc next).length ≤
      (stEnc st).length + (2 + 2 * (2 * L + 1) + (2 * (M * (2 * L + 1)) + 1)) := by
  intro ms ks M K L stEnc
  have hlabel_le : ∀ {s : ℕ} {vec : List ℕ},
      vec.length = sortKeyLenAt ks s + 1 → (∀ z ∈ vec, z < sortModAt ms s) →
      (encList encUnary vec).length ≤ L := fun hlen hlt =>
    length_encList_encUnary_le (hlen ▸ Nat.add_le_add_right (sortKeyLenAt_le_length_encList ks _) 1)
      fun z hz => (lt_of_lt_of_le (hlt z hz) (sortModAt_le_length_encList ms _)).le
  have hcons : ∀ {α : Type} (e : α ↪ List Bool) (a : α) (l : List α),
      (encList e (a :: l)).length = 2 * (e a).length + 1 + (encList e l).length := by
    intro α e a l
    simp only [Turing.MultiTapeTM.length_encList, List.map_cons, List.sum_cons]
  dsimp only [reduceStepWord, reduceStepKind0, reduceStepKind1] at hnext
  split_ifs at hnext
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hnext
    let g := a.2.2.2.1.circuit.gates.getD st.1 ⟨0, 0, [], 0, 0, []⟩
    have hlen := length_sumModVec (sortModAt ms g.targetSort) (sortKeyLenAt ks g.targetSort)
      (g.args.map fun r => st.2.1.getD r [])
    have hmem : ∀ z ∈ sumModVec (sortModAt ms g.targetSort) (sortKeyLenAt ks g.targetSort)
        (g.args.map fun r => st.2.1.getD r []), z < sortModAt ms g.targetSort :=
      fun _ hz => mem_sumModVec_lt (sortModAt_pos _ _) _ hz
    have hl := hlabel_le hlen hmem
    dsimp only [ms, ks, g] at hl
    simp only [stEnc, length_encProd, hcons, encUnary_apply, List.length_replicate]
    omega
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hnext
    let cs := evalCircuitState a.2.1 a.2.2.2.1.circuit.inputSorts a.2.2.2.1.input
      (a.2.2.2.1.circuit.gates.take st.1)
    let g := a.2.2.2.1.circuit.gates.getD st.1 ⟨0, 0, [], 0, 0, []⟩
    have hlen : (smulModVec (sortModAt ms (cs.1.getD g.arg 0))
        (sortKeyLenAt ks (cs.1.getD g.arg 0)) g.coeff (st.2.1.getD g.arg [])).length =
        sortKeyLenAt ks (cs.1.getD g.arg 0) + 1 := by simp [smulModVec]
    have hmem : ∀ z ∈ smulModVec (sortModAt ms (cs.1.getD g.arg 0))
        (sortKeyLenAt ks (cs.1.getD g.arg 0)) g.coeff (st.2.1.getD g.arg []),
        z < sortModAt ms (cs.1.getD g.arg 0) :=
      fun _ hz => mem_smulModVec_lt (sortModAt_pos _ _) _ hz
    have hl := hlabel_le hlen hmem
    dsimp only [ms, ks, cs, g] at hl
    simp only [stEnc, length_encProd, hcons, encUnary_apply, List.length_replicate]
    omega
  · exact reduceStepWord_proj_growth hash a st next _ rfl _ rfl _ rfl _ rfl _ rfl hnext

private def reduceMWord (hash : List Bool → List Bool → List Bool)
    (k : ℕ) (ms ks : List ℕ) (ch : BMRChallenge) (A : List (List ℕ)) :
    WordOracleComp Unit BMRView := do
  let fin ← OracleComp.iterate ch.circuit.gates.length (reduceStepWord hash k ms ks ch) (0, A, [])
  let cs := evalCircuitState ms ch.circuit.inputSorts ch.input ch.circuit.gates
  let outSorts := ch.circuit.outputs.map fun r => cs.1.getD r 0
  let outLabels := ch.circuit.outputs.map fun r => fin.2.1.getD r []
  let d := evalOutputsWord ms ch
  pure (BMRView.mk fin.2.2.reverse A (decodeWord ms ks outSorts outLabels d))

private theorem reduceMWord_polyBound :
    let inEnc := encProd encUnary (encProd (encList encUnary) (encProd (encList encUnary)
      (encProd encBMRChallenge (encList (encList encUnary)))))
    PolyBounded (fun a => (inEnc a).length) fun a =>
      let M := 2 + (encList encUnary a.2.1).length
      let K := (encList encUnary a.2.2.1).length
      let L := (2 * M + 1) * (K + 1)
      2 + 2 * (2 * L + 1) + (2 * (M * (2 * L + 1)) + 1) := by
  intro inEnc
  have hm : ComputableInPolyTime (fun a => a.2.1) inEnc (encList encUnary) := by polytime
  have hM := (PolyBounded.const 2).add hm.polyBounded_length
  have hk_pt : ComputableInPolyTime (fun a => a.2.2.1) inEnc (encList encUnary) := by polytime
  have hK := hk_pt.polyBounded_length
  have hL := (((PolyBounded.const 2).mul hM).add (PolyBounded.const 1)).mul
    (hK.add (PolyBounded.const 1))
  exact ((PolyBounded.const 2).add ((PolyBounded.const 2).mul
    (((PolyBounded.const 2).mul hL).add (PolyBounded.const 1)))).add
    (((PolyBounded.const 2).mul (hM.mul (((PolyBounded.const 2).mul hL).add
      (PolyBounded.const 1)))).add (PolyBounded.const 1))

private theorem reduceMWord_isOraclePPTOn {hash : List Bool → List Bool → List Bool}
    (hhash : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
      (encProd encBits encBits) encBits) :
    IsOraclePPTOn
      (encProd encUnary (encProd (encList encUnary) (encProd (encList encUnary)
        (encProd encBMRChallenge (encList (encList encUnary))))))
      encBMRView
      fun p => reduceMWord hash p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  let inEnc := encProd encUnary (encProd (encList encUnary) (encProd (encList encUnary)
    (encProd encBMRChallenge (encList (encList encUnary)))))
  let stEnc := encProd encUnary (encProd (encList (encList encUnary))
    (encList (encList (encList encUnary))))
  have hit : IsOraclePPTOn inEnc stEnc fun a =>
      OracleComp.iterate a.2.2.2.1.circuit.gates.length
        (reduceStepWord hash a.1 a.2.1 a.2.2.1 a.2.2.2.1) (0, a.2.2.2.2, []) :=
    IsOraclePPTOn.iterateWith_of_bounded_growth (by polytime) (by polytime)
      (reduceStepWord_isOraclePPTOn hhash) reduceMWord_polyBound (reduceStepWord_growth hash)
  have hfin : ComputableInPolyTime
      (fun p : (ℕ × List ℕ × List ℕ × BMRChallenge × List (List ℕ)) ×
          (ℕ × List (List ℕ) × List (List (List ℕ))) =>
        let cs := evalCircuitState p.1.2.1 p.1.2.2.2.1.circuit.inputSorts p.1.2.2.2.1.input
          p.1.2.2.2.1.circuit.gates
        let outSorts := p.1.2.2.2.1.circuit.outputs.map fun r => cs.1.getD r 0
        let outLabels := p.1.2.2.2.1.circuit.outputs.map fun r => p.2.2.1.getD r []
        let d := evalOutputsWord p.1.2.1 p.1.2.2.2.1
        BMRView.mk p.2.2.2.reverse p.1.2.2.2.2 (decodeWord p.1.2.1 p.1.2.2.1 outSorts outLabels d))
      (encProd inEnc stEnc) encBMRView := by
    have hos : ComputableInPolyTime
        (fun p : (ℕ × List ℕ × List ℕ × BMRChallenge × List (List ℕ)) ×
            (ℕ × List (List ℕ) × List (List (List ℕ))) =>
          p.1.2.2.2.1.circuit.outputs.map fun r =>
            (evalCircuitState p.1.2.1 p.1.2.2.2.1.circuit.inputSorts p.1.2.2.2.1.input
              p.1.2.2.2.1.circuit.gates).1.getD r 0)
        (encProd inEnc stEnc) (encList encUnary) :=
      ComputableInPolyTime.mapWithInput (by polytime) (by polytime)
    have hol : ComputableInPolyTime
        (fun p : (ℕ × List ℕ × List ℕ × BMRChallenge × List (List ℕ)) ×
            (ℕ × List (List ℕ) × List (List (List ℕ))) =>
          p.1.2.2.2.1.circuit.outputs.map fun r => p.2.2.1.getD r [])
        (encProd inEnc stEnc) (encList (encList encUnary)) :=
      ComputableInPolyTime.mapWithInput (by polytime) (by polytime)
    exact bmrView_mk_polyTime (by polytime) (by polytime) (decodeWord_polyTime (by polytime)
      (by polytime) hos hol (by polytime))
  exact (hit.map_with
    (f := fun a fin =>
      let cs := evalCircuitState a.2.1 a.2.2.2.1.circuit.inputSorts a.2.2.2.1.input
        a.2.2.2.1.circuit.gates
      let outSorts := a.2.2.2.1.circuit.outputs.map fun r => cs.1.getD r 0
      let outLabels := a.2.2.2.1.circuit.outputs.map fun r => fin.2.1.getD r []
      let d := evalOutputsWord a.2.1 a.2.2.2.1
      BMRView.mk fin.2.2.reverse a.2.2.2.2 (decodeWord a.2.1 a.2.2.1 outSorts outLabels d))
    hfin).congr fun _ => by simp only [reduceMWord, map_eq_pure_bind, implies_true]

/-- Strict oracle-PPT CCR reduction for BMR16 garbling at word level. -/
noncomputable def bmr16Reduction (hash : List Bool → List Bool → List Bool)
    (moduli keyLens : ℕ → List ℕ) {σ : Type} (B : ℕ → BMRAdversary σ) :
    OracleDistinguisher := fun k _ => do
  let (ch, st) ← ProbOracleComp.sample ((B k).choose ())
  if admissibleBMR k (moduli k) ch then
    let A ← ProbOracleComp.sample (sampleInputLabels k (moduli k) (keyLens k) ch.circuit.inputSorts)
    let view ← reduceMWord hash k (moduli k) (keyLens k) ch A
    ProbOracleComp.sample ((B k).guess st (some view))
  else
    ProbOracleComp.sample ((B k).guess st none)

/-- `bmr16Reduction` is strict oracle-PPT whenever `moduli`, `keyLens`, `hash`, and `B` are PPT. -/
theorem isOraclePPT_bmr16Reduction {hash : List Bool → List Bool → List Bool}
    {moduli keyLens : ℕ → List ℕ}
    (hmod : ComputableInPolyTime moduli encUnary (encList encUnary))
    (hkl : ComputableInPolyTime keyLens encUnary (encList encUnary))
    (hhash : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
      (encProd encBits encBits) encBits)
    {σ : Type} {encσ : σ ↪ List Bool} {B : ℕ → BMRAdversary σ}
    (hB : TwoStage.IsPPT encUnit encBMRChallenge (encOption encBMRView) encBool encσ B) :
    IsOraclePPT encBool (bmr16Reduction hash moduli keyLens B) := by
  have hch : IsOraclePPTOn (encProd encUnary encBits) (encProd encBMRChallenge encσ) fun p =>
      ProbOracleComp.sample ((B p.1).choose ()) :=
    IsOraclePPTOn.preprocess (prepare := fun p : ℕ × List Bool => (p.1, ()))
      (program := fun x : ℕ × Unit => ProbOracleComp.sample ((B x.1).choose x.2))
      (IsPPTOn.isOraclePPTOn (Operation := Unit) hB.choose) (by polytime)
  refine hch.bind_with ?_
  refine IsOraclePPTOn.cond (by polytime) ?_ ?_
  · have hA : IsOraclePPTOn (encProd (encProd encUnary encBits) (encProd encBMRChallenge encσ))
        (encList (encList encUnary)) fun p =>
          ProbOracleComp.sample (sampleInputLabels p.1.1 (moduli p.1.1) (keyLens p.1.1)
            p.2.1.circuit.inputSorts) :=
      IsPPTOn.isOraclePPTOn (Operation := Unit)
        (isPPTOn_sampleInputLabels (by polytime) (hmod.comp (by polytime))
          (hkl.comp (by polytime)) (by polytime))
    have hred : IsOraclePPTOn
        (encProd (encProd (encProd encUnary encBits) (encProd encBMRChallenge encσ))
          (encList (encList encUnary)))
        encBMRView
        fun p => reduceMWord hash p.1.1.1 (moduli p.1.1.1) (keyLens p.1.1.1) p.1.2.1 p.2 :=
      IsOraclePPTOn.preprocess
        (prepare := fun p : ((ℕ × List Bool) × (BMRChallenge × σ)) × List (List ℕ) =>
          (p.1.1.1, moduli p.1.1.1, keyLens p.1.1.1, p.1.2.1, p.2))
        (program := fun q : ℕ × List ℕ × List ℕ × BMRChallenge × List (List ℕ) =>
          reduceMWord hash q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
        (reduceMWord_isOraclePPTOn hhash) (by polytime)
    have hguess : IsOraclePPTOn
        (encProd (encProd (encProd encUnary encBits) (encProd encBMRChallenge encσ)) encBMRView)
        encBool
        fun p => ProbOracleComp.sample ((B p.1.1.1).guess p.1.2.2 (some p.2)) :=
      IsOraclePPTOn.preprocess
        (prepare := fun p : ((ℕ × List Bool) × (BMRChallenge × σ)) × BMRView =>
          (p.1.1.1, p.1.2.2, some p.2))
        (program := fun x : ℕ × σ × Option BMRView =>
          ProbOracleComp.sample ((B x.1).guess x.2.1 x.2.2))
        (IsPPTOn.isOraclePPTOn (Operation := Unit) hB.guess) (by polytime)
    exact ((hA.bind_with
      (second := fun (p : (ℕ × List Bool) × (BMRChallenge × σ)) (A : List (List ℕ)) =>
        reduceMWord hash p.1.1 (moduli p.1.1) (keyLens p.1.1) p.2.1 A)
      hred).bind_with
      (second := fun (p : (ℕ × List Bool) × (BMRChallenge × σ)) (view : BMRView) =>
        ProbOracleComp.sample ((B p.1.1).guess p.2.2 (some view)))
      hguess).congr fun _ _ _ _ => by rw [bind_assoc]
  · exact IsOraclePPTOn.preprocess
      (prepare := fun p : (ℕ × List Bool) × (BMRChallenge × σ) => (p.1.1, p.2.2, none))
      (program := fun x : ℕ × σ × Option BMRView =>
        ProbOracleComp.sample ((B x.1).guess x.2.1 x.2.2))
      (IsPPTOn.isOraclePPTOn (Operation := Unit) hB.guess) (by polytime)

/-! ### Legality of `bmr16Reduction` under `bmrCodec` -/

private theorem isRun_pure_iff {Q : Type} {spec : OracleSpec Q} {α : Type}
    (a b : α) (requests : List Q) :
    MixedModulus.IsRun (spec := spec) (pure a) requests b ↔ requests = [] ∧ b = a := by
  rw [show (pure a : OracleComp spec α) = PFunctor.FreeM.pure a from rfl,
    MixedModulus.IsRun.eq_1]

private theorem isRun_query_iff {Q : Type} {spec : OracleSpec Q} (q : Q)
    (requests : List Q) (a : spec q) :
    MixedModulus.IsRun (OracleComp.query (spec := spec) q) requests a ↔ requests = [q] := by
  dsimp only [OracleComp.query, PFunctor.FreeM.lift]
  rw [MixedModulus.IsRun.eq_2]
  constructor
  · rintro ⟨r, rest, hr, hrest⟩
    rw [isRun_pure_iff] at hrest
    rw [hr, hrest.1]
  · intro h
    exact ⟨a, [], h, (isRun_pure_iff a a []).mpr ⟨rfl, rfl⟩⟩

private theorem isRun_sample_right {Q : Type} {spec : Q → Type} {α : Type}
    (p : ProbComp α) (requests : List (ℕ ⊕ Q)) (b : α)
    (h : MixedModulus.IsRun (ProbOracleComp.sample (spec := spec) p) requests b) :
    requests.filterMap Sum.getRight? = [] := by
  induction p generalizing requests with
  | pure a =>
    obtain ⟨rfl, rfl⟩ := (isRun_pure_iff a b requests).mp h
    rfl
  | liftBind q next ih =>
    have hsub : ProbOracleComp.sample (spec := spec) (PFunctor.FreeM.liftBind q next) =
        OracleComp.query (Sum.inl q) >>= fun r => ProbOracleComp.sample (next r) := rfl
    rw [hsub] at h
    obtain ⟨r₁, a, r₂, h₁, h₂, rfl⟩ := MixedModulus.IsRun.bind h
    rw [(isRun_query_iff (Sum.inl q) r₁ a).mp h₁, List.filterMap_append]
    simpa only [List.filterMap_cons, Sum.getRight?, List.filterMap_nil, List.nil_append] using
      ih a r₂ h₂

private theorem isRun_adapt_queryTake {Op Q : Type} {spec : Q → Type}
    (c : OracleCodec Op Q spec) (op : Op) (req : List Bool) (cap : ℕ)
    {q : Q} (hdec : c.decodeQuery (op, req) = some q)
    {requests : List (ℕ ⊕ Q)} {out : List Bool}
    (h : MixedModulus.IsRun
      (c.adapt (List.take cap <$> ProbOracleComp.query (spec := fun _ => List Bool) (op, req)))
      requests out) :
    requests.filterMap Sum.getRight? = [q] := by
  simp only [OracleCodec.adapt, map_eq_pure_bind, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, OracleCodec.wordOracle,
    hdec] at h
  obtain ⟨r₁, a, r₂, h₁, h₂, rfl⟩ := MixedModulus.IsRun.bind h
  obtain ⟨r₁', r, r₂', hq, hp', rfl⟩ := MixedModulus.IsRun.bind h₁
  obtain ⟨rfl, _⟩ := (isRun_pure_iff _ _ r₂).mp h₂
  obtain ⟨rfl, _⟩ := (isRun_pure_iff _ _ r₂').mp hp'
  dsimp only [ProbOracleComp.query] at hq
  rw [(isRun_query_iff (spec := probOracleSpec spec) (Sum.inr q) r₁' r).mp hq]
  simp

private theorem isRun_adapt_mapM_queryTake {Op Q α : Type} {spec : Q → Type}
    (c : OracleCodec Op Q spec) (op : Op) (req : α → List Bool) (cap : ℕ) (qfn : α → Q) :
    ∀ (xs : List α) (_hdec : ∀ x ∈ xs, c.decodeQuery (op, req x) = some (qfn x))
      (requests : List (ℕ ⊕ Q)) (out : List (List Bool)),
      MixedModulus.IsRun
        (c.adapt (xs.mapM fun x =>
          List.take cap <$> ProbOracleComp.query (spec := fun _ => List Bool) (op, req x)))
        requests out →
      requests.filterMap Sum.getRight? = xs.map qfn
  | [], _, requests, out, h => by
    simp only [List.mapM_nil, OracleCodec.adapt, ProbOracleComp.simulate_pure] at h
    obtain ⟨rfl, _⟩ := (isRun_pure_iff _ _ requests).mp h
    rfl
  | x :: xs, hdec, requests, out, h => by
    simp only [List.mapM_cons, OracleCodec.adapt, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_pure] at h
    obtain ⟨r₁, r, r₂, h₁, h₂, rfl⟩ := MixedModulus.IsRun.bind h
    obtain ⟨r₂', rs, r₃, hxs, hp, rfl⟩ := MixedModulus.IsRun.bind h₂
    obtain ⟨rfl, _⟩ := (isRun_pure_iff _ _ r₃).mp hp
    rw [List.filterMap_append, List.filterMap_append,
      isRun_adapt_queryTake c op (req x) cap (hdec x (by simp)) h₁,
      isRun_adapt_mapM_queryTake c op req cap qfn xs
        (fun z hz => hdec z (by simp [hz])) r₂' rs hxs]
    simp

private theorem evalCircuitState_fst (ms inputSorts inp : List ℕ) (gates : List WordBMRGate) :
    (evalCircuitState ms inputSorts inp gates).1 = gates.foldl stepGateSorts inputSorts := by
  induction gates generalizing inputSorts inp with
  | nil => rfl
  | cons g gs ih => simp only [evalCircuitState, List.foldl_cons]; exact ih _ _

private theorem gatesOk_append (ms sorts : List ℕ) (g₁ g₂ : List WordBMRGate) :
    gatesOk ms sorts (g₁ ++ g₂) =
      (gatesOk ms sorts g₁ && gatesOk ms (g₁.foldl stepGateSorts sorts) g₂) := by
  induction g₁ generalizing sorts with
  | nil => simp [gatesOk]
  | cons g gs ih => simp only [List.cons_append, gatesOk, List.foldl_cons, Bool.and_assoc, ih]

private theorem isRun_adapt_bind_pure {Op Q α β : Type} {spec : Q → Type}
    (c : OracleCodec Op Q spec) (p : ProbOracleComp (fun _ => List Bool) α) (f : α → β)
    {requests : List (ℕ ⊕ Q)} {out : β}
    (h : MixedModulus.IsRun (c.adapt (p >>= fun x => pure (f x))) requests out) :
    ∃ x, MixedModulus.IsRun (c.adapt p) requests x ∧ out = f x := by
  simp only [OracleCodec.adapt, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure] at h
  obtain ⟨r₁, x, r₂, h₁, h₂, rfl⟩ := MixedModulus.IsRun.bind h
  obtain ⟨rfl, rfl⟩ := (isRun_pure_iff _ _ r₂).mp h₂
  exact ⟨x, by simpa only [List.append_nil, OracleCodec.adapt] using h₁, rfl⟩

private theorem zmod_sub_val_eq {m x v : ℕ} (hv : v < m) :
    ((x : ZMod m) - (v : ZMod m)).val = (x + m - v) % m := by
  have hm : v ≤ x + m := by omega
  have hcast : ((x + m - v : ℕ) : ZMod m) = (x : ZMod m) - (v : ZMod m) := by
    rw [Nat.cast_sub hm, Nat.cast_add, ZMod.natCast_self, add_zero]
  rw [← hcast, ZMod.val_natCast]

private theorem zmod_mod_sub_val_eq {m a b : ℕ} (hm : 0 < m) :
    let : NeZero m := ⟨Nat.ne_of_gt hm⟩
    ((a : ZMod m) - (b : ZMod m)).val = (a % m + m - b % m) % m := by
  let : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have h1 := zmod_sub_val_eq (m := m) (x := a % m) (v := b % m) (Nat.mod_lt b hm)
  simpa only [ZMod.natCast_mod] using h1

private theorem decode_bmrQueryWord {k : ℕ} {ms ks : List ℕ} {idx i j v x : ℕ}
    {W projTbl : List ℕ} (hi : i < ms.length) (hj : j < ms.length)
    (hv : v < sortModAt ms i) (_hx : x < sortModAt ms i)
    (hWlen : W.length = sortKeyLenAt ks i + 1) (hWlt : ∀ z ∈ W, z < sortModAt ms i) :
    let i' : Fin ms.length := ⟨i, hi⟩
    let j' : Fin ms.length := ⟨j, hj⟩
    (bmrCodec k ms ks).decodeQuery
        ((), encBMRCCRQueryWord (bmrQueryWord k ms idx i j W v projTbl x)) =
      some (bmrTweak k idx, ⟨i', j', wordToLabel ms ks i' W,
        (x : ZMod (sortModuli ms i')) - (v : ZMod (sortModuli ms i')),
        (projTbl.getD x 0 : ZMod (sortModuli ms j')) -
          (projTbl.getD v 0 : ZMod (sortModuli ms j'))⟩) := by
  intro i' j'
  dsimp only [bmrCodec]
  rw [decodeBMRQuery_eq_some_iff]
  have hlt' : ∀ z ∈ W, z < sortModuli ms i' := fun z hz => by
    rw [sortModuli_eq]; exact hWlt z hz
  have hlen' : W.length = sortKeyLens ks i' + 1 := by simpa [sortKeyLens] using hWlen
  congr 1; congr 1
  dsimp only [bmrQueryWord]
  rw [list_ofFn_bmrTweak, labelToWord_wordToLabel i' W hlen' hlt']
  have hva : (((x : ZMod (sortModuli ms i')) - (v : ZMod (sortModuli ms i'))).val) =
      (x + sortModAt ms i - v) % sortModAt ms i := by
    rw [zmod_sub_val_eq (by rw [sortModuli_eq]; exact hv), sortModuli_eq]
  have hvb : (((projTbl.getD x 0 : ZMod (sortModuli ms j')) -
        (projTbl.getD v 0 : ZMod (sortModuli ms j'))).val) =
      (projTbl.getD x 0 % sortModAt ms j + sortModAt ms j -
        projTbl.getD v 0 % sortModAt ms j) % sortModAt ms j := by
    have hz := zmod_mod_sub_val_eq (a := projTbl.getD x 0) (b := projTbl.getD v 0)
      (m := sortModuli ms j') (Nat.lt_of_lt_of_le (by omega) (two_le_sortModuli ms j'))
    rw [← sortModuli_eq ms j']
    exact hz
  simp only [hva, hvb]; rfl

private theorem ccrLegal_projRowMap {k : ℕ} {ms ks : List ℕ} {idx : ℕ}
    {i j : Fin ms.length} (W : Label (sortModuli ms) (sortKeyLens ks) i)
    (v : ℕ) (hv : v < sortModAt ms i.val) (projTbl : List ℕ) :
    let qfn := fun x : ℕ =>
      (bmrTweak k idx,
        (⟨i, j, W, (x : ZMod (sortModuli ms i)) - (v : ZMod (sortModuli ms i)),
          (projTbl.getD x 0 : ZMod (sortModuli ms j)) -
            (projTbl.getD v 0 : ZMod (sortModuli ms j))⟩ :
          CCRInput (sortModuli ms) (sortKeyLens ks)))
    let qs := (bmrQueryXs (sortModAt ms i.val) v).map qfn
    MixedModulus.CCRLegal qs ∧ ∀ q ∈ qs, q.1 = bmrTweak k idx := by
  intro qfn qs
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro q hq
    simp only [qs, List.mem_map] at hq
    obtain ⟨x, hxmem, rfl⟩ := hq
    obtain ⟨hx, hxne⟩ := (mem_bmrQueryXs_iff hv).mp hxmem
    intro ha0
    have hval := congrArg ZMod.val (sub_eq_zero.mp ha0)
    rw [ZMod.val_natCast, ZMod.val_natCast, sortModuli_eq,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hv] at hval
    exact hxne hval
  · intro q hq q' hq' hkey
    simp only [qs, List.mem_map] at hq hq'
    obtain ⟨x, hxmem, rfl⟩ := hq
    obtain ⟨y, hymem, rfl⟩ := hq'
    obtain ⟨hx, _⟩ := (mem_bmrQueryXs_iff hv).mp hxmem
    obtain ⟨hy, _⟩ := (mem_bmrQueryXs_iff hv).mp hymem
    have ha : (x : ZMod (sortModuli ms i)) - (v : ZMod (sortModuli ms i)) =
        (y : ZMod (sortModuli ms i)) - (v : ZMod (sortModuli ms i)) :=
      congrArg Prod.snd (eq_of_heq (Sigma.ext_iff.mp (Prod.mk.inj hkey).2).2)
    have hval := congrArg ZMod.val (sub_left_inj.mp ha)
    rw [ZMod.val_natCast, ZMod.val_natCast, sortModuli_eq,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hval
    subst hval; rfl
  · intro q hq
    simp only [qs, List.mem_map] at hq
    obtain ⟨x, _, rfl⟩ := hq; rfl

private theorem isRun_adapt_reduceProjStepWord {hash : List Bool → List Bool → List Bool}
    {k : ℕ} {ms ks : List ℕ} {idx i j v : ℕ} {W projTbl : List ℕ}
    (hi : i < ms.length) (hj : j < ms.length) (hv : v < sortModAt ms i)
    (hWlen : W.length = sortKeyLenAt ks i + 1) (hWlt : ∀ z ∈ W, z < sortModAt ms i)
    {requests : List (ℕ ⊕ (BitString k × CCRInput (sortModuli ms) (sortKeyLens ks)))}
    {out : List ℕ × List (List ℕ)}
    (h : MixedModulus.IsRun
      ((bmrCodec k ms ks).adapt (reduceProjStepWord hash k ms ks idx i j W v projTbl))
      requests out) :
    let qs := requests.filterMap Sum.getRight?
    MixedModulus.CCRLegal qs ∧ ∀ q ∈ qs, q.1 = bmrTweak k idx := by
  dsimp only [reduceProjStepWord] at h
  have hrew :
      (do
        let rawReplies ← (bmrQueryList k ms idx i j W v projTbl).mapM fun req =>
          List.take (replyCapWord (sortModAt ms j) (sortKeyLenAt ks j)) <$>
            ProbOracleComp.query (spec := fun _ => List Bool) ((), req)
        pure (reduceProjDecode ms ks i j v W
          (hashWordAt hash k ms ks (BitString.lowBits k idx) i W j)
          (rawReplies.map (Decoder.list Decoder.unary).decode))) =
      ((bmrQueryXs (sortModAt ms i) v).mapM fun x =>
        List.take (replyCapWord (sortModAt ms j) (sortKeyLenAt ks j)) <$>
          ProbOracleComp.query (spec := fun _ => List Bool) ((), encBMRCCRQueryWord
            (bmrQueryWord k ms idx i j W v projTbl x))) >>= fun rawReplies =>
        pure (reduceProjDecode ms ks i j v W
          (hashWordAt hash k ms ks (BitString.lowBits k idx) i W j)
          (rawReplies.map (Decoder.list Decoder.unary).decode)) := by
    simp only [bmrQueryList, List.mapM_map]; rfl
  rw [hrew] at h
  obtain ⟨raw, hraw, _⟩ := isRun_adapt_bind_pure (bmrCodec k ms ks) _ _ h
  have hmap := isRun_adapt_mapM_queryTake (bmrCodec k ms ks) ()
    (fun x => encBMRCCRQueryWord (bmrQueryWord k ms idx i j W v projTbl x))
    _ _ (bmrQueryXs (sortModAt ms i) v)
    (fun x hx =>
      decode_bmrQueryWord hi hj hv ((mem_bmrQueryXs_iff hv).mp hx).1 hWlen hWlt)
    requests raw hraw
  rw [hmap]
  exact ccrLegal_projRowMap (wordToLabel ms ks ⟨i, hi⟩ W) v hv projTbl

private theorem isRun_adapt_reduceStepWord {hash : List Bool → List Bool → List Bool}
    {k : ℕ} {ms ks : List ℕ} {ch : BMRChallenge}
    (hadm : admissibleBMR k ms ch = true)
    (st fin : ℕ × List (List ℕ) × List (List (List ℕ)))
    (hst : st.1 < ch.circuit.gates.length)
    {requests : List (ℕ ⊕ (BitString k × CCRInput (sortModuli ms) (sortKeyLens ks)))}
    (h : MixedModulus.IsRun ((bmrCodec k ms ks).adapt (reduceStepWord hash k ms ks ch st))
      requests fin) :
    let qs := requests.filterMap Sum.getRight?
    fin.1 = st.1 + 1 ∧ MixedModulus.CCRLegal qs ∧ ∀ q ∈ qs, q.1 = bmrTweak k st.1 := by
  have parts := admissibleBMR_parts hadm
  obtain ⟨hs0, hg0⟩ := (admissibleGates_spec ms ch.circuit.inputSorts ch.circuit.gates).mp parts.1
  have hsplit := List.take_append_drop st.1 ch.circuit.gates
  rw [List.drop_eq_getElem_cons hst] at hsplit
  have hgs : gatesOk ms ch.circuit.inputSorts
      (ch.circuit.gates.take st.1 ++ (ch.circuit.gates[st.1] :: ch.circuit.gates.drop (st.1 + 1))) =
      true := by
    have heq : gatesOk ms ch.circuit.inputSorts
        (ch.circuit.gates.take st.1 ++
          (ch.circuit.gates[st.1] :: ch.circuit.gates.drop (st.1 + 1))) =
        gatesOk ms ch.circuit.inputSorts ch.circuit.gates :=
      congrArg (gatesOk ms ch.circuit.inputSorts) hsplit
    exact heq.trans hg0
  rw [gatesOk_append, gatesOk, Bool.and_eq_true, Bool.and_eq_true] at hgs
  have hsorts : ∀ s ∈ (ch.circuit.gates.take st.1).foldl stepGateSorts ch.circuit.inputSorts,
      s < ms.length := foldl_stepGateSorts_lt hs0 hgs.1
  have hg_get : ch.circuit.gates.getD st.1 ⟨0, 0, [], 0, 0, []⟩ = ch.circuit.gates[st.1] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hst, Option.getD_some]
  dsimp only [reduceStepWord] at h
  rw [hg_get] at h
  split_ifs at h with h0 h1
  · simp only [OracleCodec.adapt, ProbOracleComp.simulate_pure] at h
    obtain ⟨rfl, rfl⟩ := (isRun_pure_iff _ _ requests).mp h
    exact ⟨rfl, ⟨by simp, by simp⟩, by simp⟩
  · simp only [OracleCodec.adapt, ProbOracleComp.simulate_pure] at h
    obtain ⟨rfl, rfl⟩ := (isRun_pure_iff _ _ requests).mp h
    exact ⟨rfl, ⟨by simp, by simp⟩, by simp⟩
  · have hadm2 := admissibleGate_kind2 h0 h1 hgs.2.1
    have hi : (evalCircuitState ms ch.circuit.inputSorts ch.input
        (ch.circuit.gates.take st.1)).1.getD ch.circuit.gates[st.1].arg 0 < ms.length := by
      rw [evalCircuitState_fst]
      exact hsorts _ (list_getD_mem _ hadm2.2.1 0)
    have htarget : ch.circuit.gates[st.1].targetSort < ms.length := hadm2.2.2.1
    rw [map_eq_pure_bind] at h
    obtain ⟨p, hp, rfl⟩ := isRun_adapt_bind_pure (bmrCodec k ms ks) _ _ h
    have hproj := isRun_adapt_reduceProjStepWord hi htarget
      (Nat.mod_lt _ (sortModAt_pos _ _)) (by simp [smulModVec])
      (fun _ hz => mem_smulModVec_lt (sortModAt_pos _ _) _ hz) hp
    exact ⟨rfl, hproj.1, hproj.2⟩

private theorem isRun_adapt_iterate_reduceStepWord {hash : List Bool → List Bool → List Bool}
    {k : ℕ} {ms ks : List ℕ} {ch : BMRChallenge} (hadm : admissibleBMR k ms ch = true) :
    ∀ (n : ℕ) (st fin : ℕ × List (List ℕ) × List (List (List ℕ)))
      (_hn : st.1 + n ≤ ch.circuit.gates.length)
      {requests : List (ℕ ⊕ (BitString k × CCRInput (sortModuli ms) (sortKeyLens ks)))},
      MixedModulus.IsRun
        ((bmrCodec k ms ks).adapt (OracleComp.iterate n (reduceStepWord hash k ms ks ch) st))
        requests fin →
      let qs := requests.filterMap Sum.getRight?
      fin.1 = st.1 + n ∧ MixedModulus.CCRLegal qs ∧
        ∀ q ∈ qs, ∃ idx, st.1 ≤ idx ∧ idx < st.1 + n ∧ q.1 = bmrTweak k idx
  | 0, st, fin, _, requests, h => by
    simp only [OracleComp.iterate_zero, OracleCodec.adapt, ProbOracleComp.simulate_pure] at h
    obtain ⟨rfl, rfl⟩ := (isRun_pure_iff _ _ requests).mp h
    exact ⟨rfl, ⟨by simp, by simp⟩, by simp⟩
  | n + 1, st, fin, hn, requests, h => by
    simp only [OracleComp.iterate_succ, OracleCodec.adapt, ProbOracleComp.simulate_bind] at h
    obtain ⟨r₁, mid, r₂, h₁, h₂, rfl⟩ := MixedModulus.IsRun.bind h
    have ih := isRun_adapt_iterate_reduceStepWord hadm n st mid (by omega) h₁
    have hstep := isRun_adapt_reduceStepWord hadm mid fin (by omega) h₂
    have parts := admissibleBMR_parts hadm
    have hinj := bmrTweak_injOn (k := k) (le_of_lt parts.2.1)
    rw [List.filterMap_append]
    refine ⟨by omega, ⟨fun q hq => ?_, fun q hq q' hq' hkey => ?_⟩, fun q hq => ?_⟩
    · simp only [List.mem_append] at hq
      exact hq.elim (ih.2.1.1 q) (hstep.2.1.1 q)
    · simp only [List.mem_append] at hq hq'
      rcases hq with hq₁ | hq₂ <;> rcases hq' with hq₁' | hq₂'
      · exact ih.2.1.2 q hq₁ q' hq₁' hkey
      · obtain ⟨idx, _, hlt, ht₁⟩ := ih.2.2 q hq₁
        have ht₂ := hstep.2.2 q' hq₂'
        have hfst : q.1 = q'.1 := (Prod.mk.inj hkey).1
        have heq_tw : bmrTweak k idx = bmrTweak k mid.1 := by rw [← ht₁, ← ht₂, hfst]
        have heqi := hinj (show idx < ch.circuit.gates.length by omega)
          (show mid.1 < ch.circuit.gates.length by omega) heq_tw
        rw [← ih.1] at hlt
        omega
      · obtain ⟨idx, _, hlt, ht₁⟩ := ih.2.2 q' hq₁'
        have ht₂ := hstep.2.2 q hq₂
        have hfst : q.1 = q'.1 := (Prod.mk.inj hkey).1
        have heq_tw : bmrTweak k mid.1 = bmrTweak k idx := by rw [← ht₂, ← ht₁, hfst]
        have heqi := hinj (show mid.1 < ch.circuit.gates.length by omega)
          (show idx < ch.circuit.gates.length by omega) heq_tw
        rw [← ih.1] at hlt
        omega
      · exact hstep.2.1.2 q hq₂ q' hq₂' hkey
    · simp only [List.mem_append] at hq
      rcases hq with hq₁ | hq₂
      · obtain ⟨idx, hlo, hhi, htw⟩ := ih.2.2 q hq₁
        exact ⟨idx, hlo, by omega, htw⟩
      · exact ⟨mid.1, by omega, by omega, hstep.2.2 q hq₂⟩

/-- For every `k`, `bmrCodec.adapt (bmr16Reduction ... k [])` satisfies `CCRAdversary.IsLegal`. -/
theorem isLegal_bmr16Reduction (hash : List Bool → List Bool → List Bool)
    (moduli keyLens : ℕ → List ℕ) {σ : Type} (B : ℕ → BMRAdversary σ) (k : ℕ) :
    MixedModulus.CCRAdversary.IsLegal
      ((bmrCodec k (moduli k) (keyLens k)).adapt (bmr16Reduction hash moduli keyLens B k [])) := by
  intro requests b hrun
  unfold bmr16Reduction at hrun
  simp only [OracleCodec.adapt, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_sample] at hrun
  obtain ⟨r₁, ⟨ch, st⟩, r₂, h₁, h₂, rfl⟩ := MixedModulus.IsRun.bind hrun
  rw [List.filterMap_append, isRun_sample_right _ _ _ h₁, List.nil_append]
  split_ifs at h₂ with hadm
  · simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample] at h₂
    obtain ⟨r₂a, A, r₂b, h₂a, h₂b, rfl⟩ := MixedModulus.IsRun.bind h₂
    obtain ⟨r₃a, view, r₃b, h₃a, h₃b, rfl⟩ := MixedModulus.IsRun.bind h₂b
    rw [List.filterMap_append, List.filterMap_append,
      isRun_sample_right _ _ _ h₂a, isRun_sample_right _ _ _ h₃b, List.nil_append, List.append_nil]
    dsimp only [reduceMWord] at h₃a
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure] at h₃a
    obtain ⟨r₄a, fin, r₄b, h₄a, h₄b, rfl⟩ := MixedModulus.IsRun.bind h₃a
    obtain ⟨rfl, _⟩ := (isRun_pure_iff _ _ r₄b).mp h₄b
    rw [List.append_nil]
    exact (isRun_adapt_iterate_reduceStepWord hadm ch.circuit.gates.length (0, A, []) fin
      (by simp) h₄a).2.1
  · simp only [ProbOracleComp.simulate_sample] at h₂
    rw [isRun_sample_right _ _ _ h₂]
    exact ⟨by simp, by simp⟩

/-! ### Correspondence between `bmr16Reduction` and `BMR16.reduction` -/

private theorem interpret_adapt_queryTake {Op Q : Type} {spec : Q → Type}
    (c : OracleCodec Op Q spec) (f : (q : Q) → spec q) (op : Op) (req : List Bool) (cap : ℕ)
    {q : Q} (hdec : c.decodeQuery (op, req) = some q)
    (hcap : (c.encodeReply q (f q)).length ≤ cap) :
    OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifFin fun q => (pure (f q) : ProbComp _))
        (c.adapt (List.take cap <$>
          ProbOracleComp.query (spec := fun _ => List Bool) (op, req))) =
      pure (c.encodeReply q (f q)) := by
  simp only [OracleCodec.adapt, map_eq_pure_bind, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, OracleCodec.wordOracle,
    hdec, OracleComp.interpret_bind, OracleComp.interpret_pure, ProbOracleComp.interpret_query,
    pure_bind, List.take_of_length_le hcap]

private theorem interpret_adapt_mapM_queryTake {Op Q α : Type} {spec : Q → Type}
    (c : OracleCodec Op Q spec) (f : (q : Q) → spec q) (op : Op) (req : α → List Bool)
    (cap : ℕ) (qfn : α → Q) :
    ∀ (xs : List α), (∀ x ∈ xs, c.decodeQuery (op, req x) = some (qfn x) ∧
        (c.encodeReply (qfn x) (f (qfn x))).length ≤ cap) →
      OracleComp.interpret
          (OracleComp.sumHandler ProbComp.unifFin fun q => (pure (f q) : ProbComp _))
          (c.adapt (xs.mapM fun x => List.take cap <$>
            ProbOracleComp.query (spec := fun _ => List Bool) (op, req x))) =
        pure (xs.map fun x => c.encodeReply (qfn x) (f (qfn x)))
  | [], _ => by
    simp only [List.mapM_nil, OracleCodec.adapt, ProbOracleComp.simulate_pure,
      OracleComp.interpret_pure, List.map_nil]
  | x :: xs, h => by
    have hx := h x (by simp)
    have hxs : ∀ z ∈ xs, c.decodeQuery (op, req z) = some (qfn z) ∧
        (c.encodeReply (qfn z) (f (qfn z))).length ≤ cap := fun z hz => h z (by simp [hz])
    simp only [List.mapM_cons, OracleCodec.adapt, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_pure, OracleComp.interpret_bind, OracleComp.interpret_pure,
      List.map_cons]
    rw [show ProbOracleComp.simulate (c.wordOracle ProbOracleComp.query)
          (List.take cap <$> ProbOracleComp.query (op, req x)) =
        c.adapt (List.take cap <$> ProbOracleComp.query (op, req x)) from rfl,
      show ProbOracleComp.simulate (c.wordOracle ProbOracleComp.query)
          (xs.mapM fun x => List.take cap <$> ProbOracleComp.query (op, req x)) =
        c.adapt (xs.mapM fun x => List.take cap <$> ProbOracleComp.query (op, req x)) from rfl,
      interpret_adapt_queryTake c f op (req x) cap hx.1 hx.2, pure_bind,
      interpret_adapt_mapM_queryTake c f op req cap qfn xs hxs, pure_bind]

private theorem labelToWord_getD_keyLen {ms ks : List ℕ} (i : Fin ms.length)
    (W : Label (sortModuli ms) (sortKeyLens ks) i) :
    (labelToWord i W).getD (sortKeyLenAt ks i.val) 0 % sortModAt ms i.val = W.2.val := by
  have hlen : (List.ofFn (fun r : Fin (sortKeyLens ks i) => (W.1 r).val)).length =
      sortKeyLenAt ks i.val := by simp [sortKeyLens]
  rw [labelToWord, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen])]
  simp only [hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, ← sortModuli_eq ms i]
  exact Nat.mod_eq_of_lt (ZMod.val_lt W.2)

private theorem reduceProjNegTau_eq {ms ks : List ℕ} (i : Fin ms.length)
    (W : Label (sortModuli ms) (sortKeyLens ks) i) (v : ZMod (sortModuli ms i)) :
    reduceProjNegTau ms ks i.val v.val (labelToWord i W) = (-(W.2 - v)).val := by
  rw [reduceProjNegTau, labelToWord_getD_keyLen, ← sortModuli_eq ms i,
    show -(W.2 - v) = v - W.2 by ring]
  have hz :=
    (zmod_sub_val_eq (m := sortModuli ms i) (x := v.val) (v := W.2.val) (ZMod.val_lt W.2)).symm
  simpa only [ZMod.natCast_zmod_val] using hz

private theorem reduceProjRowAt_eq {k : ℕ} {ms ks : List ℕ}
    (f : (q : BitString k × CCRInput (sortModuli ms) (sortKeyLens ks)) →
      Label (sortModuli ms) (sortKeyLens ks) q.2.target)
    (hash : List Bool → List Bool → List Bool) (idx : ℕ) (i j : Fin ms.length)
    (W : Label (sortModuli ms) (sortKeyLens ks) i) (v : ZMod (sortModuli ms i))
    (projTbl : List ℕ) (x : ℕ) :
    let hW := labelToWord j (hashAt hash k ms ks (bmrTweak k idx) i W j)
    let oracleRows := (bmrQueryXs (sortModAt ms i.val) v.val).map fun y : ℕ =>
      labelToWord j (f (bmrTweak k idx,
        ⟨i, j, W, (y : ZMod (sortModuli ms i)) - v,
          (projTbl.getD y 0 : ZMod (sortModuli ms j)) -
            (projTbl.getD v.val 0 : ZMod (sortModuli ms j))⟩))
    reduceProjRowAt (sortModAt ms i.val) v.val hW oracleRows x =
      labelToWord j (BMR16.rowsWith f (hashAt hash k ms ks) (bmrTweak k idx) W v
        (toTypedProj ms i j projTbl) (x : ZMod (sortModuli ms i))) := by
  intro hW oracleRows
  let z : ZMod (sortModuli ms i) := (x : ZMod (sortModuli ms i))
  have hxm : x % sortModAt ms i.val = z.val := by
    rw [ZMod.val_natCast, sortModuli_eq]
  dsimp only [reduceProjRowAt, BMR16.rowsWith]
  rw [hxm]
  by_cases hzv : z = v
  · have hxv : (x : ZMod (sortModuli ms i)) = v := hzv
    have hveq : z.val = v.val := congrArg ZMod.val hzv
    simp only [hW, hxv, hveq, ↓reduceIte]
  · have hne : z.val ≠ v.val := fun h => hzv (ZMod.val_injective _ h)
    have hxv : (x : ZMod (sortModuli ms i)) ≠ v := hzv
    have hlt : z.val < sortModAt ms i.val := by rw [← sortModuli_eq]; exact ZMod.val_lt z
    have hvlt : v.val < sortModAt ms i.val := by rw [← sortModuli_eq]; exact ZMod.val_lt v
    have hget := bmrQueryXs_getElem? hvlt hlt hne
    dsimp only [oracleRows]
    simp only [hne, hxv, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map, hget,
      Option.map_some, Option.getD_some, toTypedProj]
    dsimp only [z]
    rw [ZMod.natCast_zmod_val]

private theorem zmod_natCast_add_neg {m : ℕ} [NeZero m] (r : ℕ) (τ : ZMod m) :
    (((r + 1 + (-τ).val : ℕ) : ZMod m)) = ((r + 1 : ℕ) : ZMod m) - τ := by
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, sub_eq_add_neg]

private theorem interpret_adapt_reduceProjStepWord_decode {k : ℕ} {ms ks : List ℕ}
    (f : (q : BitString k × CCRInput (sortModuli ms) (sortKeyLens ks)) →
      Label (sortModuli ms) (sortKeyLens ks) q.2.target)
    (hash : List Bool → List Bool → List Bool) (idx : ℕ)
    (i j : Fin ms.length) (W : Label (sortModuli ms) (sortKeyLens ks) i)
    (v : ZMod (sortModuli ms i)) (projTbl : List ℕ) :
    let u := BMR16.rowsWith f (hashAt hash k ms ks) (bmrTweak k idx) W v
      (toTypedProj ms i j projTbl)
    let G := BMR16.reduceRows u (W.2 - v)
    let qfn : ℕ → BitString k × CCRInput (sortModuli ms) (sortKeyLens ks) := fun x =>
      (bmrTweak k idx, ⟨i, j, W, (x : ZMod (sortModuli ms i)) - v,
        (projTbl.getD x 0 : ZMod (sortModuli ms j)) -
          (projTbl.getD v.val 0 : ZMod (sortModuli ms j))⟩)
    reduceProjDecode ms ks i.val j.val v.val (labelToWord i W)
        (hashWordAt hash k ms ks (BitString.lowBits k idx) i.val (labelToWord i W) j.val)
        (((bmrQueryXs (sortModAt ms i.val) v.val).map fun x =>
          (bmrCodec k ms ks).encodeReply (qfn x) (f (qfn x))).map
            (Decoder.list Decoder.unary).decode) =
      (labelToWord j G.2,
        (List.range (sortModAt ms i.val - 1)).map fun r =>
          if hr : r < sortModAt ms i.val - 1 then
            labelToWord j (G.1 ⟨((r + 1 : ℕ) : ZMod (sortModuli ms i)),
              nzMod_cast_ne_zero (two_le_sortModuli ms i) (by rwa [sortModuli_eq])⟩)
          else []) := by
  intro u G qfn
  refine Prod.ext ?_ ?_
  · simp_rw [encodeReply_bmrCodec]
    dsimp only [reduceProjDecode, qfn]
    simp only [List.map_map, Function.comp_def, CCRInput.target,
      (Decoder.list Decoder.unary).decode_enc, ← list_ofFn_bmrTweak k idx,
      ← labelToWord_hashAt, reduceProjNegTau_eq]
    rw [reduceProjRowAt_eq, ZMod.natCast_zmod_val, ← sortModuli_eq ms j]
    change negModVec (sortModuli ms j) (sortKeyLens ks j) _ = _
    rw [← labelToWord_neg]
    rfl
  · simp_rw [encodeReply_bmrCodec]
    dsimp only [reduceProjDecode, qfn]
    simp only [List.map_map, Function.comp_def, CCRInput.target,
      (Decoder.list Decoder.unary).decode_enc, ← list_ofFn_bmrTweak k idx,
      ← labelToWord_hashAt, reduceProjNegTau_eq]
    refine List.map_congr_left fun r hr => ?_
    rw [List.mem_range] at hr
    simp only [hr, ↓reduceDIte]
    have hidx :
        (↑((r + 1 + (-(W.2 - v)).val) % sortModAt ms ↑i) : ZMod (sortModuli ms i)) =
          ↑(r + 1) - (W.2 - v) := by
      rw [← sortModuli_eq ms i, ZMod.natCast_mod, zmod_natCast_add_neg]
    rw [reduceProjRowAt_eq, reduceProjRowAt_eq, ZMod.natCast_zmod_val, hidx,
      ← sortModuli_eq ms j]
    change subModVec (sortModuli ms j) (sortKeyLens ks j) _ _ = _
    rw [← labelToWord_sub]
    rfl

private theorem interpret_adapt_reduceProjStepWord {k : ℕ} {ms ks : List ℕ}
    (f : (q : BitString k × CCRInput (sortModuli ms) (sortKeyLens ks)) →
      Label (sortModuli ms) (sortKeyLens ks) q.2.target)
    (hash : List Bool → List Bool → List Bool) (idx : ℕ)
    (i j : Fin ms.length) (W : Label (sortModuli ms) (sortKeyLens ks) i)
    (v : ZMod (sortModuli ms i)) (projTbl : List ℕ) :
    let u := BMR16.rowsWith f (hashAt hash k ms ks) (bmrTweak k idx) W v
      (toTypedProj ms i j projTbl)
    let G := BMR16.reduceRows u (W.2 - v)
    OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifFin fun q => (pure (f q) : ProbComp _))
        ((bmrCodec k ms ks).adapt
          (reduceProjStepWord hash k ms ks idx i.val j.val (labelToWord i W) v.val projTbl)) =
      pure (labelToWord j G.2,
        (List.range (sortModAt ms i.val - 1)).map fun r =>
          if hr : r < sortModAt ms i.val - 1 then
            labelToWord j (G.1 ⟨((r + 1 : ℕ) : ZMod (sortModuli ms i)),
              nzMod_cast_ne_zero (two_le_sortModuli ms i) (by rwa [sortModuli_eq])⟩)
          else []) := by
  intro u G
  dsimp only [reduceProjStepWord, OracleCodec.adapt]
  simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure,
    OracleComp.interpret_bind, OracleComp.interpret_pure]
  let qfn : ℕ → BitString k × CCRInput (sortModuli ms) (sortKeyLens ks) := fun x =>
    (bmrTweak k idx, ⟨i, j, W, (x : ZMod (sortModuli ms i)) - v,
      (projTbl.getD x 0 : ZMod (sortModuli ms j)) -
        (projTbl.getD v.val 0 : ZMod (sortModuli ms j))⟩)
  have hrew : (bmrQueryList k ms idx i.val j.val (labelToWord i W) v.val projTbl).mapM
      (fun req => List.take (replyCapWord (sortModAt ms j.val) (sortKeyLenAt ks j.val)) <$>
        ProbOracleComp.query (spec := fun _ => List Bool) ((), req)) =
      (bmrQueryXs (sortModAt ms i.val) v.val).mapM fun x =>
        List.take (replyCapWord (sortModAt ms j.val) (sortKeyLenAt ks j.val)) <$>
          ProbOracleComp.query (spec := fun _ => List Bool) ((), encBMRCCRQueryWord
            (bmrQueryWord k ms idx i.val j.val (labelToWord i W) v.val projTbl x)) := by
    simp only [bmrQueryList, List.mapM_map]; rfl
  have hvlt : v.val < sortModAt ms i.val := by rw [← sortModuli_eq]; exact ZMod.val_lt v
  have hWlen : (labelToWord i W).length = sortKeyLenAt ks i.val + 1 := by
    simp [length_labelToWord, sortKeyLens]
  have hWlt : ∀ z ∈ labelToWord i W, z < sortModAt ms i.val := fun z hz => by
    rw [← sortModuli_eq]; exact mem_labelToWord_lt i W hz
  have hmap := interpret_adapt_mapM_queryTake (bmrCodec k ms ks) f ()
    (fun x => encBMRCCRQueryWord
      (bmrQueryWord k ms idx i.val j.val (labelToWord i W) v.val projTbl x))
    (replyCapWord (sortModAt ms j.val) (sortKeyLenAt ks j.val)) qfn
    (bmrQueryXs (sortModAt ms i.val) v.val) fun x hx => by
      have hdec := decode_bmrQueryWord (k := k) (idx := idx) (projTbl := projTbl)
        i.isLt j.isLt hvlt ((mem_bmrQueryXs_iff hvlt).mp hx).1 hWlen hWlt
      have hdec' : (bmrCodec k ms ks).decodeQuery ((), encBMRCCRQueryWord
          (bmrQueryWord k ms idx i.val j.val (labelToWord i W) v.val projTbl x)) =
          some (qfn x) := by
        simpa only [Fin.eta, wordToLabel_labelToWord, ZMod.natCast_zmod_val] using hdec
      exact ⟨hdec', length_encList_labelToWord_le (qfn x) (f (qfn x))⟩
  have hmap' : OracleComp.interpret
      (OracleComp.sumHandler ProbComp.unifFin fun q => (pure (f q) : ProbComp _))
      ((bmrCodec k ms ks).adapt ((bmrQueryList k ms idx i.val j.val (labelToWord i W)
        v.val projTbl).mapM fun req =>
          List.take (replyCapWord (sortModAt ms j.val) (sortKeyLenAt ks j.val)) <$>
            ProbOracleComp.query (spec := fun _ => List Bool) ((), req))) =
      pure ((bmrQueryXs (sortModAt ms i.val) v.val).map fun x =>
        (bmrCodec k ms ks).encodeReply (qfn x) (f (qfn x))) := by
    simpa only [hrew] using hmap
  dsimp only [OracleCodec.adapt] at hmap'
  rw [hmap', pure_bind]
  exact congrArg pure (interpret_adapt_reduceProjStepWord_decode f hash idx i j W v projTbl)

private theorem reduceWith_mkAddCircuit {k : ℕ} {ms ks : List ℕ}
    (f : (q : BitString k × CCRInput (sortModuli ms) (sortKeyLens ks)) →
      Label (sortModuli ms) (sortKeyLens ks) q.2.target)
    (hash : List Bool → List Bool → List Bool) (tw : ℕ → BitString k)
    {Γ Θ : List (Fin ms.length)} {i j : Fin ms.length} (h : i = j) (args : List (Ref Γ j))
    (next : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) (i :: Γ) Θ)
    (step : ℕ) (A : Env (Label (sortModuli ms) (sortKeyLens ks)) Γ)
    (V : Env (Residue (sortModuli ms)) Γ) :
    let res := BMR16.reduceWith f (hashAt hash k ms ks) tw step (mkAddCircuit h args next) A V
    let res' := BMR16.reduceWith f (hashAt hash k ms ks) tw (step + 1) next
      (Env.cons (castLabel h.symm (args.map A.get).sum) A)
      (Env.cons (castResidue h.symm (args.map V.get).sum) V)
    tablesToWord res.1 = tablesToWord res'.1 ∧ labelEnvToWord res.2 = labelEnvToWord res'.2 := by
  cases h
  simp only [BMR16.reduceWith, mkAddCircuit, castLabel, castResidue]
  exact ⟨tablesToWord_add _ _ _, trivial⟩

private theorem reduceWith_mkMulCircuit {k : ℕ} {ms ks : List ℕ}
    (f : (q : BitString k × CCRInput (sortModuli ms) (sortKeyLens ks)) →
      Label (sortModuli ms) (sortKeyLens ks) q.2.target)
    (hash : List Bool → List Bool → List Bool) (tw : ℕ → BitString k)
    {Γ Θ : List (Fin ms.length)} {i j : Fin ms.length} (h : i = j)
    (c : ZMod (sortModuli ms j)) (arg : Ref Γ j)
    (next : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) (i :: Γ) Θ)
    (step : ℕ) (A : Env (Label (sortModuli ms) (sortKeyLens ks)) Γ)
    (V : Env (Residue (sortModuli ms)) Γ) :
    let res := BMR16.reduceWith f (hashAt hash k ms ks) tw step (mkMulCircuit h c arg next) A V
    let res' := BMR16.reduceWith f (hashAt hash k ms ks) tw (step + 1) next
      (Env.cons (castLabel h.symm (c • A.get arg)) A)
      (Env.cons (castResidue h.symm (c * V.get arg)) V)
    tablesToWord res.1 = tablesToWord res'.1 ∧ labelEnvToWord res.2 = labelEnvToWord res'.2 := by
  cases h
  simp only [BMR16.reduceWith, mkMulCircuit, castLabel, castResidue]
  exact ⟨tablesToWord_mul _ _ _ _, trivial⟩

private theorem reduceWith_mkProjCircuit {k : ℕ} {ms ks : List ℕ}
    (f : (q : BitString k × CCRInput (sortModuli ms) (sortKeyLens ks)) →
      Label (sortModuli ms) (sortKeyLens ks) q.2.target)
    (hash : List Bool → List Bool → List Bool) (tw : ℕ → BitString k)
    {Γ Θ : List (Fin ms.length)} {i i' j : Fin ms.length} (h : i = i')
    (arg : Ref Γ j) (φ : Projection (sortModuli ms) j i')
    (next : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) (i :: Γ) Θ)
    (step : ℕ) (A : Env (Label (sortModuli ms) (sortKeyLens ks)) Γ)
    (V : Env (Residue (sortModuli ms)) Γ) :
    let G := BMR16.reduceRows (BMR16.rowsWith f (hashAt hash k ms ks) (tw step)
      (A.get arg) (V.get arg) φ) ((A.get arg).2 - V.get arg)
    let res := BMR16.reduceWith f (hashAt hash k ms ks) tw step (mkProjCircuit h arg φ next) A V
    let res' := BMR16.reduceWith f (hashAt hash k ms ks) tw (step + 1) next
      (Env.cons (castLabel h.symm G.2) A) (Env.cons (castResidue h.symm (φ (V.get arg))) V)
    tablesToWord res.1 = ((List.range (sortModAt ms j.val - 1)).map fun r =>
      if hr : r < sortModAt ms j.val - 1 then
        labelToWord i' (G.1 ⟨((r + 1 : ℕ) : ZMod (sortModuli ms j)),
          nzMod_cast_ne_zero (two_le_sortModuli ms j) (by rwa [sortModuli_eq])⟩)
      else []) :: tablesToWord res'.1 ∧ labelEnvToWord res.2 = labelEnvToWord res'.2 := by
  cases h
  simp only [BMR16.reduceWith, mkProjCircuit, castLabel, castResidue]
  exact ⟨tablesToWord_proj arg φ next _, trivial⟩

private theorem reduceWith_castCircuit {k : ℕ} {ms ks : List ℕ}
    (f : (q : BitString k × CCRInput (sortModuli ms) (sortKeyLens ks)) →
      Label (sortModuli ms) (sortKeyLens ks) q.2.target)
    (hash : List Bool → List Bool → List Bool) (tw : ℕ → BitString k)
    {Γ₁ Γ₂ Θ₁ Θ₂ : List (Fin ms.length)} (hΓ : Γ₁ = Γ₂) (hΘ : Θ₁ = Θ₂)
    (C : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) Γ₁ Θ₁)
    (step : ℕ) (A : Env (Label (sortModuli ms) (sortKeyLens ks)) Γ₂)
    (V : Env (Residue (sortModuli ms)) Γ₂) :
    let r := BMR16.reduceWith f (hashAt hash k ms ks) tw step (castCircuit hΓ hΘ C) A V
    let r' := BMR16.reduceWith f (hashAt hash k ms ks) tw step C
      (castLabelEnv hΓ.symm A) (castResEnv hΓ.symm V)
    tablesToWord r.1 = tablesToWord r'.1 ∧ labelEnvToWord r.2 = labelEnvToWord r'.2 := by
  cases hΓ; cases hΘ
  exact ⟨rfl, rfl⟩

private theorem evalCircuitState_append (ms sorts vals : List ℕ) (g₁ g₂ : List WordBMRGate) :
    evalCircuitState ms sorts vals (g₁ ++ g₂) =
      let st := evalCircuitState ms sorts vals g₁
      evalCircuitState ms st.1 st.2 g₂ := by
  induction g₁ generalizing sorts vals with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append, evalCircuitState]; exact ih _ _

private theorem evalGateVal_mul_eq {ms sorts : List ℕ} {hs : ∀ s ∈ sorts, s < ms.length}
    (V : Env (Residue (sortModuli ms)) (toTypedSorts ms sorts hs))
    {g : WordBMRGate} (h0 : g.kind ≠ 0) (h1 : g.kind = 1)
    (hadm : g.arg < sorts.length) :
    let j : Fin ms.length := ⟨sorts.getD g.arg 0, hs _ (list_getD_mem sorts hadm 0)⟩
    evalGateVal ms sorts (residueEnvToWord V) g =
      ((g.coeff : ZMod (sortModuli ms j)) * V.get (toTypedRefRaw ms sorts hs g.arg hadm)).val := by
  dsimp only [evalGateVal]
  rw [ite_eq_right h0, ite_eq_left h1, getD_residueEnvToWord V g.arg hadm]
  let j : Fin ms.length := ⟨sorts.getD g.arg 0, hs _ (list_getD_mem sorts hadm 0)⟩
  rw [show sortModAt ms (sorts.getD g.arg 0) = sortModuli ms j from (sortModuli_eq ms j).symm,
    ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]

private theorem evalGateVal_proj_eq {ms sorts : List ℕ} {hs : ∀ s ∈ sorts, s < ms.length}
    (V : Env (Residue (sortModuli ms)) (toTypedSorts ms sorts hs))
    {g : WordBMRGate} (h0 : g.kind ≠ 0) (h1 : g.kind ≠ 1)
    (hadm : g.arg < sorts.length) (ht : g.targetSort < ms.length) :
    let j : Fin ms.length := ⟨sorts.getD g.arg 0, hs _ (list_getD_mem sorts hadm 0)⟩
    let i' : Fin ms.length := ⟨g.targetSort, ht⟩
    evalGateVal ms sorts (residueEnvToWord V) g =
      (toTypedProj ms j i' g.projTable (V.get (toTypedRefRaw ms sorts hs g.arg hadm))).val := by
  dsimp only [evalGateVal]
  rw [ite_eq_right h0, ite_eq_right h1, getD_residueEnvToWord V g.arg hadm, toTypedProj]
  let i' : Fin ms.length := ⟨g.targetSort, ht⟩
  rw [show sortModAt ms g.targetSort = sortModuli ms i' from (sortModuli_eq ms i').symm,
    ZMod.val_natCast]

private theorem smulModVec_mod_left {m len c : ℕ} (a : List ℕ) :
    smulModVec m len (c % m) a = smulModVec m len c a := by
  simp only [smulModVec]
  refine List.map_congr_left fun r _ => ?_
  rw [Nat.mod_mul_mod]

private theorem interpret_adapt_reduceStepWord_kind0 {k : ℕ} {ms ks : List ℕ}
    (f : (q : BitString k × CCRInput (sortModuli ms) (sortKeyLens ks)) →
      Label (sortModuli ms) (sortKeyLens ks) q.2.target)
    (hash : List Bool → List Bool → List Bool) (ch : BMRChallenge)
    {consumed gs : List WordBMRGate} {g : WordBMRGate} {sorts : List ℕ}
    (hsplit : ch.circuit.gates = consumed ++ (g :: gs))
    (hs : ∀ s ∈ sorts, s < ms.length) (hg : gatesOk ms sorts (g :: gs) = true)
    (h0 : g.kind = 0) (A : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts hs))
    (revTables : List (List (List ℕ))) :
    let hga := gatesOk_head hg
    let hadm := admissibleGate_kind0 h0 hga
    let outIdx : Fin ms.length := ⟨gateOutSort sorts g, admissibleGate_gateOutSort_lt hs hga⟩
    let j : Fin ms.length := ⟨g.targetSort, hadm.1⟩
    let heq : outIdx = j :=
      Fin.ext (by dsimp only [outIdx, j, gateOutSort]; simp [show g.kind ≠ 1 by omega])
    OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifFin fun q => (pure (f q) : ProbComp _))
        ((bmrCodec k ms ks).adapt
          (reduceStepWord hash k ms ks ch (consumed.length, labelEnvToWord A, revTables))) =
      pure ((consumed ++ [g]).length,
        labelEnvToWord (castLabelEnv (toTypedSorts_stepGateSorts hs hga).symm
          (Env.cons (castLabel heq.symm ((toTypedArgs ms sorts hs j g.args hadm.2).map A.get).sum)
            A)),
        revTables) := by
  intro hga hadm outIdx j heq
  have htake : ch.circuit.gates.take consumed.length = consumed := by rw [hsplit, List.take_left]
  have hget : ch.circuit.gates.getD consumed.length ⟨0, 0, [], 0, 0, []⟩ = g := by
    rw [hsplit, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl,
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  dsimp only [reduceStepWord]
  rw [htake, hget, ite_eq_left h0]
  simp only [OracleCodec.adapt, ProbOracleComp.simulate_pure, OracleComp.interpret_pure,
    reduceStepKind0]
  rw [List.length_append, List.length_singleton,
    labelEnvToWord_castLabelEnv_cons (toTypedSorts_stepGateSorts hs hga).symm heq.symm,
    foldl_garbleStep_add_eq A j g.args hadm.2]

private theorem interpret_adapt_reduceStepWord_kind1 {k : ℕ} {ms ks : List ℕ}
    (f : (q : BitString k × CCRInput (sortModuli ms) (sortKeyLens ks)) →
      Label (sortModuli ms) (sortKeyLens ks) q.2.target)
    (hash : List Bool → List Bool → List Bool) (ch : BMRChallenge)
    {consumed gs : List WordBMRGate} {g : WordBMRGate} {sorts : List ℕ}
    (hsplit : ch.circuit.gates = consumed ++ (g :: gs))
    (hsorts : (evalCircuitState ms ch.circuit.inputSorts ch.input consumed).1 = sorts)
    (hs : ∀ s ∈ sorts, s < ms.length) (hg : gatesOk ms sorts (g :: gs) = true)
    (h0 : g.kind ≠ 0) (h1 : g.kind = 1)
    (A : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts hs))
    (revTables : List (List (List ℕ))) :
    let hga := gatesOk_head hg
    let hadm := admissibleGate_kind1 h0 h1 hga
    let outIdx : Fin ms.length := ⟨gateOutSort sorts g, admissibleGate_gateOutSort_lt hs hga⟩
    let j : Fin ms.length := ⟨sorts.getD g.arg 0, hs _ (list_getD_mem sorts hadm.1 0)⟩
    let heq : outIdx = j := Fin.ext (by dsimp only [outIdx, j, gateOutSort]; simp [h1])
    OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifFin fun q => (pure (f q) : ProbComp _))
        ((bmrCodec k ms ks).adapt
          (reduceStepWord hash k ms ks ch (consumed.length, labelEnvToWord A, revTables))) =
      pure ((consumed ++ [g]).length,
        labelEnvToWord (castLabelEnv (toTypedSorts_stepGateSorts hs hga).symm
          (Env.cons (castLabel heq.symm
            ((g.coeff : ZMod (sortModuli ms j)) • A.get (toTypedRefRaw ms sorts hs g.arg hadm.1)))
            A)),
        revTables) := by
  intro hga hadm outIdx j heq
  have htake : ch.circuit.gates.take consumed.length = consumed := by rw [hsplit, List.take_left]
  have hget : ch.circuit.gates.getD consumed.length ⟨0, 0, [], 0, 0, []⟩ = g := by
    rw [hsplit, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl,
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  dsimp only [reduceStepWord]
  rw [htake, hget, ite_eq_right h0, ite_eq_left h1, hsorts]
  simp only [OracleCodec.adapt, ProbOracleComp.simulate_pure, OracleComp.interpret_pure,
    reduceStepKind1]
  have hlhs : smulModVec (sortModAt ms (sorts.getD g.arg 0))
      (sortKeyLenAt ks (sorts.getD g.arg 0)) g.coeff
      (labelToWord j (A.get (toTypedRefRaw ms sorts hs g.arg hadm.1))) =
      smulModVec (sortModuli ms j) (sortKeyLens ks j)
        (g.coeff : ZMod (sortModuli ms j)).val
        (labelToWord j (A.get (toTypedRefRaw ms sorts hs g.arg hadm.1))) := by
    let m0 := sortModAt ms (sorts.getD g.arg 0)
    have hm : m0 = sortModuli ms j := (sortModuli_eq ms j).symm
    rw [ZMod.val_natCast]
    calc smulModVec m0 (sortKeyLenAt ks (sorts.getD g.arg 0)) g.coeff
          (labelToWord j (A.get (toTypedRefRaw ms sorts hs g.arg hadm.1)))
        = smulModVec m0 (sortKeyLenAt ks (sorts.getD g.arg 0)) (g.coeff % m0)
            (labelToWord j (A.get (toTypedRefRaw ms sorts hs g.arg hadm.1))) := by
          rw [smulModVec_mod_left]
      _ = smulModVec (sortModuli ms j) (sortKeyLens ks j) (g.coeff % sortModuli ms j)
            (labelToWord j (A.get (toTypedRefRaw ms sorts hs g.arg hadm.1))) :=
          congrArg₂ (fun m c => smulModVec m (sortKeyLenAt ks (sorts.getD g.arg 0)) c
            (labelToWord j (A.get (toTypedRefRaw ms sorts hs g.arg hadm.1))))
            hm (congrArg (g.coeff % ·) hm)
  rw [List.length_append, List.length_singleton,
    labelEnvToWord_castLabelEnv_cons (toTypedSorts_stepGateSorts hs hga).symm heq.symm,
    labelToWord_smul, getD_labelEnvToWord A g.arg hadm.1, ← hlhs]

private theorem interpret_adapt_reduceStepWord_kind2 {k : ℕ} {ms ks : List ℕ}
    (f : (q : BitString k × CCRInput (sortModuli ms) (sortKeyLens ks)) →
      Label (sortModuli ms) (sortKeyLens ks) q.2.target)
    (hash : List Bool → List Bool → List Bool) (ch : BMRChallenge)
    {consumed gs : List WordBMRGate} {g : WordBMRGate} {sorts : List ℕ}
    (hsplit : ch.circuit.gates = consumed ++ (g :: gs))
    (hsorts : (evalCircuitState ms ch.circuit.inputSorts ch.input consumed).1 = sorts)
    (hs : ∀ s ∈ sorts, s < ms.length) (hg : gatesOk ms sorts (g :: gs) = true)
    (h0 : g.kind ≠ 0) (h1 : g.kind ≠ 1)
    (A : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts hs))
    (V : Env (Residue (sortModuli ms)) (toTypedSorts ms sorts hs))
    (hvals : residueEnvToWord V = (evalCircuitState ms ch.circuit.inputSorts ch.input consumed).2)
    (revTables : List (List (List ℕ))) :
    let hga := gatesOk_head hg
    let hadm := admissibleGate_kind2 h0 h1 hga
    let outIdx : Fin ms.length := ⟨gateOutSort sorts g, admissibleGate_gateOutSort_lt hs hga⟩
    let j : Fin ms.length := ⟨sorts.getD g.arg 0, hs _ (list_getD_mem sorts hadm.2.1 0)⟩
    let i' : Fin ms.length := ⟨g.targetSort, hadm.2.2.1⟩
    let heq : outIdx = i' := Fin.ext (by dsimp only [outIdx, i', gateOutSort]; simp [h1])
    let ref := toTypedRefRaw ms sorts hs g.arg hadm.2.1
    let G := BMR16.reduceRows (BMR16.rowsWith f (hashAt hash k ms ks) (bmrTweak k consumed.length)
      (A.get ref) (V.get ref) (toTypedProj ms j i' g.projTable)) ((A.get ref).2 - V.get ref)
    OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifFin fun q => (pure (f q) : ProbComp _))
        ((bmrCodec k ms ks).adapt
          (reduceStepWord hash k ms ks ch (consumed.length, labelEnvToWord A, revTables))) =
      pure ((consumed ++ [g]).length,
        labelEnvToWord (castLabelEnv (toTypedSorts_stepGateSorts hs hga).symm
          (Env.cons (castLabel heq.symm G.2) A)),
        ((List.range (sortModAt ms j.val - 1)).map fun r =>
          if hr : r < sortModAt ms j.val - 1 then
            labelToWord i' (G.1 ⟨((r + 1 : ℕ) : ZMod (sortModuli ms j)),
              nzMod_cast_ne_zero (two_le_sortModuli ms j) (by rwa [sortModuli_eq])⟩)
          else []) :: revTables) := by
  intro hga hadm outIdx j i' heq ref G
  have htake : ch.circuit.gates.take consumed.length = consumed := by rw [hsplit, List.take_left]
  have hget : ch.circuit.gates.getD consumed.length ⟨0, 0, [], 0, 0, []⟩ = g := by
    rw [hsplit, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl,
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  have hW : smulModVec (sortModAt ms (sorts.getD g.arg 0))
      (sortKeyLenAt ks (sorts.getD g.arg 0)) 1 ((labelEnvToWord A).getD g.arg []) =
      labelToWord j (A.get ref) := by
    have hm := two_le_sortModuli ms j
    have h1v : (1 : ZMod (sortModuli ms j)).val = 1 := by
      rw [← Nat.cast_one (R := ZMod (sortModuli ms j)), ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega)]
    rw [getD_labelEnvToWord A g.arg hadm.2.1]
    conv_rhs => rw [← one_smul (ZMod (sortModuli ms j)) (A.get ref), labelToWord_smul, h1v]
    simp only [j, ref, sortKeyLens, sortModuli_eq]
  have hv : (evalCircuitState ms ch.circuit.inputSorts ch.input consumed).2.getD g.arg 0 %
      sortModAt ms (sorts.getD g.arg 0) = (V.get ref).val := by
    rw [← hvals, getD_residueEnvToWord V g.arg hadm.2.1]
    exact Nat.mod_eq_of_lt ((ZMod.val_lt (V.get ref)).trans_eq (sortModuli_eq ms j))
  dsimp only [reduceStepWord]
  rw [htake, hget, ite_eq_right h0, ite_eq_right h1, hsorts, hW, hv, map_eq_pure_bind,
    OracleCodec.adapt]
  simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure,
    OracleComp.interpret_bind, OracleComp.interpret_pure]
  have hproj := interpret_adapt_reduceProjStepWord f hash consumed.length j i' (A.get ref)
    (V.get ref) g.projTable
  dsimp only [OracleCodec.adapt] at hproj
  rw [hproj, pure_bind, List.length_append, List.length_singleton,
    labelEnvToWord_castLabelEnv_cons (toTypedSorts_stepGateSorts hs hga).symm heq.symm]

private def gatherIterState (outs : List ℕ) (p : ℕ × List (List ℕ) × List (List (List ℕ))) :
    ℕ × List (List ℕ) × List (List (List ℕ)) :=
  (p.1, outs.map fun r => p.2.1.getD r [], p.2.2)

private theorem interpret_adapt_iterate_kind0 {k : ℕ} {ms ks : List ℕ}
    (f : (q : BitString k × CCRInput (sortModuli ms) (sortKeyLens ks)) →
      Label (sortModuli ms) (sortKeyLens ks) q.2.target)
    (hash : List Bool → List Bool → List Bool) (ch : BMRChallenge)
    {consumed gs : List WordBMRGate} {g : WordBMRGate} {sorts : List ℕ}
    (hsplit : ch.circuit.gates = consumed ++ (g :: gs))
    (hsplit' : ch.circuit.gates = (consumed ++ [g]) ++ gs)
    (hs : ∀ s ∈ sorts, s < ms.length) (hg : gatesOk ms sorts (g :: gs) = true)
    (ho : ∀ r ∈ ch.circuit.outputs, r < ((g :: gs).foldl stepGateSorts sorts).length)
    (h0 : g.kind = 0) (A : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts hs))
    (V : Env (Residue (sortModuli ms)) (toTypedSorts ms sorts hs))
    (hvals : residueEnvToWord V = (evalCircuitState ms ch.circuit.inputSorts ch.input consumed).2)
    (hst' : evalCircuitState ms ch.circuit.inputSorts ch.input (consumed ++ [g]) =
      (stepGateSorts sorts g, evalGateVal ms sorts (residueEnvToWord V) g ::
        (evalCircuitState ms ch.circuit.inputSorts ch.input consumed).2))
    (revTables : List (List (List ℕ)))
    (ih : ∀ (consumed' : List WordBMRGate) (sorts' : List ℕ),
      ch.circuit.gates = consumed' ++ gs →
      (evalCircuitState ms ch.circuit.inputSorts ch.input consumed').1 = sorts' →
      ∀ (hs' : ∀ s ∈ sorts', s < ms.length) (hg' : gatesOk ms sorts' gs = true)
        (ho' : ∀ r ∈ ch.circuit.outputs, r < (gs.foldl stepGateSorts sorts').length)
        (A' : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts' hs'))
        (V' : Env (Residue (sortModuli ms)) (toTypedSorts ms sorts' hs')),
        residueEnvToWord V' = (evalCircuitState ms ch.circuit.inputSorts ch.input consumed').2 →
        ∀ revT',
          let C' := toTypedCircuitFrom ms sorts' hs' gs hg' ch.circuit.outputs ho'
          let N' := BMR16.reduceWith f (hashAt hash k ms ks) (bmrTweak k) consumed'.length C' A' V'
          (gatherIterState ch.circuit.outputs <$> OracleComp.interpret
            (OracleComp.sumHandler ProbComp.unifFin fun q => (pure (f q) : ProbComp _))
            ((bmrCodec k ms ks).adapt (OracleComp.iterate gs.length
              (reduceStepWord hash k ms ks ch) (consumed'.length, labelEnvToWord A', revT')))) =
            pure (ch.circuit.gates.length, labelEnvToWord N'.2,
              (tablesToWord N'.1).reverse ++ revT')) :
    let C := toTypedCircuitFrom ms sorts hs (g :: gs) hg ch.circuit.outputs ho
    let N := BMR16.reduceWith f (hashAt hash k ms ks) (bmrTweak k) consumed.length C A V
    (gatherIterState ch.circuit.outputs <$> OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifFin fun q => (pure (f q) : ProbComp _))
        (ProbOracleComp.simulate ((bmrCodec k ms ks).wordOracle ProbOracleComp.query)
            (reduceStepWord hash k ms ks ch (consumed.length, labelEnvToWord A, revTables)) >>=
          fun st => ProbOracleComp.simulate ((bmrCodec k ms ks).wordOracle ProbOracleComp.query)
            (OracleComp.iterate gs.length (reduceStepWord hash k ms ks ch) st))) =
      pure (ch.circuit.gates.length, labelEnvToWord N.2,
        (tablesToWord N.1).reverse ++ revTables) := by
  have hga := gatesOk_head hg; have hadm := admissibleGate_kind0 h0 hga
  let j : Fin ms.length := ⟨g.targetSort, hadm.1⟩
  let outIdx : Fin ms.length := ⟨gateOutSort sorts g, admissibleGate_gateOutSort_lt hs hga⟩
  have heq : outIdx = j :=
    Fin.ext (by dsimp only [outIdx, j, gateOutSort]; simp [show g.kind ≠ 1 by omega])
  let A' := castLabelEnv (toTypedSorts_stepGateSorts hs hga).symm
    (Env.cons (castLabel heq.symm ((toTypedArgs ms sorts hs j g.args hadm.2).map A.get).sum) A)
  let V' := castResEnv (toTypedSorts_stepGateSorts hs hga).symm
    (Env.cons (castResidue heq.symm ((toTypedArgs ms sorts hs j g.args hadm.2).map V.get).sum) V)
  have hV' : residueEnvToWord V' =
      (evalCircuitState ms ch.circuit.inputSorts ch.input (consumed ++ [g])).2 := by
    dsimp only [V']
    rw [hst', residueEnvToWord_castResEnv_cons, evalGateVal_add_eq V h0 hadm]
    dsimp only; rw [hvals]
  have hih := ih (consumed ++ [g]) (stepGateSorts sorts g) hsplit' (by rw [hst'])
    (stepGateSorts_mem_lt hs hga) (gatesOk_tail hg) (foldl_stepGateSorts_tail_lt ho) A' V' hV'
    revTables
  have hstep := interpret_adapt_reduceStepWord_kind0 f hash ch hsplit hs hg h0 A revTables
  dsimp only [OracleCodec.adapt] at hstep hih
  rw [OracleComp.interpret_bind, map_eq_pure_bind, bind_assoc, hstep, pure_bind,
    ← map_eq_pure_bind, hih]
  let nextC := toTypedCircuitFrom ms (stepGateSorts sorts g) (stepGateSorts_mem_lt hs hga) gs
    (gatesOk_tail hg) ch.circuit.outputs (foldl_stepGateSorts_tail_lt ho)
  let nextC' := castCircuit (toTypedSorts_stepGateSorts hs hga)
    (toTypedOutSorts_tail hs hg ho) nextC
  have hlen : consumed.length + 1 = (consumed ++ [g]).length := by simp
  have hr1 := reduceWith_mkAddCircuit f hash (bmrTweak k) heq
    (toTypedArgs ms sorts hs j g.args hadm.2) nextC' consumed.length A V
  have hr2 := reduceWith_castCircuit f hash (bmrTweak k) (toTypedSorts_stepGateSorts hs hga)
    (toTypedOutSorts_tail hs hg ho) nextC (consumed.length + 1)
    (Env.cons (castLabel heq.symm ((toTypedArgs ms sorts hs j g.args hadm.2).map A.get).sum) A)
    (Env.cons (castResidue heq.symm ((toTypedArgs ms sorts hs j g.args hadm.2).map V.get).sum) V)
  refine congrArg pure (Prod.ext rfl (Prod.ext ?_ ?_))
  · dsimp only [A', V'] at *; rw [toTypedCircuitFrom_cons_kind0 (hg := hg) (ho := ho) h0]
    simpa only [hlen] using (hr1.2.trans hr2.2).symm
  · dsimp only [A', V'] at *; rw [toTypedCircuitFrom_cons_kind0 (hg := hg) (ho := ho) h0]
    simpa only [hlen] using congrArg (·.reverse ++ revTables) (hr1.1.trans hr2.1).symm

private theorem interpret_adapt_iterate_kind1 {k : ℕ} {ms ks : List ℕ}
    (f : (q : BitString k × CCRInput (sortModuli ms) (sortKeyLens ks)) →
      Label (sortModuli ms) (sortKeyLens ks) q.2.target)
    (hash : List Bool → List Bool → List Bool) (ch : BMRChallenge)
    {consumed gs : List WordBMRGate} {g : WordBMRGate} {sorts : List ℕ}
    (hsplit : ch.circuit.gates = consumed ++ (g :: gs))
    (hsplit' : ch.circuit.gates = (consumed ++ [g]) ++ gs)
    (hsorts : (evalCircuitState ms ch.circuit.inputSorts ch.input consumed).1 = sorts)
    (hs : ∀ s ∈ sorts, s < ms.length) (hg : gatesOk ms sorts (g :: gs) = true)
    (ho : ∀ r ∈ ch.circuit.outputs, r < ((g :: gs).foldl stepGateSorts sorts).length)
    (h0 : g.kind ≠ 0) (h1 : g.kind = 1)
    (A : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts hs))
    (V : Env (Residue (sortModuli ms)) (toTypedSorts ms sorts hs))
    (hvals : residueEnvToWord V = (evalCircuitState ms ch.circuit.inputSorts ch.input consumed).2)
    (hst' : evalCircuitState ms ch.circuit.inputSorts ch.input (consumed ++ [g]) =
      (stepGateSorts sorts g, evalGateVal ms sorts (residueEnvToWord V) g ::
        (evalCircuitState ms ch.circuit.inputSorts ch.input consumed).2))
    (revTables : List (List (List ℕ)))
    (ih : ∀ (consumed' : List WordBMRGate) (sorts' : List ℕ),
      ch.circuit.gates = consumed' ++ gs →
      (evalCircuitState ms ch.circuit.inputSorts ch.input consumed').1 = sorts' →
      ∀ (hs' : ∀ s ∈ sorts', s < ms.length) (hg' : gatesOk ms sorts' gs = true)
        (ho' : ∀ r ∈ ch.circuit.outputs, r < (gs.foldl stepGateSorts sorts').length)
        (A' : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts' hs'))
        (V' : Env (Residue (sortModuli ms)) (toTypedSorts ms sorts' hs')),
        residueEnvToWord V' = (evalCircuitState ms ch.circuit.inputSorts ch.input consumed').2 →
        ∀ revT',
          let C' := toTypedCircuitFrom ms sorts' hs' gs hg' ch.circuit.outputs ho'
          let N' := BMR16.reduceWith f (hashAt hash k ms ks) (bmrTweak k) consumed'.length C' A' V'
          (gatherIterState ch.circuit.outputs <$> OracleComp.interpret
            (OracleComp.sumHandler ProbComp.unifFin fun q => (pure (f q) : ProbComp _))
            ((bmrCodec k ms ks).adapt (OracleComp.iterate gs.length
              (reduceStepWord hash k ms ks ch) (consumed'.length, labelEnvToWord A', revT')))) =
            pure (ch.circuit.gates.length, labelEnvToWord N'.2,
              (tablesToWord N'.1).reverse ++ revT')) :
    let C := toTypedCircuitFrom ms sorts hs (g :: gs) hg ch.circuit.outputs ho
    let N := BMR16.reduceWith f (hashAt hash k ms ks) (bmrTweak k) consumed.length C A V
    (gatherIterState ch.circuit.outputs <$> OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifFin fun q => (pure (f q) : ProbComp _))
        (ProbOracleComp.simulate ((bmrCodec k ms ks).wordOracle ProbOracleComp.query)
            (reduceStepWord hash k ms ks ch (consumed.length, labelEnvToWord A, revTables)) >>=
          fun st => ProbOracleComp.simulate ((bmrCodec k ms ks).wordOracle ProbOracleComp.query)
            (OracleComp.iterate gs.length (reduceStepWord hash k ms ks ch) st))) =
      pure (ch.circuit.gates.length, labelEnvToWord N.2,
        (tablesToWord N.1).reverse ++ revTables) := by
  have hga := gatesOk_head hg; have hadm := admissibleGate_kind1 h0 h1 hga
  let j : Fin ms.length := ⟨sorts.getD g.arg 0, hs _ (list_getD_mem sorts hadm.1 0)⟩
  let outIdx : Fin ms.length := ⟨gateOutSort sorts g, admissibleGate_gateOutSort_lt hs hga⟩
  have heq : outIdx = j := Fin.ext (by dsimp only [outIdx, j, gateOutSort]; simp [h1])
  let A' := castLabelEnv (toTypedSorts_stepGateSorts hs hga).symm
    (Env.cons (castLabel heq.symm ((g.coeff : ZMod (sortModuli ms j)) •
      A.get (toTypedRefRaw ms sorts hs g.arg hadm.1))) A)
  let V' := castResEnv (toTypedSorts_stepGateSorts hs hga).symm
    (Env.cons (castResidue heq.symm ((g.coeff : ZMod (sortModuli ms j)) *
      V.get (toTypedRefRaw ms sorts hs g.arg hadm.1))) V)
  have hV' : residueEnvToWord V' =
      (evalCircuitState ms ch.circuit.inputSorts ch.input (consumed ++ [g])).2 := by
    dsimp only [V']
    rw [hst', residueEnvToWord_castResEnv_cons, evalGateVal_mul_eq V h0 h1 hadm.1]
    dsimp only; rw [hvals]
  have hih := ih (consumed ++ [g]) (stepGateSorts sorts g) hsplit' (by rw [hst'])
    (stepGateSorts_mem_lt hs hga) (gatesOk_tail hg) (foldl_stepGateSorts_tail_lt ho) A' V' hV'
    revTables
  have hstep := interpret_adapt_reduceStepWord_kind1 f hash ch hsplit hsorts hs hg h0 h1 A revTables
  dsimp only [OracleCodec.adapt] at hstep hih
  rw [OracleComp.interpret_bind, map_eq_pure_bind, bind_assoc, hstep, pure_bind,
    ← map_eq_pure_bind, hih]
  let nextC := toTypedCircuitFrom ms (stepGateSorts sorts g) (stepGateSorts_mem_lt hs hga) gs
    (gatesOk_tail hg) ch.circuit.outputs (foldl_stepGateSorts_tail_lt ho)
  let nextC' := castCircuit (toTypedSorts_stepGateSorts hs hga)
    (toTypedOutSorts_tail hs hg ho) nextC
  have hlen : consumed.length + 1 = (consumed ++ [g]).length := by simp
  have hr1 := reduceWith_mkMulCircuit f hash (bmrTweak k) heq
    (g.coeff : ZMod (sortModuli ms j)) (toTypedRefRaw ms sorts hs g.arg hadm.1) nextC'
    consumed.length A V
  have hr2 := reduceWith_castCircuit f hash (bmrTweak k) (toTypedSorts_stepGateSorts hs hga)
    (toTypedOutSorts_tail hs hg ho) nextC (consumed.length + 1)
    (Env.cons (castLabel heq.symm ((g.coeff : ZMod (sortModuli ms j)) •
      A.get (toTypedRefRaw ms sorts hs g.arg hadm.1))) A)
    (Env.cons (castResidue heq.symm ((g.coeff : ZMod (sortModuli ms j)) *
      V.get (toTypedRefRaw ms sorts hs g.arg hadm.1))) V)
  refine congrArg pure (Prod.ext rfl (Prod.ext ?_ ?_))
  · dsimp only [A', V'] at *; rw [toTypedCircuitFrom_cons_kind1 (hg := hg) (ho := ho) h0 h1]
    simpa only [hlen] using (hr1.2.trans hr2.2).symm
  · dsimp only [A', V'] at *; rw [toTypedCircuitFrom_cons_kind1 (hg := hg) (ho := ho) h0 h1]
    simpa only [hlen] using congrArg (·.reverse ++ revTables) (hr1.1.trans hr2.1).symm

private theorem interpret_adapt_iterate_kind2 {k : ℕ} {ms ks : List ℕ}
    (f : (q : BitString k × CCRInput (sortModuli ms) (sortKeyLens ks)) →
      Label (sortModuli ms) (sortKeyLens ks) q.2.target)
    (hash : List Bool → List Bool → List Bool) (ch : BMRChallenge)
    {consumed gs : List WordBMRGate} {g : WordBMRGate} {sorts : List ℕ}
    (hsplit : ch.circuit.gates = consumed ++ (g :: gs))
    (hsplit' : ch.circuit.gates = (consumed ++ [g]) ++ gs)
    (hsorts : (evalCircuitState ms ch.circuit.inputSorts ch.input consumed).1 = sorts)
    (hs : ∀ s ∈ sorts, s < ms.length) (hg : gatesOk ms sorts (g :: gs) = true)
    (ho : ∀ r ∈ ch.circuit.outputs, r < ((g :: gs).foldl stepGateSorts sorts).length)
    (h0 : g.kind ≠ 0) (h1 : g.kind ≠ 1)
    (A : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts hs))
    (V : Env (Residue (sortModuli ms)) (toTypedSorts ms sorts hs))
    (hvals : residueEnvToWord V = (evalCircuitState ms ch.circuit.inputSorts ch.input consumed).2)
    (hst' : evalCircuitState ms ch.circuit.inputSorts ch.input (consumed ++ [g]) =
      (stepGateSorts sorts g, evalGateVal ms sorts (residueEnvToWord V) g ::
        (evalCircuitState ms ch.circuit.inputSorts ch.input consumed).2))
    (revTables : List (List (List ℕ)))
    (ih : ∀ (consumed' : List WordBMRGate) (sorts' : List ℕ),
      ch.circuit.gates = consumed' ++ gs →
      (evalCircuitState ms ch.circuit.inputSorts ch.input consumed').1 = sorts' →
      ∀ (hs' : ∀ s ∈ sorts', s < ms.length) (hg' : gatesOk ms sorts' gs = true)
        (ho' : ∀ r ∈ ch.circuit.outputs, r < (gs.foldl stepGateSorts sorts').length)
        (A' : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts' hs'))
        (V' : Env (Residue (sortModuli ms)) (toTypedSorts ms sorts' hs')),
        residueEnvToWord V' = (evalCircuitState ms ch.circuit.inputSorts ch.input consumed').2 →
        ∀ revT',
          let C' := toTypedCircuitFrom ms sorts' hs' gs hg' ch.circuit.outputs ho'
          let N' := BMR16.reduceWith f (hashAt hash k ms ks) (bmrTweak k) consumed'.length C' A' V'
          (gatherIterState ch.circuit.outputs <$> OracleComp.interpret
            (OracleComp.sumHandler ProbComp.unifFin fun q => (pure (f q) : ProbComp _))
            ((bmrCodec k ms ks).adapt (OracleComp.iterate gs.length
              (reduceStepWord hash k ms ks ch) (consumed'.length, labelEnvToWord A', revT')))) =
            pure (ch.circuit.gates.length, labelEnvToWord N'.2,
              (tablesToWord N'.1).reverse ++ revT')) :
    let C := toTypedCircuitFrom ms sorts hs (g :: gs) hg ch.circuit.outputs ho
    let N := BMR16.reduceWith f (hashAt hash k ms ks) (bmrTweak k) consumed.length C A V
    (gatherIterState ch.circuit.outputs <$> OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifFin fun q => (pure (f q) : ProbComp _))
        (ProbOracleComp.simulate ((bmrCodec k ms ks).wordOracle ProbOracleComp.query)
            (reduceStepWord hash k ms ks ch (consumed.length, labelEnvToWord A, revTables)) >>=
          fun st => ProbOracleComp.simulate ((bmrCodec k ms ks).wordOracle ProbOracleComp.query)
            (OracleComp.iterate gs.length (reduceStepWord hash k ms ks ch) st))) =
      pure (ch.circuit.gates.length, labelEnvToWord N.2,
        (tablesToWord N.1).reverse ++ revTables) := by
  have hga := gatesOk_head hg; have hadm := admissibleGate_kind2 h0 h1 hga
  let j : Fin ms.length := ⟨sorts.getD g.arg 0, hs _ (list_getD_mem sorts hadm.2.1 0)⟩
  let i' : Fin ms.length := ⟨g.targetSort, hadm.2.2.1⟩
  let outIdx : Fin ms.length := ⟨gateOutSort sorts g, admissibleGate_gateOutSort_lt hs hga⟩
  have heq : outIdx = i' := Fin.ext (by simp only [outIdx, i', gateOutSort, ite_eq_right h1])
  let ref := toTypedRefRaw ms sorts hs g.arg hadm.2.1
  let G := BMR16.reduceRows (BMR16.rowsWith f (hashAt hash k ms ks) (bmrTweak k consumed.length)
    (A.get ref) (V.get ref) (toTypedProj ms j i' g.projTable)) ((A.get ref).2 - V.get ref)
  let A' := castLabelEnv (toTypedSorts_stepGateSorts hs hga).symm
    (Env.cons (castLabel heq.symm G.2) A)
  let V' := castResEnv (toTypedSorts_stepGateSorts hs hga).symm
    (Env.cons (castResidue heq.symm (toTypedProj ms j i' g.projTable (V.get ref))) V)
  have hV' : residueEnvToWord V' =
      (evalCircuitState ms ch.circuit.inputSorts ch.input (consumed ++ [g])).2 := by
    dsimp only [V']
    rw [hst', residueEnvToWord_castResEnv_cons, evalGateVal_proj_eq V h0 h1 hadm.2.1 hadm.2.2.1]
    dsimp only; rw [hvals]
  have hih := ih (consumed ++ [g]) (stepGateSorts sorts g) hsplit' (by rw [hst'])
    (stepGateSorts_mem_lt hs hga) (gatesOk_tail hg) (foldl_stepGateSorts_tail_lt ho) A' V' hV'
    (((List.range (sortModAt ms j.val - 1)).map fun r =>
      if hr : r < sortModAt ms j.val - 1 then
        labelToWord i' (G.1 ⟨((r + 1 : ℕ) : ZMod (sortModuli ms j)),
          nzMod_cast_ne_zero (two_le_sortModuli ms j) (by rwa [sortModuli_eq])⟩)
      else []) :: revTables)
  have hstep := interpret_adapt_reduceStepWord_kind2 f hash ch hsplit hsorts hs hg h0 h1 A V hvals
    revTables
  dsimp only [OracleCodec.adapt] at hstep hih
  rw [OracleComp.interpret_bind, map_eq_pure_bind, bind_assoc, hstep, pure_bind,
    ← map_eq_pure_bind, hih]
  let nextC := toTypedCircuitFrom ms (stepGateSorts sorts g) (stepGateSorts_mem_lt hs hga) gs
    (gatesOk_tail hg) ch.circuit.outputs (foldl_stepGateSorts_tail_lt ho)
  let nextC' := castCircuit (toTypedSorts_stepGateSorts hs hga)
    (toTypedOutSorts_tail hs hg ho) nextC
  have hlen : consumed.length + 1 = (consumed ++ [g]).length := by simp
  have hr1 := reduceWith_mkProjCircuit f hash (bmrTweak k) heq ref
    (toTypedProj ms j i' g.projTable) nextC' consumed.length A V
  have hr2 := reduceWith_castCircuit f hash (bmrTweak k) (toTypedSorts_stepGateSorts hs hga)
    (toTypedOutSorts_tail hs hg ho) nextC (consumed.length + 1)
    (Env.cons (castLabel heq.symm G.2) A)
    (Env.cons (castResidue heq.symm (toTypedProj ms j i' g.projTable (V.get ref))) V)
  refine congrArg pure (Prod.ext rfl (Prod.ext ?_ ?_))
  · dsimp only [A', V'] at *; rw [toTypedCircuitFrom_cons_kind2 (hg := hg) (ho := ho) h0 h1]
    simpa only [hlen] using (hr1.2.trans hr2.2).symm
  · dsimp only [A', V'] at *; rw [toTypedCircuitFrom_cons_kind2 (hg := hg) (ho := ho) h0 h1]
    rw [hr1.1, hr2.1, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    dsimp only [nextC, G, j]
    simp only [hlen]

private theorem tablesToWord_reduceWith_nil {k : ℕ} {ms ks : List ℕ} {sorts : List ℕ}
    (hs : ∀ s ∈ sorts, s < ms.length) (hg : gatesOk ms sorts [] = true)
    (outs : List ℕ) (ho : ∀ r ∈ outs, r < (List.foldl stepGateSorts sorts []).length)
    (f : (q : BitString k × CCRInput (sortModuli ms) (sortKeyLens ks)) →
      Label (sortModuli ms) (sortKeyLens ks) q.2.target)
    (hash : List Bool → List Bool → List Bool) (tw : ℕ → BitString k) (idx : ℕ)
    (A : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts hs))
    (V : Env (Residue (sortModuli ms)) (toTypedSorts ms sorts hs)) :
    tablesToWord (ks := ks) (BMR16.reduceWith f (hashAt hash k ms ks) tw idx
      (toTypedCircuitFrom ms sorts hs [] hg outs ho) A V).1 = [] :=
  tablesToWord_output (toTypedOutRefs ms sorts hs outs ho) PUnit.unit

private theorem interpret_adapt_iterate_reduceStepWord {k : ℕ} {ms ks : List ℕ}
    (f : (q : BitString k × CCRInput (sortModuli ms) (sortKeyLens ks)) →
      Label (sortModuli ms) (sortKeyLens ks) q.2.target)
    (hash : List Bool → List Bool → List Bool) (ch : BMRChallenge) :
    ∀ (rest consumed : List WordBMRGate) (sorts : List ℕ)
      (_hsplit : ch.circuit.gates = consumed ++ rest)
      (_hsorts : (evalCircuitState ms ch.circuit.inputSorts ch.input consumed).1 = sorts)
      (hs : ∀ s ∈ sorts, s < ms.length) (hg : gatesOk ms sorts rest = true)
      (ho : ∀ r ∈ ch.circuit.outputs, r < (rest.foldl stepGateSorts sorts).length)
      (A : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts hs))
      (V : Env (Residue (sortModuli ms)) (toTypedSorts ms sorts hs))
      (_hvals : residueEnvToWord V =
        (evalCircuitState ms ch.circuit.inputSorts ch.input consumed).2)
      (revTables : List (List (List ℕ))),
      let C := toTypedCircuitFrom ms sorts hs rest hg ch.circuit.outputs ho
      let N := BMR16.reduceWith f (hashAt hash k ms ks) (bmrTweak k) consumed.length C A V
      (gatherIterState ch.circuit.outputs <$> OracleComp.interpret
          (OracleComp.sumHandler ProbComp.unifFin fun q => (pure (f q) : ProbComp _))
          ((bmrCodec k ms ks).adapt (OracleComp.iterate rest.length
            (reduceStepWord hash k ms ks ch) (consumed.length, labelEnvToWord A, revTables)))) =
        pure (ch.circuit.gates.length, labelEnvToWord N.2,
          (tablesToWord N.1).reverse ++ revTables)
  | [], consumed, sorts, hsplit, _, hs, hg, ho, A, V, _, revTables => by
    have hgat := (labelEnvToWord_gather A ch.circuit.outputs ho).symm
    simp only [List.length_nil, OracleComp.iterate_zero, OracleCodec.adapt,
      ProbOracleComp.simulate_pure, OracleComp.interpret_pure, List.append_nil] at hsplit ⊢
    rw [map_eq_pure_bind, pure_bind]; dsimp only [gatherIterState]; rw [hsplit]
    refine congrArg pure (Prod.ext rfl (Prod.ext hgat ?_))
    rw [tablesToWord_reduceWith_nil, List.reverse_nil, List.nil_append]
  | g :: gs, consumed, sorts, hsplit, hsorts, hs, hg, ho, A, V, hvals, revTables => by
    have hsplit' : ch.circuit.gates = (consumed ++ [g]) ++ gs := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using hsplit
    have hst' : evalCircuitState ms ch.circuit.inputSorts ch.input (consumed ++ [g]) =
        (stepGateSorts sorts g, evalGateVal ms sorts (residueEnvToWord V) g ::
          (evalCircuitState ms ch.circuit.inputSorts ch.input consumed).2) := by
      rw [evalCircuitState_append]; dsimp only; rw [hsorts, hvals]; rfl
    rw [List.length_cons, OracleComp.iterate_succ_bind, OracleCodec.adapt,
      ProbOracleComp.simulate_bind]
    by_cases h0 : g.kind = 0
    · exact interpret_adapt_iterate_kind0 f hash ch hsplit hsplit' hs hg ho h0 A V hvals hst'
        revTables (fun c' s' hs' hso =>
          interpret_adapt_iterate_reduceStepWord f hash ch gs c' s' hs' hso)
    · by_cases h1 : g.kind = 1
      · exact interpret_adapt_iterate_kind1 f hash ch hsplit hsplit' hsorts hs hg ho h0 h1 A V
          hvals hst' revTables (fun c' s' hs' hso =>
            interpret_adapt_iterate_reduceStepWord f hash ch gs c' s' hs' hso)
      · exact interpret_adapt_iterate_kind2 f hash ch hsplit hsplit' hsorts hs hg ho h0 h1 A V
          hvals hst' revTables (fun c' s' hs' hso =>
            interpret_adapt_iterate_reduceStepWord f hash ch gs c' s' hs' hso)

private theorem interpret_adapt_reduceMWord {k : ℕ} {ms ks : List ℕ} {ch : BMRChallenge}
    (hadm : admissibleBMR k ms ch = true)
    (f : (q : BitString k × CCRInput (sortModuli ms) (sortKeyLens ks)) →
      Label (sortModuli ms) (sortKeyLens ks) q.2.target)
    (hash : List Bool → List Bool → List Bool)
    (A : Env (Label (sortModuli ms) (sortKeyLens ks))
      (toTypedSorts ms ch.circuit.inputSorts
        ((admissibleGates_spec ms ch.circuit.inputSorts ch.circuit.gates).mp
          (admissibleBMR_parts hadm).1).1)) :
    let parts := admissibleBMR_parts hadm
    let hs := ((admissibleGates_spec ms ch.circuit.inputSorts ch.circuit.gates).mp parts.1).1
    let hg := ((admissibleGates_spec ms ch.circuit.inputSorts ch.circuit.gates).mp parts.1).2
    let C := toTypedCircuitFrom ms ch.circuit.inputSorts hs ch.circuit.gates hg
      ch.circuit.outputs parts.2.2.1
    let x := wordToResidueEnv ms ch.circuit.inputSorts hs ch.input
    let N := BMR16.reduceWith f (hashAt hash k ms ks) (bmrTweak k) 0 C A x
    OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifFin fun q => (pure (f q) : ProbComp _))
        ((bmrCodec k ms ks).adapt (reduceMWord hash k ms ks ch (labelEnvToWord A))) =
      pure (viewToWord ms ks ⟨N.1, A, BMR16.decode (C.eval x) N.2⟩) := by
  intro parts hs hg C x N
  dsimp only [reduceMWord, OracleCodec.adapt]
  simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure,
    OracleComp.interpret_bind, OracleComp.interpret_pure]
  have hit := interpret_adapt_iterate_reduceStepWord f hash ch ch.circuit.gates []
    ch.circuit.inputSorts rfl rfl hs hg parts.2.2.1 A x
    (residueEnvToWord_wordToResidueEnv ch.circuit.inputSorts ch.input hs parts.2.2.2) []
  dsimp only [OracleCodec.adapt] at hit
  simp only [List.length_nil] at hit
  let outSorts := ch.circuit.outputs.map fun r =>
    (evalCircuitState ms ch.circuit.inputSorts ch.input ch.circuit.gates).1.getD r 0
  let viewOf (fin : ℕ × List (List ℕ) × List (List (List ℕ))) : ProbComp BMRView :=
    pure (BMRView.mk fin.2.2.reverse (labelEnvToWord A)
      (decodeWord ms ks outSorts fin.2.1 (evalOutputsWord ms ch)))
  rw [show (fun fin : ℕ × List (List ℕ) × List (List (List ℕ)) =>
      (pure (BMRView.mk fin.2.2.reverse (labelEnvToWord A)
        (decodeWord ms ks outSorts (ch.circuit.outputs.map fun r => fin.2.1.getD r [])
          (evalOutputsWord ms ch))) : ProbComp BMRView)) =
      fun fin => viewOf (gatherIterState ch.circuit.outputs fin) from rfl]
  have hmapBind : ∀ m : ProbComp (ℕ × List (List ℕ) × List (List (List ℕ))),
      (m >>= fun x => viewOf (gatherIterState ch.circuit.outputs x)) =
      ((gatherIterState ch.circuit.outputs <$> m) >>= viewOf) := by
    intro m; rw [map_eq_pure_bind, bind_assoc]; congr 1
  rw [hmapBind, hit, pure_bind]
  dsimp only [viewOf, viewToWord]
  congr 1; congr 1
  · rw [List.append_nil, List.reverse_reverse]
  · have hev := evalOutputsWord_eq ch parts.1 parts.2.2.2 parts.2.2.1
    dsimp only [evalOutputsWord] at hev ⊢
    dsimp only [outSorts]
    rw [evalCircuitState_fst, hev, decodeWord_eq]

/-! ### Hybrid game bridges and simulation security theorem -/

private theorem bmr16Typed_closeTo_adapted_rhs {hash : List Bool → List Bool → List Bool}
    {moduli keyLens : ℕ → List ℕ} {σ : Type} (B : ℕ → BMRAdversary σ)
    {α : ℕ → Type} (oracleDraw : (k : ℕ) → PMF (α k))
    (oracleFn : (k : ℕ) → α k →
      (q : BitString k × CCRInput (sortModuli (moduli k)) (sortKeyLens (keyLens k))) →
        Label (sortModuli (moduli k)) (sortKeyLens (keyLens k)) q.2.target) (k : ℕ) :
    ((oracleDraw k).bind fun a => ProbComp.eval
        (OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin fun q =>
            (pure (oracleFn k a q) : ProbComp _))
          ((bmrCodec k (moduli k) (keyLens k)).adapt
            (bmr16Reduction hash moduli keyLens B k [])))) =
      (ProbComp.eval ((B k).choose ())).bind fun (ch, st) =>
        (oracleDraw k).bind fun a =>
          if admissibleBMR k (moduli k) ch then
            (ProbComp.eval (sampleInputLabels k (moduli k) (keyLens k)
                ch.circuit.inputSorts)).bind fun A =>
              ProbComp.eval ((OracleComp.interpret
                  (OracleComp.sumHandler ProbComp.unifFin fun q =>
                    (pure (oracleFn k a q) : ProbComp _))
                  ((bmrCodec k (moduli k) (keyLens k)).adapt
                    (reduceMWord hash k (moduli k) (keyLens k) ch A))) >>= fun view =>
                (B k).guess st (some view))
          else ProbComp.eval ((B k).guess st none) := by
  simp only [bmr16Reduction, OracleCodec.adapt, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_sample, OracleComp.interpret_bind, ProbOracleComp.interpret_sample,
    ProbComp.interpret_unifFin, ProbComp.eval_bind]
  rw [PMF.bind_comm]
  congr 1; funext p; obtain ⟨ch, st⟩ := p
  congr 1; funext a
  by_cases hadm : admissibleBMR k (moduli k) ch = true
  · simp only [hadm, ↓reduceIte, ProbOracleComp.simulate_bind, OracleComp.interpret_bind,
      ProbOracleComp.simulate_sample, ProbOracleComp.interpret_sample, ProbComp.interpret_unifFin,
      ProbComp.eval_bind]
  · simp only [hadm, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.simulate_sample,
      ProbOracleComp.interpret_sample, ProbComp.interpret_unifFin]

private theorem bmr16Typed_closeTo_adapted {hash : List Bool → List Bool → List Bool}
    {moduli keyLens : ℕ → List ℕ}
    (hmod : ComputableInPolyTime moduli encUnary (encList encUnary))
    (hkl : ComputableInPolyTime keyLens encUnary (encList encUnary))
    {σ : Type} {encσ : σ ↪ List Bool} {B : ℕ → BMRAdversary σ}
    (hchoose : IsPPTOn (encProd encUnary encUnit) (encProd encBMRChallenge encσ)
      fun x : ℕ × Unit => (B x.1).choose x.2)
    {α : ℕ → Type} (oracleDraw : (k : ℕ) → PMF (α k))
    (oracleFn : (k : ℕ) → α k →
      (q : BitString k × CCRInput (sortModuli (moduli k)) (sortKeyLens (keyLens k))) →
        Label (sortModuli (moduli k)) (sortKeyLens (keyLens k)) q.2.target) :
    ∃ P : ℕ → ℕ, PolynomiallyBounded P ∧ ∀ k,
      CloseTo
        ((ProbComp.eval ((B k).choose ())).bind fun (ch, st) =>
          if h : admissibleBMR k (moduli k) ch then
            let parts := admissibleBMR_parts h
            let hs := ((admissibleGates_spec (moduli k) ch.circuit.inputSorts
              ch.circuit.gates).mp parts.1).1
            let hg := ((admissibleGates_spec (moduli k) ch.circuit.inputSorts
              ch.circuit.gates).mp parts.1).2
            let C := toTypedCircuitFrom (moduli k) ch.circuit.inputSorts hs ch.circuit.gates hg
              ch.circuit.outputs parts.2.2.1
            let x := wordToResidueEnv (moduli k) ch.circuit.inputSorts hs ch.input
            (oracleDraw k).bind fun a => ProbComp.eval
              (OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin fun q =>
                  (pure (oracleFn k a q) : ProbComp _))
                (BMR16.reduction (hashAt hash k (moduli k) (keyLens k)) (bmrTweak k) C x
                  fun view => (B k).guess st (some (viewToWord (moduli k) (keyLens k) view))))
          else ProbComp.eval ((B k).guess st none))
        ((oracleDraw k).bind fun a => ProbComp.eval
          (OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin fun q =>
              (pure (oracleFn k a q) : ProbComp _))
            ((bmrCodec k (moduli k) (keyLens k)).adapt
              (bmr16Reduction hash moduli keyLens B k []))))
        ((P k : ℝ≥0∞) / 2 ^ k) := by
  obtain ⟨c, d, hcd⟩ := bmr16_choose_size_polyBounded hmod hkl hchoose
  refine ⟨fun k => c * (k + 1) ^ d, by fun_prop, fun k => ?_⟩
  rw [bmr16Typed_closeTo_adapted_rhs]
  refine CloseTo.bind_right _ fun ⟨ch, st⟩ hmem => ?_
  dsimp only
  by_cases hadm : admissibleBMR k (moduli k) ch = true
  · simp only [hadm, ↓reduceDIte, ↓reduceIte]
    refine CloseTo.bind_right _ fun a _ => ?_
    let parts := admissibleBMR_parts hadm
    let hs := ((admissibleGates_spec (moduli k) ch.circuit.inputSorts ch.circuit.gates).mp
      parts.1).1
    let hg := ((admissibleGates_spec (moduli k) ch.circuit.inputSorts ch.circuit.gates).mp
      parts.1).2
    let C := toTypedCircuitFrom (moduli k) ch.circuit.inputSorts hs ch.circuit.gates hg
      ch.circuit.outputs parts.2.2.1
    let x := wordToResidueEnv (moduli k) ch.circuit.inputSorts hs ch.input
    have hlhs : ProbComp.eval (OracleComp.interpret
          (OracleComp.sumHandler ProbComp.unifFin fun q => (pure (oracleFn k a q) : ProbComp _))
          (BMR16.reduction (hashAt hash k (moduli k) (keyLens k)) (bmrTweak k) C x
            fun view => (B k).guess st (some (viewToWord (moduli k) (keyLens k) view)))) =
        (idealInputLabels (moduli k) (keyLens k) ch.circuit.inputSorts).bind fun A =>
          ProbComp.eval ((OracleComp.interpret
              (OracleComp.sumHandler ProbComp.unifFin fun q =>
                (pure (oracleFn k a q) : ProbComp _))
              ((bmrCodec k (moduli k) (keyLens k)).adapt
                (reduceMWord hash k (moduli k) (keyLens k) ch A))) >>= fun view =>
            (B k).guess st (some view)) := by
      simp only [BMR16.reduction, OracleComp.interpret_bind, ProbOracleComp.interpret_sample,
        ProbComp.interpret_unifFin, BMR16.interpret_reduceM, pure_bind, ProbComp.eval_bind,
        ProbComp.eval_uniform]
      rw [← map_labelEnvToWord_uniform ch.circuit.inputSorts hs, PMF.bind_map]
      congr 1; funext A
      dsimp only [Function.comp_def]
      rw [interpret_adapt_reduceMWord hadm (oracleFn k a) hash A,
        ProbComp.eval_pure, PMF.pure_bind]
    rw [hlhs]
    refine (closeTo_idealInputLabels_sampleInputLabels k (moduli k) (keyLens k)
        ch.circuit.inputSorts).bind_left _ |>.mono ?_
    have hsum : (List.map (fun s => sortKeyLenAt (keyLens k) s + 1) ch.circuit.inputSorts).sum ≤
        (moduli k).length * ((encList encUnary) (keyLens k)).length +
          (2 + ((encList encUnary) (moduli k)).length + ch.circuit.gates.length) *
            (((encList encUnary) (keyLens k)).length + 1) *
              (ch.circuit.inputSorts.length + ch.circuit.gates.length + 1) := by
      refine (sum_keyLens_le (keyLens k) ch.circuit.inputSorts).trans ?_
      calc ch.circuit.inputSorts.length * (((encList encUnary) (keyLens k)).length + 1)
          = 1 * (((encList encUnary) (keyLens k)).length + 1) *
              ch.circuit.inputSorts.length := by ring
        _ ≤ (2 + ((encList encUnary) (moduli k)).length + ch.circuit.gates.length) *
              (((encList encUnary) (keyLens k)).length + 1) *
                (ch.circuit.inputSorts.length + ch.circuit.gates.length + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
        _ ≤ (moduli k).length * ((encList encUnary) (keyLens k)).length +
              (2 + ((encList encUnary) (moduli k)).length + ch.circuit.gates.length) *
                (((encList encUnary) (keyLens k)).length + 1) *
                  (ch.circuit.inputSorts.length + ch.circuit.gates.length + 1) :=
            Nat.le_add_left _ _
    exact ENNReal.div_le_div_right (Nat.cast_le.mpr (hsum.trans (hcd k ch st hmem))) _
  · simp only [hadm, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, PMF.bind_const]
    exact (CloseTo.refl _).mono zero_le

private theorem bmr16RealGameTyped_closeTo_ccrRealGame
    {hash : List Bool → List Bool → List Bool} {moduli keyLens : ℕ → List ℕ}
    (hmod : ComputableInPolyTime moduli encUnary (encList encUnary))
    (hkl : ComputableInPolyTime keyLens encUnary (encList encUnary))
    {σ : Type} {encσ : σ ↪ List Bool} {B : ℕ → BMRAdversary σ}
    (hchoose : IsPPTOn (encProd encUnary encUnit) (encProd encBMRChallenge encσ)
      fun x : ℕ × Unit => (B x.1).choose x.2) :
    ∃ P : ℕ → ℕ, PolynomiallyBounded P ∧ ∀ k,
      CloseTo (bmr16RealGameTyped hash moduli keyLens B k)
        (MixedModulus.ccrRealGame (hashAt hash k (moduli k) (keyLens k))
          ((bmrCodec k (moduli k) (keyLens k)).adapt (bmr16Reduction hash moduli keyLens B k [])))
        ((P k : ℝ≥0∞) / 2 ^ k) := by
  obtain ⟨P, hP, hclose⟩ := bmr16Typed_closeTo_adapted (hash := hash) hmod hkl hchoose
    (α := fun k => ∀ i : Fin (moduli k).length,
      Fin (sortKeyLens (keyLens k) i) → ZMod (sortModuli (moduli k) i))
    (fun _ => PMF.uniformOfFintype _)
    (fun k δ q => MixedModulus.ccrOracle (hashAt hash k (moduli k) (keyLens k)) δ q)
  refine ⟨P, hP, fun k => ?_⟩
  convert hclose k using 1
  · simp only [bmr16RealGameTyped]
    congr 1; funext ⟨ch, st⟩
    split_ifs with hadm
    · rw [BMR16.realGame_eq_ccrRealGame]
      simp only [MixedModulus.ccrRealGame, ProbComp.eval_bind, ProbComp.eval_uniform]
    · rfl
  · simp only [MixedModulus.ccrRealGame, ProbComp.eval_bind, ProbComp.eval_uniform]

private theorem bmr16SimGameTyped_closeTo_ccrIdealGame
    {hash : List Bool → List Bool → List Bool} {moduli keyLens : ℕ → List ℕ}
    (hmod : ComputableInPolyTime moduli encUnary (encList encUnary))
    (hkl : ComputableInPolyTime keyLens encUnary (encList encUnary))
    {σ : Type} {encσ : σ ↪ List Bool} {B : ℕ → BMRAdversary σ}
    (hchoose : IsPPTOn (encProd encUnary encUnit) (encProd encBMRChallenge encσ)
      fun x : ℕ × Unit => (B x.1).choose x.2) :
    ∃ P : ℕ → ℕ, PolynomiallyBounded P ∧ ∀ k,
      CloseTo (bmr16SimGameTyped hash moduli keyLens B k)
        (MixedModulus.ccrIdealGame
          ((bmrCodec k (moduli k) (keyLens k)).adapt (bmr16Reduction hash moduli keyLens B k [])))
        ((P k : ℝ≥0∞) / 2 ^ k) := by
  obtain ⟨P, hP, hclose⟩ := bmr16Typed_closeTo_adapted (hash := hash) hmod hkl hchoose
    (α := fun k => BitString k →
      MixedModulus.CCRTable (sortModuli (moduli k)) (sortKeyLens (keyLens k)))
    (fun _ => PMF.uniformOfFintype _)
    (fun _ f q => f q.1 q.2)
  refine ⟨P, hP, fun k => ?_⟩
  convert hclose k using 1
  · simp only [bmr16SimGameTyped]
    congr 1; funext ⟨ch, st⟩
    split_ifs with hadm
    · have parts := admissibleBMR_parts hadm
      have hs := ((admissibleGates_spec (moduli k) ch.circuit.inputSorts ch.circuit.gates).mp
        parts.1).1
      have hg := ((admissibleGates_spec (moduli k) ch.circuit.inputSorts ch.circuit.gates).mp
        parts.1).2
      have hinj : Set.InjOn (bmrTweak k) (Set.Iio (toTypedCircuitFrom (moduli k)
          ch.circuit.inputSorts hs ch.circuit.gates hg ch.circuit.outputs parts.2.2.1).size) := by
        rw [size_toTypedCircuitFrom]; exact bmrTweak_injOn (le_of_lt parts.2.1)
      rw [BMR16.simGame_eq_ccrIdealGame _ _ _ _ _ hinj]
      simp only [MixedModulus.ccrIdealGame, ProbComp.eval_bind, ProbComp.eval_uniform]
    · rfl
  · simp only [MixedModulus.ccrIdealGame, ProbComp.eval_bind, ProbComp.eval_uniform]

private theorem negligible_mono {ε δ : ℕ → ℝ≥0} (hδ : Negligible δ) (hle : ∀ k, ε k ≤ δ k) :
    Negligible ε := fun degree =>
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hδ degree)
    (Filter.Eventually.of_forall fun _ => by positivity)
    (Filter.Eventually.of_forall fun k => by gcongr; exact hle k)

private theorem bmr16Advantage_le_sum {hash : List Bool → List Bool → List Bool}
    {moduli keyLens : ℕ → List ℕ} {σ : Type} {B : ℕ → BMRAdversary σ}
    {P₁ P₂ P₃ P₄ : ℕ → ℕ}
    (hc₁ : ∀ k, CloseTo (bmr16RealGameTyped hash moduli keyLens B k)
      (bmr16RealGame hash moduli keyLens B k) ((P₁ k : ℝ≥0∞) / 2 ^ k))
    (hc₂ : ∀ k, CloseTo (bmr16RealGameTyped hash moduli keyLens B k)
      (MixedModulus.ccrRealGame (hashAt hash k (moduli k) (keyLens k))
        ((bmrCodec k (moduli k) (keyLens k)).adapt (bmr16Reduction hash moduli keyLens B k [])))
      ((P₂ k : ℝ≥0∞) / 2 ^ k))
    (hc₃ : ∀ k, CloseTo (bmr16SimGameTyped hash moduli keyLens B k)
      (MixedModulus.ccrIdealGame ((bmrCodec k (moduli k) (keyLens k)).adapt
        (bmr16Reduction hash moduli keyLens B k [])))
      ((P₃ k : ℝ≥0∞) / 2 ^ k))
    (hc₄ : ∀ k, CloseTo (bmr16SimGameTyped hash moduli keyLens B k)
      (bmr16SimGame moduli (simulateWord hash moduli keyLens) B k) ((P₄ k : ℝ≥0∞) / 2 ^ k))
    (k : ℕ) :
    bmr16Advantage hash moduli keyLens (simulateWord hash moduli keyLens) B k ≤
      ((P₁ k + P₂ k + P₃ k + P₄ k : ℕ) : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ k +
        MixedModulus.ccrAdvantage (hashAt hash k (moduli k) (keyLens k))
          ((bmrCodec k (moduli k) (keyLens k)).adapt
            (bmr16Reduction hash moduli keyLens B k [])) := by
  have ha₁ : (Game.advantage (bmr16RealGame hash moduli keyLens B k)
      (bmr16RealGameTyped hash moduli keyLens B k) : ℝ≥0∞) ≤ (P₁ k : ℝ≥0∞) / 2 ^ k := by
    rw [Game.advantage_comm]; exact Game.closeTo_iff_coe_advantage_le.mp (hc₁ k)
  have ha₂ : (Game.advantage (bmr16RealGameTyped hash moduli keyLens B k)
      (MixedModulus.ccrRealGame (hashAt hash k (moduli k) (keyLens k))
        ((bmrCodec k (moduli k) (keyLens k)).adapt
          (bmr16Reduction hash moduli keyLens B k []))) : ℝ≥0∞) ≤ (P₂ k : ℝ≥0∞) / 2 ^ k :=
    Game.closeTo_iff_coe_advantage_le.mp (hc₂ k)
  have ha₃ : (Game.advantage
      (MixedModulus.ccrIdealGame ((bmrCodec k (moduli k) (keyLens k)).adapt
        (bmr16Reduction hash moduli keyLens B k [])))
      (bmr16SimGameTyped hash moduli keyLens B k) : ℝ≥0∞) ≤ (P₃ k : ℝ≥0∞) / 2 ^ k := by
    rw [Game.advantage_comm]; exact Game.closeTo_iff_coe_advantage_le.mp (hc₃ k)
  have ha₄ : (Game.advantage (bmr16SimGameTyped hash moduli keyLens B k)
      (bmr16SimGame moduli (simulateWord hash moduli keyLens) B k) : ℝ≥0∞) ≤
      (P₄ k : ℝ≥0∞) / 2 ^ k :=
    Game.closeTo_iff_coe_advantage_le.mp (hc₄ k)
  let g₀ := bmr16RealGame hash moduli keyLens B k
  let g₁ := bmr16RealGameTyped hash moduli keyLens B k
  let g₂ := MixedModulus.ccrRealGame (hashAt hash k (moduli k) (keyLens k))
    ((bmrCodec k (moduli k) (keyLens k)).adapt (bmr16Reduction hash moduli keyLens B k []))
  let g₃ := MixedModulus.ccrIdealGame ((bmrCodec k (moduli k) (keyLens k)).adapt
    (bmr16Reduction hash moduli keyLens B k []))
  let g₄ := bmr16SimGameTyped hash moduli keyLens B k
  let g₅ := bmr16SimGame moduli (simulateWord hash moduli keyLens) B k
  have htri' : bmr16Advantage hash moduli keyLens (simulateWord hash moduli keyLens) B k ≤
      Game.advantage g₀ g₁ + (Game.advantage g₁ g₂ +
        (MixedModulus.ccrAdvantage (hashAt hash k (moduli k) (keyLens k))
          ((bmrCodec k (moduli k) (keyLens k)).adapt (bmr16Reduction hash moduli keyLens B k [])) +
          (Game.advantage g₃ g₄ + Game.advantage g₄ g₅))) := by
    calc bmr16Advantage hash moduli keyLens (simulateWord hash moduli keyLens) B k
        ≤ Game.advantage g₀ g₁ + Game.advantage g₁ g₅ := Game.advantage_triangle g₀ g₁ g₅
      _ ≤ Game.advantage g₀ g₁ + (Game.advantage g₁ g₂ + Game.advantage g₂ g₅) := by
          gcongr; exact Game.advantage_triangle g₁ g₂ g₅
      _ ≤ Game.advantage g₀ g₁ + (Game.advantage g₁ g₂ +
            (Game.advantage g₂ g₃ + Game.advantage g₃ g₅)) := by
          gcongr; exact Game.advantage_triangle g₂ g₃ g₅
      _ ≤ Game.advantage g₀ g₁ + (Game.advantage g₁ g₂ +
            (Game.advantage g₂ g₃ + (Game.advantage g₃ g₄ + Game.advantage g₄ g₅))) := by
          gcongr; exact Game.advantage_triangle g₃ g₄ g₅
  rw [← ENNReal.coe_le_coe]
  calc (bmr16Advantage hash moduli keyLens (simulateWord hash moduli keyLens) B k : ℝ≥0∞)
      ≤ ↑(Game.advantage (bmr16RealGame hash moduli keyLens B k)
          (bmr16RealGameTyped hash moduli keyLens B k)) +
        (↑(Game.advantage (bmr16RealGameTyped hash moduli keyLens B k) _) +
        (↑(MixedModulus.ccrAdvantage _ _) +
        (↑(Game.advantage _ (bmr16SimGameTyped hash moduli keyLens B k)) +
         ↑(Game.advantage (bmr16SimGameTyped hash moduli keyLens B k)
           (bmr16SimGame moduli (simulateWord hash moduli keyLens) B k))))) :=
        by simpa only [bmr16Advantage, ENNReal.coe_add] using ENNReal.coe_le_coe.mpr htri'
    _ ≤ (P₁ k : ℝ≥0∞) / 2 ^ k + ((P₂ k : ℝ≥0∞) / 2 ^ k + (↑(MixedModulus.ccrAdvantage _ _) +
          ((P₃ k : ℝ≥0∞) / 2 ^ k + (P₄ k : ℝ≥0∞) / 2 ^ k))) := by gcongr
    _ = ↑(((P₁ k + P₂ k + P₃ k + P₄ k : ℕ) : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ k +
          MixedModulus.ccrAdvantage _ _) := by
        have hpow : ((2 : ℝ≥0∞) ^ k)⁻¹ = ↑(((2 : ℝ≥0)⁻¹) ^ k) := by
          rw [← ENNReal.coe_ofNat, ← ENNReal.coe_pow, ← ENNReal.coe_inv (by norm_num), inv_pow]
        simp only [div_eq_mul_inv, hpow, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast,
          Nat.cast_add]
        ring

/-- Step toward [BallMalkinRosulek2016] Theorem 1: every two-stage PPT privacy adversary has
negligible `bmr16Advantage` against `simulateWord` under `MixedModulusCCR`. -/
theorem MixedModulusCCR.negligible_bmr16Advantage {moduli keyLens : ℕ → List ℕ}
    {hash : List Bool → List Bool → List Bool} (h : MixedModulusCCR moduli keyLens hash)
    {σ : Type} {encσ : σ ↪ List Bool} {B : ℕ → BMRAdversary σ}
    (hB : TwoStage.IsPPT encUnit encBMRChallenge (encOption encBMRView) encBool encσ B) :
    Negligible fun k =>
      bmr16Advantage hash moduli keyLens (simulateWord hash moduli keyLens) B k := by
  obtain ⟨P₁, hP₁, hc₁⟩ := bmr16RealGame_closeTo h.polyTime_moduli h.polyTime_keyLens hB.choose
  obtain ⟨P₂, hP₂, hc₂⟩ :=
    bmr16RealGameTyped_closeTo_ccrRealGame h.polyTime_moduli h.polyTime_keyLens hB.choose
  obtain ⟨P₃, hP₃, hc₃⟩ :=
    bmr16SimGameTyped_closeTo_ccrIdealGame h.polyTime_moduli h.polyTime_keyLens hB.choose
  obtain ⟨P₄, hP₄, hc₄⟩ := bmr16SimGame_closeTo h.polyTime_moduli h.polyTime_keyLens hB.choose
  have hccr := h.negligible_advantage
    (isOraclePPT_bmr16Reduction h.polyTime_moduli h.polyTime_keyLens h.polyTime_hash hB)
    (isLegal_bmr16Reduction hash moduli keyLens B)
  have hpoly : PolynomiallyBounded fun k => P₁ k + P₂ k + P₃ k + P₄ k :=
    ((hP₁.add hP₂).add hP₃).add hP₄
  have hgeo := (negligible_geometric (ratio := (2 : ℝ≥0)⁻¹) (by norm_num)).polynomiallyBounded_mul
    hpoly
  exact negligible_mono (hgeo.add hccr) (bmr16Advantage_le_sum hc₁ hc₂ hc₃ hc₄)

/-- Step toward [BallMalkinRosulek2016] Theorem 1: under `MixedModulusCCR`, word-level BMR16
garbling is simulation-secure via `simulateWord`. -/
theorem MixedModulusCCR.bmr16Secure {moduli keyLens : ℕ → List ℕ}
    {hash : List Bool → List Bool → List Bool} (h : MixedModulusCCR moduli keyLens hash) :
    ∃ S : (ℕ × List ℕ × WordBMRShape) → ProbComp BMRView,
      IsPPTOn encBMRSimInput encBMRView S ∧
        ∀ (σ : Type) (encσ : σ ↪ List Bool) (B : ℕ → BMRAdversary σ),
          TwoStage.IsPPT encUnit encBMRChallenge (encOption encBMRView) encBool encσ B →
            Negligible fun k => bmr16Advantage hash moduli keyLens S B k :=
  ⟨simulateWord hash moduli keyLens,
    isPPTOn_simulateWord h.polyTime_moduli h.polyTime_keyLens h.polyTime_hash,
    fun _ _ _ hB => h.negligible_bmr16Advantage hB⟩

/-! ### Non-vacuity witness for `MixedModulusCCR` -/

private noncomputable def constEmptyDistinguisher
    (moduli keyLens : ℕ → List ℕ) : OracleDistinguisher := fun k _ => do
  let ms := moduli k
  let ks := keyLens k
  let cap := replyCapWord (sortModAt ms 0) (sortKeyLenAt ks 0)
  let req := encBMRCCRQueryWord ⟨BitString.lowBits k 0, 0, 0, zeroModVec (sortKeyLenAt ks 0), 1, 0⟩
  let raw ← List.take cap <$> ProbOracleComp.query ((), req)
  let r := (Decoder.list Decoder.unary).decode raw
  pure (decide (r = zeroModVec (sortKeyLenAt ks 0)))

private theorem isOraclePPT_constEmptyDistinguisher {moduli keyLens : ℕ → List ℕ}
    (hmod : ComputableInPolyTime moduli encUnary (encList encUnary))
    (hkl : ComputableInPolyTime keyLens encUnary (encList encUnary)) :
    IsOraclePPT encBool (constEmptyDistinguisher moduli keyLens) := by
  have hreq : ComputableInPolyTime (fun p : ℕ × List Bool => encBMRCCRQueryWord
      ⟨BitString.lowBits p.1 0, 0, 0, zeroModVec (sortKeyLenAt (keyLens p.1) 0), 1, 0⟩)
      (encProd encUnary encBits) encBits := by polytime
  have hcap : ComputableInPolyTime (fun p : ℕ × List Bool =>
      replyCapWord (sortModAt (moduli p.1) 0) (sortKeyLenAt (keyLens p.1) 0))
      (encProd encUnary encBits) encUnary := by polytime
  have hqry := IsOraclePPTOn.query_take () hreq hcap
  have hdec : ComputableInPolyTime (fun pair : (ℕ × List Bool) × List Bool =>
      decide ((Decoder.list Decoder.unary).decode pair.2 =
        zeroModVec (sortKeyLenAt (keyLens pair.1.1) 0)))
      (encProd (encProd encUnary encBits) encBits) encBool := by
    have hd : ComputableInPolyTime (fun pair : (ℕ × List Bool) × List Bool =>
        (Decoder.list Decoder.unary).decode pair.2)
        (encProd (encProd encUnary encBits) encBits) (encList encUnary) :=
      (Decoder.list Decoder.unary).computableInPolyTime.comp (ComputableInPolyTime.snd _ _)
    have hz : ComputableInPolyTime (fun pair : (ℕ × List Bool) × List Bool =>
        zeroModVec (sortKeyLenAt (keyLens pair.1.1) 0))
        (encProd (encProd encUnary encBits) encBits) (encList encUnary) := by polytime
    polytime
  have hmap := hqry.map_with (f := fun p raw =>
    decide ((Decoder.list Decoder.unary).decode raw =
      zeroModVec (sortKeyLenAt (keyLens p.1) 0))) hdec
  exact hmap.congr fun x State oracle s => by
    refine congrArg (fun p => ProbOracleComp.runWith oracle p s) ?_
    dsimp only [constEmptyDistinguisher]
    exact map_eq_pure_bind _ _

private theorem decodeQuery_constEmpty (k : ℕ) {ms ks : List ℕ} (hs₀ : 0 < ms.length) :
    let s₀ : Fin ms.length := ⟨0, hs₀⟩
    (bmrCodec k ms ks).decodeQuery ((), encBMRCCRQueryWord
      ⟨BitString.lowBits k 0, 0, 0, zeroModVec (sortKeyLenAt ks 0), 1, 0⟩) =
      some (bmrTweak k 0, ⟨s₀, s₀, 0, 1, 0⟩) := by
  intro s₀
  have h1 : (1 : ZMod (sortModuli ms s₀)).val = 1 := by
    have hm := two_le_sortModuli ms s₀
    rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  dsimp only [bmrCodec, s₀]
  rw [decodeBMRQuery_eq_some_iff]
  dsimp only [CCRInput.source, CCRInput.target, CCRInput.label, CCRInput.a, CCRInput.b]
  rw [list_ofFn_bmrTweak, labelToWord_zero, h1, ZMod.val_zero]
  rfl

private theorem isLegal_constEmptyDistinguisher {moduli keyLens : ℕ → List ℕ}
    {hash : List Bool → List Bool → List Bool} (h : MixedModulusCCR moduli keyLens hash) (k : ℕ) :
    MixedModulus.CCRAdversary.IsLegal ((bmrCodec k (moduli k) (keyLens k)).adapt
      (constEmptyDistinguisher moduli keyLens k [])) := by
  intro requests b hrun
  let ms := moduli k; let ks := keyLens k; let s₀ : Fin ms.length := ⟨0, h.nonempty_sorts k⟩
  have h1 : (1 : ZMod (sortModuli ms s₀)).val = 1 := by
    have hm := two_le_sortModuli ms s₀
    rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hdec := decodeQuery_constEmpty k (ks := ks) (h.nonempty_sorts k)
  dsimp only [constEmptyDistinguisher] at hrun
  rw [map_eq_pure_bind] at hrun
  obtain ⟨_, hraw, _⟩ := isRun_adapt_bind_pure (bmrCodec k ms ks) _ _ hrun
  rw [isRun_adapt_queryTake (bmrCodec k ms ks) () _ _ hdec hraw]
  refine ⟨fun q' hq' => ?_, fun q₁ hq₁ q₂ hq₂ _ => ?_⟩
  · simp only [List.mem_singleton] at hq'
    subst hq'
    intro ha0
    have := congrArg ZMod.val ha0
    rw [h1, ZMod.val_zero] at this
    omega
  · simp only [List.mem_singleton] at hq₁ hq₂
    rw [hq₁, hq₂]

private theorem eval_uniform_equiv_fst_eq_apply {α β γ : Type}
    [Fintype α] [Fintype β] [DecidableEq β] [Nonempty α]
    (e : α ≃ β × γ) (b₀ : β) :
    ((PMF.uniformOfFintype α).bind fun a => PMF.pure (decide ((e a).1 = b₀))) true =
      (Fintype.card β : ℝ≥0∞)⁻¹ := by
  have : Nonempty β := ⟨b₀⟩
  have : Nonempty γ := ⟨(e (Classical.arbitrary α)).2⟩
  let _instγ : Fintype γ := Fintype.ofInjective (fun c => e.symm (b₀, c)) fun _ _ h =>
    (Prod.mk.inj (e.symm.injective h)).2
  rw [PMF.bind_apply, tsum_eq_sum (s := Finset.univ) (fun _ h => absurd (Finset.mem_univ _) h)]
  have hite : ∀ x : α,
      (PMF.uniformOfFintype α) x * (PMF.pure (decide ((e x).1 = b₀))) true =
        if (e x).1 = b₀ then (Fintype.card α : ℝ≥0∞)⁻¹ else 0 := fun x => by
    rw [PMF.uniformOfFintype_apply, PMF.pure_apply]
    by_cases h : (e x).1 = b₀
    · split_ifs with ht
      · exact mul_one _
      · exact absurd (by simp [h]) ht
    · split_ifs with hf
      · exact absurd hf (by simp [h])
      · exact mul_zero _
  rw [Finset.sum_congr rfl fun x _ => hite x]
  rw [Fintype.sum_equiv e
      (fun x => if (e x).1 = b₀ then (Fintype.card α : ℝ≥0∞)⁻¹ else 0)
      (fun p : β × γ => if p.1 = b₀ then (Fintype.card α : ℝ≥0∞)⁻¹ else 0)
      (fun _ => rfl),
    Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_congr e,
    Fintype.card_prod, Nat.cast_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  have hβ : (Fintype.card β : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hγ : (Fintype.card γ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [ENNReal.mul_inv (Or.inl hβ) (Or.inr hγ), mul_left_comm,
    ENNReal.mul_inv_cancel hγ (ENNReal.natCast_ne_top _), mul_one]

private theorem constEmpty_ccrReal_one {moduli keyLens : ℕ → List ℕ}
    (hs₀ : ∀ k, 0 < (moduli k).length) (k : ℕ) :
    MixedModulus.ccrRealGame (hashAt (fun _ _ => []) k (moduli k) (keyLens k))
      ((bmrCodec k (moduli k) (keyLens k)).adapt
        (constEmptyDistinguisher moduli keyLens k [])) true =
      1 := by
  let ms := moduli k; let ks := keyLens k; let s₀ : Fin ms.length := ⟨0, hs₀ k⟩
  let q : BitString k × CCRInput (sortModuli ms) (sortKeyLens ks) :=
    (bmrTweak k 0, ⟨s₀, s₀, 0, 1, 0⟩)
  have hdec := decodeQuery_constEmpty k (ks := ks) (hs₀ k)
  simp only [MixedModulus.ccrRealGame, ProbComp.eval_bind, ProbComp.eval_uniform]
  have hrun : ∀ δ, OracleComp.interpret
      (OracleComp.sumHandler ProbComp.unifFin fun q' : BitString k ×
        CCRInput (sortModuli (moduli k)) (sortKeyLens (keyLens k)) =>
          (pure (MixedModulus.ccrOracle (hashAt (fun _ _ => []) k (moduli k) (keyLens k)) δ q') :
            ProbComp _))
      ((bmrCodec k (moduli k) (keyLens k)).adapt (constEmptyDistinguisher moduli keyLens k [])) =
      pure true := by
    intro δ
    dsimp only [constEmptyDistinguisher]
    rw [OracleCodec.adapt, ProbOracleComp.simulate_bind, OracleComp.interpret_bind,
      show ProbOracleComp.simulate
          ((bmrCodec k (moduli k) (keyLens k)).wordOracle ProbOracleComp.query)
          (List.take _ <$> ProbOracleComp.query _) =
        (bmrCodec k (moduli k) (keyLens k)).adapt (List.take _ <$> ProbOracleComp.query _) from rfl,
      interpret_adapt_queryTake (bmrCodec k (moduli k) (keyLens k)) _ () _ _ hdec
        (length_encList_labelToWord_le q _),
      pure_bind, ProbOracleComp.simulate_pure, OracleComp.interpret_pure]
    rw [encodeReply_bmrCodec]
    dsimp only [q, CCRInput.target, CCRInput.b]
    rw [MixedModulus.ccrOracle, hashAt_const_empty, zero_add, zero_smul,
      (Decoder.list Decoder.unary).decode_enc, labelToWord_zero]
    exact congrArg pure (decide_eq_true rfl)
  simp only [hrun, ProbComp.eval_pure, PMF.bind_const, PMF.pure_apply, ↓reduceIte]

private theorem constEmpty_ccrIdeal_le {moduli keyLens : ℕ → List ℕ}
    (hs₀ : ∀ k, 0 < (moduli k).length) (k : ℕ) :
    MixedModulus.ccrIdealGame
      ((bmrCodec k (moduli k) (keyLens k)).adapt
        (constEmptyDistinguisher moduli keyLens k [])) true ≤
      (2 : ℝ≥0∞)⁻¹ := by
  let ms := moduli k; let ks := keyLens k; let s₀ : Fin ms.length := ⟨0, hs₀ k⟩
  let q : BitString k × CCRInput (sortModuli ms) (sortKeyLens ks) :=
    (bmrTweak k 0, ⟨s₀, s₀, 0, 1, 0⟩)
  have hdec := decodeQuery_constEmpty k (ks := ks) (hs₀ k)
  simp only [MixedModulus.ccrIdealGame, ProbComp.eval_bind, ProbComp.eval_uniform]
  have hrun : ∀ f : BitString k →
      MixedModulus.CCRTable (sortModuli (moduli k)) (sortKeyLens (keyLens k)),
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin
        fun q' : BitString k × CCRInput (sortModuli (moduli k)) (sortKeyLens (keyLens k)) =>
          (pure (f q'.1 q'.2) : ProbComp _))
        ((bmrCodec k (moduli k) (keyLens k)).adapt (constEmptyDistinguisher moduli keyLens k [])) =
      pure (decide (f q.1 q.2 = 0)) := by
    intro f
    dsimp only [constEmptyDistinguisher]
    rw [OracleCodec.adapt, ProbOracleComp.simulate_bind, OracleComp.interpret_bind,
      show ProbOracleComp.simulate
          ((bmrCodec k (moduli k) (keyLens k)).wordOracle ProbOracleComp.query)
          (List.take _ <$> ProbOracleComp.query _) =
        (bmrCodec k (moduli k) (keyLens k)).adapt (List.take _ <$> ProbOracleComp.query _) from rfl,
      interpret_adapt_queryTake (bmrCodec k (moduli k) (keyLens k)) _ () _ _ hdec
        (length_encList_labelToWord_le q _),
      pure_bind, ProbOracleComp.simulate_pure, OracleComp.interpret_pure]
    rw [encodeReply_bmrCodec]
    dsimp only [q, CCRInput.target]
    rw [(Decoder.list Decoder.unary).decode_enc]
    have hzero : zeroModVec (sortKeyLenAt (keyLens k) 0) =
        labelToWord (ms := moduli k) (ks := keyLens k) ⟨0, hs₀ k⟩ 0 := by
      rw [labelToWord_zero]; rfl
    dsimp only [ms, s₀]
    rw [hzero]
    exact congrArg pure (decide_eq_decide.mpr (labelToWord_injective _).eq_iff)
  simp only [hrun, ProbComp.eval_pure]
  classical
  let e := ((Equiv.piSplitAt q.1 fun _ : BitString k =>
      MixedModulus.CCRTable (sortModuli ms) (sortKeyLens ks)).trans
    (Equiv.prodCongr (Equiv.piSplitAt q.2 fun r : CCRInput (sortModuli ms) (sortKeyLens ks) =>
      Label (sortModuli ms) (sortKeyLens ks) r.target) (Equiv.refl _))).trans
    (Equiv.prodAssoc _ _ _)
  have hcard : 2 ≤ Fintype.card (Label (sortModuli ms) (sortKeyLens ks) q.2.target) := by
    have hpos : 1 ≤ Fintype.card (Fin (sortKeyLens ks q.2.target) →
        ZMod (sortModuli ms q.2.target)) := Fintype.card_pos
    have hm := two_le_sortModuli ms q.2.target
    simpa only [MixedModulus.Label, Fintype.card_prod, ZMod.card] using Nat.mul_le_mul hpos hm
  have hev := eval_uniform_equiv_fst_eq_apply e 0
  dsimp only [ms, ks] at hev
  rw [show (fun a : BitString k →
        MixedModulus.CCRTable (sortModuli (moduli k)) (sortKeyLens (keyLens k)) =>
      PMF.pure (decide (a q.1 q.2 = 0))) = (fun a => PMF.pure (decide ((e a).1 = 0))) from rfl,
    hev]
  exact ENNReal.inv_le_inv.mpr (by exact_mod_cast hcard)

/-- Non-vacuity witness: the constant empty-word hash cannot satisfy `MixedModulusCCR` for any
parameter schedules `(moduli, keyLens)`. -/
theorem not_mixedModulusCCR_constEmpty {moduli keyLens : ℕ → List ℕ}
    (h : MixedModulusCCR moduli keyLens (fun _ _ => [])) : False := by
  have hadv := h.negligible_advantage
    (isOraclePPT_constEmptyDistinguisher h.polyTime_moduli h.polyTime_keyLens)
    (isLegal_constEmptyDistinguisher h)
  refine not_negligible_const (c := (2 : ℝ≥0)⁻¹) (by norm_num) (negligible_mono hadv fun k => ?_)
  have hreal := constEmpty_ccrReal_one (moduli := moduli) (keyLens := keyLens) h.nonempty_sorts k
  have hideal := constEmpty_ccrIdeal_le (moduli := moduli) (keyLens := keyLens) h.nonempty_sorts k
  have hclose := Game.closeTo_iff_coe_advantage_le.mpr (le_refl
    ((MixedModulus.ccrAdvantage (hashAt (fun _ _ => []) k (moduli k) (keyLens k))
      ((bmrCodec k (moduli k) (keyLens k)).adapt
        (constEmptyDistinguisher moduli keyLens k []))) : ℝ≥0∞))
  have hsing : (MixedModulus.ccrRealGame (hashAt (fun _ _ => []) k (moduli k) (keyLens k))
        ((bmrCodec k (moduli k) (keyLens k)).adapt
          (constEmptyDistinguisher moduli keyLens k []))) true ≤
      (MixedModulus.ccrIdealGame ((bmrCodec k (moduli k) (keyLens k)).adapt
        (constEmptyDistinguisher moduli keyLens k []))) true +
      ↑(MixedModulus.ccrAdvantage (hashAt (fun _ _ => []) k (moduli k) (keyLens k))
        ((bmrCodec k (moduli k) (keyLens k)).adapt
          (constEmptyDistinguisher moduli keyLens k []))) := by
    simpa only [PMF.toOuterMeasure_apply_singleton] using hclose ({true} : Set Bool)
  have hpt : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ +
      ↑(MixedModulus.ccrAdvantage (hashAt (fun _ _ => []) k (moduli k) (keyLens k))
        ((bmrCodec k (moduli k) (keyLens k)).adapt
          (constEmptyDistinguisher moduli keyLens k []))) := by
    rw [← hreal]
    exact hsing.trans (add_le_add_left hideal _)
  rw [← ENNReal.coe_le_coe, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]
  have hhalf : (2 : ℝ≥0∞)⁻¹ = 1 - (2 : ℝ≥0∞)⁻¹ := by
    rw [show (1 : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ by
      rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]]
    exact (ENNReal.add_sub_cancel_right (ENNReal.inv_ne_top.mpr (by norm_num))).symm
  exact hhalf.trans_le (tsub_le_iff_left.mpr hpt)

end ReductionAndSecurity

end Cslib.Crypto.Garbling.BMR16
