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
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Languages.Probabilistic.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Primitives.Garbling.BMR16
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Languages.Probabilistic.Traverse
import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Languages.Probabilistic.UniformNat.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SuppCases
import Mathlib.Data.List.GetD

/-!
# Word-level BMR16 mixed-modulus garbling, correctness, and evaluator efficiency

This module defines the word-level representations, garbling algorithms, evaluation algorithms,
word-level correctness proofs, and polynomial-time evaluation certificate for the mixed-modulus
BMR16 garbling scheme (`Cslib.Crypto.Garbling.BMR16`, after Ball, Malkin, and Rosulek
[BallMalkinRosulek2016]). The mixed-modulus CCR game, simulator, asymptotic reduction, and privacy
security proof build separately on this layer (tracked in #6068 and #5293).

## Parameter schedules, labels, and word circuits

At security parameter `k : ℕ`, a sort schedule consists of lists `ms ks : List ℕ`. Sort `i` has
modulus `sortModAt ms i = max 2 (ms.getD i 2) ≥ 2` and dimension `sortKeyLenAt ks i = ks.getD i 0`.
A label of sort `i` is encoded as a list of `ℓ i + 1` natural residues modulo `μ i`, with the
colour in the last position.

`WordBMRGate`, `WordBMRCircuit`, `WordBMRShapeGate`, `WordBMRShape`, `BMRChallenge`, and `BMRView`
carry `enc_structure` word encodings (`encUnary` / `encList`). Admissible circuits (`admissibleBMR`)
satisfy well-typedness of `add` (`kind = 0`), `mul` (`kind = 1`), and `proj` (`kind = 2`) gates
with `gates.length < 2 ^ k`. Plaintext word evaluation (`evalOutputsWord`) and garbled word
evaluation (`evalGarbledWord`) follow `add`/`mul` freely and read projection ciphertexts via
colour-offset decoding, differing from [BallMalkinRosulek2016] Figure 1 / Theorem 1
(§4.1–§4.3, Figure 1, pp. 5–8) in allowing every constant `c` in `Mult_c` and using colour-offset
decoding rather than output-label hashes (authenticity and obliviousness are omitted here).

## Main definitions

* `Cslib.Crypto.Garbling.BMR16.sortModAt`, `Cslib.Crypto.Garbling.BMR16.sortKeyLenAt`:
  sort moduli and key dimensions from parameter lists.
* `Cslib.Crypto.Garbling.BMR16.WordBMRGate`, `.WordBMRShapeGate`, `.WordBMRCircuit`,
  `.WordBMRShape`, `.BMRChallenge`, `.BMRView`: word-level circuit, challenge, and view interfaces.
* `Cslib.Crypto.Garbling.BMR16.admissibleBMR`, `.evalOutputsWord`: admissibility and plaintext
  evaluation on word challenges.
* `Cslib.Crypto.Garbling.BMR16.garbleViewFromCoins`, `.garbleWord`: deterministic-coin and
  dyadic `ProbComp` word-level BMR16 garbling algorithms.
* `Cslib.Crypto.Garbling.BMR16.evalGarbledWord`: word-level BMR16 garbled circuit evaluation.

## Main results

* `Cslib.Crypto.Garbling.BMR16.computableInPolyTime_evalGarbledWord`: `evalGarbledWord` is
  computable in polynomial time.
* `Cslib.Crypto.Garbling.BMR16.evalGarbledWord_garbleViewFromCoins`: word-level correctness on
  all admissible challenges and coin tuples of matching shape and residue bounds.
* `Cslib.Crypto.Garbling.BMR16.evalGarbledWord_of_mem_support_garbleWord`: randomized
  correctness for every view in the support of `garbleWord` on an admissible challenge.

## References

* [M. Ball, T. Malkin, M. Rosulek, *Garbling Gadgets for Boolean and Arithmetic
  Circuits*][BallMalkinRosulek2016]
-/

public section

namespace Cslib.Crypto.Garbling.BMR16

open MixedModulus Probability Turing.MultiTapeTM

/-! ### Sort schedules and residue vectors -/

section Words

/-- The modulus of sort `i` in `ms`, clamped below at `2`. -/
@[expose] def sortModAt (ms : List ℕ) (i : ℕ) : ℕ :=
  max 2 (ms.getD i 2)

/-- The modulus of typed sort `i : Fin ms.length`, at least `2`. -/
private def sortModuli (ms : List ℕ) (i : Fin ms.length) : ℕ :=
  max 2 ms[i]

private instance instNeZeroSortModuli (ms : List ℕ) (i : Fin ms.length) :
    NeZero (sortModuli ms i) :=
  ⟨by unfold sortModuli; omega⟩

private theorem two_le_sortModAt (ms : List ℕ) (i : ℕ) : 2 ≤ sortModAt ms i :=
  le_max_left _ _

private theorem sortModAt_pos (ms : List ℕ) (i : ℕ) : 0 < sortModAt ms i :=
  lt_of_lt_of_le (by decide) (two_le_sortModAt ms i)

private theorem sortModuli_eq (ms : List ℕ) (i : Fin ms.length) :
    sortModuli ms i = sortModAt ms i.val := by
  simp only [sortModuli, sortModAt, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem i.isLt, Option.getD_some]
  rfl

private theorem two_le_sortModuli (ms : List ℕ) (i : Fin ms.length) : 2 ≤ sortModuli ms i := by
  rw [sortModuli_eq]
  exact two_le_sortModAt ms i.val

/-- The key dimension of sort `i` in `ks`. -/
@[expose] def sortKeyLenAt (ks : List ℕ) (i : ℕ) : ℕ :=
  ks.getD i 0

/-- The key dimension of typed sort `i`. -/
private def sortKeyLens (ks : List ℕ) {n : ℕ} (i : Fin n) : ℕ :=
  sortKeyLenAt ks i.val

private theorem list_getD_mem {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) (d : α) :
    l.getD i d ∈ l :=
  (List.getD_eq_getElem l d hi).symm ▸ List.getElem_mem hi

/-- Encode a typed label as `ℓ i + 1` natural residues `< μ i`, colour last. -/
private def labelToWord {ms ks : List ℕ} (i : Fin ms.length)
    (L : Label (sortModuli ms) (sortKeyLens ks) i) : List ℕ :=
  List.ofFn (fun r : Fin (sortKeyLens ks i) => (L.1 r).val) ++ [L.2.val]

/-- Decode a word of natural residues into a typed label modulo `sortModuli ms i`. -/
private def wordToLabel (ms ks : List ℕ) (i : Fin ms.length) (w : List ℕ) :
    Label (sortModuli ms) (sortKeyLens ks) i :=
  (fun r : Fin (sortKeyLens ks i) => (w.getD r.val 0 : ZMod (sortModuli ms i)),
    (w.getD (sortKeyLens ks i) 0 : ZMod (sortModuli ms i)))

private theorem length_labelToWord {ms ks : List ℕ} (i : Fin ms.length)
    (L : Label (sortModuli ms) (sortKeyLens ks) i) :
    (labelToWord i L).length = sortKeyLens ks i + 1 := by
  simp [labelToWord]

@[simp] private theorem wordToLabel_labelToWord {ms ks : List ℕ} (i : Fin ms.length)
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

private theorem labelToWord_wordToLabel {ms ks : List ℕ} (i : Fin ms.length) (w : List ℕ)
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

@[simp] private theorem wordToLabel_zeroModVec (ms ks : List ℕ) (i : Fin ms.length) :
    wordToLabel ms ks i (zeroModVec (sortKeyLens ks i)) = 0 := by
  ext r <;> simp [wordToLabel, zeroModVec, List.getD_eq_getElem?_getD]

private theorem wordToLabel_addModVec (ms ks : List ℕ) (i : Fin ms.length) (a b : List ℕ) :
    wordToLabel ms ks i (addModVec (sortModuli ms i) (sortKeyLens ks i) a b) =
      wordToLabel ms ks i a + wordToLabel ms ks i b := by
  ext r <;> simp [wordToLabel, addModVec, List.getD_eq_getElem?_getD, ZMod.natCast_mod]

private theorem wordToLabel_subModVec (ms ks : List ℕ) (i : Fin ms.length) (a b : List ℕ) :
    wordToLabel ms ks i (subModVec (sortModuli ms i) (sortKeyLens ks i) a b) =
      wordToLabel ms ks i a - wordToLabel ms ks i b := by
  ext r
  · simpa [wordToLabel, subModVec, List.getD_eq_getElem?_getD, r.isLt,
      Nat.add_sub_assoc (Nat.mod_lt _ (NeZero.pos (sortModuli ms i))).le] using
      ZMod.natCast_add_sub_mod_eq_sub (sortModuli ms i) (a.getD r.val 0) (b.getD r.val 0)
  · simpa [wordToLabel, subModVec, List.getD_eq_getElem?_getD,
      Nat.add_sub_assoc (Nat.mod_lt _ (NeZero.pos (sortModuli ms i))).le] using
      ZMod.natCast_add_sub_mod_eq_sub (sortModuli ms i) (a.getD (sortKeyLens ks i) 0)
        (b.getD (sortKeyLens ks i) 0)

private theorem wordToLabel_negModVec (ms ks : List ℕ) (i : Fin ms.length) (a : List ℕ) :
    wordToLabel ms ks i (negModVec (sortModuli ms i) (sortKeyLens ks i) a) =
      -wordToLabel ms ks i a := by
  ext r
  · simpa [wordToLabel, negModVec, List.getD_eq_getElem?_getD, r.isLt] using
      (ZMod.natCast_mod _ (sortModuli ms i)).trans
        (ZMod.natCast_sub_mod_eq_neg (sortModuli ms i) (a.getD r.val 0))
  · simpa [wordToLabel, negModVec, List.getD_eq_getElem?_getD] using
      (ZMod.natCast_mod _ (sortModuli ms i)).trans
        (ZMod.natCast_sub_mod_eq_neg (sortModuli ms i) (a.getD (sortKeyLens ks i) 0))

private theorem wordToLabel_smulModVec (ms ks : List ℕ) (i : Fin ms.length) (c : ℕ) (a : List ℕ) :
    wordToLabel ms ks i (smulModVec (sortModuli ms i) (sortKeyLens ks i) c a) =
      (c : ZMod (sortModuli ms i)) • wordToLabel ms ks i a := by
  ext r <;> simp [wordToLabel, smulModVec, List.getD_eq_getElem?_getD, ZMod.natCast_mod,
    smul_eq_mul]

end Words

/-! ### Word hash -/

section Hash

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
private def hashAt (hash : List Bool → List Bool → List Bool) (k : ℕ) (ms ks : List ℕ) :
    MixedModulusHash (BitString k) (sortModuli ms) (sortKeyLens ks) :=
  fun t i X j => wordToLabel ms ks j
    (hashWordAt hash k ms ks (List.ofFn t) i.val (labelToWord i X) j.val)

end Hash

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

/-- Challenge `(circuit, input)` chosen for BMR16 word garbling. -/
structure BMRChallenge where
  /-- The mixed-modulus word circuit. -/
  circuit : WordBMRCircuit
  /-- Input residues modulo each input wire's sort modulus. -/
  input : List ℕ
  deriving DecidableEq

/-- Framed encoding of a BMR16 garbling challenge. -/
enc_structure encBMRChallenge : BMRChallenge where
  circuit : encWordBMRCircuit, input : (encList encUnary)

/-- Garbled view `(tables, inputLabels, decoding)` produced by word garbling. -/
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

/-- Full challenge admissibility predicate checked by word garbling correctness. -/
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

/-! ### Word-level garbling and evaluation -/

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
private noncomputable def sampleRes (k m : ℕ) : ProbComp ℕ :=
  (fun r => min r m) <$> ProbComp.sampleModNat (k + m) m

/-- Sample one word label of modulus `m` and key dimension `len`. -/
private noncomputable def sampleLabelWord (k m len : ℕ) : ProbComp (List ℕ) := do
  let key ← OracleComp.replicate len (sampleRes k m)
  let col ← sampleRes k m
  return key ++ [col]

/-- Sample independent label words for all wire sorts in `sorts`. -/
private noncomputable def sampleInputLabels (k : ℕ) (ms ks sorts : List ℕ) :
    ProbComp (List (List ℕ)) :=
  sorts.mapM fun s => sampleLabelWord k (sortModAt ms s) (sortKeyLenAt ks s)

/-- Sample offset vectors `δs` for all sorts in `ms`. -/
private noncomputable def sampleOffsets (k : ℕ) (ms ks : List ℕ) : ProbComp (List (List ℕ)) :=
  (List.range ms.length).mapM fun i =>
    OracleComp.replicate (sortKeyLenAt ks i) (sampleRes k (sortModAt ms i))

/-- Word-level `ProbComp` garbling view sampler for challenge `ch`. -/
noncomputable def garbleWord (hash : List Bool → List Bool → List Bool) (k : ℕ)
    (ms ks : List ℕ) (ch : BMRChallenge) : ProbComp BMRView := do
  let δs ← sampleOffsets k ms ks
  let E ← sampleInputLabels k ms ks ch.circuit.inputSorts
  return garbleViewFromCoins hash k ms ks ch δs E

end WordGarbling

/-! ### Polynomial-time certificate for word evaluation -/

section EvaluatorPolyTime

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
  polytime [addModVec]

@[local fun_prop]
private theorem subModVec_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {m len : γ → ℕ} {a b : γ → List ℕ}
    (hm : ComputableInPolyTime m encIn encUnary) (hlen : ComputableInPolyTime len encIn encUnary)
    (ha : ComputableInPolyTime a encIn (encList encUnary))
    (hb : ComputableInPolyTime b encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => subModVec (m x) (len x) (a x) (b x)) encIn
      (encList encUnary) := by
  polytime [subModVec]

@[local fun_prop]
private theorem smulModVec_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {m len c : γ → ℕ} {a : γ → List ℕ}
    (hm : ComputableInPolyTime m encIn encUnary) (hlen : ComputableInPolyTime len encIn encUnary)
    (hc : ComputableInPolyTime c encIn encUnary)
    (ha : ComputableInPolyTime a encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => smulModVec (m x) (len x) (c x) (a x)) encIn
      (encList encUnary) := by
  polytime [smulModVec]

private theorem sortModAt_le_length_encList (ms : List ℕ) (i : ℕ) :
    sortModAt ms i ≤ 2 + (encList encUnary ms).length := by
  dsimp only [sortModAt]
  by_cases hlt : i < ms.length
  · have hle := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
      ms (ms.getD i 2) ((List.getD_eq_getElem ms 2 hlt).symm ▸ List.getElem_mem hlt)
    enc_len at hle
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt),
      Option.getD_none]
    omega

private theorem sortKeyLenAt_le_length_encList (ks : List ℕ) (idx : ℕ) :
    sortKeyLenAt ks idx ≤ (encList encUnary ks).length := by
  dsimp only [sortKeyLenAt]
  by_cases hlt : idx < ks.length
  · have hle := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
      ks (ks.getD idx 0) ((List.getD_eq_getElem ks 0 hlt).symm ▸ List.getElem_mem hlt)
    simpa only [encUnary_apply, List.length_replicate] using hle
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt),
      Option.getD_none]
    exact Nat.zero_le _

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
  refine (ComputableInPolyTime.foldlWith_spec
    (step := fun p acc v => addModVec p.1 p.2 acc v)
    (hm.prod hlen) hxs (zeroModVec_polyTime hlen) hstep inv ?_ ?_
    (size := fun x => (len x + 1) * (2 * m x + 1)) (by growth_poly) ?_).1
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
    · exact hs _ ((List.getD_eq_getElem sorts 0 ha).symm ▸ List.getElem_mem ha)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt ha),
        Option.getD_none]
      exact Nat.zero_le _
  · have hle : g.targetSort ≤ (encWordBMRShapeGate g).length := by
      enc_len [encWordBMRShapeGate_apply, encWordBMRShapeGateFields]
    exact hle.trans hg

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
  have hhead : ComputableInPolyTime (fun x => (st x).2.2.1.headD ([] : List (List ℕ)))
      encIn (encList (encList encUnary)) :=
    ComputableInPolyTime.listHeadDWithInput (by polytime) (ComputableInPolyTime.const [])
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
    simp only [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
    enc_len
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
  growth_poly [length_le_length_encList]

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

/-- Word garbled-circuit evaluation `evalGarbledWord` is computable in polynomial time. -/
theorem computableInPolyTime_evalGarbledWord {γ : Type} {encIn : γ ↪ List Bool}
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

end EvaluatorPolyTime

/-! ### Typed BMR16 bridge and word-level correctness -/

section TypedBridge

/-- Tweak schedule mapping gate index `idx` to its `k`-bit binary word. -/
private def bmrTweak (k : ℕ) (idx : ℕ) : BitString k :=
  BitString.ofList k (BitString.lowBits k idx)

@[simp] private theorem list_ofFn_bmrTweak (k idx : ℕ) :
    List.ofFn (bmrTweak k idx) = BitString.lowBits k idx :=
  BitString.ofFn_ofList (BitString.length_lowBits k idx)

/-- Recursive admissibility check along a gate list starting at sort context `sorts`. -/
private def gatesOk (ms : List ℕ) (sorts : List ℕ) : List WordBMRGate → Bool
  | [] => true
  | g :: gs => admissibleGate ms sorts g && gatesOk ms (stepGateSorts sorts g) gs

private theorem foldl_admissibleGateStep_false (ms sorts : List ℕ) (gates : List WordBMRGate) :
    (gates.foldl (admissibleGateStep ms) (false, sorts)).1 = false := by
  induction gates generalizing sorts with
  | nil => rfl
  | cons g gs ih =>
    simpa only [List.foldl_cons, admissibleGateStep, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte] using ih sorts

private theorem foldl_admissibleGateStep_true_iff (ms sorts : List ℕ) (gates : List WordBMRGate) :
    (gates.foldl (admissibleGateStep ms) (true, sorts)).1 = true ↔
      gatesOk ms sorts gates = true := by
  induction gates generalizing sorts with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons, admissibleGateStep, Bool.true_and, gatesOk, Bool.and_eq_true]
    cases h : admissibleGate ms sorts g
    · simp [foldl_admissibleGateStep_false]
    · simpa only [↓reduceIte, true_and] using ih (stepGateSorts sorts g)

private theorem foldl_admissibleGateStep_snd (ms sorts : List ℕ) (gates : List WordBMRGate)
    (h : gatesOk ms sorts gates = true) :
    (gates.foldl (admissibleGateStep ms) (true, sorts)).2 = gates.foldl stepGateSorts sorts := by
  induction gates generalizing sorts with
  | nil => rfl
  | cons g gs ih =>
    simp only [gatesOk, Bool.and_eq_true] at h
    simp only [List.foldl_cons, admissibleGateStep, h.1, Bool.true_and, ↓reduceIte]
    exact ih (stepGateSorts sorts g) h.2

private theorem admissibleGates_spec (ms inputSorts : List ℕ) (gates : List WordBMRGate) :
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

private theorem admissibleGates_snd {ms inputSorts : List ℕ} {gates : List WordBMRGate}
    (h : (admissibleGates ms inputSorts gates).1 = true) :
    (admissibleGates ms inputSorts gates).2 = gates.foldl stepGateSorts inputSorts := by
  have ⟨hs, hg⟩ := (admissibleGates_spec ms inputSorts gates).mp h
  have hall : inputSorts.all (fun s => decide (s < ms.length)) = true :=
    List.all_eq_true.mpr fun s hs' => decide_eq_true (hs s hs')
  dsimp only [admissibleGates]
  rw [hall]
  exact foldl_admissibleGateStep_snd ms inputSorts gates hg

private theorem admissibleGate_kind0 {ms sorts : List ℕ} {g : WordBMRGate} (h0 : g.kind = 0)
    (hg : admissibleGate ms sorts g = true) :
    g.targetSort < ms.length ∧
      ∀ r ∈ g.args, r < sorts.length ∧ sorts.getD r 0 = g.targetSort := by
  simpa only [admissibleGate, h0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] using hg

private theorem admissibleGate_kind1 {ms sorts : List ℕ} {g : WordBMRGate} (h0 : g.kind ≠ 0)
    (h1 : g.kind = 1) (hg : admissibleGate ms sorts g = true) :
    g.arg < sorts.length ∧ g.coeff < sortModAt ms (sorts.getD g.arg 0) := by
  simp only [admissibleGate, h0, ↓reduceIte] at hg
  simpa only [h1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] using hg

private theorem admissibleGate_kind2 {ms sorts : List ℕ} {g : WordBMRGate} (h0 : g.kind ≠ 0)
    (h1 : g.kind ≠ 1) (hg : admissibleGate ms sorts g = true) :
    g.kind = 2 ∧ g.arg < sorts.length ∧ g.targetSort < ms.length ∧
      g.projTable.length = sortModAt ms (sorts.getD g.arg 0) ∧
      ∀ v ∈ g.projTable, v < sortModAt ms g.targetSort := by
  simp only [admissibleGate, h0, h1, ↓reduceIte] at hg
  split_ifs at hg with h2
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hg
  exact ⟨h2, hg.1.1.1, hg.1.1.2, hg.1.2, hg.2⟩

private theorem admissibleGate_gateOutSort_lt {ms sorts : List ℕ} {g : WordBMRGate}
    (hs : ∀ s ∈ sorts, s < ms.length) (hg : admissibleGate ms sorts g = true) :
    gateOutSort sorts g < ms.length := by
  by_cases h0 : g.kind = 0
  · have hne : g.kind ≠ 1 := by omega
    simp only [gateOutSort, hne, ↓reduceIte]
    exact (admissibleGate_kind0 h0 hg).1
  · by_cases h1 : g.kind = 1
    · simp only [gateOutSort, h1, ↓reduceIte]
      have harg := (admissibleGate_kind1 h0 h1 hg).1
      exact hs _ ((List.getD_eq_getElem sorts 0 harg).symm ▸ List.getElem_mem harg)
    · simp only [gateOutSort, h1, ↓reduceIte]
      exact (admissibleGate_kind2 h0 h1 hg).2.2.1

private theorem foldl_stepGateSorts_lt {ms sorts : List ℕ} {gates : List WordBMRGate}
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
private def toTypedSorts (ms : List ℕ) :
    (sorts : List ℕ) → (∀ s ∈ sorts, s < ms.length) → List (Fin ms.length)
  | [], _ => []
  | s :: ss, hs => ⟨s, hs s (by simp)⟩ :: toTypedSorts ms ss fun t ht => hs t (by simp [ht])

private theorem outSorts_lt {ms sorts : List ℕ} {gates : List WordBMRGate} {outs : List ℕ}
    (hs : ∀ s ∈ sorts, s < ms.length) (hg : gatesOk ms sorts gates = true)
    (ho : ∀ r ∈ outs, r < (gates.foldl stepGateSorts sorts).length) :
    ∀ s ∈ outs.map fun r => (gates.foldl stepGateSorts sorts).getD r 0, s < ms.length := by
  intro s hs'
  rw [List.mem_map] at hs'
  obtain ⟨r, hr, rfl⟩ := hs'
  exact foldl_stepGateSorts_lt hs hg _
    ((List.getD_eq_getElem _ 0 (ho r hr)).symm ▸ List.getElem_mem (ho r hr))

/-- Transport a `Ref` across an index equality. -/
private def castRef {ms : List ℕ} {Γ : List (Fin ms.length)} {i j : Fin ms.length}
    (h : i = j) (r : Ref Γ i) : Ref Γ j :=
  match h with
  | rfl => r

/-- Construct a typed wire reference from a bounded index `r < sorts.length`. -/
private def toTypedRefRaw (ms : List ℕ) :
    (sorts : List ℕ) → (hs : ∀ s ∈ sorts, s < ms.length) → (r : ℕ) → (hr : r < sorts.length) →
      Ref (toTypedSorts ms sorts hs)
        ⟨sorts.getD r 0, hs _ ((List.getD_eq_getElem sorts 0 hr).symm ▸ List.getElem_mem hr)⟩
  | _ :: _, _, 0, _ => .here
  | _ :: ss, hs, r + 1, hr =>
    .there (toTypedRefRaw ms ss (fun t ht => hs t (by simp [ht])) r (Nat.lt_of_succ_lt_succ hr))

/-- Construct a typed wire reference targeting sort `i` using `sorts.getD r 0 = i.val`. -/
private def toTypedRef (ms : List ℕ) (sorts : List ℕ) (hs : ∀ s ∈ sorts, s < ms.length)
    (r : ℕ) (hr : r < sorts.length) (i : Fin ms.length) (hi : sorts.getD r 0 = i.val) :
    Ref (toTypedSorts ms sorts hs) i :=
  castRef (Fin.ext hi) (toTypedRefRaw ms sorts hs r hr)

/-- Construct output wire references for `outs` in context `sorts`. -/
private def toTypedOutRefs (ms sorts : List ℕ) (hs : ∀ s ∈ sorts, s < ms.length) :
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
private def toTypedProj (ms : List ℕ) (i j : Fin ms.length) (tbl : List ℕ) :
    Projection (sortModuli ms) i j :=
  fun x => (tbl.getD x.val 0 : ZMod (sortModuli ms j))

/-- Construct an addition gate when the step output sort equals the gate target sort. -/
private def mkAddCircuit {ms : List ℕ} {Γ Θ : List (Fin ms.length)} {i j : Fin ms.length}
    (h : i = j) (args : List (Ref Γ j))
    (next : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) (i :: Γ) Θ) :
    MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) Γ Θ :=
  match h with
  | rfl => .add args next

/-- Construct a scalar multiplication gate when the step output sort matches the source sort. -/
private def mkMulCircuit {ms : List ℕ} {Γ Θ : List (Fin ms.length)} {i j : Fin ms.length}
    (h : i = j) (c : ZMod (sortModuli ms j)) (arg : Ref Γ j)
    (next : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) (i :: Γ) Θ) :
    MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) Γ Θ :=
  match h with
  | rfl => .mul c arg next

/-- Construct a projection gate when the step output sort matches the projection target sort. -/
private def mkProjCircuit {ms : List ℕ} {Γ Θ : List (Fin ms.length)} {i i' j : Fin ms.length}
    (h : i = i') (arg : Ref Γ j) (φ : Projection (sortModuli ms) j i')
    (next : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) (i :: Γ) Θ) :
    MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) Γ Θ :=
  match h with
  | rfl => .proj arg φ next

/-- Build typed wire references for `add` arguments targeting sort `j`. -/
private def toTypedArgs (ms sorts : List ℕ) (hs : ∀ s ∈ sorts, s < ms.length)
    (j : Fin ms.length) :
    (args : List ℕ) → (∀ r ∈ args, r < sorts.length ∧ sorts.getD r 0 = j.val) →
      List (Ref (toTypedSorts ms sorts hs) j)
  | [], _ => []
  | r :: rs, h =>
    toTypedRef ms sorts hs r (h r (by simp)).1 j (h r (by simp)).2 ::
      toTypedArgs ms sorts hs j rs fun t ht => h t (by simp [ht])

/-- Convert an admissible suffix `gates` and output wires `outs` into a typed
`MixedModulusCircuit`. -/
private def toTypedCircuitFrom (ms sorts : List ℕ) (hs : ∀ s ∈ sorts, s < ms.length) :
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
      let j : Fin ms.length :=
        ⟨sorts.getD g.arg 0, hs _ (list_getD_mem sorts hadm.1 0)⟩
      have heq : outIdx = j :=
        Fin.ext (by dsimp only [outIdx, j, gateOutSort]; simp [h1])
      mkMulCircuit heq (g.coeff : ZMod (sortModuli ms j))
        (toTypedRefRaw ms sorts hs g.arg hadm.1) next
    else
      let hadm := admissibleGate_kind2 h0 h1 hga
      let j : Fin ms.length :=
        ⟨sorts.getD g.arg 0, hs _ (list_getD_mem sorts hadm.2.1 0)⟩
      let i' : Fin ms.length := ⟨g.targetSort, hadm.2.2.1⟩
      have heq : outIdx = i' :=
        Fin.ext (by dsimp only [outIdx, i', gateOutSort]; simp [h1])
      mkProjCircuit heq (toTypedRefRaw ms sorts hs g.arg hadm.2.1)
        (toTypedProj ms j i' g.projTable) next

/-- Convert residue environment to a list of natural numbers `< sortModAt`. -/
private def residueEnvToWord {ms : List ℕ} :
    {Γ : List (Fin ms.length)} → Env (Residue (sortModuli ms)) Γ → List ℕ
  | [], () => []
  | _ :: _, (x, rest) => x.val :: residueEnvToWord rest

/-- Convert input residue list into a typed `Env (Residue (sortModuli ms))`. -/
private def wordToResidueEnv (ms : List ℕ) :
    (sorts : List ℕ) → (hs : ∀ s ∈ sorts, s < ms.length) → List ℕ →
      Env (Residue (sortModuli ms)) (toTypedSorts ms sorts hs)
  | [], _, _ => ()
  | s :: ss, hs, xs =>
    ((xs.headD 0 : ZMod (sortModuli ms ⟨s, hs s (by simp)⟩)),
      wordToResidueEnv ms ss (fun t ht => hs t (by simp [ht])) xs.tail)

/-- Convert label environment to a list of label words. -/
private def labelEnvToWord {ms ks : List ℕ} :
    {Γ : List (Fin ms.length)} → Env (Label (sortModuli ms) (sortKeyLens ks)) Γ → List (List ℕ)
  | [], () => []
  | i :: _, (W, rest) => labelToWord i W :: labelEnvToWord rest

/-- Convert typed offsets `δ` into word list representation. -/
private def offsetsToWord (ms ks : List ℕ)
    (δ : ∀ i : Fin ms.length, Fin (sortKeyLens ks i) → ZMod (sortModuli ms i)) :
    List (List ℕ) :=
  (List.range ms.length).map fun i =>
    (List.range (sortKeyLenAt ks i)).map fun r =>
      if h : i < ms.length ∧ r < sortKeyLenAt ks i then (δ ⟨i, h.1⟩ ⟨r, h.2⟩).val else 0

private theorem nzMod_cast_ne_zero {m r : ℕ} (hm : 2 ≤ m) (hr : r < m - 1) :
    ((r + 1 : ℕ) : ZMod m) ≠ 0 := by
  have : NeZero m := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
  omega

/-- Convert typed garbled projection tables into word tables in evaluation order. -/
private def tablesToWord {ms ks : List ℕ} :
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
private def viewToWord (ms ks : List ℕ) {Γ Θ : List (Fin ms.length)}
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

private theorem labelToWord_modVec {ms ks : List ℕ} (i : Fin ms.length) (f : ℕ → ℕ)
    {L : Label (sortModuli ms) (sortKeyLens ks) i}
    (hw : wordToLabel ms ks i
      ((List.range (sortKeyLens ks i + 1)).map (fun r => f r % sortModuli ms i)) = L) :
    labelToWord i L =
      (List.range (sortKeyLens ks i + 1)).map (fun r => f r % sortModuli ms i) := by
  let w := (List.range (sortKeyLens ks i + 1)).map (fun r => f r % sortModuli ms i)
  have hlt : ∀ x ∈ w, x < sortModuli ms i := fun x hx => by
    simp only [w, List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx
    exact Nat.mod_lt _ (NeZero.pos _)
  exact (congrArg (labelToWord i) hw).symm.trans (labelToWord_wordToLabel i w (by simp [w]) hlt)

private theorem labelToWord_add {ms ks : List ℕ} (i : Fin ms.length)
    (a b : Label (sortModuli ms) (sortKeyLens ks) i) :
    labelToWord i (a + b) =
      addModVec (sortModuli ms i) (sortKeyLens ks i) (labelToWord i a) (labelToWord i b) := by
  dsimp only [addModVec]
  exact labelToWord_modVec i _ (by
    change wordToLabel ms ks i (addModVec _ _ _ _) = a + b
    simp only [wordToLabel_addModVec, wordToLabel_labelToWord])

private theorem labelToWord_sub {ms ks : List ℕ} (i : Fin ms.length)
    (a b : Label (sortModuli ms) (sortKeyLens ks) i) :
    labelToWord i (a - b) =
      subModVec (sortModuli ms i) (sortKeyLens ks i) (labelToWord i a) (labelToWord i b) := by
  dsimp only [subModVec]
  exact labelToWord_modVec i _ (by
    change wordToLabel ms ks i (subModVec _ _ _ _) = a - b
    simp only [wordToLabel_subModVec, wordToLabel_labelToWord])

private theorem labelToWord_neg {ms ks : List ℕ} (i : Fin ms.length)
    (a : Label (sortModuli ms) (sortKeyLens ks) i) :
    labelToWord i (-a) = negModVec (sortModuli ms i) (sortKeyLens ks i) (labelToWord i a) := by
  dsimp only [negModVec]
  exact labelToWord_modVec i _ (by
    change wordToLabel ms ks i (negModVec _ _ _) = -a
    simp only [wordToLabel_negModVec, wordToLabel_labelToWord])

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
    (mkAddCircuit h args next).eval V =
      next.eval (Env.cons (castResidue h.symm (args.map V.get).sum) V) := by
  cases h; rfl

private theorem eval_mkMulCircuit {ms : List ℕ} {Γ Θ : List (Fin ms.length)}
    {i j : Fin ms.length} (h : i = j) (c : ZMod (sortModuli ms j)) (arg : Ref Γ j)
    (next : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) (i :: Γ) Θ)
    (V : Env (Residue (sortModuli ms)) Γ) :
    (mkMulCircuit h c arg next).eval V =
      next.eval (Env.cons (castResidue h.symm (c * V.get arg)) V) := by
  cases h; rfl

private theorem eval_mkProjCircuit {ms : List ℕ} {Γ Θ : List (Fin ms.length)}
    {i i' j : Fin ms.length} (h : i = i') (arg : Ref Γ j)
    (φ : Projection (sortModuli ms) j i')
    (next : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms)) (i :: Γ) Θ)
    (V : Env (Residue (sortModuli ms)) Γ) :
    (mkProjCircuit h arg φ next).eval V =
      next.eval (Env.cons (castResidue h.symm (φ (V.get arg))) V) := by
  cases h; rfl

private def castResEnv {ms : List ℕ} {Γ₁ Γ₂ : List (Fin ms.length)} (h : Γ₁ = Γ₂)
    (V : Env (Residue (sortModuli ms)) Γ₁) : Env (Residue (sortModuli ms)) Γ₂ :=
  match h with
  | rfl => V

private theorem gatesOk_head {ms sorts : List ℕ} {g : WordBMRGate} {gs : List WordBMRGate}
    (h : gatesOk ms sorts (g :: gs) = true) : admissibleGate ms sorts g = true :=
  (Bool.and_eq_true _ _ |>.mp h).1

private theorem gatesOk_tail {ms sorts : List ℕ} {g : WordBMRGate} {gs : List WordBMRGate}
    (h : gatesOk ms sorts (g :: gs) = true) : gatesOk ms (stepGateSorts sorts g) gs = true :=
  (Bool.and_eq_true _ _ |>.mp h).2

private theorem stepGateSorts_mem_lt {ms sorts : List ℕ} {g : WordBMRGate}
    (hs : ∀ s ∈ sorts, s < ms.length) (hga : admissibleGate ms sorts g = true) :
    ∀ s ∈ stepGateSorts sorts g, s < ms.length := fun s hs' =>
  (List.mem_cons.mp hs').elim (fun heq => heq ▸ admissibleGate_gateOutSort_lt hs hga) (hs s)

private theorem foldl_stepGateSorts_tail_lt {sorts : List ℕ} {g : WordBMRGate}
    {gs : List WordBMRGate} {outs : List ℕ}
    (ho : ∀ r ∈ outs, r < ((g :: gs).foldl stepGateSorts sorts).length) :
    ∀ r ∈ outs, r < (gs.foldl stepGateSorts (stepGateSorts sorts g)).length :=
  ho

private theorem toTypedSorts_stepGateSorts {ms sorts : List ℕ} {g : WordBMRGate}
    (hs : ∀ s ∈ sorts, s < ms.length) (hga : admissibleGate ms sorts g = true) :
    ⟨gateOutSort sorts g, admissibleGate_gateOutSort_lt hs hga⟩ :: toTypedSorts ms sorts hs =
      toTypedSorts ms (stepGateSorts sorts g) (stepGateSorts_mem_lt hs hga) :=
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

/-- Shared dependent step data for one admissible gate `g` at the head of `g :: gs`. -/
private inductive GateStepKind (ms sorts : List ℕ) (hs : ∀ s ∈ sorts, s < ms.length)
    (g : WordBMRGate) (gs : List WordBMRGate) (hg : gatesOk ms sorts (g :: gs) = true)
    (outs : List ℕ) (ho : ∀ r ∈ outs, r < ((g :: gs).foldl stepGateSorts sorts).length) where
  | add (h0 : g.kind = 0)
      (hadm : g.targetSort < ms.length ∧
        ∀ r ∈ g.args, r < sorts.length ∧ sorts.getD r 0 = g.targetSort)
      (heq : ⟨gateOutSort sorts g, admissibleGate_gateOutSort_lt hs (gatesOk_head hg)⟩ =
        (⟨g.targetSort, hadm.1⟩ : Fin ms.length))
      (hC : toTypedCircuitFrom ms sorts hs (g :: gs) hg outs ho =
        mkAddCircuit heq (toTypedArgs ms sorts hs ⟨g.targetSort, hadm.1⟩ g.args hadm.2)
          (castCircuit (toTypedSorts_stepGateSorts hs (gatesOk_head hg))
            (toTypedOutSorts_tail hs hg ho)
            (toTypedCircuitFrom ms (stepGateSorts sorts g)
              (stepGateSorts_mem_lt hs (gatesOk_head hg)) gs (gatesOk_tail hg) outs
              (foldl_stepGateSorts_tail_lt ho))))
  | mul (h0 : g.kind ≠ 0) (h1 : g.kind = 1)
      (hadm : g.arg < sorts.length ∧ g.coeff < sortModAt ms (sorts.getD g.arg 0))
      (heq : ⟨gateOutSort sorts g, admissibleGate_gateOutSort_lt hs (gatesOk_head hg)⟩ =
        (⟨sorts.getD g.arg 0, hs _ (list_getD_mem sorts hadm.1 0)⟩ : Fin ms.length))
      (hC : toTypedCircuitFrom ms sorts hs (g :: gs) hg outs ho =
        mkMulCircuit heq
          (g.coeff : ZMod (sortModuli ms ⟨sorts.getD g.arg 0, hs _ (list_getD_mem sorts hadm.1 0)⟩))
          (toTypedRefRaw ms sorts hs g.arg hadm.1)
          (castCircuit (toTypedSorts_stepGateSorts hs (gatesOk_head hg))
            (toTypedOutSorts_tail hs hg ho)
            (toTypedCircuitFrom ms (stepGateSorts sorts g)
              (stepGateSorts_mem_lt hs (gatesOk_head hg)) gs (gatesOk_tail hg) outs
              (foldl_stepGateSorts_tail_lt ho))))
  | proj (h0 : g.kind ≠ 0) (h1 : g.kind ≠ 1)
      (hadm : g.kind = 2 ∧ g.arg < sorts.length ∧ g.targetSort < ms.length ∧
        g.projTable.length = sortModAt ms (sorts.getD g.arg 0) ∧
        ∀ v ∈ g.projTable, v < sortModAt ms g.targetSort)
      (heq : ⟨gateOutSort sorts g, admissibleGate_gateOutSort_lt hs (gatesOk_head hg)⟩ =
        (⟨g.targetSort, hadm.2.2.1⟩ : Fin ms.length))
      (hC : toTypedCircuitFrom ms sorts hs (g :: gs) hg outs ho =
        mkProjCircuit heq (toTypedRefRaw ms sorts hs g.arg hadm.2.1)
          (toTypedProj ms ⟨sorts.getD g.arg 0, hs _ (list_getD_mem sorts hadm.2.1 0)⟩
            ⟨g.targetSort, hadm.2.2.1⟩ g.projTable)
          (castCircuit (toTypedSorts_stepGateSorts hs (gatesOk_head hg))
            (toTypedOutSorts_tail hs hg ho)
            (toTypedCircuitFrom ms (stepGateSorts sorts g)
              (stepGateSorts_mem_lt hs (gatesOk_head hg)) gs (gatesOk_tail hg) outs
              (foldl_stepGateSorts_tail_lt ho))))

/-- Construct the shared dependent step context, source/target sorts, `Fin.ext` index transport,
and `toTypedCircuitFrom` unfolding equation once for all gate folds. -/
private def mkGateStepKind (ms sorts : List ℕ) (hs : ∀ s ∈ sorts, s < ms.length)
    (g : WordBMRGate) (gs : List WordBMRGate) (hg : gatesOk ms sorts (g :: gs) = true)
    (outs : List ℕ) (ho : ∀ r ∈ outs, r < ((g :: gs).foldl stepGateSorts sorts).length) :
    GateStepKind ms sorts hs g gs hg outs ho :=
  let hga := gatesOk_head hg
  let outIdx : Fin ms.length := ⟨gateOutSort sorts g, admissibleGate_gateOutSort_lt hs hga⟩
  if h0 : g.kind = 0 then
    let hadm := admissibleGate_kind0 h0 hga
    let j : Fin ms.length := ⟨g.targetSort, hadm.1⟩
    let heq : outIdx = j :=
      Fin.ext (by dsimp only [outIdx, j, gateOutSort]; simp [show g.kind ≠ 1 by omega])
    .add h0 hadm heq (by
      simp only [toTypedCircuitFrom, h0, ↓reduceDIte]
      have hΓ : toTypedSorts_stepGateSorts hs hga = rfl := Subsingleton.elim _ _
      have hΘ : toTypedOutSorts_tail hs hg ho = rfl := Subsingleton.elim _ _
      rw [hΓ, hΘ]; rfl)
  else if h1 : g.kind = 1 then
    let hadm := admissibleGate_kind1 h0 h1 hga
    let j : Fin ms.length := ⟨sorts.getD g.arg 0, hs _ (list_getD_mem sorts hadm.1 0)⟩
    let heq : outIdx = j := Fin.ext (by dsimp only [outIdx, j, gateOutSort]; simp [h1])
    .mul h0 h1 hadm heq (by
      simp only [toTypedCircuitFrom, h0, ↓reduceDIte]
      simp only [h1, ↓reduceDIte]
      have hΓ : toTypedSorts_stepGateSorts hs hga = rfl := Subsingleton.elim _ _
      have hΘ : toTypedOutSorts_tail hs hg ho = rfl := Subsingleton.elim _ _
      rw [hΓ, hΘ]; rfl)
  else
    let hadm := admissibleGate_kind2 h0 h1 hga
    let i' : Fin ms.length := ⟨g.targetSort, hadm.2.2.1⟩
    let heq : outIdx = i' := Fin.ext (by dsimp only [outIdx, i', gateOutSort]; simp [h1])
    .proj h0 h1 hadm heq (by
      simp only [toTypedCircuitFrom, h0, ↓reduceDIte]
      simp only [h1, ↓reduceDIte]
      have hΓ : toTypedSorts_stepGateSorts hs hga = rfl := Subsingleton.elim _ _
      have hΘ : toTypedOutSorts_tail hs hg ho = rfl := Subsingleton.elim _ _
      rw [hΓ, hΘ]; rfl)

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
  cases hkind : mkGateStepKind ms sorts hs g gs hg outs ho with
  | add h0 hadm heq hC =>
    let j : Fin ms.length := ⟨g.targetSort, hadm.1⟩
    let raw := ((toTypedArgs ms sorts hs j g.args hadm.2).map V.get).sum
    refine ⟨castResEnv (toTypedSorts_stepGateSorts hs (gatesOk_head hg)).symm
      (Env.cons (castResidue heq.symm raw) V), ?_, ?_⟩
    · exact (residueEnvToWord_castResEnv_cons _ heq.symm raw V).trans
        (congrArg (· :: _) (evalGateVal_add_eq V h0 hadm).symm)
    · rw [hC]
      exact (congrArg residueEnvToWord (eval_mkAddCircuit _ _ _ V)).trans
        (eval_castCircuit _ _ _ _)
  | mul h0 h1 hadm heq hC =>
    let j : Fin ms.length := ⟨sorts.getD g.arg 0, hs _ (list_getD_mem sorts hadm.1 0)⟩
    let raw : ZMod (sortModuli ms j) :=
      (g.coeff : ZMod (sortModuli ms j)) * V.get (toTypedRefRaw ms sorts hs g.arg hadm.1)
    refine ⟨castResEnv (toTypedSorts_stepGateSorts hs (gatesOk_head hg)).symm
      (Env.cons (castResidue heq.symm raw) V), ?_, ?_⟩
    · refine (residueEnvToWord_castResEnv_cons _ heq.symm raw V).trans ?_
      simp only [raw, ZMod.val_mul, ZMod.val_natCast, ← getD_residueEnvToWord V g.arg hadm.1,
        evalGateVal, h0, ↓reduceIte]
      simp only [h1, ↓reduceIte, sortModuli_eq, Nat.mod_mul_mod]
    · rw [hC]
      exact (congrArg residueEnvToWord (eval_mkMulCircuit _ _ _ _ V)).trans
        (eval_castCircuit _ _ _ _)
  | proj h0 h1 hadm heq hC =>
    let argVal := V.get (toTypedRefRaw ms sorts hs g.arg hadm.2.1)
    let raw := toTypedProj ms ⟨sorts.getD g.arg 0, _⟩ ⟨g.targetSort, hadm.2.2.1⟩
      g.projTable argVal
    refine ⟨castResEnv (toTypedSorts_stepGateSorts hs (gatesOk_head hg)).symm
      (Env.cons (castResidue heq.symm raw) V), ?_, ?_⟩
    · refine (residueEnvToWord_castResEnv_cons _ heq.symm raw V).trans ?_
      simp only [raw, argVal, toTypedProj, ZMod.val_natCast,
        ← getD_residueEnvToWord V g.arg hadm.2.1, evalGateVal, h0, ↓reduceIte]
      simp only [h1, ↓reduceIte, sortModuli_eq]
    · rw [hC]
      exact (congrArg residueEnvToWord (eval_mkProjCircuit _ _ _ _ V)).trans
        (eval_castCircuit _ _ _ _)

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

private theorem evalOutputsWord_eq {ms : List ℕ} (ch : BMRChallenge)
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

private theorem list_getElem_eq_getD_zero {l : List ℕ} {idx : ℕ} (h : idx < l.length) :
    l[idx] = l.getD idx 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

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

private theorem labelToWord_col_mod {ms ks : List ℕ} {s : ℕ} (hs : s < ms.length)
    (L : Label (sortModuli ms) (sortKeyLens ks) ⟨s, hs⟩) :
    (labelToWord ⟨s, hs⟩ L).getD (sortKeyLenAt ks s) 0 % sortModAt ms s = L.2.val := by
  have hlen : (List.ofFn fun r : Fin (sortKeyLens ks ⟨s, hs⟩) => (L.1 r).val).length =
      sortKeyLenAt ks s := by simp [sortKeyLens]
  dsimp only [labelToWord]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hlen.le, hlen, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]
  exact Nat.mod_eq_of_lt ((ZMod.val_lt _).trans_eq (sortModuli_eq ms ⟨s, hs⟩))

private theorem coloursWord_eq {ms ks : List ℕ} {sorts : List ℕ}
    {hs : ∀ s ∈ sorts, s < ms.length}
    (Z : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts hs)) :
    coloursWord ms ks sorts (labelEnvToWord Z) = residueEnvToWord (BMR16.colours Z) := by
  induction sorts with
  | nil => rfl
  | cons s ss ih =>
    apply List.ext_getElem (by simp [coloursWord, residueEnvToWord_length])
    intro idx hi₁ hi₂
    cases idx with
    | zero =>
      simp only [coloursWord, List.getElem_map, List.getElem_range]
      rw [list_getElem_eq_getD_zero hi₂, labelEnvToWord_toTypedSorts_cons Z,
        residueEnvToWord_colours_cons Z]
      simp only [List.getD_cons_zero]
      exact labelToWord_col_mod (hs s (by simp)) Z.1
    | succ k =>
      have hk : k < ss.length := by simp [coloursWord] at hi₁; omega
      have hih := congrArg (fun l : List ℕ => l[k]?)
        (ih (hs := fun t ht => hs t (by simp [ht])) Z.2)
      simp only [coloursWord, List.getElem?_map, List.getElem?_range hk, Option.map_some,
        List.getElem?_eq_getElem
          ((residueEnvToWord_length ss _ (BMR16.colours Z.2)).symm ▸ hk),
        Option.some.injEq] at hih
      simp only [coloursWord, List.getElem_map, List.getElem_range]
      rw [list_getElem_eq_getD_zero hi₂, labelEnvToWord_toTypedSorts_cons Z,
        residueEnvToWord_colours_cons Z]
      simp only [List.getD_cons_succ]
      rw [← list_getElem_eq_getD_zero (l := residueEnvToWord (BMR16.colours Z.2))
        ((residueEnvToWord_length ss _ (BMR16.colours Z.2)).symm ▸ hk)]
      exact hih

private theorem natCast_sub_mod_eq {m n : ℕ} [NeZero m] (hm : m = n) (a b : ZMod m) :
    (a.val + (n - b.val % n)) % n = (a - b).val := by
  subst hm
  have hv := congrArg ZMod.val (ZMod.natCast_add_sub_mod_eq_sub m a.val b.val)
  rw [Nat.add_sub_assoc (Nat.mod_lt _ (NeZero.pos m)).le,
    ZMod.val_natCast, Nat.mod_mod, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hv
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
    apply List.ext_getElem (by simp [decodeWord, residueEnvToWord_length])
    intro idx hi₁ hi₂
    cases idx with
    | zero =>
      simp only [decodeWord, List.getElem_map, List.getElem_range]
      rw [list_getElem_eq_getD_zero hi₂, labelEnvToWord_toTypedSorts_cons Y,
        residueEnvToWord_toTypedSorts_cons d, residueEnvToWord_decode_cons d Y]
      simp only [List.getD_cons_zero]
      rw [labelToWord_col_mod (hs s (by simp)) Y.1]
      exact natCast_sub_mod_eq (sortModuli_eq ms ⟨s, hs s (by simp)⟩) Y.1.2 d.1
    | succ k =>
      have hk : k < ss.length := by simp [decodeWord] at hi₁; omega
      have hih := congrArg (fun l : List ℕ => l[k]?)
        (ih (hs := fun t ht => hs t (by simp [ht])) Y.2 d.2)
      simp only [decodeWord, List.getElem?_map, List.getElem?_range hk, Option.map_some,
        List.getElem?_eq_getElem
          ((residueEnvToWord_length ss _ (BMR16.decode d.2 Y.2)).symm ▸ hk),
        Option.some.injEq] at hih
      simp only [decodeWord, List.getElem_map, List.getElem_range]
      rw [list_getElem_eq_getD_zero hi₂, labelEnvToWord_toTypedSorts_cons Y,
        residueEnvToWord_toTypedSorts_cons d, residueEnvToWord_decode_cons d Y]
      simp only [List.getD_cons_succ]
      rw [← list_getElem_eq_getD_zero (l := residueEnvToWord (BMR16.decode d.2 Y.2))
        ((residueEnvToWord_length ss _ (BMR16.decode d.2 Y.2)).symm ▸ hk)]
      exact hih

private theorem garbleProjRow_eq {hash : List Bool → List Bool → List Bool} {k : ℕ}
    {ms ks : List ℕ} {sorts : List ℕ} {hs : ∀ s ∈ sorts, s < ms.length}
    (E : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts hs))
    (δ : ∀ i : Fin ms.length, Fin (sortKeyLens ks i) → ZMod (sortModuli ms i))
    {idx : ℕ} {g : WordBMRGate} (h0 : g.kind ≠ 0) (h1 : g.kind ≠ 1)
    (hg : admissibleGate ms sorts g = true) :
    let hadm := admissibleGate_kind2 h0 h1 hg
    let i : Fin ms.length :=
      ⟨sorts.getD g.arg 0, hs _ (list_getD_mem sorts hadm.2.1 0)⟩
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
    let i : Fin ms.length :=
      ⟨sorts.getD g.arg 0, hs _ ((List.getD_eq_getElem sorts 0 hr).symm ▸ List.getElem_mem hr)⟩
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
    let i : Fin ms.length :=
      ⟨sorts.getD g.arg 0, hs _ (list_getD_mem sorts hadm.2.1 0)⟩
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
    simpa only [ZMod.natCast_zmod_val, sortModuli_eq, Nat.mod_eq_of_lt hlt_c] using
      (ZMod.natCast_mod _ (sortModuli ms i)).trans
        (ZMod.natCast_sub_mod_eq_neg (sortModuli ms i) (E.get a).2.val)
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

private theorem labelEnvToWord_castLabelEnv {ms ks : List ℕ} {Γ₁ Γ₂ : List (Fin ms.length)}
    (hΓ : Γ₁ = Γ₂) (E : Env (Label (sortModuli ms) (sortKeyLens ks)) Γ₁) :
    labelEnvToWord (castLabelEnv hΓ E) = labelEnvToWord E := by
  cases hΓ; rfl

private theorem labelToWord_castLabel {ms ks : List ℕ} {i j : Fin ms.length} (h : i = j)
    (W : Label (sortModuli ms) (sortKeyLens ks) i) :
    labelToWord j (castLabel h W) = labelToWord i W := by
  cases h; rfl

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

/-- Shared transport packing `garbleWith_castCircuit` and `castLabelEnv` once across all three
gate kinds in `foldl_garbleStep_step`. -/
private theorem garble_finish_step {hash : List Bool → List Bool → List Bool} {k : ℕ}
    {ms ks sorts : List ℕ} {hs : ∀ s ∈ sorts, s < ms.length}
    {g : WordBMRGate} {gs : List WordBMRGate} {hg : gatesOk ms sorts (g :: gs) = true}
    {outs : List ℕ} {ho : ∀ r ∈ outs, r < ((g :: gs).foldl stepGateSorts sorts).length}
    (E : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts hs))
    (δ : ∀ i : Fin ms.length, Fin (sortKeyLens ks i) → ZMod (sortModuli ms i))
    (idx : ℕ) (tblsRev : List (List (List ℕ)))
    {target : Fin ms.length}
    (heq : ⟨gateOutSort sorts g, admissibleGate_gateOutSort_lt hs (gatesOk_head hg)⟩ = target)
    (val : Label (sortModuli ms) (sortKeyLens ks) target)
    (hstep :
      garbleStep hash k ms ks (offsetsToWord ms ks δ)
        (idx, sorts, labelEnvToWord E, tblsRev) g =
      (idx + 1, stepGateSorts sorts g, labelToWord target val :: labelEnvToWord E,
        (garbleStep hash k ms ks (offsetsToWord ms ks δ)
          (idx, sorts, labelEnvToWord E, tblsRev) g).2.2.2))
    (htbls :
      tblsRev.reverse ++ tablesToWord (BMR16.garbleWith (hashAt hash k ms ks) (bmrTweak k) δ idx
        (toTypedCircuitFrom ms sorts hs (g :: gs) hg outs ho) E).1 =
      (garbleStep hash k ms ks (offsetsToWord ms ks δ)
        (idx, sorts, labelEnvToWord E, tblsRev) g).2.2.2.reverse ++ tablesToWord
        (BMR16.garbleWith (hashAt hash k ms ks) (bmrTweak k) δ (idx + 1)
          (castCircuit (toTypedSorts_stepGateSorts hs (gatesOk_head hg))
            (toTypedOutSorts_tail hs hg ho)
            (toTypedCircuitFrom ms (stepGateSorts sorts g)
              (stepGateSorts_mem_lt hs (gatesOk_head hg)) gs (gatesOk_tail hg) outs
              (foldl_stepGateSorts_tail_lt ho)))
          (Env.cons (castLabel heq.symm val) E)).1)
    (hlbls :
      labelEnvToWord (BMR16.garbleWith (hashAt hash k ms ks) (bmrTweak k) δ idx
        (toTypedCircuitFrom ms sorts hs (g :: gs) hg outs ho) E).2 =
      labelEnvToWord
        (BMR16.garbleWith (hashAt hash k ms ks) (bmrTweak k) δ (idx + 1)
          (castCircuit (toTypedSorts_stepGateSorts hs (gatesOk_head hg))
            (toTypedOutSorts_tail hs hg ho)
            (toTypedCircuitFrom ms (stepGateSorts sorts g)
              (stepGateSorts_mem_lt hs (gatesOk_head hg)) gs (gatesOk_tail hg) outs
              (foldl_stepGateSorts_tail_lt ho)))
          (Env.cons (castLabel heq.symm val) E)).2) :
    let st := garbleStep hash k ms ks (offsetsToWord ms ks δ)
      (idx, sorts, labelEnvToWord E, tblsRev) g
    let res := BMR16.garbleWith (hashAt hash k ms ks) (bmrTweak k) δ idx
      (toTypedCircuitFrom ms sorts hs (g :: gs) hg outs ho) E
    ∃ (E' : Env (Label (sortModuli ms) (sortKeyLens ks))
        (toTypedSorts ms (stepGateSorts sorts g) (stepGateSorts_mem_lt hs (gatesOk_head hg)))),
      let res' := BMR16.garbleWith (hashAt hash k ms ks) (bmrTweak k) δ (idx + 1)
        (toTypedCircuitFrom ms (stepGateSorts sorts g)
          (stepGateSorts_mem_lt hs (gatesOk_head hg)) gs (gatesOk_tail hg) outs
          (foldl_stepGateSorts_tail_lt ho)) E'
      st = (idx + 1, stepGateSorts sorts g, labelEnvToWord E', st.2.2.2) ∧
        tblsRev.reverse ++ tablesToWord res.1 = st.2.2.2.reverse ++ tablesToWord res'.1 ∧
        labelEnvToWord res.2 = labelEnvToWord res'.2 := by
  have hcast := garbleWith_castCircuit (hash := hash) (k := k)
    (toTypedSorts_stepGateSorts hs (gatesOk_head hg)) (toTypedOutSorts_tail hs hg ho)
    (toTypedCircuitFrom ms (stepGateSorts sorts g)
      (stepGateSorts_mem_lt hs (gatesOk_head hg)) gs (gatesOk_tail hg) outs
      (foldl_stepGateSorts_tail_lt ho))
    δ (idx + 1) (Env.cons (castLabel heq.symm val) E)
  refine ⟨castLabelEnv (toTypedSorts_stepGateSorts hs (gatesOk_head hg)).symm
    (Env.cons (castLabel heq.symm val) E), ?_, htbls.trans ?_, hlbls.trans hcast.2⟩
  · refine hstep.trans (congrArg (idx + 1, stepGateSorts sorts g, ·, _) ?_)
    exact ((labelEnvToWord_castLabelEnv _ (Env.cons (castLabel heq.symm val) E)).trans
      (congrArg (· :: labelEnvToWord E) (labelToWord_castLabel heq.symm val))).symm
  · exact congrArg (_ ++ ·) hcast.1

private theorem labelToWord_smul_natCast {ms ks : List ℕ} {sorts : List ℕ}
    {hs : ∀ s ∈ sorts, s < ms.length}
    (E : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts hs))
    {arg coeff : ℕ} (harg : arg < sorts.length)
    (hcoeff : coeff < sortModAt ms (sorts.getD arg 0)) :
    let j : Fin ms.length := ⟨sorts.getD arg 0, hs _ (list_getD_mem sorts harg 0)⟩
    smulModVec (sortModAt ms (sorts.getD arg 0)) (sortKeyLenAt ks (sorts.getD arg 0)) coeff
        ((labelEnvToWord E).getD arg []) =
      labelToWord j
        ((coeff : ZMod (sortModuli ms j)) • E.get (toTypedRefRaw ms sorts hs arg harg)) := by
  intro j
  rw [getD_labelEnvToWord E arg harg, labelToWord_smul, ZMod.val_natCast,
    sortModuli_eq, Nat.mod_eq_of_lt hcoeff]
  rfl

private theorem foldl_garbleStep_proj {hash : List Bool → List Bool → List Bool} {k : ℕ}
    {ms ks : List ℕ} {sorts : List ℕ} {hs : ∀ s ∈ sorts, s < ms.length}
    {g : WordBMRGate} {gs : List WordBMRGate} {hg : gatesOk ms sorts (g :: gs) = true}
    {outs : List ℕ} {ho : ∀ r ∈ outs, r < ((g :: gs).foldl stepGateSorts sorts).length}
    (E : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts hs))
    (δ : ∀ i : Fin ms.length, Fin (sortKeyLens ks i) → ZMod (sortModuli ms i))
    (idx : ℕ) (tblsRev : List (List (List ℕ)))
    (h0 : g.kind ≠ 0) (h1 : g.kind ≠ 1)
    (hadm : g.kind = 2 ∧ g.arg < sorts.length ∧ g.targetSort < ms.length ∧
      g.projTable.length = sortModAt ms (sorts.getD g.arg 0) ∧
      ∀ v ∈ g.projTable, v < sortModAt ms g.targetSort)
    (heq : ⟨gateOutSort sorts g, admissibleGate_gateOutSort_lt hs (gatesOk_head hg)⟩ =
      (⟨g.targetSort, hadm.2.2.1⟩ : Fin ms.length))
    (hC : toTypedCircuitFrom ms sorts hs (g :: gs) hg outs ho =
      mkProjCircuit heq (toTypedRefRaw ms sorts hs g.arg hadm.2.1)
        (toTypedProj ms ⟨sorts.getD g.arg 0, hs _ (list_getD_mem sorts hadm.2.1 0)⟩
          ⟨g.targetSort, hadm.2.2.1⟩ g.projTable)
        (castCircuit (toTypedSorts_stepGateSorts hs (gatesOk_head hg))
          (toTypedOutSorts_tail hs hg ho)
          (toTypedCircuitFrom ms (stepGateSorts sorts g)
            (stepGateSorts_mem_lt hs (gatesOk_head hg)) gs (gatesOk_tail hg) outs
            (foldl_stepGateSorts_tail_lt ho)))) :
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
  let midC := castCircuit (toTypedSorts_stepGateSorts hs (gatesOk_head hg))
    (toTypedOutSorts_tail hs hg ho)
    (toTypedCircuitFrom ms (stepGateSorts sorts g) (stepGateSorts_mem_lt hs (gatesOk_head hg)) gs
      (gatesOk_tail hg) outs (foldl_stepGateSorts_tail_lt ho))
  let j₀ : Fin ms.length := ⟨sorts.getD g.arg 0, hs _ (list_getD_mem sorts hadm.2.1 0)⟩
  let i₀ : Fin ms.length := ⟨g.targetSort, hadm.2.2.1⟩
  let G := BMR16.reduceRows (fun x => hashAt hash k ms ks (bmrTweak k idx) j₀
    (E.get (toTypedRefRaw ms sorts hs g.arg hadm.2.1) + x • offset δ j₀) i₀ +
    toTypedProj ms j₀ i₀ g.projTable x • offset δ i₀)
    (E.get (toTypedRefRaw ms sorts hs g.arg hadm.2.1)).2
  have hgr := garbleWith_mkProjCircuit (hash := hash) (k := k) heq
    (toTypedRefRaw ms sorts hs g.arg hadm.2.1) (toTypedProj ms j₀ i₀ g.projTable) midC δ idx E
  dsimp only [midC, j₀, i₀] at hgr
  obtain ⟨hsp1, hsp2⟩ := garbleStep_proj_eq (hash := hash) (k := k) (idx := idx)
    E δ h0 h1 (gatesOk_head hg)
  simp only [garbleStep, h0, h1, ↓reduceIte, List.headD_cons] at hsp1 hsp2
  refine garble_finish_step E δ idx tblsRev heq G.2 ?_ ?_ (by rw [hC]; exact hgr.2)
  · dsimp only [garbleStep]
    simp only [h0, h1, ↓reduceIte, hsp1]
    dsimp only [G, j₀, i₀]
  · dsimp only [garbleStep]
    simp only [h0, h1, ↓reduceIte]
    rw [hC]
    refine (congrArg (tblsRev.reverse ++ ·) hgr.1).trans ?_
    dsimp only [G, j₀, i₀]
    rw [hsp2, List.reverse_cons, List.append_assoc, List.singleton_append]; rfl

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
  let midC := castCircuit (toTypedSorts_stepGateSorts hs (gatesOk_head hg))
    (toTypedOutSorts_tail hs hg ho)
    (toTypedCircuitFrom ms (stepGateSorts sorts g) (stepGateSorts_mem_lt hs (gatesOk_head hg)) gs
      (gatesOk_tail hg) outs (foldl_stepGateSorts_tail_lt ho))
  cases mkGateStepKind ms sorts hs g gs hg outs ho with
  | add h0 hadm heq hC =>
    let j : Fin ms.length := ⟨g.targetSort, hadm.1⟩
    let val₀ := ((toTypedArgs ms sorts hs j g.args hadm.2).map E.get).sum
    have hgr := garbleWith_mkAddCircuit (hash := hash) (k := k) heq
      (toTypedArgs ms sorts hs j g.args hadm.2) midC δ idx E
    dsimp only [midC, j] at hgr
    refine garble_finish_step E δ idx tblsRev heq val₀ ?_ ?_ (by rw [hC]; exact hgr.2)
    · dsimp only [garbleStep]
      simp only [h0, ↓reduceIte]
      rw [foldl_garbleStep_add_eq E j g.args hadm.2]
    · dsimp only [garbleStep]
      simp only [h0, ↓reduceIte]
      refine congrArg (tblsRev.reverse ++ ·) ?_
      rw [hC]
      exact hgr.1
  | mul h0 h1 hadm heq hC =>
    let j : Fin ms.length := ⟨sorts.getD g.arg 0, hs _ (list_getD_mem sorts hadm.1 0)⟩
    let val₁ : Label (sortModuli ms) (sortKeyLens ks) j :=
      (g.coeff : ZMod (sortModuli ms j)) • E.get (toTypedRefRaw ms sorts hs g.arg hadm.1)
    have hgr := garbleWith_mkMulCircuit (hash := hash) (k := k) heq
      (g.coeff : ZMod (sortModuli ms j)) (toTypedRefRaw ms sorts hs g.arg hadm.1) midC δ idx E
    dsimp only [midC, j] at hgr
    refine garble_finish_step E δ idx tblsRev heq val₁ ?_ ?_ (by rw [hC]; exact hgr.2)
    · dsimp only [garbleStep]
      simp only [h1, ↓reduceIte, stepGateSorts, gateOutSort]
      exact congrArg (fun w => (idx + 1, sorts.getD g.arg 0 :: sorts, w :: labelEnvToWord E,
        tblsRev)) (labelToWord_smul_natCast E hadm.1 hadm.2)
    · dsimp only [garbleStep]
      simp only [h1, ↓reduceIte]
      refine congrArg (tblsRev.reverse ++ ·) ?_
      rw [hC]
      exact hgr.1
  | proj h0 h1 hadm heq hC =>
    exact foldl_garbleStep_proj E δ idx tblsRev h0 h1 hadm heq hC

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

private theorem garbleViewFromCoins_eq {hash : List Bool → List Bool → List Bool} {k : ℕ}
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

/-- Shared transport packing `evaluate_castTables`, `evaluate_castCircuit`, and `castLabelEnv` once
across all three gate kinds in `foldl_evalShapeStep_step`. -/
private theorem eval_finish_step {hash : List Bool → List Bool → List Bool} {k : ℕ}
    {ms ks sorts : List ℕ} {hs : ∀ s ∈ sorts, s < ms.length}
    {g : WordBMRGate} {gs : List WordBMRGate} {hg : gatesOk ms sorts (g :: gs) = true}
    {outs : List ℕ} {ho : ∀ r ∈ outs, r < ((g :: gs).foldl stepGateSorts sorts).length}
    {C' : MixedModulusCircuit (sortModuli ms) (Projection (sortModuli ms))
      (toTypedSorts ms sorts hs)
      (toTypedSorts ms (outs.map fun r => ((g :: gs).foldl stepGateSorts sorts).getD r 0)
        (outSorts_lt hs hg ho))}
    (R : Tables (sortKeyLens ks) (toTypedCircuitFrom ms sorts hs (g :: gs) hg outs ho))
    (A : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts hs))
    (idx : ℕ)
    (hC : toTypedCircuitFrom ms sorts hs (g :: gs) hg outs ho = C')
    {target : Fin ms.length}
    (heq : ⟨gateOutSort sorts g, admissibleGate_gateOutSort_lt hs (gatesOk_head hg)⟩ = target)
    (val : Label (sortModuli ms) (sortKeyLens ks) target)
    (R_mid : Tables (sortKeyLens ks)
      (castCircuit (toTypedSorts_stepGateSorts hs (gatesOk_head hg))
        (toTypedOutSorts_tail hs hg ho)
        (toTypedCircuitFrom ms (stepGateSorts sorts g)
          (stepGateSorts_mem_lt hs (gatesOk_head hg)) gs (gatesOk_tail hg) outs
          (foldl_stepGateSorts_tail_lt ho))))
    (hev : BMR16.evaluate (hashAt hash k ms ks) (bmrTweak k) idx C' (castTables hC R) A =
      BMR16.evaluate (hashAt hash k ms ks) (bmrTweak k) (idx + 1) _ R_mid
        (Env.cons (castLabel heq.symm val) A))
    (hstep : ∀ R' : Tables (sortKeyLens ks)
        (toTypedCircuitFrom ms (stepGateSorts sorts g)
          (stepGateSorts_mem_lt hs (gatesOk_head hg)) gs (gatesOk_tail hg) outs
          (foldl_stepGateSorts_tail_lt ho)),
      tablesToWord R' = tablesToWord R_mid →
      evalShapeStep hash k ms ks (idx, sorts, tablesToWord R, labelEnvToWord A) g.toShape =
        (idx + 1, stepGateSorts sorts g, tablesToWord R',
          labelToWord target val :: labelEnvToWord A)) :
    let nextC := toTypedCircuitFrom ms (stepGateSorts sorts g)
      (stepGateSorts_mem_lt hs (gatesOk_head hg)) gs (gatesOk_tail hg) outs
      (foldl_stepGateSorts_tail_lt ho)
    ∃ (R' : Tables (sortKeyLens ks) nextC)
      (A' : Env (Label (sortModuli ms) (sortKeyLens ks))
        (toTypedSorts ms (stepGateSorts sorts g) (stepGateSorts_mem_lt hs (gatesOk_head hg)))),
      evalShapeStep hash k ms ks (idx, sorts, tablesToWord R, labelEnvToWord A) g.toShape =
        (idx + 1, stepGateSorts sorts g, tablesToWord R', labelEnvToWord A') ∧
      labelEnvToWord (BMR16.evaluate (hashAt hash k ms ks) (bmrTweak k) idx
          (toTypedCircuitFrom ms sorts hs (g :: gs) hg outs ho) R A) =
        labelEnvToWord (BMR16.evaluate (hashAt hash k ms ks) (bmrTweak k) (idx + 1)
          nextC R' A') := by
  obtain ⟨R', hR', hce⟩ := evaluate_castCircuit (hash := hash) (k := k)
    (toTypedSorts_stepGateSorts hs (gatesOk_head hg)) (toTypedOutSorts_tail hs hg ho)
    _ (idx + 1) R_mid (Env.cons (castLabel heq.symm val) A)
  refine ⟨R', castLabelEnv (toTypedSorts_stepGateSorts hs (gatesOk_head hg)).symm
    (Env.cons (castLabel heq.symm val) A), ?_,
    (congrArg labelEnvToWord ((evaluate_castTables hC idx R A).symm.trans hev)).trans hce⟩
  refine (hstep R' hR').trans (congrArg (idx + 1, stepGateSorts sorts g, tablesToWord R', ·) ?_)
  exact ((labelEnvToWord_castLabelEnv _ (Env.cons (castLabel heq.symm val) A)).trans
    (congrArg (· :: labelEnvToWord A) (labelToWord_castLabel heq.symm val))).symm

private theorem foldl_evalShapeStep_proj {hash : List Bool → List Bool → List Bool} {k : ℕ}
    {ms ks : List ℕ} {sorts : List ℕ} {hs : ∀ s ∈ sorts, s < ms.length}
    {g : WordBMRGate} {gs : List WordBMRGate} {hg : gatesOk ms sorts (g :: gs) = true}
    {outs : List ℕ} {ho : ∀ r ∈ outs, r < ((g :: gs).foldl stepGateSorts sorts).length}
    (R : Tables (sortKeyLens ks) (toTypedCircuitFrom ms sorts hs (g :: gs) hg outs ho))
    (A : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts hs))
    (idx : ℕ) (h0 : g.kind ≠ 0) (h1 : g.kind ≠ 1)
    (hadm : g.kind = 2 ∧ g.arg < sorts.length ∧ g.targetSort < ms.length ∧
      g.projTable.length = sortModAt ms (sorts.getD g.arg 0) ∧
      ∀ v ∈ g.projTable, v < sortModAt ms g.targetSort)
    (heq : ⟨gateOutSort sorts g, admissibleGate_gateOutSort_lt hs (gatesOk_head hg)⟩ =
      (⟨g.targetSort, hadm.2.2.1⟩ : Fin ms.length))
    (hC : toTypedCircuitFrom ms sorts hs (g :: gs) hg outs ho =
      mkProjCircuit heq (toTypedRefRaw ms sorts hs g.arg hadm.2.1)
        (toTypedProj ms ⟨sorts.getD g.arg 0, hs _ (list_getD_mem sorts hadm.2.1 0)⟩
          ⟨g.targetSort, hadm.2.2.1⟩ g.projTable)
        (castCircuit (toTypedSorts_stepGateSorts hs (gatesOk_head hg))
          (toTypedOutSorts_tail hs hg ho)
          (toTypedCircuitFrom ms (stepGateSorts sorts g)
            (stepGateSorts_mem_lt hs (gatesOk_head hg)) gs (gatesOk_tail hg) outs
            (foldl_stepGateSorts_tail_lt ho)))) :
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
  let j₀ : Fin ms.length := ⟨sorts.getD g.arg 0, hs _ (list_getD_mem sorts hadm.2.1 0)⟩
  let i₀ : Fin ms.length := ⟨g.targetSort, hadm.2.2.1⟩
  let R₂ := castTables hC R
  let val₂ : Label (sortModuli ms) (sortKeyLens ks) i₀ :=
    BMR16.row (unpackProjTables heq R₂).1
      (A.get (toTypedRefRaw ms sorts hs g.arg hadm.2.1)).2 -
      hashAt hash k ms ks (bmrTweak k idx) j₀
        (A.get (toTypedRefRaw ms sorts hs g.arg hadm.2.1)) i₀
  have hev := evaluate_mkProjCircuit (hash := hash) (k := k) heq
    (toTypedRefRaw ms sorts hs g.arg hadm.2.1) (toTypedProj ms j₀ i₀ g.projTable) _ idx R₂ A
  refine eval_finish_step R A idx hC heq val₂ (unpackProjTables heq R₂).2 hev.2 fun R' hR' => ?_
  have hW := getD_labelEnvToWord A g.arg hadm.2.1
  have hc : ((labelEnvToWord A).getD g.arg []).getD (sortKeyLenAt ks j₀.val) 0 =
      (A.get (toTypedRefRaw ms sorts hs g.arg hadm.2.1)).2.val := by
    rw [hW, labelToWord, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by dsimp only [j₀]; simp [sortKeyLens])]
    dsimp only [j₀]; simp [sortKeyLens]
  have hh := labelToWord_hashAt (hash := hash) (k := k) (bmrTweak k idx) j₀ i₀
    (A.get (toTypedRefRaw ms sorts hs g.arg hadm.2.1))
  dsimp only [j₀, i₀] at hh
  have hsmod : ∀ x y,
      subModVec (sortModAt ms g.targetSort) (sortKeyLenAt ks g.targetSort) x y =
        subModVec (sortModuli ms i₀) (sortKeyLens ks i₀) x y :=
    fun x y => congrArg₂ (fun m l => subModVec m l x y) (sortModuli_eq ms i₀).symm rfl
  have htbl := (tablesToWord_castTables hC R).symm.trans
    (hev.1.trans (congrArg (_ :: ·) hR'.symm))
  rw [htbl]
  dsimp only [evalShapeStep, WordBMRGate.toShape]
  simp only [h0, h1, ↓reduceIte, List.headD_cons, List.tail_cons]
  rw [hc, hW, rowWord_eq _ _ (unpackProjTables heq R₂).1, ← list_ofFn_bmrTweak k idx, ← hh]
  have hlbl : subModVec (sortModAt ms g.targetSort) (sortKeyLenAt ks g.targetSort)
      (labelToWord i₀ (BMR16.row (unpackProjTables heq R₂).1
        (A.get (toTypedRefRaw ms sorts hs g.arg hadm.2.1)).2))
      (labelToWord i₀ (hashAt hash k ms ks (bmrTweak k idx) j₀
        (A.get (toTypedRefRaw ms sorts hs g.arg hadm.2.1)) i₀)) =
      labelToWord ⟨g.targetSort, hadm.2.2.1⟩
        (BMR16.row (unpackProjTables heq R₂).1
          (A.get (toTypedRefRaw ms sorts hs g.arg hadm.2.1)).2 -
          hashAt hash k ms ks (bmrTweak k idx) j₀
            (A.get (toTypedRefRaw ms sorts hs g.arg hadm.2.1)) i₀) := by
    rw [labelToWord_sub i₀, hsmod]
  exact congrArg (fun x => (idx + 1, stepGateSorts sorts g, tablesToWord R',
    x :: labelEnvToWord A)) hlbl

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
  cases mkGateStepKind ms sorts hs g gs hg outs ho with
  | add h0 hadm heq hC =>
    let j : Fin ms.length := ⟨g.targetSort, hadm.1⟩
    let R₀ := castTables hC R
    let val₀ := ((toTypedArgs ms sorts hs j g.args hadm.2).map A.get).sum
    have hev := evaluate_mkAddCircuit (hash := hash) (k := k) heq
      (toTypedArgs ms sorts hs j g.args hadm.2) _ idx R₀ A
    refine eval_finish_step R A idx hC heq val₀ (unpackAddTables heq R₀) hev.2 fun R' hR' => ?_
    have h01 : (0 = 1) = False := by decide
    have hadd := foldl_garbleStep_add_eq A j g.args hadm.2
    have htbl : tablesToWord R = tablesToWord R' :=
      (tablesToWord_castTables hC R).symm.trans (hev.1.trans hR'.symm)
    dsimp only [evalShapeStep, WordBMRGate.toShape]
    simp only [h0, ↓reduceIte, h01, stepShapeSorts, shapeGateOutSort, stepGateSorts, gateOutSort]
    rw [hadd, htbl]
    dsimp only [j, val₀]
    rfl
  | mul h0 h1 hadm heq hC =>
    let j : Fin ms.length := ⟨sorts.getD g.arg 0, hs _ (list_getD_mem sorts hadm.1 0)⟩
    let R₁ := castTables hC R
    let val₁ : Label (sortModuli ms) (sortKeyLens ks) j :=
      (g.coeff : ZMod (sortModuli ms j)) • A.get (toTypedRefRaw ms sorts hs g.arg hadm.1)
    have hev := evaluate_mkMulCircuit (hash := hash) (k := k) heq
      (g.coeff : ZMod (sortModuli ms j)) (toTypedRefRaw ms sorts hs g.arg hadm.1) _ idx R₁ A
    refine eval_finish_step R A idx hC heq val₁ (unpackMulTables heq R₁) hev.2 fun R' hR' => ?_
    have htbl : tablesToWord R = tablesToWord R' :=
      (tablesToWord_castTables hC R).symm.trans (hev.1.trans hR'.symm)
    dsimp only [evalShapeStep, WordBMRGate.toShape]
    simp only [h1, ↓reduceIte, stepShapeSorts, shapeGateOutSort, stepGateSorts, gateOutSort]
    rw [htbl]
    exact congrArg (fun w => (idx + 1, sorts.getD g.arg 0 :: sorts, tablesToWord R',
      w :: labelEnvToWord A)) (labelToWord_smul_natCast A hadm.1 hadm.2)
  | proj h0 h1 hadm heq hC =>
    exact foldl_evalShapeStep_proj R A idx h0 h1 hadm heq hC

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

private theorem exists_offsetsToWord {ms ks : List ℕ} {δs : List (List ℕ)}
    (hδs : δs.length = ms.length ∧ ∀ i < ms.length,
      (δs.getD i []).length = sortKeyLenAt ks i ∧ ∀ v ∈ δs.getD i [], v < sortModAt ms i) :
    ∃ δ : ∀ i : Fin ms.length, Fin (sortKeyLens ks i) → ZMod (sortModuli ms i),
      offsetsToWord ms ks δ = δs := by
  refine ⟨fun i r => ((δs.getD i.val []).getD r.val 0 : ZMod (sortModuli ms i)), ?_⟩
  apply List.ext_getElem (by rw [offsetsToWord, List.length_map, List.length_range, hδs.1])
  intro i hi₁ hi₂
  have hi : i < ms.length := by
    simpa only [offsetsToWord, List.length_map, List.length_range] using hi₁
  obtain ⟨hlen_i, hlt_i⟩ := hδs.2 i hi
  have hget_i : δs.getD i [] = δs[i] := List.getD_eq_getElem δs [] hi₂
  simp only [offsetsToWord, List.getElem_map, List.getElem_range]
  apply List.ext_getElem (by rw [List.length_map, List.length_range, ← hget_i, hlen_i])
  intro r hr₁ hr₂
  have hr : r < sortKeyLenAt ks i := by
    simpa only [List.length_map, List.length_range] using hr₁
  simp only [List.getElem_map, List.getElem_range, hr, hi, and_self, ↓reduceDIte]
  have hv_mem : δs[i][r] ∈ δs.getD i [] := by rw [hget_i]; exact List.getElem_mem hr₂
  rw [ZMod.val_natCast]
  refine (congrArg (· % _) (by rw [hget_i, List.getD_eq_getElem _ _ hr₂])).trans ?_
  rw [sortModuli_eq]
  exact Nat.mod_eq_of_lt (by simpa only [List.getElem_range] using hlt_i _ hv_mem)

private theorem exists_labelEnvToWord {ms ks : List ℕ} :
    ∀ (sorts : List ℕ) (hs : ∀ s ∈ sorts, s < ms.length) (E : List (List ℕ)),
      E.length = sorts.length →
      (∀ idx < sorts.length,
        let s := sorts.getD idx 0
        (E.getD idx []).length = sortKeyLenAt ks s + 1 ∧
          ∀ v ∈ E.getD idx [], v < sortModAt ms s) →
      ∃ E₀ : Env (Label (sortModuli ms) (sortKeyLens ks)) (toTypedSorts ms sorts hs),
        labelEnvToWord E₀ = E
  | [], _, [], _, _ => ⟨(), rfl⟩
  | [], _, _ :: _, hlen, _ => by simp at hlen
  | _ :: _, _, [], hlen, _ => by simp at hlen
  | s :: ss, hs, w :: ws, hlen, hE => by
    have hw := hE 0 (by simp)
    simp only [List.getD_cons_zero] at hw
    have hws : ∀ idx < ss.length,
        let s' := ss.getD idx 0
        (ws.getD idx []).length = sortKeyLenAt ks s' + 1 ∧
          ∀ v ∈ ws.getD idx [], v < sortModAt ms s' := by
      intro idx hidx
      simpa [List.getD_cons_succ] using hE (idx + 1) (Nat.succ_lt_succ hidx)
    obtain ⟨E_tail, htail⟩ := exists_labelEnvToWord ss (fun t ht => hs t (by simp [ht])) ws
      (Nat.succ_inj.mp (by simpa only [List.length_cons] using hlen)) hws
    let i : Fin ms.length := ⟨s, hs s (by simp)⟩
    refine ⟨(wordToLabel ms ks i w, E_tail), ?_⟩
    change labelToWord i (wordToLabel ms ks i w) :: labelEnvToWord E_tail = w :: ws
    rw [labelToWord_wordToLabel i w hw.1 (fun v hv =>
      (hw.2 v hv).trans_eq (sortModuli_eq ms i).symm), htail]

/-- **Word-level correctness (deterministic coins)**: evaluating `garbleViewFromCoins` with
`evalGarbledWord` recovers `evalOutputsWord` on every admissible challenge and coin pair of
matching lengths and residue bounds. -/
theorem evalGarbledWord_garbleViewFromCoins {hash : List Bool → List Bool → List Bool} {k : ℕ}
    {ms ks : List ℕ} {ch : BMRChallenge} (hadm : admissibleBMR k ms ch = true)
    {δs E : List (List ℕ)}
    (hδs : δs.length = ms.length ∧ ∀ i < ms.length,
      (δs.getD i []).length = sortKeyLenAt ks i ∧ ∀ v ∈ δs.getD i [], v < sortModAt ms i)
    (hE : E.length = ch.circuit.inputSorts.length ∧ ∀ idx < ch.circuit.inputSorts.length,
      let s := ch.circuit.inputSorts.getD idx 0
      (E.getD idx []).length = sortKeyLenAt ks s + 1 ∧ ∀ v ∈ E.getD idx [], v < sortModAt ms s) :
    evalGarbledWord hash k ms ks ch.circuit.shape (garbleViewFromCoins hash k ms ks ch δs E) =
      evalOutputsWord ms ch := by
  have parts := admissibleBMR_parts hadm
  have hs := ((admissibleGates_spec ms ch.circuit.inputSorts ch.circuit.gates).mp parts.1).1
  have hg := ((admissibleGates_spec ms ch.circuit.inputSorts ch.circuit.gates).mp parts.1).2
  obtain ⟨δ, rfl⟩ := exists_offsetsToWord hδs
  obtain ⟨E₀, rfl⟩ := exists_labelEnvToWord ch.circuit.inputSorts hs E hE.1 hE.2
  let C := toTypedCircuitFrom ms ch.circuit.inputSorts hs ch.circuit.gates hg
    ch.circuit.outputs parts.2.2.1
  let x := wordToResidueEnv ms ch.circuit.inputSorts hs ch.input
  let G := BMR16.Garbled.ofKeys (hashAt hash k ms ks) (bmrTweak k) δ C E₀
  rw [garbleViewFromCoins_eq ch parts.1 parts.2.2.2 parts.2.2.1 δ E₀]
  have hfold := foldl_evalShapeStep_eq (hash := hash) (k := k) ch.circuit.gates
    ch.circuit.inputSorts hs hg ch.circuit.outputs parts.2.2.1 G.tables (G.encode x) 0
  dsimp only [evalGarbledWord, evalShapeState, WordBMRCircuit.shape, viewToWord,
    BMR16.Garbled.view]
  rw [hfold.1, hfold.2, decodeWord_eq (hs := outSorts_lt hs hg parts.2.2.1)]
  change residueEnvToWord (G.run (hashAt hash k ms ks) (bmrTweak k) x) = evalOutputsWord ms ch
  rw [BMR16.Garbled.run_ofKeys, evalOutputsWord_eq ch parts.1 parts.2.2.2 parts.2.2.1]

end TypedBridge

/-! ### Support-based correctness for randomized word garbling -/

section SupportCorrectness

private theorem mem_support_eval_sampleRes {k m x : ℕ} (hm : 0 < m)
    (hx : x ∈ (ProbComp.eval (sampleRes k m)).support) : x < m := by
  rw [sampleRes, ProbComp.eval_map, PMF.mem_support_map_iff] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hy' := ProbComp.lt_of_mem_support_sampleModNat hm hy
  simpa only [min_eq_left hy'.le] using hy'

private theorem mem_support_sampleOffsets {k : ℕ} {ms ks : List ℕ} {δs : List (List ℕ)}
    (hδs : δs ∈ (ProbComp.eval (sampleOffsets k ms ks)).support) :
    δs.length = ms.length ∧ ∀ i < ms.length,
      (δs.getD i []).length = sortKeyLenAt ks i ∧ ∀ v ∈ δs.getD i [], v < sortModAt ms i := by
  rw [sampleOffsets, ProbComp.mem_support_mapM_iff] at hδs
  refine ⟨by simpa using hδs.length_eq.symm, fun i hi => ?_⟩
  have hi_range : i < (List.range ms.length).length := by simp [hi]
  have hi_δs : i < δs.length := hδs.length_eq ▸ hi_range
  have hrel := (List.forall₂_iff_get.mp hδs).2 i hi_range hi_δs
  simp only [List.get_eq_getElem, List.getElem_range] at hrel
  obtain ⟨hlen, hmem⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp hrel
  rw [List.getD_eq_getElem δs [] hi_δs]
  exact ⟨hlen, fun v hv => mem_support_eval_sampleRes (sortModAt_pos ms i) (hmem v hv)⟩

private theorem mem_support_sampleInputLabels {k : ℕ} {ms ks sorts : List ℕ} {E : List (List ℕ)}
    (hE : E ∈ (ProbComp.eval (sampleInputLabels k ms ks sorts)).support) :
    E.length = sorts.length ∧ ∀ idx < sorts.length,
      let s := sorts.getD idx 0
      (E.getD idx []).length = sortKeyLenAt ks s + 1 ∧ ∀ v ∈ E.getD idx [], v < sortModAt ms s := by
  rw [sampleInputLabels, ProbComp.mem_support_mapM_iff] at hE
  refine ⟨hE.length_eq.symm, fun idx hidx => ?_⟩
  have hEidx_lt : idx < E.length := hE.length_eq ▸ hidx
  have hrel := (List.forall₂_iff_get.mp hE).2 idx hidx hEidx_lt
  dsimp only [sampleLabelWord] at hrel
  simp only [List.get_eq_getElem] at hrel
  supp_cases hrel
  rename_i key hkey col hcol hEidx
  obtain ⟨hk_len, hk_mem⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp hkey
  rw [List.getD_eq_getElem E [] hEidx_lt, List.getD_eq_getElem sorts 0 hidx, hEidx]
  refine ⟨by simp [hk_len], fun v hv => ?_⟩
  rcases List.mem_append.mp hv with hv | hv
  · exact mem_support_eval_sampleRes (sortModAt_pos ms sorts[idx]) (hk_mem v hv)
  · rw [List.mem_singleton.mp hv]
    exact mem_support_eval_sampleRes (sortModAt_pos ms sorts[idx]) hcol

/-- **Word-level correctness (randomized garbling)**: every garbled view in the support of
`garbleWord` on an admissible challenge evaluates to `evalOutputsWord`. -/
theorem evalGarbledWord_of_mem_support_garbleWord
    {hash : List Bool → List Bool → List Bool} {k : ℕ} {ms ks : List ℕ} {ch : BMRChallenge}
    (hadm : admissibleBMR k ms ch = true) {v : BMRView}
    (hv : v ∈ (ProbComp.eval (garbleWord hash k ms ks ch)).support) :
    evalGarbledWord hash k ms ks ch.circuit.shape v = evalOutputsWord ms ch := by
  dsimp only [garbleWord] at hv
  supp_cases hv
  rename_i δs hδs E hE
  exact evalGarbledWord_garbleViewFromCoins hadm
    (mem_support_sampleOffsets hδs) (mem_support_sampleInputLabels hE)

end SupportCorrectness

end Cslib.Crypto.Garbling.BMR16
