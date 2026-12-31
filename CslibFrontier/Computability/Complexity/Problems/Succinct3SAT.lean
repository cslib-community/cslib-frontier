/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Decoding
public import CslibFrontier.Computability.Circuit.Boolean.SuccinctVerifier
public import CslibFrontier.Computability.Complexity.Classes.MIP.SuccinctDecoder
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
public import CslibFrontier.Foundations.Data.BitString.BinaryOrder
public import Mathlib.Computability.Language
import CslibFrontier.Computability.Circuit.Boolean.CodeComposition
import CslibFrontier.Computability.Circuit.Boolean.CodeSubstitution
import CslibFrontier.Computability.Circuit.Boolean.Encoding.Certificate
import CslibFrontier.Computability.Circuit.Encoding.Check
import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Foundations.Data.BitString.Prefix
import CslibFrontier.Foundations.Data.Nat.Bitwise.Carry
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# A single-output truth-table language for succinct 3-SAT

Williams defines succinct 3-SAT by evaluating a single-output AND/OR/NOT circuit on all inputs
in lexicographic order and reading the output word as a 3-CNF. The serialization here is a
choice, not a layout specified by Williams. A circuit on `d + d` inputs, `d ≥ 5`, has one record
per `d`-bit clause address. The record's first `3 * (d + 1)` bits describe three literals; each
has a little-endian `d`-bit variable label followed by the value the variable must take (`true`
for a positive literal). The remaining bits of each record are ignored, even when nonzero.
The circuit code has unary input arity and at most the cube of that arity many gates.

## Main definitions

* `TruthTable3SATCode` and `decTruthTable3SATWord`: the raw circuit description and its strict
  word decoder.
* `TruthTable3SAT.lexTruthTable` and `TruthTable3SAT.parseTable`: lexicographic evaluation and the
  padded explicit formula parser.
* `TruthTable3SAT.toDecoder`: the typed clause decoder obtained by specializing the field inputs.
* `truthTableSuccinct3SAT`: the binary language; malformed words and circuits are nonmembers.
* `TruthTable3SAT.toSuccinctDecoder` and `TruthTable3SAT.fromSuccinctDecoder`: total translations
  between truth-table words and the raw clause decoders used by `MIP.Succinct3SAT`.

## Main results

* `TruthTable3SAT.parseTable_lexTruthTable`: parsing a circuit's table agrees with expanding
  its typed clause decoder.
* `TruthTable3SAT.toDecoderCode_code`: a raw-code construction implements that specialization.
* `TruthTable3SAT.computableInPolyTime_toDecoderCode`: the specialization takes polynomial time.
* `TruthTable3SAT.mem_fromDecoderCode_iff`: compiling a typed clause decoder in the reverse
  direction preserves satisfiability.
* `TruthTable3SAT.computableInPolyTime_fromDecoderCode`: the compiler takes polynomial time.
* `mem_truthTableSuccinct3SAT_iff`: the corresponding characterization on raw words.
* `TruthTable3SAT.polyTimeReducible_toSuccinctDecoder` and
  `TruthTable3SAT.polyTimeReducible_fromSuccinctDecoder`: polynomial-time many-one reductions
  in both directions for the positive-label-width decoder language.

## References

* R. Williams, [*A Casual Tour Around a Circuit Complexity Bound*][Williams2011CasualTour],
  4 November 2011, §2, pp. 4–5. This module addresses representation, not the input bound in
  Theorem 2.2.
-/

public section

namespace Cslib.Complexity

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL Turing.MultiTapeTM

/-- A raw circuit description. Gate arguments and output wires are numbered in binary. -/
structure TruthTable3SATCode where
  /-- The total number of circuit inputs, encoded in unary. -/
  inputBits : ℕ
  /-- The gates in program order and the list of designated output wires. -/
  code : List (Op × List ℕ) × List ℕ

/-- The framed unary input count followed by the framed raw Boolean circuit code. -/
dec_structure encTruthTable3SATCode decTruthTable3SATCode : TruthTable3SATCode where
  inputBits : Decoder.unary, code : Boolean.decCode

/-- Reject words outside the image of the raw circuit encoding, including noncanonical framing. -/
@[expose] def decTruthTable3SATWord : PartialDecoder encTruthTable3SATCode :=
  PartialDecoder.ofDecoder decTruthTable3SATCode

namespace TruthTable3SATCode

/-- The width of each half of a circuit input. Odd input counts are rejected by `parseCircuit`. -/
@[expose] def width (x : TruthTable3SATCode) : ℕ := x.inputBits / 2

private theorem computableInPolyTime_width :
    ComputableInPolyTime width encTruthTable3SATCode encUnary := by
  unfold width
  polytime

private def isAndOrNot : Op → Bool
  | .const _ => false
  | .not | .and | .or => true

/-- Check the chosen arity and gate bound, disallow constants, and require a gate output. -/
def formatCheck (x : TruthTable3SATCode) : Bool :=
  decide (x.inputBits = x.width + x.width) &&
    decide (5 ≤ x.width) &&
    decide (x.code.1.length ≤ x.inputBits * x.inputBits * x.inputBits) &&
    x.code.1.all (fun gate => isAndOrNot gate.1) &&
    x.code.2.all (fun wire => decide (x.inputBits ≤ wire))

/-- Parse a circuit in the chosen format. The circuit parser also checks gate arities, backward
references, the single output count, and its wire bound. -/
@[expose] def parseCircuit (x : TruthTable3SATCode) :
    Option (Circuit signature (x.width + x.width) 1) :=
  if x.formatCheck = true then Circuit.ofCode (x.width + x.width) 1 x.code else none

/-- A circuit parses exactly when its format checks and its code is the supplied raw code. -/
theorem parseCircuit_eq_some_iff {x : TruthTable3SATCode}
    {C : Circuit signature (x.width + x.width) 1} :
    x.parseCircuit = some C ↔ x.formatCheck = true ∧ C.code = x.code := by
  by_cases h : x.formatCheck = true
  · simp only [parseCircuit, h, ↓reduceIte, true_and]
    exact ⟨Circuit.code_of_ofCode_eq_some, fun hc => by rw [← hc, Circuit.ofCode_code]⟩
  · simp [parseCircuit, h]

/-- A parsed circuit has enough input bits to address every literal field. -/
theorem five_le_width_of_parseCircuit {x : TruthTable3SATCode}
    {C : Circuit signature (x.width + x.width) 1} (h : x.parseCircuit = some C) :
    5 ≤ x.width := by
  have hg := (parseCircuit_eq_some_iff.mp h).1
  simp only [formatCheck, Bool.and_eq_true, decide_eq_true_eq] at hg
  tauto

open ComputableInPolyTime in
/-- Testing whether a raw description parses takes polynomial time in its serialized length. -/
theorem computableInPolyTime_parseCircuit_isSome :
    ComputableInPolyTime (fun x : TruthTable3SATCode => x.parseCircuit.isSome)
      encTruthTable3SATCode encBool := by
  have hw := computableInPolyTime_width
  have hn : ComputableInPolyTime (fun x : TruthTable3SATCode => x.width + x.width)
      encTruthTable3SATCode encUnary := unary_add' hw hw
  have hc : ComputableInPolyTime (fun x : TruthTable3SATCode => x.code)
      encTruthTable3SATCode encCode := by polytime
  have hb : ComputableInPolyTime isAndOrNot encOp encBool := of_finite _
  have hf : ComputableInPolyTime formatCheck encTruthTable3SATCode encBool := by
    polytime [formatCheck]
  have hvalid := Cslib.Circuits.computableInPolyTime_isSome_ofCode (σ := signature) (eOp := encOp)
    (of_finite signature.Arity) hn (const (encOut := encUnary) 1) hc
  exact (hf.bool_and' hvalid).of_enc_eq fun x => by
    cases h : x.formatCheck <;> simp [parseCircuit, h]

end TruthTable3SATCode

namespace TruthTable3SAT

open SuccinctVerifier (addressWire signWire)

private theorem fieldCount_le {d : ℕ} (hd : 5 ≤ d) : 3 * (d + 1) ≤ 2 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    omega

private def blockInput {d : ℕ} (c f : Fin (2 ^ d)) : BitString (d + d) :=
  Fin.append (BitString.highBits d c.val) (BitString.highBits d f.val)

/-- The output bits in lexicographic input order. The most significant `d` bits vary by record;
the least significant `d` bits vary within each record. -/
def lexTruthTable {d : ℕ} (C : Circuit signature (d + d) 1) : List Bool :=
  List.ofFn fun index : Fin (2 ^ d * 2 ^ d) =>
    let p := finProdFinEquiv.symm index
    C.eval interpretation (blockInput p.1 p.2) 0

/-- Every row of the lexicographic truth table is present. -/
@[simp] theorem length_lexTruthTable {d : ℕ} (C : Circuit signature (d + d) 1) :
    (lexTruthTable C).length = 2 ^ d * 2 ^ d := List.length_ofFn

/-- At the flattened index `c * 2^d + f`, evaluate on the two big-endian addresses. -/
theorem getElem_lexTruthTable {d : ℕ} (C : Circuit signature (d + d) 1)
    (c f : Fin (2 ^ d)) :
    (lexTruthTable C)[(finProdFinEquiv (c, f)).val]'(by
      rw [length_lexTruthTable]
      exact (finProdFinEquiv (c, f)).isLt) =
    C.eval interpretation (Fin.append (BitString.highBits d c.val)
      (BitString.highBits d f.val)) 0 := by
  simp only [lexTruthTable, List.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply, blockInput]

private def readField {d : ℕ} (table : List Bool) (hlen : table.length = 2 ^ d * 2 ^ d)
    (hfit : 3 * (d + 1) ≤ 2 ^ d) (c : BitString d) (f : Fin (3 * (d + 1))) : Bool :=
  let k := finProdFinEquiv (BitString.equivFin d c, Fin.castLE hfit f)
  table[k.val]'(by rw [hlen]; exact k.isLt)

/-- Parse `2^d` records of `2^d` bits each. Unused field positions do not affect parsing, and
every retained bit pattern is a legal variable label or sign. -/
def parseTable (d : ℕ) (table : List Bool) : Option (CNF (BitString d)) :=
  if h : 5 ≤ d ∧ table.length = 2 ^ d * 2 ^ d then
    some ((BitString.enum d).map fun c => List.ofFn fun j : Fin 3 =>
      let field := readField table h.2 (fieldCount_le h.1) c
      (fun i => field (addressWire d j i), field (signWire d j)))
  else none

/-- Short widths and words of the wrong length are the only explicit table syntax errors. -/
theorem parseTable_eq_none_iff (d : ℕ) (table : List Bool) :
    parseTable d table = none ↔ ¬ (5 ≤ d ∧ table.length = 2 ^ d * 2 ^ d) := by
  by_cases h : 5 ≤ d ∧ table.length = 2 ^ d * 2 ^ d <;> simp [parseTable, h]

private def fieldInputs {d : ℕ} (f : Fin (3 * (d + 1))) :
    Fin (d + d) → Fin d ⊕ Bool :=
  Fin.append (fun i => .inl i.rev) (fun i => .inr (f.val.testBit i.rev))

private theorem toNat_outputs_fieldInputs {d : ℕ} (f : Fin (3 * (d + 1))) (i : Fin (d + d)) :
    ((substituteCircuit (fieldInputs f)).outputs i).toNat =
      if i.val < d then d - (i.val + 1)
      else d + if f.val.testBit (d - (i.val - d + 1)) then 1 else 0 := by
  rw [toNat_outputs_substituteCircuit]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [fieldInputs, Fin.append_left, Fin.val_castAdd, Fin.val_rev, j.isLt]
  · simp [fieldInputs, -Fin.natAdd_eq_addNat, Fin.val_rev,
      Nat.not_lt.mpr (Nat.le_add_right d j.val)]

open ComputableInPolyTime in
private theorem computableInPolyTime_fieldInputs_code {α : Type} {enc : α ↪ List Bool}
    {d : α → ℕ} {f : (x : α) → Fin (3 * (d x + 1))}
    (hd : ComputableInPolyTime d enc encUnary)
    (hf : ComputableInPolyTime (fun x => (f x).val) enc encNat) :
    ComputableInPolyTime (fun x => (substituteCircuit (fieldInputs (f x))).code) enc encCode := by
  refine computableInPolyTime_substituteCircuit (unary_add' hd hd) ?_
  simp only [toNat_outputs_fieldInputs]
  let e := Circuit.encWithFinUnary enc (fun x => d x + d x)
  have hp := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := e))
  have hi := Circuit.computableInPolyTime_withFinUnary_val_binary (id' (encIn := e))
  have hdb := unary_to_binary.comp (hd.comp hp)
  have ht := binary_testBit_binary (hf.comp hp)
    (binary_sub' hdb (binary_add' (binary_sub' hi hdb) (const 1)))
  exact ite_decide (binary_lt' hi hdb) (binary_sub' hdb (binary_add' hi (const 1)))
    (binary_add' hdb (ht.ite' (const 1) (const 0)))

/-- View a single-output circuit as a clause decoder: keep the clause address live and specialize
the field address separately for each decoder output. The live clause input is little-endian. -/
def toDecoder {d : ℕ} (C : Circuit signature (d + d) 1) :
    Circuit signature d (3 * (d + 1)) :=
  Circuit.pi fun f => C.comp (substituteCircuit (fieldInputs f))

/-- Each specialized output looks up the corresponding field of the addressed clause, when
all field indices fit in the allotted bits. -/
theorem eval_toDecoder {d : ℕ} (C : Circuit signature (d + d) 1) (hfit : 3 * (d + 1) ≤ 2 ^ d)
    (c : BitString d) (f : Fin (3 * (d + 1))) :
    (toDecoder C).eval interpretation c f =
      C.eval interpretation (Fin.append (c ∘ Fin.rev) (BitString.highBits d f.val)) 0 := by
  have harg : substitute (fieldInputs f) c =
      Fin.append (c ∘ Fin.rev) (BitString.highBits d f.val) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [fieldInputs, substitute]
    · simp [fieldInputs, substitute, -Fin.natAdd_eq_addNat,
        BitString.highBits_apply_testBit (f.isLt.trans_le hfit)]
  simp only [toDecoder, Circuit.eval_pi, Circuit.eval_comp, eval_substituteCircuit, harg]

/-- Specialize and bundle the `3 * (d + 1)` scalar codes without expanding the truth table.
The result uses the multi-output decoder's literal order and may contain constant gates. -/
def toDecoderCode (d : ℕ) (code : List (Op × List ℕ) × List ℕ) :
    List (Op × List ℕ) × List ℕ :=
  Boolean.appendCodes d (List.ofFn fun f : Fin (3 * (d + 1)) =>
    Boolean.compCode d code (substituteCircuit (fieldInputs f)).code)

/-- Specializing a raw code agrees with the typed clause decoder on codes of circuits. -/
theorem toDecoderCode_code {d : ℕ} (C : Circuit signature (d + d) 1) :
    toDecoderCode d C.code = (toDecoder C).code := by
  simp only [toDecoderCode, Boolean.compCode_code, Boolean.appendCodes_code, toDecoder]

open ComputableInPolyTime in
/-- Generate all the specialized field codes in polynomial time from a unary width and a raw
circuit description. This is a total code transformation, even before syntax checking. -/
theorem computableInPolyTime_toDecoderCode :
    ComputableInPolyTime (fun x : TruthTable3SATCode => toDecoderCode x.width x.code)
      encTruthTable3SATCode encCode := by
  have hd := TruthTable3SATCode.computableInPolyTime_width
  have hc : ComputableInPolyTime TruthTable3SATCode.code encTruthTable3SATCode encCode := by
    polytime
  let k (x : TruthTable3SATCode) := 3 * (x.width + 1)
  let e := Circuit.encWithFinUnary encTruthTable3SATCode k
  have hk : ComputableInPolyTime k encTruthTable3SATCode encUnary :=
    unary_mul' (const 3) (unary_add' hd (const 1))
  have hp := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := e))
  have hf := Circuit.computableInPolyTime_withFinUnary_val_binary (id' (encIn := e))
  have hd' := hd.comp hp
  unfold toDecoderCode
  refine Boolean.computableInPolyTime_appendCodes (unary_to_binary.comp hd) ?_
  apply Circuit.computableInPolyTime_ofFn_unary hk
  exact Boolean.computableInPolyTime_compCode (unary_to_binary.comp hd') (hc.comp hp)
    (computableInPolyTime_fieldInputs_code hd' hf)

private theorem readField_lexTruthTable {d : ℕ} (C : Circuit signature (d + d) 1)
    (hfit : 3 * (d + 1) ≤ 2 ^ d) (c : BitString d) (f : Fin (3 * (d + 1))) :
    readField (lexTruthTable C) (length_lexTruthTable C) hfit c f =
      (toDecoder C).eval interpretation c f := by
  simp only [readField, getElem_lexTruthTable, eval_toDecoder C hfit, BitString.highBits_equivFin,
    Fin.val_castLE]

/-- Parsing the full table and expanding the typed decoder produce the same CNF, including
the order of clauses, labels and signs. -/
theorem parseTable_lexTruthTable {d : ℕ} (hd : 5 ≤ d) (C : Circuit signature (d + d) 1) :
    parseTable d (lexTruthTable C) = some (SuccinctVerifier.toCNF (toDecoder C)) := by
  rw [parseTable, dite_eq_left ⟨hd, length_lexTruthTable C⟩]
  simp only [readField_lexTruthTable, SuccinctVerifier.toCNF]
  rfl

private def fieldWire (d r : ℕ) : ℕ := 2 * d - (r + 1)

private theorem getD_blockInput_field {d i : ℕ} (c f : Fin (2 ^ d)) (hi : i < d) :
    (List.ofFn (blockInput c f ∘ Fin.cast (two_mul d))).getD (fieldWire d i) false =
      f.val.testBit i := by
  let j := Fin.natAdd d (Fin.rev (⟨i, hi⟩ : Fin d))
  have hj : j.val = fieldWire d i := by
    simp only [j, fieldWire, Fin.val_natAdd, Fin.val_rev]
    omega
  have hj' : j.val < (List.ofFn (blockInput c f ∘ Fin.cast (two_mul d))).length := by
    simp only [List.length_ofFn]
    have := j.isLt
    omega
  rw [← hj, List.getD_eq_getElem _ _ hj', List.getElem_ofFn]
  have hcast : Fin.cast (two_mul d) ⟨j.val, by simpa only [List.length_ofFn] using hj'⟩ = j :=
    Fin.ext rfl
  rw [Function.comp_apply, hcast]
  simp only [j, blockInput, Fin.append_right, BitString.highBits_apply_testBit f.isLt, Fin.rev_rev]

private theorem decoderInput_blockInput {d q : ℕ} (hq : q ≤ d)
    (c : BitString d) (f : Fin (2 ^ d)) :
    ((List.range q).map fun i =>
      (List.ofFn (blockInput (BitString.equivFin d c) f ∘ Fin.cast (two_mul d))).getD
        (d - (i + 1)) false) = List.ofFn (BitString.zeroExtend c : BitString q) := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hiq : i < q := by simpa only [List.length_map, List.length_range] using hi
  let j := Fin.castAdd d (Fin.rev (⟨i, hiq.trans_le hq⟩ : Fin d))
  have hj : j.val = d - (i + 1) := by
    simp only [j, Fin.val_castAdd, Fin.val_rev]
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, ← hj]
  have hj' : j.val <
      (List.ofFn (blockInput (BitString.equivFin d c) f ∘ Fin.cast (two_mul d))).length := by
    simp only [List.length_ofFn, two_mul]
    exact j.isLt
  rw [List.getD_eq_getElem _ _ hj', List.getElem_ofFn, Function.comp_apply,
    show Fin.cast (two_mul d) ⟨j.val, by simpa only [List.length_ofFn] using hj'⟩ = j from
      Fin.ext rfl]
  simp [j, blockInput, BitString.highBits_equivFin, BitString.zeroExtend, hiq.trans_le hq]

private def relocateDecoderWire (d start clauseBits w : ℕ) : ℕ :=
  if w < clauseBits then d - (w + 1) else start + (w - clauseBits)

private def relocateDecoderGate (d : ℕ) (wire : ℕ → ℕ) :
    Op × List ℕ → Op × List ℕ
  | (.const b, _) => (if b then .or else .and, [fieldWire d 0, 2 * d])
  | (op, args) => (op, args.map wire)

private theorem eval_relocateDecoderGate {d : ℕ} {wire : ℕ → ℕ} {old new : List Bool}
    (g : Op × List ℕ)
    (hargs : ∀ w ∈ g.2, new.getD (wire w) false = old.getD w false)
    (hneg : new.getD (2 * d) false = !(new.getD (fieldWire d 0) false)) :
    interpretation (relocateDecoderGate d wire g).1
        (fun i => (relocateDecoderGate d wire g).2[i.val]?.elim false (new.getD · false)) =
      interpretation g.1 (fun i => g.2[i.val]?.elim false (old.getD · false)) := by
  obtain ⟨op, args⟩ := g
  have harg (i : ℕ) :
      (args.map wire)[i]?.elim false (new.getD · false) =
        args[i]?.elim false (old.getD · false) := by
    rw [List.getElem?_map]
    cases h : args[i]? with
    | none => rfl
    | some w => exact hargs w (List.mem_of_getElem? h)
  cases op with
  | const b =>
    simp only [List.getD_eq_getElem?_getD] at hneg
    cases b <;> cases hs : new[fieldWire d 0]?.getD false <;>
      simp [relocateDecoderGate, interpretation, hneg, hs]
  | not => simp only [relocateDecoderGate, harg]
  | and => simp only [relocateDecoderGate, harg]
  | or => simp only [relocateDecoderGate, harg]

/-- Once the prefix supplies the decoder inputs and a field bit with its negation, translating
the decoder's gates preserves the value of every numbered wire. -/
private theorem getD_evalCode_relocateDecoder {d : ℕ} (input prelude : List Bool)
    (hsize : 2 * d < prelude.length)
    (hinput : ∀ i < input.length, prelude.getD (d - (i + 1)) false = input.getD i false)
    (hneg : prelude.getD (2 * d) false = !(prelude.getD (fieldWire d 0) false))
    (gates : List (Op × List ℕ)) :
    Program.IsCodeFrom signature input.length 0 gates →
    ∀ w < input.length + gates.length,
      (evalCode interpretation false prelude
          (gates.map (relocateDecoderGate d
            (relocateDecoderWire d prelude.length input.length)))).getD
          (relocateDecoderWire d prelude.length input.length w) false =
        (evalCode interpretation false input gates).getD w false := by
  let wire := relocateDecoderWire d prelude.length input.length
  let move := relocateDecoderGate d wire
  change Program.IsCodeFrom signature input.length 0 gates → ∀ w < input.length + gates.length,
    (evalCode interpretation false prelude (gates.map move)).getD (wire w) false =
      (evalCode interpretation false input gates).getD w false
  induction gates using List.reverseRecOn with
  | nil =>
    intro _ w hw
    have hw' : w < input.length := by simpa using hw
    change prelude.getD (wire w) false = input.getD w false
    simpa only [wire, relocateDecoderWire, ite_eq_left hw'] using hinput w hw'
  | append_singleton gs g ih =>
    intro hvalid w hw
    obtain ⟨hgs, hg⟩ :=
      (Program.isCodeFrom_append (σ := signature) (n := input.length) 0 gs [g]).mp hvalid
    have hargs : ∀ i ∈ g.2, i < input.length + gs.length := by
      simpa only [Nat.zero_add] using hg.1.2
    rw [List.map_append, List.map_singleton, evalCode_append_singleton, evalCode_append_singleton]
    let old := evalCode interpretation false input gs
    let new := evalCode interpretation false prelude (gs.map move)
    change (new ++ [_]).getD (wire w) false = (old ++ [_]).getD w false
    have ho : old.length = input.length + gs.length := by simp [old]
    have hn : new.length = prelude.length + gs.length := by simp [new]
    by_cases h : w < input.length + gs.length
    · have hw' : wire w < new.length := by
        simp only [wire, relocateDecoderWire, hn]
        split_ifs <;> omega
      rw [List.getD_append _ _ _ _ hw', List.getD_append _ _ _ _ (by rwa [ho])]
      exact ih hgs w h
    · have hw' : w = old.length := by
        simp only [List.length_append, List.length_singleton] at hw
        omega
      have hwire : wire w = new.length := by
        simp only [wire, relocateDecoderWire, ite_eq_right (by omega : ¬ w < input.length), hn]
        omega
      rw [hwire, hw', List.getD_append_right _ _ _ _ le_rfl,
        List.getD_append_right _ _ _ _ le_rfl]
      simp only [Nat.sub_self, List.getD_cons_zero]
      apply eval_relocateDecoderGate g (fun i hi => ih hgs i (hargs i hi))
      have hs : fieldWire d 0 < prelude.length := by unfold fieldWire; omega
      dsimp only [new]
      rw [getD_evalCode_of_lt _ _ _ _ hsize, getD_evalCode_of_lt _ _ _ _ hs]
      exact hneg

private def selectorNegations (d k : ℕ) : List (Op × List ℕ) :=
  (List.range k).map fun i => (.not, [fieldWire d i])

private theorem length_selectorNegations (d k : ℕ) :
    (selectorNegations d k).length = k := by simp [selectorNegations]

private theorem isCodeFrom_selectorNegations {d : ℕ} (hd : 0 < d) (k : ℕ) :
    Program.IsCodeFrom signature (2 * d) 0 (selectorNegations d k) := by
  apply Program.isCodeFrom_of_getElem
  intro i hi
  simp only [selectorNegations, List.getElem_map, List.getElem_range]
  refine ⟨rfl, ?_⟩
  simp only [List.mem_singleton]
  rintro _ rfl
  unfold fieldWire
  omega

private def selectorPrelude (d k : ℕ) : List (Op × List ℕ) :=
  selectorNegations d k ++ [(.and, [fieldWire d 0, 2 * d])]

private theorem length_selectorPrelude (d k : ℕ) :
    (selectorPrelude d k).length = k + 1 := by
  simp [selectorPrelude, length_selectorNegations]

/-- Every selector negation reads its original field wire, including after the zero gate. -/
private theorem getD_evalCode_selectorPrelude {d k i : ℕ} (x : List Bool)
    (hx : x.length = 2 * d) (hd : 0 < d) (hi : i < k) :
    (evalCode interpretation false x (selectorPrelude d k)).getD (2 * d + i) false =
      !(x.getD (fieldWire d i) false) := by
  have hg : (selectorNegations d k)[i]? = some (.not, [fieldWire d i]) := by
    simp only [selectorNegations, List.getElem?_map, List.getElem?_range hi, Option.map_some]
  have hs : fieldWire d i < x.length := by simp only [fieldWire, hx]; omega
  have hn := isCodeFrom_selectorNegations hd k
  rw [← hx] at hn
  have hkeep : 2 * d + i < (evalCode interpretation false x (selectorNegations d k)).length := by
    simp only [length_evalCode, hx, length_selectorNegations]
    omega
  rw [selectorPrelude, evalCode_append, getD_evalCode_of_lt _ _ _ _ hkeep, ← hx,
    getD_evalCode interpretation false x hn hg]
  have he := getD_evalCode_of_lt interpretation false x (selectorNegations d k) hs
  simp only [List.getD_eq_getElem?_getD] at he
  simp [interpretation, he]

private theorem isCodeFrom_selectorPrelude {d k : ℕ} (hd : 0 < d) (hk : 0 < k) :
    Program.IsCodeFrom signature (2 * d) 0 (selectorPrelude d k) := by
  rw [selectorPrelude, Program.isCodeFrom_append]
  refine ⟨isCodeFrom_selectorNegations hd k, ⟨⟨rfl, ?_⟩, trivial⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, Nat.zero_add, length_selectorNegations]
  rintro _ (rfl | rfl)
  · unfold fieldWire
    omega
  · omega

private theorem getD_evalCode_selectorPrelude_zero {d k : ℕ} (x : List Bool)
    (hx : x.length = 2 * d) (hd : 0 < d) (hk : 0 < k) :
    (evalCode interpretation false x (selectorPrelude d k)).getD (2 * d + k) false = false := by
  have hg : (selectorPrelude d k)[k]? = some (.and, [fieldWire d 0, 2 * d]) := by
    rw [selectorPrelude, List.getElem?_append_right (by simp [length_selectorNegations])]
    simp [length_selectorNegations]
  have hv := isCodeFrom_selectorPrelude hd hk
  rw [← hx] at hv
  have hs : fieldWire d 0 < x.length := by simp only [fieldWire, hx]; omega
  have hf := getD_evalCode_of_lt interpretation false x (selectorPrelude d k) hs
  have hn : (evalCode interpretation false x (selectorPrelude d k)).getD (2 * d) false =
      !(x.getD (fieldWire d 0) false) := by
    simpa only [Nat.add_zero] using getD_evalCode_selectorPrelude x hx hd hk
  have he := getD_evalCode interpretation false x hv hg
  simp only [List.getD_eq_getElem?_getD] at hf hn
  simpa [hx, interpretation, hf, hn] using he

private theorem getD_evalCode_decoderPrelude {d k q : ℕ} (x : List Bool)
    (hx : x.length = 2 * d) (hd : 0 < d) (hk : 0 < k) (gates : List (Op × List ℕ))
    (hg : Program.IsCodeFrom signature q 0 gates) (w : ℕ) (hw : w < q + gates.length) :
    let wire := relocateDecoderWire d (2 * d + k + 1) q
    let input := (List.range q).map fun i => x.getD (d - (i + 1)) false
    (evalCode interpretation false x (selectorPrelude d k ++
        gates.map (relocateDecoderGate d wire))).getD (wire w) false =
      (evalCode interpretation false input gates).getD w false := by
  intro wire input
  rw [evalCode_append]
  let pre := evalCode interpretation false x (selectorPrelude d k)
  have hl : pre.length = 2 * d + k + 1 := by
    simp [pre, length_selectorPrelude, hx, Nat.add_assoc]
  have hi : input.length = q := by simp [input]
  have hread (i : ℕ) (h : i < x.length) : pre.getD i false = x.getD i false :=
    getD_evalCode_of_lt _ _ _ _ h
  have hneg : pre.getD (2 * d) false = !(pre.getD (fieldWire d 0) false) := by
    have hs : fieldWire d 0 < x.length := by simp only [fieldWire, hx]; omega
    rw [hread (fieldWire d 0) hs]
    simpa only [pre, Nat.add_zero] using getD_evalCode_selectorPrelude x hx hd hk
  have hinputs (i : ℕ) (h : i < input.length) :
      pre.getD (d - (i + 1)) false = input.getD i false := by
    have hq : i < q := hi ▸ h
    rw [hread (d - (i + 1)) (by rw [hx]; omega)]
    simp [input, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hq]
  have h := getD_evalCode_relocateDecoder input pre (by omega) hinputs hneg gates
    (hi.symm ▸ hg) w (by rwa [hi])
  simpa only [hi, hl] using h

private def fieldMuxOffset (k h : ℕ) : ℕ := 3 * (2 ^ k - 1 - h)

private def fieldMuxWire (k h : ℕ) : ℕ :=
  let p := 2 ^ k
  if h < p then p + k + k + fieldMuxOffset k h + 2 else h - p

private def fieldMuxGate (k i : ℕ) : Op × List ℕ :=
  let p := 2 ^ k
  let h := p - 1 - i / 3
  let r := k - h.size
  let base := p + k + k + fieldMuxOffset k h
  if i % 3 = 0 then (.and, [fieldMuxWire k (2 * h), p + k + r])
  else if i % 3 = 1 then (.and, [fieldMuxWire k (2 * h + 1), p + r])
  else (.or, [base, base + 1])

/-- Select among `2^k` payload wires, followed by the little-endian selector and its negation.
Heap nodes are serialized from leaves toward the root. -/
private def fieldMuxCode (k : ℕ) : List (Op × List ℕ) × List ℕ :=
  ((List.range (3 * (2 ^ k - 1))).map (fieldMuxGate k), [fieldMuxWire k 1])

private theorem length_fieldMuxCode (k : ℕ) :
    (fieldMuxCode k).1.length = 3 * (2 ^ k - 1) := by
  simp [fieldMuxCode]

private theorem fieldMuxWire_lt_node {k h u : ℕ} (hhu : h < u) (hu : u < 2 * 2 ^ k) :
    fieldMuxWire k u < 2 ^ k + k + k + fieldMuxOffset k h := by
  simp only [fieldMuxWire, fieldMuxOffset]
  split_ifs <;> omega

private theorem isCodeFrom_fieldMuxCode (k : ℕ) :
    Program.IsCodeFrom signature (2 ^ k + k + k) 0 (fieldMuxCode k).1 := by
  apply Program.isCodeFrom_of_getElem
  intro i hi
  have hi' : i < 3 * (2 ^ k - 1) := by simpa only [length_fieldMuxCode] using hi
  simp only [fieldMuxCode, List.getElem_map, List.getElem_range]
  let h := 2 ^ k - 1 - i / 3
  have hh : 0 < h ∧ h < 2 ^ k := by dsimp [h]; omega
  have hr : k - h.size < k := by
    have hs := Nat.size_le.mpr hh.2
    have hp := Nat.size_pos.mpr hh.1
    omega
  have hoff : fieldMuxOffset k h + i % 3 = i := by
    simp only [fieldMuxOffset, h]
    omega
  have hleft := fieldMuxWire_lt_node (k := k) (h := h) (u := 2 * h) (by omega) (by omega)
  have hright := fieldMuxWire_lt_node (k := k) (h := h) (u := 2 * h + 1) (by omega) (by omega)
  dsimp only [h] at hr hoff hleft hright
  dsimp only [fieldMuxGate]
  split_ifs <;> refine ⟨rfl, ?_⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] <;>
    rintro w (rfl | rfl) <;> omega

private theorem isSome_fieldMuxCode (k : ℕ) :
    (Circuit.ofCode (σ := signature) (2 ^ k + k + k) 1 (fieldMuxCode k)).isSome := by
  rw [Circuit.isSome_ofCode_iff]
  refine ⟨isCodeFrom_fieldMuxCode k, rfl, ?_⟩
  rw [length_fieldMuxCode]
  simp only [fieldMuxCode, List.mem_singleton]
  rintro _ rfl
  have hp := Nat.two_pow_pos k
  simp only [fieldMuxWire, fieldMuxOffset]
  split_ifs <;> omega

private theorem getElem?_fieldMuxCode {k h : ℕ} (hpos : 0 < h) (hh : h < 2 ^ k)
    {j : ℕ} (hj : j < 3) :
    (fieldMuxCode k).1[fieldMuxOffset k h + j]? =
      some (fieldMuxGate k (fieldMuxOffset k h + j)) := by
  have hi : fieldMuxOffset k h + j < 3 * (2 ^ k - 1) := by unfold fieldMuxOffset; omega
  simp only [fieldMuxCode, List.getElem?_map, List.getElem?_range hi, Option.map_some]

private theorem fieldMuxGate_at_node {k h j : ℕ} (hh : h < 2 ^ k) (hj : j < 3) :
    fieldMuxGate k (fieldMuxOffset k h + j) =
      if j = 0 then (.and, [fieldMuxWire k (2 * h), 2 ^ k + k + (k - h.size)])
      else if j = 1 then (.and, [fieldMuxWire k (2 * h + 1), 2 ^ k + (k - h.size)])
      else (.or, [2 ^ k + k + k + fieldMuxOffset k h, 2 ^ k + k + k + fieldMuxOffset k h + 1]) := by
  have hdiv : 2 ^ k - 1 - (fieldMuxOffset k h + j) / 3 = h := by unfold fieldMuxOffset; omega
  have hmod : (fieldMuxOffset k h + j) % 3 = j := by unfold fieldMuxOffset; omega
  simp only [fieldMuxGate, hdiv, hmod]

private theorem fieldMuxHeap_select {k f : ℕ} (hf : f < 2 ^ k) (value : ℕ → Bool)
    (hstep : ∀ h, 0 < h → h < 2 ^ k →
      value h = if f.testBit (k - h.size) then value (2 * h + 1) else value (2 * h)) :
    value 1 = value (2 ^ k + f) := by
  let s := 2 ^ k + f
  have hpath (r : ℕ) (hr : r ≤ k) : value (s / 2 ^ r) = value s := by
    induction r with
    | zero => simp
    | succ r ih =>
      let h := s / 2 ^ (r + 1)
      have hlow : 2 ^ (k - (r + 1)) ≤ h :=
        (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by
          rw [← pow_add, Nat.sub_add_cancel hr]
          exact Nat.le_add_right _ _)
      have hu : h < 2 ^ (k - r) :=
        (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by
          rw [← pow_add, show k - r + (r + 1) = k + 1 by omega, pow_succ]
          dsimp [s]
          omega)
      have hs : h.size = k - r := by
        have h₂ := Nat.lt_size.mpr hlow
        have h₃ := Nat.size_le.mpr hu
        omega
      have hdiv : s / 2 ^ r / 2 = h := by rw [Nat.div_div_eq_div_mul, ← pow_succ]
      have hbit : s.testBit r = f.testBit r := by
        simpa [s, Nat.add_comm, show r < k by omega] using
          (Nat.testBit_add_two_pow_mul (b := 1) hf r)
      have hchild : s / 2 ^ r = 2 * h + (f.testBit r).toNat := by
        have hm : (s / 2 ^ r) % 2 = (f.testBit r).toNat := by rw [← Nat.toNat_testBit, hbit]
        omega
      have hh : h < 2 ^ k := hu.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
      change value h = value s
      rw [hstep h ((Nat.two_pow_pos _).trans_le hlow) hh, show k - h.size = r by omega,
        ← ih (by omega), hchild]
      cases f.testBit r <;> rfl
  have hroot : s / 2 ^ k = 1 := by
    apply Nat.div_eq_of_lt_le <;> dsimp [s] <;> omega
  simpa only [hroot] using hpath k le_rfl

private theorem eval_fieldMuxNode {k : ℕ} (input : List Bool) (hx : input.length = 2 ^ k + k + k)
    {h : ℕ} (hpos : 0 < h) (hh : h < 2 ^ k) :
    let value (w : ℕ) := (evalCode interpretation false input (fieldMuxCode k).1).getD w false
    let r := k - h.size
    value (fieldMuxWire k h) =
      ((value (fieldMuxWire k (2 * h)) && value (2 ^ k + k + r)) ||
        (value (fieldMuxWire k (2 * h + 1)) && value (2 ^ k + r))) := by
  intro value r
  have hg := isCodeFrom_fieldMuxCode k
  rw [← hx] at hg
  have hg0 := getD_evalCode interpretation false input hg
    (getElem?_fieldMuxCode hpos hh (j := 0) (by decide))
  have hg1 := getD_evalCode interpretation false input hg
    (getElem?_fieldMuxCode hpos hh (j := 1) (by decide))
  have hg2 := getD_evalCode interpretation false input hg
    (getElem?_fieldMuxCode hpos hh (j := 2) (by decide))
  rw [fieldMuxGate_at_node hh (by decide : 0 < 3)] at hg0
  rw [fieldMuxGate_at_node hh (by decide : 1 < 3)] at hg1
  rw [fieldMuxGate_at_node hh (by decide : 2 < 3)] at hg2
  let base := 2 ^ k + k + k + fieldMuxOffset k h
  have hleft : value base = (value (fieldMuxWire k (2 * h)) && value (2 ^ k + k + r)) := by
    simpa [interpretation, hx, value, r, base] using hg0
  have hright : value (base + 1) =
      (value (fieldMuxWire k (2 * h + 1)) && value (2 ^ k + r)) := by
    simpa [interpretation, hx, value, r, base, Nat.add_assoc] using hg1
  have hout : value (base + 2) = (value base || value (base + 1)) := by
    simpa [interpretation, hx, value, base, Nat.add_assoc] using hg2
  change value (fieldMuxWire k h) = _
  rw [fieldMuxWire, ite_eq_left hh, show 2 ^ k + k + k + fieldMuxOffset k h + 2 = base + 2 by rfl,
    hout, hleft, hright]

/-- Every field index that fits the selector chooses its corresponding payload wire. -/
private theorem eval_fieldMuxCode {k f : ℕ} (input : List Bool)
    (hx : input.length = 2 ^ k + k + k) (hf : f < 2 ^ k)
    (hbit : ∀ r < k, input.getD (2 ^ k + r) false = f.testBit r)
    (hneg : ∀ r < k, input.getD (2 ^ k + k + r) false = !(f.testBit r)) :
    (evalCode interpretation false input (fieldMuxCode k).1).getD (fieldMuxWire k 1) false =
      input.getD f false := by
  let value := ((evalCode interpretation false input (fieldMuxCode k).1).getD · false)
  have hread (i : ℕ) (hi : i < input.length) : value i = input.getD i false :=
    getD_evalCode_of_lt _ _ _ _ hi
  have hpath := fieldMuxHeap_select hf (fun h => value (fieldMuxWire k h)) (by
    intro h hpos hh
    let r := k - h.size
    have hr : r < k := by
      have hs := Nat.size_le.mpr hh
      have hp := Nat.size_pos.mpr hpos
      dsimp [r]
      omega
    have he := eval_fieldMuxNode input hx hpos hh
    change value (fieldMuxWire k h) =
      ((value (fieldMuxWire k (2 * h)) && value (2 ^ k + k + r)) ||
        (value (fieldMuxWire k (2 * h + 1)) && value (2 ^ k + r))) at he
    rw [he, hread (2 ^ k + k + r) (by rw [hx]; omega), hread (2 ^ k + r) (by rw [hx]; omega),
      hbit r hr, hneg r hr]
    cases f.testBit r <;> simp)
  have hleaf : fieldMuxWire k (2 ^ k + f) = f := by
    simp [fieldMuxWire, Nat.not_lt_of_ge (Nat.le_add_right (2 ^ k) f)]
  rw [hleaf, hread f (by rw [hx]; omega)] at hpath
  exact hpath

private def decoderPayloadWire (d k q labelBits : ℕ) (outputs : List ℕ) (f : ℕ) : ℕ :=
  let j := f / (d + 1)
  let i := f % (d + 1)
  if j < 3 ∧ (i < labelBits ∨ i = d) then
    relocateDecoderWire d (2 * d + k + 1) q
      (outputs.getD (j * (labelBits + 1) + if i = d then labelBits else i) 0)
  else 2 * d + k

private def decoderFeedCode (d k q r : ℕ) (code : List (Op × List ℕ) × List ℕ) :
    List (Op × List ℕ) × List ℕ :=
  let indices := List.range k
  let wire := relocateDecoderWire d (2 * d + k + 1) q
  (selectorPrelude d k ++ code.1.map (relocateDecoderGate d wire),
    (List.range (2 ^ k)).map (decoderPayloadWire d k q r code.2) ++
      indices.map (fieldWire d) ++ indices.map (2 * d + ·))

private theorem getD_decoderFeedCode_payload {d k q r f : ℕ} (hf : f < 2 ^ k)
    (code : List (Op × List ℕ) × List ℕ) :
    (decoderFeedCode d k q r code).2.getD f 0 = decoderPayloadWire d k q r code.2 f := by
  simp only [decoderFeedCode, List.append_assoc]
  rw [List.getD_append _ _ _ _ (by simpa using hf)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hf]

private theorem getD_decoderFeedCode_bit {d k q r i : ℕ} (hi : i < k)
    (code : List (Op × List ℕ) × List ℕ) :
    (decoderFeedCode d k q r code).2.getD (2 ^ k + i) 0 = fieldWire d i := by
  simp only [decoderFeedCode, List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left]
  rw [List.getD_append _ _ _ _ (by simpa using hi)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]

private theorem getD_decoderFeedCode_neg {d k q r i : ℕ} (hi : i < k)
    (code : List (Op × List ℕ) × List ℕ) :
    (decoderFeedCode d k q r code).2.getD (2 ^ k + k + i) 0 = 2 * d + i := by
  simp only [decoderFeedCode, List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by
    simp only [List.length_map, List.length_range]; omega)]
  simp only [List.length_map, List.length_range, Nat.add_assoc, Nat.add_sub_cancel_left]
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]

private theorem decoderFieldIndex_lt {d r f : ℕ} (hj : f / (d + 1) < 3)
    (hi : f % (d + 1) < r ∨ f % (d + 1) = d) :
    f / (d + 1) * (r + 1) + (if f % (d + 1) = d then r else f % (d + 1)) <
      3 * (r + 1) := by
  let j := f / (d + 1)
  let a := if f % (d + 1) = d then r else f % (d + 1)
  have ha : a ≤ r := by dsimp only [a]; split_ifs <;> omega
  change j * (r + 1) + a < _
  calc
    j * (r + 1) + a < (j + 1) * (r + 1) := by rw [Nat.add_mul, Nat.one_mul]; omega
    _ ≤ 3 * (r + 1) := Nat.mul_le_mul_right _ (by omega)

private theorem relocateDecoderWire_lt {d start q g w : ℕ} (hd : 0 < d)
    (hn : d ≤ start) (hw : w < q + g) :
    relocateDecoderWire d start q w < start + g := by
  unfold relocateDecoderWire
  split_ifs <;> omega

private theorem isCodeFrom_decoderFeedCode {d k q r : ℕ} (hd : 0 < d) (hk : 0 < k)
    (code : List (Op × List ℕ) × List ℕ) (hg : Program.IsCodeFrom signature q 0 code.1) :
    Program.IsCodeFrom signature (2 * d) 0 (decoderFeedCode d k q r code).1 := by
  rw [decoderFeedCode, Program.isCodeFrom_append]
  refine ⟨isCodeFrom_selectorPrelude hd hk, Program.isCodeFrom_of_getElem ?_⟩
  intro i hi
  have hi' : i < code.1.length := by simpa only [List.length_map] using hi
  obtain ⟨ha, hb⟩ := hg.getElem i hi'
  simp only [List.getElem_map, Nat.zero_add, Nat.add_zero, length_selectorPrelude] at ha hb ⊢
  let wire := relocateDecoderWire d (2 * d + k + 1) q
  have hmap : ∀ w ∈ code.1[i].2.map wire, w < 2 * d + (k + 1) + i := by
    intro w hw
    obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hw
    simpa only [Nat.add_assoc, wire] using
      relocateDecoderWire_lt hd (by omega : d ≤ 2 * d + k + 1) (hb a ha')
  generalize code.1[i] = gate at ha hmap ⊢
  obtain ⟨op, args⟩ := gate
  cases op with
  | const b =>
    have hs : fieldWire d 0 < 2 * d := by unfold fieldWire; omega
    cases b <;> refine ⟨rfl, ?_⟩ <;>
      simp only [relocateDecoderGate, List.mem_cons, List.not_mem_nil, or_false] <;>
      rintro w (rfl | rfl) <;> omega
  | not => exact ⟨by simpa only [relocateDecoderGate, List.length_map] using ha, hmap⟩
  | and => exact ⟨by simpa only [relocateDecoderGate, List.length_map] using ha, hmap⟩
  | or => exact ⟨by simpa only [relocateDecoderGate, List.length_map] using ha, hmap⟩

private theorem isSome_decoderFeedCode {d k q r : ℕ} (hd : 0 < d) (hk : 0 < k)
    (code : List (Op × List ℕ) × List ℕ)
    (hcode : (Circuit.ofCode (σ := signature) q (3 * (r + 1)) code).isSome) :
    (Circuit.ofCode (σ := signature) (2 * d) (2 ^ k + k + k)
      (decoderFeedCode d k q r code)).isSome := by
  obtain ⟨hg, hcount, hbounds⟩ := Circuit.isSome_ofCode_iff.mp hcode
  rw [Circuit.isSome_ofCode_iff]
  refine ⟨isCodeFrom_decoderFeedCode hd hk code hg, ?_, ?_⟩
  · simp [decoderFeedCode, Nat.add_assoc]
  have hlen : (decoderFeedCode d k q r code).1.length = k + 1 + code.1.length := by
    simp [decoderFeedCode, length_selectorPrelude]
  rw [hlen]
  intro w hw
  simp only [decoderFeedCode, List.mem_append, List.mem_map, List.mem_range] at hw
  rcases hw with hw | hw
  · rcases hw with hw | hw
    · obtain ⟨f, _, rfl⟩ := hw
      let j := f / (d + 1)
      let i := f % (d + 1)
      let a := if i = d then r else i
      change (if j < 3 ∧ (i < r ∨ i = d)
          then relocateDecoderWire d (2 * d + k + 1) q (code.2.getD (j * (r + 1) + a) 0)
          else 2 * d + k) < _
      split_ifs with h
      · have hidx : j * (r + 1) + a < code.2.length :=
          hcount.symm ▸ decoderFieldIndex_lt h.1 h.2
        have hmem : code.2.getD (j * (r + 1) + a) 0 ∈ code.2 := by
          rw [List.getD_eq_getElem _ _ hidx]
          exact List.getElem_mem _
        simpa only [Nat.add_assoc] using relocateDecoderWire_lt hd
          (by omega : d ≤ 2 * d + k + 1) (hbounds _ hmem)
      · omega
    · obtain ⟨i, _, rfl⟩ := hw
      unfold fieldWire
      omega
  · obtain ⟨i, hi, rfl⟩ := hw
    omega

private theorem eval_eq_getD_code {n m : ℕ} (C : Circuit signature n m) (x : BitString n)
    (f : Fin m) :
    C.eval interpretation x f =
      (evalCode interpretation false (List.ofFn x) C.code.1).getD
        (C.code.2.getD f.val 0) false := by
  rw [C.eval_eq_getD interpretation false x f]
  simp [Circuit.code, List.getD_eq_getElem?_getD, f.isLt]

private theorem getD_eval_eq_getD_code {n m : ℕ} (C : Circuit signature n m) (x : BitString n)
    {i : ℕ} (hi : i < m) :
    (List.ofFn (C.eval interpretation x)).getD i false =
      (evalCode interpretation false (List.ofFn x) C.code.1).getD (C.code.2.getD i 0) false := by
  have hi' : i < (List.ofFn (C.eval interpretation x)).length := by
    simpa only [List.length_ofFn] using hi
  rw [List.getD_eq_getElem _ _ hi', List.getElem_ofFn, eval_eq_getD_code]

/-- On every used field, the composed circuit returns the source bit or a zero-extension bit.
The rest of the record is not constrained by this statement. -/
private theorem eval_comp_decoderField {d k q r : ℕ} (hd : 0 < d) (hk : 0 < k)
    (code : List (Op × List ℕ) × List ℕ)
    (hg : Program.IsCodeFrom signature q 0 code.1)
    (mux : Circuit signature (2 ^ k + k + k) 1) (hmux : mux.code = fieldMuxCode k)
    (feed : Circuit signature (2 * d) (2 ^ k + k + k))
    (hfeed : feed.code = decoderFeedCode d k q r code)
    (x : BitString (2 * d)) (f : Fin (2 ^ k))
    (hused : f.val < 3 * (d + 1))
    (hfield : ∀ i < k, (List.ofFn x).getD (fieldWire d i) false = f.val.testBit i)
    (hw : f.val % (d + 1) < r ∨ f.val % (d + 1) = d →
      code.2.getD (f.val / (d + 1) * (r + 1) +
        if f.val % (d + 1) = d then r else f.val % (d + 1)) 0 < q + code.1.length) :
    (mux.comp feed).eval interpretation x 0 =
      if f.val % (d + 1) < r ∨ f.val % (d + 1) = d then
        (evalCode interpretation false ((List.range q).map fun i =>
          (List.ofFn x).getD (d - (i + 1)) false) code.1).getD
            (code.2.getD (f.val / (d + 1) * (r + 1) +
              if f.val % (d + 1) = d then r else f.val % (d + 1)) 0) false
      else false := by
  have ho : (mux.outputs 0).toNat = fieldMuxWire k 1 := by
    have h := congrArg (fun c : List (Op × List ℕ) × List ℕ => c.2.getD 0 0) hmux
    simpa [Circuit.code, fieldMuxCode, List.getD_eq_getElem?_getD] using h
  have hbit (i : ℕ) (hi : i < k) :
      (List.ofFn (feed.eval interpretation x)).getD (2 ^ k + i) false = f.val.testBit i := by
    rw [getD_eval_eq_getD_code feed x (i := 2 ^ k + i) (by omega), hfeed,
      getD_decoderFeedCode_bit hi,
      getD_evalCode_of_lt _ _ _ _ (by simp only [List.length_ofFn, fieldWire]; omega)]
    exact hfield i hi
  have hneg (i : ℕ) (hi : i < k) :
      (List.ofFn (feed.eval interpretation x)).getD (2 ^ k + k + i) false =
        !(f.val.testBit i) := by
    have hkeep : 2 * d + i <
        (evalCode interpretation false (List.ofFn x) (selectorPrelude d k)).length := by
      simp only [length_evalCode, List.length_ofFn, length_selectorPrelude]
      omega
    rw [getD_eval_eq_getD_code feed x (i := 2 ^ k + k + i) (by omega), hfeed,
      getD_decoderFeedCode_neg hi, decoderFeedCode, evalCode_append,
      getD_evalCode_of_lt _ _ _ _ hkeep,
      getD_evalCode_selectorPrelude _ List.length_ofFn hd hi, hfield i hi]
  rw [Circuit.eval_comp, mux.eval_eq_getD interpretation false _, hmux, ho,
    eval_fieldMuxCode _ List.length_ofFn f.isLt hbit hneg,
    getD_eval_eq_getD_code feed x (i := f.val) (by have := f.isLt; omega), hfeed,
    getD_decoderFeedCode_payload f.isLt]
  have hj : f.val / (d + 1) < 3 :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  by_cases h : f.val % (d + 1) < r ∨ f.val % (d + 1) = d
  · simpa only [decoderFeedCode, decoderPayloadWire, ite_eq_left h,
      ite_eq_left (And.intro hj h)] using
      getD_evalCode_decoderPrelude (List.ofFn x) List.length_ofFn hd hk _ hg _ (hw h)
  · have hkeep : 2 * d + k <
        (evalCode interpretation false (List.ofFn x) (selectorPrelude d k)).length := by
      simp only [length_evalCode, List.length_ofFn, length_selectorPrelude]
      omega
    simp only [decoderFeedCode, decoderPayloadWire, h, and_false, ite_false]
    rw [evalCode_append, getD_evalCode_of_lt _ _ _ _ hkeep]
    exact getD_evalCode_selectorPrelude_zero (List.ofFn x) List.length_ofFn hd hk

/-- Compile a raw clause decoder to a single-output circuit. Each address half has width
`5 + clauseBits + labelBits + code.1.length`. The low clause bits select the source clause;
the field address selects a zero-extended label bit or a sign. -/
def fromDecoderCode (clauseBits labelBits : ℕ)
    (code : List (Op × List ℕ) × List ℕ) : TruthTable3SATCode :=
  let d := 5 + clauseBits + labelBits + code.1.length
  let n := 2 * d
  let k := Nat.clog 2 (3 * (d + 1))
  ⟨n, Boolean.compCode n (fieldMuxCode k) (decoderFeedCode d k clauseBits labelBits code)⟩

private theorem width_fromDecoderCode (q r : ℕ) (code : List (Op × List ℕ) × List ℕ) :
    (fromDecoderCode q r code).width = 5 + q + r + code.1.length := by
  change 2 * (5 + q + r + code.1.length) / 2 = _
  omega

private theorem length_fromDecoderCode (q r : ℕ) (code : List (Op × List ℕ) × List ℕ) :
    let d := 5 + q + r + code.1.length
    let k := Nat.clog 2 (3 * (d + 1))
    (fromDecoderCode q r code).code.1.length = k + 1 + code.1.length + 3 * (2 ^ k - 1) := by
  intro d k
  change (Boolean.compCode (2 * d) (fieldMuxCode k) (decoderFeedCode d k q r code)).1.length = _
  simp [length_fieldMuxCode, decoderFeedCode, length_selectorPrelude]

private theorem length_fromDecoderCode_le (q r : ℕ) (code : List (Op × List ℕ) × List ℕ) :
    (fromDecoderCode q r code).code.1.length ≤ 20 * (5 + q + r + code.1.length) + 16 := by
  let d := 5 + q + r + code.1.length
  let k := Nat.clog 2 (3 * (d + 1))
  have hd : 5 ≤ d := by dsimp [d]; omega
  have hg : code.1.length ≤ d := by dsimp [d]; omega
  have hk : k ≤ d := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (fieldCount_le hd)
  have hp : 2 ^ k ≤ 2 * (3 * (d + 1)) :=
    Nat.pow_clog_le_mul (by decide : 1 < 2) (by omega)
  have hlen : (fromDecoderCode q r code).code.1.length =
      k + 1 + code.1.length + 3 * (2 ^ k - 1) := length_fromDecoderCode q r code
  change (fromDecoderCode q r code).code.1.length ≤ 20 * d + 16
  omega

private theorem basis_fromDecoderCode (q r : ℕ) (code : List (Op × List ℕ) × List ℕ) :
    (fromDecoderCode q r code).code.1.all
      (fun gate => TruthTable3SATCode.isAndOrNot gate.1) = true := by
  rw [List.all_eq_true]
  intro g hg
  simp only [fromDecoderCode, Boolean.compCode, Circuit.compCode, List.mem_append] at hg
  rcases hg with h | h
  · simp only [decoderFeedCode, selectorPrelude, List.mem_append] at h
    rcases h with (h | h) | h
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
      rfl
    · obtain rfl := List.mem_singleton.mp h
      rfl
    · obtain ⟨⟨op, args⟩, _, rfl⟩ := List.mem_map.mp h
      cases op with
      | const b => cases b <;> rfl
      | not | and | or => rfl
  · obtain ⟨gate, hgate, rfl⟩ := List.mem_map.mp h
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hgate
    unfold fieldMuxGate
    split_ifs <;> rfl

private theorem gateOutput_fromDecoderCode (q r : ℕ) (code : List (Op × List ℕ) × List ℕ) :
    (fromDecoderCode q r code).code.2.all
      (fun w => decide ((fromDecoderCode q r code).inputBits ≤ w)) = true := by
  let d := 5 + q + r + code.1.length
  let k := Nat.clog 2 (3 * (d + 1))
  let feed := decoderFeedCode d k q r code
  have hp : 3 * (d + 1) ≤ 2 ^ k := Nat.le_pow_clog (by decide : 1 < 2) _
  have hfeed : feed.2.length = 2 ^ k + k + k := by simp [feed, decoderFeedCode, Nat.add_assoc]
  have hout : feed.2.length ≤ fieldMuxWire k 1 := by
    rw [hfeed, fieldMuxWire, ite_eq_left (by omega : 1 < 2 ^ k)]
    omega
  change (Boolean.compCode (2 * d) (fieldMuxCode k) feed).2.all
    (fun w => decide (2 * d ≤ w)) = true
  simp only [Boolean.compCode, Circuit.compCode, fieldMuxCode, List.map_singleton, List.all_cons,
    List.all_nil, Bool.and_true, decide_eq_true_eq, Circuit.compCodeWire,
    ite_eq_right (Nat.not_lt_of_ge hout)]
  omega

private theorem formatCheck_fromDecoderCode (q r : ℕ) (code : List (Op × List ℕ) × List ℕ) :
    (fromDecoderCode q r code).formatCheck = true := by
  let d := 5 + q + r + code.1.length
  let z := fromDecoderCode q r code
  have hd : 5 ≤ d := by dsimp [d]; omega
  have hn : z.inputBits = 2 * d := rfl
  have hw : z.width = d := width_fromDecoderCode q r code
  have harity : z.inputBits = z.width + z.width := by rw [hn, hw, two_mul]
  have hwidth : 5 ≤ z.width := hw.symm ▸ hd
  have hprod : 12 ≤ (2 * d) * (2 * d) :=
    Nat.mul_le_mul (by omega : 4 ≤ 2 * d) (by omega : 3 ≤ 2 * d)
  have hsize : z.code.1.length ≤ z.inputBits * z.inputBits * z.inputBits := by
    rw [hn, Nat.mul_assoc]
    calc
      z.code.1.length ≤ 20 * d + 16 := length_fromDecoderCode_le q r code
      _ ≤ (2 * d) * 12 := by omega
      _ ≤ (2 * d) * ((2 * d) * (2 * d)) := Nat.mul_le_mul_left _ hprod
  have hbasis : z.code.1.all (fun gate => TruthTable3SATCode.isAndOrNot gate.1) = true :=
    basis_fromDecoderCode q r code
  have hout : z.code.2.all (fun w => decide (z.inputBits ≤ w)) = true :=
    gateOutput_fromDecoderCode q r code
  change z.formatCheck = true
  simp only [TruthTable3SATCode.formatCheck, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨harity, hwidth⟩, hsize⟩, hbasis⟩, hout⟩

/-- The forward code satisfies the circuit syntax checks whenever the original decoder does.
The chosen truth-table format adds a separate width, size, and basis check. -/
private theorem isSome_ofCode_fromDecoderCode {q r : ℕ} (code : List (Op × List ℕ) × List ℕ)
    (hcode : (Circuit.ofCode (σ := signature) q (3 * (r + 1)) code).isSome) :
    let z := fromDecoderCode q r code
    (Circuit.ofCode (σ := signature) (z.width + z.width) 1 z.code).isSome := by
  let d := 5 + q + r + code.1.length
  let k := Nat.clog 2 (3 * (d + 1))
  have hd : 0 < d := by dsimp [d]; omega
  have hk : 0 < k := Nat.clog_pos (by decide : 1 < 2) (by omega)
  let z := fromDecoderCode q r code
  change (Circuit.ofCode (σ := signature) (z.width + z.width) 1 z.code).isSome
  have hw : z.width + z.width = 2 * d := by rw [width_fromDecoderCode, two_mul]
  obtain ⟨mux, hmux⟩ := Option.isSome_iff_exists.mp (isSome_fieldMuxCode k)
  obtain ⟨feed, hfeed⟩ := Option.isSome_iff_exists.mp (isSome_decoderFeedCode hd hk code hcode)
  rw [hw]
  change (Circuit.ofCode (σ := signature) (2 * d) 1
    (Boolean.compCode (2 * d) (fieldMuxCode k) (decoderFeedCode d k q r code))).isSome
  rw [← Circuit.code_of_ofCode_eq_some hmux, ← Circuit.code_of_ofCode_eq_some hfeed,
    Boolean.compCode_code, Circuit.ofCode_code, Option.isSome_some]

private theorem parseCircuit_fromDecoderCode_isSome {q r : ℕ}
    (code : List (Op × List ℕ) × List ℕ)
    (hcode : (Circuit.ofCode (σ := signature) q (3 * (r + 1)) code).isSome) :
    (fromDecoderCode q r code).parseCircuit.isSome := by
  simpa only [TruthTable3SATCode.parseCircuit, formatCheck_fromDecoderCode, ↓reduceIte] using
    isSome_ofCode_fromDecoderCode code hcode

private theorem eval_toDecoder_fromDecoderCode {q r : ℕ}
    (D : Circuit signature q (3 * (r + 1))) :
    let z := fromDecoderCode q r D.code
    let d := z.width
    ∀ (C : Circuit signature (d + d) 1), z.parseCircuit = some C →
      ∀ (c : BitString d) (f : Fin (3 * (d + 1))),
        (toDecoder C).eval interpretation c f =
          if f.val % (d + 1) < r ∨ f.val % (d + 1) = d then
            (evalCode interpretation false
              (List.ofFn (BitString.zeroExtend c : BitString q)) D.code.1).getD
                (D.code.2.getD (f.val / (d + 1) * (r + 1) +
                  if f.val % (d + 1) = d then r else f.val % (d + 1)) 0) false
          else false := by
  intro z d C hC c f
  let k := Nat.clog 2 (3 * (d + 1))
  have hw : d = 5 + q + r + D.code.1.length := width_fromDecoderCode q r D.code
  have hd : 5 ≤ d := by omega
  have hk : 0 < k := Nat.clog_pos (by decide : 1 < 2) (by omega)
  have hfit : 3 * (d + 1) ≤ 2 ^ k := Nat.le_pow_clog (by decide : 1 < 2) _
  have hkd : k ≤ d := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (fieldCount_le hd)
  have hv : (Circuit.ofCode (σ := signature) q (3 * (r + 1)) D.code).isSome := by
    simp only [Circuit.ofCode_code, Option.isSome_some]
  obtain ⟨hg, hcount, hbounds⟩ := Circuit.isSome_ofCode_iff.mp hv
  obtain ⟨mux, hmux⟩ := Option.isSome_iff_exists.mp (isSome_fieldMuxCode k)
  obtain ⟨feed, hfeed⟩ := Option.isSome_iff_exists.mp
    (isSome_decoderFeedCode (d := d) (by omega) hk D.code hv)
  have hraw : z.code =
      Boolean.compCode (2 * d) (fieldMuxCode k) (decoderFeedCode d k q r D.code) := by
    dsimp only [k]
    rw [hw]
    rfl
  have hcode : C.code = (mux.comp feed).code := by
    rw [(TruthTable3SATCode.parseCircuit_eq_some_iff.mp hC).2, hraw,
      ← Circuit.code_of_ofCode_eq_some hmux, ← Circuit.code_of_ofCode_eq_some hfeed,
      Boolean.compCode_code]
  let x := blockInput (BitString.equivFin d c) (Fin.castLE (fieldCount_le hd) f)
  let y := x ∘ Fin.cast (two_mul d)
  have hx : x = Fin.append (c ∘ Fin.rev) (BitString.highBits d f.val) := by
    simp only [x, blockInput, BitString.highBits_equivFin, Fin.val_castLE]
  have hcast {n m : ℕ} (h : n = m) (b : BitString m) :
      List.ofFn (b ∘ Fin.cast h) = List.ofFn b := by
    subst n
    rfl
  rw [eval_toDecoder C (fieldCount_le hd), ← hx, eval_eq_getD_code C x 0, hcode,
    ← hcast (two_mul d) x, ← eval_eq_getD_code (mux.comp feed) y 0]
  have hrow : f.val / (d + 1) < 3 := (Nat.div_lt_iff_lt_mul (by omega)).mpr f.isLt
  have hwire (h : f.val % (d + 1) < r ∨ f.val % (d + 1) = d) :
      D.code.2.getD (f.val / (d + 1) * (r + 1) +
        if f.val % (d + 1) = d then r else f.val % (d + 1)) 0 < q + D.code.1.length := by
    apply hbounds
    rw [List.getD_eq_getElem _ _ (hcount.symm ▸ decoderFieldIndex_lt hrow h)]
    exact List.getElem_mem _
  have he := eval_comp_decoderField (d := d) (by omega) hk D.code hg mux
    (Circuit.code_of_ofCode_eq_some hmux) feed (Circuit.code_of_ofCode_eq_some hfeed)
    y (Fin.castLE hfit f) f.isLt (fun i hi => getD_blockInput_field _ _ (hi.trans_le hkd))
    hwire
  simpa only [Fin.val_castLE, y, x, decoderInput_blockInput (by omega : q ≤ d)] using he

/-- Every target clause has the same signs as the source clause at its low-bit address.
Its variable labels are the zero extensions of the source labels. -/
private theorem clause_fromDecoderCode {q r : ℕ}
    (D : Circuit signature q (3 * (r + 1))) :
    let z := fromDecoderCode q r D.code
    ∀ C, z.parseCircuit = some C → ∀ c : BitString z.width,
      SuccinctVerifier.clause (toDecoder C) c =
        (SuccinctVerifier.clause D (BitString.zeroExtend c)).relabel BitString.zeroExtend := by
  intro z C hC c
  let d := z.width
  have hwidth : (fromDecoderCode q r D.code).width = d := rfl
  have hslot (j : Fin 3) (i : ℕ) (hi : i < d + 1) :
      (j.val * (d + 1) + i) / (d + 1) = j.val ∧
      (j.val * (d + 1) + i) % (d + 1) = i := by
    rw [Nat.mul_comm j.val (d + 1), Nat.mul_add_div (by omega : 0 < d + 1),
      Nat.div_eq_of_lt hi, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
    exact ⟨rfl, rfl⟩
  rw [SuccinctVerifier.clause, Clause.relabel, SuccinctVerifier.clause, List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  apply Prod.ext
  · change (fun i => (toDecoder C).eval interpretation c (addressWire d j i)) =
      BitString.zeroExtend
        (fun i => D.eval interpretation (BitString.zeroExtend c) (addressWire r j i))
    funext i
    have hs := hslot j i.val (by have := i.isLt; omega)
    have he := eval_toDecoder_fromDecoderCode D C hC c (addressWire d j i)
    simp only [addressWire, Fin.val_mk, hwidth, hs.1, hs.2,
      ite_eq_right (Nat.ne_of_lt i.isLt)] at he
    by_cases h : i.val < r
    · rw [BitString.zeroExtend, dite_eq_left h, eval_eq_getD_code D]
      simpa only [addressWire, Fin.val_mk, ite_eq_left (Or.inl h)] using he
    · rw [BitString.zeroExtend, dite_eq_right h]
      simpa only [addressWire, ite_eq_right (not_or.mpr ⟨h, Nat.ne_of_lt i.isLt⟩)] using he
  · change (toDecoder C).eval interpretation c (signWire d j) =
      D.eval interpretation (BitString.zeroExtend c) (signWire r j)
    have hs := hslot j d (by omega)
    simpa only [eval_eq_getD_code D, signWire, Fin.val_mk, hwidth, hs.1, hs.2, ite_eq_left rfl,
      or_true, ite_true] using eval_toDecoder_fromDecoderCode D C hC c (signWire d j)

/-- Relabeling every variable by zero extension and repeating clauses under the surjective
low-bit projection preserve satisfiability. -/
private theorem satisfiable_toCNF_iff_of_clause {q r d : ℕ} (hq : q ≤ d) (hr : r ≤ d)
    (D : Circuit signature q (3 * (r + 1))) (E : Circuit signature d (3 * (d + 1)))
    (hclause : ∀ x : BitString d,
      SuccinctVerifier.clause E x =
        (SuccinctVerifier.clause D (BitString.zeroExtend x)).relabel BitString.zeroExtend) :
    (SuccinctVerifier.toCNF E).Satisfiable ↔ (SuccinctVerifier.toCNF D).Satisfiable := by
  have hsat (a : BitString d → Bool) :
      (SuccinctVerifier.toCNF E).eval a = true ↔
        (SuccinctVerifier.toCNF D).eval (a ∘ BitString.zeroExtend) = true := by
    simp only [SuccinctVerifier.eval_toCNF_eq_true_iff, hclause, Clause.eval_relabel,
      ← BitString.restrictBitsAddHom_eq_zeroExtend hq]
    constructor
    · intro h x
      obtain ⟨y, rfl⟩ := BitString.restrictBitsAddHom_surjective hq x
      exact h y
    · exact fun h x => h (BitString.restrictBitsAddHom hq x)
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a ∘ BitString.zeroExtend, (hsat a).mp ha⟩
  · rintro ⟨a, ha⟩
    refine ⟨a ∘ BitString.restrictBitsAddHom hr, (hsat _).mpr ?_⟩
    have hcomp : (a ∘ BitString.restrictBitsAddHom hr) ∘ BitString.zeroExtend = a := by
      funext x
      simp [Function.comp_def]
    exact hcomp.symm ▸ ha

private example :
    let code := fieldMuxCode 1
    code.2.map (fun w => (evalCode interpretation false [false, true, true, false] code.1).getD
      w false) = [true] := by decide

end TruthTable3SAT

/-- Canonically encoded AND/OR/NOT circuits whose lexicographic truth table parses as a
satisfiable padded 3-CNF. Word, circuit and formula parsing must all succeed. -/
@[expose] def truthTableSuccinct3SAT : Language Bool :=
  {w | ∃ (x : TruthTable3SATCode) (C : Circuit signature (x.width + x.width) 1)
      (φ : CNF (BitString x.width)),
    decTruthTable3SATWord.decode w = some x ∧ x.parseCircuit = some C ∧
      TruthTable3SAT.parseTable x.width (TruthTable3SAT.lexTruthTable C) = some φ ∧ φ.Satisfiable}

/-- On raw binary words, membership is equivalent to successful circuit parsing and
satisfiability of the specialized typed decoder's CNF. -/
theorem mem_truthTableSuccinct3SAT_iff {w : List Bool} :
    w ∈ truthTableSuccinct3SAT ↔
      ∃ (x : TruthTable3SATCode) (C : Circuit signature (x.width + x.width) 1),
        encTruthTable3SATCode x = w ∧ x.parseCircuit = some C ∧
          (SuccinctVerifier.toCNF (TruthTable3SAT.toDecoder C)).Satisfiable := by
  constructor
  · rintro ⟨x, C, φ, hw, hc, hφ, hs⟩
    rw [TruthTable3SAT.parseTable_lexTruthTable
      (TruthTable3SATCode.five_le_width_of_parseCircuit hc)] at hφ
    exact ⟨x, C, (decTruthTable3SATWord.decode_eq_some_iff _ _).mp hw, hc,
      (Option.some.inj hφ).symm ▸ hs⟩
  · rintro ⟨x, C, hw, hc, hs⟩
    exact ⟨x, C, _, (decTruthTable3SATWord.decode_eq_some_iff _ _).mpr hw, hc,
      TruthTable3SAT.parseTable_lexTruthTable (TruthTable3SATCode.five_le_width_of_parseCircuit hc)
        C, hs⟩

namespace TruthTable3SAT

/-- The compiled single-output circuit belongs to the truth-table language precisely when
the original decoder's formula is satisfiable. -/
theorem mem_fromDecoderCode_iff {q r : ℕ} (D : Circuit signature q (3 * (r + 1))) :
    encTruthTable3SATCode (fromDecoderCode q r D.code) ∈ truthTableSuccinct3SAT ↔
      (SuccinctVerifier.toCNF D).Satisfiable := by
  let z := fromDecoderCode q r D.code
  have hw : z.width = 5 + q + r + D.code.1.length := width_fromDecoderCode q r D.code
  have hq : q ≤ z.width := by rw [hw]; omega
  have hr : r ≤ z.width := by rw [hw]; omega
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp
    (parseCircuit_fromDecoderCode_isSome (q := q) (r := r) D.code
      (by simp only [Circuit.ofCode_code, Option.isSome_some]))
  rw [mem_truthTableSuccinct3SAT_iff]
  constructor
  · rintro ⟨w, C', hword, hC', hsat⟩
    have he : w = z := encTruthTable3SATCode.injective hword
    subst w
    exact (satisfiable_toCNF_iff_of_clause hq hr D (toDecoder C')
      (clause_fromDecoderCode D C' hC')).mp hsat
  · intro hsat
    exact ⟨z, C, rfl, hC, (satisfiable_toCNF_iff_of_clause hq hr D (toDecoder C)
      (clause_fromDecoderCode D C hC)).mpr hsat⟩

section CompilerCost

open ComputableInPolyTime

variable {α : Type} {enc : α ↪ List Bool}

private theorem computableInPolyTime_fieldWire {d i : α → ℕ}
    (hd : ComputableInPolyTime d enc encNat) (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun x => fieldWire (d x) (i x)) enc encNat :=
  binary_sub' (binary_mul' (const 2) hd) (binary_add' hi (const 1))

private theorem computableInPolyTime_relocateDecoderWire {d start q w : α → ℕ}
    (hd : ComputableInPolyTime d enc encNat) (hstart : ComputableInPolyTime start enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hw : ComputableInPolyTime w enc encNat) :
    ComputableInPolyTime (fun x => relocateDecoderWire (d x) (start x) (q x) (w x))
      enc encNat :=
  ite_decide (binary_lt' hw hq) (binary_sub' hd (binary_add' hw (const 1)))
    (binary_add' hstart (binary_sub' hw hq))

private theorem computableInPolyTime_relocateDecoderGate {d start q : α → ℕ}
    {g : α → Op × List ℕ}
    (hd : ComputableInPolyTime d enc encNat) (hstart : ComputableInPolyTime start enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hg : ComputableInPolyTime g enc encGate) :
    ComputableInPolyTime (fun x => relocateDecoderGate (d x)
      (relocateDecoderWire (d x) (start x) (q x)) (g x)) enc encGate := by
  have ho := hg.fst'
  have ha := mapWithInput (f := fun x => relocateDecoderWire (d x) (start x) (q x))
    hg.snd' (computableInPolyTime_relocateDecoderWire
    (hd.comp (fst enc encNat)) (hstart.comp (fst enc encNat))
    (hq.comp (fst enc encNat)) (snd enc encNat))
  have pins := (computableInPolyTime_fieldWire hd (const 0)).cons'
    ((binary_mul' (const 2) hd).cons' (const []))
  refine (ite_decide (decide_eq' ho (const (.const true)))
    ((const (encOut := encOp) Op.or).prod pins)
    (ite_decide (decide_eq' ho (const (.const false)))
      ((const (encOut := encOp) Op.and).prod pins) (ho.prod ha))).of_enc_eq ?_
  intro x
  obtain ⟨op, args⟩ := g x
  cases op with
  | const b => cases b <;> rfl
  | not | and | or => rfl

private theorem computableInPolyTime_decoderPayloadWire {d k q r f : α → ℕ}
    {outputs : α → List ℕ}
    (hd : ComputableInPolyTime d enc encNat) (hk : ComputableInPolyTime k enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hr : ComputableInPolyTime r enc encNat)
    (hout : ComputableInPolyTime outputs enc (encList encNat))
    (hf : ComputableInPolyTime f enc encNat) :
    ComputableInPolyTime (fun x => decoderPayloadWire (d x) (k x) (q x) (r x) (outputs x) (f x))
      enc encNat := by
  have row := binary_div' hf (binary_add' hd (const 1))
  have slot := binary_mod' hf (binary_add' hd (const 1))
  have sign := decide_eq' slot hd
  have idx := binary_add' (binary_mul' row (binary_add' hr (const 1)))
    (ite_decide sign hr slot)
  have zeroWire := binary_add' (binary_mul' (const 2) hd) hk
  exact ite_decide (decide_and (binary_lt' row (const 3)) (decide_or (binary_lt' slot hr) sign))
    (computableInPolyTime_relocateDecoderWire hd (binary_add' zeroWire (const 1)) hq
      (listGetD_binary (encA := encNat) 0 hout idx)) zeroWire

private theorem computableInPolyTime_decoderFeedCode {d k q r : α → ℕ}
    {code : α → List (Op × List ℕ) × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hp : ComputableInPolyTime (fun x => 2 ^ k x) enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hr : ComputableInPolyTime r enc encUnary)
    (hc : ComputableInPolyTime code enc encCode) :
    ComputableInPolyTime (fun x => decoderFeedCode (d x) (k x) (q x) (r x) (code x))
      enc encCode := by
  have db := unary_to_binary.comp hd
  have kb := unary_to_binary.comp hk
  have qb := unary_to_binary.comp hq
  have rb := unary_to_binary.comp hr
  have n := binary_mul' (const 2) db
  have start := binary_add' (binary_add' n kb) (const 1)
  have atField := computableInPolyTime_fieldWire (db.comp (fst enc encNat)) (snd enc encNat)
  have indices := range_binary' hk
  have negations := mapWithInput (f := fun x i => (Op.not, [fieldWire (d x) i])) indices
    ((const (encOut := encOp) Op.not).prod (atField.cons' (const [])))
  have zeroGate := (const (encOut := encOp) Op.and).prod
    ((computableInPolyTime_fieldWire db (const 0)).cons' (n.cons' (const [])))
  have gates := mapWithInput
    (f := fun x => relocateDecoderGate (d x) (relocateDecoderWire (d x) (2 * d x + k x + 1) (q x)))
    hc.fst' (computableInPolyTime_relocateDecoderGate
    (db.comp (fst enc encGate)) (start.comp (fst enc encGate)) (qb.comp (fst enc encGate))
    (snd enc encGate))
  have payload := mapWithInput
    (f := fun x => decoderPayloadWire (d x) (k x) (q x) (r x) (code x).2)
    (range_binary' hp) (computableInPolyTime_decoderPayloadWire
    (db.comp (fst enc encNat)) (kb.comp (fst enc encNat)) (qb.comp (fst enc encNat))
    (rb.comp (fst enc encNat)) (hc.snd'.comp (fst enc encNat)) (snd enc encNat))
  have complements := mapWithInput (f := fun x i => 2 * d x + i) indices
    (binary_add' (n.comp (fst enc encNat)) (snd enc encNat))
  exact ((negations.listAppend' (zeroGate.cons' (const []))).listAppend' gates).prod
    ((payload.listAppend'
      (mapWithInput (f := fun x => fieldWire (d x)) indices atField)).listAppend' complements)

private theorem computableInPolyTime_fieldMuxOffset {k h : α → ℕ}
    (hp : ComputableInPolyTime (fun x => 2 ^ k x) enc encNat)
    (hh : ComputableInPolyTime h enc encNat) :
    ComputableInPolyTime (fun x => fieldMuxOffset (k x) (h x)) enc encNat :=
  binary_mul' (const 3) (binary_sub' (binary_sub' hp (const 1)) hh)

private theorem computableInPolyTime_fieldMuxWire {k h : α → ℕ}
    (hk : ComputableInPolyTime k enc encNat)
    (hp : ComputableInPolyTime (fun x => 2 ^ k x) enc encNat)
    (hh : ComputableInPolyTime h enc encNat) :
    ComputableInPolyTime (fun x => fieldMuxWire (k x) (h x)) enc encNat :=
  ite_decide (binary_lt' hh hp)
    (binary_add' (binary_add' (binary_add' (binary_add' hp hk) hk)
      (computableInPolyTime_fieldMuxOffset hp hh)) (const 2)) (binary_sub' hh hp)

private theorem computableInPolyTime_fieldMuxGate {k i : α → ℕ}
    (hk : ComputableInPolyTime k enc encNat)
    (hp : ComputableInPolyTime (fun x => 2 ^ k x) enc encNat)
    (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun x => fieldMuxGate (k x) (i x)) enc encGate := by
  have node := binary_sub' (binary_sub' hp (const 1)) (binary_div' hi (const 3))
  have slot := binary_sub' hk (unary_to_binary.comp (binary_size.comp node))
  have base := binary_add' (binary_add' (binary_add' hp hk) hk)
    (computableInPolyTime_fieldMuxOffset hp node)
  have left := computableInPolyTime_fieldMuxWire hk hp (binary_mul' (const 2) node)
  have right := computableInPolyTime_fieldMuxWire hk hp
    (binary_add' (binary_mul' (const 2) node) (const 1))
  have hg₀ := (const (encOut := encOp) Op.and).prod
    (left.cons' ((binary_add' (binary_add' hp hk) slot).cons' (const [])))
  have hg₁ := (const (encOut := encOp) Op.and).prod
    (right.cons' ((binary_add' hp slot).cons' (const [])))
  have hg₂ := (const (encOut := encOp) Op.or).prod
    (base.cons' ((binary_add' base (const 1)).cons' (const [])))
  have op := binary_mod' hi (const 3)
  exact ite_decide (decide_eq' op (const 0)) hg₀
    (ite_decide (decide_eq' op (const 1)) hg₁ hg₂)

private theorem computableInPolyTime_fieldMuxCode {k : α → ℕ}
    (hk : ComputableInPolyTime k enc encUnary)
    (hp : ComputableInPolyTime (fun x => 2 ^ k x) enc encUnary) :
    ComputableInPolyTime (fun x => fieldMuxCode (k x)) enc encCode := by
  have count := unary_mul' (const 3) (unary_sub' hp (const 1))
  have kb := unary_to_binary.comp hk
  have pb := unary_to_binary.comp hp
  exact (mapWithInput (f := fun x => fieldMuxGate (k x)) (range_binary' count)
    (computableInPolyTime_fieldMuxGate
    (kb.comp (fst enc encNat)) (pb.comp (fst enc encNat)) (snd enc encNat))).prod
      ((computableInPolyTime_fieldMuxWire kb pb (const 1)).cons' (const []))

/-- Generate the single-output code in polynomial time from unary widths and a raw decoder.
The selector has only `2 ^ Nat.clog 2 (3 * (d + 1))` leaves at width `d`, and the construction
does not enumerate the truth table. Circuit syntax need not be checked before compilation. -/
theorem computableInPolyTime_fromDecoderCode {q r : α → ℕ}
    {code : α → List (Op × List ℕ) × List ℕ}
    (hq : ComputableInPolyTime q enc encUnary) (hr : ComputableInPolyTime r enc encUnary)
    (hc : ComputableInPolyTime code enc encCode) :
    ComputableInPolyTime (fun x => fromDecoderCode (q x) (r x) (code x)) enc
      encTruthTable3SATCode := by
  have d := unary_add' (unary_add' (unary_add' (const 5) hq) hr) (length_list' hc.fst')
  have fields := unary_mul' (const 3) (unary_add' d (const 1))
  have k := (unary_clog_const 2).comp fields
  have leaves := unary_pow_clog_const fields 2 2
  have n := unary_mul' (const 2) d
  exact encTruthTable3SATCode_mk_polyTime n
    (Boolean.computableInPolyTime_compCode (unary_to_binary.comp n)
      (computableInPolyTime_fieldMuxCode k leaves)
      (computableInPolyTime_decoderFeedCode d k leaves hq hr hc))

end CompilerCost

section Reduction

open MIP (Succinct3CNFInstance Succinct3SAT encSuccinct3CNF)

private def rejectedDecoder : Succinct3CNFInstance := ⟨0, 1, ([], [])⟩

private theorem rejectedDecoder_not_mem :
    rejectedDecoder ∉ {x | x ∈ Succinct3SAT ∧ 0 < x.labelBits} := by
  rintro ⟨⟨D, hD, _⟩, _⟩
  have hv := (rejectedDecoder.valid_eq_true_iff).mpr ⟨D, hD⟩
  exact (by decide : rejectedDecoder.valid ≠ true) hv

private theorem nil_not_mem_truthTableSuccinct3SAT : [] ∉ truthTableSuccinct3SAT := by
  rintro ⟨x, _, _, hx, _, _, _⟩
  rw [show decTruthTable3SATWord.decode [] = none by decide] at hx
  cases hx

/-- Specialize an accepted truth-table circuit to a multi-output clause decoder. A noncanonical
word or a rejected circuit yields a fixed decoder with missing output wires. -/
def toSuccinctDecoder (w : List Bool) : Succinct3CNFInstance :=
  (decTruthTable3SATWord.decode w).elim rejectedDecoder fun x =>
    if x.parseCircuit.isSome then ⟨x.width, x.width, toDecoderCode x.width x.code⟩
    else rejectedDecoder

/-- Compile a positive-label-width decoder into a truth-table circuit. An invalid decoder or
zero label width yields the empty word, which cannot encode a truth-table circuit. -/
def fromSuccinctDecoder (x : Succinct3CNFInstance) : List Bool :=
  if x.valid && decide (0 < x.labelBits) then
    encTruthTable3SATCode (fromDecoderCode x.clauseBits x.labelBits x.code)
  else []

private theorem mem_decoderCode_iff {q r : ℕ} (D : Circuit signature q (3 * (r + 1))) :
    (⟨q, r, D.code⟩ : Succinct3CNFInstance) ∈ Succinct3SAT ↔
      (SuccinctVerifier.toCNF D).Satisfiable := by
  constructor
  · rintro ⟨C, hC, hs⟩
    exact Circuit.code_injective hC ▸ hs
  · exact fun hs => ⟨D, rfl, hs⟩

/-- Specializing a truth-table word preserves membership on all inputs, including malformed
words. The resulting label width is positive whenever parsing succeeds. -/
theorem mem_toSuccinctDecoder_iff (w : List Bool) :
    toSuccinctDecoder w ∈ {x | x ∈ Succinct3SAT ∧ 0 < x.labelBits} ↔
      w ∈ truthTableSuccinct3SAT := by
  cases hx : decTruthTable3SATWord.decode w with
  | none =>
    rw [toSuccinctDecoder, hx, Option.elim_none]
    refine iff_of_false rejectedDecoder_not_mem ?_
    rintro ⟨x, _, _, hword, _, _, _⟩
    rw [hx] at hword
    cases hword
  | some x =>
    have hmem : w ∈ truthTableSuccinct3SAT ↔
        ∃ C, x.parseCircuit = some C ∧ (SuccinctVerifier.toCNF (toDecoder C)).Satisfiable := by
      rw [mem_truthTableSuccinct3SAT_iff]
      simp only [← decTruthTable3SATWord.decode_eq_some_iff, hx, Option.some.injEq]
      constructor
      · rintro ⟨y, C, rfl, hC, hs⟩
        exact ⟨C, hC, hs⟩
      · rintro ⟨C, hC, hs⟩
        exact ⟨x, C, rfl, hC, hs⟩
    rw [hmem, toSuccinctDecoder, hx, Option.elim_some]
    cases hC : x.parseCircuit with
    | none =>
      refine iff_of_false rejectedDecoder_not_mem ?_
      rintro ⟨C, hf, _⟩
      cases hf
    | some C =>
      have hcode := (TruthTable3SATCode.parseCircuit_eq_some_iff.mp hC).2
      have hp : 0 < x.width := by
        have := TruthTable3SATCode.five_le_width_of_parseCircuit hC
        omega
      simp only [Option.isSome_some, ite_true, Set.mem_ofPred_eq, ← hcode, toDecoderCode_code,
        mem_decoderCode_iff, and_iff_left hp, Option.some.injEq]
      refine ⟨fun hs => ⟨C, rfl, hs⟩, ?_⟩
      rintro ⟨C', h, hs⟩
      exact h ▸ hs

/-- Compiling a raw decoder preserves satisfiability exactly on the positive-label-width
decoder language; failed syntax and width checks do not produce members. -/
theorem mem_fromSuccinctDecoder_iff (x : Succinct3CNFInstance) :
    fromSuccinctDecoder x ∈ truthTableSuccinct3SAT ↔
      x ∈ {x | x ∈ Succinct3SAT ∧ 0 < x.labelBits} := by
  by_cases h : (x.valid && decide (0 < x.labelBits)) = true
  · obtain ⟨hv, hp⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨D, hD⟩ := x.valid_eq_true_iff.mp hv
    have hx : (⟨x.clauseBits, x.labelBits, D.code⟩ : Succinct3CNFInstance) = x := by
      rw [hD]
    change _ ↔ x ∈ Succinct3SAT ∧ 0 < x.labelBits
    rw [fromSuccinctDecoder, ite_eq_left h, ← hD, mem_fromDecoderCode_iff,
      ← mem_decoderCode_iff, hx]
    simp [of_decide_eq_true hp]
  · rw [fromSuccinctDecoder, ite_eq_right h]
    refine iff_of_false nil_not_mem_truthTableSuccinct3SAT ?_
    rintro ⟨⟨D, hD, _⟩, hp⟩
    exact h (Bool.and_eq_true_iff.mpr ⟨x.valid_eq_true_iff.mpr ⟨D, hD⟩, decide_eq_true hp⟩)

open ComputableInPolyTime in
/-- The strict word parser and field specialization give a polynomial-time many-one reduction
from the padded truth-table language to the positive-label-width decoder problem. -/
theorem polyTimeReducible_toSuccinctDecoder :
    PolyTimeReducible encBits encSuccinct3CNF truthTableSuccinct3SAT
      {x | x ∈ Succinct3SAT ∧ 0 < x.labelBits} := by
  refine ⟨toSuccinctDecoder, ?_, fun w => (mem_toSuccinctDecoder_iff w).symm⟩
  have hd := TruthTable3SATCode.computableInPolyTime_width
  have h := MIP.encSuccinct3CNF_mk_polyTime hd hd computableInPolyTime_toDecoderCode
  have hg := TruthTable3SATCode.computableInPolyTime_parseCircuit_isSome.ite h
    (const rejectedDecoder)
  exact decTruthTable3SATWord.computable.optionElimWithInput
    (body := fun _ x => if x.parseCircuit.isSome then
      ⟨x.width, x.width, toDecoderCode x.width x.code⟩ else rejectedDecoder)
    (const rejectedDecoder) (hg.comp (snd encBits encTruthTable3SATCode))

open ComputableInPolyTime in
/-- Syntax checking and the field-selection compiler give a polynomial-time many-one reduction
from the positive-label-width decoder problem to the padded truth-table language. -/
theorem polyTimeReducible_fromSuccinctDecoder :
    PolyTimeReducible encSuccinct3CNF encBits {x | x ∈ Succinct3SAT ∧ 0 < x.labelBits}
      truthTableSuccinct3SAT := by
  refine ⟨fromSuccinctDecoder, ?_, fun x => (mem_fromSuccinctDecoder_iff x).symm⟩
  have hr := MIP.encSuccinct3CNF_labelBits_polyTime id'
  have hguard := MIP.Succinct3CNFInstance.computableInPolyTime_valid.bool_and'
    (unary_lt' (const 0) hr)
  have h := computableInPolyTime_fromDecoderCode (MIP.encSuccinct3CNF_clauseBits_polyTime id')
    hr (MIP.encSuccinct3CNF_code_polyTime id')
  exact hguard.ite (h.of_enc_eq fun _ => rfl) (const [])

-- A malformed word and its rejected decoder give the same rejecting branch in both directions.
private example :
    toSuccinctDecoder [] = rejectedDecoder ∧ fromSuccinctDecoder rejectedDecoder = [] :=
  ⟨rfl, by decide⟩

end Reduction

end TruthTable3SAT

private example : (TruthTable3SATCode.mk 10 ([(.not, [0])], [10])).parseCircuit.isSome = true := by
  decide

private example :
    (TruthTable3SATCode.mk 11 ([(.not, [0])], [11])).parseCircuit.isSome = false := by decide

private example :
    (TruthTable3SATCode.mk 10 ([(.const true, [])], [10])).parseCircuit.isSome = false := by decide

private example :
    (TruthTable3SATCode.mk 10 ([(.not, [10])], [10])).parseCircuit.isSome = false := by decide

private example :
    (TruthTable3SATCode.mk 10 ([(.not, [0])], [0])).parseCircuit.isSome = false := by decide

end Cslib.Complexity
