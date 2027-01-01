/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
-- Uses the private bank names, clock guards, and write-block equivalence.
import all CslibFrontier.Computability.Complexity.Problems.G3.Clock
-- Uses the private selector layout, semantic constructor, and winning-game proof.
import all CslibFrontier.Computability.Complexity.Problems.G3.Game
-- Uses the private paced views, transition rows, and work-window compiler.
import all CslibFrontier.Computability.Complexity.Problems.G3.MachineRows
import CslibFrontier.Computability.Complexity.Problems.G3
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.BitString.Block
import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.GroupTheory.Perm.Fin
import CslibFrontier.Logics.Propositional.CNF.ThreeCNF
import CslibFrontier.Logics.Propositional.DNF.Encoding
import Mathlib.Data.List.Range
import Mathlib.Tactic.FinCases

/-!
# Binary names and framing for the G3 writer

Unary counters locate a bank bit, a clause, or a split link. The output uses binary variable names
and the existing framed encoding of game positions.

## Main results

`position_logSpace` assembles the five field writers into a writer for an instance.

## References

* [Stockmeyer and Chandra, *Provably Difficult Combinatorial Games*][StockmeyerChandra1979]
-/

-- This companion module shares implementation details, not a public API.
set_option linter.privateModule false

/-!
## Binary framing from bounded local emitters

Each outer index emits a bounded number of terms, possibly none. Each term contains
at most twelve literals. The emitters name variables with unary counters internally;
the outgoing framed formula contains binary names.
-/

namespace Cslib.Complexity.G3Framing

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInLogSpace

variable {α : Type}

private def emitDNF (outer : α → ℕ) (terms : α × ℕ → ℕ) (size : (α × ℕ) × ℕ → ℕ)
    (name : ((α × ℕ) × ℕ) × ℕ → ℕ) (polarity : ((α × ℕ) × ℕ) × ℕ → Bool) (x : α) : DNF ℕ :=
  (List.range (outer x)).flatMap fun i =>
    (List.range (terms (x, i))).map fun j =>
      (List.range (size ((x, i), j))).map fun k =>
        (name (((x, i), j), k), polarity (((x, i), j), k))

/-- Input paired with a unary outer emitter index. -/
private abbrev encChunk (enc : α ↪ List Bool) := encProd enc encUnary

/-- Input paired with its unary emitter and term indices. -/
private abbrev encTermIndex (enc : α ↪ List Bool) := encProd (encChunk enc) encUnary

/-- Input paired with its unary emitter, term, and literal indices. -/
private abbrev encLiteralIndex (enc : α ↪ List Bool) := encProd (encTermIndex enc) encUnary

private theorem emitDNF_logSpace {enc : α ↪ List Bool} {outer : α → ℕ}
    {terms : α × ℕ → ℕ} {size : (α × ℕ) × ℕ → ℕ}
    {name : ((α × ℕ) × ℕ) × ℕ → ℕ} {polarity : ((α × ℕ) × ℕ) × ℕ → Bool}
    (houter : ComputableInLogSpace outer enc encUnary)
    (hterms : ComputableInLogSpace terms (encChunk enc) encUnary)
    (hsize : ComputableInLogSpace size (encTermIndex enc) encUnary)
    (hname : ComputableInLogSpace name (encLiteralIndex enc) encUnary)
    (hpolarity : ComputableInLogSpace polarity (encLiteralIndex enc) encBool)
    (bound : ℕ) (hbound : ∀ i, terms i ≤ bound) (hwidth : ∀ j, size j ≤ 12) :
    ComputableInLogSpace (emitDNF outer terms size name polarity) enc (encDNFOver encNat) := by
  have hliteral := hname.unaryToBinary.pair hpolarity
  have hterm := map_range_of_le 12 hsize hwidth hliteral
  have hchunk := map_range_of_le bound hterms hbound hterm
  exact flatMap_range_of_logSpace houter hchunk

private theorem position_logSpace {enc : α ↪ List Bool} {turn : α → Bool}
    {first second : α → List Bool} {firstLoses secondLoses : α → DNF ℕ}
    (hturn : ComputableInLogSpace turn enc encBool)
    (hfirst : ComputableInLogSpace first enc encBits)
    (hsecond : ComputableInLogSpace second enc encBits)
    (hfirstLoses : ComputableInLogSpace firstLoses enc (encDNFOver encNat))
    (hsecondLoses : ComputableInLogSpace secondLoses enc (encDNFOver encNat)) :
    ComputableInLogSpace (fun x => {
      secondToMove := turn x
      firstBits := first x
      secondBits := second x
      firstLoses := firstLoses x
      secondLoses := secondLoses x }) enc encG3Binary :=
  (hturn.pair (hfirst.pair (hsecond.pair (hfirstLoses.pair hsecondLoses)))).congr fun x => by
    rw [encG3Binary_apply]

private theorem length_binaryDNF_le (formula : DNF ℕ) {width maxName : ℕ}
    (hwidth : ∀ t ∈ formula, t.length ≤ width)
    (hname : ∀ t ∈ formula, ∀ l ∈ t, l.1 ≤ maxName) :
    (encDNFOver encNat formula).length ≤
      formula.length * (2 * (width * (4 * (Nat.log2 maxName + 1) + 5)) + 1) := by
  apply length_encList_le
  intro t ht
  calc
    (encTermOver encNat t).length ≤ t.length * (2 * (2 * (Nat.log2 maxName + 1) + 2) + 1) := by
      apply length_encList_le
      intro l hl
      have h := length_encNat_le_log2 (hname t ht l hl)
      simp only [length_encProd, encBool_apply, List.length_singleton]
      omega
    _ ≤ width * (2 * (2 * (Nat.log2 maxName + 1) + 2) + 1) :=
      Nat.mul_le_mul_right _ (hwidth t ht)
    _ = _ := by ring

private theorem length_position (p : G3Instance) :
    (encG3Binary p).length = 6 + 2 * p.firstBits.length + 2 * p.secondBits.length +
      2 * (encDNFOver encNat p.firstLoses).length + (encDNFOver encNat p.secondLoses).length := by
  simp only [encG3Binary_apply, encG3BinaryFields, length_encProd, encBool_apply, encBits_apply,
    List.length_singleton]
  omega

private theorem length_valid_position_le (p : G3Instance) (hp : p.Valid) :
    let bits := p.firstBits.length + p.secondBits.length
    (encG3Binary p).length ≤ 6 + 2 * bits +
      (2 * p.firstLoses.length + p.secondLoses.length) *
        (2 * (12 * (4 * (Nat.log2 bits + 1) + 5)) + 1) := by
  let bits := p.firstBits.length + p.secondBits.length
  let valid (f : DNF ℕ) :=
    !f.isEmpty && f.all fun t =>
      !t.isEmpty && decide (t.length ≤ 12) && t.all (fun l => decide (l.1 < bits))
  change valid p.firstLoses = true ∧ valid p.secondLoses = true at hp
  let cost := 2 * (12 * (4 * (Nat.log2 bits + 1) + 5)) + 1
  have size (f : DNF ℕ) (hf : valid f = true) : (encDNFOver encNat f).length ≤ f.length * cost := by
    simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hf
    exact length_binaryDNF_le f (fun t ht => (hf.2 t ht).1.2)
      (fun t ht l hl => ((hf.2 t ht).2 l hl).le)
  have hfirst := Nat.mul_le_mul_left 2 (size p.firstLoses hp.1)
  have hsecond := size p.secondLoses hp.2
  rw [length_position]
  change 6 + 2 * p.firstBits.length + 2 * p.secondBits.length + _ + _ ≤
    6 + 2 * bits + (2 * p.firstLoses.length + p.secondLoses.length) * cost
  rw [Nat.add_mul, Nat.mul_assoc]
  dsimp only [bits]
  omega

variable {V : Type*}

private def splitChunk (fresh : ℕ → V) (start : ℕ) (carry : Literal V) (rest : Clause V)
    (i : ℕ) : Clause V :=
  (if i = 0 then carry else (fresh (start + i - 1), false)) ::
    (rest[i]?.toList ++
      if i + 2 < rest.length then [(fresh (start + i), true)] else rest[i + 1]?.toList)

private theorem splitChunk_succ (fresh : ℕ → V) (start : ℕ) (carry b : Literal V)
    (rest : Clause V) (i : ℕ) :
    splitChunk fresh start carry (b :: rest) (i + 1) =
      splitChunk fresh (start + 1) (fresh start, false) rest i := by
  have hsize : i + 1 + 2 < (b :: rest).length ↔ i + 2 < rest.length := by
    simp only [List.length_cons]
    omega
  have hnext : start + (i + 1) = start + 1 + i := by omega
  simp only [splitChunk, Nat.succ_ne_zero, ite_false, List.getElem?_cons_succ, hsize, hnext]
  cases i <;> simp

private theorem splitChunk_zero_short (fresh : ℕ → V) (start : ℕ) (carry : Literal V)
    (rest : Clause V) (h : rest.length ≤ 2) :
    splitChunk fresh start carry rest 0 = carry :: rest := by
  match rest with
  | [] | [_] | [_, _] => simp [splitChunk]
  | _ :: _ :: _ :: _ =>
    simp only [List.length_cons] at h
    omega

private theorem getElem?_splitAux (fresh : ℕ → V) (start : ℕ) (carry : Literal V)
    (rest : Clause V) (i : ℕ) (hi : i < max 1 (rest.length - 1)) :
    (Clause.splitAux fresh start carry rest)[i]? = some (splitChunk fresh start carry rest i) := by
  fun_induction Clause.splitAux fresh start carry rest generalizing i with
  | case1 start carry b c d rest ih =>
    cases i with
    | zero => simp [splitChunk]
    | succ i =>
      have hs : i < max 1 ((c :: d :: rest).length - 1) := by
        simp only [List.length_cons] at hi ⊢
        omega
      rw [List.getElem?_cons_succ, ih i hs, splitChunk_succ]
  | case2 start carry rest hrest =>
    have hshort : rest.length ≤ 2 := by
      match rest with
      | [] | [_] | [_, _] => simp
      | b :: c :: d :: ds => exact (hrest b c d ds rfl).elim
    have hzero : i = 0 := by omega
    subst i
    rw [splitChunk_zero_short _ _ _ _ hshort]
    rfl

private def indexedSplit (fresh : ℕ → V) (start : ℕ) (c : Clause V) (i : ℕ) : Clause V :=
  match c with
  | [] => []
  | carry :: rest => splitChunk fresh start carry rest i

private theorem getElem?_split3 (fresh : ℕ → V) (start : ℕ) (c : Clause V) (i : ℕ)
    (hi : i < max 1 (c.length - 2)) :
    (Clause.split3 fresh start c)[i]? = some (indexedSplit fresh start c i) := by
  cases c with
  | nil =>
    have hzero : i = 0 := by simpa using hi
    subst i
    rfl
  | cons carry rest =>
    apply getElem?_splitAux
    simp only [List.length_cons] at hi
    omega

end Cslib.Complexity.G3Framing

/-!
## Counter addresses for the successor formula

For a fixed alternating machine, the row count is constant. The input length
and bounded tape radius determine the core length, row stride and bank length.
Once the selector clause has been skipped, quotient and remainder address a
row and a slot without constructing any of their clauses.
-/

namespace Turing.MultiTapeATM.G3NativeIndex

open Cslib.Complexity.G3SuccessorCompiler (BankLength RawCount RawWidth Table rawFormula)
open Cslib.Complexity.G3BankLayout (BankSize FormulaBit compactName bankNumbering_core
  bankNumbering_selector bankNumbering_split)
open Cslib.Complexity.G3IndexedRow (Stride guardedGridClause)
open Cslib.Complexity Cslib.Logic.PL
open G3NativeGame (Budget ChecksPerRow CoreLength RowCount)
open MultiTapeTM ComputableInLogSpace

variable {k : ℕ} {State : Type} [Fintype State]
variable (atm : MultiTapeATM k Bool State) (c d : ℕ)

private def radius (c d : ℕ) (word : List Bool) : ℕ := 4 * (c * word.length + d)

private theorem radius_logSpace : ComputableInLogSpace (radius c d) encBits encUnary :=
  (const 4).unaryMul (((const c).unaryMul bitsLength).unaryAdd (.const d))

private theorem cellCount_logSpace :
    ComputableInLogSpace (fun word => 2 * radius c d word + 1) encBits encUnary :=
  ((const 2).unaryMul (radius_logSpace c d)).unaryAdd (.const 1)

private theorem coreLength_logSpace :
    ComputableInLogSpace (fun word => CoreLength k (radius c d word) word.length State)
      encBits encUnary :=
  let inputPositions := bitsLength.unaryAdd (.const 2)
  let tapeBits := (const k).unaryMul ((cellCount_logSpace c d).unaryMul (.const 2))
  (const 1).unaryAdd ((const (Fintype.card (Option State))).unaryAdd
    ((const (Fintype.card OutputSummary)).unaryAdd (inputPositions.unaryAdd tapeBits)))

private theorem stride_logSpace :
    ComputableInLogSpace (fun word => ChecksPerRow k (radius c d word) word.length State)
      encBits encUnary :=
  let header := G3NativeCompiler.HeaderSize State
  let inputPositions := bitsLength.unaryAdd (.const 2)
  let tapeWrites := (const k).unaryMul ((cellCount_logSpace c d).unaryMul (.const (2 * 2)))
  (const header).unaryAdd ((const (header * 2)).unaryAdd (inputPositions.unaryAdd
    ((inputPositions.unaryMul (.const 4)).unaryAdd ((const (k * 2)).unaryAdd tapeWrites))))

private theorem rawCount_logSpace :
    ComputableInLogSpace (fun word =>
      RawCount (RowCount atm) (ChecksPerRow k (radius c d word) word.length State))
      encBits encUnary :=
  (const 1).unaryAdd
    ((const (RowCount atm)).unaryMul (stride_logSpace (k := k) (State := State) c d))

private theorem budget_logSpace :
    ComputableInLogSpace (fun word => Budget atm word (radius c d word)) encBits encUnary :=
  (coreLength_logSpace (k := k) (State := State) c d).unaryAdd
    ((const (RowCount atm)).unaryAdd ((rawCount_logSpace atm c d).unaryMul
      (.const (RawWidth (RowCount atm)))))

private theorem playerBitCount_logSpace :
    ComputableInLogSpace (fun word => 4 * (Budget atm word (radius c d word) + 1))
      encBits encUnary :=
  (const 4).unaryMul ((budget_logSpace atm c d).unaryAdd (.const 1))

private def tableRow (stride index : ℕ) : ℕ := (index - 1) / stride

private def tableSlot (stride index : ℕ) : ℕ := (index - 1) % stride

private theorem tableRow_logSpace :
    ComputableInLogSpace (fun p : List Bool × ℕ =>
      tableRow (ChecksPerRow k (radius c d p.1) p.1.length State) p.2)
      (encProd encBits encUnary) encUnary :=
  ((snd encBits encUnary).unarySub (.const 1)).unaryDiv
    ((stride_logSpace (k := k) (State := State) c d).comp' (fst encBits encUnary))

private theorem tableSlot_logSpace :
    ComputableInLogSpace (fun p : List Bool × ℕ =>
      tableSlot (ChecksPerRow k (radius c d p.1) p.1.length State) p.2)
      (encProd encBits encUnary) encUnary :=
  ((snd encBits encUnary).unarySub (.const 1)).unaryMod
    ((stride_logSpace (k := k) (State := State) c d).comp' (fst encBits encUnary))

private theorem address_guardedGrid {rows stride : ℕ} (i : Fin (rows * stride)) :
    (finProdFinEquiv.symm i).1.val = tableRow stride (i.val + 1) ∧
      (finProdFinEquiv.symm i).2.val = tableSlot stride (i.val + 1) := by
  change i.val / stride = (i.val + 1 - 1) / stride ∧ i.val % stride = (i.val + 1 - 1) % stride
  rw [Nat.add_sub_cancel]
  exact ⟨rfl, rfl⟩

private theorem rawFormula_getElem?_zero {core rows stride : ℕ} (table : Table core rows stride) :
    (rawFormula table)[0]? = some (List.ofFn fun i : Fin rows => (Sum.inr i, true)) := by
  simp only [rawFormula, CNF.atLeastOne, List.singleton_append, List.getElem?_cons_zero,
    List.map_ofFn]
  rfl

private theorem rawFormula_getElem?_grid {core rows stride : ℕ} (table : Table core rows stride)
    (i : Fin (rows * stride)) :
    (rawFormula table)[i.val + 1]? =
      some ((Sum.inr (finProdFinEquiv.symm i).1, false) ::
        (table (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2).relabel Sum.inl) := by
  simp only [rawFormula, CNF.atLeastOne, List.singleton_append, List.getElem?_cons_succ,
    List.getElem?_ofFn, dite_eq_left i.isLt, guardedGridClause]

private def splitIndex (core rows width q i : ℕ) : ℕ :=
  core + (rows + (i + width * q))

private theorem splitIndex_logSpace {α : Type} {enc : α ↪ List Bool}
    {core q i : α → ℕ} (rows width : ℕ)
    (hcore : ComputableInLogSpace core enc encUnary)
    (hq : ComputableInLogSpace q enc encUnary)
    (hi : ComputableInLogSpace i enc encUnary) :
    ComputableInLogSpace (fun x => splitIndex (core x) rows width (q x) (i x)) enc encUnary :=
  hcore.unaryAdd ((const rows).unaryAdd (hi.unaryAdd ((const width).unaryMul hq)))

private def bankName (size : ℕ) (owner : Bool) (i : ℕ) : ℕ :=
  (if owner then 6 * (size + 1) else 0) + 2 * i

private theorem guardVar_name {r : ℕ} (second : Bool) (v : Fin (r + 1) ⊕ Fin (r + 1)) :
    Cslib.Complexity.G3ClockPosition.varIndex (Cslib.Complexity.G3WriteBlock.guardVar second v) =
      v.elim (fun i => bankName (r + 1) (!second) i.val)
        (fun i => bankName (r + 1) second i.val) := by
  rw [Cslib.Complexity.G3ClockPosition.varIndex_eq]
  cases second <;> cases v <;>
    simp only [Cslib.Complexity.G3WriteBlock.guardVar, Cslib.Complexity.G3WriteBlock.bankIndex,
      bankName, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true,
      Sum.elim_inl, Sum.elim_inr, Bool.cond_false, Bool.cond_true,
      Nat.add_zero, Nat.zero_add] <;> omega

private theorem bankName_logSpace {α : Type} {enc : α ↪ List Bool}
    {size index : α → ℕ} {owner : α → Bool}
    (hsize : ComputableInLogSpace size enc encUnary)
    (howner : ComputableInLogSpace owner enc encBool)
    (hindex : ComputableInLogSpace index enc encUnary) :
    ComputableInLogSpace (fun x => bankName (size x) (owner x) (index x)) enc encUnary :=
  (howner.ite ((const 6).unaryMul (hsize.unaryAdd (.const 1))) (.const 0)).unaryAdd
    ((const 2).unaryMul hindex)

private def shiftedIndex (d : SignType) (j : ℕ) : ℕ :=
  match d with
  | .neg => j - 1
  | .zero => j
  | .pos => j + 1

private theorem shiftedIndex_logSpace {α : Type} {enc : α ↪ List Bool}
    (d : SignType) {j : α → ℕ} (hj : ComputableInLogSpace j enc encUnary) :
    ComputableInLogSpace (fun x => shiftedIndex d (j x)) enc encUnary := by
  cases d
  · exact hj
  · exact hj.unarySub (.const 1)
  · exact hj.unaryAdd (.const 1)

private def inWorkWindow (d : SignType) (r j : ℕ) : Prop :=
  (d ≠ .neg ∨ 0 < j) ∧ shiftedIndex d j < 2 * r + 1

private instance (d : SignType) (r j : ℕ) : Decidable (inWorkWindow d r j) :=
  inferInstanceAs (Decidable ((d ≠ .neg ∨ 0 < j) ∧ shiftedIndex d j < 2 * r + 1))

private theorem inWorkWindow_iff (d : SignType) (r j : ℕ) :
    inWorkWindow d r j ↔ -(r : ℤ) ≤ (j : ℤ) - r + (d : ℤ) ∧
      (j : ℤ) - r + (d : ℤ) ≤ (r : ℤ) := by
  cases d <;> simp [inWorkWindow, shiftedIndex] <;> omega

private theorem shiftedIndex_cast (d : SignType) (r j : ℕ) (h : inWorkWindow d r j) :
    (((r : ℤ) + ((j : ℤ) - r + (d : ℤ))).toNat) = shiftedIndex d j := by
  have hl := ((inWorkWindow_iff d r j).mp h).1
  cases d <;>
    simp only [shiftedIndex, SignType.coe_zero, SignType.coe_neg_one, SignType.coe_one] <;> omega

private theorem offsetSlot_map_val (d : SignType) (r j : ℕ) :
    (G3TapeWindow.offsetSlot r ((j : ℤ) - r + (d : ℤ))).map Fin.val =
      if inWorkWindow d r j then some (shiftedIndex d j) else none := by
  by_cases h : inWorkWindow d r j
  · rw [G3TapeWindow.offsetSlot, dite_eq_left ((inWorkWindow_iff d r j).mp h), ite_eq_left h,
      Option.map_some]
    exact congrArg some (shiftedIndex_cast d r j h)
  · have hn := mt ((inWorkWindow_iff d r j).mpr) h
    rw [G3TapeWindow.offsetSlot, dite_eq_right hn, ite_eq_right h, Option.map_none]

private theorem inWorkWindow_logSpace {α : Type} {enc : α ↪ List Bool}
    (d : SignType) {r j : α → ℕ} (hr : ComputableInLogSpace r enc encUnary)
    (hj : ComputableInLogSpace j enc encUnary) :
    ComputableInLogSpace (fun x => decide (inWorkWindow d (r x) (j x))) enc encBool := by
  have hcells := ((const 2).unaryMul hr).unaryAdd (.const 1)
  have hlt := (shiftedIndex_logSpace d hj).unaryLt hcells
  have hpositive := (const (encIn := enc) (encMid := encUnary) 0).unaryLt hj
  have hstart := (const (encIn := enc) (encMid := encBool) (decide (d ≠ .neg))).bool_or hpositive
  refine (hstart.bool_and hlt).congr_fun fun x => Bool.eq_iff_iff.mpr ?_
  rw [decide_eq_true_eq]
  simp only [inWorkWindow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]

private def writesHere (d : SignType) (r j : ℕ) : Prop :=
  inWorkWindow d r j ∧ shiftedIndex d j = r

private instance (d : SignType) (r j : ℕ) : Decidable (writesHere d r j) :=
  inferInstanceAs (Decidable (inWorkWindow d r j ∧ shiftedIndex d j = r))

private theorem writesHere_iff (d : SignType) (r j : ℕ) :
    writesHere d r j ↔ (j : ℤ) - r + (d : ℤ) = 0 := by
  constructor
  · intro ⟨hb, he⟩
    have hl := ((inWorkWindow_iff d r j).mp hb).1
    have hv := (shiftedIndex_cast d r j hb).trans he
    omega
  · intro hz
    have hb := (inWorkWindow_iff d r j).mpr (by rw [hz]; omega)
    refine ⟨hb, (shiftedIndex_cast d r j hb).symm.trans ?_⟩
    have hs : (r : ℤ) + ((j : ℤ) - r + (d : ℤ)) = r := by omega
    rw [hs, Int.toNat_natCast]

private theorem writesHere_logSpace {α : Type} {enc : α ↪ List Bool}
    (d : SignType) {r j : α → ℕ} (hr : ComputableInLogSpace r enc encUnary)
    (hj : ComputableInLogSpace j enc encUnary) :
    ComputableInLogSpace (fun x => decide (writesHere d (r x) (j x))) enc encBool := by
  have he := (shiftedIndex_logSpace d hj).unaryEq hr
  refine ((inWorkWindow_logSpace d hr hj).bool_and he).congr_fun fun x => Bool.eq_iff_iff.mpr ?_
  rw [decide_eq_true_eq]
  simp only [writesHere, Bool.and_eq_true, decide_eq_true_eq]

open Cslib.Complexity.G3IndexedRow (candidate markerSourceAt)

private theorem candidate_logSpace {α : Type} {enc : α ↪ List Bool}
    {j : α → ℕ} (hj : ComputableInLogSpace j enc encUnary) (i : Fin 3) :
    ComputableInLogSpace (fun x => candidate (j x) i) enc encUnary := by
  by_cases h0 : i.val = 0
  · simpa only [candidate, ite_eq_left h0] using hj.unarySub (.const 1)
  · by_cases h1 : i.val = 1
    · simpa only [candidate, ite_eq_right h0, ite_eq_left h1] using hj
    · simpa only [candidate, ite_eq_right h0, ite_eq_right h1] using hj.unaryAdd (.const 1)

private def markerSourceExists (d : SignType) (n j : ℕ) (i : Fin 3) : Prop :=
  candidate j i < n + 2 ∧ moveInputPosNat n (candidate j i) d = j

private instance (d : SignType) (n j : ℕ) (i : Fin 3) : Decidable (markerSourceExists d n j i) :=
  inferInstanceAs (Decidable (candidate j i < n + 2 ∧ moveInputPosNat n (candidate j i) d = j))

private theorem markerSourceAt_map_val {n : ℕ} (d : SignType) (j : Fin (n + 2)) (i : Fin 3) :
    (markerSourceAt d j i).map Fin.val =
      if markerSourceExists d n j.val i then some (candidate j.val i) else none := by
  by_cases hb : markerSourceExists d n j.val i
  · have hc : candidate j.val i < n + 2 ∧ moveInputPosNat n (candidate j.val i) d = j.val := hb
    rw [markerSourceAt, dite_eq_left hc, ite_eq_left hb, Option.map_some]
  · have hc : ¬ (candidate j.val i < n + 2 ∧ moveInputPosNat n (candidate j.val i) d = j.val) := hb
    rw [markerSourceAt, dite_eq_right hc, ite_eq_right hb, Option.map_none]

private theorem markerSourceExists_logSpace (d : SignType) (i : Fin 3) :
    ComputableInLogSpace (fun p : List Bool × ℕ => decide (markerSourceExists d p.1.length p.2 i))
      (encProd encBits encUnary) encBool := by
  have hw := fst encBits encUnary
  have hj := snd encBits encUnary
  have hcandidate := candidate_logSpace hj i
  have hbounded := hcandidate.unaryLt ((bitsLength.comp' hw).unaryAdd (.const 2))
  have hmoved := (G3SuccessorClause.moveInputPosNat_logSpace d).comp' (hw.pair hcandidate)
  refine (hbounded.bool_and (hmoved.unaryEq hj)).congr_fun fun p => Bool.eq_iff_iff.mpr ?_
  rw [decide_eq_true_eq]
  simp only [markerSourceExists, Bool.and_eq_true, decide_eq_true_eq]

private theorem differentInput_logSpace (expected : Option Bool) :
    ComputableInLogSpace (fun p : List Bool × ℕ => decide (inputAt p.1 p.2 ≠ expected))
      (encProd encBits encUnary) encBool :=
  (of_finite (encIn := encSilentOption encBool) (fun symbol => decide (symbol ≠ expected))).comp'
    G3SuccessorClause.inputAt_logSpace

open G3TapeWindow (CoreBit coreVal snapshot capture workBit)

/-- Exactly the state, output-summary, and input-head bits start set in the active bank. -/
private def initialCoreBit (atm : MultiTapeATM k Bool State) {r n : ℕ} :
    Fin 3 → CoreBit k r n State :=
  Fin.cases (.state (some atm.toPTM.toNTM.q₀))
    (Fin.cases (.output .empty) fun _ => .input 1)

private noncomputable def initialName (i : Fin 3) : ℕ :=
  (CoreBit.numbering k 0 0 State (initialCoreBit atm i)).val

private theorem initialName_eq (r n : ℕ) (i : Fin 3) :
    initialName atm i = (CoreBit.numbering k r n State (initialCoreBit atm i)).val := by
  fin_cases i <;> rfl

private theorem initialName_lt (r n : ℕ) (i : Fin 3) :
    initialName atm i < CoreLength k r n State := by
  rw [initialName_eq atm r n i]
  exact (CoreBit.numbering k r n State (initialCoreBit atm i)).isLt

omit [Fintype State] in
private theorem coreVal_start_iff [DecidableEq State] (word : List Bool) (r : ℕ)
    (b : CoreBit k r word.length State) :
    coreVal false (snapshot r (G3PacedViews.start atm word).view) b = true ↔
      ∃ i, b = initialCoreBit atm i := by
  have hbits : (∃ i : Fin 3, b = initialCoreBit atm i) ↔
      b = .state (some atm.toPTM.toNTM.q₀) ∨ b = .output .empty ∨ b = .input 1 := by
    rw [Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_one]
    rfl
  rw [hbits]
  cases b <;> simp [coreVal, snapshot, G3PacedViews.start, MultiTapeNTM.initView,
    FiniteCfg.init, capture, Cslib.Turing.BiTape.read_nil, workBit, OutputSummary.ofList, eq_comm,
    Fin.ext_iff]

private theorem initialBit_logSpace {α : Type} {enc : α ↪ List Bool}
    {i : α → ℕ} (hi : ComputableInLogSpace i enc encUnary) :
    ComputableInLogSpace (fun x => decide (∃ j, i x = initialName atm j)) enc encBool := by
  have h₀ := hi.unaryEq (.const (initialName atm 0))
  have h₁ := hi.unaryEq (.const (initialName atm 1))
  have h₂ := hi.unaryEq (.const (initialName atm 2))
  refine (h₀.bool_or (h₁.bool_or h₂)).congr_fun fun x => Bool.eq_iff_iff.mpr ?_
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  rw [Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_one]
  rfl

open G3NativeGame (initialBank core)
open Cslib.Complexity.G3BankLayout (bankNumbering bankNumbering_core bankNumbering_selector
  bankNumbering_split)

private theorem initialBank_iff [DecidableEq State] (word : List Bool) (r : ℕ)
    (i : Fin (Budget atm word r)) :
    initialBank atm word r i = true ↔ ∃ j, i.val = initialName atm j := by
  let e := bankNumbering (core := CoreLength k r word.length State) (selectors := RowCount atm)
    (count := RawCount (RowCount atm) (ChecksPerRow k r word.length State))
    (width := RawWidth (RowCount atm))
  obtain ⟨slot, rfl⟩ := e.surjective i
  change (match e.symm (e slot) with
    | .inl j => core word r (G3PacedViews.start atm word) j
    | .inr _ => false) = true ↔ ∃ j, (e slot).val = initialName atm j
  rw [Equiv.symm_apply_apply]
  rcases slot with a | b | ⟨q, j⟩
  · let number := CoreBit.numbering k r word.length State
    change coreVal false (snapshot r (G3PacedViews.start atm word).view) (number.symm a) =
      true ↔ ∃ j, a.val = initialName atm j
    rw [coreVal_start_iff]
    exact exists_congr fun j => by
      rw [Equiv.symm_apply_eq, Fin.ext_iff, initialName_eq atm r word.length]
  · change false = true ↔ ∃ j, (e (.inr (.inl b))).val = initialName atm j
    simp only [e, bankNumbering_selector, Bool.false_eq_true, false_iff]
    rintro ⟨j, hj⟩
    have := initialName_lt atm r word.length j
    omega
  · change false = true ↔ ∃ z, (e (.inr (.inr (q, j)))).val = initialName atm z
    simp only [e, bankNumbering_split, Bool.false_eq_true, false_iff]
    rintro ⟨z, hz⟩
    have := initialName_lt atm r word.length z
    omega

private noncomputable def initialPhysicalBit (size i : ℕ) : Bool :=
  if size + 1 ≤ i / 2 then decide (∃ j, i / 2 - (size + 1) = initialName atm j) else false

private theorem initialPhysicalBit_logSpace :
    ComputableInLogSpace (fun p : List Bool × ℕ =>
      initialPhysicalBit atm (Budget atm p.1 (radius c d p.1)) p.2)
      (encProd encBits encUnary) encBool := by
  have hstart := ((budget_logSpace atm c d).comp' (fst encBits encUnary)).unaryAdd (.const 1)
  have hpair := (snd encBits encUnary).unaryDiv (.const 2)
  exact ite_decide (hstart.unaryLe hpair)
    (initialBit_logSpace atm (hpair.unarySub hstart)) (.const false)

private theorem initialSecondBits_logSpace :
    ComputableInLogSpace (fun word =>
      (List.range (4 * (Budget atm word (radius c d word) + 1))).map
        (initialPhysicalBit atm (Budget atm word (radius c d word)))) encBits encBits :=
  (playerBitCount_logSpace atm c d).mapToBits_range (initialPhysicalBit_logSpace atm c d)

private theorem initialData_iff [DecidableEq State] (word : List Bool) (r m : ℕ)
    (hm : Budget atm word r = m + 1) (j : Cslib.Complexity.G3Clock.Index (2 * m + 1)) :
    G3WriteBlock.initialData (initialBank atm word r ∘ Fin.cast hm.symm) j =
      if m + 2 ≤ j.val then decide (∃ i, j.val - (m + 2) = initialName atm i) else false := by
  by_cases hlo : m + 2 ≤ j.val
  · rw [ite_eq_left hlo, G3WriteBlock.initialData]
    by_cases hhi : j.val < 2 * m + 3
    · rw [dite_eq_left ⟨hlo, hhi⟩]
      apply Bool.eq_iff_iff.mpr
      simp only [Function.comp_apply, initialBank_iff, Fin.val_cast, decide_eq_true_eq]
    · rw [dite_eq_right (fun h => hhi h.2)]
      symm
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨i, hi⟩ := of_decide_eq_true h
      have hcore : CoreLength k r word.length State ≤ Budget atm word r := Nat.le_add_right _ _
      have hb := (initialName_lt atm r word.length i).trans_le hcore
      rw [hm] at hb
      omega
  · rw [ite_eq_right hlo, G3WriteBlock.initialData, dite_eq_right (fun h => hlo h.1)]

open Cslib.Complexity.G3ClockPosition (tabulate tabulate_eq_div_mod)

private theorem tabulate_initialSecondBits [DecidableEq State] (word : List Bool) (r m : ℕ)
    (hm : Budget atm word r = m + 1) :
    tabulate (fun p =>
      G3WriteBlock.initialData (initialBank atm word r ∘ Fin.cast hm.symm) p.1) =
      (List.range (4 * (Budget atm word r + 1))).map
        (initialPhysicalBit atm (Budget atm word r)) := by
  rw [tabulate_eq_div_mod]
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_map, List.length_range, hm]
    omega
  · intro j hj hk
    rw [List.getElem_ofFn, List.getElem_map, List.getElem_range, initialData_iff atm word r m hm]
    exact congrArg (fun size => initialPhysicalBit atm size j) hm.symm

open G3ClockPosition (Guards clockPosition varIndex)
open G3LossGuard (guardedClock guardedClock_length_le)
open G3WriteBlock (guardEndpoint guardVar initialPosition initialPosition_valid nextGuards)

private theorem initialPosition_length_le {m : ℕ} (step : CNF (Fin (m + 1) ⊕ Fin (m + 1)))
    (bank : Cslib.BitString (m + 1)) (hwidth : ∀ c ∈ step, c.length ≤ 3) :
    let bits := 8 * (m + 2)
    let terms := (2 * m + 4) * (2 ^ 8 + 2 ^ 12) + 2 ^ 4 * step.length
    (encG3Binary (initialPosition step bank)).length ≤
      6 + 2 * bits + 3 * terms * (2 * (12 * (4 * (Nat.log2 bits + 1) + 5)) + 1) := by
  let p := initialPosition step bank
  let bits := 8 * (m + 2)
  let terms := (2 * m + 4) * (2 ^ 8 + 2 ^ 12) + 2 ^ 4 * step.length
  have hbits : p.firstBits.length + p.secondBits.length = bits := by
    simp only [p, bits, initialPosition, Guards.position, clockPosition, tabulate, List.length_ofFn]
    omega
  have hterms (second : Bool) :
      (guardedClock second (guardEndpoint m second) (step.relabel (guardVar second))).length ≤
        terms := by
    calc
      _ ≤ (2 * m + 1 + 3) * (2 ^ 8 + 2 ^ 12) + 2 ^ 4 * (step.relabel (guardVar second)).length :=
        guardedClock_length_le _ _ _
      _ = terms := by
        simp only [terms, CNF.relabel, List.length_map]
  have hfirst : p.firstLoses.length ≤ terms := by
    simpa only [p, initialPosition, Guards.position, nextGuards, clockPosition, CNF.relabel,
      List.length_map] using hterms false
  have hsecond : p.secondLoses.length ≤ terms := by
    simpa only [p, initialPosition, Guards.position, nextGuards, clockPosition, CNF.relabel,
      List.length_map] using hterms true
  have hsize := G3Framing.length_valid_position_le p (initialPosition_valid step bank hwidth)
  dsimp only at hsize
  rw [hbits] at hsize
  have hsum : 2 * p.firstLoses.length + p.secondLoses.length ≤ 3 * terms := by omega
  exact hsize.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hsum) _)

end Turing.MultiTapeATM.G3NativeIndex

/-!
## Indexed serialization of the G₃ clock DNFs

Each unary pair index visits the adjacency table followed by the synchronization table.
The tables are the resident fixed-width truth tables; only the endpoint seam flags vary.
Quotient and remainder by four select the frontier check and the slot within that check.
Every occurrence is emitted, including those that share a variable name.

## Main definitions

* `termCount`, `termSize`, `literalName`, `literalPolarity`: the framing callbacks.

## Main results

* `emitClock_eq_illDNF`: exact list order with the clock position's numeric naming.
* `illDNF_logSpace`: binary DNF output from a unary ring parameter, for either fixed owner.

## References

This serializes the clock part of Stockmeyer–Chandra's Lemma 3.2 as implemented in
`G3ClockDNF`. It does not serialize the successor clauses or a complete game instance.
-/

namespace Cslib.Complexity.G3ClockEmitter

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInLogSpace
open Cslib.BitString (blocksEquiv length_enum)
open G3Clock (Index next)
open G3ClockDNF (FrontierTest adjacency synchronization illAt illDNF rowTerm
  compileFrontiers compileFrontiers_eq_rows clockRows clockRows_logSpace encFixedBits)
open G3ClockPosition (varIndex varIndex_eq)
open G3Framing (emitDNF emitDNF_logSpace encChunk encTermIndex encLiteralIndex)

private def nextPair (pairs i : ℕ) : ℕ := (i + 1) % pairs

private def prevPair (pairs i : ℕ) : ℕ := if i = 0 then pairs - 1 else i - 1

private abbrev arity (sync : Bool) : ℕ := if sync then 3 else 2

private def endpoint (second sync : Bool) (pairs i block : ℕ) : ℕ :=
  if block = 0 then i
  else if sync then
    if block = 1 then
      if second then nextPair pairs (nextPair pairs i) else nextPair pairs i
    else if second then i else prevPair pairs i
  else nextPair pairs i

private def owner (second sync : Bool) (block : ℕ) : Bool :=
  if sync then (if block = 0 then second else !second) else second

private def expected (sync : Bool) (block : ℕ) : Bool :=
  if sync then decide (block < 2) else true

private def localRows (second sync : Bool) (pairs i : ℕ) :
    List (BitString (arity sync * 4)) :=
  clockRows (fun b => decide (endpoint second sync pairs i b.val = 0))
    (fun b => expected sync b.val)

private def blockName (pairs : ℕ) (second : Bool) (e slot : ℕ) : ℕ :=
  (if second then 2 * pairs else 0) +
    2 * (if slot < 2 then prevPair pairs e else e) + slot % 2

private def slotName (second sync : Bool) (pairs i k : ℕ) : ℕ :=
  blockName pairs (owner second sync (k / 4)) (endpoint second sync pairs i (k / 4)) (k % 4)

private def checks {n : ℕ} (second : Bool) (i : Index n) :
    (sync : Bool) → Fin (arity sync) → FrontierTest n
  | false => adjacency second i
  | true => synchronization second i

private theorem endpoint_eq {n : ℕ} (second sync : Bool) (i : Index n) (b : Fin (arity sync)) :
    (checks second i sync b).index.val = endpoint second sync (n + 3) i.val b.val := by
  have hn : (next i).val = nextPair (n + 3) i.val := val_finRotate_eq_mod i
  have hnn : (next (next i)).val = nextPair (n + 3) (nextPair (n + 3) i.val) :=
    (val_finRotate_eq_mod (next i)).trans (congrArg (nextPair (n + 3)) hn)
  have hp : ((finRotate (n + 3)).symm i).val = prevPair (n + 3) i.val := val_finRotate_symm i
  cases sync <;> cases second <;> fin_cases b <;> first | exact hn | exact hnn | exact hp | rfl

private theorem owner_eq {n : ℕ} (second sync : Bool) (i : Index n) (b : Fin (arity sync)) :
    (checks second i sync b).second = owner second sync b.val := by
  cases sync <;> fin_cases b <;> rfl

private theorem expected_eq {n : ℕ} (second sync : Bool) (i : Index n) (b : Fin (arity sync)) :
    (checks second i sync b).expected = expected sync b.val := by
  cases sync <;> fin_cases b <;> rfl

private theorem seam_eq {n : ℕ} (e : Index n) : decide (e = 0) = decide (e.val = 0) := by
  rw [decide_eq_decide]
  exact ⟨fun h => congrArg Fin.val h, fun h => Fin.ext (show e.val = (0 : Index n).val from h)⟩

private theorem varIndex_frontierVars {n : ℕ} (c : FrontierTest n) (k : Fin 4) :
    varIndex (c.vars k) = blockName (n + 3) c.second c.index.val k.val := by
  have hp : ((finRotate (n + 3)).symm c.index).val = prevPair (n + 3) c.index.val :=
    val_finRotate_symm c.index
  let base : ℕ := if c.second then 2 * (n + 3) else 0
  rw [varIndex_eq]
  fin_cases k
  · exact congrArg (fun j => base + 2 * j + 0) hp
  · exact congrArg (fun j => base + 2 * j + 1) hp
  · rfl
  · rfl

private theorem varIndex_scope {n : ℕ} (second sync : Bool) (i : Index n)
    (k : Fin (arity sync * 4)) :
    varIndex (blocksEquiv.symm (fun b => (checks second i sync b).vars) k) =
      slotName second sync (n + 3) i.val k.val := by
  let slot := (finProdFinEquiv (m := arity sync) (n := 4)).symm k
  let b := slot.1
  let s := slot.2
  change varIndex ((checks second i sync b).vars s) =
    blockName (n + 3) (owner second sync b.val) (endpoint second sync (n + 3) i.val b.val) s.val
  rw [varIndex_frontierVars, owner_eq, endpoint_eq]

-- The middle synchronization check for II starts at zero when advancing twice across the seam.
private example : (List.range 4).map (fun k => slotName true true 4 2 (k + 4)) = [6, 7, 0, 1] := by
  decide

private def templateTerm {w : ℕ} (name : ℕ → ℕ) (row : BitString w) : Term ℕ :=
  List.ofFn (fun k => (name k.val, row k))

private def templateChunk (second : Bool) (n i : ℕ) : DNF ℕ :=
  (localRows second false (n + 3) i).map (templateTerm (slotName second false (n + 3) i)) ++
  (localRows second true (n + 3) i).map (templateTerm (slotName second true (n + 3) i))

private theorem relabel_compileFrontiers_eq_template {n : ℕ} (second sync : Bool) (i : Index n) :
    CNF.relabel varIndex (compileFrontiers (checks second i sync)) =
      (localRows second sync (n + 3) i.val).map
        (templateTerm (slotName second sync (n + 3) i.val)) := by
  have hs : (fun b : Fin (arity sync) => decide ((checks second i sync b).index = 0)) =
      fun b => decide (endpoint second sync (n + 3) i.val b.val = 0) := by
    funext b
    rw [seam_eq, endpoint_eq]
  have he : (fun b : Fin (arity sync) => (checks second i sync b).expected) =
      fun b => expected sync b.val := funext (expected_eq second sync i)
  rw [compileFrontiers_eq_rows, hs, he, CNF.relabel, List.map_map, localRows]
  apply List.map_congr_left
  intro row _
  simp only [Function.comp_apply, rowTerm, Clause.relabel, List.map_ofFn, templateTerm]
  apply congrArg List.ofFn
  funext k
  exact congrArg (fun j => (j, row k)) (varIndex_scope second sync i k)

private theorem relabel_illAt_eq_template {n : ℕ} (second : Bool) (i : Index n) :
    CNF.relabel varIndex (illAt second i) = templateChunk second n i.val := by
  change List.map (Clause.relabel varIndex)
      (compileFrontiers (checks second i false) ++ compileFrontiers (checks second i true)) = _
  rw [List.map_append]
  exact congrArg₂ List.append (relabel_compileFrontiers_eq_template second false i)
    (relabel_compileFrontiers_eq_template second true i)

private def adjacencyCount (second : Bool) (n i : ℕ) : ℕ :=
  (localRows second false (n + 3) i).length

private def useSync (second : Bool) (n i j : ℕ) : Bool :=
  decide (adjacencyCount second n i ≤ j)

private def termCount (second : Bool) : ℕ × ℕ → ℕ
  | (n, i) => adjacencyCount second n i + (localRows second true (n + 3) i).length

private def termSize (second : Bool) : (ℕ × ℕ) × ℕ → ℕ
  | ((n, i), j) => arity (useSync second n i j) * 4

private def literalName (second : Bool) : ((ℕ × ℕ) × ℕ) × ℕ → ℕ
  | (((n, i), j), k) => slotName second (useSync second n i j) (n + 3) i k

private def rowPolarity {w : ℕ} (rows : List (BitString w)) (j k : ℕ) : Bool :=
  (List.ofFn (rows.getD j (fun _ => false))).getD k false

private def literalPolarity (second : Bool) : ((ℕ × ℕ) × ℕ) × ℕ → Bool
  | (((n, i), j), k) =>
    if useSync second n i j then
      rowPolarity (localRows second true (n + 3) i) (j - adjacencyCount second n i) k
    else rowPolarity (localRows second false (n + 3) i) j k

private theorem range_templateTerm {w : ℕ} (name : ℕ → ℕ) (rows : List (BitString w)) (j : ℕ) :
    ((List.range w).map fun k => (name k, rowPolarity rows j k)) =
      templateTerm name (rows.getD j (fun _ => false)) := by
  rw [List.map_range_eq_ofFn, templateTerm]
  apply congrArg List.ofFn
  funext k
  rw [rowPolarity, List.getD_ofFn]

private theorem map_range_templateRows {w : ℕ} (name : ℕ → ℕ) (rows : List (BitString w)) :
    ((List.range rows.length).map fun j =>
      (List.range w).map fun k => (name k, rowPolarity rows j k)) =
      rows.map (templateTerm name) := by
  calc
    _ = (List.range rows.length).map (fun j => templateTerm name (rows.getD j (fun _ => false))) :=
      List.map_congr_left fun j _ => range_templateTerm name rows j
    _ = _ := by
      simpa only [List.map_map, Function.comp_def] using
        congrArg (List.map (templateTerm name)) (List.map_getD_range rows (fun _ => false))

private theorem range_templateChunk (second : Bool) (n i : ℕ) :
    ((List.range (termCount second (n, i))).map fun j =>
      (List.range (termSize second ((n, i), j))).map fun k =>
        (literalName second (((n, i), j), k), literalPolarity second (((n, i), j), k))) =
      templateChunk second n i := by
  rw [termCount, List.range_add, List.map_append, List.map_map, templateChunk]
  congr 1
  · refine (List.map_congr_left ?_).trans (map_range_templateRows _ _)
    intro j hj
    have h : j < adjacencyCount second n i := List.mem_range.mp hj
    have hs : useSync second n i j = false := decide_eq_false (Nat.not_le_of_lt h)
    simp only [termSize, literalName, literalPolarity, hs, Bool.false_eq_true, ite_false]
  · refine (List.map_congr_left ?_).trans (map_range_templateRows _ _)
    intro j _
    have hs : useSync second n i (adjacencyCount second n i + j) = true :=
      decide_eq_true (Nat.le_add_right _ _)
    simp only [Function.comp_apply, termSize, literalName, literalPolarity, hs, ite_true,
      Nat.add_sub_cancel_left]

private theorem illDNF_eq_flatMap_template (second : Bool) (n : ℕ) :
    CNF.relabel varIndex (illDNF n second) =
      (List.range (n + 3)).flatMap (templateChunk second n) := by
  rw [illDNF, CNF.relabel, List.map_flatMap, ← List.map_coe_finRange_eq_range, List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  exact relabel_illAt_eq_template second i

private def emitClock (second : Bool) : ℕ → DNF ℕ :=
  emitDNF (· + 3) (termCount second) (termSize second) (literalName second) (literalPolarity second)

/-- The indexed emitter preserves the source's term order and each term's literal order. -/
private theorem emitClock_eq_illDNF (second : Bool) (n : ℕ) :
    emitClock second n = CNF.relabel varIndex (illDNF n second) := by
  rw [illDNF_eq_flatMap_template, emitClock, emitDNF]
  apply List.flatMap_congr
  intro i _
  exact range_templateChunk second n i

section Space

variable {α : Type} {enc : α ↪ List Bool}

private theorem nextPair_logSpace {pairs i : α → ℕ}
    (hp : ComputableInLogSpace pairs enc encUnary) (hi : ComputableInLogSpace i enc encUnary) :
    ComputableInLogSpace (fun a => nextPair (pairs a) (i a)) enc encUnary :=
  (hi.unaryAdd (.const 1)).unaryMod hp

private theorem prevPair_logSpace {pairs i : α → ℕ}
    (hp : ComputableInLogSpace pairs enc encUnary) (hi : ComputableInLogSpace i enc encUnary) :
    ComputableInLogSpace (fun a => prevPair (pairs a) (i a)) enc encUnary :=
  (hi.unaryEq (.const 0)).ite_decide (hp.unarySub (.const 1)) (hi.unarySub (.const 1))

private theorem endpoint_logSpace (second sync : Bool) {pairs i block : α → ℕ}
    (hp : ComputableInLogSpace pairs enc encUnary) (hi : ComputableInLogSpace i enc encUnary)
    (hb : ComputableInLogSpace block enc encUnary) :
    ComputableInLogSpace (fun a => endpoint second sync (pairs a) (i a) (block a))
      enc encUnary := by
  have hn := nextPair_logSpace hp hi
  have h₀ := hb.unaryEq (.const 0)
  have h₁ := hb.unaryEq (.const 1)
  cases sync
  · exact h₀.ite_decide hi hn
  · cases second
    · exact h₀.ite_decide hi (h₁.ite_decide hn (prevPair_logSpace hp hi))
    · exact h₀.ite_decide hi (h₁.ite_decide (nextPair_logSpace hp hn) hi)

private theorem owner_logSpace (second sync : Bool) {block : α → ℕ}
    (hb : ComputableInLogSpace block enc encUnary) :
    ComputableInLogSpace (fun a => owner second sync (block a)) enc encBool := by
  cases sync
  · exact .const second
  · exact (hb.unaryEq (.const 0)).ite_decide (.const second) (.const (!second))

private theorem blockName_logSpace {pairs endpoint slot : α → ℕ} {second : α → Bool}
    (hp : ComputableInLogSpace pairs enc encUnary)
    (he : ComputableInLogSpace endpoint enc encUnary)
    (hs : ComputableInLogSpace slot enc encUnary)
    (ho : ComputableInLogSpace second enc encBool) :
    ComputableInLogSpace (fun a => blockName (pairs a) (second a) (endpoint a) (slot a))
      enc encUnary := by
  have hpair := (hs.unaryLt (.const 2)).ite_decide (prevPair_logSpace hp he) he
  have htwo : ComputableInLogSpace (fun _ : α => 2) enc encUnary := .const 2
  have hbase := ho.ite (htwo.unaryMul hp) (.const 0)
  exact (hbase.unaryAdd (htwo.unaryMul hpair)).unaryAdd (hs.unaryMod (.const 2))

private theorem slotName_logSpace (second sync : Bool) {pairs i k : α → ℕ}
    (hp : ComputableInLogSpace pairs enc encUnary) (hi : ComputableInLogSpace i enc encUnary)
    (hk : ComputableInLogSpace k enc encUnary) :
    ComputableInLogSpace (fun a => slotName second sync (pairs a) (i a) (k a)) enc encUnary := by
  have hb := hk.unaryDiv (.const 4)
  have hs := hk.unaryMod (.const 4)
  have he := endpoint_logSpace second sync hp hi hb
  exact blockName_logSpace hp he hs (owner_logSpace second sync hb)

private theorem rowPolarity_logSpace {w : ℕ} {rows : α → List (BitString w)} {j k : α → ℕ}
    (hr : ComputableInLogSpace rows enc (encList (encFixedBits w)))
    (hj : ComputableInLogSpace j enc encUnary) (hk : ComputableInLogSpace k enc encUnary) :
    ComputableInLogSpace (fun a => rowPolarity (rows a) (j a) (k a)) enc encBool := by
  have hrow := (optionGetD (fun _ : Fin w => false)).comp' (hr.getElem?' hj)
  have hofFn : ComputableInLogSpace (List.ofFn : BitString w → List Bool)
      (encFixedBits w) (encList encBool) := .of_finite _
  refine ((optionGetD false).comp' ((hofFn.comp' hrow).getElem?' hk)).congr_fun fun a => ?_
  simp only [rowPolarity, List.getD_eq_getElem?_getD]

end Space

private theorem outer_logSpace : ComputableInLogSpace (fun n => n + 3) encUnary encUnary :=
  (ComputableInLogSpace.id (encIn := encUnary)).unaryAdd (.const 3)

private theorem localRows_logSpace (second sync : Bool) :
    ComputableInLogSpace (fun p : ℕ × ℕ => localRows second sync (p.1 + 3) p.2)
      (encChunk encUnary) (encList (encFixedBits (arity sync * 4))) := by
  let hchunk := fst (encChunk encUnary) encUnary
  let hblock := snd (encChunk encUnary) encUnary
  have hp := outer_logSpace.comp' (fst' hchunk)
  have hi := snd' hchunk
  have hseam := (endpoint_logSpace second sync hp hi hblock).unaryEq (.const 0)
  have hexpected : ComputableInLogSpace (fun p : (ℕ × ℕ) × ℕ => expected sync p.2)
      (encTermIndex encUnary) encBool := by
    cases sync
    · exact .const true
    · exact hblock.unaryLt (.const 2)
  exact clockRows_logSpace (arity sync) hseam hexpected

private theorem adjacencyCount_logSpace (second : Bool) :
    ComputableInLogSpace (fun p : ℕ × ℕ => adjacencyCount second p.1 p.2)
      (encChunk encUnary) encUnary :=
  listLength.comp' (localRows_logSpace second false)

private theorem termCount_logSpace (second : Bool) :
    ComputableInLogSpace (termCount second) (encChunk encUnary) encUnary :=
  (adjacencyCount_logSpace second).unaryAdd (listLength.comp' (localRows_logSpace second true))

private theorem useSync_logSpace (second : Bool) :
    ComputableInLogSpace (fun ((n, i), j) => useSync second n i j)
      (encTermIndex encUnary) encBool :=
  ((adjacencyCount_logSpace second).comp' (fst (encChunk encUnary) encUnary)).unaryLe
    (snd (encChunk encUnary) encUnary)

private theorem termSize_logSpace (second : Bool) :
    ComputableInLogSpace (termSize second) (encTermIndex encUnary) encUnary :=
  (of_finite (fun sync : Bool => arity sync * 4)).comp' (useSync_logSpace second)

private theorem literalName_logSpace (second : Bool) :
    ComputableInLogSpace (literalName second) (encLiteralIndex encUnary) encUnary := by
  let hterm := fst (encTermIndex encUnary) encUnary
  let hk := snd (encTermIndex encUnary) encUnary
  let hchunk := fst' hterm
  have hp := outer_logSpace.comp' (fst' hchunk)
  have hi := snd' hchunk
  have hs := (useSync_logSpace second).comp' hterm
  refine (hs.ite (slotName_logSpace second true hp hi hk)
    (slotName_logSpace second false hp hi hk)).congr_fun ?_
  rintro ⟨⟨⟨n, i⟩, j⟩, k⟩
  cases h : useSync second n i j <;>
    simp only [literalName, h, Bool.false_eq_true, ite_false, ite_true]

private theorem literalPolarity_logSpace (second : Bool) :
    ComputableInLogSpace (literalPolarity second) (encLiteralIndex encUnary) encBool := by
  let hterm := fst (encTermIndex encUnary) encUnary
  let hk := snd (encTermIndex encUnary) encUnary
  let hchunk := fst' hterm
  have hj := snd' hterm
  have ha := (adjacencyCount_logSpace second).comp' hchunk
  have hs := (useSync_logSpace second).comp' hterm
  exact hs.ite
    (rowPolarity_logSpace ((localRows_logSpace second true).comp' hchunk) (hj.unarySub ha) hk)
    (rowPolarity_logSpace ((localRows_logSpace second false).comp' hchunk) hj hk)

private theorem length_localRows_le (second sync : Bool) (pairs i : ℕ) :
    (localRows second sync pairs i).length ≤ 2 ^ (arity sync * 4) := by
  rw [localRows, clockRows, ← length_enum (arity sync * 4)]
  exact List.length_filter_le _ _

private theorem termCount_le (second : Bool) (p : ℕ × ℕ) :
    termCount second p ≤ 2 ^ 8 + 2 ^ 12 := by
  rcases p with ⟨n, i⟩
  exact Nat.add_le_add (length_localRows_le second false (n + 3) i)
    (length_localRows_le second true (n + 3) i)

private theorem termSize_le (second : Bool) (p : (ℕ × ℕ) × ℕ) : termSize second p ≤ 12 := by
  rcases p with ⟨⟨n, i⟩, j⟩
  change arity (useSync second n i j) * 4 ≤ 12
  cases useSync second n i j <;> decide

/-- Encode the existing numerically named clock DNF with binary names and the existing framing. -/
private theorem illDNF_logSpace (second : Bool) :
    ComputableInLogSpace (fun n => CNF.relabel varIndex (illDNF n second))
      encUnary (encDNFOver encNat) :=
  (emitDNF_logSpace outer_logSpace (termCount_logSpace second) (termSize_logSpace second)
    (literalName_logSpace second) (literalPolarity_logSpace second) (2 ^ 8 + 2 ^ 12)
    (termCount_le second) (termSize_le second)).congr_fun
      (fun n => (emitClock_eq_illDNF second n).symm)

end Cslib.Complexity.G3ClockEmitter

/-!
## Exact term order for the streamed formula

An outer index addresses an unsplit clause. Its bounded inner loop emits the
split clauses in order; negating them under a fixed frontier term gives the
successor part of the losing formula. Independent inner occurrence counters
preserve the literal order required by the binary record encoding.
-/

namespace Cslib.Complexity.G3OrderedEmitter

open Cslib.Logic.PL
open G3Framing (emitDNF getElem?_split3 indexedSplit)

private theorem split3_eq_range {V : Type*} (fresh : ℕ → V) (c : Clause V) :
    Clause.split3 fresh 0 c =
      (List.range (max 1 (c.length - 2))).map (indexedSplit fresh 0 c) := by
  apply List.ext_getElem
  · simp only [Clause.length_split3, List.length_map, List.length_range]
  · intro i hi hj
    have hb : i < max 1 (c.length - 2) := by
      simpa only [Clause.length_split3] using hi
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hi, getElem?_split3 _ _ _ _ hb,
      List.getElem_map, List.getElem_range]

private def rawAt {V : Type*} (φ : CNF V) (q : ℕ) : Clause V :=
  φ.getD q []

private def splitAt {V : Type*} (φ : CNF V) (q : ℕ) : List (Clause (V ⊕ (ℕ × ℕ))) :=
  let c := rawAt φ q
  (List.range (max 1 (c.length - 2))).map
    (indexedSplit (fun i => .inr (q, i)) 0 (c.relabel Sum.inl))

private theorem to3CNF_eq_flatMap_splitAt {V : Type*} (φ : CNF V) :
    φ.to3CNF = (List.range φ.length).flatMap (splitAt φ) := by
  rw [CNF.to3CNF, G3SuccessorClause.zipIdx_eq_ofFn, List.ofFn_eq_map, List.flatMap_map,
    ← List.map_coe_finRange_eq_range, List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  simp only [splitAt, rawAt, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem i.isLt, Option.getD_some]
  rw [split3_eq_range, Clause.length_relabel]

private def guardChunk {V W : Type*} (guard : Term W) (name : V ⊕ (ℕ × ℕ) → W)
    (φ : CNF V) (q : ℕ) : DNF W :=
  (splitAt φ q).map fun c => guard ++ (c.relabel name).negate

private theorem guardedNegate_eq_flatMap {V W : Type*} (guard : Term W)
    (name : V ⊕ (ℕ × ℕ) → W) (φ : CNF V) :
    ((φ.to3CNF.relabel name).negate.map fun term => guard ++ term) =
      (List.range φ.length).flatMap (guardChunk guard name φ) := by
  simp only [to3CNF_eq_flatMap_splitAt, CNF.relabel, CNF.negate, List.map_flatMap, List.map_map,
    Function.comp_def]
  rfl

private theorem map_range_getD_eq {A : Type*} (l : List A) (d : A) :
    (List.range l.length).map (fun i => l.getD i d) = l := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range]
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj, Option.getD_some]

end Cslib.Complexity.G3OrderedEmitter

/-!
## Binary names for the boundary guard

The boundary endpoint is not the seam for either player. Thus the same
constant frontier truth table supplies the phase guard at every ring
size. Only the numeric names of its four variable occurrences vary.
-/

namespace Cslib.Complexity.G3GuardEmitter

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInLogSpace
open G3ClockDNF (frontierDNF frontierDNF_eq_rows frontierRows rowTerm)
open G3ClockPosition (varIndex)
open G3ClockEmitter (blockName blockName_logSpace range_templateTerm rowPolarity
  rowPolarity_logSpace seam_eq templateTerm varIndex_frontierVars)
open G3OrderedEmitter (map_range_getD_eq)
open G3WriteBlock (guardEndpoint)

private def boundary (second : Bool) (m : ℕ) : ℕ :=
  if second then 2 * m + 3 else m + 1

private theorem boundary_eq (second : Bool) (m : ℕ) :
    (guardEndpoint m second).val = boundary second m := by
  cases second <;> rfl

private theorem boundary_ne_zero (second : Bool) (m : ℕ) : boundary second m ≠ 0 := by
  cases second <;> simp only [boundary, Bool.false_eq_true, ite_false, ite_true] <;> omega

private def guardName (second : Bool) (m occurrence : ℕ) : ℕ :=
  blockName (2 * m + 4) second (boundary second m) occurrence

private theorem guardName_logSpace {α : Type} {enc : α ↪ List Bool} (second : Bool)
    {m occurrence : α → ℕ} (hm : ComputableInLogSpace m enc encUnary)
    (hl : ComputableInLogSpace occurrence enc encUnary) :
    ComputableInLogSpace (fun x => guardName second (m x) (occurrence x)) enc encUnary := by
  have htwo := (const (encIn := enc) (encMid := encUnary) 2).unaryMul hm
  have hp := htwo.unaryAdd (.const 4)
  cases second
  · exact blockName_logSpace hp (hm.unaryAdd (.const 1)) hl (.const false)
  · exact blockName_logSpace hp (htwo.unaryAdd (.const 3)) hl (.const true)

private def guardTerms (second : Bool) (m : ℕ) : DNF ℕ :=
  (frontierRows false).map (templateTerm (guardName second m))

private theorem guardTerms_eq (second : Bool) (m : ℕ) :
    guardTerms second m = CNF.relabel varIndex (frontierDNF second (guardEndpoint m second)) := by
  rw [guardTerms, frontierDNF_eq_rows, seam_eq, boundary_eq,
    decide_eq_false (boundary_ne_zero second m), CNF.relabel, List.map_map]
  apply List.map_congr_left
  intro row _
  simp only [Function.comp_apply, rowTerm, Clause.relabel, List.map_ofFn, templateTerm]
  apply congrArg List.ofFn
  funext j
  apply congrArg (fun name => (name, row j))
  rw [varIndex_frontierVars, guardName, boundary_eq]

private theorem guardTerms_logSpace (second : Bool) :
    ComputableInLogSpace (guardTerms second) encUnary (encDNFOver encNat) := by
  let e := encProd encUnary encUnary
  let rows := frontierRows false
  have hm := (fst encUnary encUnary).comp' (fst e encUnary)
  have hj := (snd encUnary encUnary).comp' (fst e encUnary)
  have hk := snd e encUnary
  have hn := guardName_logSpace second hm hk
  have hb := rowPolarity_logSpace (.const rows) hj hk
  have hterms := map_range_const 4 (hn.unaryToBinary.pair hb)
  refine (map_range_const rows.length hterms).congr_fun fun m => ?_
  symm
  change (List.range rows.length).map (fun j =>
      (List.range 4).map fun k => (guardName second m k, rowPolarity rows j k)) =
    rows.map (templateTerm (guardName second m))
  trans (List.range rows.length).map (fun j =>
    templateTerm (guardName second m) (rows.getD j (fun _ => false)))
  · apply List.map_congr_left
    intro j _
    exact range_templateTerm _ _ _
  · simpa only [List.map_map, Function.comp_def] using
      congrArg (List.map (templateTerm (guardName second m)))
        (map_range_getD_eq rows (fun _ => false))

end Cslib.Complexity.G3GuardEmitter
