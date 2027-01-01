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
-- Uses the private counter addresses, clock writer, and framing equations.
import all CslibFrontier.Computability.Complexity.Problems.G3.Framing
-- Uses the private selector layout, semantic constructor, and winning-game proof.
import all CslibFrontier.Computability.Complexity.Problems.G3.Game
-- Uses the private paced views, transition rows, and work-window compiler.
import all CslibFrontier.Computability.Complexity.Problems.G3.MachineRows
-- Uses the private clause callback and its exact table-address equation.
import all CslibFrontier.Computability.Complexity.Problems.G3.RowWriter
import CslibFrontier.Foundations.Data.List.SumBounds
import CslibFrontier.Foundations.Data.Nat.Log2
import CslibFrontier.Logics.Propositional.CNF.Eval
import CslibFrontier.Logics.Propositional.DNF.Encoding

/-!
# The logspace writer for the G3 reduction

The writer streams the initial assignments, clock clauses, and guarded transition clauses in the
order of the game's binary encoding.

## Main results

`emitGame_eq` checks exact output, `emitGame_logSpace` checks the space bound, and
`instanceFromView_length_le` bounds the framed length.

## References

* [Stockmeyer and Chandra, *Provably Difficult Combinatorial Games*][StockmeyerChandra1979]
-/

-- This companion module shares implementation details, not a public API.
set_option linter.privateModule false

/-!
## Emit the width-three chunks of a clause

A chunk reads at most two original occurrences and names its incident links
using its own index. It does not construct any of the preceding chunks.
The output order is the order of `Clause.split3`, even for empty clauses.
-/

namespace Cslib.Complexity.G3SplitEmitter

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInLogSpace
open G3ClauseEmitter (absent_logSpace encLiteral)
open G3Framing (indexedSplit splitChunk)
open G3OrderedEmitter (split3_eq_range)

private def numericChunk (fresh : ℕ → ℕ) (c : Clause ℕ) (i : ℕ) : Clause ℕ :=
  if 0 < c.length then
    (if i = 0 then c.headD (0, false) else (fresh (i - 1), false)) ::
      (c[i + 1]?.toList ++ if i + 3 < c.length then [(fresh i, true)] else c[i + 2]?.toList)
  else []

private theorem numericChunk_eq (fresh : ℕ → ℕ) (c : Clause ℕ) (i : ℕ) :
    numericChunk fresh c i = indexedSplit fresh 0 c i := by
  cases c with
  | nil => rfl
  | cons l rest =>
    have hlen : i + 3 < rest.length + 1 ↔ i + 2 < rest.length := by omega
    simp only [numericChunk, indexedSplit, splitChunk, List.length_cons, Nat.zero_lt_succ,
      ite_true, List.headD_cons, Nat.zero_add, List.getElem?_cons_succ, hlen]

variable {α V : Type} {enc : α ↪ List Bool} {encV : V ↪ List Bool}

private theorem optionList_logSpace (default : V) {f : α → Option V}
    (h : ComputableInLogSpace f enc (encSilentOption encV)) :
    ComputableInLogSpace (fun x => (f x).toList) enc (encList encV) := by
  refine ((absent_logSpace h).ite (.const [])
    (listSingleton.comp' ((optionGetD default).comp' h))).congr_fun fun x => ?_
  cases f x <;> rfl

private theorem numericChunk_logSpace {c : α → Clause ℕ} {i : α → ℕ} {fresh : α → ℕ → ℕ}
    (hc : ComputableInLogSpace c enc (encClause encUnary))
    (hi : ComputableInLogSpace i enc encUnary)
    (hf : ComputableInLogSpace (fun p : α × ℕ => fresh p.1 p.2)
      (encProd enc encUnary) encUnary) :
    ComputableInLogSpace (fun x => numericChunk (fresh x) (c x) (i x))
      enc (encClause encUnary) := by
  have hlen := listLength.comp' hc
  have ha := ComputableInLogSpace.id (encIn := enc)
  have hcurrent := hf.comp' (ha.pair hi)
  have hprevious := hf.comp' (ha.pair (hi.unarySub (.const 1)))
  have hcarry : ComputableInLogSpace
      (fun x => if i x = 0 then (c x).headD (0, false) else (fresh x (i x - 1), false))
      enc (encLiteral encUnary) :=
    (hi.unaryEq (.const 0)).ite_decide
      ((listHeadD (0, false)).comp' hc) (hprevious.pair (.const false))
  have hmiddle := optionList_logSpace (0, false) (hc.getElem?' (hi.unaryAdd (.const 1)))
  have hlast : ComputableInLogSpace
      (fun x => if i x + 3 < (c x).length then [(fresh x (i x), true)] else (c x)[i x + 2]?.toList)
      enc (encClause encUnary) :=
    ((hi.unaryAdd (.const 3)).unaryLt hlen).ite_decide
      (listSingleton.comp' (hcurrent.pair (.const true)))
      (optionList_logSpace (0, false) (hc.getElem?' (hi.unaryAdd (.const 2))))
  exact ((const (encIn := enc) (encMid := encUnary) 0).unaryLt hlen).ite_decide
    (hcarry.listCons (hmiddle.listAppend hlast)) (.const [])

private theorem split3_logSpace {c : α → Clause ℕ} {fresh : α → ℕ → ℕ}
    (hc : ComputableInLogSpace c enc (encClause encUnary))
    (hf : ComputableInLogSpace (fun p : α × ℕ => fresh p.1 p.2)
      (encProd enc encUnary) encUnary) :
    ComputableInLogSpace (fun x => Clause.split3 (fresh x) 0 (c x))
      enc (encList (encClause encUnary)) := by
  have hone : ComputableInLogSpace (fun _ : α => 1) enc encUnary := .const 1
  have hcount := hone.unaryMax ((listLength.comp' hc).unarySub (.const 2))
  have hchunk := numericChunk_logSpace (fresh := fun (p : α × ℕ) i => fresh p.1 i)
    (hc.comp' (fst enc encUnary)) (snd enc encUnary)
    (hf.comp' (((fst enc encUnary).comp' (fst (encProd enc encUnary) encUnary)).pair
      (snd (encProd enc encUnary) encUnary)))
  refine (hcount.map_range hchunk).congr_fun fun x => ?_
  rw [split3_eq_range]
  apply List.map_congr_left
  intro i _
  exact (numericChunk_eq (fresh x) (c x) i).symm

private theorem indexedSplit_relabel {A B : Type} (fresh : ℕ → A) (name : A → B)
    (c : Clause A) (i : ℕ) :
    (indexedSplit fresh 0 c i).relabel name =
      indexedSplit (name ∘ fresh) 0 (c.relabel name) i := by
  cases c with
  | nil => rfl
  | cons first rest =>
    simp only [indexedSplit, splitChunk, Clause.relabel, List.map_cons, List.map_append,
      List.length_map, List.getElem?_map, Option.toList_map]
    split_ifs <;> rfl

end Cslib.Complexity.G3SplitEmitter

/-!
## Binary output of guarded successor clauses

Split each addressed raw clause, negate its literals, and convert the numeric
names to binary. For the loss test, prepend each enabled frontier term to
each negated clause. The order follows the original guarded DNF exactly.
-/

namespace Cslib.Complexity.G3LossEmitter

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInLogSpace
open G3ClauseEmitter (encLiteral)
open G3SplitEmitter (split3_logSpace indexedSplit_relabel)
open G3OrderedEmitter (guardedNegate_eq_flatMap guardChunk rawAt splitAt split3_eq_range)

variable {α : Type} {enc : α ↪ List Bool}

private theorem splitFormula_logSpace {count : α → ℕ} {raw : α × ℕ → Clause ℕ}
    {fresh : (α × ℕ) × ℕ → ℕ}
    (hc : ComputableInLogSpace count enc encUnary)
    (hr : ComputableInLogSpace raw (encProd enc encUnary) (encClause encUnary))
    (hf : ComputableInLogSpace fresh (encProd (encProd enc encUnary) encUnary) encUnary) :
    ComputableInLogSpace (fun x => (List.range (count x)).flatMap fun q =>
      Clause.split3 (fun i => fresh ((x, q), i)) 0 (raw (x, q))) enc (encCNFOver encUnary) :=
  hc.flatMap_range_of_logSpace (split3_logSpace (fresh := fun p i => fresh (p, i)) hr hf)

private theorem clauseNegate_logSpace :
    ComputableInLogSpace (fun c : Clause ℕ => c.negate)
      (encClause encUnary) (encTermOver encNat) := by
  have hl := snd (encClause encUnary) (encLiteral encUnary)
  exact (ComputableInLogSpace.id (encIn := encClause encUnary)).mapWithInput
    (hl.fst'.unaryToBinary.pair hl.snd'.bool_not)

private theorem formulaNegate_logSpace {f : α → CNF ℕ}
    (hf : ComputableInLogSpace f enc (encCNFOver encUnary)) :
    ComputableInLogSpace (fun x => CNF.negate (f x)) enc (encDNFOver encNat) :=
  hf.mapWithInput (clauseNegate_logSpace.comp' (snd enc (encClause encUnary)))

private theorem guardPrepend_logSpace {guards negative : α → DNF ℕ}
    (hg : ComputableInLogSpace guards enc (encDNFOver encNat))
    (hn : ComputableInLogSpace negative enc (encDNFOver encNat)) :
    ComputableInLogSpace (fun x => (guards x).flatMap fun term => (negative x).map (term ++ ·))
      enc (encDNFOver encNat) := by
  let e := encTermOver encNat
  let f := encProd enc e
  have hrows := hn.comp' (fst enc e)
  have hp := (snd enc e).comp' (fst f e)
  have hr := snd f e
  refine ((listFlatten e).comp' (hg.mapWithInput (hrows.mapWithInput (hp.listAppend hr)))).congr_fun
    fun _ => List.flatMap_def

private theorem splitAt_relabel_eq {V : Type} (name : V ⊕ (ℕ × ℕ) → ℕ)
    (φ : CNF V) (q : ℕ) :
    (splitAt φ q).map (Clause.relabel name) =
      Clause.split3 (fun i => name (.inr (q, i))) 0 ((rawAt φ q).relabel (name ∘ Sum.inl)) := by
  rw [splitAt, split3_eq_range, List.map_map]
  simp only [Clause.length_relabel]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  rw [indexedSplit_relabel]
  simp only [Clause.relabel, List.map_map, Function.comp_def]
  have h : (rawAt φ q).map (fun x => Prod.map name id (Prod.map Sum.inl id x)) =
      (rawAt φ q).map (Prod.map (fun x => name (Sum.inl x)) id) := by
    apply List.map_congr_left
    rintro ⟨_, _⟩ _
    rfl
  rw [h]

private theorem relabelLoss_eq {V W : Type} (clock guards : DNF V) (step : CNF V) (name : V → W) :
    CNF.relabel name (G3LossGuard.lossFormula clock guards step) =
      CNF.relabel name clock ++ (CNF.relabel name guards).flatMap fun t =>
        ((step.relabel name).negate).map (t ++ ·) := by
  rw [G3LossGuard.lossFormula]
  simp only [CNF.relabel, CNF.negate, List.map_append, List.map_flatMap, List.flatMap_map,
    List.map_map, List.append_right_inj]
  apply List.flatMap_congr
  intro t _
  apply List.map_congr_left
  intro clause _
  simp only [Function.comp_apply, Clause.relabel, List.map_append, Clause.negate, List.map_map]
  apply congrArg ((Clause.relabel name t) ++ ·)
  apply List.map_congr_left
  rintro ⟨_, _⟩ _
  rfl

end Cslib.Complexity.G3LossEmitter

/-!
## Binary output of the constructed G₃ game

A word determines the two initial banks, the clock constraints for each
player, and the guarded successor constraints. The indices inside the
writer are unary counters; the resulting instance uses binary names and
the public record framing.
-/

namespace Turing.MultiTapeATM.G3GameEmitter

open MultiTapeTM ComputableInLogSpace
open Cslib.Complexity Cslib.Logic.PL
open G3ClockEmitter (emitClock emitClock_eq_illDNF illDNF_logSpace)
open G3Framing (position_logSpace)
open G3GuardEmitter (guardTerms guardTerms_logSpace)
open G3LossEmitter (formulaNegate_logSpace guardPrepend_logSpace splitFormula_logSpace)
open G3NativeGame (Budget ChecksPerRow CoreLength RowCount budget_positive)
open G3NativeIndex (budget_logSpace coreLength_logSpace initialPhysicalBit
  initialSecondBits_logSpace playerBitCount_logSpace radius rawCount_logSpace splitIndex
  splitIndex_logSpace)
open G3RawEmitter (numericRawAt numericRawAt_logSpace)
open G3RowEmitter (encOffset nameIn nameIn_logSpace)
open G3SuccessorCompiler (RawCount RawWidth)

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
variable (atm : MultiTapeATM k Bool State) (c d : ℕ)

private noncomputable abbrev RawSize (word : List Bool) :=
  RawCount (RowCount atm) (ChecksPerRow k (radius c d word) word.length State)

private noncomputable def lastPair (word : List Bool) : ℕ :=
  Budget atm word (radius c d word) - 1

omit [DecidableEq State] in
private theorem lastPair_succ (word : List Bool) :
    lastPair atm c d word + 1 = Budget atm word (radius c d word) := by
  have := budget_positive atm word (radius c d word)
  unfold lastPair
  omega

omit [DecidableEq State] in
private theorem lastPair_logSpace :
    ComputableInLogSpace (lastPair atm c d) encBits encUnary :=
  (budget_logSpace atm c d).unarySub (.const 1)

private noncomputable def freshAt (second : Bool) (word : List Bool) (q i : ℕ) : ℕ :=
  nameIn atm c d second word
    (if q < RawSize atm c d word ∧ i < RawWidth (RowCount atm) then
      splitIndex (CoreLength k (radius c d word) word.length State)
        (RowCount atm) (RawWidth (RowCount atm)) q i
    else 0)

omit [DecidableEq State] in
private theorem freshAt_logSpace (second : Bool) :
    ComputableInLogSpace (fun p : (List Bool × ℕ) × ℕ => freshAt atm c d second p.1.1 p.1.2 p.2)
      (encProd encOffset encUnary) encUnary := by
  have hp := fst encOffset encUnary
  have hw := hp.fst'
  have hq := hp.snd'
  have hi := snd encOffset encUnary
  have hc := (coreLength_logSpace (k := k) (State := State) c d).comp' hw
  have hb := (rawCount_logSpace atm c d).comp' hw
  have hf := splitIndex_logSpace (RowCount atm) (RawWidth (RowCount atm)) hc hq hi
  have ht := (hq.unaryLt hb).bool_and (hi.unaryLt (.const (RawWidth (RowCount atm))))
  refine nameIn_logSpace atm c d second hw ((ht.ite hf (.const 0)).congr_fun fun x => ?_)
  simp only [Bool.and_eq_true, decide_eq_true_eq]

private noncomputable def numericStep (second : Bool) (word : List Bool) : CNF ℕ :=
  (List.range (RawSize atm c d word)).flatMap fun q =>
    Clause.split3 (freshAt atm c d second word q) 0 (numericRawAt atm c d second word q)

private theorem numericStep_logSpace (second : Bool) :
    ComputableInLogSpace (numericStep atm c d second) encBits (encCNFOver encUnary) := by
  unfold numericStep
  exact splitFormula_logSpace (count := RawSize atm c d)
    (raw := fun p => numericRawAt atm c d second p.1 p.2)
    (fresh := fun p => freshAt atm c d second p.1.1 p.1.2 p.2)
    (rawCount_logSpace atm c d) (numericRawAt_logSpace atm c d second)
    (freshAt_logSpace atm c d second)

private noncomputable def numericLoss (second : Bool) (word : List Bool) : DNF ℕ :=
  emitClock second (2 * lastPair atm c d word + 1) ++
    (guardTerms second (lastPair atm c d word)).flatMap fun t =>
      (CNF.negate (numericStep atm c d second word)).map (t ++ ·)

private theorem numericLoss_logSpace (second : Bool) :
    ComputableInLogSpace (numericLoss atm c d second) encBits (encDNFOver encNat) := by
  have hm := lastPair_logSpace atm c d
  have hr := ((const 2).unaryMul hm).unaryAdd (.const 1)
  have hclock := ((illDNF_logSpace second).comp' hr).congr_fun fun word =>
    emitClock_eq_illDNF second (2 * lastPair atm c d word + 1)
  have hguard := (guardTerms_logSpace second).comp' hm
  exact hclock.listAppend (guardPrepend_logSpace hguard
    (formulaNegate_logSpace (numericStep_logSpace atm c d second)))

private noncomputable def emitGame (word : List Bool) : G3Instance where
  secondToMove := false
  firstBits := List.replicate (4 * (Budget atm word (radius c d word) + 1)) false
  secondBits := (List.range (4 * (Budget atm word (radius c d word) + 1))).map
    (initialPhysicalBit atm (Budget atm word (radius c d word)))
  firstLoses := numericLoss atm c d false word
  secondLoses := numericLoss atm c d true word

private theorem emitGame_logSpace : ComputableInLogSpace (emitGame atm c d) encBits encG3Binary :=
  position_logSpace (.const false) ((playerBitCount_logSpace atm c d).bitsReplicate (.const false))
    (initialSecondBits_logSpace atm c d) (numericLoss_logSpace atm c d false)
    (numericLoss_logSpace atm c d true)

end Turing.MultiTapeATM.G3GameEmitter

/-!
## Exact binary compiler for the semantic G₃ construction

The numeric writer agrees with the game constructor on every field,
including the order of the clauses, split links, and literal occurrences.
Thus the logspace machine outputs the actual game used by the winning
position proof, not another encoding of an evaluation-equivalent formula.
-/

namespace Turing.MultiTapeATM.G3GameEmitterCorrect

open MultiTapeTM ComputableInLogSpace
open Cslib.Complexity Cslib.Logic.PL
open G3BankLayout (FormulaBit compactName bankNumbering_core bankNumbering_selector
  bankNumbering_split)
open G3ClockEmitter (emitClock_eq_illDNF)
open G3ClockPosition (Guards clockPosition tabulate varIndex)
open G3GameEmitter (RawSize emitGame emitGame_logSpace freshAt lastPair lastPair_succ numericLoss
  numericStep)
open G3GuardEmitter (guardTerms_eq)
open G3LossEmitter (relabelLoss_eq splitAt_relabel_eq)
open G3NativeGame (Budget ChecksPerRow CoreLength RowCount budget_positive initialBank
  initialPositionOfPositive instanceFromView instanceFromView_mem_iff table)
open G3NativeIndex (guardVar_name radius tabulate_initialSecondBits)
open G3OrderedEmitter (to3CNF_eq_flatMap_splitAt)
open G3RawEmitter (numericRawAt_eq rawName selectorName)
open G3RowEmitter (nameIn)
open G3SuccessorCompiler (RawWidth length_rawFormula nextFormula rawFormula)
open G3WriteBlock (guardEndpoint guardVar initialPosition nextGuards)

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
variable (atm : MultiTapeATM k Bool State) (c d : ℕ)

private noncomputable abbrev core (word : List Bool) :=
  CoreLength k (radius c d word) word.length State

private noncomputable def place (word : List Bool) (second : Bool) :
    FormulaBit (core (k := k) (State := State) c d word) (RowCount atm) → ℕ :=
  let cast := Fin.cast (lastPair_succ atm c d word).symm
  let positive : 0 < core (k := k) (State := State) c d word := by unfold core CoreLength; omega
  fun v => varIndex (guardVar second
    (Sum.map cast cast (compactName (count := RawSize atm c d word)
      (width := RawWidth (RowCount atm)) positive v)))

omit [DecidableEq State] in
private theorem place_raw (word : List Bool) (second : Bool)
    (v : (Fin (core (k := k) (State := State) c d word) ⊕
      Fin (core (k := k) (State := State) c d word)) ⊕ Fin (RowCount atm)) :
    place atm c d word second (.inl v) = rawName atm c d second word v := by
  rcases v with (i | i) | i <;>
    simp only [place, compactName, Sum.map_inl, Sum.map_inr, guardVar_name, Sum.elim_inl,
      Sum.elim_inr, lastPair_succ, Fin.val_cast, bankNumbering_core, bankNumbering_selector,
      rawName, selectorName, nameIn]

omit [DecidableEq State] in
private theorem place_fresh (word : List Bool) (second : Bool) (q i : ℕ) :
    place atm c d word second (.inr (q, i)) = freshAt atm c d second word q i := by
  by_cases h : q < RawSize atm c d word ∧ i < RawWidth (RowCount atm)
  · simp only [place, compactName, dite_eq_left h, Sum.map_inr, guardVar_name, Sum.elim_inr,
      lastPair_succ, Fin.val_cast, bankNumbering_split, freshAt, ite_eq_left h, nameIn,
      G3NativeIndex.splitIndex]
  · simp only [place, compactName, dite_eq_right h, Sum.map_inr, guardVar_name, Sum.elim_inr,
      lastPair_succ, Fin.val_cast, bankNumbering_core, freshAt, ite_eq_right h, nameIn]

private theorem numericStep_eq (word : List Bool) (second : Bool) :
    numericStep atm c d second word =
      (rawFormula (table atm word (radius c d word))).to3CNF.relabel
        (place atm c d word second) := by
  let φ := rawFormula (table atm word (radius c d word))
  have hlen : φ.length = RawSize atm c d word := length_rawFormula _
  change _ = φ.to3CNF.relabel _
  rw [numericStep, ← hlen, to3CNF_eq_flatMap_splitAt, CNF.relabel, List.map_flatMap]
  apply List.flatMap_congr
  intro q hq
  have hb : q < RawSize atm c d word := hlen ▸ List.mem_range.mp hq
  have hname : place atm c d word second ∘ Sum.inl = rawName atm c d second word :=
    funext (place_raw atm c d word second)
  have hfresh :
      (fun i => place atm c d word second (.inr (q, i))) = freshAt atm c d second word q :=
    funext (place_fresh atm c d word second q)
  rw [splitAt_relabel_eq, hname, hfresh, numericRawAt_eq atm c d second word q hb]

private noncomputable def castNext (word : List Bool) :
    CNF (Fin (lastPair atm c d word + 1) ⊕ Fin (lastPair atm c d word + 1)) :=
  let cast := Fin.cast (lastPair_succ atm c d word).symm
  (G3NativeGame.next atm word (radius c d word)).relabel (Sum.map cast cast)

private theorem numericStep_eq_castNext (word : List Bool) (second : Bool) :
    numericStep atm c d second word =
      ((castNext atm c d word).relabel (guardVar second)).relabel varIndex := by
  rw [numericStep_eq, castNext, G3NativeGame.next, nextFormula]
  simp only [CNF.relabel_comp]
  rfl

private theorem numericLoss_eq (word : List Bool) (second : Bool) :
    numericLoss atm c d second word =
      CNF.relabel varIndex (G3LossGuard.guardedClock second
        (guardEndpoint (lastPair atm c d word) second)
        ((castNext atm c d word).relabel (guardVar second))) := by
  rw [numericLoss, emitClock_eq_illDNF, guardTerms_eq, numericStep_eq_castNext,
    G3LossGuard.guardedClock, relabelLoss_eq]

private theorem initialPosition_cast {n m : ℕ} (hm : n = m + 1) (positive : 0 < n)
    (step : CNF (Fin n ⊕ Fin n)) (bank : Fin n → Bool) :
    initialPositionOfPositive positive step bank =
      initialPosition (step.relabel (Sum.map (Fin.cast hm) (Fin.cast hm)))
        (bank ∘ Fin.cast hm.symm) := by
  subst n
  have hcast : Sum.map (Fin.cast (rfl : m + 1 = m + 1)) (Fin.cast (rfl : m + 1 = m + 1)) =
      _root_.id := by
    funext v
    cases v <;> rfl
  have hbank : bank ∘ Fin.cast (rfl : m + 1 = m + 1) = bank := by
    funext i
    exact congrArg bank (Fin.ext rfl)
  change initialPosition step bank = _
  rw [hcast, CNF.relabel_id, hbank]

private theorem emitGame_eq (word : List Bool) :
    emitGame atm c d word = instanceFromView atm word (c * word.length + d) := by
  have hm := (lastPair_succ atm c d word).symm
  calc
    _ = initialPosition (castNext atm c d word)
        (initialBank atm word (radius c d word) ∘ Fin.cast hm.symm) := by
      simp only [emitGame, initialPosition, Guards.position, nextGuards, clockPosition]
      rw [numericLoss_eq atm c d word false, numericLoss_eq atm c d word true,
        tabulate_initialSecondBits atm word (radius c d word) (lastPair atm c d word) hm]
      congr 1
      simp only [tabulate, Function.comp_def, List.ofFn_const]
      exact congrArg (fun len => List.replicate len false) (by omega)
    _ = _ := (initialPosition_cast hm (budget_positive atm word (radius c d word))
      (G3NativeGame.next atm word (radius c d word))
      (initialBank atm word (radius c d word))).symm

private theorem emitGame_mem_iff (word : List Bool)
    (hspace : atm.toPTM.toNTM.RunsInSpace word (c * word.length + d)) :
    emitGame atm c d word ∈ G3 ↔ atm.Accepts word :=
  (emitGame_eq atm c d word) ▸ instanceFromView_mem_iff atm word (c * word.length + d) hspace

end Turing.MultiTapeATM.G3GameEmitterCorrect

/-!
## Output length of the framed G₃ reduction

The transition table has fixed height. The moving tape window contributes
linearly many slots per row, and splitting a bounded-width clause contributes
only constantly many clauses. Binary variable names account for the logarithm.
-/

namespace Turing.MultiTapeATM.G3GameSize

open Cslib.Complexity Cslib.Logic.PL
open Cslib.Complexity.G3BankLayout (BankSize)
open Cslib.Complexity.G3IndexedRow (Stride)
open Cslib.Complexity.G3SuccessorCompiler (BankLength RawCount RawWidth length_of_mem_rawFormula
  length_rawFormula nextFormula rawFormula)
open G3NativeCompiler (HeaderSize)
open G3NativeGame (Budget ChecksPerRow CoreLength RowCount budget_positive initialBank
  initialPositionOfPositive instanceFromView next_width table table_width)
open G3NativeIndex (initialPosition_length_le)

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
variable (atm : MultiTapeATM k Bool State) (c d : ℕ)

private theorem affine_le (a b n : ℕ) : a * n + b ≤ (a + b) * (n + 1) := by
  have h : (a + b) * (n + 1) = a * n + b + (b * n + a) := by ring
  omega

private theorem native_dimensions_le :
    ∃ B S : ℕ, ∀ word : List Bool,
      Budget atm word (4 * (c * word.length + d)) ≤ B * (word.length + 1) ∧
      (G3NativeGame.next atm word (4 * (c * word.length + d))).length ≤
        S * (word.length + 1) := by
  let R := RowCount atm
  let W := RawWidth R
  let H := HeaderSize State
  let A := 1 + 16 * k * c + (H + 2 + k * (16 * d + 2))
  let T := 5 + 32 * k * c + (3 * H + 10 + 2 * k + 4 * k * (8 * d + 1))
  refine ⟨A + R + (1 + R * T) * W, (1 + R * T) * W, fun word => ?_⟩
  let n := word.length
  let r := 4 * (c * n + d)
  let u := CoreLength k r n State
  let v := ChecksPerRow k r n State
  have hu : u ≤ A * (n + 1) := by
    convert affine_le (1 + 16 * k * c) (H + 2 + k * (16 * d + 2)) n using 1
    dsimp only [u, CoreLength, H, HeaderSize, r]
    ring
  have hv : v ≤ T * (n + 1) := by
    convert affine_le (5 + 32 * k * c) (3 * H + 10 + 2 * k + 4 * k * (8 * d + 1)) n using 1
    dsimp only [v, ChecksPerRow, Stride, H, r]
    ring
  have hraw : RawCount R v ≤ (1 + R * T) * (n + 1) := by
    calc
      1 + R * v ≤ (n + 1) + R * (T * (n + 1)) :=
        Nat.add_le_add (by omega) (Nat.mul_le_mul_left R hv)
      _ = _ := by ring
  have hR : R ≤ R * (n + 1) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left R (show 1 ≤ n + 1 by omega)
  constructor
  · change u + (R + RawCount R v * W) ≤ _
    calc
      _ ≤ A * (n + 1) + (R * (n + 1) + ((1 + R * T) * (n + 1)) * W) :=
        Nat.add_le_add hu (Nat.add_le_add hR (Nat.mul_le_mul_right W hraw))
      _ = _ := by ring
  · rw [G3NativeGame.next, nextFormula, CNF.relabel, List.length_map, CNF.length_to3CNF]
    have hsplit : ((rawFormula (table atm word r)).map (fun q => max 1 (q.length - 2))).sum ≤
        RawCount R v * W := by
      rw [← length_rawFormula (table atm word r)]
      apply List.sum_map_le_length_mul
      intro q hq
      have h : q.length ≤ W := length_of_mem_rawFormula _ (table_width atm word r) hq
      exact max_le ((by decide : 1 ≤ 5).trans (le_max_right R 5)) ((Nat.sub_le _ _).trans h)
    exact hsplit.trans ((Nat.mul_le_mul_right W hraw).trans_eq (by ring))

private theorem framed_length_le {n : ℕ} (h : 0 < n)
    (step : CNF (Fin n ⊕ Fin n)) (bank : Fin n → Bool)
    (hwidth : ∀ q ∈ step, q.length ≤ 3) :
    let bits := 8 * (n + 1)
    let terms := (2 * (n + 1)) * (2 ^ 8 + 2 ^ 12) + 2 ^ 4 * step.length
    (encG3Binary (initialPositionOfPositive h step bank)).length ≤
      6 + 2 * bits + 3 * terms * (2 * (12 * (4 * (Nat.log2 bits + 1) + 5)) + 1) := by
  cases n with
  | zero => omega
  | succ m =>
    have he : 2 * (m + 1 + 1) = 2 * m + 4 := by omega
    simpa only [initialPositionOfPositive, Nat.succ_eq_add_one, he] using
      initialPosition_length_le step bank hwidth

private theorem instanceFromView_length_le :
    ∃ K : ℕ, ∀ word : List Bool,
      (encG3Binary (instanceFromView atm word (c * word.length + d))).length ≤
        K * (word.length + 1) * Nat.log2 (word.length + 2) := by
  obtain ⟨B, S, hsize⟩ := native_dimensions_le atm c d
  let C := 8 * (B + 1)
  let D := 2 * (B + 1) * (2 ^ 8 + 2 ^ 12) + 2 ^ 4 * S
  let H := (C + 2).size + 2
  let J := 96 * H + 217
  refine ⟨6 + 2 * C + 3 * D * (96 + J), fun word => ?_⟩
  let n := word.length
  let r := 4 * (c * n + d)
  let L := Nat.log2 (n + 2)
  have hL : 1 ≤ L := by
    rw [show L = Nat.log 2 (n + 2) from Nat.log2_eq_log_two]
    exact Nat.le_log_of_pow_le (by decide) (by omega)
  let b := Budget atm word r
  let bits := 8 * (b + 1)
  let terms := (2 * (b + 1)) * (2 ^ 8 + 2 ^ 12) + 2 ^ 4 * (G3NativeGame.next atm word r).length
  have hsize' : b ≤ B * (n + 1) ∧
      (G3NativeGame.next atm word r).length ≤ S * (n + 1) := hsize word
  have hb : b + 1 ≤ (B + 1) * (n + 1) :=
    (Nat.add_le_add hsize'.1 (show 1 ≤ n + 1 by omega)).trans_eq (by ring)
  have hbits : bits ≤ C * (n + 1) := (Nat.mul_le_mul_left 8 hb).trans_eq (by dsimp only [C]; ring)
  have hterms : terms ≤ D * (n + 1) := by
    calc
      _ ≤ (2 * ((B + 1) * (n + 1))) * (2 ^ 8 + 2 ^ 12) + 2 ^ 4 * (S * (n + 1)) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hb))
          (Nat.mul_le_mul_left _ hsize'.2)
      _ = _ := by dsimp only [D]; ring
  have hlogArg : bits ≤ (n + 2) * (C * 2 ^ (0 * 0)) := by
    calc
      bits ≤ C * (n + 1) := hbits
      _ ≤ C * (n + 2) := Nat.mul_le_mul_left C (by omega)
      _ = _ := by
        rw [Nat.zero_mul, pow_zero, Nat.mul_one, Nat.mul_comm C (n + 2)]
  have hlog : Nat.log2 bits ≤ L + H := by
    exact (Nat.log2_mono_le (show bits ≤ bits + 2 by omega)).trans (by
      simpa only [Nat.zero_mul, Nat.add_zero, Nat.add_assoc] using
        Nat.log2_add_two_of_exp_bound hlogArg)
  have hJL : J ≤ J * L := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left J hL
  have hword : 2 * (12 * (4 * (Nat.log2 bits + 1) + 5)) + 1 ≤ (96 + J) * L := by
    calc
      _ = 96 * Nat.log2 bits + 217 := by ring
      _ ≤ 96 * (L + H) + 217 := Nat.add_le_add_right (Nat.mul_le_mul_left 96 hlog) _
      _ = 96 * L + J := by dsimp only [J]; ring
      _ ≤ 96 * L + J * L := Nat.add_le_add_left hJL _
      _ = _ := by ring
  have hframe : (encG3Binary (instanceFromView atm word (c * n + d))).length ≤
      6 + 2 * bits + 3 * terms * (2 * (12 * (4 * (Nat.log2 bits + 1) + 5)) + 1) :=
    framed_length_le (budget_positive atm word r) (G3NativeGame.next atm word r)
      (initialBank atm word r) (fun _ => next_width atm word r)
  have hpref : 6 + 2 * bits ≤ (6 + 2 * C) * (n + 1) * L := by
    calc
      _ ≤ 6 * (n + 1) + 2 * (C * (n + 1)) :=
        Nat.add_le_add (by omega) (Nat.mul_le_mul_left 2 hbits)
      _ = (6 + 2 * C) * (n + 1) := by ring
      _ ≤ _ := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left ((6 + 2 * C) * (n + 1)) hL
  exact hframe.trans
    ((Nat.add_le_add hpref (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hterms) hword)).trans_eq
      (by ring))

end Turing.MultiTapeATM.G3GameSize
