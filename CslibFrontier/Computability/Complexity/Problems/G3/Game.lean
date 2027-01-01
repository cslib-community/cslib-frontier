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
-- Uses the private paced views, transition rows, and work-window compiler.
import all CslibFrontier.Computability.Complexity.Problems.G3.MachineRows
import CslibFrontier.Computability.Circuit.Boolean.Tseitin
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.BitsGetElem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Equality
import CslibFrontier.Computability.Machines.Turing.MultiTape.InputAt
import CslibFrontier.Logics.Propositional.CNF
import CslibFrontier.Logics.Propositional.CNF.ExactlyOne
import CslibFrontier.Logics.Propositional.CNF.ThreeCNF
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The game for a bounded-space alternating machine

The two banks store the previous and proposed machine configurations. Selector variables choose a
transition row; fresh variables keep its clauses short.

## Main results

`instanceFromView_mem_iff` relates a bounded-space machine's acceptance to a game win.

## References

* [Stockmeyer and Chandra, *Provably Difficult Combinatorial Games*][StockmeyerChandra1979]
-/

-- This companion module shares implementation details, not a public API.
set_option linter.privateModule false

/-!
## Compact banks for successor witnesses

The old bank contributes only core bits. The new bank carries its core, row selectors,
and bounded clause-splitting witnesses. A rectangular clause/offset block gives each
possible witness a name without counting the splits preceding it.
-/

namespace Cslib.Complexity.G3BankLayout

open Cslib.Logic.PL

variable {core selectors count width : ℕ}

/-- Old and new configuration bits, row selectors, and unbounded split names, respectively. -/
private abbrev FormulaBit (core selectors : ℕ) :=
  ((Fin core ⊕ Fin core) ⊕ Fin selectors) ⊕ (ℕ × ℕ)

/-- The number of bits reserved in each bank, including its witness capacity. -/
private abbrev BankSize (core selectors count width : ℕ) :=
  core + (selectors + count * width)

private def bankNumbering :
    (Fin core ⊕ Fin selectors ⊕ (Fin count × Fin width)) ≃
      Fin (BankSize core selectors count width) :=
  let aux := ((Equiv.refl (Fin selectors)).sumCongr finProdFinEquiv).trans finSumFinEquiv
  ((Equiv.refl (Fin core)).sumCongr aux).trans finSumFinEquiv

private theorem bankNumbering_core (i : Fin core) :
    (bankNumbering (selectors := selectors) (count := count) (width := width) (.inl i)).val =
      i.val := rfl

private theorem bankNumbering_selector (i : Fin selectors) :
    (bankNumbering (core := core) (count := count) (width := width) (.inr (.inl i))).val =
      core + i.val := rfl

private theorem bankNumbering_split (j : Fin count) (i : Fin width) :
    (bankNumbering (core := core) (selectors := selectors) (.inr (.inr (j, i)))).val =
      core + (selectors + (i.val + width * j.val)) := rfl

private def coreOf (bank : Fin (BankSize core selectors count width) → Bool) : Fin core → Bool :=
  fun i => bank (bankNumbering (selectors := selectors) (count := count) (width := width) (.inl i))

private def compactName (positive : 0 < core) :
    FormulaBit core selectors →
      Fin (BankSize core selectors count width) ⊕ Fin (BankSize core selectors count width)
  | .inl (.inl (.inl i)) => .inl (bankNumbering (.inl i))
  | .inl (.inl (.inr i)) => .inr (bankNumbering (.inl i))
  | .inl (.inr i) => .inr (bankNumbering (.inr (.inl i)))
  | .inr (j, i) =>
    if h : j < count ∧ i < width then
      .inr (bankNumbering (.inr (.inr (⟨j, h.1⟩, ⟨i, h.2⟩))))
    else .inr (bankNumbering (.inl ⟨0, positive⟩))

private def witnessBank (s : FormulaBit core selectors → Bool) :
    Fin (BankSize core selectors count width) → Bool := fun i =>
  match bankNumbering.symm i with
  | .inl bit => s (.inl (.inl (.inr bit)))
  | .inr (.inl row) => s (.inl (.inr row))
  | .inr (.inr (j, l)) => s (.inr (j.val, l.val))

private theorem eval_compact_iff (positive : 0 < core) (φ : CNF (FormulaBit core selectors))
    (support : ∀ v : ℕ × ℕ, Sum.inr v ∈ φ.vars → v.1 < count ∧ v.2 < width)
    (old : Fin (BankSize core selectors count width) → Bool) (next : Fin core → Bool) :
    (∃ new : Fin (BankSize core selectors count width) → Bool,
        coreOf (selectors := selectors) (count := count) (width := width) new = next ∧
        (φ.relabel (compactName positive)).eval (Sum.elim old new) = true) ↔
      ∃ s : FormulaBit core selectors → Bool,
        (∀ i, s (.inl (.inl (.inl i))) =
          coreOf (selectors := selectors) (count := count) (width := width) old i) ∧
        (∀ i, s (.inl (.inl (.inr i))) = next i) ∧ φ.eval s = true := by
  simp only [CNF.eval_relabel]
  constructor
  · rintro ⟨new, hn, h⟩
    exact ⟨_, fun _ => rfl, fun i => congrFun hn i, h⟩
  · rintro ⟨s, ho, hn, h⟩
    let new := witnessBank (count := count) (width := width) s
    refine ⟨new, funext fun i => ?_, ?_⟩
    · simpa only [coreOf, new, witnessBank, Equiv.symm_apply_apply] using hn i
    · refine (CNF.eval_congr ?_).trans h
      intro v hv
      rcases v with ((i | i) | i) | ⟨j, l⟩
      · exact (ho i).symm
      · simp only [Function.comp_apply, compactName, Sum.elim_inr, new, witnessBank,
          Equiv.symm_apply_apply]
      · simp only [Function.comp_apply, compactName, Sum.elim_inr, new, witnessBank,
          Equiv.symm_apply_apply]
      · have hb := support (j, l) hv
        simp only [Function.comp_apply, compactName, dite_eq_left hb, Sum.elim_inr, new,
          witnessBank,
          Equiv.symm_apply_apply]

end Cslib.Complexity.G3BankLayout

/-!
## Clauses for a shared transition selector (unchecked draft)

A selected transition entry dictates all of its cell copies and writes. A guarded
copy fits in width three. At a clamped input end, combine the two possible incoming
markers with an unguarded OR gate and then guard the copy from that fresh wire.
-/

namespace Cslib.Complexity.G3SuccessorClause

open Cslib.Logic.PL
open Cslib.Circuits.Boolean (tseitinClause forall_eval_tseitinClause_iff length_tseitinClause)
open _root_.Turing (inputAt moveInputPos moveInputPosNat val_moveInputPos_eq_moveInputPosNat
  le_add_one_of_moveInputPosNat_eq)
open Turing.MultiTapeTM ComputableInLogSpace

variable {V : Type*}

private structure TransitionRow (V : Type*) where
  selector : V
  checks : CNF V

private def guardedChecks (row : TransitionRow V) : CNF V :=
  row.checks.map fun c => (row.selector, false) :: c

private theorem eval_guardedChecks (s : V → Bool) (row : TransitionRow V) :
    (guardedChecks row).eval s = true ↔ s row.selector = true → row.checks.eval s = true := by
  rw [CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  constructor
  · intro h hs c hc
    have hv := h _ (List.mem_map_of_mem hc)
    simpa [hs] using hv
  · intro h c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    by_cases hs : s row.selector = true
    · simpa [hs] using h hs d hd
    · simp [Bool.eq_false_iff.mpr hs]

private def selectorTable (rows : List (TransitionRow V)) : CNF V :=
  CNF.atLeastOne (rows.map TransitionRow.selector) ++ rows.flatMap guardedChecks

private theorem eval_selectorTable (s : V → Bool) (rows : List (TransitionRow V)) :
    (selectorTable rows).eval s = true ↔
      (∃ row ∈ rows, s row.selector = true) ∧
        ∀ row ∈ rows, s row.selector = true → row.checks.eval s = true := by
  rw [selectorTable, CNF.eval_append, Bool.and_eq_true, CNF.eval_atLeastOne,
    CNF.eval_flatMap_eq_true_iff]
  exact and_congr
    ⟨fun ⟨_, hs, ht⟩ => by
      obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hs
      exact ⟨row, hr, ht⟩,
      fun ⟨row, hr, ht⟩ => ⟨row.selector, List.mem_map_of_mem hr, ht⟩⟩
    (forall_congr' fun row => forall_congr' fun _ => eval_guardedChecks s row)

private theorem selectorTable_extend_iff (s : V → Bool) (rows : List (TransitionRow V)) :
    (∃ t : V ⊕ (ℕ × ℕ) → Bool, t ∘ Sum.inl = s ∧ (selectorTable rows).to3CNF.eval t = true) ↔
      (∃ row ∈ rows, s row.selector = true) ∧
        ∀ row ∈ rows, s row.selector = true → row.checks.eval s = true := by
  rw [← eval_selectorTable]
  constructor
  · rintro ⟨t, ht, he⟩
    rw [← ht]
    exact CNF.eval_comp_inl_of_eval_to3CNF he
  · intro hs
    exact ⟨(selectorTable rows).to3CNFAssignment s, rfl, CNF.eval_to3CNF_to3CNFAssignment hs⟩

private def indexedRow {n : ℕ} (checks : Fin n → CNF V) (i : Fin n) : TransitionRow (V ⊕ Fin n) :=
  ⟨.inr i, (checks i).relabel Sum.inl⟩

private theorem indexedRows_extend_iff {n : ℕ} (checks : Fin n → CNF V) (s : V → Bool) :
    (∃ t : (V ⊕ Fin n) ⊕ (ℕ × ℕ) → Bool, (fun v => t (.inl (.inl v))) = s ∧
      (selectorTable (List.ofFn (indexedRow checks))).to3CNF.eval t = true) ↔
      ∃ i, (checks i).eval s = true := by
  constructor
  · rintro ⟨t, hs, hcheck⟩
    let a := t ∘ Sum.inl
    obtain ⟨⟨row, hr, hsel⟩, hrows⟩ :=
      (selectorTable_extend_iff a _).mp ⟨t, rfl, hcheck⟩
    have hrow := hrows row hr hsel
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    change ((checks i).relabel Sum.inl).eval a = true at hrow
    rw [CNF.eval_relabel] at hrow
    change (checks i).eval (fun v => t (.inl (.inl v))) = true at hrow
    rw [hs] at hrow
    exact ⟨i, hrow⟩
  · rintro ⟨i, hi⟩
    let a : V ⊕ Fin n → Bool := Sum.elim s fun j => decide (j = i)
    have hrow : indexedRow checks i ∈ List.ofFn (indexedRow checks) :=
      List.mem_ofFn.mpr ⟨i, rfl⟩
    have hall : ∀ row ∈ List.ofFn (indexedRow checks),
        a row.selector = true → row.checks.eval a = true := by
      intro row hr hs
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
      have he : j = i := of_decide_eq_true hs
      subst j
      change ((checks i).relabel Sum.inl).eval a = true
      rw [CNF.eval_relabel]
      exact hi
    obtain ⟨t, ht, htcheck⟩ := (selectorTable_extend_iff a _).mpr
      ⟨⟨indexedRow checks i, hrow, decide_eq_true rfl⟩, hall⟩
    exact ⟨t, funext fun v => congrFun ht (.inl v), htcheck⟩

private theorem inputAt_logSpace :
    ComputableInLogSpace (fun p : List Bool × ℕ => inputAt p.1 p.2)
      (encProd encBits encUnary) (encSilentOption encBool) := by
  have hword := fst encBits encUnary
  have hpos := snd encBits encUnary
  have hread := computableInLogSpace_bitsGetElem?.comp'
    (hword.pair (hpos.unarySub (.const 1)).unaryToBinary)
  refine ((hpos.equal (.const 0)).ite (.const none) hread).congr_fun ?_
  rintro ⟨word, j⟩
  cases j <;> simp

private theorem moveInputPosNat_logSpace (d : SignType) :
    ComputableInLogSpace (fun p : List Bool × ℕ => moveInputPosNat p.1.length p.2 d)
      (encProd encBits encUnary) encUnary := by
  have hlength := (bitsLength.comp' (fst encBits encUnary)).unaryAdd (.const 1)
  have hpos := snd encBits encUnary
  cases d with
  | zero =>
    refine (hlength.unaryMin hpos).congr_fun fun ⟨word, j⟩ => ?_
    simp only [moveInputPosNat, SignType.coe_zero, add_zero]
    omega
  | neg_one =>
    refine (hlength.unaryMin (hpos.unarySub (.const 1))).congr_fun fun ⟨word, j⟩ => ?_
    simp only [moveInputPosNat, SignType.coe_neg_one]
    omega
  | one =>
    refine (hlength.unaryMin (hpos.unaryAdd (.const 1))).congr_fun fun ⟨word, j⟩ => ?_
    simp only [moveInputPosNat, SignType.coe_one]
    omega

private theorem splitAux_supported {A : Type*} (P : A → Prop) (fresh : ℕ → A)
    (j : ℕ) (carry : Literal A) (rest : Clause A) :
    P carry.1 → (∀ l ∈ rest, P l.1) →
      (∀ k, j ≤ k → k < j + rest.length + 1 → P (fresh k)) →
      ∀ c ∈ Clause.splitAux fresh j carry rest, ∀ l ∈ c, P l.1 := by
  fun_induction Clause.splitAux fresh j carry rest with
  | case1 j carry b c d rest ih =>
    intro hcarry hrest hfresh emitted he l hl
    rcases List.mem_cons.mp he with rfl | he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact hcarry
      · exact hrest _ (List.mem_cons.mpr (Or.inl rfl))
      · exact hfresh j le_rfl (by omega)
    · refine ih (hfresh j le_rfl (by omega))
        (fun a ha => hrest a (List.mem_cons_of_mem _ ha)) (fun k hk hbound => ?_) emitted he l hl
      apply hfresh k (by omega)
      simp only [List.length_cons] at hbound ⊢
      omega
  | case2 j carry rest _ =>
    intro hcarry hrest _ emitted he l hl
    obtain rfl := List.mem_singleton.mp he
    rcases List.mem_cons.mp hl with rfl | hl
    · exact hcarry
    · exact hrest l hl

private theorem split3_supported {A : Type*} (P : A → Prop) (fresh : ℕ → A) (raw : Clause A)
    (hraw : ∀ l ∈ raw, P l.1) (hfresh : ∀ k < raw.length, P (fresh k)) :
    ∀ c ∈ Clause.split3 fresh 0 raw, ∀ l ∈ c, P l.1 := by
  cases raw with
  | nil =>
    intro c hc l hl
    obtain rfl := List.mem_singleton.mp hc
    exact (List.not_mem_nil hl).elim
  | cons carry rest =>
    refine splitAux_supported P fresh 0 carry rest (hraw _ (List.mem_cons.mpr (Or.inl rfl)))
      (fun l hl => hraw l (List.mem_cons_of_mem _ hl)) fun k _ hk => ?_
    exact hfresh k (by simpa only [Nat.zero_add, List.length_cons] using hk)

private theorem split_variable_bounds (φ : CNF V) {width : ℕ}
    (hwidth : ∀ c ∈ φ, c.length ≤ width) {c : Clause (V ⊕ (ℕ × ℕ))}
    (hc : c ∈ φ.to3CNF) {q k : ℕ} {sign : Bool} (hl : (.inr (q, k), sign) ∈ c) :
    q < φ.length ∧ k < width := by
  obtain ⟨⟨raw, i⟩, hslot, hc⟩ := List.mem_flatMap.mp hc
  have hiRaw : φ[i]? = some raw := List.mem_zipIdx_iff_getElem?.mp hslot
  obtain ⟨hi, hraw⟩ := List.getElem?_eq_some_iff.mp hiRaw
  have hmem : raw ∈ φ := hraw ▸ List.getElem_mem hi
  let P : V ⊕ (ℕ × ℕ) → Prop := Sum.elim (fun _ => True) fun p => p.1 = i ∧ p.2 < width
  have hleft : ∀ l ∈ raw.relabel Sum.inl, P l.1 := by
    intro l hl
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl
    exact True.intro
  have hlength : (raw.relabel (Sum.inl : V → V ⊕ (ℕ × ℕ))).length ≤ width := by
    simpa only [Clause.relabel, List.length_map] using hwidth raw hmem
  have haux : ∀ j < (raw.relabel Sum.inl).length, P (.inr (i, j)) :=
    fun j hj => ⟨rfl, hj.trans_le hlength⟩
  have h := split3_supported P (fun j => .inr (i, j)) _ hleft haux c hc _ hl
  change q = i ∧ k < width at h
  exact ⟨h.1.symm ▸ hi, h.2⟩

private theorem zipIdx_eq_ofFn (φ : CNF V) :
    φ.zipIdx = List.ofFn (fun i : Fin φ.length => (φ[i.val], i.val)) := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp [List.getElem_zipIdx]

end Cslib.Complexity.G3SuccessorClause

/-!
## A successor CNF with fixed clause addresses

The first clause activates a row selector. Read the other clauses as a rectangular
grid of guarded row checks. Width-three splitting reserves a rectangular block of
fresh names, and the new bank supplies all witness values.
-/

namespace Cslib.Complexity.G3SuccessorCompiler

open Cslib.Logic.PL
open G3BankLayout (BankSize compactName coreOf eval_compact_iff)
open G3IndexedRow (guardedGridClause guardedGrid_order)
open G3SuccessorClause (indexedRow indexedRows_extend_iff selectorTable guardedChecks
  split_variable_bounds)

variable {core rows stride : ℕ}

private abbrev Table (core rows stride : ℕ) :=
  Fin rows → Fin stride → Clause (Fin core ⊕ Fin core)

private abbrev RawCount (rows stride : ℕ) := 1 + rows * stride

private abbrev RawWidth (rows : ℕ) := max rows 5

private abbrev BankLength (core rows stride : ℕ) :=
  BankSize core rows (RawCount rows stride) (RawWidth rows)

private def bankCore (bank : Fin (BankLength core rows stride) → Bool) : Fin core → Bool :=
  coreOf (selectors := rows) (count := RawCount rows stride) (width := RawWidth rows) bank

private def rawFormula (table : Table core rows stride) :
    CNF ((Fin core ⊕ Fin core) ⊕ Fin rows) :=
  CNF.atLeastOne (List.ofFn Sum.inr) ++
    List.ofFn (guardedGridClause Sum.inr (fun r s => (table r s).relabel Sum.inl))

private theorem rawFormula_eq_selectorTable (table : Table core rows stride) :
    rawFormula table = selectorTable (List.ofFn (indexedRow (fun r => List.ofFn (table r)))) := by
  rw [rawFormula, selectorTable, guardedGrid_order]
  congr 1
  · simp only [List.map_ofFn, Function.comp_def, indexedRow]
  · rw [List.flatMap_def, List.map_ofFn]
    congr 1
    apply congrArg List.ofFn
    funext r
    simp only [Function.comp_apply, guardedChecks, indexedRow, CNF.relabel, List.map_ofFn]
    rfl

private theorem length_rawFormula (table : Table core rows stride) :
    (rawFormula table).length = RawCount rows stride := by
  simp only [rawFormula, CNF.atLeastOne, List.length_append, List.length_cons, List.length_nil,
    Nat.zero_add, List.length_ofFn]

private theorem length_of_mem_rawFormula (table : Table core rows stride)
    (hwidth : ∀ r s, (table r s).length ≤ 4) {c : Clause ((Fin core ⊕ Fin core) ⊕ Fin rows)}
    (hc : c ∈ rawFormula table) : c.length ≤ RawWidth rows := by
  rcases List.mem_append.mp hc with hc | hc
  · obtain rfl := List.mem_singleton.mp hc
    rw [List.length_map, List.length_ofFn]
    exact le_max_left _ _
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    change ((table (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2).relabel Sum.inl).length
      + 1 ≤ RawWidth rows
    rw [Clause.length_relabel]
    exact (Nat.succ_le_succ (hwidth _ _)).trans (le_max_right _ _)

private def nextFormula (positive : 0 < core) (table : Table core rows stride) :
    CNF (Fin (BankLength core rows stride) ⊕ Fin (BankLength core rows stride)) :=
  (rawFormula table).to3CNF.relabel (compactName (count := RawCount rows stride)
    (width := RawWidth rows) positive)

private theorem eval_nextFormula_iff (positive : 0 < core) (table : Table core rows stride)
    (hwidth : ∀ r s, (table r s).length ≤ 4)
    (old : Fin (BankLength core rows stride) → Bool) (next : Fin core → Bool) :
    (∃ new : Fin (BankLength core rows stride) → Bool, bankCore new = next ∧
      (nextFormula positive table).eval (Sum.elim old new) = true) ↔
      ∃ r, CNF.eval (Sum.elim (bankCore old) next) (List.ofFn (table r)) = true := by
  have support : ∀ v : ℕ × ℕ, Sum.inr v ∈ (rawFormula table).to3CNF.vars →
      v.1 < RawCount rows stride ∧ v.2 < RawWidth rows := by
    rintro ⟨q, i⟩ hv
    obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp hv
    rw [← length_rawFormula table]
    exact split_variable_bounds _ (fun _ => length_of_mem_rawFormula table hwidth) hc hb
  unfold bankCore nextFormula
  rw [eval_compact_iff positive _ support, rawFormula_eq_selectorTable]
  rw [← indexedRows_extend_iff (fun r => List.ofFn (table r))]
  refine exists_congr fun a => ?_
  constructor
  · rintro ⟨ho, hn, he⟩
    refine ⟨?_, he⟩
    funext v
    rcases v with v | v
    · exact ho v
    · exact hn v
  · rintro ⟨h, he⟩
    exact ⟨fun i => congrFun h (.inl i), fun i => congrFun h (.inr i), he⟩

end Cslib.Complexity.G3SuccessorCompiler

/-!
## Exact move correspondence for the native game

A legal new bank represents some successor view. Each successor view, in turn,
has a legal written bank. The old bank may carry arbitrary witness bits.
-/

namespace Turing.MultiTapeATM.G3NativeGame

open Cslib.Complexity
open Cslib.Logic.PL
open G3PacedViews (Position WinsWithin nextViews start winsWithin_succ_move_iff)
open G3NativeCompiler (HeaderSize compileRow coreFields eval_compiledRow headSlot)
open G3TapeWindow (CoreBit coreVal snapshot)
open G3SuccessorCompiler (BankLength RawCount RawWidth Table bankCore eval_nextFormula_iff
  nextFormula)
open G3BankLayout (bankNumbering coreOf)
open G3IndexedRow (Stride clauseAt clauses length_of_mem_clauses_le slotNumbering)
open G3WriteBlock (bankWinsWithin initialPosition initialPosition_mem_iff relationWinsWithin)

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
variable (atm : MultiTapeATM k Bool State) (word : List Bool) (r : ℕ)

private abbrev CoreLength (k r n : ℕ) (State : Type) [Fintype State] :=
  1 + (Fintype.card (Option State) +
    (Fintype.card OutputSummary + ((n + 2) + k * ((2 * r + 1) * 2))))

private abbrev ChecksPerRow (k r n : ℕ) (State : Type) [Fintype State] :=
  Stride (HeaderSize State) (n + 2) k (2 * r + 1)

private noncomputable abbrev RowCount := (G3NativeRows.rows atm).length

private noncomputable abbrev Budget :=
  BankLength (CoreLength k r word.length State) (RowCount atm) (ChecksPerRow k r word.length State)

private noncomputable def table :
    Table (CoreLength k r word.length State) (RowCount atm) (ChecksPerRow k r word.length State) :=
  let number := CoreBit.numbering k r word.length State
  fun i j => clauseAt (coreFields (Sum.inl ∘ number)) (coreFields (Sum.inr ∘ number))
    (headSlot r) (compileRow atm word r ((G3NativeRows.rows atm)[i.val])) (slotNumbering.symm j)

private theorem table_width (i : Fin (RowCount atm))
    (j : Fin (ChecksPerRow k r word.length State)) :
    (table atm word r i j).length ≤ 4 := by
  apply length_of_mem_clauses_le
  exact List.mem_ofFn.mpr ⟨j, rfl⟩

private noncomputable def next : CNF (Fin (Budget atm word r) ⊕ Fin (Budget atm word r)) :=
  nextFormula (by unfold CoreLength; omega) (table atm word r)

private theorem next_width {c : Clause (Fin (Budget atm word r) ⊕ Fin (Budget atm word r))}
    (hc : c ∈ next atm word r) : c.length ≤ 3 := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  rw [Clause.length_relabel]
  exact CNF.length_le_three_of_mem_to3CNF hd

private noncomputable def core (p : Position k State) :
    Fin (CoreLength k r word.length State) → Bool :=
  coreVal p.secondToMove (snapshot r p.view) ∘ (CoreBit.numbering k r word.length State).symm

private theorem eval_table_row (p : Position k State) (hword : p.view.input = word)
    (hsize : ∀ t, (p.view.workTapes t).spaceUsed ≤ r + 1)
    (i : Fin (RowCount atm)) (bits : Fin (CoreLength k r word.length State) → Bool) :
    let row := (G3NativeRows.rows atm)[i.val]
    CNF.eval (Sum.elim (core word r p) bits) (List.ofFn (table atm word r i)) = true ↔
      G3NativeRows.enabled atm p row ∧ bits =
        core word r ⟨!(G3NativeRows.sourceTurn atm row), G3NativeRows.target p.view row⟩ := by
  let number := CoreBit.numbering k r word.length State
  let row := (G3NativeRows.rows atm)[i.val]
  have h := eval_compiledRow atm word p hword r row hsize (Sum.inl ∘ number) (Sum.inr ∘ number)
    (Sum.elim (core word r p) bits) (fun b => by
      simp only [Function.comp_apply, Sum.elim_inl, core, number, Equiv.symm_apply_apply])
  change _ ↔ G3NativeRows.enabled atm p row ∧ _
  rw [show (List.ofFn (table atm word r i) : CNF _) =
    clauses (coreFields (Sum.inl ∘ number)) (coreFields (Sum.inr ∘ number)) (headSlot r)
      (compileRow atm word r row) from rfl, h]
  refine and_congr_right (fun _ => ⟨?_, ?_⟩)
  · intro hb
    funext j
    simpa only [number, Function.comp_apply, Sum.elim_inr, Equiv.apply_symm_apply, core] using
      hb (number.symm j)
  · intro hb b
    simpa only [number, Function.comp_apply, Sum.elim_inr, core, Equiv.symm_apply_apply] using
      congrFun hb (number b)

private noncomputable def project (bank : Fin (Budget atm word r) → Bool) :
    Fin (CoreLength k r word.length State) → Bool :=
  bankCore (rows := RowCount atm) (stride := ChecksPerRow k r word.length State) bank

private theorem successor_banks (p : Position k State) (hword : p.view.input = word)
    (hsize : ∀ t, (p.view.workTapes t).spaceUsed ≤ r + 1)
    (old : Fin (Budget atm word r) → Bool) (hold : project atm word r old = core word r p)
    (bits : Fin (CoreLength k r word.length State) → Bool) :
    (∃ new : Fin (Budget atm word r) → Bool, project atm word r new = bits ∧
      (next atm word r).eval (Sum.elim old new) = true) ↔
      ∃ w ∈ nextViews atm p, bits = core word r (p.after w) := by
  unfold next project
  rw [eval_nextFormula_iff _ _ (table_width atm word r)]
  change (∃ i, CNF.eval (Sum.elim (project atm word r old) bits)
    (List.ofFn (table atm word r i)) = true) ↔ _
  simp only [hold, eval_table_row atm word r p hword hsize]
  constructor
  · rintro ⟨i, he, hb⟩
    let row := (G3NativeRows.rows atm)[i.val]
    have hm : row ∈ G3NativeRows.rows atm := List.getElem_mem i.isLt
    have hw := (G3NativeRows.mem_nextViews_iff_exists_row atm).mpr ⟨row, hm, he, rfl⟩
    refine ⟨G3NativeRows.target p.view row, hw, ?_⟩
    simpa only [Position.after_eq, G3NativeRows.enabled_sourceTurn atm he] using hb
  · rintro ⟨w, hw, hb⟩
    obtain ⟨row, hm, he, rfl⟩ := (G3NativeRows.mem_nextViews_iff_exists_row atm).mp hw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
    exact ⟨⟨i, hi⟩, he, by simpa only [Position.after_eq,
      G3NativeRows.enabled_sourceTurn atm he] using hb⟩

private abbrev Reachable (p : Position k State) :=
  Relation.ReflTransGen atm.toPTM.toNTM.ViewStep (atm.toPTM.toNTM.initView word) p.view

private theorem bank_stages_iff (s : ℕ) (hspace : atm.toPTM.toNTM.RunsInSpace word s)
    (n : ℕ) (p : Position k State) (hp : Reachable atm word p)
    (old : Fin (Budget atm word (4 * s)) → Bool)
    (hold : project atm word (4 * s) old = core word (4 * s) p) :
    bankWinsWithin (next atm word (4 * s)) n p.secondToMove old ↔ WinsWithin atm n p := by
  let step := next atm word (4 * s)
  let represents := fun (bank : Fin (Budget atm word (4 * s)) → Bool) (p : Position k State) =>
    project atm word (4 * s) bank = core word (4 * s) p
  have pairs {p : Position k State} {old} (hp : Reachable atm word p)
      (hold : represents old p) (bits : Fin (CoreLength k (4 * s) word.length State) → Bool) :
      (∃ new, project atm word (4 * s) new = bits ∧ step.eval (Sum.elim old new) = true) ↔
        ∃ w ∈ nextViews atm p, bits = core word (4 * s) (p.after w) := by
    obtain ⟨_, hrep⟩ := MultiTapeNTM.exists_computationPath_of_viewStep hp
    exact successor_banks atm word (4 * s) p hrep.input
      (MultiTapeNTM.spaceUsed_workTapes_le hspace hp) old hold bits
  have sound {p : Position k State} {old new} (hp : Reachable atm word p)
      (hold : represents old p) (he : step.eval (Sum.elim old new) = true) :
      ∃ w ∈ nextViews atm p, represents new (p.after w) :=
    (pairs hp hold _).mp ⟨new, rfl, he⟩
  have complete {p : Position k State} {old} (hp : Reachable atm word p)
      (hold : represents old p) (w : FiniteCfg k Bool State) (hw : w ∈ nextViews atm p) :
      ∃ new, represents new (p.after w) ∧ step.eval (Sum.elim old new) = true :=
    (pairs hp hold _).mpr ⟨w, hw, rfl⟩
  change bankWinsWithin step n p.secondToMove old ↔ _
  change represents old p at hold
  induction n generalizing p old with
  | zero =>
    change bankWinsWithin step 0 p.secondToMove old ↔
      p.secondToMove = true ∧ nextViews atm p = []
    cases p.secondToMove
    · simp [relationWinsWithin]
    · change (∀ w, step.eval (Sum.elim old w) = true → False) ↔
        true = true ∧ nextViews atm p = []
      simp only [eq_self, true_and, List.eq_nil_iff_forall_not_mem]
      refine ⟨fun h w hw => ?_, fun h new he => ?_⟩
      · obtain ⟨new, _, he⟩ := complete hp hold w hw
        exact h new he
      · obtain ⟨w, hw, _⟩ := sound hp hold he
        exact h w hw
  | succ n ih =>
    rw [winsWithin_succ_move_iff]
    have onward (w) (hw : w ∈ nextViews atm p) : Reachable atm word (p.after w) := by
      simpa only [Position.after_eq] using
        (G3NativeRows.reachable_of_mem_nextViews atm hp (w := w) hw)
    cases ht : p.secondToMove
    · simp only [relationWinsWithin, Bool.false_eq_true, ite_false]
      constructor
      · rintro ⟨new, he, hwin⟩
        obtain ⟨w, hw, hrep⟩ := sound hp hold he
        exact ⟨w, hw, (ih _ (onward w hw) _ hrep).mp (by
          simpa only [Position.after_eq, ht, Bool.not_false] using hwin)⟩
      · rintro ⟨w, hw, hwin⟩
        obtain ⟨new, hrep, he⟩ := complete hp hold w hw
        exact ⟨new, he, by
          simpa only [Position.after_eq, ht, Bool.not_false] using
            (ih _ (onward w hw) _ hrep).mpr hwin⟩
    · simp only [relationWinsWithin, ite_true]
      constructor
      · intro h w hw
        obtain ⟨new, hrep, he⟩ := complete hp hold w hw
        exact (ih _ (onward w hw) _ hrep).mp (by
          simpa only [Position.after_eq, ht, Bool.not_true] using h new he)
      · intro h new he
        obtain ⟨w, hw, hrep⟩ := sound hp hold he
        simpa only [Position.after_eq, ht, Bool.not_true] using
          (ih _ (onward w hw) _ hrep).mpr (h w hw)

private noncomputable def initialBank (i : Fin (Budget atm word r)) : Bool :=
  let number := bankNumbering (core := CoreLength k r word.length State) (selectors := RowCount atm)
    (count := RawCount (RowCount atm) (ChecksPerRow k r word.length State))
    (width := RawWidth (RowCount atm))
  match number.symm i with
  | .inl j => core word r (start atm word) j
  | .inr _ => false

private theorem project_initialBank : project atm word r (initialBank atm word r) =
    core word r (start atm word) := by
  funext i
  simp only [project, bankCore, coreOf, initialBank, Equiv.symm_apply_apply]

private noncomputable def initialPositionOfPositive {n : ℕ} (h : 0 < n)
    (step : CNF (Fin n ⊕ Fin n)) (bank : Fin n → Bool) : G3Instance :=
  match n with
  | 0 => (Nat.not_lt_zero _ h).elim
  | _ + 1 => initialPosition step bank

private theorem initialPositionOfPositive_mem_iff {n : ℕ} (h : 0 < n)
    (step : CNF (Fin n ⊕ Fin n)) (bank : Fin n → Bool)
    (hwidth : ∀ c ∈ step, c.length ≤ 3) :
    initialPositionOfPositive h step bank ∈ G3 ↔ ∃ k, bankWinsWithin step k false bank := by
  cases n with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ n => exact initialPosition_mem_iff step bank hwidth

omit [DecidableEq State] in
private theorem budget_positive : 0 < Budget atm word r := by
  unfold Budget BankLength G3BankLayout.BankSize CoreLength
  omega

private noncomputable def instanceFromView (s : ℕ) : G3Instance :=
  initialPositionOfPositive (budget_positive atm word (4 * s)) (next atm word (4 * s))
    (initialBank atm word (4 * s))

private theorem instanceFromView_mem_iff (s : ℕ) (hspace : atm.toPTM.toNTM.RunsInSpace word s) :
    instanceFromView atm word s ∈ G3 ↔ atm.Accepts word := by
  rw [instanceFromView,
    initialPositionOfPositive_mem_iff _ _ _ (fun _ => next_width atm word (4 * s)),
    G3PacedViews.accepts_iff_exists_winsWithin]
  exact exists_congr fun n => bank_stages_iff atm word s hspace n (start atm word) .refl
    (initialBank atm word (4 * s)) (project_initialBank atm word (4 * s))

end Turing.MultiTapeATM.G3NativeGame
