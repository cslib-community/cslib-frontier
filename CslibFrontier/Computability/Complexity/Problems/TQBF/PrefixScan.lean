/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Alternation
public import CslibFrontier.Computability.Complexity.Problems.TQBF
import CslibFrontier.Computability.Complexity.Problems.TQBF.BindingLookup
import CslibFrontier.Computability.Complexity.Problems.TQBF.RawGuard
import CslibFrontier.Computability.Machines.Turing.MultiTape.Alternating.GuessVerify
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Reader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Recursive
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapesView
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WorkRuns
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step
import CslibFrontier.Logics.Propositional.QBF.Blocks
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.DeriveFintype

/-!
# Native prefix scanning and alternating descent for QBF

The scanner uses the existing frame reader on both levels of framing in `encQBF`. It keeps
the constructor kind in finite control and skips the binary variable field.

The pending-child counter implements `RecursiveEncoding.splitTree_append` at an input head:
on a complete tree it stops at the next bit, in time linear in the encoded tree rather than in
the suffix. End-of-input during a token halts without completing that token. An outer closing
marker is not a validity check for the inner kind frame or for the canonical binary variable.
The scanner does not rewrite or interpret the variable bits.

Each visited node enters the same kind dispatch. A right edge skips the entire left subtree.
A binder appends one chosen binding, and the binding head stays at the end until a variable
leaf rewinds it for lookup. From blank tapes, a universal boot writes the scanner marker and
requires both truth and closure. The finite native machine decides true closed typed formulas
in linear time. On raw words, a deterministic guard rejects malformed syntax before rewinding
and starting this evaluator (`Cslib.Complexity.image_TQBF_mem_ATIME`).
-/

namespace Cslib.Complexity.TQBF

open Cslib.Logic.PL _root_.Turing _root_.Turing.MultiTapeTM

/-- Finite control for the inner frame containing the node kind. -/
private structure KindFrame where
  /-- The inner reader state; `none` skips the variable bits that follow the kind. -/
  reader : Option Bool
  /-- The number of unary kind bits emitted so far. -/
  count : Fin 8
  deriving DecidableEq, Fintype

private def readKindBit : KindFrame → Bool → KindFrame
  | ⟨none, n⟩, _ => ⟨none, n⟩
  | ⟨some q, n⟩, b =>
    let (q', emitted) := frameValueReader.step q b
    ⟨q', if emitted = some true then n + 1 else n⟩

private theorem foldKind_done (word : List Bool) (n : Fin 8) :
    word.foldl readKindBit ⟨none, n⟩ = ⟨none, n⟩ := by
  induction word with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem foldKind_token (k : QBF.Kind) (v : ℕ) :
    (encToken (k, v)).foldl readKindBit ⟨some false, 0⟩ = ⟨none, Fin.ofNat 8 (kindIndex k)⟩ := by
  change (delimit (encKind k) ++ encNat v).foldl readKindBit ⟨some false, 0⟩ = _
  rw [List.foldl_append, show (delimit (encKind k)).foldl readKindBit ⟨some false, 0⟩ =
    ⟨none, Fin.ofNat 8 (kindIndex k)⟩ by cases k <;> decide]
  exact foldKind_done _ _

private def kindMove (n : Fin 8) : SignType :=
  match n.val with
  | 0 | 1 | 2 => -1
  | 4 | 5 => 1
  | _ => 0

private theorem kindMove_index (k : QBF.Kind) :
    (kindMove (Fin.ofNat 8 (kindIndex k)) : ℤ) = (arity k : ℤ) - 1 := by
  cases k <;> decide

/-- Finite control while reading the outer frame of a token. -/
private structure OuterFrame where
  /-- Whether the next outer bit is a payload bit. -/
  reader : Bool
  /-- The inner kind decoder. -/
  kind : KindFrame
  deriving Fintype

/-- `none` tests the counter at a token boundary; `some` reads the current token. -/
private abbrev ScanState := Option OuterFrame

private def tokenStart : ScanState := some ⟨false, ⟨some false, 0⟩⟩

private def readOuter : OuterFrame → Bool → ScanState × SignType
  | ⟨outer, kind⟩, bit =>
    let (next, emitted) := frameValueReader.step outer bit
    match next with
    | none => (none, kindMove kind.count)
    | some q => (some ⟨q, emitted.elim kind (readKindBit kind)⟩, 0)

/-- Pending children are stored as the work head's distance to the marker at cell zero. At a
token boundary one head move adds its arity minus one. The next step checks the marker without
moving the input head. -/
private def scanTable : MultiTapeMachine 1 Bool ScanState Empty Id :=
  MultiTapeMachine.ofTr none fun state bit work =>
    match state, bit with
    | none, _ =>
      ⟨0, fun _ => (none, 0), none, if work 0 = some true then none else some tokenStart⟩
    | some state, some bit =>
      let next := readOuter state bit
      ⟨1, fun _ => (none, next.2), none, some next.1⟩
    | some _, none => ⟨0, fun _ => (none, 0), none, none⟩

private def scanCfg (input : List Bool) (state : Option ScanState)
    (j : ℕ) (hj : j ≤ input.length) (pending : ℤ) (out : List Bool) :
    Cfg 1 Bool ScanState input :=
  ⟨state, ⟨1 + j, by omega⟩, fun _ => tapeOfList [true], fun _ => pending, out⟩

private theorem step_readOuter {input rest : List Bool} {j : ℕ} {bit : Bool}
    (h : input.drop j = bit :: rest) (hj : j + 1 ≤ input.length)
    (state : OuterFrame) (pending : ℤ) (out : List Bool) :
    scanTable.toTM.runFrom (scanCfg input (some (some state)) j (by omega) pending out) 1 =
      scanCfg input (some (readOuter state bit).1) (j + 1) hj
        (pending + ((readOuter state bit).2 : ℤ)) out := by
  have hl : j < input.length := by omega
  obtain ⟨hb, _⟩ := List.cons_eq_cons.mp ((List.drop_eq_getElem_cons hl).symm.trans h)
  rw [runFrom_one, step_of_state rfl, inputSymbolInner j rfl hl, hb]
  tm_step [scanCfg, scanTable, MultiTapeMachine.toTM, MultiTapeMachine.ofTr,
    MultiTapeMachine.Action.emptyOracleEquiv_step]

/-- Scan one outer frame using one input move per bit. Only its closing marker moves the counter. -/
private theorem runFrom_frame {input : List Bool} (word rest : List Bool) (j : ℕ)
    (h : input.drop j = delimit word ++ rest) (hj : j + (delimit word).length ≤ input.length)
    (kind : KindFrame) (pending : ℤ) (out : List Bool) :
    scanTable.toTM.runFrom (scanCfg input (some (some ⟨false, kind⟩)) j (by omega) pending out)
        (delimit word).length =
      scanCfg input (some none) (j + (delimit word).length) hj
        (pending + (kindMove (word.foldl readKindBit kind).count : ℤ)) out := by
  induction word generalizing j kind with
  | nil =>
    exact step_readOuter h (by simpa only [delimit_nil, List.length_singleton] using hj)
      ⟨false, kind⟩ pending out
  | cons b word ih =>
    simp only [delimit_cons, List.cons_append, List.length_cons] at h hj ⊢
    have h₁ : input.drop (j + 1) = b :: (delimit word ++ rest) := by
      rw [← List.drop_drop, h, List.drop_succ_cons, List.drop_zero]
    have h₂ : input.drop (j + 1 + 1) = delimit word ++ rest := by
      rw [← List.drop_drop, h₁, List.drop_succ_cons, List.drop_zero]
    have hmark : scanTable.toTM.runFrom
        (scanCfg input (some (some ⟨false, kind⟩)) j (by omega) pending out) 1 =
        scanCfg input (some (some ⟨true, kind⟩)) (j + 1) (by omega) pending out := by
      simpa only [readOuter, frameValueReader, Option.elim, SignType.coe_zero, add_zero] using
        step_readOuter h (by omega) ⟨false, kind⟩ pending out
    have hbit : scanTable.toTM.runFrom
        (scanCfg input (some (some ⟨true, kind⟩)) (j + 1) (by omega) pending out) 1 =
        scanCfg input (some (some ⟨false, readKindBit kind b⟩)) (j + 1 + 1) (by omega)
          pending out := by
      simpa only [readOuter, frameValueReader, Option.elim, SignType.coe_zero, add_zero] using
        step_readOuter h₁ (by omega) ⟨true, kind⟩ pending out
    change scanTable.toTM.runFrom (scanCfg input (some (some ⟨false, kind⟩)) j (by omega)
      pending out) ((delimit word).length + 1 + 1) = scanCfg input (some none)
        (j + ((delimit word).length + 1 + 1)) hj
        (pending + (kindMove (word.foldl readKindBit (readKindBit kind b)).count : ℤ)) out
    conv_lhs => rw [show (delimit word).length + 1 + 1 = 1 + (1 + (delimit word).length) by omega]
    rw [runFrom_add, hmark, runFrom_add, hbit, ih (j + 1 + 1) h₂ (by omega) (readKindBit kind b)]
    congr 1
    omega

private theorem runFrom_token {input : List Bool} (k : QBF.Kind) (v : ℕ) (rest : List Bool)
    (j p : ℕ) (h : input.drop j = delimit (encToken (k, v)) ++ rest)
    (hj : j + (delimit (encToken (k, v))).length ≤ input.length) (out : List Bool) :
    scanTable.toTM.runFrom (scanCfg input (some tokenStart) j (by omega) ((p + 1 : ℕ) : ℤ) out)
        (delimit (encToken (k, v))).length =
      scanCfg input (some none) (j + (delimit (encToken (k, v))).length) hj
        (((p + arity k : ℕ)) : ℤ) out := by
  rw [tokenStart, runFrom_frame _ rest j h hj, foldKind_token, kindMove_index]
  congr 1
  omega

private theorem runFrom_check (input : List Bool) (j : ℕ) (hj : j ≤ input.length)
    (pending : ℕ) (out : List Bool) :
    scanTable.toTM.runFrom (scanCfg input (some none) j hj pending out) 1 =
      scanCfg input (if pending = 0 then none else some tokenStart) j hj pending out := by
  have hw : tapeOfList [true] (pending : ℤ) = if pending = 0 then some true else none := by
    cases pending <;> simp [tapeOfList]
  rw [runFrom_one, step_of_state rfl]
  cases pending <;>
    tm_step [scanCfg, scanTable, MultiTapeMachine.toTM, MultiTapeMachine.ofTr,
      MultiTapeMachine.Action.emptyOracleEquiv_step, Cfg.workTapeSymbols, hw]

/-- In the same forest invariant as `splitTree_append`, the head starts `pending` cells to
the right of its marker and returns to the marker just past the forest. The extra step per token
tests the counter; the last test halts. -/
private theorem runFrom_forest {pending : ℕ} {tokens : List (QBF.Kind × ℕ)}
    (forest : RecursiveEncoding.Forest (fun token => arity token.1) pending tokens)
    (input rest : List Bool) (j : ℕ) (h : input.drop j = encList encToken tokens ++ rest)
    (hj : j + (encList encToken tokens).length ≤ input.length) (out : List Bool) :
    scanTable.toTM.runFrom (scanCfg input (some none) j (by omega) pending out)
        ((encList encToken tokens).length + tokens.length + 1) =
      scanCfg input none (j + (encList encToken tokens).length) hj 0 out := by
  induction forest generalizing j with
  | nil =>
    simpa only [encList_nil, List.length_nil, Nat.add_zero, Nat.zero_add, ite_true,
      Nat.cast_zero] using
      runFrom_check input j (by omega) 0 out
  | @cons p token tokens _ ih =>
    obtain ⟨k, v⟩ := token
    simp only [encList_cons, List.append_assoc] at h
    simp only [encList_cons, List.length_append, List.length_cons] at hj ⊢
    let n := (delimit (encToken (k, v))).length
    let m := (encList encToken tokens).length
    change j + (n + m) ≤ input.length at hj
    change scanTable.toTM.runFrom
      (scanCfg input (some none) j (by omega) ((p + 1 : ℕ) : ℤ) out)
      (n + m + (tokens.length + 1) + 1) = scanCfg input none (j + (n + m)) hj 0 out
    have hs : input.drop (j + n) = encList encToken tokens ++ rest := by
      rw [← List.drop_drop, h, List.drop_append_length]
    have hcheck := runFrom_check input j (by omega) (p + 1) out
    simp only [Nat.succ_ne_zero, ite_false] at hcheck
    rw [show n + m + (tokens.length + 1) + 1 = 1 + (n + (m + tokens.length + 1)) by omega,
      runFrom_add, hcheck, runFrom_add, runFrom_token k v _ j p h (by omega) out,
      ih (j + n) hs (by omega)]
    congr 1
    omega

private theorem forest_tokens (φ : QBF ℕ) :
    RecursiveEncoding.Forest (fun token => arity token.1) 1 φ.tokens := by
  induction φ with
  | var | top | bot => exact .cons .nil
  | not _ ih | ex _ _ ih | all _ _ ih => exact .cons ih
  | and _ _ hl hr | or _ _ hl hr => exact .cons (hl.append hr)

private theorem runFrom_tree (f : QBF ℕ) {input rest : List Bool} (j : ℕ)
    (h : input.drop j = encQBF f ++ rest) (hj : j + (encQBF f).length ≤ input.length)
    (out : List Bool) :
    scanTable.toTM.runFrom (scanCfg input (some scanTable.toTM.q₀) j (by omega) 1 out)
      (2 * (encQBF f).length + 1) = scanCfg input none (j + (encQBF f).length) hj 0 out := by
  have hr := runFrom_forest (forest_tokens f) input rest j
    (by simpa only [← encQBF_apply] using h) (by rwa [← encQBF_apply]) out
  have hsize := length_le_length_encList encToken f.tokens
  change f.tokens.length ≤ (encQBF f).length at hsize
  change scanTable.toTM.runFrom (scanCfg input (some scanTable.toTM.q₀) j _ 1 out)
    ((encQBF f).length + f.tokens.length + 1) =
      scanCfg input none (j + (encQBF f).length) hj 0 out at hr
  exact (runFrom_eq_of_halt _ _ (by omega) (congrArg Cfg.state hr)).trans hr

/-- Starting at a QBF tree in an existing input, skip it without consuming any of the arbitrary
suffix. The caller supplies the input-head position and the marker tape, not a decoder or a
certificate for the run. -/
private theorem runFrom_skipTree (φ : QBF ℕ) (before rest out : List Bool) :
    let input := before ++ (encQBF φ ++ rest)
    let j := before.length
    let n := (encQBF φ).length
    scanTable.toTM.runFrom (scanCfg input (some scanTable.toTM.q₀) j (by simp [input, j]) 1 out)
        (2 * n + 1) =
      scanCfg input none (j + n) (by simp [input, j, n]) 0 out ∧ input.drop (j + n) = rest := by
  dsimp only
  exact ⟨runFrom_tree φ before.length (List.drop_append_length ..) _ out,
    by rw [← List.drop_drop, List.drop_append_length, List.drop_append_length]⟩

-- After reading a conjunction's root, skipping its left child leaves exactly its right child
-- and the following suffix, even when the child contains variable names of arbitrary length.
private example (left right : QBF ℕ) (suffix out : List Bool) :
    let input := encQBF (.and left right) ++ suffix
    let j := (delimit (encToken (.and, 0))).length
    let n := (encQBF left).length
    ∃ hj : j ≤ input.length, ∃ hstop : j + n ≤ input.length,
      scanTable.toTM.runFrom (scanCfg input (some scanTable.toTM.q₀) j hj 1 out) (2 * n + 1) =
        scanCfg input none (j + n) hstop 0 out ∧ input.drop (j + n) = encQBF right ++ suffix := by
  dsimp only
  have he : encQBF (.and left right) ++ suffix =
      delimit (encToken (.and, 0)) ++ (encQBF left ++ (encQBF right ++ suffix)) := by
    simp only [encQBF_apply, QBF.tokens, encList_cons, encList_append, List.append_assoc]
  rw [he]
  exact ⟨by simp, by simp,
    runFrom_skipTree left (delimit (encToken (.and, 0))) (encQBF right ++ suffix) out⟩

/-! ### Reading a variable leaf -/

private inductive LeafMode where
  | truth (neg : Bool)
  | closure
  deriving Fintype

private def LeafMode.answer (mode : LeafMode) (result : Option Bool) : Bool :=
  match mode with
  | .truth neg => result.getD false != neg
  | .closure => result.isSome

private inductive VarInput where
  | first
  | kind
  | payload (outer : Bool)
  deriving Fintype

/-- In the canonical variable token, the first outer data bit is the empty kind frame's
closing marker. The remainder is the raw name, copied by the ordinary frame reader. -/
private def varNameReader : InputReader Bool VarInput where
  q₀ := .first
  step
    | .first, true => (some .kind, none)
    | .kind, false => (some (.payload false), none)
    | .payload q, b =>
      let a := frameValueReader.step q b
      (a.1.map .payload, a.2)
    | _, _ => (none, none)

private theorem read_varPayload (q : Bool) (w : List Bool) :
    varNameReader.read (.payload q) w = frameValueReader.read q w := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
    rcases h : frameValueReader.step q b with ⟨next, bit⟩
    have h' : varNameReader.step (.payload q) b = (next.map .payload, bit) := by
      change ((frameValueReader.step q b).1.map _, (frameValueReader.step q b).2) = _
      rw [h]
    cases next with
    | none =>
      rw [varNameReader.read_cons_of_none _ (congrArg Prod.fst h'),
        frameValueReader.read_cons_of_none _ (congrArg Prod.fst h), h', h]
    | some r =>
      rw [varNameReader.read_cons_of_some (q' := .payload r) _ (congrArg Prod.fst h'),
        frameValueReader.read_cons_of_some _ (congrArg Prod.fst h), h', h, ih]

private theorem encQBF_var_tag (query : ℕ) :
    encQBF (.var query) = true :: false :: delimit (encNat query) := by
  rw [encQBF_apply, QBF.tokens, encList_cons, encList_nil, List.append_nil]
  change delimit (delimit (encKind .var) ++ encNat query) = _
  rw [show encKind .var = [] from rfl, delimit_nil]
  rfl

private theorem read_varName (query : ℕ) (suffix : List Bool) :
    varNameReader.read varNameReader.q₀ (encQBF (.var query) ++ suffix) =
      (encNat query, (encQBF (.var query)).length) := by
  rw [encQBF_var_tag]
  change varNameReader.read .first (true :: false :: (delimit (encNat query) ++ suffix)) = _
  rw [varNameReader.read_cons_of_some (q' := .kind) _ rfl,
    varNameReader.read_cons_of_some (q' := .payload false) _ rfl,
    read_varPayload, read_frameValueReader]
  rfl

private def leafWords (bindings queryWord : List Bool) : Fin 4 → List Bool :=
  ![queryWord, bindings, [], []]

private def leafQuery := (varNameReader.appendReadTable (0 : Fin 4)).toTM

private theorem runFrom_leafQuery (query : ℕ) (rs : List Bool) {input suffix : List Bool}
    (j : ℕ) (h : input.drop j = encQBF (.var query) ++ suffix)
    (hj : j + (encQBF (.var query)).length ≤ input.length) :
    let start : Fin (input.length + 2) := ⟨1 + j, by omega⟩
    let stop : Fin (input.length + 2) := ⟨1 + (j + (encQBF (.var query)).length), by omega⟩
    leafQuery.runFrom (wordsCfgAt input start (some leafQuery.q₀) (leafWords rs []) [])
        ((encQBF (.var query)).length + (encNat query).length + 4) =
      wordsCfgAt input stop none (leafWords rs (encNat query)) [] := by
  dsimp only
  let start : Fin (input.length + 2) := ⟨1 + j, by omega⟩
  let stop : Fin (input.length + 2) := ⟨1 + (j + (encQBF (.var query)).length), by omega⟩
  have hinit := transformsTapesAt_appendReadTable varNameReader (0 : Fin 4) input start
    (by change 1 + j ≠ 0; omega) []
  obtain ⟨pos, ws', emitted, hrun, ⟨hpos, hws, he⟩, _⟩ :=
    hinit input start (leafWords rs []) [] ⟨rfl, rfl, rfl⟩
  simp only [start, Nat.add_sub_cancel_left, h, read_varName, List.nil_append,
    List.length_nil] at hrun hpos hws
  have hw : ws' = leafWords rs (encNat query) := by
    rw [hws]
    funext i
    fin_cases i <;> rfl
  have hp : pos = stop := Fin.ext (hpos.trans (by dsimp only [start, stop]; omega))
  rw [hp, hw, he] at hrun
  have htime : 0 + 1 + (((encQBF (.var query)).length + 1) + ((encNat query).length + 2)) =
      (encQBF (.var query)).length + (encNat query).length + 4 := by omega
  rwa [htime] at hrun

private def leafFlag : Fin 4 := 2

private def markFlagTM : MultiTapeTM 4 Bool Bool :=
  MultiTapeTM.ofTr false fun entered _ _ =>
    if entered then ⟨0, fun i => if i = leafFlag then (some (some true), 1) else (none, 0),
      none, none⟩
    else ⟨0, fun i => (none, if i = leafFlag then -1 else 0), none, some true⟩

private theorem runFrom_markFlag (input queryWord rs : List Bool) :
    markFlagTM.runFrom (wordsCfgAt input 1 (some markFlagTM.q₀) (leafWords rs queryWord) []) 2 =
      bindingLookupCfg input queryWord rs (none : Option Bool) := by
  let mid : Cfg 4 Bool Bool input :=
    { wordsCfgAt input 1 (some true) (leafWords rs queryWord) [] with
      workTapePos := fun i => if i = leafFlag then -1 else 0 }
  have h : markFlagTM.step
      (wordsCfgAt input 1 (some markFlagTM.q₀) (leafWords rs queryWord) []) = mid := by
    rw [step_of_state (q := false) rfl, markFlagTM, tr_ofTr, ite_eq_right Bool.false_ne_true]
    tm_step [mid, wordsCfgAt, leafFlag, Fin.reduceEq]
  rw [runFrom_succ, runFrom_one, h, step_of_state (q := true) rfl, markFlagTM, tr_ofTr,
    ite_eq_left rfl]
  refine Cfg.ext rfl ?_ ?_ ?_ rfl
  · change moveInputPos (1 : Fin (input.length + 2)) 0 = 1
    exact moveInputPos_zero _
  all_goals
    funext i
    fin_cases i <;>
      simp [mid, bindingLookupCfg, leafWords, leafFlag, embed_castSucc, inCfg,
        wordsCfgAt, Action.apply, tapeOfList_nil, Fin.lastCases, Fin.append, Fin.addCases] <;> rfl

private theorem runFrom_leafRewind {input : List Bool} (p : Fin (input.length + 2))
    (rs q : List Bool) :
    (rewindInputOn 4 Bool).runFrom
        (wordsCfgAt input p (some (rewindInputOn 4 Bool).q₀) (leafWords rs q) [])
        (p.val - 1 + 2) =
      wordsCfgAt input 1 none (leafWords rs q) [] := by
  have hr := runFrom_rewindInput (Symbol := Bool) p Fin.elim0 Fin.elim0 []
  rw [rewindInputOn, runFrom_noTapes]
  have hc : noTapesCfg (wordsCfgAt input p (some (rewindInput Bool).q₀) (leafWords rs q) []) =
      ⟨some (rewindInput Bool).q₀, p, Fin.elim0, Fin.elim0, []⟩ :=
    Cfg.ext rfl rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _) rfl
  rw [extendTapes_q₀, hc, hr]
  rfl

private noncomputable def leafPrep := (leafQuery.seq (rewindInputOn 4 Bool)).seq markFlagTM

private theorem runFrom_leafPrep (query : ℕ) (rs : List Bool) {input suffix : List Bool}
    (j : ℕ) (h : input.drop j = encQBF (.var query) ++ suffix)
    (hj : j + (encQBF (.var query)).length ≤ input.length) :
    let start : Fin (input.length + 2) := ⟨1 + j, by omega⟩
    leafPrep.runFrom (wordsCfgAt input start (some leafPrep.q₀) (leafWords rs []) [])
        (j + 2 * (encQBF (.var query)).length + (encNat query).length + 8) =
      bindingLookupCfg input (encNat query) rs none := by
  dsimp only
  let l := (encQBF (.var query)).length
  let q := encNat query
  have hR := runFrom_leafRewind (⟨1 + (j + l), by omega⟩ : Fin (input.length + 2)) rs q
  simp only [Nat.add_sub_cancel_left] at hR
  have h := runFrom_seq (runFrom_seq (runFrom_leafQuery query rs j h hj) rfl hR rfl)
    rfl (runFrom_markFlag input q rs) rfl
  change leafPrep.runFrom (wordsCfgAt input ⟨1 + j, by omega⟩
    (some leafPrep.q₀) (leafWords rs []) []) ((l + q.length + 4) + (j + l + 2) + 2) = _ at h
  rwa [show l + q.length + 4 + (j + l + 2) + 2 = j + 2 * l + q.length + 8 by omega] at h

private noncomputable def leafTM (mode : LeafMode) := leafPrep.seq (bindingLookup mode.answer)

private def leafFuel (query : ℕ) (j : ℕ) (rs : List Bool) : ℕ :=
  j + 2 * (encQBF (.var query)).length + (encNat query).length + 2 * rs.length + 13

/-- From a variable token at offset `j`, copy the binary name without interpreting it as a
number, rewind the physical head once, and use the preloaded binding list. Truth uses `false`
as the default before applying the negation flag; closure reports presence independently. -/
private theorem leafTM_run (mode : LeafMode) (query : ℕ) (records : List (ℕ × Bool))
    {input suffix : List Bool} (j : ℕ)
    (h : input.drop j = encQBF (.var query) ++ suffix)
    (hj : j + (encQBF (.var query)).length ≤ input.length) :
    let rs := encList encBinding records
    let p : Fin (input.length + 2) := ⟨1 + j, by omega⟩
    let endCfg := (leafTM mode).runFrom
      (wordsCfgAt input p (some (leafTM mode).q₀) (leafWords rs []) []) (leafFuel query j rs)
    endCfg.Halted ∧ endCfg.output = [mode.answer (records.reverse.lookup query)] := by
  dsimp only
  let rs := encList encBinding records
  obtain ⟨hh, ho⟩ := bindingLookup_run query records input mode.answer
  have hseq := runFrom_seq (tm₀ := leafPrep) (tm₁ := bindingLookup mode.answer)
    (runFrom_leafPrep query rs j h hj) rfl rfl hh
  change (leafTM mode).runFrom
    (wordsCfgAt input ⟨1 + j, by omega⟩ (some (leafTM mode).q₀) (leafWords rs []) [])
    ((j + 2 * (encQBF (.var query)).length + (encNat query).length + 8) + (2 * rs.length + 5)) =
    _ at hseq
  rw [show (j + 2 * (encQBF (.var query)).length + (encNat query).length + 8) +
    (2 * rs.length + 5) = leafFuel query j rs by unfold leafFuel; omega] at hseq
  rw [hseq]
  exact ⟨congrArg (Option.map Sum.inr) hh, ho⟩

/-- A 65-bit variable leaf reads an actual token and leaves its suffix unexamined. Shadowed false
and absent both use the same truth value but give different closure bits. -/
private example (neg : Bool) (suffix : List Bool) :
    let query := 2 ^ 64
    let input := encQBF (.var query) ++ suffix
    let run (mode : LeafMode) (records : List (ℕ × Bool)) :=
      let rs := encList encBinding records
      ((leafTM mode).runFrom
        (wordsCfgAt input 1 (some (leafTM mode).q₀) (leafWords rs []) [])
        (leafFuel query 0 rs)).output
    let shadowed := [(query, true), (2, true), (query, false)]
    let absent := [(2, true)]
    run (.truth neg) shadowed = [neg] ∧ run (.truth neg) absent = [neg] ∧
      run .closure shadowed = [true] ∧ run .closure absent = [false] := by
  have h (mode : LeafMode) (rs : List (ℕ × Bool)) :=
    (leafTM_run mode (2 ^ 64) rs (input := encQBF (.var (2 ^ 64)) ++ suffix)
      (suffix := suffix) 0 rfl (by simp only [Nat.zero_add, List.length_append]; omega)).2
  cases neg <;> exact ⟨h _ _, h _ _, h _ _, h _ _⟩

/-! ### Appending one quantifier binding -/

private inductive BinderState where
  | kind (outer inner : Bool)
  | name (awaitBit : Bool)
  | nameTag (bit : Bool)
  | nameBit (bit : Bool)
  | tail (cell : Fin 4)
  deriving Fintype

private def binderMove (advance : Bool) (write : Option Bool) (next : Option BinderState) :
    Turing.Action 1 Bool BinderState :=
  ⟨if advance then 1 else 0, fun _ => (write.map some, if write.isSome then 1 else 0), none, next⟩

private def binderAction (chosen : Bool) :
    BinderState → Option Bool → Turing.Action 1 Bool BinderState
  | .kind false inner, some true => binderMove true none (some (.kind true inner))
  | .kind true inner, some bit =>
    let next := (frameValueReader.step inner bit).1.elim (.name false) (.kind false)
    binderMove true none (some next)
  | .name false, some true => binderMove true (some true) (some (.name true))
  | .name true, some bit => binderMove true (some true) (some (.nameTag bit))
  | .nameTag bit, _ => binderMove false (some true) (some (.nameBit bit))
  | .nameBit bit, _ => binderMove false (some bit) (some (.name false))
  | .name false, some false => binderMove true (some true) (some (.tail 0))
  | .tail i, _ =>
    let bits : Fin 4 → Bool := ![false, true, chosen, false]
    let next : Option BinderState := if h : i.val + 1 < 4 then some (.tail ⟨i.val + 1, h⟩) else none
    binderMove false (some (bits i)) next
  | _, _ => binderMove false none none

private def binderTM (chosen : Bool) : MultiTapeTM 1 Bool BinderState :=
  MultiTapeTM.ofTr (.kind false false) fun q bit _ => binderAction chosen q bit

private def binderCfg (input : List Bool) (state : Option BinderState)
    (j : ℕ) (hj : j ≤ input.length) (u out : List Bool) : Cfg 1 Bool BinderState input :=
  ⟨state, ⟨1 + j, by omega⟩, fun _ => tapeOfList u, fun _ => (u.length : ℤ), out⟩

private theorem runFrom_binderStep (chosen : Bool) {input : List Bool} (j : ℕ) (advance : Bool)
    (hj : j + advance.toNat ≤ input.length) (u out : List Bool) (q : BinderState)
    (write : Option Bool) (next : Option BinderState)
    (h : binderAction chosen q (binderCfg input (some q) j (by omega) u out).inputSymbol =
      binderMove advance write next) :
    (binderTM chosen).runFrom (binderCfg input (some q) j (by omega) u out) 1 =
      binderCfg input next (j + advance.toNat) hj (u ++ write.toList) out := by
  have hpos : moveInputPos (⟨1 + j, by omega⟩ : Fin (input.length + 2))
      (if advance then 1 else 0) = ⟨1 + (j + advance.toNat), by omega⟩ := by
    cases advance
    · exact moveInputPos_zero _
    · change j + 1 ≤ input.length at hj
      exact (moveInputPos_pos_of_ne_right _ (by
        intro he; change 1 + j = input.length + 1 at he; omega)).trans (Fin.ext rfl)
  rw [runFrom_one, step_of_state rfl, binderTM, tr_ofTr, h]
  cases advance
  · cases write <;> tm_step [binderCfg, binderMove, Bool.toNat, tapeOfList_append_single]
  · change j + 1 ≤ input.length at hj
    have hp : moveInputPos (⟨1 + j, by omega⟩ : Fin (input.length + 2)) 1 =
        ⟨1 + (j + 1), by omega⟩ := hpos
    cases write <;> tm_step [binderCfg, binderMove, Bool.toNat, hp, tapeOfList_append_single]

private theorem runFrom_binderRead (chosen : Bool) {input rest : List Bool} {j : ℕ} {bit : Bool}
    (h : input.drop j = bit :: rest) (hj : j + 1 ≤ input.length)
    (u out : List Bool) (q : BinderState) (write : Option Bool) (next : Option BinderState)
    (hact : binderAction chosen q (some bit) = binderMove true write next) :
    (binderTM chosen).runFrom (binderCfg input (some q) j (by omega) u out) 1 =
      binderCfg input next (j + 1) hj (u ++ write.toList) out := by
  have hl : j < input.length := by omega
  obtain ⟨hb, _⟩ := List.cons_eq_cons.mp ((List.drop_eq_getElem_cons hl).symm.trans h)
  apply runFrom_binderStep chosen j true hj u out q write next
  rw [inputSymbolInner j rfl hl, hb, hact]

private theorem runFrom_binderWrite (chosen : Bool) {input : List Bool}
    (j : ℕ) (hj : j ≤ input.length)
    (u out : List Bool) (q : BinderState) (bit : Bool) (next : Option BinderState)
    (hact : ∀ a, binderAction chosen q a = binderMove false (some bit) next) :
    (binderTM chosen).runFrom (binderCfg input (some q) j hj u out) 1 =
      binderCfg input next j hj (u ++ [bit]) out :=
  runFrom_binderStep chosen j false hj u out q (some bit) next (hact _)

private theorem runFrom_binderKindBit (chosen inner : Bool) {input rest : List Bool}
    {j : ℕ} {bit : Bool} (h : input.drop j = true :: bit :: rest) (hj : j + 2 ≤ input.length)
    (u out : List Bool) :
    let next := (frameValueReader.step inner bit).1.elim (.name false) (.kind false)
    (binderTM chosen).runFrom (binderCfg input (some (.kind false inner)) j (by omega) u out) 2 =
      binderCfg input (some next) (j + 2) hj u out := by
  have h₁ : input.drop (j + 1) = bit :: rest := by
    rw [← List.drop_drop, h, List.drop_succ_cons, List.drop_zero]
  have s₀ := runFrom_binderRead chosen h (by omega) u out (.kind false inner) none
    (some (.kind true inner)) rfl
  have s₁ := runFrom_binderRead chosen h₁ hj u out (.kind true inner) none _ rfl
  simp only [Option.toList_none, List.append_nil] at s₀ s₁
  change (binderTM chosen).runFrom _ (1 + 1) = _
  rw [runFrom_add, s₀, s₁]

/-- Skip the inner kind frame without writing or decoding the kind's value. -/
private theorem runFrom_binderKind (chosen : Bool) (kindWord name rest : List Bool)
    {input : List Bool} (j : ℕ)
    (h : input.drop j = delimit (delimit kindWord ++ name) ++ rest)
    (hj : j + 2 * (delimit kindWord).length ≤ input.length) (u out : List Bool) :
    (binderTM chosen).runFrom
        (binderCfg input (some (binderTM chosen).q₀) j (by omega) u out)
        (2 * (delimit kindWord).length) =
      binderCfg input (some (.name false)) (j + 2 * (delimit kindWord).length) hj u out := by
  induction kindWord generalizing j with
  | nil => exact runFrom_binderKindBit chosen false h hj u out
  | cons bit word ih =>
    simp only [delimit_cons, List.cons_append] at h
    change j + 2 * ((delimit word).length + 1 + 1) ≤ input.length at hj
    have h₁ : input.drop (j + 2) = true :: bit :: (delimit (delimit word ++ name) ++ rest) := by
      rw [← List.drop_drop, h]
      rfl
    have h₂ : input.drop (j + 2 + 2) = delimit (delimit word ++ name) ++ rest := by
      rw [← List.drop_drop, h₁]
      rfl
    have s₀ := runFrom_binderKindBit chosen false h (by omega) u out
    have s₁ := runFrom_binderKindBit chosen true h₁ (by omega) u out
    simp only [frameValueReader, Option.elim] at s₀ s₁
    have s₂ := ih (j + 2 + 2) h₂ (by omega)
    change (binderTM chosen).runFrom
      (binderCfg input (some (.kind false false)) (j + 2 + 2) (by omega) u out)
      (2 * (delimit word).length) = _ at s₂
    change (binderTM chosen).runFrom (binderCfg input (some (.kind false false)) j (by omega) u out)
      (2 * ((delimit word).length + 1 + 1)) =
      binderCfg input (some (.name false)) (j + 2 * ((delimit word).length + 1 + 1)) hj u out
    conv_lhs =>
      rw [show 2 * ((delimit word).length + 1 + 1) = 2 + (2 + 2 * (delimit word).length) by omega]
    rw [runFrom_add, s₀, runFrom_add, s₁, s₂]
    exact Cfg.ext rfl (Fin.ext (by dsimp only [binderCfg]; omega)) rfl rfl rfl

private theorem runFrom_binderNameBit (chosen : Bool) {input rest : List Bool}
    {j : ℕ} {bit : Bool} (h : input.drop j = true :: bit :: rest) (hj : j + 2 ≤ input.length)
    (u out : List Bool) :
    (binderTM chosen).runFrom (binderCfg input (some (.name false)) j (by omega) u out) 4 =
      binderCfg input (some (.name false)) (j + 2) hj (u ++ [true, true, true, bit]) out := by
  have h₁ : input.drop (j + 1) = bit :: rest := by
    rw [← List.drop_drop, h, List.drop_succ_cons, List.drop_zero]
  have s₀ := runFrom_binderRead chosen h (by omega) u out (.name false) (some true)
    (some (.name true)) rfl
  have s₁ := runFrom_binderRead chosen h₁ hj (u ++ [true]) out (.name true) (some true)
    (some (.nameTag bit)) rfl
  have s₂ := runFrom_binderWrite chosen (input := input) (j + 2) hj ((u ++ [true]) ++ [true]) out
    (.nameTag bit) true (some (.nameBit bit)) (fun _ => rfl)
  have s₃ := runFrom_binderWrite chosen (input := input) (j + 2) hj
    (((u ++ [true]) ++ [true]) ++ [true]) out (.nameBit bit) bit (some (.name false)) (fun _ => rfl)
  simp only [Option.toList_some] at s₀ s₁
  change (binderTM chosen).runFrom _ (1 + (1 + (1 + 1))) = _
  rw [runFrom_add, s₀, runFrom_add, s₁, runFrom_add, s₂, s₃]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem runFrom_binderEnd (chosen : Bool) {input rest : List Bool}
    {j : ℕ} (h : input.drop j = false :: rest) (hj : j + 1 ≤ input.length)
    (u out : List Bool) :
    (binderTM chosen).runFrom (binderCfg input (some (.name false)) j (by omega) u out) 5 =
      binderCfg input none (j + 1) hj (u ++ [true, false, true, chosen, false]) out := by
  have s₀ := runFrom_binderRead chosen h hj u out (.name false) (some true) (some (.tail 0)) rfl
  have s₁ := runFrom_binderWrite chosen (input := input) (j + 1) hj (u ++ [true]) out
    (.tail 0) false (some (.tail 1)) (fun _ => rfl)
  have s₂ := runFrom_binderWrite chosen (input := input) (j + 1) hj ((u ++ [true]) ++ [false]) out
    (.tail 1) true (some (.tail 2)) (fun _ => rfl)
  have s₃ := runFrom_binderWrite chosen (input := input) (j + 1) hj
    (((u ++ [true]) ++ [false]) ++ [true]) out (.tail 2) chosen (some (.tail 3)) (fun _ => rfl)
  have s₄ := runFrom_binderWrite chosen (input := input) (j + 1) hj
    ((((u ++ [true]) ++ [false]) ++ [true]) ++ [chosen]) out (.tail 3) false none (fun _ => rfl)
  simp only [Option.toList_some] at s₀
  change (binderTM chosen).runFrom _ (1 + (1 + (1 + (1 + 1)))) = _
  rw [runFrom_add, s₀, runFrom_add, s₁, runFrom_add, s₂, runFrom_add, s₃, s₄]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- The writer adds the name's second framing and emits the chosen bit without interpreting the
name. In the final four write-only steps it is already positioned at the following input. -/
private theorem runFrom_binderName (chosen : Bool) (name rest : List Bool)
    {input : List Bool} (j : ℕ) (h : input.drop j = delimit name ++ rest)
    (hj : j + (delimit name).length ≤ input.length) (u out : List Bool) :
    (binderTM chosen).runFrom (binderCfg input (some (.name false)) j (by omega) u out)
        (4 * name.length + 5) =
      binderCfg input none (j + (delimit name).length) hj (u ++ delimit (delimit name ++ [chosen]))
        out := by
  induction name generalizing j u with
  | nil => exact runFrom_binderEnd chosen h hj u out
  | cons bit name ih =>
    simp only [delimit_cons, List.cons_append, List.length_cons] at h hj ⊢
    have h₂ : input.drop (j + 2) = delimit name ++ rest := by
      rw [← List.drop_drop, h]
      rfl
    rw [show 4 * (name.length + 1) + 5 = 4 + (4 * name.length + 5) by omega, runFrom_add,
      runFrom_binderNameBit chosen h (by omega) u out,
      ih (j + 2) h₂ (by omega) (u ++ [true, true, true, bit])]
    have hp : j + 2 + (delimit name).length = j + ((delimit name).length + 1 + 1) := by omega
    simp only [hp, List.append_assoc, List.cons_append, List.nil_append]

private def binderKind (isAll : Bool) : QBF.Kind := if isAll then .all else .ex

/-- The token immediately before a quantified body, using the existing QBF framing. -/
private abbrev binderWord (isAll : Bool) (name : ℕ) : List Bool :=
  delimit (encToken (binderKind isAll, name))

private def kindLead (k : QBF.Kind) : List Bool :=
  (delimit (encKind k)).flatMap fun bit => [true, bit]

private theorem tokenWord_split (k : QBF.Kind) (name : ℕ) :
    delimit (encToken (k, name)) = kindLead k ++ delimit (encNat name) := by
  change delimit (delimit (encKind k) ++ encNat name) = _
  simp only [kindLead, delimit, List.flatMap_append, List.append_assoc]

/-- Starting with the record head just after the old list, append the chosen binding and halt
just before the body, even if the body and following input are arbitrary. No step is charged to
the old records. A truth-mode caller with negation flag `neg` uses universal choice exactly when
`isAll != neg`. On embedding this phase on the record tape, the caller keeps the chosen bit in
the writer states and maps the halting state to the body dispatcher with the same `neg`.
`MultiTapeATM.exists_traced_phase_of_lift` permits that redirect on the actual halting
transition rather than at the time bound. -/
private theorem runFrom_binder (isAll : Bool) (name : ℕ) (chosen : Bool)
    (records : List (ℕ × Bool)) {input suffix : List Bool} (j : ℕ)
    (h : input.drop j = binderWord isAll name ++ suffix)
    (hj : j + (binderWord isAll name).length ≤ input.length) (out : List Bool) :
    ∃ t ≤ 2 * (binderWord isAll name).length + 3,
      (binderTM chosen).runFrom
          (binderCfg input (some (binderTM chosen).q₀) j (by omega)
            (encList encBinding records) out) t =
        binderCfg input none (j + (binderWord isAll name).length) hj
          (encList encBinding (records ++ [(name, chosen)])) out ∧
      input.drop (j + (binderWord isAll name).length) = suffix := by
  let kind := encKind (binderKind isAll)
  let raw := encNat name
  let rs := encList encBinding records
  let lead := kindLead (binderKind isAll)
  let k := 2 * (delimit kind).length
  have he : binderWord isAll name = lead ++ delimit raw :=
    tokenWord_split (binderKind isAll) name
  have hk : lead.length = k := by
    have hlen := length_delimit (delimit kind)
    change (lead ++ [false]).length = k + 1 at hlen
    rw [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen
    exact hlen
  have hlen : (binderWord isAll name).length = k + (delimit raw).length := by
    rw [he, List.length_append, hk]
  have hraw : input.drop (j + k) = delimit raw ++ suffix := by
    rw [← hk, ← List.drop_drop, h, he, List.append_assoc, List.drop_append_length]
  have hp : j + k + (delimit raw).length ≤ input.length := by omega
  have hkind := runFrom_binderKind chosen kind raw suffix j h (by change j + k ≤ _; omega) rs out
  have hname := runFrom_binderName chosen raw suffix (j + k) hraw hp rs out
  refine ⟨k + (4 * raw.length + 5), ?_, ?_,
    by rw [hlen, ← Nat.add_assoc, ← List.drop_drop, hraw, List.drop_append_length]⟩
  · enc_len [hlen]
  · have hout : encList encBinding (records ++ [(name, chosen)]) =
        rs ++ delimit (delimit raw ++ [chosen]) := by
      rw [encList_append, encList_cons, encList_nil, List.append_nil]
      rfl
    rw [runFrom_add, hkind, hname, hout]
    exact Cfg.ext rfl (Fin.ext (by dsimp only [binderCfg]; omega)) rfl rfl rfl

-- Either quantifier can append a false binding for a long name already bound to true.
private example (isAll : Bool) (before suffix : List Bool) :
    let name := 2 ^ 64
    let body : QBF ℕ := .var name
    let f := if isAll then QBF.all name body else QBF.ex name body
    let input := before ++ (encQBF f ++ suffix)
    let records := [(name, true), (2, true)]
    let j := before.length
    ∃ t ≤ 2 * (binderWord isAll name).length + 3,
      (binderTM false).runFrom
          (binderCfg input (some (binderTM false).q₀) j (by simp [input, j])
            (encList encBinding records) []) t =
        binderCfg input none (j + (binderWord isAll name).length) (by
          have he : encQBF f = binderWord isAll name ++ encQBF body := by cases isAll <;> rfl
          simp only [input, j, he, List.length_append]
          omega) (encList encBinding [(name, true), (2, true), (name, false)]) [] ∧
      input.drop (j + (binderWord isAll name).length) = encQBF body ++ suffix := by
  dsimp only
  let word := encQBF (if isAll then .all (2 ^ 64) (.var (2 ^ 64)) else .ex (2 ^ 64) (.var (2 ^ 64)))
  have he : word =
      binderWord isAll (2 ^ 64) ++ encQBF (.var (2 ^ 64)) := by cases isAll <;> rfl
  have h : (before ++ (word ++ suffix)).drop before.length =
      binderWord isAll (2 ^ 64) ++ (encQBF (.var (2 ^ 64)) ++ suffix) := by
    rw [List.drop_append_length, he, List.append_assoc]
  exact runFrom_binder isAll (2 ^ 64) false [(2 ^ 64, true), (2, true)] before.length h
    (by rw [he]; simp only [List.length_append]; omega) []

/-! ### Alternating descent -/

open _root_.Turing.MultiTapeATM

private def LeafMode.flip : LeafMode → LeafMode
  | .truth neg => .truth (!neg)
  | .closure => .closure

private def LeafMode.constant (mode : LeafMode) (v : Bool) : Bool :=
  match mode with
  | .truth neg => v != neg
  | .closure => true

private def LeafMode.both (mode : LeafMode) (conjunction : Bool) : Bool :=
  match mode with
  | .truth neg => conjunction != neg
  | .closure => true

private abbrev TMState {k : ℕ} {S : Type} (_ : MultiTapeTM k Bool S) := S

private abbrev TerminalState := TMState (leafTM .closure)

private noncomputable instance : Fintype TerminalState :=
  letI : Fintype BindingLookupState := Fintype.ofFinite _
  inferInstanceAs (Fintype
    ((((Unit ⊕ VarInput ⊕ RewindWorkState) ⊕ RewindState) ⊕ Bool) ⊕ BindingLookupState))

private def bootMode (b : Bool) : LeafMode := if b then .closure else .truth false

private def LeafMode.binderOwner (mode : LeafMode) (isAll : Bool) : Bool :=
  match mode with
  | .truth neg => isAll != neg
  | .closure => false

private def LeafMode.binderBit (mode : LeafMode) (b : Bool) : Bool :=
  match mode with
  | .truth _ => b
  | .closure => false

noncomputable section

private inductive MatrixState where
  | boot
  | start (mode : LeafMode) (seen : Fin 31)
  | close (mode : LeafMode) (kind : Fin 8)
  | node (mode : LeafMode) (kind : Fin 8)
  | skip (mode : LeafMode) (state : ScanState)
  | leaf (mode : LeafMode) (state : TerminalState)
  | back (mode : LeafMode) (binder : Option Bool) (left : Fin 31)
  | choose (mode : LeafMode) (isAll : Bool)
  | writeBinding (mode : LeafMode) (chosen : Bool) (state : BinderState)
  | rewindBindings (mode : LeafMode) (state : RewindWorkState)
  deriving Fintype

end

private def counterTape : Fin 5 := Fin.last 4
private def leafEmb : Fin 4 ↪ Fin 5 := Fin.castSuccEmb

private noncomputable def counterSkipTM :=
  scanTable.toTM.extendTapes (tapeEmb counterTape)

private noncomputable def terminalTM (mode : LeafMode) := (leafTM mode).extendTapes leafEmb

private def bindingTape : Fin 5 := (1 : Fin 4).castSucc

private noncomputable def binderOn (b : Bool) := (binderTM b).extendTapes (tapeEmb bindingTape)

private noncomputable def rewindBindingsTM :=
  (MultiTapeMachine.rewindWork Bool).toTM.extendTapes (tapeEmb bindingTape)

private def resumeBinding (mode : LeafMode) (chosen : Bool) (q : Option BinderState) :
    Option MatrixState :=
  some (q.elim (.start mode 0) (.writeBinding mode chosen))

private noncomputable def resumeBindings (mode : LeafMode) (q : Option RewindWorkState) :
    Option MatrixState :=
  some (q.elim (.leaf mode (terminalTM mode).q₀) (.rewindBindings mode))

/-- The first `false` closes the doubly framed unary kind, before any name bits. -/
private def atHeader (mode : LeafMode) (cells : Fin 31) : MatrixState :=
  if cells.val = (kindLead .var).length then .back mode none cells
  else if cells.val = (kindLead .ex).length then .back mode (some false) cells
  else if cells.val = (kindLead .all).length then .back mode (some true) cells
  else .close mode (Fin.ofNat 8 (cells.val / 4))

private def backTarget (mode : LeafMode) (binder : Option Bool) : MatrixState :=
  binder.elim (.rewindBindings mode .start) (.choose mode)

private def resumeMatrix (mode : LeafMode) (s : Option ScanState) : Option MatrixState :=
  some (s.elim (.start mode 0) (.skip mode))

private def binaryAction (mode : LeafMode) (choice : Bool) : Turing.Action 5 Bool MatrixState :=
  if choice then
    ⟨0, Fin.lastCases (none, 1) (fun _ => (none, 0)), none, some (.skip mode scanTable.toTM.q₀)⟩
  else ⟨0, fun _ => (none, 0), none, some (.start mode 0)⟩

private noncomputable def matrixAction (choice : Bool) :
    MatrixState → Option Bool → (Fin 5 → Option Bool) → Turing.Action 5 Bool MatrixState
  | .boot, _, _ =>
    ⟨0, Fin.lastCases (some (some true), 0) (fun _ => (none, 0)), none,
      some (.start (bootMode choice) 0)⟩
  | .start mode seen, some bit, _ =>
    let cells := seen.val + 1
    if h : cells < 31 then
      let next := if bit then .start mode ⟨cells, h⟩ else atHeader mode ⟨cells, h⟩
      ⟨1, fun _ => (none, 0), none, some next⟩
    else ⟨0, fun _ => (none, 0), some false, none⟩
  | .close mode kind, some false, _ =>
    ⟨1, fun _ => (none, 0), none, some (.node mode kind)⟩
  | .node mode kind, _, _ =>
    match kind.val with
    | 1 => ⟨0, fun _ => (none, 0), some (mode.constant true), none⟩
    | 2 => ⟨0, fun _ => (none, 0), some (mode.constant false), none⟩
    | 3 => ⟨0, fun _ => (none, 0), none, some (.start mode.flip 0)⟩
    | 4 | 5 => binaryAction mode choice
    | _ => ⟨0, fun _ => (none, 0), some false, none⟩
  | .skip mode q, bit, work =>
    let a := counterSkipTM.tr q bit work
    { a with state := resumeMatrix mode a.state }
  | .leaf mode q, bit, work =>
    let a := (terminalTM mode).tr q bit work
    { a with state := a.state.map (.leaf mode) }
  | .back mode binder left, _, _ =>
    if h : left.val = 0 then ⟨0, fun _ => (none, 0), none, some (backTarget mode binder)⟩
    else ⟨-1, fun _ => (none, 0), none, some (.back mode binder ⟨left.val - 1, by omega⟩)⟩
  | .choose mode _, _, _ =>
    let b := mode.binderBit choice
    ⟨0, fun _ => (none, 0), none, some (.writeBinding mode b (binderOn b).q₀)⟩
  | .writeBinding mode b q, bit, work =>
    let a := (binderOn b).tr q bit work
    { a with state := resumeBinding mode b a.state }
  | .rewindBindings mode q, bit, work =>
    let a := rewindBindingsTM.tr q bit work
    { a with state := resumeBindings mode a.state }
  | _, _, _ => ⟨0, fun _ => (none, 0), some false, none⟩

private def matrixUniversal : MatrixState → Bool
  | .boot => true
  | .node mode kind => mode.both (kind.val == 4)
  | .choose mode isAll => mode.binderOwner isAll
  | _ => false

private noncomputable def matrixATM : MultiTapeATM 5 Bool MatrixState :=
  ofTMs (fun b => MultiTapeTM.ofTr .boot (matrixAction b)) matrixUniversal

private def matrixTapes (rs : List Bool) : Fin 5 → ℤ → Option Bool :=
  Fin.lastCases (tapeOfList [true]) (fun i => tapeOfList (leafWords rs [] i))

private def matrixHeads (r : ℕ) (p : ℤ) : Fin 5 → ℤ :=
  Fin.lastCases p (fun i => if i = (1 : Fin 4) then (r : ℤ) else 0)

/-- At descent entry the bindings head is at the frontier and the counter head is at the marker.
Only a scan temporarily moves the counter and only terminal lookup rewinds the bindings. -/
private def matrixCfg {S : Type} (input rs : List Bool) (state : Option S)
    (j : ℕ) (hj : j ≤ input.length) (r : ℕ := rs.length) (p : ℤ := 0)
    (out : List Bool := []) : Cfg 5 Bool S input :=
  ⟨state, ⟨1 + j, by omega⟩, matrixTapes rs, matrixHeads r p, out⟩

private def onBinding {S : Type} {input : List Bool} (c : Cfg 1 Bool S input) :
    Cfg 5 Bool S input :=
  embed (tapeEmb bindingTape) c (matrixTapes []) (fun _ => 0)

private theorem onBinding_cfg {S : Type} {input : List Bool} (rs : List Bool) (q : Option S)
    (j : ℕ) (hj : j ≤ input.length) (p : ℕ) :
    onBinding (⟨q, ⟨1 + j, by omega⟩, fun _ => tapeOfList rs, fun _ => (p : ℤ), []⟩ :
      Cfg 1 Bool S input) = matrixCfg input rs q j hj p := by
  rw [onBinding, embed_tapeEmb]
  refine Cfg.ext rfl rfl ?_ ?_ rfl
  all_goals
    funext i
    fin_cases i <;> rfl

private theorem onBinding_binderCfg (input rs : List Bool) (q : Option BinderState)
    (j : ℕ) (hj : j ≤ input.length) :
    onBinding (binderCfg input q j hj rs []) = matrixCfg input rs q j hj :=
  onBinding_cfg rs q j hj rs.length

private theorem matrixCfg_mapState {S S' : Type} (f : Option S → Option S')
    (input rs : List Bool) (q : Option S) (j : ℕ) (hj : j ≤ input.length) (r : ℕ) :
    (matrixCfg input rs q j hj r).mapState f = matrixCfg input rs (f q) j hj r := rfl

private def onCounter {S : Type} {input : List Bool} (rs : List Bool)
    (c : Cfg 1 Bool S input) : Cfg 5 Bool S input :=
  embed (tapeEmb counterTape) c (matrixTapes rs) (matrixHeads rs.length 0)

private def onLeaf {S : Type} {input : List Bool} (rs : List Bool)
    (c : Cfg 4 Bool S input) : Cfg 5 Bool S input :=
  embed leafEmb c (matrixTapes rs) (fun _ => 0)

private theorem onCounter_cfg {S : Type} (input rs : List Bool) (q : Option S)
    (j : ℕ) (hj : j ≤ input.length) (p : ℤ) (out : List Bool) :
    onCounter rs ((scanCfg input none j hj p out).withState q) =
      matrixCfg input rs q j hj rs.length p out := by
  rw [onCounter, embed_tapeEmb]
  refine Cfg.ext rfl rfl ?_ ?_ rfl
  all_goals
    funext i
    induction i using Fin.lastCases with
    | last =>
      simp only [counterTape, Function.update_self, matrixTapes, matrixCfg, matrixHeads,
        scanCfg, Cfg.withState, Fin.lastCases_last]
    | cast i =>
      simp only [counterTape, Function.update_of_ne (Fin.castSucc_ne_last i),
        matrixTapes, matrixCfg, matrixHeads, Fin.lastCases_castSucc]

private theorem onLeaf_cfg {S : Type} (input rs : List Bool) (q : Option S)
    (j : ℕ) (hj : j ≤ input.length) :
    onLeaf rs (wordsCfgAt input ⟨1 + j, by omega⟩ q (leafWords rs []) []) =
      matrixCfg input rs q j hj 0 := by
  have ho : counterTape ∉ Set.range leafEmb := by
    rintro ⟨i, hi⟩
    exact Fin.castSucc_ne_last i hi
  refine Cfg.ext rfl rfl ?_ ?_ rfl
  · funext i
    induction i using Fin.lastCases with
    | last =>
      exact embed_workTapes_of_notMem_range leafEmb _ _ _ ho
    | cast i =>
      change (embed leafEmb _ _ _).workTapes (leafEmb i) = Fin.lastCases _ _ i.castSucc
      rw [embed_workTapes_embed, Fin.lastCases_castSucc]
      rfl
  · funext i
    induction i using Fin.lastCases with
    | last =>
      change (embed leafEmb _ _ _).workTapePos counterTape =
        matrixHeads 0 0 counterTape
      rw [embed_workTapePos_of_notMem_range _ _ _ _ ho]
      rfl
    | cast i =>
      change (embed leafEmb _ _ _).workTapePos (leafEmb i) = matrixHeads 0 0 i.castSucc
      rw [embed_workTapePos_embed]
      simp only [wordsCfgAt, matrixHeads, Fin.lastCases_castSucc, Nat.cast_zero, ite_self]

private theorem next_matrix (b : Bool) {input : List Bool}
    {c : Cfg 5 Bool MatrixState input} {q : MatrixState} (h : c.state = some q) :
    matrixATM.next b c = (matrixAction b q c.inputSymbol c.workTapeSymbols).apply c :=
  by rw [matrixATM, next_ofTMs, step_of_state h, tr_ofTr]

private theorem next_matrixSkip (mode : LeafMode) (b : Bool) {input : List Bool}
    (c : Cfg 5 Bool ScanState input) (hc : c.state ≠ none) :
    matrixATM.next b (c.mapState (resumeMatrix mode)) =
      (counterSkipTM.step c).mapState (resumeMatrix mode) := by
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hc
  rw [next_matrix b (q := .skip mode q) (by simp [Cfg.mapState, hq, resumeMatrix]),
    step_of_state hq]
  rfl

private theorem next_matrixLeaf (mode : LeafMode) (b : Bool) {input : List Bool}
    (c : Cfg 5 Bool TerminalState input) (hc : c.state ≠ none) :
    matrixATM.next b (c.mapState (Option.map (.leaf mode))) =
      ((terminalTM mode).step c).mapState (Option.map (.leaf mode)) := by
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hc
  rw [next_matrix b (q := .leaf mode q) (by simp [Cfg.mapState, hq]), step_of_state hq]
  rfl

private structure MatrixResult {input : List Bool} (c : Cfg 5 Bool MatrixState input)
    (fuel : ℕ) (verdict : Prop) : Prop where
  halts : matrixATM.HaltsWithin fuel c
  accepts : matrixATM.AcceptsWithin fuel c ↔ verdict

private theorem MatrixResult.step {input : List Bool} {c d : Cfg 5 Bool MatrixState input}
    {n : ℕ} {P : Prop} (h : ∀ b, matrixATM.next b c = d) (hd : MatrixResult d n P) :
    MatrixResult c (n + 1) P :=
  ⟨haltsWithin_succ.mpr (fun b => h b ▸ hd.halts),
    (acceptsWithin_succ_of_next_eq h).trans hd.accepts⟩

private theorem MatrixResult.phase {input : List Bool} {c d : Cfg 5 Bool MatrixState input}
    {τ n : ℕ} {P : Prop}
    (hnext : ∀ i < τ, ∀ b, matrixATM.next b ((matrixATM.next false)^[i] c) =
      (matrixATM.next false)^[i + 1] c)
    (hrun : ∀ i < τ, ((matrixATM.next false)^[i] c).state ≠ none)
    (hlast : (matrixATM.next false)^[τ] c = d) (hle : τ ≤ n)
    (hd : MatrixResult d (n - τ) P) : MatrixResult c n P :=
  ⟨(haltsWithin_iff_of_phase hnext hrun hlast n).mpr ⟨hle, hd.halts⟩,
    (acceptsWithin_iff_of_phase hnext hrun hlast n).trans ((and_iff_right hle).trans hd.accepts)⟩

private theorem MatrixResult.congr {input : List Bool} {c : Cfg 5 Bool MatrixState input}
    {n : ℕ} {P Q : Prop} (h : MatrixResult c n P) (hPQ : P ↔ Q) : MatrixResult c n Q :=
  ⟨h.halts, h.accepts.trans hPQ⟩

/-- Take the scanner's actual running trace, redirecting its halting transition to the
next root. All leaf tapes are unchanged by this lift, including the preloaded binding list. -/
private theorem matrixSkip_phase (mode : LeafMode) (f : QBF ℕ) {input rest : List Bool}
    (rs : List Bool) (j : ℕ) (hj : j + (encQBF f).length ≤ input.length)
    (h : input.drop j = encQBF f ++ rest) :
    let c := matrixCfg input rs (some (.skip mode scanTable.toTM.q₀)) j (by omega) rs.length 1
    let d := matrixCfg input rs (some (.start mode 0)) (j + (encQBF f).length) hj
    let step := matrixATM.next false
    ∃ τ ≤ 2 * (encQBF f).length + 1,
      (∀ i < τ, ∀ b, matrixATM.next b (step^[i] c) = step^[i + 1] c) ∧
      (∀ i < τ, (step^[i] c).state ≠ none) ∧ step^[τ] c = d := by
  let c := scanCfg input (some scanTable.toTM.q₀) j (by omega) 1 []
  let d := scanCfg input none (j + (encQBF f).length) hj 0 []
  let t := 2 * (encQBF f).length + 1
  have hrun : scanTable.toTM.runFrom c t = d := runFrom_tree f j h hj []
  have hemb : counterSkipTM.runFrom (onCounter rs c) t = onCounter rs d := by
    simpa only [embedHom_apply, onCounter, hrun, counterSkipTM]
      using runFrom_map (embedHom scanTable.toTM (tapeEmb counterTape) (matrixTapes rs)
        (matrixHeads rs.length 0)) c t
  obtain ⟨u, hu, hnext, hr, hlast, _⟩ := exists_traced_phase_of_lift
    (D := counterSkipTM) (atm := matrixATM) (fun c => c.mapState (resumeMatrix mode))
    (next_matrixSkip mode · · ·) (onCounter rs c) t
  have hc : (onCounter rs c).mapState (resumeMatrix mode) =
      matrixCfg input rs (some (.skip mode scanTable.toTM.q₀)) j (by omega) rs.length 1 := by
    change (onCounter rs ((scanCfg input none j (by omega) 1 []).withState _)).mapState _ = _
    rw [onCounter_cfg]
    rfl
  have hd : (onCounter rs d).mapState (resumeMatrix mode) =
      matrixCfg input rs (some (.start mode 0)) (j + (encQBF f).length) hj := by
    change (onCounter rs ((scanCfg input none _ hj 0 []).withState none)).mapState _ = _
    rw [onCounter_cfg]
    rfl
  rw [hc] at hnext hr hlast
  rw [hemb, hd] at hlast
  exact ⟨u, hu, hnext, hr, hlast⟩

private theorem matrixLeaf_run (mode : LeafMode) (query : ℕ) (records : List (ℕ × Bool))
    {input suffix : List Bool} (j n : ℕ) (h : input.drop j = encQBF (.var query) ++ suffix)
    (hj : j + (encQBF (.var query)).length ≤ input.length)
    (hn : leafFuel query j (encList encBinding records) ≤ n) :
    MatrixResult (matrixCfg input (encList encBinding records)
      (some (.leaf mode (terminalTM mode).q₀)) j (by omega) 0) n
      (mode.answer (records.reverse.lookup query) = true) := by
  let rs := encList encBinding records
  let M := leafTM mode
  let c := wordsCfgAt input ⟨1 + j, by omega⟩ (some M.q₀) (leafWords rs []) []
  let t := leafFuel query j rs
  let d := M.runFrom c t
  have ⟨hh, ho⟩ := leafTM_run mode query records j h hj
  change d.state = none at hh
  change d.output = _ at ho
  have hrun : (terminalTM mode).runFrom (onLeaf rs c) t = onLeaf rs d := by
    simpa only [embedHom_apply, onLeaf, terminalTM, M, d]
      using runFrom_map (embedHom M leafEmb (matrixTapes rs) (fun _ => 0)) c t
  obtain ⟨u, hu, hnext, hr, hlast, _⟩ := exists_traced_phase_of_lift
    (D := terminalTM mode) (atm := matrixATM)
    (fun c => c.mapState (Option.map (MatrixState.leaf mode)))
    (next_matrixLeaf mode · · ·) (onLeaf rs c) t
  have hc : (onLeaf rs c).mapState (Option.map (MatrixState.leaf mode)) =
      matrixCfg input rs (some (MatrixState.leaf mode (terminalTM mode).q₀)) j (by omega) 0 := by
    dsimp only [c]
    rw [onLeaf_cfg input rs (some M.q₀) j (by omega), terminalTM, extendTapes_q₀]
    rfl
  rw [hc] at hnext hr hlast
  rw [hrun] at hlast
  have hhalt : ((onLeaf rs d).mapState (Option.map (MatrixState.leaf mode))).state = none := by
    simp only [Cfg.mapState_state, onLeaf, embed_state, hh, Option.map_none]
  refine MatrixResult.phase hnext hr hlast (hu.trans hn) ⟨haltsWithin_of_halted hhalt, ?_⟩
  rw [matrixATM.acceptsWithin_of_halted hhalt]
  simp only [Cfg.mapState_output, onLeaf, embed_output, ho, List.cons.injEq, and_true]

private theorem matrixInputSymbol {S : Type} {input rs rest : List Bool} {j : ℕ}
    {bit : Bool} (state : Option S) (h : input.drop j = bit :: rest) (hj : j + 1 ≤ input.length) :
    (matrixCfg input rs state j (by omega)).inputSymbol = some bit := by
  have hl : j < input.length := by omega
  obtain ⟨hb, _⟩ := List.cons_eq_cons.mp ((List.drop_eq_getElem_cons hl).symm.trans h)
  rw [inputSymbolInner j rfl hl, hb]

private theorem next_readHeader (mode : LeafMode) {input rs rest : List Bool} {j : ℕ} {bit : Bool}
    (h : input.drop j = bit :: rest) (hj : j + 1 ≤ input.length)
    (seen : Fin 31) (hs : seen.val + 1 < 31) (b : Bool) :
    let cells : Fin 31 := ⟨seen.val + 1, hs⟩
    let next := if bit then MatrixState.start mode cells else atHeader mode cells
    matrixATM.next b (matrixCfg input rs (some (.start mode seen)) j (by omega)) =
      matrixCfg input rs (some next) (j + 1) hj := by
  dsimp only
  rw [next_matrix b rfl, matrixInputSymbol _ h hj]
  tm_step [matrixCfg, matrixAction, dite_eq_left hs]

private theorem readHeader_backward (mode : LeafMode) {input rs rest : List Bool}
    (j m seen : ℕ) (h : input.drop j = List.replicate m true ++ (false :: rest))
    (hj : j + (m + 1) ≤ input.length) (hs : seen + (m + 1) < 31) {fuel : ℕ} {P : Prop}
    (hd : MatrixResult
      (matrixCfg input rs (some (atHeader mode ⟨seen + (m + 1), hs⟩))
        (j + (m + 1)) hj) fuel P) :
    MatrixResult (matrixCfg input rs (some (.start mode ⟨seen, by omega⟩))
      j (by omega)) ((m + 1) + fuel) P := by
  induction m generalizing j seen with
  | zero =>
    have hh : input.drop j = false :: rest := h
    have hn (b : Bool) := next_readHeader (rs := rs) mode hh hj ⟨seen, by omega⟩ hs b
    rw [show 0 + 1 + fuel = fuel + 1 by omega]
    refine MatrixResult.step (fun b => ?_) hd
    simpa only [Bool.false_eq_true, ite_false] using hn b
  | succ m ih =>
    have hh : input.drop j = true :: (List.replicate m true ++ (false :: rest)) := h
    have ht : input.drop (j + 1) = List.replicate m true ++ (false :: rest) := by
      rw [← List.drop_drop, hh, List.drop_succ_cons, List.drop_zero]
    have hp : j + 1 + (m + 1) = j + (m + 1 + 1) := by omega
    have hc : seen + 1 + (m + 1) = seen + (m + 1 + 1) := by omega
    have tail := ih (j + 1) (seen + 1) ht (by omega) (by omega)
      (by simpa only [hp, hc] using hd)
    have hn (b : Bool) := next_readHeader (rs := rs) mode hh (by omega) ⟨seen, by omega⟩
      (by dsimp only; omega) b
    rw [show m + 1 + 1 + fuel = (m + 1) + fuel + 1 by omega]
    exact MatrixResult.step (fun b => by simpa only [ite_true] using hn b) tail

private theorem restoreHeader_backward (mode : LeafMode) (binder : Option Bool)
    {input rs : List Bool} (j left : ℕ) (hl : left < 31) (hj : j + left ≤ input.length)
    {fuel : ℕ} {P : Prop}
    (hd : MatrixResult (matrixCfg input rs (some (backTarget mode binder))
      j (by omega)) fuel P) :
    MatrixResult (matrixCfg input rs (some (.back mode binder ⟨left, hl⟩))
      (j + left) hj) (fuel + left + 1) P := by
  induction left with
  | zero =>
    exact MatrixResult.step (fun b => by
      rw [next_matrix b rfl]
      tm_step [matrixCfg, matrixAction]) hd
  | succ left ih =>
    have htail := ih (by omega) (by omega) hd
    have hnext (b : Bool) :
        matrixATM.next b (matrixCfg input rs (some (.back mode binder ⟨left + 1, hl⟩))
          (j + (left + 1)) hj) =
        matrixCfg input rs (some (.back mode binder ⟨left, by omega⟩))
          (j + left) (by omega) := by
      rw [next_matrix b rfl]
      refine Cfg.ext rfl ?_ rfl (funext fun i => Int.add_zero _) rfl
      change moveInputPos (⟨1 + (j + (left + 1)), by omega⟩ : Fin (input.length + 2)) .neg =
        ⟨1 + (j + left), _⟩
      rw [moveInputPos_neg_of_ne_left _ (by
        intro he; have hz := congrArg Fin.val he; change 1 + (j + (left + 1)) = 0 at hz; omega)]
      exact Fin.ext (by dsimp only; omega)
    rw [show fuel + (left + 1) + 1 = (fuel + left + 1) + 1 by omega]
    exact MatrixResult.step hnext htail

private theorem kindLead_shape (k : QBF.Kind) :
    kindLead k = List.replicate (4 * kindIndex k + 1) true ++ [false] := by
  cases k <;> decide

private theorem kindLead_length (k : QBF.Kind) : (kindLead k).length = 4 * kindIndex k + 2 := by
  rw [kindLead_shape, List.length_append, List.length_replicate, List.length_singleton]

private theorem kindLead_small (k : QBF.Kind) : (kindLead k).length < 31 := by
  cases k <;> decide

private theorem header_backward (mode : LeafMode) (k : QBF.Kind) {input rs rest : List Bool}
    (j : ℕ) (h : input.drop j = kindLead k ++ rest)
    (hj : j + (kindLead k).length ≤ input.length) {fuel : ℕ} {P : Prop}
    (hd : MatrixResult (matrixCfg input rs
      (some (atHeader mode ⟨(kindLead k).length, kindLead_small k⟩))
      (j + (kindLead k).length) hj) fuel P) :
    MatrixResult (matrixCfg input rs (some (.start mode 0)) j (by omega))
      ((kindLead k).length + fuel) P := by
  have hl : (kindLead k).length = (4 * kindIndex k + 1) + 1 := kindLead_length k
  rw [kindLead_shape, List.append_assoc, List.singleton_append] at h
  rw [hl] at hj ⊢
  exact readHeader_backward mode j _ 0 h hj
    (by simpa only [Nat.zero_add, ← hl] using kindLead_small k)
    (by simpa only [Nat.zero_add, ← hl] using hd)

private theorem restoredHeader_backward (mode : LeafMode) (k : QBF.Kind) (binder : Option Bool)
    {input rs rest : List Bool} (j : ℕ) (h : input.drop j = kindLead k ++ rest)
    (hj : j + (kindLead k).length ≤ input.length) {fuel : ℕ} {P : Prop}
    (hk : atHeader mode ⟨(kindLead k).length, kindLead_small k⟩ =
      .back mode binder ⟨(kindLead k).length, kindLead_small k⟩)
    (hd : MatrixResult (matrixCfg input rs (some (backTarget mode binder)) j (by omega)) fuel P) :
    MatrixResult (matrixCfg input rs (some (.start mode 0)) j (by omega))
      (2 * (kindLead k).length + 1 + fuel) P := by
  rw [show 2 * (kindLead k).length + 1 + fuel =
    (kindLead k).length + (fuel + (kindLead k).length + 1) by omega]
  apply header_backward mode k j h hj
  rw [hk]
  exact restoreHeader_backward mode binder j _ (kindLead_small k) hj hd

private def rootWord (k : QBF.Kind) : List Bool := delimit (encToken (k, 0))

private theorem one_le_rootWord (k : QBF.Kind) : 1 ≤ (rootWord k).length :=
  List.length_pos_iff.mpr (delimit_ne_nil _)

private theorem matrixRoot_consume (mode : LeafMode) (k : QBF.Kind)
    (hk : k ≠ .var) (hq : k.isQuantifier = false)
    {input rs rest : List Bool} (j n : ℕ) (h : input.drop j = rootWord k ++ rest)
    (hj : j + (rootWord k).length ≤ input.length) (hn : (rootWord k).length ≤ n)
    {P : Prop} (hd : MatrixResult
      (matrixCfg input rs (some (.node mode (Fin.ofNat 8 (kindIndex k))))
        (j + (rootWord k).length) hj) (n - (rootWord k).length) P) :
    MatrixResult (matrixCfg input rs (some (.start mode 0)) j (by omega)) n P := by
  let l := (kindLead k).length
  have he : rootWord k = kindLead k ++ [false] := tokenWord_split k 0
  have hl : (rootWord k).length = l + 1 := by rw [he, List.length_append]; rfl
  rw [he, List.append_assoc, List.singleton_append] at h
  have ht : input.drop (j + l) = false :: rest := by
    rw [← List.drop_drop, h, List.drop_append_length]
  have ha : atHeader mode ⟨(kindLead k).length, kindLead_small k⟩ =
      .close mode (Fin.ofNat 8 (kindIndex k)) := by
    cases k <;> first | rfl | exact (hk rfl).elim | contradiction
  have hp : j + l + 1 ≤ input.length := by omega
  have hstep (b : Bool) :
      matrixATM.next b (matrixCfg input rs
        (some (.close mode (Fin.ofNat 8 (kindIndex k)))) (j + l) (by omega)) =
      matrixCfg input rs (some (.node mode (Fin.ofNat 8 (kindIndex k)))) (j + l + 1) hp := by
    rw [next_matrix b rfl, matrixInputSymbol _ ht hp]
    tm_step [matrixCfg, matrixAction]
  have hpos : j + (rootWord k).length = j + l + 1 := by omega
  have hc := MatrixResult.step hstep (by simpa only [hpos] using hd)
  have hr := header_backward (rs := rs) mode k j h (by omega) (by rw [ha]; exact hc)
  rwa [show l + (n - (rootWord k).length + 1) = n by omega] at hr

private def binaryKind (conjunction : Bool) : QBF.Kind := if conjunction then .and else .or

private def binaryNode (mode : LeafMode) (conjunction : Bool) : MatrixState :=
  .node mode (Fin.ofNat 8 (kindIndex (binaryKind conjunction)))

private theorem next_binaryNode (mode : LeafMode) (conjunction b : Bool) {input rs : List Bool}
    (j : ℕ) (hj : j ≤ input.length) :
    matrixATM.next b (matrixCfg input rs (some (binaryNode mode conjunction)) j hj) =
      if b then matrixCfg input rs (some (.skip mode scanTable.toTM.q₀)) j hj rs.length 1
      else matrixCfg input rs (some (.start mode 0)) j hj := by
  rw [next_matrix b rfl]
  have ha (bit : Option Bool) (work : Fin 5 → Option Bool) :
      matrixAction b (binaryNode mode conjunction) bit work = binaryAction mode b := by
    cases conjunction <;> rfl
  rw [ha]
  cases b
  · tm_step [matrixCfg, binaryAction]
  · simp only [binaryAction, ite_true]
    refine Cfg.ext rfl (moveInputPos_zero _) ?_ ?_ rfl
    · funext i
      induction i using Fin.lastCases with
      | last => simp only [Action.apply, matrixCfg, Fin.lastCases_last]
      | cast i => simp only [Action.apply, matrixCfg, Fin.lastCases_castSucc]
    · funext i
      induction i using Fin.lastCases with
      | last => simp only [Action.apply, matrixCfg, matrixHeads, Fin.lastCases_last,
          SignType.coe_one, zero_add]
      | cast i => simp only [Action.apply, matrixCfg, matrixHeads, Fin.lastCases_castSucc,
          SignType.coe_zero, add_zero]

private def branchValue (both : Bool) (L R : Prop) : Prop :=
  if both then L ∧ R else L ∨ R

private theorem matrixSplit (mode : LeafMode) (conjunction : Bool) {left : QBF ℕ}
    {input rs rest : List Bool} (j n : ℕ)
    (h : input.drop j = encQBF left ++ rest) (hj : j + (encQBF left).length ≤ input.length)
    {L R : Prop}
    (hl : MatrixResult (matrixCfg input rs (some (.start mode 0)) j (by omega)) n L)
    (hr : ∀ t, n ≤ t + (2 * (encQBF left).length + 1) →
      MatrixResult (matrixCfg input rs (some (.start mode 0)) (j + (encQBF left).length) hj) t R)
    (hn : 2 * (encQBF left).length + 1 ≤ n) :
    MatrixResult (matrixCfg input rs (some (binaryNode mode conjunction)) j (by omega)) (n + 1)
      (branchValue (mode.both conjunction) L R) := by
  obtain ⟨τ, hτ, hnext, hrun, hlast⟩ := matrixSkip_phase mode left rs j hj h
  let c := matrixCfg input rs (some (binaryNode mode conjunction)) j (by omega)
  have hpick (b : Bool) : MatrixResult (matrixATM.next b c) n (if b then R else L) := by
    rw [show matrixATM.next b c = _ from next_binaryNode mode conjunction b j (by omega)]
    cases b
    · exact hl
    · exact MatrixResult.phase hnext hrun hlast (by omega) (hr (n - τ) (by omega))
  have hu : matrixATM.universal (binaryNode mode conjunction) = mode.both conjunction := by
    cases conjunction <;> rfl
  refine ⟨haltsWithin_succ.mpr (fun b => (hpick b).halts), ?_⟩
  cases hown : mode.both conjunction
  · rw [matrixATM.acceptsWithin_succ_of_existential (c := c) rfl (hu.trans hown),
      Bool.exists_bool, (hpick false).accepts, (hpick true).accepts, branchValue]
    rfl
  · rw [matrixATM.acceptsWithin_succ_of_universal (c := c) rfl (hu.trans hown),
      Bool.forall_bool, (hpick false).accepts, (hpick true).accepts, branchValue]
    rfl

private def binaryForm (conjunction : Bool) (f g : QBF ℕ) : QBF ℕ :=
  if conjunction then .and f g else .or f g

private def constantKind (v : Bool) : QBF.Kind := if v then .top else .bot

private def constantForm (v : Bool) : QBF ℕ := if v then .top else .bot

private def assignment (records : List (ℕ × Bool)) (q : ℕ) : Bool :=
  (records.reverse.lookup q).getD false

private def matrixValue (mode : LeafMode) (records : List (ℕ × Bool)) (f : QBF ℕ) : Prop :=
  match mode with
  | .truth neg => (f.eval (assignment records) != neg) = true
  | .closure => ∀ q ∈ f.freeVars, q ∈ records.map Prod.fst

private theorem matrixValue_var (mode : LeafMode) (records : List (ℕ × Bool)) (q : ℕ) :
    mode.answer (records.reverse.lookup q) = true ↔ matrixValue mode records (.var q) := by
  cases mode with
  | truth neg => rfl
  | closure =>
    change (records.reverse.lookup q).isSome ↔ ∀ x ∈ (QBF.var q).freeVars, x ∈ records.map Prod.fst
    rw [List.lookup_isSome_iff, QBF.freeVars_var]
    constructor
    · rintro ⟨p, hp, hq⟩ x hx
      obtain rfl := Finset.mem_singleton.mp hx
      exact List.mem_map.mpr ⟨p, List.mem_reverse.mp hp, (beq_iff_eq.mp hq).symm⟩
    · intro h
      obtain ⟨p, hp, hq⟩ := List.mem_map.mp (h q (Finset.mem_singleton_self _))
      exact ⟨p, List.mem_reverse.mpr hp, beq_iff_eq.mpr hq.symm⟩

private theorem matrixValue_not (mode : LeafMode) (records : List (ℕ × Bool)) (f : QBF ℕ) :
    matrixValue mode.flip records f ↔ matrixValue mode records (.not f) := by
  cases mode with
  | closure => rfl
  | truth neg =>
    simp only [LeafMode.flip, matrixValue, QBF.eval_not]
    cases neg <;> cases f.eval (assignment records) <;> decide

private theorem matrixValue_binary (mode : LeafMode) (conjunction : Bool)
    (records : List (ℕ × Bool)) (f g : QBF ℕ) :
    branchValue (mode.both conjunction) (matrixValue mode records f) (matrixValue mode records g) ↔
      matrixValue mode records (binaryForm conjunction f g) := by
  cases mode with
  | closure =>
    cases conjunction <;>
      simp [matrixValue, LeafMode.both, branchValue, binaryForm, Finset.mem_union, or_imp,
        forall_and]
  | truth neg =>
    have hv : (binaryForm conjunction f g).eval (assignment records) =
        if conjunction then f.eval (assignment records) && g.eval (assignment records)
        else f.eval (assignment records) || g.eval (assignment records) := by
      cases conjunction <;> rfl
    simp only [matrixValue, LeafMode.both, hv, branchValue]
    cases conjunction <;> cases neg <;> cases f.eval (assignment records) <;>
      cases g.eval (assignment records) <;> simp

private def matrixFuel (f : QBF ℕ) (j : ℕ) (rs : List Bool) : ℕ :=
  j + 16 * (encQBF f).length + 3 * rs.length + 20

private abbrev MatrixSpec (f : QBF ℕ) : Prop :=
  ∀ (records : List (ℕ × Bool)) (mode : LeafMode) (input suffix : List Bool) (j n : ℕ),
    input.drop j = encQBF f ++ suffix → ∀ hj : j ≤ input.length,
    matrixFuel f j (encList encBinding records) ≤ n →
    MatrixResult (matrixCfg input (encList encBinding records) (some (.start mode 0)) j hj) n
      (matrixValue mode records f)

private theorem matrixConstant (mode : LeafMode) (v : Bool) (input rs : List Bool)
    (j n : ℕ) (hj : j ≤ input.length) :
    MatrixResult (matrixCfg input rs (some (.node mode (Fin.ofNat 8 (kindIndex (constantKind v)))))
      j hj) (n + 1) (mode.constant v = true) := by
  let d := matrixCfg input rs (none : Option MatrixState) j hj rs.length 0 [mode.constant v]
  refine MatrixResult.step (d := d) (fun b => ?_) ⟨haltsWithin_of_halted rfl, ?_⟩
  · rw [next_matrix b rfl]
    cases v <;> tm_step [d, matrixCfg, matrixAction, constantKind, kindIndex]
  · rw [matrixATM.acceptsWithin_of_halted (c := d) rfl]
    simp only [d, matrixCfg, List.cons.injEq, and_true]

private theorem matrixSpec_const (v : Bool) : MatrixSpec (constantForm v) := by
  intro records mode input suffix j n h hj hn
  have he : encQBF (constantForm v) = rootWord (constantKind v) := by cases v <;> rfl
  unfold matrixFuel at hn
  rw [he] at h hn
  have hs := congrArg List.length h
  simp only [List.length_drop, List.length_append] at hs
  have hp := one_le_rootWord (constantKind v)
  have hk : constantKind v ≠ .var := by cases v <;> decide
  have hq : (constantKind v).isQuantifier = false := by cases v <;> rfl
  apply matrixRoot_consume mode (constantKind v) hk hq j n h (by omega) (by omega)
  have run := matrixConstant mode v input (encList encBinding records)
    (j + (rootWord (constantKind v)).length) (n - (rootWord (constantKind v)).length - 1)
    (by omega)
  rw [show n - (rootWord (constantKind v)).length - 1 + 1 =
    n - (rootWord (constantKind v)).length by omega] at run
  exact run.congr (by
    cases mode <;> cases v <;> simp [matrixValue, constantForm, LeafMode.constant])

private theorem next_matrixNot (mode : LeafMode) (b : Bool) {input rs : List Bool}
    (j : ℕ) (hj : j ≤ input.length) :
    matrixATM.next b
        (matrixCfg input rs (some (.node mode (Fin.ofNat 8 (kindIndex .not)))) j hj) =
      matrixCfg input rs (some (.start mode.flip 0)) j hj := by
  rw [next_matrix b rfl]
  tm_step [matrixCfg, matrixAction, kindIndex]

private theorem matrixSpec_not {f : QBF ℕ} (ih : MatrixSpec f) : MatrixSpec (.not f) := by
  intro records mode input suffix j n h hj hn
  have he : encQBF (.not f) = rootWord .not ++ encQBF f := rfl
  unfold matrixFuel at hn
  rw [he, List.append_assoc] at h
  rw [he, List.length_append] at hn
  have hs := congrArg List.length h
  simp only [List.length_drop, List.length_append] at hs
  have hroot := one_le_rootWord .not
  let p := j + (rootWord .not).length
  have hc : input.drop p = encQBF f ++ suffix := by
    dsimp only [p]
    rw [← List.drop_drop, h, List.drop_append_length]
  have hp : p ≤ input.length := by dsimp only [p]; omega
  have hr := ih records mode.flip input suffix p (n - (rootWord .not).length - 1) hc hp
    (by dsimp only [matrixFuel, p]; omega)
  have run := MatrixResult.step (fun b => next_matrixNot mode b p hp)
    (hr.congr (matrixValue_not mode records f))
  rw [show n - (rootWord .not).length - 1 + 1 = n - (rootWord .not).length by omega] at run
  exact matrixRoot_consume mode .not (by decide) rfl j n h (by omega) (by omega) run

private theorem matrixSpec_binary (conjunction : Bool)
    {f g : QBF ℕ} (ihl : MatrixSpec f) (ihr : MatrixSpec g) :
    MatrixSpec (binaryForm conjunction f g) := by
  intro records mode input suffix j n h hj hn
  let k := binaryKind conjunction
  have he : encQBF (binaryForm conjunction f g) = rootWord k ++ (encQBF f ++ encQBF g) := by
    cases conjunction <;>
      simp only [binaryForm, k, binaryKind, rootWord, Bool.false_eq_true, ite_false, ite_true,
        encQBF_apply, QBF.tokens, encList_cons, encList_append]
  have hk : k ≠ .var := by cases conjunction <;> decide
  have hq : k.isQuantifier = false := by cases conjunction <;> rfl
  unfold matrixFuel at hn
  rw [he, List.append_assoc, List.append_assoc] at h
  rw [he, List.length_append, List.length_append] at hn
  have hs := congrArg List.length h
  simp only [List.length_drop, List.length_append] at hs
  have hroot := one_le_rootWord k
  let p := j + (rootWord k).length
  let m := n - (rootWord k).length - 1
  have hl : input.drop p = encQBF f ++ (encQBF g ++ suffix) := by
    dsimp only [p]
    rw [← List.drop_drop, h, List.drop_append_length]
  have hr : input.drop (p + (encQBF f).length) = encQBF g ++ suffix := by
    rw [← List.drop_drop, hl, List.drop_append_length]
  have run := matrixSplit mode conjunction p m hl (by dsimp only [p]; omega)
    (ihl records mode input _ p m hl (by dsimp only [p]; omega) (by
      dsimp only [matrixFuel, p, m]; omega))
    (fun t ht => ihr records mode input suffix _ t hr (by dsimp only [p]; omega) (by
      dsimp only [matrixFuel, p, m] at *
      omega))
    (by dsimp only [m]; omega)
  rw [show m + 1 = n - (rootWord k).length by dsimp only [m]; omega] at run
  exact matrixRoot_consume mode k hk hq j n h (by omega) (by omega)
    (run.congr (matrixValue_binary mode conjunction records f g))

/-! ### Binding updates and terminal lookup -/

private theorem next_writeBinding (mode : LeafMode) (chosen b : Bool) {input : List Bool}
    (c : Cfg 5 Bool BinderState input) (hc : c.state ≠ none) :
    matrixATM.next b (c.mapState (resumeBinding mode chosen)) =
      ((binderOn chosen).step c).mapState (resumeBinding mode chosen) := by
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hc
  rw [next_matrix b (q := .writeBinding mode chosen q) (by simp [Cfg.mapState, hq, resumeBinding]),
    step_of_state hq]
  rfl

private theorem next_rewindBindings (mode : LeafMode) (b : Bool) {input : List Bool}
    (c : Cfg 5 Bool RewindWorkState input) (hc : c.state ≠ none) :
    matrixATM.next b (c.mapState (resumeBindings mode)) =
      (rewindBindingsTM.step c).mapState (resumeBindings mode) := by
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hc
  rw [next_matrix b (q := .rewindBindings mode q) (by simp [Cfg.mapState, hq, resumeBindings]),
    step_of_state hq]
  rfl

private theorem binding_trace {S : Type} {input : List Bool} (D : MultiTapeTM 1 Bool S)
    (resume : Option S → Option MatrixState)
    (hstep : ∀ b (c : Cfg 5 Bool S input), c.state ≠ none →
      matrixATM.next b (c.mapState resume) =
        ((D.extendTapes (tapeEmb bindingTape)).step c).mapState resume)
    {c d : Cfg 1 Bool S input} {t : ℕ} (h : D.runFrom c t = d) :
    let start := (onBinding c).mapState resume
    let stop := (onBinding d).mapState resume
    let step := matrixATM.next false
    ∃ τ ≤ t, (∀ i < τ, ∀ b, matrixATM.next b (step^[i] start) = step^[i + 1] start) ∧
      (∀ i < τ, (step^[i] start).state ≠ none) ∧ step^[τ] start = stop := by
  have hr : (D.extendTapes (tapeEmb bindingTape)).runFrom (onBinding c) t = onBinding d := by
    simpa only [embedHom_apply, onBinding, h] using
      runFrom_map (embedHom D (tapeEmb bindingTape) (matrixTapes []) (fun _ => 0)) c t
  obtain ⟨u, hu, hn, hrun, hlast, _⟩ :=
    exists_traced_phase_of_lift (fun c => c.mapState resume) hstep (onBinding c) t
  exact ⟨u, hu, hn, hrun, hlast.trans (congrArg (fun c => c.mapState resume) hr)⟩

private theorem writeBinding_phase (mode : LeafMode) (isAll : Bool) (name : ℕ) (chosen : Bool)
    (records : List (ℕ × Bool)) {input suffix : List Bool} (j : ℕ)
    (h : input.drop j = binderWord isAll name ++ suffix)
    (hj : j + (binderWord isAll name).length ≤ input.length) :
    let rs := encList encBinding records
    let rs' := encList encBinding (records ++ [(name, chosen)])
    let c := matrixCfg input rs (some (.writeBinding mode chosen (binderOn chosen).q₀))
      j (by omega)
    let d := matrixCfg input rs' (some (.start mode 0))
      (j + (binderWord isAll name).length) hj
    let step := matrixATM.next false
    ∃ τ ≤ 2 * (binderWord isAll name).length + 3,
      (∀ i < τ, ∀ b, matrixATM.next b (step^[i] c) = step^[i + 1] c) ∧
      (∀ i < τ, (step^[i] c).state ≠ none) ∧ step^[τ] c = d ∧
      input.drop (j + (binderWord isAll name).length) = suffix := by
  obtain ⟨t, ht, hrun, hdrop⟩ := runFrom_binder isAll name chosen records j h hj []
  obtain ⟨τ, hτ, hn, hr, hl⟩ := binding_trace (binderTM chosen) (resumeBinding mode chosen)
    (fun b c hc => next_writeBinding mode chosen b c hc) hrun
  simp only [onBinding_binderCfg, matrixCfg_mapState, resumeBinding, Option.elim] at hn hr hl
  exact ⟨τ, hτ.trans ht, hn, hr, hl, hdrop⟩

private theorem rewindBindings_phase (mode : LeafMode) {input : List Bool}
    (rs : List Bool) (j : ℕ) (hj : j ≤ input.length) :
    let c := matrixCfg input rs (some (.rewindBindings mode .start)) j hj
    let d := matrixCfg input rs (some (.leaf mode (terminalTM mode).q₀)) j hj 0
    let step := matrixATM.next false
    ∃ τ ≤ rs.length + 2, (∀ i < τ, ∀ b, matrixATM.next b (step^[i] c) = step^[i + 1] c) ∧
      (∀ i < τ, (step^[i] c).state ≠ none) ∧ step^[τ] c = d := by
  let r := (MultiTapeMachine.rewindWork Bool).toTM
  let ip : Fin (input.length + 2) := ⟨1 + j, by omega⟩
  let c : Cfg 1 Bool RewindWorkState input :=
    ⟨some .start, ip, fun _ => tapeOfList rs, fun _ => (rs.length : ℤ), []⟩
  let d : Cfg 1 Bool RewindWorkState input := ⟨none, ip, fun _ => tapeOfList rs, fun _ => 0, []⟩
  have h : r.runFrom c (rs.length + 2) = d :=
    MultiTapeMachine.runFrom_rewindWork_none ip (tapeOfList rs) [] rfl le_rfl
  obtain ⟨τ, hτ, hn, hr, hl⟩ := binding_trace r (resumeBindings mode)
    (fun b c hc => next_rewindBindings mode b c hc) h
  have hc : (onBinding c).mapState (resumeBindings mode) =
      matrixCfg input rs (some (.rewindBindings mode .start)) j hj := by
    dsimp only [c, ip]
    rw [onBinding_cfg rs (some RewindWorkState.start) j hj rs.length]
    rfl
  have hd : (onBinding d).mapState (resumeBindings mode) =
      matrixCfg input rs (some (.leaf mode (terminalTM mode).q₀)) j hj 0 := by
    have he := onBinding_cfg (input := input) rs (none : Option RewindWorkState) j hj 0
    change onBinding d = _ at he
    rw [he, matrixCfg_mapState]
    rfl
  rw [hc] at hn hr hl
  rw [hd] at hl
  exact ⟨τ, hτ, hn, hr, hl⟩

private theorem matrixSpec_var (query : ℕ) : MatrixSpec (.var query) := by
  intro records mode input suffix j n h hj hn
  let rs := encList encBinding records
  have hlen := congrArg List.length h
  simp only [List.length_drop, List.length_append] at hlen
  have hp : j + (encQBF (.var query)).length ≤ input.length := by omega
  have hname : (encNat query).length ≤ (encQBF (.var query)).length := by
    enc_len [encQBF_var_tag]
  have hlead : input.drop j = kindLead .var ++ (delimit (encNat query) ++ suffix) := by
    rw [h, encQBF_var_tag]
    rfl
  obtain ⟨τ, hτ, hnext, hrun, hlast⟩ := rewindBindings_phase mode rs j hj
  have hf : leafFuel query j (encList encBinding records) + τ + 5 ≤ n := by
    change τ ≤ (encList encBinding records).length + 2 at hτ
    unfold matrixFuel at hn
    unfold leafFuel
    omega
  have leaf := (matrixLeaf_run mode query records j (n - 5 - τ) h hp (by omega)).congr
    (matrixValue_var mode records query)
  have hd := MatrixResult.phase hnext hrun hlast (n := n - 5) (by omega) leaf
  have hread := restoredHeader_backward mode .var none j hlead (by
    have he := congrArg List.length hlead
    simp only [List.length_drop, List.length_append] at he
    omega) rfl hd
  change MatrixResult _ (5 + (n - 5)) _ at hread
  rwa [Nat.add_sub_of_le (by omega : 5 ≤ n)] at hread

private def quantified (isAll : Bool) (name : ℕ) (f : QBF ℕ) : QBF ℕ :=
  if isAll then .all name f else .ex name f

private theorem assignment_snoc (records : List (ℕ × Bool)) (name : ℕ) (b : Bool) :
    assignment (records ++ [(name, b)]) = Function.update (assignment records) name b := by
  funext q
  rw [assignment, List.reverse_append, List.reverse_singleton, List.singleton_append]
  by_cases h : q = name
  · subst q
    simp [List.lookup]
  · have hb : (q == name) = false := Bool.eq_false_iff.mpr (h ∘ beq_iff_eq.mp)
    simp [List.lookup, assignment, h, hb]

private theorem matrixValue_binder (mode : LeafMode) (isAll : Bool) (name : ℕ)
    (records : List (ℕ × Bool)) (f : QBF ℕ) :
    branchValue (mode.binderOwner isAll)
      (matrixValue mode (records ++ [(name, mode.binderBit false)]) f)
      (matrixValue mode (records ++ [(name, mode.binderBit true)]) f) ↔
      matrixValue mode records (quantified isAll name f) := by
  cases mode with
  | closure =>
    have hc : matrixValue .closure (records ++ [(name, false)]) f ↔
        ∀ q ∈ f.freeVars.erase name, q ∈ records.map Prod.fst := by
      simp only [matrixValue, List.map_append, List.map_cons, List.map_nil, List.mem_append,
        List.mem_singleton]
      constructor
      · intro h q hq
        obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hq
        exact (h q hm).resolve_right hne
      · intro h q hq
        by_cases he : q = name
        · exact Or.inr he
        · exact Or.inl (h q (Finset.mem_erase.mpr ⟨he, hq⟩))
    cases isAll <;> simpa only [LeafMode.binderOwner, LeafMode.binderBit, matrixValue,
      branchValue, Bool.false_eq_true, ite_false, or_self, quantified, ite_true, QBF.freeVars_ex,
      QBF.freeVars_all] using hc
  | truth neg =>
    simp only [LeafMode.binderOwner, LeafMode.binderBit, matrixValue, assignment_snoc, branchValue]
    cases isAll <;> cases neg <;>
      cases h₀ : f.eval (Function.update (assignment records) name false) <;>
      cases h₁ : f.eval (Function.update (assignment records) name true) <;>
      simp [quantified, h₀, h₁]

private theorem chooseBinding (mode : LeafMode) (isAll : Bool) {input rs : List Bool}
    (j n : ℕ) (hj : j ≤ input.length) {P : Bool → Prop}
    (hd : ∀ b, MatrixResult (matrixCfg input rs
      (some (.writeBinding mode (mode.binderBit b) (binderOn (mode.binderBit b)).q₀))
      j hj) n (P b)) :
    MatrixResult (matrixCfg input rs (some (.choose mode isAll)) j hj)
      (n + 1) (branchValue (mode.binderOwner isAll) (P false) (P true)) := by
  let c := matrixCfg input rs (some (MatrixState.choose mode isAll)) j hj
  have h (b : Bool) : MatrixResult (matrixATM.next b c) n (P b) := by
    rw [show matrixATM.next b c = matrixCfg input rs
        (some (.writeBinding mode (mode.binderBit b) (binderOn (mode.binderBit b)).q₀))
        j hj by
      rw [next_matrix b rfl]
      tm_step [c, matrixCfg, matrixAction]]
    exact hd b
  refine ⟨haltsWithin_succ.mpr (fun b => (h b).halts), ?_⟩
  cases ho : mode.binderOwner isAll
  · rw [matrixATM.acceptsWithin_succ_of_existential (c := c) rfl ho,
      Bool.exists_bool, (h false).accepts, (h true).accepts, branchValue]
    rfl
  · rw [matrixATM.acceptsWithin_succ_of_universal (c := c) rfl ho,
      Bool.forall_bool, (h false).accepts, (h true).accepts, branchValue]
    rfl

private theorem binderRecords_growth (isAll : Bool) (name : ℕ) (b : Bool)
    (records : List (ℕ × Bool)) :
    (encList encBinding (records ++ [(name, b)])).length ≤
      (encList encBinding records).length + 2 * (binderWord isAll name).length := by
  rw [show binderWord isAll name = _ from tokenWord_split (binderKind isAll) name]
  enc_len [encList_append, List.append_nil, encBinding, kindLead_length]

private theorem quantified_word (isAll : Bool) (name : ℕ) (f : QBF ℕ) :
    encQBF (quantified isAll name f) = binderWord isAll name ++ encQBF f := by
  cases isAll <;> rfl

private theorem matrixSpec_binder {f : QBF ℕ} (isAll : Bool) (name : ℕ) (ih : MatrixSpec f) :
    MatrixSpec (quantified isAll name f) := by
  intro records mode input suffix j n h hj hn
  let rs := encList encBinding records
  let word := binderWord isAll name
  let k := binderKind isAll
  let cost := 2 * (kindLead k).length + 1
  have hw : input.drop j = word ++ (encQBF f ++ suffix) := by
    rw [h, quantified_word, List.append_assoc]
  have hlo : input.drop j = kindLead k ++ (delimit (encNat name) ++ (encQBF f ++ suffix)) := by
    rw [hw, show word = kindLead k ++ delimit (encNat name) from tokenWord_split k name,
      List.append_assoc]
  have hlen := congrArg List.length hw
  simp only [List.length_drop, List.length_append] at hlen
  have hlead : (kindLead k).length < word.length := by
    rw [show word = _ from tokenWord_split k name, List.length_append]
    exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr (delimit_ne_nil _))
  have hj' : j + word.length ≤ input.length := by omega
  have hmin : j + 16 * (word.length + (encQBF f).length) + 3 * rs.length + 20 ≤ n := by
    simpa only [matrixFuel, quantified_word, List.length_append, word, rs] using hn
  let m := n - cost - 1
  have hwrite (b : Bool) :
      MatrixResult (matrixCfg input rs
        (some (.writeBinding mode (mode.binderBit b) (binderOn (mode.binderBit b)).q₀))
        j hj) m (matrixValue mode (records ++ [(name, mode.binderBit b)]) f) := by
    let chosen := mode.binderBit b
    obtain ⟨τ, hτ, hnext, hrun, hlast, hdrop⟩ :=
      writeBinding_phase mode isAll name chosen records j hw hj'
    have hg := binderRecords_growth isAll name chosen records
    have hd := ih (records ++ [(name, chosen)]) mode input suffix (j + word.length)
      (m - τ) hdrop hj' (by
        change j + word.length + 16 * (encQBF f).length +
          3 * (encList encBinding (records ++ [(name, chosen)])).length + 20 ≤ m - τ
        change τ ≤ 2 * word.length + 3 at hτ
        change (encList encBinding (records ++ [(name, chosen)])).length ≤
          rs.length + 2 * word.length at hg
        dsimp only [m, cost]
        omega)
    exact MatrixResult.phase hnext hrun hlast (n := m) (by
      change τ ≤ 2 * word.length + 3 at hτ
      dsimp only [m, cost]
      omega) hd
  have hd := (chooseBinding mode isAll j m hj hwrite).congr
    (matrixValue_binder mode isAll name records f)
  have hk : atHeader mode ⟨(kindLead k).length, kindLead_small k⟩ =
      .back mode (some isAll) ⟨(kindLead k).length, kindLead_small k⟩ := by cases isAll <;> rfl
  have htotal : cost + (m + 1) = n := by dsimp only [cost, m]; omega
  rw [← htotal]
  exact restoredHeader_backward mode k (some isAll) j hlo (by omega) hk hd

/-- Each branch charges the visited headers and skipped subtrees once. The absolute cursor
pays for the terminal input rewind, and each binder's token pays for the newly appended record.
Only a variable leaf charges a rewind and lookup over the accumulated list. -/
private theorem matrixSpec_run (f : QBF ℕ) : MatrixSpec f := by
  induction f with
  | var q => exact matrixSpec_var q
  | top => exact matrixSpec_const true
  | bot => exact matrixSpec_const false
  | not _ ih => exact matrixSpec_not ih
  | and _ _ ihl ihr => exact matrixSpec_binary true ihl ihr
  | or _ _ ihl ihr => exact matrixSpec_binary false ihl ihr
  | ex q _ ih => exact matrixSpec_binder false q ih
  | all q _ ih => exact matrixSpec_binder true q ih

private def stagedMatrix (mode : LeafMode) (records : List (ℕ × Bool))
    (f : QBF ℕ) (before suffix : List Bool) :
    Cfg 5 Bool MatrixState (before ++ (encQBF f ++ suffix)) :=
  matrixCfg _ (encList encBinding records) (some (.start mode 0)) before.length (by simp)

private theorem run_stagedMatrix (mode : LeafMode) (records : List (ℕ × Bool))
    (f : QBF ℕ) (before suffix : List Bool) :
    MatrixResult (stagedMatrix mode records f before suffix)
      (matrixFuel f before.length (encList encBinding records)) (matrixValue mode records f) :=
  matrixSpec_run f records mode _ suffix before.length _ (List.drop_append_length ..)
    (by simp) le_rfl

/-! ### Deciding true closed formulas from blank tapes -/

private theorem next_boot (input : List Bool) (b : Bool) :
    matrixATM.next b (matrixATM.toPTM.toNTM.initCfg input) =
      matrixCfg input [] (some (.start (bootMode b) 0)) 0 (Nat.zero_le _) := by
  have hi : matrixATM.toPTM.toNTM.initCfg input = Cfg.init MatrixState.boot input := rfl
  rw [hi, next_matrix b rfl]
  simp only [matrixAction]
  refine Cfg.ext rfl ?_ ?_ ?_ rfl
  · change moveInputPos (1 : Fin (input.length + 2)) 0 = ⟨1, _⟩
    exact (moveInputPos_zero _).trans rfl
  · funext i
    induction i using Fin.lastCases with
    | last =>
      have h := (tapeOfList_append_single ([] : List Bool) true).symm
      simpa only [Action.apply_workTapes, Cfg.init, matrixCfg, matrixTapes, Fin.lastCases_last,
        List.nil_append, List.length_nil, Nat.cast_zero, tapeOfList_nil] using h
    | cast i =>
      simp only [Action.apply_workTapes, Cfg.init, matrixCfg, matrixTapes, Fin.lastCases_castSucc]
      fin_cases i <;> exact tapeOfList_nil.symm
  · funext i
    induction i using Fin.lastCases <;>
      simp only [Action.apply_workTapePos, Cfg.init, matrixCfg, matrixHeads, Fin.lastCases_last,
        Fin.lastCases_castSucc, SignType.coe_zero, add_zero, List.length_nil, Nat.cast_zero,
        ite_self]

/-- Every branch starts with blank work tapes. The universal boot installs the counter marker
and requires both truth and closure, without any closedness or prenex hypothesis. -/
private theorem run_blank (f : QBF ℕ) :
    matrixATM.toPTM.toNTM.RunsInTime (encQBF f) (16 * (encQBF f).length + 21) ∧
      (matrixATM.Accepts (encQBF f) ↔ f.Closed ∧ f.eval (fun _ => false) = true) := by
  let c := matrixATM.toPTM.toNTM.initCfg (encQBF f)
  let n := 16 * (encQBF f).length + 20
  have h (b : Bool) : MatrixResult (matrixATM.next b c) n (matrixValue (bootMode b) [] f) := by
    rw [next_boot]
    exact matrixSpec_run f [] (bootMode b) (encQBF f) [] 0 n (by simp)
      (Nat.zero_le _) (by simp only [matrixFuel, n, encList_nil, List.length_nil, mul_zero,
        Nat.zero_add, Nat.add_zero, le_refl])
  have ht : matrixATM.toPTM.toNTM.RunsInTime (encQBF f) (n + 1) :=
    runsInTime_iff_haltsWithin.mpr (haltsWithin_succ.mpr (fun b => (h b).halts))
  have hclosed : matrixValue .closure [] f ↔ f.Closed := by
    change (∀ q ∈ f.freeVars, q ∈ ([] : List ℕ)) ↔ f.freeVars = ∅
    simp only [Finset.eq_empty_iff_forall_notMem, List.not_mem_nil, imp_false]
  have htruth : matrixValue (.truth false) [] f ↔ f.eval (fun _ => false) = true := by
    have hσ : assignment [] = fun _ => false := rfl
    simp [matrixValue, hσ]
  refine ⟨ht, ?_⟩
  rw [accepts_iff_acceptsWithin ht,
    matrixATM.acceptsWithin_succ_of_universal (c := c) rfl rfl, Bool.forall_bool,
    (h false).accepts, (h true).accepts]
  exact and_comm.trans (and_congr hclosed htruth)

/-! ### Deciding the raw image of TQBF -/

private noncomputable def rawATM : MultiTapeATM 5 Bool (GuardedQBFState MatrixState) :=
  guardQBF matrixATM

/-- Every raw word halts within the affine budget on every branch. Acceptance is exactly the
image of true closed formulas under the existing `encQBF` encoding. -/
private theorem run_raw (w : List Bool) :
    rawATM.toPTM.toNTM.RunsInTime w (19 * w.length + 25) ∧
      (rawATM.Accepts w ↔ w ∈ encQBF '' Cslib.Complexity.TQBF) := by
  have hb (hw : ∃ f : QBF ℕ, encQBF f = w) :
      matrixATM.toPTM.toNTM.RunsInTime w (16 * w.length + 21) := by
    obtain ⟨f, rfl⟩ := hw
    exact (run_blank f).1
  have cost : 3 * w.length + 4 + (16 * w.length + 21) = 19 * w.length + 25 := by omega
  obtain ⟨ht, ha⟩ := guardQBF_run matrixATM w _ hb
  rw [cost] at ht
  refine ⟨ht, ha.trans ⟨?_, ?_⟩⟩
  · rintro ⟨⟨f, rfl⟩, h⟩
    exact ⟨f, (run_blank f).2.mp h, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨⟨f, rfl⟩, (run_blank f).2.mpr hf⟩

/-- The words encoding true closed QBFs are decided by a five-tape alternating machine within
`19 * w.length + 25` moves on every branch, including malformed inputs. -/
public theorem _root_.Cslib.Complexity.image_TQBF_mem_ATIME :
    encQBF '' Cslib.Complexity.TQBF ∈ ATIME encBits id := by
  refine ⟨19, 25, 5, GuardedQBFState MatrixState, inferInstance, rawATM, ?_⟩
  intro w
  obtain ⟨ht, ha⟩ := run_raw w
  exact ⟨ht, ha.symm⟩

private theorem raw_accepts_code (f : QBF ℕ) :
    rawATM.Accepts (encQBF f) ↔ f ∈ Cslib.Complexity.TQBF := by
  rw [(run_raw (encQBF f)).2]
  exact ⟨fun ⟨g, hg, h⟩ => encQBF.injective h ▸ hg, fun h => ⟨f, h, rfl⟩⟩

private example : rawATM.Accepts (encQBF (.and (.ex 4 (.var 4)) (.not (.all 4 (.var 4))))) :=
  (raw_accepts_code _).mpr (Cslib.Complexity.mem_TQBF.mpr (by decide))

private example : ¬ rawATM.Accepts (encQBF (.all 0 (.var 0))) := by
  rw [raw_accepts_code, Cslib.Complexity.mem_TQBF]
  decide

private example : ¬ rawATM.Accepts (encQBF (.not (.var 0))) := by
  rw [raw_accepts_code, Cslib.Complexity.mem_TQBF]
  decide

private example : ¬ rawATM.Accepts [] := by
  rw [(run_raw []).2]
  rintro ⟨f, _, hf⟩
  cases f <;> cases hf

private example :
    matrixATM.Accepts (encQBF (QBF.blocks false [[], [0]] (.and (.or .top .bot) (.var 0)))) :=
  (run_blank _).2.mpr (by decide)

private example :
    let f : QBF ℕ := .all 0 (.var 0)
    f.Closed ∧ ¬matrixATM.Accepts (encQBF f) := by
  exact ⟨by decide, fun h => Bool.false_ne_true ((run_blank _).2.mp h).2⟩

-- A right edge skips a quantified left subtree; the right binder runs under negation.
private example :
    matrixATM.Accepts (encQBF (.and (.ex 4 (.var 4)) (.not (.all 4 (.var 4))))) :=
  (run_blank _).2.mpr (by decide)

-- A binder on the left must not close a free occurrence on the right.
private example :
    let f : QBF ℕ := .or (.ex 4 (.var 4)) (.var 4)
    f.eval (fun _ => false) = true ∧ ¬matrixATM.Accepts (encQBF f) := by
  have ho : ¬(QBF.or (.ex 4 (.var 4)) (.var 4)).Closed := by decide
  exact ⟨rfl, fun h => ho ((run_blank _).2.mp h).1⟩

-- A long inner binder shadows the outer binder. The unbound right leaf is false by default,
-- so the positive truth run succeeds but the closure run still rejects.
private example (neg : Bool) (before suffix : List Bool) :
    let name := 2 ^ 64
    let f := QBF.all name (.and (.ex name (.var name)) (.not (.var 17)))
    let fuel := matrixFuel f before.length (encList encBinding [])
    MatrixResult (stagedMatrix (.truth neg) [] f before suffix) fuel (neg = false) ∧
      MatrixResult (stagedMatrix .closure [] f before suffix) fuel False := by
  dsimp only
  exact ⟨(run_stagedMatrix (.truth neg) [] _ before suffix).congr (by
    cases neg <;> simp only [matrixValue] <;> decide),
    (run_stagedMatrix .closure [] _ before suffix).congr
      ⟨fun h => (by simp : 17 ∉ ([] : List ℕ)) (h 17 (by decide)), False.elim⟩⟩

-- A genuine universal choice rejects in positive truth mode even though the formula is closed.
private example (neg : Bool) (before suffix : List Bool) :
    let f := QBF.ex 0 (.all 1 (.var 1))
    let fuel := matrixFuel f before.length (encList encBinding [])
    MatrixResult (stagedMatrix (.truth neg) [] f before suffix) fuel (neg = true) ∧
      MatrixResult (stagedMatrix .closure [] f before suffix) fuel True := by
  dsimp only
  exact ⟨(run_stagedMatrix (.truth neg) [] _ before suffix).congr (by
    cases neg <;> simp only [matrixValue] <;> decide),
    (run_stagedMatrix .closure [] _ before suffix).congr (by simp [matrixValue])⟩

-- A genuine right skip past a nontrivial left matrix, with unequal child values.
private example (neg : Bool) (before suffix : List Bool) :
    let f : QBF ℕ := .and (.or (.not .top) .top) .bot
    MatrixResult (stagedMatrix (.truth neg) [] f before suffix)
      (matrixFuel f before.length (encList encBinding [])) (neg = true) := by
  have h := run_stagedMatrix (.truth neg) [] (.and (.or (.not .top) .top) .bot) before suffix
  exact h.congr (by change (false != neg) = true ↔ neg = true; cases neg <;> decide)

-- The right variable is found with its latest (false) value; it is not absent.
private example (neg : Bool) (before suffix : List Bool) :
    let q := 2 ^ 64
    let records := [(q, true), (2, true), (q, false)]
    let f : QBF ℕ := .and (.or (.not .top) .top) (.var q)
    let fuel := matrixFuel f before.length (encList encBinding records)
    MatrixResult (stagedMatrix (.truth neg) records f before suffix) fuel (neg = true) ∧
      MatrixResult (stagedMatrix .closure records f before suffix) fuel True := by
  dsimp only
  constructor
  · apply (run_stagedMatrix (.truth neg) _ _ before suffix).congr
    change (false != neg) = true ↔ neg = true
    cases neg <;> decide
  · apply (run_stagedMatrix .closure _ _ before suffix).congr
    simp [matrixValue]

-- Closure visits both disjuncts: a true left child does not hide an absent name on the right.
private example (before suffix : List Bool) :
    let f : QBF ℕ := .or .top (.not (.var 3))
    let fuel := matrixFuel f before.length (encList encBinding [])
    MatrixResult (stagedMatrix (.truth false) [] f before suffix) fuel True ∧
      MatrixResult (stagedMatrix .closure [] f before suffix) fuel False := by
  dsimp only
  constructor
  · apply (run_stagedMatrix (.truth false) [] _ before suffix).congr
    simp [matrixValue]
  · apply (run_stagedMatrix .closure [] _ before suffix).congr
    simp [matrixValue]

end Cslib.Complexity.TQBF
