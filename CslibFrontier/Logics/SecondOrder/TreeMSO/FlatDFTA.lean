/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Automata.Tree.Basic
public import CslibFrontier.Computability.Automata.Tree.Map
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.Nat.Div
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Flat-Table Deterministic Bottom-Up Binary Finite Tree Automata

This module defines `Cslib.Logic.TreeMSO.EnumRankedAlphabet` (computable arity-partitioned symbol
enumeration for binary ranked alphabets with `maxRank ≤ 2`) and `Cslib.Logic.TreeMSO.FlatBinaryDFTA`
(flat-table complete bottom-up deterministic binary finite tree automata with dense row-major
transition tables `delta0`, `delta1`, `delta2 : List ℕ` and acceptance table `accept : List Bool`),
together with a bridge to `Cslib.Automata.Tree.TreeAutomaton` and 100% computable structural
combinators without `classical`, `EpsNFTA`, or `TreeHom` [ThatcherWright1968], [Thomas1997],
[ComonEtAl2008], [CourcelleEngelfriet2012, Section 6.3].

## Main definitions

* `Cslib.Logic.TreeMSO.EnumRankedAlphabet`: arity-partitioned symbol enumeration for binary
  (`maxRank ≤ 2`) ranked alphabets.
* `Cslib.Logic.TreeMSO.FlatBinaryDFTA`: flat-table bottom-up binary DFTA (`Valid`, `ValidFor`,
  `step0`, `step1`, `step2`, `isAccept`, `evalState`, `eval`, and `toTreeAutomaton`).
* `Cslib.Logic.TreeMSO.FlatBinaryDFTA.ofRules`: rule-based flat DFTA builder over an
  `EnumRankedAlphabet`.
* `Cslib.Logic.TreeMSO.FlatBinaryDFTA.constDFTA`,
  `Cslib.Logic.TreeMSO.FlatBinaryDFTA.forallLabelDFTA`,
  `Cslib.Logic.TreeMSO.FlatBinaryDFTA.existsUniqueLabelDFTA`,
  `Cslib.Logic.TreeMSO.FlatBinaryDFTA.existsChildDFTA`: computable 1-, 2-, 3-, and 4-state atomic
  flat DFTAs.
* `Cslib.Logic.TreeMSO.FlatBinaryDFTA.prod`,
  `Cslib.Logic.TreeMSO.FlatBinaryDFTA.projectPowerset`: computable product and direct 1-step
  rank-preserving projection plus bitmask powerset determinization combinators.

## Main results

* `Cslib.Logic.TreeMSO.FlatBinaryDFTA.val_eval_toTreeAutomaton`,
  `Cslib.Logic.TreeMSO.FlatBinaryDFTA.mem_language_toTreeAutomaton_iff`: exact bridge to
  `Cslib.Automata.Tree.TreeAutomaton.eval` and `Cslib.Automata.Tree.TreeAutomaton.language`.
* `Cslib.Logic.TreeMSO.FlatBinaryDFTA.validFor_ofRules`,
  `Cslib.Logic.TreeMSO.FlatBinaryDFTA.eval_ofRules`,
  `Cslib.Logic.TreeMSO.FlatBinaryDFTA.eval_constDFTA`,
  `Cslib.Logic.TreeMSO.FlatBinaryDFTA.eval_forallLabelDFTA_iff`,
  `Cslib.Logic.TreeMSO.FlatBinaryDFTA.eval_existsUniqueLabelDFTA_iff`,
  `Cslib.Logic.TreeMSO.FlatBinaryDFTA.eval_existsChildDFTA_iff`,
  `Cslib.Logic.TreeMSO.FlatBinaryDFTA.eval_prod`,
  `Cslib.Logic.TreeMSO.FlatBinaryDFTA.eval_projectPowerset_iff`: exact semantics and state-count
  equations for every combinator.

## References

* [H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez, C. Löding, S. Tison, M. Tommasi,
  *Tree Automata Techniques and Applications*][ComonEtAl2008]
* [B. Courcelle, J. Engelfriet, *Graph Structure and Monadic Second-Order Logic: A
  Language-Theoretic Approach*, Section 6.3][CourcelleEngelfriet2012]
* [J. W. Thatcher, J. B. Wright, *Generalized finite automata theory with an application to a
  decision problem of second-order logic*][ThatcherWright1968]
* [W. Thomas, *Languages, automata, and logic*][Thomas1997]
* Builds directly on in-repo modules by Edward Lockhart
  (`CslibFrontier/Computability/Automata/Tree/Basic.lean`), by Christian Reitwiessner and
  Samuel Schlesinger (`CslibFrontier/Computability/Automata/Tree/Map.lean`,
  `CslibFrontier/Computability/Automata/Tree/Position.lean`, and
  `CslibFrontier/Foundations/Data/Nat/Div.lean`), by Christian Reitwiessner, Samuel Schlesinger,
  and Anton Kovsharov (`CslibFrontier/Foundations/Data/List/Counting.lean`), and by Erik Demaine
  and Christian Reitwiessner (`CslibFrontier/Foundations/Data/List/RowMajor.lean`); in particular,
  `forallLabelDFTA`, `existsUniqueLabelDFTA`, and `existsChildDFTA` adapt the 2-, 3-, and 4-state
  atomic automaton constructions in `CslibFrontier/Computability/Automata/Tree/Map.lean` into
  computable flat-table form without `classical`.
-/

public section

namespace Cslib.Logic.TreeMSO

open Cslib.Automata.Tree

/-! ### List tabulation and bitmask helpers -/

section Helpers

private theorem fin_eq_zero_of_eq_one {n : ℕ} (h : n = 1) (i : Fin n) :
    i = ⟨0, h ▸ Nat.zero_lt_one⟩ :=
  Fin.ext (by
    dsimp
    have := i.isLt
    omega)

private theorem fin_eq_zero_or_one {n : ℕ} (h : n = 2) (i : Fin n) :
    i = ⟨0, h ▸ Nat.zero_lt_two⟩ ∨ i = ⟨1, h ▸ Nat.one_lt_two⟩ :=
  if h0 : i.val = 0 then Or.inl (Fin.ext h0)
  else Or.inr (Fin.ext (by
    dsimp
    have := i.isLt
    omega))

private theorem exists_fin_lt_one {n : ℕ} (hn : n = 1) (k : ℕ) (P : Fin n → Prop) :
    (∃ h : k < n, P ⟨k, h⟩) ↔ k = 0 ∧ P ⟨0, hn ▸ Nat.zero_lt_one⟩ :=
  ⟨fun ⟨hk, hP⟩ => ⟨by omega, by convert hP⟩, fun ⟨hk, hP⟩ => ⟨by omega, by convert hP⟩⟩

private theorem exists_fin_lt_two {n : ℕ} (hn : n = 2) (k : ℕ) (P : Fin n → Prop) :
    (∃ h : k < n, P ⟨k, h⟩) ↔
      (k = 0 ∧ P ⟨0, hn ▸ Nat.zero_lt_two⟩) ∨ (k = 1 ∧ P ⟨1, hn ▸ Nat.one_lt_two⟩) :=
  ⟨fun ⟨hk, hP⟩ =>
    if hk0 : k = 0 then
      Or.inl ⟨hk0, by
        convert hP
        omega⟩
    else
      Or.inr ⟨by omega, by
        convert hP
        omega⟩,
   fun h =>
    h.elim (fun ⟨hk, hP⟩ => ⟨by omega, by convert hP⟩)
      fun ⟨hk, hP⟩ => ⟨by omega, by convert hP⟩⟩

private theorem testBit_one_shiftLeft (r q : ℕ) : (1 <<< r).testBit q = decide (q = r) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  simp [eq_comm]

private theorem testBit_foldl_mask (qs : List ℕ) (q : ℕ) :
    (qs.foldl (fun acc r => acc ||| (1 <<< r)) 0).testBit q = true ↔ q ∈ qs := by
  suffices ∀ (l : List ℕ) (init : ℕ),
      (l.foldl (fun acc r => acc ||| (1 <<< r)) init).testBit q = true ↔
        init.testBit q = true ∨ q ∈ l by
    simpa using this qs 0
  intro l
  induction l with
  | nil => simp
  | cons r rest ih =>
    intro init
    simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true,
      testBit_one_shiftLeft, decide_eq_true_eq, List.mem_cons]
    tauto

private theorem foldl_mask_lt {qs : List ℕ} {N : ℕ} (hqs : ∀ q ∈ qs, q < N) :
    qs.foldl (fun acc r => acc ||| (1 <<< r)) 0 < 2 ^ N := by
  suffices ∀ (l : List ℕ) (init : ℕ), init < 2 ^ N → (∀ q ∈ l, q < N) →
      l.foldl (fun acc r => acc ||| (1 <<< r)) init < 2 ^ N from
    this qs 0 (Nat.pow_pos Nat.two_pos) hqs
  intro l
  induction l with
  | nil =>
    intro _ hi _
    exact hi
  | cons r rest ih =>
    intro init hi hl
    refine ih _ (Nat.or_lt_two_pow hi ?_) (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.pow_lt_pow_right Nat.one_lt_two (hl r List.mem_cons_self)

end Helpers

/-! ### Enumerated binary ranked alphabets -/

/-- Computable arity-partitioned symbol enumeration for a binary (`maxRank ≤ 2`) ranked alphabet,
providing flat-table indices for `FlatBinaryDFTA`. -/
class EnumRankedAlphabet (A : RankedAlphabet.{0}) where
  /-- Every symbol has arity at most `2`. -/
  rank_le_two : ∀ f : A.Symbol, A.rank f ≤ 2
  /-- Rank-`0` symbols. -/
  syms0 : List A.Symbol
  /-- Rank-`1` symbols. -/
  syms1 : List A.Symbol
  /-- Rank-`2` symbols. -/
  syms2 : List A.Symbol
  /-- Flat index within the symbol's arity bucket. -/
  symIdx : A.Symbol → ℕ
  /-- Rank-`0` lookup round-trip. -/
  getElem?_syms0 : ∀ f : A.Symbol, A.rank f = 0 → syms0[symIdx f]? = some f
  /-- Rank-`1` lookup round-trip. -/
  getElem?_syms1 : ∀ f : A.Symbol, A.rank f = 1 → syms1[symIdx f]? = some f
  /-- Rank-`2` lookup round-trip. -/
  getElem?_syms2 : ∀ f : A.Symbol, A.rank f = 2 → syms2[symIdx f]? = some f

/-! ### Flat-table binary DFTA representation and `TreeAutomaton` bridge -/

/-- Flat-table complete bottom-up deterministic binary finite tree automaton with states
`0, ..., numStates - 1` and dense row-major tables `delta0`, `delta1` (indexed by
`sym * numStates + q₀`), and `delta2` (indexed by `(sym * numStates + q₀) * numStates + q₁`). -/
structure FlatBinaryDFTA where
  /-- Number of states (`Q ≥ 1`). -/
  numStates : ℕ
  /-- Number of rank-`0` symbols. -/
  numSym0 : ℕ
  /-- Number of rank-`1` symbols. -/
  numSym1 : ℕ
  /-- Number of rank-`2` symbols. -/
  numSym2 : ℕ
  /-- Rank-`0` transition table (`length = numSym0`). -/
  delta0 : List ℕ
  /-- Rank-`1` transition table (`length = numSym1 * numStates`). -/
  delta1 : List ℕ
  /-- Rank-`2` transition table (`length = numSym2 * numStates * numStates`). -/
  delta2 : List ℕ
  /-- Accepting state flags (`length = numStates`). -/
  accept : List Bool
  deriving DecidableEq, Repr

namespace FlatBinaryDFTA

/-- Well-formedness: positive state count, exact table lengths, and entries `< numStates`. -/
@[expose] def Valid (M : FlatBinaryDFTA) : Prop :=
  0 < M.numStates ∧ M.delta0.length = M.numSym0 ∧ M.delta1.length = M.numSym1 * M.numStates ∧
  M.delta2.length = M.numSym2 * M.numStates * M.numStates ∧ M.accept.length = M.numStates ∧
  (∀ q ∈ M.delta0, q < M.numStates) ∧ (∀ q ∈ M.delta1, q < M.numStates) ∧
  (∀ q ∈ M.delta2, q < M.numStates)

/-- Well-formedness matched to an `EnumRankedAlphabet A`. -/
@[expose] def ValidFor (A : RankedAlphabet.{0}) [EnumRankedAlphabet A] (M : FlatBinaryDFTA) :
    Prop :=
  M.Valid ∧ M.numSym0 = (EnumRankedAlphabet.syms0 (A := A)).length ∧
  M.numSym1 = (EnumRankedAlphabet.syms1 (A := A)).length ∧
  M.numSym2 = (EnumRankedAlphabet.syms2 (A := A)).length

/-- Rank-`0` transition lookup. -/
@[expose] def step0 (M : FlatBinaryDFTA) (sym : ℕ) : ℕ := M.delta0.getD sym 0

/-- Rank-`1` transition lookup at `(sym, q₀)`. -/
@[expose] def step1 (M : FlatBinaryDFTA) (sym q₀ : ℕ) : ℕ :=
  M.delta1.getD (sym * M.numStates + q₀) 0

/-- Rank-`2` transition lookup at `(sym, q₀, q₁)`. -/
@[expose] def step2 (M : FlatBinaryDFTA) (sym q₀ q₁ : ℕ) : ℕ :=
  M.delta2.getD ((sym * M.numStates + q₀) * M.numStates + q₁) 0

/-- Acceptance flag lookup for state `q`. -/
@[expose] def isAccept (M : FlatBinaryDFTA) (q : ℕ) : Bool := M.accept.getD q false

private theorem getD_lt_of_forall_lt {l : List ℕ} {Q : ℕ} (hQ : 0 < Q)
    (hl : ∀ q ∈ l, q < Q) (i : ℕ) : l.getD i 0 < Q := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact hl _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
    exact hQ

/-- Rank-`0` transitions stay strictly below `M.numStates`. -/
theorem step0_lt {M : FlatBinaryDFTA} (hM : M.Valid) (sym : ℕ) : M.step0 sym < M.numStates :=
  getD_lt_of_forall_lt hM.1 hM.2.2.2.2.2.1 sym

/-- Rank-`1` transitions stay strictly below `M.numStates`. -/
theorem step1_lt {M : FlatBinaryDFTA} (hM : M.Valid) (sym q₀ : ℕ) :
    M.step1 sym q₀ < M.numStates :=
  getD_lt_of_forall_lt hM.1 hM.2.2.2.2.2.2.1 _

/-- Rank-`2` transitions stay strictly below `M.numStates`. -/
theorem step2_lt {M : FlatBinaryDFTA} (hM : M.Valid) (sym q₀ q₁ : ℕ) :
    M.step2 sym q₀ q₁ < M.numStates :=
  getD_lt_of_forall_lt hM.1 hM.2.2.2.2.2.2.2 _

/-- Bottom-up state evaluation of a `FlatBinaryDFTA` on a ranked tree `t : RTree A`. -/
@[expose] def evalState {A : RankedAlphabet.{0}} [EnumRankedAlphabet A]
    (M : FlatBinaryDFTA) : RTree A → ℕ
  | .node f children =>
    let sym := EnumRankedAlphabet.symIdx f
    match h : A.rank f with
    | 0 => M.step0 sym
    | 1 => M.step1 sym (M.evalState (children ⟨0, by omega⟩))
    | 2 => M.step2 sym (M.evalState (children ⟨0, by omega⟩)) (M.evalState (children ⟨1, by omega⟩))
    | _ + 3 => 0

/-- Boolean acceptance evaluation of a `FlatBinaryDFTA` on a ranked tree `t : RTree A`. -/
@[expose] def eval {A : RankedAlphabet.{0}} [EnumRankedAlphabet A]
    (M : FlatBinaryDFTA) (t : RTree A) : Bool := M.isAccept (M.evalState t)

/-- Bottom-up state evaluation on a rank-`0` node reduces to `step0`. -/
theorem evalState_node_zero {A : RankedAlphabet.{0}} [EnumRankedAlphabet A]
    (M : FlatBinaryDFTA) {f : A.Symbol} (ch : Fin (A.rank f) → RTree A) (hr : A.rank f = 0) :
    M.evalState (.node f ch) = M.step0 (EnumRankedAlphabet.symIdx f) := by
  rw [evalState]
  split <;> first | omega | rfl

/-- Bottom-up state evaluation on a rank-`1` node reduces to `step1`. -/
theorem evalState_node_one {A : RankedAlphabet.{0}} [EnumRankedAlphabet A]
    (M : FlatBinaryDFTA) {f : A.Symbol} (ch : Fin (A.rank f) → RTree A) (hr : A.rank f = 1) :
    M.evalState (.node f ch) =
      M.step1 (EnumRankedAlphabet.symIdx f) (M.evalState (ch ⟨0, by omega⟩)) := by
  rw [evalState]
  split <;> first | omega | rfl

/-- Bottom-up state evaluation on a rank-`2` node reduces to `step2`. -/
theorem evalState_node_two {A : RankedAlphabet.{0}} [EnumRankedAlphabet A]
    (M : FlatBinaryDFTA) {f : A.Symbol} (ch : Fin (A.rank f) → RTree A) (hr : A.rank f = 2) :
    M.evalState (.node f ch) = M.step2 (EnumRankedAlphabet.symIdx f)
      (M.evalState (ch ⟨0, by omega⟩)) (M.evalState (ch ⟨1, by omega⟩)) := by
  rw [evalState]
  split <;> first | omega | rfl

/-- Every evaluated state of a valid `FlatBinaryDFTA` lies strictly below `M.numStates`. -/
theorem evalState_lt {A : RankedAlphabet.{0}} [EnumRankedAlphabet A]
    {M : FlatBinaryDFTA} (hM : M.Valid) (t : RTree A) : M.evalState t < M.numStates := by
  cases t with
  | node f ch =>
    rw [evalState]
    split
    · exact M.step0_lt hM _
    · exact M.step1_lt hM _ _
    · exact M.step2_lt hM _ _ _
    · exact hM.1

/-- Convert a valid `FlatBinaryDFTA` into a `Cslib.Automata.Tree.TreeAutomaton A`. -/
@[expose] def toTreeAutomaton {A : RankedAlphabet.{0}} [EnumRankedAlphabet A]
    (M : FlatBinaryDFTA) (hM : M.Valid) : TreeAutomaton A where
  State := Fin M.numStates
  delta f qs :=
    let sym := EnumRankedAlphabet.symIdx f
    match h : A.rank f with
    | 0 => ⟨M.step0 sym, M.step0_lt hM sym⟩
    | 1 => ⟨M.step1 sym (qs ⟨0, by omega⟩).val, M.step1_lt hM sym _⟩
    | 2 => ⟨M.step2 sym (qs ⟨0, by omega⟩).val (qs ⟨1, by omega⟩).val, M.step2_lt hM sym _ _⟩
    | _ + 3 => ⟨0, hM.1⟩
  accept := Finset.univ.filter fun q => M.isAccept q.val = true

/-- State-value agreement between `toTreeAutomaton` and `FlatBinaryDFTA.evalState`. -/
@[simp, scoped grind =] theorem val_eval_toTreeAutomaton {A : RankedAlphabet.{0}}
    [EnumRankedAlphabet A] (M : FlatBinaryDFTA) (hM : M.Valid) (t : RTree A) :
    ((M.toTreeAutomaton hM).eval t).val = M.evalState t := by
  induction t with
  | node f children ih =>
    have hcases : A.rank f = 0 ∨ A.rank f = 1 ∨ A.rank f = 2 := by
      have := EnumRankedAlphabet.rank_le_two f
      omega
    rw [TreeAutomaton.eval_node]
    generalize hq : (fun i => (M.toTreeAutomaton hM).eval (children i)) = qs
    rcases hcases with hr | hr | hr
    · rw [M.evalState_node_zero children hr]
      dsimp only [toTreeAutomaton]
      split
      · rfl
      · omega
      · omega
      · omega
    · rw [M.evalState_node_one children hr]
      dsimp only [toTreeAutomaton]
      split
      · omega
      · subst hq
        dsimp only
        rw [ih]
      · omega
      · omega
    · rw [M.evalState_node_two children hr]
      dsimp only [toTreeAutomaton]
      split
      · omega
      · omega
      · subst hq
        dsimp only
        rw [ih, ih]
      · omega

/-- Language agreement between `toTreeAutomaton` and `FlatBinaryDFTA.eval`. -/
@[scoped grind =] theorem mem_language_toTreeAutomaton_iff {A : RankedAlphabet.{0}}
    [EnumRankedAlphabet A] (M : FlatBinaryDFTA) (hM : M.Valid) (t : RTree A) :
    t ∈ (M.toTreeAutomaton hM).language ↔ M.eval t = true := by
  rw [TreeAutomaton.mem_language_iff]
  change (M.toTreeAutomaton hM).eval t ∈ Finset.univ.filter (fun q => M.isAccept q.val = true) ↔ _
  simp [eval]

/-! ### Rule-based flat DFTA builder, atomic DFTAs, products, and powerset projection -/

section Combinators

variable {A : RankedAlphabet.{0}} [EnumRankedAlphabet A]

/-- Construct a `FlatBinaryDFTA` over `A` from transition rules `d0`, `d1`, `d2` and `acc`. -/
@[expose] def ofRules (A : RankedAlphabet.{0}) [EnumRankedAlphabet A] (Q : ℕ)
    (d0 : A.Symbol → ℕ) (d1 : A.Symbol → ℕ → ℕ) (d2 : A.Symbol → ℕ → ℕ → ℕ)
    (acc : ℕ → Bool) : FlatBinaryDFTA where
  numStates := Q
  numSym0 := (EnumRankedAlphabet.syms0 (A := A)).length
  numSym1 := (EnumRankedAlphabet.syms1 (A := A)).length
  numSym2 := (EnumRankedAlphabet.syms2 (A := A)).length
  delta0 := (EnumRankedAlphabet.syms0 (A := A)).map d0
  delta1 := (EnumRankedAlphabet.syms1 (A := A)).flatMap fun s =>
    (List.range Q).map fun q => d1 s q
  delta2 := (EnumRankedAlphabet.syms2 (A := A)).flatMap fun s =>
    (List.range Q).flatMap fun q₀ => (List.range Q).map fun q₁ => d2 s q₀ q₁
  accept := (List.range Q).map acc

/-- State count of `ofRules`. -/
@[simp, scoped grind =] theorem numStates_ofRules (Q : ℕ)
    (d0 : A.Symbol → ℕ) (d1 : A.Symbol → ℕ → ℕ) (d2 : A.Symbol → ℕ → ℕ → ℕ)
    (acc : ℕ → Bool) : (ofRules A Q d0 d1 d2 acc).numStates = Q := rfl

/-- Well-formedness of `ofRules` when every transition output lies strictly below `Q`. -/
theorem validFor_ofRules {Q : ℕ} (hQ : 0 < Q)
    {d0 : A.Symbol → ℕ} {d1 : A.Symbol → ℕ → ℕ} {d2 : A.Symbol → ℕ → ℕ → ℕ} (acc : ℕ → Bool)
    (h0 : ∀ f ∈ EnumRankedAlphabet.syms0 (A := A), d0 f < Q)
    (h1 : ∀ f ∈ EnumRankedAlphabet.syms1 (A := A), ∀ q₀ < Q, d1 f q₀ < Q)
    (h2 : ∀ f ∈ EnumRankedAlphabet.syms2 (A := A), ∀ q₀ < Q, ∀ q₁ < Q, d2 f q₀ q₁ < Q) :
    (ofRules A Q d0 d1 d2 acc).ValidFor A := by
  have hl1 : ((EnumRankedAlphabet.syms1 (A := A)).flatMap fun s =>
      (List.range Q).map fun q => d1 s q).length =
      (EnumRankedAlphabet.syms1 (A := A)).length * Q :=
    List.length_flatMap_of_forall_length_eq (k := Q) (fun _ _ => by simp)
  have hl2 : ((EnumRankedAlphabet.syms2 (A := A)).flatMap fun s =>
      (List.range Q).flatMap fun q₀ => (List.range Q).map fun q₁ => d2 s q₀ q₁).length =
      (EnumRankedAlphabet.syms2 (A := A)).length * Q * Q := by
    rw [List.length_flatMap_of_forall_length_eq (k := Q * Q) fun _ _ => by
      rw [List.length_flatMap_of_forall_length_eq (k := Q) (fun _ _ => by simp), List.length_range],
      Nat.mul_assoc]
  refine ⟨⟨hQ, by simp [ofRules], hl1, hl2, by simp [ofRules], ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
  · intro q hq
    simp only [ofRules, List.mem_map] at hq
    obtain ⟨f, hf, rfl⟩ := hq
    exact h0 f hf
  · intro q hq
    simp only [ofRules, List.mem_flatMap, List.mem_map, List.mem_range] at hq
    obtain ⟨f, hf, q₀, hq₀, rfl⟩ := hq
    exact h1 f hf q₀ hq₀
  · intro q hq
    simp only [ofRules, List.mem_flatMap, List.mem_map, List.mem_range] at hq
    obtain ⟨f, hf, q₀, hq₀, q₁, hq₁, rfl⟩ := hq
    exact h2 f hf q₀ hq₀ q₁ hq₁

/-- Rank-`0` transition lookup of `ofRules` recovers `d0`. -/
@[simp, scoped grind =] theorem step0_ofRules {Q : ℕ} {d0 : A.Symbol → ℕ} {d1 : A.Symbol → ℕ → ℕ}
    {d2 : A.Symbol → ℕ → ℕ → ℕ} {acc : ℕ → Bool} {f : A.Symbol} (hr : A.rank f = 0) :
    (ofRules A Q d0 d1 d2 acc).step0 (EnumRankedAlphabet.symIdx f) = d0 f := by
  rw [step0, ofRules, List.getD_eq_getElem?_getD, List.getElem?_map,
    EnumRankedAlphabet.getElem?_syms0 f hr]
  rfl

/-- Rank-`1` transition lookup of `ofRules` recovers `d1`. -/
@[simp, scoped grind =] theorem step1_ofRules {Q : ℕ} {d0 : A.Symbol → ℕ} {d1 : A.Symbol → ℕ → ℕ}
    {d2 : A.Symbol → ℕ → ℕ → ℕ} {acc : ℕ → Bool} {f : A.Symbol} (hr : A.rank f = 1)
    {q₀ : ℕ} (hq₀ : q₀ < Q) :
    (ofRules A Q d0 d1 d2 acc).step1 (EnumRankedAlphabet.symIdx f) q₀ = d1 f q₀ := by
  obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp (EnumRankedAlphabet.getElem?_syms1 f hr)
  rw [step1, ofRules, List.getD_eq_getElem?_getD,
    List.getElem?_flatMap_mul_add _ _ Q (fun _ _ => by simp) hi hq₀, hget]
  simp [hq₀]

/-- Rank-`2` transition lookup of `ofRules` recovers `d2`. -/
@[simp, scoped grind =] theorem step2_ofRules {Q : ℕ} {d0 : A.Symbol → ℕ} {d1 : A.Symbol → ℕ → ℕ}
    {d2 : A.Symbol → ℕ → ℕ → ℕ} {acc : ℕ → Bool} {f : A.Symbol} (hr : A.rank f = 2)
    {q₀ q₁ : ℕ} (hq₀ : q₀ < Q) (hq₁ : q₁ < Q) :
    (ofRules A Q d0 d1 d2 acc).step2 (EnumRankedAlphabet.symIdx f) q₀ q₁ = d2 f q₀ q₁ := by
  obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp (EnumRankedAlphabet.getElem?_syms2 f hr)
  rw [step2, ofRules, List.getD_eq_getElem?_getD,
    show (EnumRankedAlphabet.symIdx f * Q + q₀) * Q + q₁ =
      EnumRankedAlphabet.symIdx f * (Q * Q) + (q₀ * Q + q₁) by ring,
    List.getElem?_flatMap_mul_add _ _ (Q * Q)
      (fun _ _ => by
        rw [List.length_flatMap_of_forall_length_eq (k := Q) (fun _ _ => by simp),
          List.length_range])
      hi (List.mul_add_lt_sq hq₀ hq₁),
    List.getElem?_flatMap_mul_add (List.range Q) _ Q (fun _ _ => by simp)
      (by simpa using hq₀) hq₁, hget]
  simp [hq₁]

/-- Acceptance of a valid `ofRules` automaton equals `acc` applied to its evaluated state. -/
theorem eval_ofRules {Q : ℕ} {d0 : A.Symbol → ℕ} {d1 : A.Symbol → ℕ → ℕ}
    {d2 : A.Symbol → ℕ → ℕ → ℕ} {acc : ℕ → Bool} (hV : (ofRules A Q d0 d1 d2 acc).Valid)
    (t : RTree A) :
    (ofRules A Q d0 d1 d2 acc).eval t = acc ((ofRules A Q d0 d1 d2 acc).evalState t) := by
  have hlt : (ofRules A Q d0 d1 d2 acc).evalState t < Q := evalState_lt hV t
  generalize hq : (ofRules A Q d0 d1 d2 acc).evalState t = q at hlt
  rw [eval, hq, isAccept, ofRules, List.getD_eq_getElem?_getD]
  simp [hlt]

private theorem evalState_ofRules_ind {Q : ℕ} {d0 : A.Symbol → ℕ} {d1 : A.Symbol → ℕ → ℕ}
    {d2 : A.Symbol → ℕ → ℕ → ℕ} {acc : ℕ → Bool} (hV : (ofRules A Q d0 d1 d2 acc).Valid)
    (P : RTree A → ℕ → Prop) (h0 : ∀ f ch, A.rank f = 0 → P (.node f ch) (d0 f))
    (h1 : ∀ f ch (_ : A.rank f = 1) q₀, q₀ < Q →
      P (ch ⟨0, by omega⟩) q₀ → P (.node f ch) (d1 f q₀))
    (h2 : ∀ f ch (_ : A.rank f = 2) q₀ q₁, q₀ < Q → q₁ < Q →
      P (ch ⟨0, by omega⟩) q₀ → P (ch ⟨1, by omega⟩) q₁ → P (.node f ch) (d2 f q₀ q₁))
    (t : RTree A) : P t ((ofRules A Q d0 d1 d2 acc).evalState t) := by
  induction t with
  | node f ch ih =>
    have hcases : A.rank f = 0 ∨ A.rank f = 1 ∨ A.rank f = 2 := by
      have := EnumRankedAlphabet.rank_le_two f
      omega
    rcases hcases with hr | hr | hr
    · rw [evalState_node_zero _ ch hr, step0_ofRules hr]
      exact h0 f ch hr
    · have hq₀ : (ofRules A Q d0 d1 d2 acc).evalState (ch ⟨0, by omega⟩) < Q := evalState_lt hV _
      rw [evalState_node_one _ ch hr, step1_ofRules hr hq₀]
      exact h1 f ch hr _ hq₀ (ih ⟨0, by omega⟩)
    · have hq₀ : (ofRules A Q d0 d1 d2 acc).evalState (ch ⟨0, by omega⟩) < Q := evalState_lt hV _
      have hq₁ : (ofRules A Q d0 d1 d2 acc).evalState (ch ⟨1, by omega⟩) < Q := evalState_lt hV _
      rw [evalState_node_two _ ch hr, step2_ofRules hr hq₀ hq₁]
      exact h2 f ch hr _ _ hq₀ hq₁ (ih ⟨0, by omega⟩) (ih ⟨1, by omega⟩)

/-- Constant 1-state `FlatBinaryDFTA`. -/
@[expose] def constDFTA (A : RankedAlphabet.{0}) [EnumRankedAlphabet A] (acc : Bool) :
    FlatBinaryDFTA :=
  ofRules A 1 (fun _ => 0) (fun _ _ => 0) (fun _ _ _ => 0) (fun _ => acc)

/-- State count of `constDFTA`. -/
@[simp, scoped grind =] theorem numStates_constDFTA (A : RankedAlphabet.{0}) [EnumRankedAlphabet A]
    (acc : Bool) : (constDFTA A acc).numStates = 1 := rfl

/-- Well-formedness of `constDFTA`. -/
theorem validFor_constDFTA (A : RankedAlphabet.{0}) [EnumRankedAlphabet A] (acc : Bool) :
    (constDFTA A acc).ValidFor A :=
  validFor_ofRules Nat.zero_lt_one _ (fun _ _ => Nat.zero_lt_one)
    (fun _ _ _ _ => Nat.zero_lt_one) (fun _ _ _ _ _ _ => Nat.zero_lt_one)

/-- Evaluation of `constDFTA` always returns `acc`. -/
@[simp, scoped grind =] theorem eval_constDFTA (A : RankedAlphabet.{0}) [EnumRankedAlphabet A]
    (acc : Bool) (t : RTree A) : (constDFTA A acc).eval t = acc :=
  eval_ofRules (validFor_constDFTA A acc).1 t

/-- Computable 2-state DFTA recognizing `{t | ∀ x : t.Pos, p (t.label x) = true}`. -/
@[expose] def forallLabelDFTA (A : RankedAlphabet.{0}) [EnumRankedAlphabet A]
    (p : A.Symbol → Bool) : FlatBinaryDFTA :=
  ofRules A 2 (fun f => if p f then 1 else 0) (fun f q₀ => if p f && (q₀ == 1) then 1 else 0)
    (fun f q₀ q₁ => if p f && (q₀ == 1) && (q₁ == 1) then 1 else 0) (fun q => q == 1)

/-- State count of `forallLabelDFTA`. -/
@[simp, scoped grind =] theorem numStates_forallLabelDFTA (A : RankedAlphabet.{0})
    [EnumRankedAlphabet A] (p : A.Symbol → Bool) : (forallLabelDFTA A p).numStates = 2 := rfl

/-- Well-formedness of `forallLabelDFTA`. -/
theorem validFor_forallLabelDFTA (A : RankedAlphabet.{0}) [EnumRankedAlphabet A]
    (p : A.Symbol → Bool) : (forallLabelDFTA A p).ValidFor A :=
  validFor_ofRules (by omega) _ (fun _ _ => by split_ifs <;> omega)
    (fun _ _ _ _ => by split_ifs <;> omega) (fun _ _ _ _ _ _ => by split_ifs <;> omega)

omit [EnumRankedAlphabet A] in
private theorem forall_pos_node_iff {f : A.Symbol} {ch : Fin (A.rank f) → RTree A}
    {p : A.Symbol → Bool} :
    (∀ x : (RTree.node f ch).Pos, p ((RTree.node f ch).label x) = true) ↔
      p f = true ∧ ∀ i : Fin (A.rank f), ∀ y : (ch i).Pos, p ((ch i).label y) = true :=
  ⟨fun h => ⟨h (RTree.rootPos _), fun i y => by simpa using h (RTree.childShift i y)⟩,
   fun ⟨hf, hc⟩ x => (RTree.pos_cases_node x).elim (fun hx => hx ▸ hf)
     fun ⟨i, y, hxy⟩ => hxy ▸ by simpa using hc i y⟩

/-- Exact language characterization of `forallLabelDFTA`. -/
theorem eval_forallLabelDFTA_iff (p : A.Symbol → Bool) (t : RTree A) :
    (forallLabelDFTA A p).eval t = true ↔ ∀ x : t.Pos, p (t.label x) = true := by
  have hV : (forallLabelDFTA A p).Valid := (validFor_forallLabelDFTA A p).1
  have hbool : ∀ b : Bool, (if b then 1 else 0) = 1 ↔ b = true := by
    intro b
    cases b <;> simp
  have hst := evalState_ofRules_ind hV (fun t q => q = 1 ↔ ∀ x : t.Pos, p (t.label x) = true)
    (fun f ch hr => by
      rw [hbool, forall_pos_node_iff]
      exact ⟨fun h => ⟨h, fun i => absurd i.isLt (by omega)⟩, fun h => h.1⟩)
    (fun f ch hr q₀ _ ih₀ => by
      rw [hbool, Bool.and_eq_true, beq_iff_eq, ih₀, forall_pos_node_iff]
      exact ⟨fun ⟨hf, hc⟩ => ⟨hf, fun i => by
          rcases fin_eq_zero_of_eq_one hr i with rfl
          exact hc⟩,
        fun ⟨hf, hc⟩ => ⟨hf, hc ⟨0, by omega⟩⟩⟩)
    (fun f ch hr q₀ q₁ _ _ ih₀ ih₁ => by
      rw [hbool, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, ih₀, ih₁,
        forall_pos_node_iff]
      exact ⟨fun ⟨⟨hf, hc0⟩, hc1⟩ => ⟨hf, fun i => by
          rcases fin_eq_zero_or_one hr i with rfl | rfl <;> assumption⟩,
        fun ⟨hf, hc⟩ => ⟨⟨hf, hc ⟨0, by omega⟩⟩, hc ⟨1, by omega⟩⟩⟩) t
  rw [forallLabelDFTA, eval_ofRules hV t, beq_iff_eq]
  exact hst

/-- Computable 3-state DFTA recognizing `{t | ∃! x : t.Pos, p (t.label x) = true}`. -/
@[expose] def existsUniqueLabelDFTA (A : RankedAlphabet.{0}) [EnumRankedAlphabet A]
    (p : A.Symbol → Bool) : FlatBinaryDFTA :=
  ofRules A 3 (fun f => if p f then 1 else 0) (fun f q₀ => min 2 ((if p f then 1 else 0) + q₀))
    (fun f q₀ q₁ => min 2 ((if p f then 1 else 0) + q₀ + q₁)) (fun q => q == 1)

/-- State count of `existsUniqueLabelDFTA`. -/
@[simp, scoped grind =] theorem numStates_existsUniqueLabelDFTA (A : RankedAlphabet.{0})
    [EnumRankedAlphabet A] (p : A.Symbol → Bool) :
    (existsUniqueLabelDFTA A p).numStates = 3 := rfl

/-- Well-formedness of `existsUniqueLabelDFTA`. -/
theorem validFor_existsUniqueLabelDFTA (A : RankedAlphabet.{0}) [EnumRankedAlphabet A]
    (p : A.Symbol → Bool) : (existsUniqueLabelDFTA A p).ValidFor A :=
  validFor_ofRules (by omega) _ (fun _ _ => by split_ifs <;> omega)
    (fun _ _ _ _ => by omega) (fun _ _ _ _ _ _ => by omega)

/-- Exact language characterization of `existsUniqueLabelDFTA`. -/
theorem eval_existsUniqueLabelDFTA_iff (p : A.Symbol → Bool) (t : RTree A) :
    (existsUniqueLabelDFTA A p).eval t = true ↔ ∃! x : t.Pos, p (t.label x) = true := by
  have hV : (existsUniqueLabelDFTA A p).Valid := (validFor_existsUniqueLabelDFTA A p).1
  have hst := evalState_ofRules_ind hV (fun t q => q = min 2 (t.countSym p))
    (fun f ch hr => by
      rw [RTree.countSym_node, Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega), Nat.add_zero]
      split_ifs <;> omega)
    (fun f ch hr q₀ _ ih₀ => by
      rw [RTree.countSym_node, ih₀, Finset.sum_eq_single ⟨0, by omega⟩
        (fun j _ hj => absurd (fin_eq_zero_of_eq_one hr j) hj)
        (fun h => absurd (Finset.mem_univ _) h)]
      split_ifs <;> omega)
    (fun f ch hr q₀ q₁ _ _ ih₀ ih₁ => by
      have huniv : (Finset.univ : Finset (Fin (A.rank f))) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        exact fin_eq_zero_or_one hr i
      have hne : (⟨0, by omega⟩ : Fin (A.rank f)) ≠ ⟨1, by omega⟩ := by
        intro h
        have := congrArg Fin.val h
        simp at this
      rw [RTree.countSym_node, ih₀, ih₁, huniv, Finset.sum_pair hne]
      split_ifs <;> omega) t
  rw [existsUniqueLabelDFTA, eval_ofRules hV t, beq_iff_eq, hst, ← RTree.countSym_eq_one_iff]
  omega

/-- Computable 4-state DFTA recognizing
`{t | ∃ x y : t.Pos, y.val = x.val ++ [k] ∧ p (t.label x) = true ∧ q (t.label y) = true}`. -/
@[expose] def existsChildDFTA (A : RankedAlphabet.{0}) [EnumRankedAlphabet A] (k : ℕ)
    (p q : A.Symbol → Bool) : FlatBinaryDFTA :=
  let enc (qr fd : Bool) : ℕ := (if fd then 2 else 0) + (if qr then 1 else 0)
  ofRules A 4 (fun f => enc (q f) false)
    (fun f s₀ => enc (q f) (decide (2 ≤ s₀) || (p f && (k == 0) && (s₀ % 2 == 1))))
    (fun f s₀ s₁ => enc (q f) (decide (2 ≤ s₀) || decide (2 ≤ s₁) ||
      (p f && (((k == 0) && (s₀ % 2 == 1)) || ((k == 1) && (s₁ % 2 == 1))))))
    (fun s => decide (2 ≤ s))

/-- State count of `existsChildDFTA`. -/
@[simp, scoped grind =] theorem numStates_existsChildDFTA (A : RankedAlphabet.{0})
    [EnumRankedAlphabet A] (k : ℕ) (p q : A.Symbol → Bool) :
    (existsChildDFTA A k p q).numStates = 4 := rfl

/-- Well-formedness of `existsChildDFTA`. -/
theorem validFor_existsChildDFTA (A : RankedAlphabet.{0}) [EnumRankedAlphabet A] (k : ℕ)
    (p q : A.Symbol → Bool) : (existsChildDFTA A k p q).ValidFor A :=
  validFor_ofRules (by omega) _
    (fun _ _ => by
      dsimp
      split_ifs <;> omega)
    (fun _ _ _ _ => by
      dsimp
      split_ifs <;> omega)
    (fun _ _ _ _ _ _ => by
      dsimp
      split_ifs <;> omega)

private theorem childState_props (qr fd : Bool) :
    (((if fd then 2 else 0) + (if qr then 1 else 0)) % 2 == 1) = qr ∧
      decide (2 ≤ (if fd then 2 else 0) + (if qr then 1 else 0)) = fd := by
  cases qr <;> cases fd <;> decide

omit [EnumRankedAlphabet A] in
private theorem exists_child_node_iff {f : A.Symbol} {ch : Fin (A.rank f) → RTree A}
    {k : ℕ} {p q : A.Symbol → Bool} :
    (∃ x y : (RTree.node f ch).Pos, y.val = x.val ++ [k] ∧
        p ((RTree.node f ch).label x) = true ∧ q ((RTree.node f ch).label y) = true) ↔
      (∃ i : Fin (A.rank f), ∃ x y : (ch i).Pos, y.val = x.val ++ [k] ∧
          p ((ch i).label x) = true ∧ q ((ch i).label y) = true) ∨
        (p f = true ∧ ∃ h : k < A.rank f, q (ch ⟨k, h⟩).rootSym = true) := by
  refine ⟨fun ⟨x, y, hxy, hx, hy⟩ => ?_, fun h => h.elim
    (fun ⟨i, x, y, hxy, hx, hy⟩ => ⟨RTree.childShift i x, RTree.childShift i y, by simp [hxy],
      by simpa, by simpa⟩)
    (fun ⟨hf, hk, hq⟩ => ⟨RTree.rootPos _, RTree.childShift ⟨k, hk⟩ (RTree.rootPos _), rfl, hf,
      by simpa⟩)⟩
  rcases RTree.pos_cases_node y with rfl | ⟨j, y', rfl⟩
  · simp at hxy
  · rcases RTree.pos_cases_node x with rfl | ⟨i, x', rfl⟩
    · obtain ⟨rfl, hy'⟩ : j.val = k ∧ y'.val = [] := by simpa using hxy
      exact Or.inr ⟨hx, j.isLt, by simpa [show y' = RTree.rootPos _ from Subtype.ext hy'] using hy⟩
    · obtain ⟨hji, hxy'⟩ : j.val = i.val ∧ y'.val = x'.val ++ [k] := by simpa using hxy
      cases Fin.ext hji
      exact Or.inl ⟨j, x', y', hxy', by simpa using hx, by simpa using hy⟩

/-- Exact language characterization of `existsChildDFTA`. -/
theorem eval_existsChildDFTA_iff (k : ℕ) (p q : A.Symbol → Bool) (t : RTree A) :
    (existsChildDFTA A k p q).eval t = true ↔
      ∃ x y : t.Pos, y.val = x.val ++ [k] ∧ p (t.label x) = true ∧ q (t.label y) = true := by
  have hV : (existsChildDFTA A k p q).Valid := (validFor_existsChildDFTA A k p q).1
  have hspec := evalState_ofRules_ind hV
    (fun t s => (s % 2 == 1) = q t.rootSym ∧ (decide (2 ≤ s) = true ↔
      ∃ x y : t.Pos, y.val = x.val ++ [k] ∧ p (t.label x) = true ∧ q (t.label y) = true))
    (fun f ch hr => by
      dsimp only
      rw [exists_child_node_iff, RTree.rootSym_node, (childState_props _ _).1,
        (childState_props _ _).2]
      exact ⟨rfl, ⟨by simp, fun h => h.elim (fun ⟨i, _⟩ => absurd i.isLt (by omega))
        fun ⟨_, hk, _⟩ => by omega⟩⟩)
    (fun f ch hr s₀ _ ih₀ => by
      dsimp only
      rw [exists_child_node_iff, RTree.rootSym_node, (childState_props _ _).1,
        (childState_props _ _).2, exists_fin_lt_one hr k (fun i => q (ch i).rootSym = true)]
      refine ⟨rfl, ?_⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, ih₀.1, ih₀.2]
      exact ⟨fun h => h.elim (fun h => Or.inl ⟨⟨0, by omega⟩, h⟩)
          fun ⟨⟨hf, hk0⟩, hq⟩ => Or.inr ⟨hf, hk0, hq⟩,
        fun h => h.elim (fun ⟨i, hi⟩ => by
            rcases fin_eq_zero_of_eq_one hr i with rfl
            exact Or.inl hi)
          fun ⟨hf, hk0, hq⟩ => Or.inr ⟨⟨hf, hk0⟩, hq⟩⟩)
    (fun f ch hr s₀ s₁ _ _ ih₀ ih₁ => by
      dsimp only
      rw [exists_child_node_iff, RTree.rootSym_node, (childState_props _ _).1,
        (childState_props _ _).2, exists_fin_lt_two hr k (fun i => q (ch i).rootSym = true)]
      refine ⟨rfl, ?_⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, ih₀.1, ih₀.2, ih₁.1, ih₁.2]
      exact ⟨fun h => h.elim (fun h => h.elim (fun h => Or.inl ⟨⟨0, by omega⟩, h⟩)
            fun h => Or.inl ⟨⟨1, by omega⟩, h⟩) Or.inr,
        fun h => h.elim (fun ⟨i, hi⟩ => by
            rcases fin_eq_zero_or_one hr i with rfl | rfl
            · exact Or.inl (Or.inl hi)
            · exact Or.inl (Or.inr hi)) Or.inr⟩) t
  rw [existsChildDFTA, eval_ofRules hV t]
  exact hspec.2

/-- Product combinator for two `FlatBinaryDFTA`s over `A` with acceptance combiner `acc`. -/
@[expose] def prod (A : RankedAlphabet.{0}) [EnumRankedAlphabet A] (M₁ M₂ : FlatBinaryDFTA)
    (acc : Bool → Bool → Bool) : FlatBinaryDFTA :=
  ofRules A (M₁.numStates * M₂.numStates)
    (fun f => M₁.step0 (EnumRankedAlphabet.symIdx f) * M₂.numStates +
      M₂.step0 (EnumRankedAlphabet.symIdx f))
    (fun f st₀ => M₁.step1 (EnumRankedAlphabet.symIdx f) (st₀ / M₂.numStates) * M₂.numStates +
      M₂.step1 (EnumRankedAlphabet.symIdx f) (st₀ % M₂.numStates))
    (fun f st₀ st₁ =>
      M₁.step2 (EnumRankedAlphabet.symIdx f) (st₀ / M₂.numStates) (st₁ / M₂.numStates) *
          M₂.numStates +
        M₂.step2 (EnumRankedAlphabet.symIdx f) (st₀ % M₂.numStates) (st₁ % M₂.numStates))
    (fun st => acc (M₁.isAccept (st / M₂.numStates)) (M₂.isAccept (st % M₂.numStates)))

/-- Well-formedness of the product `FlatBinaryDFTA`. -/
theorem validFor_prod {M₁ M₂ : FlatBinaryDFTA} (h₁ : M₁.Valid) (h₂ : M₂.Valid)
    (acc : Bool → Bool → Bool) : (prod A M₁ M₂ acc).ValidFor A :=
  validFor_ofRules (Nat.mul_pos h₁.1 h₂.1) _
    (fun _ _ => Nat.mul_comm _ M₂.numStates ▸
      Nat.mul_add_lt_mul_of_lt_of_lt (M₁.step0_lt h₁ _) (M₂.step0_lt h₂ _))
    (fun _ _ _ _ => Nat.mul_comm _ M₂.numStates ▸
      Nat.mul_add_lt_mul_of_lt_of_lt (M₁.step1_lt h₁ _ _) (M₂.step1_lt h₂ _ _))
    (fun _ _ _ _ _ _ => Nat.mul_comm _ M₂.numStates ▸
      Nat.mul_add_lt_mul_of_lt_of_lt (M₁.step2_lt h₁ _ _ _) (M₂.step2_lt h₂ _ _ _))

/-- State count of `prod`. -/
@[simp, scoped grind =] theorem numStates_prod (M₁ M₂ : FlatBinaryDFTA)
    (acc : Bool → Bool → Bool) : (prod A M₁ M₂ acc).numStates = M₁.numStates * M₂.numStates := rfl

/-- Evaluated state of `prod` pairs the evaluated states of `M₁` and `M₂`. -/
theorem evalState_prod {M₁ M₂ : FlatBinaryDFTA} (h₁ : M₁.Valid) (h₂ : M₂.Valid)
    (acc : Bool → Bool → Bool) (t : RTree A) :
    (prod A M₁ M₂ acc).evalState t = M₁.evalState t * M₂.numStates + M₂.evalState t :=
  evalState_ofRules_ind (validFor_prod (A := A) h₁ h₂ acc).1
    (fun t q => q = M₁.evalState t * M₂.numStates + M₂.evalState t)
    (fun _ ch hr => by rw [M₁.evalState_node_zero ch hr, M₂.evalState_node_zero ch hr])
    (fun _ ch hr _ _ ih₀ => by
      have hlt := M₂.evalState_lt h₂ (ch ⟨0, by omega⟩)
      rw [ih₀, Nat.mul_add_div_of_lt _ hlt, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt,
        M₁.evalState_node_one ch hr, M₂.evalState_node_one ch hr])
    (fun _ ch hr _ _ _ _ ih₀ ih₁ => by
      have hlt₀ := M₂.evalState_lt h₂ (ch ⟨0, by omega⟩)
      have hlt₁ := M₂.evalState_lt h₂ (ch ⟨1, by omega⟩)
      rw [ih₀, ih₁, Nat.mul_add_div_of_lt _ hlt₀, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt hlt₀, Nat.mul_add_div_of_lt _ hlt₁, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt hlt₁, M₁.evalState_node_two ch hr, M₂.evalState_node_two ch hr]) t

/-- Evaluation of `prod` combines the evaluations of `M₁` and `M₂` via `acc`. -/
@[simp, scoped grind =] theorem eval_prod {M₁ M₂ : FlatBinaryDFTA} (h₁ : M₁.Valid) (h₂ : M₂.Valid)
    (acc : Bool → Bool → Bool) (t : RTree A) :
    (prod A M₁ M₂ acc).eval t = acc (M₁.eval t) (M₂.eval t) := by
  have hlt := M₂.evalState_lt h₂ t
  rw [prod, eval_ofRules (validFor_prod (A := A) h₁ h₂ acc).1 t, ← prod,
    evalState_prod h₁ h₂ acc t, Nat.mul_add_div_of_lt _ hlt, Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt hlt]
  rfl

/-- Direct 1-step rank-preserving projection NFTA + bitmask powerset determinization, given an
explicit preimage enumerator `pre : B.Symbol → List A.Symbol`. -/
@[expose] def projectPowerset {A B : RankedAlphabet.{0}} [EnumRankedAlphabet A]
    [EnumRankedAlphabet B] (M : FlatBinaryDFTA) (pre : B.Symbol → List A.Symbol) : FlatBinaryDFTA :=
  let maskOf (qs : List ℕ) : ℕ := qs.foldl (fun acc q => acc ||| (1 <<< q)) 0
  ofRules B (2 ^ M.numStates)
    (fun g => maskOf ((pre g).map fun f => M.step0 (EnumRankedAlphabet.symIdx f)))
    (fun g m₀ => maskOf ((pre g).flatMap fun f =>
      ((List.range M.numStates).filter fun q₀ => m₀.testBit q₀).map fun q₀ =>
        M.step1 (EnumRankedAlphabet.symIdx f) q₀))
    (fun g m₀ m₁ => maskOf ((pre g).flatMap fun f =>
      ((List.range M.numStates).filter fun q₀ => m₀.testBit q₀).flatMap fun q₀ =>
        ((List.range M.numStates).filter fun q₁ => m₁.testBit q₁).map fun q₁ =>
          M.step2 (EnumRankedAlphabet.symIdx f) q₀ q₁))
    (fun mask => (List.range M.numStates).any fun q => mask.testBit q && M.isAccept q)

/-- Well-formedness of `projectPowerset`. -/
theorem validFor_projectPowerset {A B : RankedAlphabet.{0}} [EnumRankedAlphabet A]
    [EnumRankedAlphabet B] {M : FlatBinaryDFTA} (hM : M.Valid) (pre : B.Symbol → List A.Symbol) :
    (M.projectPowerset (B := B) pre).ValidFor B :=
  validFor_ofRules (Nat.pow_pos Nat.two_pos) _
    (fun _ _ => foldl_mask_lt fun _ hq => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
      exact M.step0_lt hM _)
    (fun _ _ _ _ => foldl_mask_lt fun _ hq => by
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range] at hq
      obtain ⟨_, _, _, _, rfl⟩ := hq
      exact M.step1_lt hM _ _)
    (fun _ _ _ _ _ _ => foldl_mask_lt fun _ hq => by
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range] at hq
      obtain ⟨_, _, _, _, _, _, rfl⟩ := hq
      exact M.step2_lt hM _ _ _)

/-- State count of `projectPowerset`. -/
@[simp, scoped grind =] theorem numStates_projectPowerset {A B : RankedAlphabet.{0}}
    [EnumRankedAlphabet A] [EnumRankedAlphabet B] (M : FlatBinaryDFTA)
    (pre : B.Symbol → List A.Symbol) :
    (M.projectPowerset (B := B) pre).numStates = 2 ^ M.numStates := rfl

private theorem child_map_eq_of_node_map {A B : RankedAlphabet.{0}} (φ : RankedMap A B)
    {f : A.Symbol} {g : B.Symbol} {ch : Fin (A.rank f) → RTree A}
    {children : Fin (B.rank g) → RTree B} (hmap : (RTree.node f ch).map φ = .node g children)
    {k : ℕ} (hkA : k < A.rank f) (hkB : k < B.rank g) :
    (ch ⟨k, hkA⟩).map φ = children ⟨k, hkB⟩ := by
  have hkφ : k < B.rank (φ.toFun f) := (φ.rank_toFun f).symm ▸ hkA
  have h := congrArg (fun x => x.subtree? [k]) hmap
  simp only [RTree.map_node, RTree.subtree?_cons, hkφ, hkB, ↓reduceDIte, RTree.subtree?_nil,
    Option.some.injEq, Fin.cast] at h
  exact h

private theorem testBit_evalState_projectPowerset {A B : RankedAlphabet.{0}}
    [EnumRankedAlphabet A] [EnumRankedAlphabet B] {M : FlatBinaryDFTA} (hM : M.Valid)
    (φ : RankedMap A B) (pre : B.Symbol → List A.Symbol)
    (hpre : ∀ g f, f ∈ pre g ↔ φ.toFun f = g) (t' : RTree B) (q : ℕ) :
    ((M.projectPowerset (B := B) pre).evalState t').testBit q = true ↔
      q < M.numStates ∧ ∃ t : RTree A, t.map φ = t' ∧ M.evalState t = q := by
  refine evalState_ofRules_ind (validFor_projectPowerset (B := B) hM pre).1
    (fun t' mask => ∀ q, mask.testBit q = true ↔
      q < M.numStates ∧ ∃ t : RTree A, t.map φ = t' ∧ M.evalState t = q) ?_ ?_ ?_ t' q
  · intro g children hr q
    dsimp only
    rw [testBit_foldl_mask]
    simp only [List.mem_map, hpre]
    refine ⟨fun ⟨f, hfg, hq⟩ => ?_, fun ⟨_, .node f ch, hmap, hst⟩ => ?_⟩
    · have hrf := (φ.rank_toFun f).symm.trans (hfg ▸ hr)
      refine ⟨hq ▸ M.step0_lt hM _, .node f (fun i => absurd i.isLt (by omega)), ?_,
        (M.evalState_node_zero _ hrf).trans hq⟩
      cases hfg
      exact congrArg (RTree.node _) (funext fun i => absurd i.isLt (by omega))
    · have hfg : φ.toFun f = g := congrArg RTree.rootSym hmap
      exact ⟨f, hfg, (M.evalState_node_zero ch ((φ.rank_toFun f).symm.trans (hfg ▸ hr))).symm.trans
        hst⟩
  · intro g children hr m₀ _ ih₀ q
    dsimp only
    rw [testBit_foldl_mask]
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, hpre, ih₀]
    refine ⟨fun ⟨f, hfg, _, ⟨_, _, t₀, hmap₀, rfl⟩, hq⟩ => ?_, fun ⟨_, .node f ch, hmap, hst⟩ => ?_⟩
    · refine ⟨hq ▸ M.step1_lt hM _ _, .node f (fun _ => t₀), ?_,
        (M.evalState_node_one _ ((φ.rank_toFun f).symm.trans (hfg ▸ hr))).trans hq⟩
      cases hfg
      exact congrArg (RTree.node _) (funext fun i => by
        rcases fin_eq_zero_of_eq_one hr i with rfl
        exact hmap₀)
    · have hfg : φ.toFun f = g := congrArg RTree.rootSym hmap
      have hrf := (φ.rank_toFun f).symm.trans (hfg ▸ hr)
      exact ⟨f, hfg, _, ⟨M.evalState_lt hM _, M.evalState_lt hM _, ch ⟨0, by omega⟩,
        child_map_eq_of_node_map φ hmap (by omega) (by omega), rfl⟩,
        (M.evalState_node_one ch hrf).symm.trans hst⟩
  · intro g children hr m₀ m₁ _ _ ih₀ ih₁ q
    dsimp only
    rw [testBit_foldl_mask]
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, hpre, ih₀, ih₁]
    refine ⟨fun ⟨f, hfg, _, ⟨_, _, t₀, hmap₀, rfl⟩, _, ⟨_, _, t₁, hmap₁, rfl⟩, hq⟩ => ?_,
      fun ⟨_, .node f ch, hmap, hst⟩ => ?_⟩
    · have hrf := (φ.rank_toFun f).symm.trans (hfg ▸ hr)
      refine ⟨hq ▸ M.step2_lt hM _ _ _, .node f (fun i => if i.val = 0 then t₀ else t₁), ?_,
        by simpa using (M.evalState_node_two (fun i : Fin (A.rank f) =>
          if i.val = 0 then t₀ else t₁) hrf).trans hq⟩
      cases hfg
      exact congrArg (RTree.node _) (funext fun i => by
        rcases fin_eq_zero_or_one hr i with rfl | rfl <;> simpa using ‹_›)
    · have hfg : φ.toFun f = g := congrArg RTree.rootSym hmap
      have hrf := (φ.rank_toFun f).symm.trans (hfg ▸ hr)
      exact ⟨f, hfg, _, ⟨M.evalState_lt hM _, M.evalState_lt hM _, ch ⟨0, by omega⟩,
          child_map_eq_of_node_map φ hmap (by omega) (by omega), rfl⟩,
        _, ⟨M.evalState_lt hM _, M.evalState_lt hM _, ch ⟨1, by omega⟩,
          child_map_eq_of_node_map φ hmap (by omega) (by omega), rfl⟩,
        (M.evalState_node_two ch hrf).symm.trans hst⟩

/-- Exact language characterization of `projectPowerset`. -/
theorem eval_projectPowerset_iff {A B : RankedAlphabet.{0}} [EnumRankedAlphabet A]
    [EnumRankedAlphabet B] {M : FlatBinaryDFTA} (hM : M.Valid)
    (φ : RankedMap A B) (pre : B.Symbol → List A.Symbol)
    (hpre : ∀ g f, f ∈ pre g ↔ φ.toFun f = g) (t' : RTree B) :
    (M.projectPowerset (B := B) pre).eval t' = true ↔
      ∃ t : RTree A, t.map φ = t' ∧ M.eval t = true := by
  rw [projectPowerset, eval_ofRules (validFor_projectPowerset (B := B) hM pre).1 t',
    ← projectPowerset]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true,
    testBit_evalState_projectPowerset hM φ pre hpre]
  exact ⟨fun ⟨_, _, ⟨_, t, hmap, rfl⟩, hacc⟩ => ⟨t, hmap, hacc⟩,
    fun ⟨t, hmap, hacc⟩ => ⟨_, M.evalState_lt hM t, ⟨M.evalState_lt hM t, t, hmap, rfl⟩, hacc⟩⟩

end Combinators

end FlatBinaryDFTA

end Cslib.Logic.TreeMSO
