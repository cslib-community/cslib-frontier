/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextSensitive.Grammar
public import CslibFrontier.Computability.Languages.ContextSensitive.LinearBoundedAutomaton
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.FinCases

/-!
# Translating noncontracting grammars to linear-bounded automata

Every noncontracting (and in particular every context-sensitive) grammar `G` over a finite
terminal alphabet `T` is simulated by a linear-bounded automaton `M : LinearBoundedAutomaton T`
with the exact same language and explicit linear work-tape bound `1 * w.length + 2` (equivalently
`w.length + 2`, the length of the endmarked input `¢ w $`)
[Mateescu and Salomaa, Section 2.4][MateescuSalomaa1997].

On the framed input `leftEnd :: w.map embed ++ [rightEnd]`:
1. If `w = []`, the machine checks `⟨[Symbol.nonterminal G.initial], []⟩ ∈ G.rules` immediately
   and halts with `[acceptSymbol]` if present, using only cell `0` of the work tape.
2. Otherwise (`w.length = n ≥ 1`), it initializes work-tape cells `0 .. n + 1` to
   `[leftEnd, S, pad, ..., pad, rightEnd]`, nondeterministically applies length-nondecreasing rules
   of `G` inside the endmarked segment `1 .. n` (overwriting `d.top` with the prefix of `d.bottom`
   and inserting any extra symbols by shifting right into `pad` cells, never crossing or
   overwriting `leftEnd` at `0` or `rightEnd` at `n + 1`), and finally rewinds and compares cells
   `1 .. n` against the read-only input tape.

## Main results

* `Cslib.PhraseStructureGrammar.IsNoncontracting.exists_linearBoundedAutomaton`: every
  noncontracting grammar over a finite alphabet has an equivalent linear-bounded automaton with
  `spaceCoeff = 1` and `spaceConst = 2`.

## References

* [A. Mateescu and A. Salomaa, *Aspects of Classical Language Theory*,
  Section 2.4][MateescuSalomaa1997]
-/

public section

namespace Cslib.PhraseStructureGrammar

open _root_.Turing PostCorrespondence Relation

section GrammarToLBA

variable {T : Type}

/-- Tape alphabet of the LBA simulating a grammar `G`. -/
private inductive SimSym (T N : Type) where
  | leftEnd
  | rightEnd
  | pad
  | sym (s : Symbol T N)
  | marked (s : Symbol T N)

private theorem finite_simSym {N : Type} [Finite T] [Finite N] : Finite (SimSym T N) := by
  have : Finite (Symbol T N) :=
    Finite.of_injective (fun s : Symbol T N => match s with
      | .terminal a => Sum.inl a
      | .nonterminal n => Sum.inr n)
      (fun x y h => by cases x <;> cases y <;> simp_all)
  exact Finite.of_injective
    (fun s : SimSym T N => match s with
      | .leftEnd => Sum.inl (0 : Fin 3)
      | .rightEnd => Sum.inl (1 : Fin 3)
      | .pad => Sum.inl (2 : Fin 3)
      | .sym x => Sum.inr (Sum.inl x)
      | .marked x => Sum.inr (Sum.inr x))
    (fun x y h => by cases x <;> cases y <;> simp_all)

/-- Control states of the LBA simulating `G`. -/
private inductive SimState (T : Type) (G : PhraseStructureGrammar T) where
  | initStart
  | initCheckEmpty
  | initWriteStart
  | initPad
  | seek
  | matchRule (r : Fin G.rules.length) (i : Fin (G.rules[r]).top.length)
  | insertSym (r : Fin G.rules.length)
      (j : Fin ((G.rules[r]).bottom.length - (G.rules[r]).top.length))
  | shiftRight (r : Fin G.rules.length)
      (j : Fin ((G.rules[r]).bottom.length - (G.rules[r]).top.length))
      (carry : Symbol T G.NT)
  | shiftRewind (r : Fin G.rules.length)
      (j : Fin ((G.rules[r]).bottom.length - (G.rules[r]).top.length))
  | verifyRewind
  | verifyScan

private theorem finite_simState [Finite T] (G : PhraseStructureGrammar T) :
    Finite (SimState T G) := by
  have : Finite G.NT := G.finiteNT
  have : Finite (Symbol T G.NT) :=
    Finite.of_injective (fun s : Symbol T G.NT => match s with
      | .terminal a => Sum.inl a
      | .nonterminal n => Sum.inr n)
      (fun x y h => by cases x <;> cases y <;> simp_all)
  let f : SimState T G →
      Fin 7 ⊕
      (Σ r : Fin G.rules.length, Fin (G.rules[r]).top.length) ⊕
      (Σ r : Fin G.rules.length, Fin ((G.rules[r]).bottom.length - (G.rules[r]).top.length)) ⊕
      (Σ r : Fin G.rules.length,
        Fin ((G.rules[r]).bottom.length - (G.rules[r]).top.length) × Symbol T G.NT) ⊕
      (Σ r : Fin G.rules.length, Fin ((G.rules[r]).bottom.length - (G.rules[r]).top.length))
    | .initStart => .inl 0
    | .initCheckEmpty => .inl 1
    | .initWriteStart => .inl 2
    | .initPad => .inl 3
    | .seek => .inl 4
    | .verifyRewind => .inl 5
    | .verifyScan => .inl 6
    | .matchRule r i => .inr (.inl ⟨r, i⟩)
    | .insertSym r j => .inr (.inr (.inl ⟨r, j⟩))
    | .shiftRight r j c => .inr (.inr (.inr (.inl ⟨r, j, c⟩)))
    | .shiftRewind r j => .inr (.inr (.inr (.inr ⟨r, j⟩)))
  exact Finite.of_injective f (fun x y h => by
    cases x <;> cases y <;> simp only [f, Sum.inl.injEq, Sum.inr.injEq, Sigma.mk.injEq] at h <;>
      try contradiction
    all_goals try rfl
    · obtain ⟨rfl, hi⟩ := h; exact congrArg _ (eq_of_heq hi)
    · obtain ⟨rfl, hj⟩ := h; exact congrArg _ (eq_of_heq hj)
    · obtain ⟨rfl, hj⟩ := h
      have h' := eq_of_heq hj
      injection h' with hj' hc'
      subst hj' hc'
      rfl
    · obtain ⟨rfl, hj⟩ := h; exact congrArg _ (eq_of_heq hj))

private def mkAct {G : PhraseStructureGrammar T}
    (inMove : SignType) (wWrite : Option (Option (SimSym T G.NT))) (wMove : SignType)
    (out : Option (SimSym T G.NT)) (next : Option (SimState T G)) :
    Action 1 (SimSym T G.NT) (SimState T G) :=
  ⟨inMove, fun _ => (wWrite, wMove), out, next⟩

private def nextAfterInsert (G : PhraseStructureGrammar T) (r : Fin G.rules.length)
    (j : Fin ((G.rules[r]).bottom.length - (G.rules[r]).top.length)) : SimState T G :=
  if hj : j.val + 1 < (G.rules[r]).bottom.length - (G.rules[r]).top.length then
    .insertSym r ⟨j.val + 1, hj⟩
  else .seek

private def nextAfterMatch (G : PhraseStructureGrammar T) (r : Fin G.rules.length)
    (i : Fin (G.rules[r]).top.length) : SimState T G :=
  if hi : i.val + 1 < (G.rules[r]).top.length then
    .matchRule r ⟨i.val + 1, hi⟩
  else if hδ : 0 < (G.rules[r]).bottom.length - (G.rules[r]).top.length then
    .insertSym r ⟨0, hδ⟩
  else .seek

private def simTr (G : PhraseStructureGrammar T) (q : SimState T G)
    (inp : Option (SimSym T G.NT)) (work : Fin 1 → Option (SimSym T G.NT))
    (act : Action 1 (SimSym T G.NT) (SimState T G)) : Prop :=
  let w := work 0
  match q with
  | .initStart =>
    inp = some .leftEnd ∧ act = mkAct .pos (some (some .leftEnd)) .zero none (some .initCheckEmpty)
  | .initCheckEmpty =>
    (inp = some .rightEnd ∧ ⟨[.nonterminal G.initial], []⟩ ∈ G.rules ∧
      act = mkAct .zero none .zero (some .leftEnd) none) ∨
    ((∃ a : T, inp = some (.sym (.terminal a))) ∧
      act = mkAct .pos none .pos none (some .initWriteStart))
  | .initWriteStart =>
    act = mkAct .zero (some (some (.sym (.nonterminal G.initial)))) .pos none (some .initPad)
  | .initPad =>
    ((∃ a : T, inp = some (.sym (.terminal a))) ∧
      act = mkAct .pos (some (some .pad)) .pos none (some .initPad)) ∨
    (inp = some .rightEnd ∧
      act = mkAct .zero (some (some .rightEnd)) .neg none (some .seek))
  | .seek =>
    (w = some .leftEnd ∧ act = mkAct .zero none .pos none (some .seek)) ∨
    (w = some .rightEnd ∧ act = mkAct .zero none .neg none (some .seek)) ∨
    (((∃ s, w = some (.sym s)) ∨ w = some .pad) ∧
      (act = mkAct .zero none .neg none (some .seek) ∨
       act = mkAct .zero none .pos none (some .seek))) ∨
    ((∃ s, w = some (.sym s)) ∧
      ∃ (r : Fin G.rules.length) (h0 : 0 < (G.rules[r]).top.length),
        (G.rules[r]).top.length ≤ (G.rules[r]).bottom.length ∧
        act = mkAct .zero none .zero none (some (.matchRule r ⟨0, h0⟩))) ∨
    act = mkAct .zero none .zero none (some .verifyRewind)
  | .matchRule r i =>
    ∃ hlen : (G.rules[r]).top.length ≤ (G.rules[r]).bottom.length,
      w = some (.sym ((G.rules[r]).top[i])) ∧
      act = mkAct .zero
        (some (some (.sym ((G.rules[r]).bottom[i.val]'(lt_of_lt_of_le i.isLt hlen)))))
        .pos none (some (nextAfterMatch G r i))
  | .insertSym r j =>
    have htopEq : (G.rules[r]).top.length = (G.rules[r.val]).top.length := rfl
  have hbotEq : (G.rules[r]).bottom.length = (G.rules[r.val]).bottom.length := rfl
  have hidx : (G.rules[r]).top.length + j.val < (G.rules[r]).bottom.length := by
      have := j.isLt; omega
    let b := (G.rules[r]).bottom[(G.rules[r]).top.length + j.val]'hidx
    (w = some .pad ∧ act = mkAct .zero (some (some (.sym b))) .pos none
      (some (nextAfterInsert G r j))) ∨
    (∃ old, w = some (.sym old) ∧
      act = mkAct .zero (some (some (.marked b))) .pos none (some (.shiftRight r j old)))
  | .shiftRight r j carry =>
    (∃ next, w = some (.sym next) ∧
      act = mkAct .zero (some (some (.sym carry))) .pos none (some (.shiftRight r j next))) ∨
    (w = some .pad ∧
      act = mkAct .zero (some (some (.sym carry))) .neg none (some (.shiftRewind r j)))
  | .shiftRewind r j =>
    (((∃ s, w = some (.sym s)) ∨ w = some .pad) ∧
      act = mkAct .zero none .neg none (some (.shiftRewind r j))) ∨
    (∃ b, w = some (.marked b) ∧
      act = mkAct .zero (some (some (.sym b))) .pos none (some (nextAfterInsert G r j)))
  | .verifyRewind =>
    (inp = some .leftEnd ∧ w = some .leftEnd ∧
      act = mkAct .pos none .pos none (some .verifyScan)) ∨
    (inp ≠ some .leftEnd ∧ w ≠ some .leftEnd ∧ w ≠ none ∧
      act = mkAct .neg none .neg none (some .verifyRewind)) ∨
    (inp ≠ some .leftEnd ∧ w = some .leftEnd ∧
      act = mkAct .neg none .zero none (some .verifyRewind)) ∨
    (inp = some .leftEnd ∧ w ≠ some .leftEnd ∧ w ≠ none ∧
      act = mkAct .zero none .neg none (some .verifyRewind))
  | .verifyScan =>
    (∃ a : T, inp = some (.sym (.terminal a)) ∧ w = some (.sym (.terminal a)) ∧
      act = mkAct .pos none .pos none (some .verifyScan)) ∨
    (inp = some .rightEnd ∧ w = some .rightEnd ∧
      act = mkAct .zero none .zero (some .leftEnd) none)

private def simNTM (G : PhraseStructureGrammar T) :
    MultiTapeNTM 1 (SimSym T G.NT) (SimState T G) where
  q₀ := .initStart
  Tr := simTr G

private def simEmbed (G : PhraseStructureGrammar T) : T ↪ SimSym T G.NT :=
  ⟨fun a => .sym (.terminal a), fun _ _ h => by cases h; rfl⟩

private def simFramed (G : PhraseStructureGrammar T) (w : List T) : List (SimSym T G.NT) :=
  .leftEnd :: w.map (simEmbed G) ++ [.rightEnd]

/-! ### Tape-word helpers -/

private def TapeWord {α : Type*} (tape : ℤ → Option α) (n : ℕ) (xs : List α) : Prop :=
  xs.length = n ∧ ∀ i : ℕ, (hi : i < xs.length) → tape (1 + (i : ℤ)) = some xs[i]

private def Endmarked {N : Type} (tape : ℤ → Option (SimSym T N)) (n : ℕ) : Prop :=
  tape 0 = some .leftEnd ∧ tape (n + 1 : ℤ) = some .rightEnd

private theorem tapeWord_get {α : Type*} {tape : ℤ → Option α} {n : ℕ} {xs : List α}
    (h : TapeWord tape n xs) {i : ℕ} (hi : i < n) :
    tape (1 + (i : ℤ)) = some (xs[i]'(by rw [h.1]; exact hi)) :=
  h.2 i (by rw [h.1]; exact hi)

private theorem tapeWord_set {α : Type*} {tape : ℤ → Option α} {n : ℕ} {xs : List α}
    (h : TapeWord tape n xs) {i : ℕ} (hi : i < n) (a : α) :
    TapeWord (Function.update tape (1 + (i : ℤ)) (some a)) n (xs.set i a) := by
  refine ⟨by rw [List.length_set, h.1], fun j hj => ?_⟩
  have hj' : j < xs.length := by rwa [List.length_set] at hj
  by_cases hji : j = i
  · subst hji
    simp [List.getElem_set_self]
  · have hne : (1 + (j : ℤ)) ≠ (1 + (i : ℤ)) := by omega
    rw [Function.update_of_ne hne, h.2 j hj', List.getElem_set_ne (Ne.symm hji)]

private theorem endmarked_update_inner {N : Type} {tape : ℤ → Option (SimSym T N)} {n : ℕ}
    (he : Endmarked tape n) {i : ℕ} (hi : i < n) (v : Option (SimSym T N)) :
    Endmarked (Function.update tape (1 + (i : ℤ)) v) n := by
  refine ⟨?_, ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact he.1
  · rw [Function.update_of_ne (by omega)]; exact he.2

private theorem list_set_append_cons {α : Type*} (l₁ : List α) (a b : α) (l₂ : List α) :
    (l₁ ++ a :: l₂).set l₁.length b = l₁ ++ b :: l₂ := by
  induction l₁ with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem simFramed_getElem (G : PhraseStructureGrammar T) (w : List T) :
    (simFramed G w).length = w.length + 2 := by
  simp [simFramed]

private theorem inputSymbol_simFramed_zero {G : PhraseStructureGrammar T} {w : List T}
    {c : Cfg 1 (SimSym T G.NT) (SimState T G) (simFramed G w)} (h : c.inputPos.val = 1) :
    c.inputSymbol = some .leftEnd := by
  rw [inputSymbolInner 0 (by omega) (by rw [simFramed_getElem]; omega)]
  rfl

private theorem inputSymbol_simFramed_inner {G : PhraseStructureGrammar T} {w : List T}
    {c : Cfg 1 (SimSym T G.NT) (SimState T G) (simFramed G w)} {i : ℕ} (hi : i < w.length)
    (h : c.inputPos.val = 2 + i) :
    c.inputSymbol = some (.sym (.terminal w[i])) := by
  rw [inputSymbolInner (i + 1) (by omega) (by rw [simFramed_getElem]; omega)]
  simp only [simFramed, simEmbed, List.cons_append, List.getElem_cons_succ,
    List.getElem_append_left (List.length_map _ ▸ hi), List.getElem_map]
  rfl

private theorem inputSymbol_simFramed_right {G : PhraseStructureGrammar T} {w : List T}
    {c : Cfg 1 (SimSym T G.NT) (SimState T G) (simFramed G w)}
    (h : c.inputPos.val = w.length + 2) :
    c.inputSymbol = some .rightEnd := by
  rw [inputSymbolInner (w.length + 1) (by omega) (by rw [simFramed_getElem]; omega)]
  simp [simFramed, List.getElem_append_right]

private theorem val_moveInputPos_pos {n : ℕ} {p : Fin (n + 2)} (hp : p.val < n + 1) :
    (moveInputPos p .pos).val = p.val + 1 := by
  have := moveInputPos_pos_of_ne_right p (by omega)
  exact congrArg Fin.val this

private theorem val_moveInputPos_neg {n : ℕ} {p : Fin (n + 2)} (hp : 0 < p.val) :
    (moveInputPos p .neg).val = p.val - 1 := by
  have := moveInputPos_neg_of_ne_left p (fun h => by rw [h] at hp; simp at hp)
  exact congrArg Fin.val this

private theorem moveInputPos_signZero {n : ℕ} (p : Fin (n + 2)) :
    moveInputPos p .zero = p :=
  moveInputPos_zero p

/-! ### Reachability invariant (simultaneously proving space `≤ |w| + 2` and soundness) -/

private def ReachInv (G : PhraseStructureGrammar T) (w : List T)
    (c : Cfg 1 (SimSym T G.NT) (SimState T G) (simFramed G w)) : Prop :=
  let n := w.length
  let tape := c.workTapes 0
  let pos := c.workTapePos 0
  match c.state with
  | none =>
    0 ≤ pos ∧ pos ≤ n + 1 ∧ (c.output = [.leftEnd] → w ∈ G.language)
  | some .initStart =>
    pos = 0 ∧ c.inputPos.val = 1 ∧ c.output = []
  | some .initCheckEmpty =>
    pos = 0 ∧ tape 0 = some .leftEnd ∧ c.inputPos.val = 2 ∧ c.output = []
  | some .initWriteStart =>
    1 ≤ n ∧ pos = 1 ∧ tape 0 = some .leftEnd ∧ c.inputPos.val = 3 ∧ c.output = []
  | some .initPad =>
    1 ≤ n ∧ ∃ k : ℕ, 2 ≤ k ∧ k ≤ n + 1 ∧ pos = k ∧ c.inputPos.val = k + 1 ∧
      tape 0 = some .leftEnd ∧ tape 1 = some (.sym (.nonterminal G.initial)) ∧
      (∀ i : ℕ, 2 ≤ i → i < k → tape i = some .pad) ∧ c.output = []
  | some .seek =>
    1 ≤ n ∧ 0 ≤ pos ∧ pos ≤ n + 1 ∧ Endmarked tape n ∧ c.inputPos.val = n + 2 ∧ c.output = [] ∧
      ∃ u, G.Derives [.nonterminal G.initial] u ∧
        TapeWord tape n (u.map .sym ++ List.replicate (n - u.length) .pad)
  | some (.matchRule r i) =>
    1 ≤ n ∧ Endmarked tape n ∧ c.inputPos.val = n + 2 ∧ c.output = [] ∧
      (G.rules[r]).top.length ≤ (G.rules[r]).bottom.length ∧
      ∃ p rest k, G.Derives [.nonterminal G.initial] (p ++ (G.rules[r]).top.take i.val ++ rest) ∧
        pos = 1 + (p.length + i.val : ℤ) ∧
        TapeWord tape n ((p ++ (G.rules[r]).bottom.take i.val ++ rest).map .sym ++
          List.replicate k .pad)
  | some (.insertSym r j) =>
    1 ≤ n ∧ Endmarked tape n ∧ c.inputPos.val = n + 2 ∧ c.output = [] ∧
      (G.rules[r]).top.length ≤ (G.rules[r]).bottom.length ∧
      ∃ p s k, G.Derives [.nonterminal G.initial] (p ++ (G.rules[r]).bottom ++ s) ∧
        pos = 1 + (p.length + (G.rules[r]).top.length + j.val : ℤ) ∧
        TapeWord tape n
          ((p ++ (G.rules[r]).bottom.take ((G.rules[r]).top.length + j.val) ++ s).map .sym ++
            List.replicate k .pad)
  | some (.shiftRight r j carry) =>
    1 ≤ n ∧ Endmarked tape n ∧ c.inputPos.val = n + 2 ∧ c.output = [] ∧
      (G.rules[r]).top.length ≤ (G.rules[r]).bottom.length ∧
      ∃ p s₁ s₂ k, G.Derives [.nonterminal G.initial]
          (p ++ (G.rules[r]).bottom ++ s₁ ++ carry :: s₂) ∧
        pos = 1 + (p.length + (G.rules[r]).top.length + j.val + 1 + s₁.length : ℤ) ∧
        TapeWord tape n
          ((p ++ (G.rules[r]).bottom.take ((G.rules[r]).top.length + j.val)).map .sym ++
            [.marked ((G.rules[r]).bottom[(G.rules[r]).top.length + j.val]'(by
              have := j.isLt; omega))] ++
            (s₁ ++ s₂).map .sym ++ List.replicate k .pad)
  | some (.shiftRewind r j) =>
    1 ≤ n ∧ Endmarked tape n ∧ c.inputPos.val = n + 2 ∧ c.output = [] ∧
      (G.rules[r]).top.length ≤ (G.rules[r]).bottom.length ∧
      ∃ p s k, G.Derives [.nonterminal G.initial] (p ++ (G.rules[r]).bottom ++ s) ∧
        1 + (p.length + (G.rules[r]).top.length + j.val : ℤ) ≤ pos ∧ pos ≤ n ∧
        TapeWord tape n
          ((p ++ (G.rules[r]).bottom.take ((G.rules[r]).top.length + j.val)).map .sym ++
            [.marked ((G.rules[r]).bottom[(G.rules[r]).top.length + j.val]'(by
              have := j.isLt; omega))] ++
            s.map .sym ++ List.replicate k .pad)
  | some .verifyRewind =>
    1 ≤ n ∧ 0 ≤ pos ∧ pos ≤ n + 1 ∧ Endmarked tape n ∧
      1 ≤ c.inputPos.val ∧ c.inputPos.val ≤ n + 2 ∧ c.output = [] ∧
      ∃ u, G.Derives [.nonterminal G.initial] u ∧
        TapeWord tape n (u.map .sym ++ List.replicate (n - u.length) .pad)
  | some .verifyScan =>
    1 ≤ n ∧ Endmarked tape n ∧ c.output = [] ∧
      ∃ m u, ∃ _ : m ≤ n, pos = 1 + (m : ℤ) ∧ c.inputPos.val = 2 + m ∧
        G.Derives [.nonterminal G.initial] u ∧
        TapeWord tape n (u.map .sym ++ List.replicate (n - u.length) .pad) ∧
        ∀ i : ℕ, (hi : i < m) →
          (u.map SimSym.sym ++ List.replicate (n - u.length) SimSym.pad)[i]? =
            some (.sym (.terminal (w[i]'(by omega))))

private theorem reachInv_pos_mem_Icc {G : PhraseStructureGrammar T} {w : List T}
    {c : Cfg 1 (SimSym T G.NT) (SimState T G) (simFramed G w)} (h : ReachInv G w c) :
    c.workTapePos 0 ∈ Finset.Icc (0 : ℤ) (w.length + 1) := by
  rw [Finset.mem_Icc]
  rcases hq : c.state with _ | q
  · rw [ReachInv, hq] at h; exact ⟨h.1, h.2.1⟩
  · cases q with
    | initStart => rw [ReachInv, hq] at h; omega
    | initCheckEmpty => rw [ReachInv, hq] at h; omega
    | initWriteStart => rw [ReachInv, hq] at h; omega
    | initPad =>
      rw [ReachInv, hq] at h
      obtain ⟨_, k, hk1, hk2, hpos, _⟩ := h
      omega
    | seek => rw [ReachInv, hq] at h; exact ⟨h.2.1, h.2.2.1⟩
    | matchRule r i =>
      rw [ReachInv, hq] at h
      obtain ⟨_, _, _, _, hlen, p, rest, k, _, hpos, htw⟩ := h
      have h1 := htw.1
      simp only [List.length_append, List.length_map, List.length_take, List.length_replicate] at h1
      have : i.val ≤ (G.rules[r]).bottom.length := by have := i.isLt; omega
      omega
    | insertSym r j =>
      rw [ReachInv, hq] at h
      obtain ⟨_, _, _, _, hlen, p, s, k, _, hpos, htw⟩ := h
      have h1 := htw.1
      simp only [List.length_append, List.length_map, List.length_take, List.length_replicate] at h1
      have : (G.rules[r]).top.length + j.val ≤ (G.rules[r]).bottom.length := by
        have := j.isLt; omega
      omega
    | shiftRight r j carry =>
      rw [ReachInv, hq] at h
      obtain ⟨_, _, _, _, hlen, p, s₁, s₂, k, _, hpos, htw⟩ := h
      have h1 := htw.1
      simp only [List.length_append, List.length_map, List.length_take, List.length_singleton,
        List.length_replicate] at h1
      have : (G.rules[r]).top.length + j.val ≤ (G.rules[r]).bottom.length := by
        have := j.isLt; omega
      omega
    | shiftRewind r j =>
      rw [ReachInv, hq] at h
      obtain ⟨_, _, _, _, _, p, s, k, _, hlo, hhi, _⟩ := h
      omega
    | verifyRewind => rw [ReachInv, hq] at h; exact ⟨h.2.1, h.2.2.1⟩
    | verifyScan =>
      rw [ReachInv, hq] at h
      obtain ⟨_, _, _, m, u, hm, hpos, _⟩ := h
      omega

private theorem reachInv_init (G : PhraseStructureGrammar T) (w : List T) :
    ReachInv G w ((simNTM G).initCfg (simFramed G w)) := by
  simp only [ReachInv, MultiTapeNTM.initCfg, Cfg.init, simNTM, Fin.val_one']
  refine ⟨trivial, Nat.mod_eq_of_lt ?_, trivial⟩
  rw [simFramed_getElem]
  omega

private theorem list_take_succ_eq_append {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp

private theorem tapeWord_read_of_pos {N : Type} {tape : ℤ → Option (SimSym T N)} {n : ℕ}
    {xs : List (SimSym T N)} (htw : TapeWord tape n xs) (hend : Endmarked tape n)
    {pos : ℤ} (hlo : 0 ≤ pos) (hhi : pos ≤ n + 1) :
    (pos = 0 ∧ tape pos = some .leftEnd) ∨
    (pos = n + 1 ∧ tape pos = some .rightEnd) ∨
    (∃ idx : ℕ, ∃ hidx : idx < n,
      pos = 1 + (idx : ℤ) ∧ tape pos = some (xs[idx]'(by rw [htw.1]; exact hidx))) := by
  by_cases h0 : pos = 0
  · exact Or.inl ⟨h0, h0 ▸ hend.1⟩
  · by_cases h1 : pos = n + 1
    · exact Or.inr (Or.inl ⟨h1, h1 ▸ hend.2⟩)
    · right; right
      have hidx : (pos - 1).toNat < n := by omega
      refine ⟨(pos - 1).toNat, hidx, by omega, ?_⟩
      have heq : (1 + ((pos - 1).toNat : ℤ)) = pos := by omega
      have h := tapeWord_get htw hidx
      rwa [heq] at h

private theorem reachInv_step_init {G : PhraseStructureGrammar T} {w : List T}
    {c c' : Cfg 1 (SimSym T G.NT) (SimState T G) (simFramed G w)}
    (hstep : (simNTM G).Step c c') (hinv : ReachInv G w c)
    (hq : c.state = some .initStart ∨ c.state = some .initCheckEmpty ∨
      c.state = some .initWriteStart ∨ c.state = some .initPad) :
    ReachInv G w c' := by
  rcases hq with hq | hq | hq | hq
  · simp only [MultiTapeNTM.Step, hq, simNTM, simTr] at hstep
    obtain ⟨act, ⟨-, rfl⟩, rfl⟩ := hstep
    rw [ReachInv, hq] at hinv
    rcases hinv with ⟨hpos, hinp, hout⟩
    simp only [ReachInv, Action.apply, mkAct, SignType.cast, add_zero, Option.toList_none,
      List.append_nil]
    refine ⟨hpos, by rw [hpos, Function.update_self], ?_, hout⟩
    rw [val_moveInputPos_pos (by have := simFramed_getElem G w; omega), hinp]
  · simp only [MultiTapeNTM.Step, hq, simNTM, simTr] at hstep
    obtain ⟨act, ⟨hinp, hrule, rfl⟩ | ⟨⟨a, hinp⟩, rfl⟩, rfl⟩ := hstep
    · rw [ReachInv, hq] at hinv
      rcases hinv with ⟨hpos, -, hinpos, hout⟩
      simp only [ReachInv, Action.apply, mkAct, SignType.cast, add_zero, Option.toList_some, hout,
        List.nil_append]
      refine ⟨by omega, by omega, fun _ => ?_⟩
      have hnil : w = [] := by
        by_contra hne
        have hpos0 : 0 < w.length := List.length_pos_iff.mpr hne
        have hsym := inputSymbol_simFramed_inner hpos0 hinpos
        rw [hsym] at hinp
        cases hinp
      subst hnil
      exact ReflTransGen.single ⟨[], ⟨[.nonterminal G.initial], []⟩, [], hrule, rfl, rfl⟩
    · rw [ReachInv, hq] at hinv
      rcases hinv with ⟨hpos, hleft, hinpos, hout⟩
      have hne : 1 ≤ w.length := by
        by_contra hlt
        have hsym := inputSymbol_simFramed_right (G := G) (w := w) (c := c) (by omega)
        rw [hsym] at hinp
        cases hinp
      simp only [ReachInv, Action.apply, mkAct, SignType.cast, Option.toList_none, List.append_nil]
      refine ⟨hne, by omega, hleft, ?_, hout⟩
      rw [val_moveInputPos_pos (by have := simFramed_getElem G w; omega), hinpos]
  · simp only [MultiTapeNTM.Step, hq, simNTM, simTr] at hstep
    obtain ⟨act, rfl, rfl⟩ := hstep
    rw [ReachInv, hq] at hinv
    rcases hinv with ⟨hne, hpos, hleft, hinpos, hout⟩
    simp only [ReachInv, Action.apply, mkAct, SignType.cast, moveInputPos_signZero,
      Option.toList_none, List.append_nil]
    refine ⟨hne, 2, le_rfl, by omega, by omega, hinpos, ?_, ?_, fun i hi1 hi2 => by omega, hout⟩
    · rw [Function.update_of_ne (by omega)]; exact hleft
    · rw [hpos, Function.update_self]
  · simp only [MultiTapeNTM.Step, hq, simNTM, simTr] at hstep
    rw [ReachInv, hq] at hinv
    rcases hinv with ⟨hne, k, hk1, hk2, hpos, hinpos, hleft, hS, hpads, hout⟩
    obtain ⟨act, ⟨⟨a, hinp⟩, rfl⟩ | ⟨hinp, rfl⟩, rfl⟩ := hstep
    · have hklt : k < w.length + 1 := by
        by_contra hge
        have hkeq : k = w.length + 1 := by omega
        have hsym := inputSymbol_simFramed_right (G := G) (w := w) (c := c) (by omega)
        rw [hsym] at hinp
        cases hinp
      simp only [ReachInv, Action.apply, mkAct, SignType.cast, Option.toList_none, List.append_nil]
      refine ⟨hne, k + 1, by omega, by omega, by omega, ?_, ?_, ?_, ?_, hout⟩
      · rw [val_moveInputPos_pos (by have := simFramed_getElem G w; omega)]; omega
      · rw [Function.update_of_ne (by omega)]; exact hleft
      · rw [Function.update_of_ne (by omega)]; exact hS
      · intro i hi1 hi2
        by_cases hik : i = k
        · subst hik; rw [hpos, Function.update_self]
        · rw [Function.update_of_ne (by omega)]; exact hpads i hi1 (by omega)
    · have hkeq : k = w.length + 1 := by
        by_contra hne'
        have hlt : k - 1 < w.length := by omega
        have hsym := inputSymbol_simFramed_inner (G := G) (w := w) (c := c) (i := k - 1) hlt
          (by omega)
        rw [hsym] at hinp
        cases hinp
      simp only [ReachInv, Action.apply, mkAct, SignType.cast, moveInputPos_signZero,
        Option.toList_none, List.append_nil]
      refine ⟨hne, by omega, by omega, ⟨?_, ?_⟩, by omega, hout, [.nonterminal G.initial],
        ReflTransGen.refl, by simp; omega, fun i hi => ?_⟩
      · rw [Function.update_of_ne (by omega)]; exact hleft
      · rw [hpos, hkeq, Nat.cast_add, Nat.cast_one, Function.update_self]
      · have hi' : i < w.length := by simp at hi; omega
        rw [Function.update_of_ne (by omega)]
        cases i with
        | zero => simpa using hS
        | succ i' =>
          have : (1 + ((i' + 1 : ℕ) : ℤ)) = ((i' + 2 : ℕ) : ℤ) := by omega
          rw [this, hpads (i' + 2) (by omega) (by omega)]
          simp [List.getElem_cons_succ]

private theorem reachInv_step_seek {G : PhraseStructureGrammar T} {w : List T}
    {c c' : Cfg 1 (SimSym T G.NT) (SimState T G) (simFramed G w)}
    (hstep : (simNTM G).Step c c') (hinv : ReachInv G w c) (hq : c.state = some .seek) :
    ReachInv G w c' := by
  simp only [MultiTapeNTM.Step, hq, simNTM, simTr] at hstep
  rw [ReachInv, hq] at hinv
  rcases hinv with ⟨hne, hlo, hhi, hend, hinpos, hout, u, hder, htw⟩
  obtain ⟨act, htr, rfl⟩ := hstep
  rcases htr with ⟨hw, rfl⟩ | ⟨hw, rfl⟩ | ⟨hw, rfl | rfl⟩ | ⟨⟨s, hw⟩, r, h0, hlen, rfl⟩ | rfl
  · have hpos0 : c.workTapePos 0 = 0 := by
      rcases tapeWord_read_of_pos htw hend hlo hhi with ⟨h0, _⟩ | ⟨_, hR⟩ | ⟨idx, hidx, _, hget⟩
      · exact h0
      · change c.workTapes 0 (c.workTapePos 0) = _ at hw; rw [hR] at hw; cases hw
      · change c.workTapes 0 (c.workTapePos 0) = _ at hw
        rw [hget] at hw
        have hmem : SimSym.leftEnd ∈
            u.map SimSym.sym ++ List.replicate (w.length - u.length) .pad := by
          rw [← Option.some.inj hw]; exact List.getElem_mem _
        simp at hmem
    simp only [ReachInv, Action.apply, mkAct, SignType.cast, moveInputPos_signZero,
      Option.toList_none, List.append_nil]
    exact ⟨hne, by omega, by omega, hend, hinpos, hout, u, hder, htw⟩
  · have hposN : c.workTapePos 0 = w.length + 1 := by
      rcases tapeWord_read_of_pos htw hend hlo hhi with ⟨_, hL⟩ | ⟨hN, _⟩ | ⟨idx, hidx, _, hget⟩
      · change c.workTapes 0 (c.workTapePos 0) = _ at hw; rw [hL] at hw; cases hw
      · exact hN
      · change c.workTapes 0 (c.workTapePos 0) = _ at hw
        rw [hget] at hw
        have hmem : SimSym.rightEnd ∈
            u.map SimSym.sym ++ List.replicate (w.length - u.length) .pad := by
          rw [← Option.some.inj hw]; exact List.getElem_mem _
        simp at hmem
    simp only [ReachInv, Action.apply, mkAct, SignType.cast, moveInputPos_signZero,
      Option.toList_none, List.append_nil]
    exact ⟨hne, by omega, by omega, hend, hinpos, hout, u, hder, htw⟩
  · have hinner : 1 ≤ c.workTapePos 0 ∧ c.workTapePos 0 ≤ w.length := by
      rcases tapeWord_read_of_pos htw hend hlo hhi with ⟨_, hL⟩ | ⟨_, hR⟩ | ⟨idx, hidx, hpos, _⟩
      · simp only [Cfg.workTapeSymbols] at hw; rw [hL] at hw
        rcases hw with ⟨_, h⟩ | h <;> cases h
      · simp only [Cfg.workTapeSymbols] at hw; rw [hR] at hw
        rcases hw with ⟨_, h⟩ | h <;> cases h
      · omega
    simp only [ReachInv, Action.apply, mkAct, SignType.cast, moveInputPos_signZero,
      Option.toList_none, List.append_nil]
    exact ⟨hne, by omega, by omega, hend, hinpos, hout, u, hder, htw⟩
  · have hinner : 1 ≤ c.workTapePos 0 ∧ c.workTapePos 0 ≤ w.length := by
      rcases tapeWord_read_of_pos htw hend hlo hhi with ⟨_, hL⟩ | ⟨_, hR⟩ | ⟨idx, hidx, hpos, _⟩
      · simp only [Cfg.workTapeSymbols] at hw; rw [hL] at hw
        rcases hw with ⟨_, h⟩ | h <;> cases h
      · simp only [Cfg.workTapeSymbols] at hw; rw [hR] at hw
        rcases hw with ⟨_, h⟩ | h <;> cases h
      · omega
    simp only [ReachInv, Action.apply, mkAct, SignType.cast, moveInputPos_signZero,
      Option.toList_none, List.append_nil]
    exact ⟨hne, by omega, by omega, hend, hinpos, hout, u, hder, htw⟩
  · rcases tapeWord_read_of_pos htw hend hlo hhi with ⟨_, hL⟩ | ⟨_, hR⟩ | ⟨idx, hidx, hpos, hget⟩
    · change c.workTapes 0 (c.workTapePos 0) = _ at hw; rw [hL] at hw; cases hw
    · change c.workTapes 0 (c.workTapePos 0) = _ at hw; rw [hR] at hw; cases hw
    · change c.workTapes 0 (c.workTapePos 0) = _ at hw
      rw [hget] at hw
      have hidx_lt : idx < u.length := by
        by_contra hge
        have hpad : (u.map SimSym.sym ++ List.replicate (w.length - u.length) .pad)[idx]'(by
            rw [htw.1]; exact hidx) = .pad := by
          rw [List.getElem_append_right (by simp; omega)]
          simp
        rw [hpad] at hw
        cases hw
      simp only [ReachInv, Action.apply, mkAct, SignType.cast, add_zero, moveInputPos_signZero,
        Option.toList_none, List.append_nil]
      refine ⟨hne, hend, hinpos, hout, hlen, u.take idx, u.drop idx, w.length - u.length,
        ?_, ?_, ?_⟩
      · simpa using hder
      · simp [hpos, Nat.min_eq_left (Nat.le_of_lt hidx_lt)]
      · simpa using htw
  · simp only [ReachInv, Action.apply, mkAct, SignType.cast, add_zero, moveInputPos_signZero,
      Option.toList_none, List.append_nil]
    exact ⟨hne, hlo, hhi, hend, by omega, by omega, hout, u, hder, htw⟩

private theorem reachInv_step_matchRule {G : PhraseStructureGrammar T} {w : List T}
    {c c' : Cfg 1 (SimSym T G.NT) (SimState T G) (simFramed G w)}
    {r : Fin G.rules.length} {i : Fin (G.rules[r]).top.length}
    (hstep : (simNTM G).Step c c') (hinv : ReachInv G w c)
    (hq : c.state = some (.matchRule r i)) :
    ReachInv G w c' := by
  simp only [MultiTapeNTM.Step, hq, simNTM, simTr] at hstep
  rw [ReachInv, hq] at hinv
  rcases hinv with ⟨hne, hend, hinpos, hout, hlen, p, rest, k, hder, hpos, htw⟩
  obtain ⟨act, ⟨hlen', hw, rfl⟩, rfl⟩ := hstep
  have htopEq : (G.rules[r]).top.length = (G.rules[r.val]).top.length := rfl
  have hbotEq : (G.rules[r]).bottom.length = (G.rules[r.val]).bottom.length := rfl
  have hiBot : i.val < (G.rules[r]).bottom.length := lt_of_lt_of_le i.isLt hlen
  have hmin : min i.val (G.rules[r.val]).bottom.length = i.val :=
    Nat.min_eq_left (Nat.le_of_lt hiBot)
  have hlt_n : p.length + i.val < w.length := by
    by_contra hge
    have h1 := htw.1
    simp only [List.length_append, List.length_map, List.length_take, List.length_replicate,
      Fin.getElem_fin, hmin] at h1
    have heq : c.workTapePos 0 = w.length + 1 := by omega
    change c.workTapes 0 (c.workTapePos 0) = _ at hw
    rw [heq, hend.2] at hw
    cases hw
  have hread := tapeWord_get htw hlt_n
  rw [Nat.cast_add] at hread
  change c.workTapes 0 (c.workTapePos 0) = _ at hw
  rw [hpos, hread] at hw
  rcases rest with _ | ⟨x, rest'⟩
  · have hpad : ((p ++ (G.rules[r]).bottom.take i.val ++ []).map SimSym.sym ++
        List.replicate k SimSym.pad)[p.length + i.val]'(by
        rw [htw.1]; exact hlt_n) = .pad := by
      rw [List.getElem_append_right (by simp [hmin])]
      simp
    rw [hpad] at hw
    cases hw
  · have hget : ((p ++ (G.rules[r]).bottom.take i.val ++ x :: rest').map SimSym.sym ++
        List.replicate k SimSym.pad)[p.length + i.val]'(by rw [htw.1]; exact hlt_n) = .sym x := by
      rw [List.getElem_append_left (by simp [hmin]), List.getElem_map,
        List.getElem_append_right (by simp [hmin])]
      simp [hmin]
    rw [hget] at hw
    have hx : x = (G.rules[r]).top[i] := by injection hw with h1; injection h1
    subst x
    have hset := tapeWord_set htw hlt_n (.sym ((G.rules[r]).bottom[i.val]'hiBot))
    have hlistEq : ((p ++ (G.rules[r]).bottom.take i.val ++
          (G.rules[r]).top[i] :: rest').map SimSym.sym ++
        List.replicate k SimSym.pad).set (p.length + i.val)
          (.sym ((G.rules[r]).bottom[i.val]'hiBot)) =
        (p ++ (G.rules[r]).bottom.take (i.val + 1) ++ rest').map SimSym.sym ++
          List.replicate k SimSym.pad := by
      have h1 : ((p ++ (G.rules[r]).bottom.take i.val ++
            (G.rules[r]).top[i] :: rest').map SimSym.sym ++
          List.replicate k SimSym.pad) =
          (p ++ (G.rules[r]).bottom.take i.val).map SimSym.sym ++ .sym (G.rules[r]).top[i] ::
            (rest'.map SimSym.sym ++ List.replicate k SimSym.pad) := by
        simp [List.append_assoc]
      rw [h1, show p.length + i.val =
          ((p ++ (G.rules[r]).bottom.take i.val).map SimSym.sym).length by simp [hmin],
        list_set_append_cons, list_take_succ_eq_append (G.rules[r]).bottom hiBot]
      simp only [List.map_append, List.map_cons, List.append_assoc,
        List.cons_append, List.nil_append]
    rw [hlistEq] at hset
    have hderNext : G.Derives [.nonterminal G.initial]
        (p ++ (G.rules[r]).top.take (i.val + 1) ++ rest') := by
      rw [list_take_succ_eq_append (G.rules[r]).top i.isLt]
      simp only [List.append_assoc, List.singleton_append] at hder ⊢
      exact hder
    have hend' := endmarked_update_inner hend hlt_n (some (.sym ((G.rules[r]).bottom[i.val]'hiBot)))
    rw [Nat.cast_add] at hset hend'
    simp only [ReachInv, Action.apply, mkAct, SignType.cast, moveInputPos_signZero,
      Option.toList_none, List.append_nil, hpos]
    unfold nextAfterMatch
    split_ifs with hi hδ
    · exact ⟨hne, hend', hinpos, hout, hlen, p, rest', k, hderNext, by dsimp only; omega, hset⟩
    · have hiEq : i.val + 1 = (G.rules[r]).top.length := by have := i.isLt; omega
      rw [hiEq, List.take_length] at hderNext
      have hderBot : G.Derives [.nonterminal G.initial] (p ++ (G.rules[r]).bottom ++ rest') :=
        hderNext.tail ⟨p, G.rules[r], rest', List.getElem_mem _, rfl, rfl⟩
      rw [hiEq] at hset
      exact ⟨hne, hend', hinpos, hout, hlen, p, rest', k, hderBot, by dsimp only; omega,
        by simpa using hset⟩
    · have hiEq : i.val + 1 = (G.rules[r]).top.length := by have := i.isLt; omega
      have hlenEq : (G.rules[r]).bottom.length = (G.rules[r]).top.length := by omega
      rw [hiEq, List.take_length] at hderNext
      have hderBot : G.Derives [.nonterminal G.initial] (p ++ (G.rules[r]).bottom ++ rest') :=
        hderNext.tail ⟨p, G.rules[r], rest', List.getElem_mem _, rfl, rfl⟩
      have htake : (G.rules[r]).bottom.take (i.val + 1) = (G.rules[r]).bottom := by
        rw [hiEq, ← hlenEq, List.take_length]
      rw [htake] at hset
      have hk : k = w.length - (p ++ (G.rules[r]).bottom ++ rest').length := by
        have := hset.1
        simp only [List.length_append, List.length_map, List.length_replicate] at this ⊢
        omega
      rw [hk] at hset
      exact ⟨hne, by omega, by omega, hend', hinpos, hout,
        p ++ (G.rules[r]).bottom ++ rest', hderBot, hset⟩

private theorem reachInv_step_insert {G : PhraseStructureGrammar T} {w : List T}
    {c c' : Cfg 1 (SimSym T G.NT) (SimState T G) (simFramed G w)}
    {r : Fin G.rules.length}
    {j : Fin ((G.rules[r]).bottom.length - (G.rules[r]).top.length)}
    (hstep : (simNTM G).Step c c') (hinv : ReachInv G w c)
    (hq : c.state = some (.insertSym r j)) :
    ReachInv G w c' := by
  simp only [MultiTapeNTM.Step, hq, simNTM, simTr] at hstep
  rw [ReachInv, hq] at hinv
  rcases hinv with ⟨hne, hend, hinpos, hout, hlen, p, s, k, hder, hpos, htw⟩
  have htopEq : (G.rules[r]).top.length = (G.rules[r.val]).top.length := rfl
  have hbotEq : (G.rules[r]).bottom.length = (G.rules[r.val]).bottom.length := rfl
  have hidx : (G.rules[r]).top.length + j.val < (G.rules[r]).bottom.length := by
    have := j.isLt; omega
  let b := (G.rules[r]).bottom[(G.rules[r]).top.length + j.val]'hidx
  have hmin : min ((G.rules[r.val]).top.length + j.val) (G.rules[r.val]).bottom.length =
      (G.rules[r.val]).top.length + j.val :=
    Nat.min_eq_left (Nat.le_of_lt hidx)
  have hread_of : ∀ {v : SimSym T G.NT}, v ≠ .rightEnd →
      c.workTapeSymbols 0 = some v →
      ∃ hlt_n : p.length + (G.rules[r]).top.length + j.val < w.length,
        ((p ++ (G.rules[r]).bottom.take ((G.rules[r]).top.length + j.val) ++ s).map SimSym.sym ++
          List.replicate k SimSym.pad)[p.length + (G.rules[r]).top.length + j.val]'(by
            rw [htw.1]; exact hlt_n) = v := by
    intro v hne_r hw
    have hlt_n : p.length + (G.rules[r]).top.length + j.val < w.length := by
      by_contra hge
      have h1 := htw.1
      simp only [List.length_append, List.length_map, List.length_take, List.length_replicate,
        Fin.getElem_fin, hmin] at h1
      have heq : c.workTapePos 0 = w.length + 1 := by omega
      change c.workTapes 0 (c.workTapePos 0) = _ at hw
      rw [heq, hend.2] at hw
      exact hne_r (Option.some.inj hw).symm
    have hread := tapeWord_get htw hlt_n
    rw [Nat.cast_add, Nat.cast_add] at hread
    change c.workTapes 0 (c.workTapePos 0) = _ at hw
    rw [hpos, hread] at hw
    exact ⟨hlt_n, Option.some.inj hw⟩
  obtain ⟨act, ⟨hw, rfl⟩ | ⟨old, hw, rfl⟩, rfl⟩ := hstep
  · obtain ⟨hlt_n, hw⟩ := hread_of (by simp) hw
    rcases s with _ | ⟨x, xs⟩
    · have hkPos : 0 < k := by
        have h1 := htw.1
        simp only [List.length_append, List.length_map, List.length_take, List.length_nil,
          List.length_replicate, Fin.getElem_fin, hmin] at h1
        omega
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkPos)
      have hset := tapeWord_set htw hlt_n (.sym b)
      have hlistEq : ((p ++ (G.rules[r]).bottom.take ((G.rules[r]).top.length + j.val) ++
            []).map SimSym.sym ++ List.replicate (k' + 1) SimSym.pad).set
          (p.length + (G.rules[r]).top.length + j.val) (.sym b) =
          (p ++ (G.rules[r]).bottom.take ((G.rules[r]).top.length + j.val + 1) ++
            []).map SimSym.sym ++ List.replicate k' SimSym.pad := by
        have h1 : (p ++ (G.rules[r]).bottom.take ((G.rules[r]).top.length + j.val) ++
              []).map SimSym.sym ++ List.replicate (k' + 1) SimSym.pad =
            (p ++ (G.rules[r]).bottom.take ((G.rules[r]).top.length + j.val)).map SimSym.sym ++
              .pad :: List.replicate k' SimSym.pad := by
          simp [List.replicate_succ]
        rw [h1, show p.length + (G.rules[r]).top.length + j.val =
            ((p ++ (G.rules[r]).bottom.take ((G.rules[r]).top.length + j.val)).map
              SimSym.sym).length by simp [hmin, Nat.add_assoc],
          list_set_append_cons, list_take_succ_eq_append (G.rules[r]).bottom hidx]
        simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
          List.cons_append, List.nil_append, b]
      rw [hlistEq] at hset
      have hend' := endmarked_update_inner hend hlt_n (some (.sym b))
      rw [Nat.cast_add, Nat.cast_add] at hset hend'
      simp only [ReachInv, Action.apply, mkAct, SignType.cast, moveInputPos_signZero,
        Option.toList_none, List.append_nil, hpos]
      unfold nextAfterInsert
      split_ifs with hj
      · exact ⟨hne, hend', hinpos, hout, hlen, p, [], k', hder, by dsimp only; omega, by
          dsimp only; rw [← Nat.add_assoc]; exact hset⟩
      · have hjEq : (G.rules[r]).top.length + j.val + 1 = (G.rules[r]).bottom.length := by
          have := j.isLt; omega
        have htake : (G.rules[r]).bottom.take ((G.rules[r]).top.length + j.val + 1) =
            (G.rules[r]).bottom := by
          rw [hjEq, List.take_length]
        rw [htake] at hset
        have hk' : k' = w.length - (p ++ (G.rules[r]).bottom ++ []).length := by
          have := hset.1
          simp only [List.length_append, List.length_map, List.length_replicate] at this ⊢
          omega
        rw [hk'] at hset
        exact ⟨hne, by omega, by omega, hend', hinpos, hout,
          p ++ (G.rules[r]).bottom ++ [], hder, hset⟩
    · have hget : ((p ++ (G.rules[r]).bottom.take ((G.rules[r]).top.length + j.val) ++
            x :: xs).map SimSym.sym ++ List.replicate k SimSym.pad)[
          p.length + (G.rules[r]).top.length + j.val]'(by rw [htw.1]; exact hlt_n) = .sym x := by
        rw [List.getElem_append_left (by simp [hmin]; omega), List.getElem_map,
          List.getElem_append_right (by simp [hmin]; omega)]
        simp [hmin, Nat.add_assoc]
      rw [hget] at hw
      cases hw
  · obtain ⟨hlt_n, hw⟩ := hread_of (by simp) hw
    rcases s with _ | ⟨x, s'⟩
    · have hpad : ((p ++ (G.rules[r]).bottom.take ((G.rules[r]).top.length + j.val) ++
            []).map SimSym.sym ++ List.replicate k SimSym.pad)[
          p.length + (G.rules[r]).top.length + j.val]'(by rw [htw.1]; exact hlt_n) = .pad := by
        rw [List.getElem_append_right (by simp [hmin]; omega)]
        simp
      rw [hpad] at hw
      cases hw
    · have hget : ((p ++ (G.rules[r]).bottom.take ((G.rules[r]).top.length + j.val) ++
            x :: s').map SimSym.sym ++ List.replicate k SimSym.pad)[
          p.length + (G.rules[r]).top.length + j.val]'(by rw [htw.1]; exact hlt_n) = .sym x := by
        rw [List.getElem_append_left (by simp [hmin]; omega), List.getElem_map,
          List.getElem_append_right (by simp [hmin]; omega)]
        simp [hmin, Nat.add_assoc]
      rw [hget] at hw
      cases hw
      have hset := tapeWord_set htw hlt_n (.marked b)
      have hlistEq : ((p ++ (G.rules[r]).bottom.take ((G.rules[r]).top.length + j.val) ++
            old :: s').map SimSym.sym ++ List.replicate k SimSym.pad).set
          (p.length + (G.rules[r]).top.length + j.val) (.marked b) =
          (p ++ (G.rules[r]).bottom.take ((G.rules[r]).top.length + j.val)).map SimSym.sym ++
            [SimSym.marked b] ++ ([] ++ s').map SimSym.sym ++ List.replicate k SimSym.pad := by
        have h1 : (p ++ (G.rules[r]).bottom.take ((G.rules[r]).top.length + j.val) ++
              old :: s').map SimSym.sym ++ List.replicate k SimSym.pad =
            (p ++ (G.rules[r]).bottom.take ((G.rules[r]).top.length + j.val)).map SimSym.sym ++
              .sym old :: (s'.map SimSym.sym ++ List.replicate k SimSym.pad) := by
          simp [List.append_assoc]
        rw [h1, show p.length + (G.rules[r]).top.length + j.val =
            ((p ++ (G.rules[r]).bottom.take ((G.rules[r]).top.length + j.val)).map
              SimSym.sym).length by simp [hmin, Nat.add_assoc],
          list_set_append_cons]
        simp [List.append_assoc]
      rw [hlistEq] at hset
      have hend' := endmarked_update_inner hend hlt_n (some (.marked b))
      rw [Nat.cast_add, Nat.cast_add] at hset hend'
      simp only [ReachInv, Action.apply, mkAct, SignType.cast, moveInputPos_signZero,
        Option.toList_none, List.append_nil, hpos]
      exact ⟨hne, hend', hinpos, hout, hlen, p, [], s', k, by simpa using hder,
        by simp only [List.length_nil, Fin.getElem_fin]; omega, hset⟩

private theorem reachInv_step_shiftRight {G : PhraseStructureGrammar T} {w : List T}
    {c c' : Cfg 1 (SimSym T G.NT) (SimState T G) (simFramed G w)}
    {r : Fin G.rules.length}
    {j : Fin ((G.rules[r]).bottom.length - (G.rules[r]).top.length)}
    {carry : Symbol T G.NT}
    (hstep : (simNTM G).Step c c') (hinv : ReachInv G w c)
    (hq : c.state = some (.shiftRight r j carry)) :
    ReachInv G w c' := by
  simp only [MultiTapeNTM.Step, hq, simNTM, simTr] at hstep
  rw [ReachInv, hq] at hinv
  rcases hinv with ⟨hne, hend, hinpos, hout, hlen, p, s₁, s₂, k, hder, hpos, htw⟩
  have htopEq : (G.rules[r]).top.length = (G.rules[r.val]).top.length := rfl
  have hbotEq : (G.rules[r]).bottom.length = (G.rules[r.val]).bottom.length := rfl
  have hidx : (G.rules[r]).top.length + j.val < (G.rules[r]).bottom.length := by
    have := j.isLt; omega
  let b := (G.rules[r]).bottom[(G.rules[r]).top.length + j.val]'hidx
  have hmin : min ((G.rules[r.val]).top.length + j.val) (G.rules[r.val]).bottom.length =
      (G.rules[r.val]).top.length + j.val :=
    Nat.min_eq_left (Nat.le_of_lt hidx)
  let pref := (p ++ (G.rules[r]).bottom.take ((G.rules[r]).top.length + j.val)).map SimSym.sym ++
    [SimSym.marked b] ++ s₁.map SimSym.sym
  have hprefLen : pref.length =
      p.length + (G.rules[r]).top.length + j.val + 1 + s₁.length := by
    simp [pref, hmin]
    omega
  have hlt_n : pref.length < w.length := by
    by_contra hge
    have h1 := htw.1
    simp only [List.length_append, List.length_map, List.length_take, List.length_singleton,
      List.length_replicate, Fin.getElem_fin, hmin] at h1
    have heq : c.workTapePos 0 = w.length + 1 := by omega
    obtain ⟨act, ⟨_, hw, _⟩ | ⟨hw, _⟩, _⟩ := hstep <;>
      · change c.workTapes 0 (c.workTapePos 0) = _ at hw
        rw [heq, hend.2] at hw; cases hw
  have hposP : c.workTapePos 0 = 1 + (pref.length : ℤ) := by omega
  have htw' : TapeWord (c.workTapes 0) w.length
      (pref ++ s₂.map SimSym.sym ++ List.replicate k SimSym.pad) := by
    simpa [pref, b, List.append_assoc] using htw
  obtain ⟨act, ⟨next, hw, rfl⟩ | ⟨hw, rfl⟩, rfl⟩ := hstep
  · change c.workTapes 0 (c.workTapePos 0) = _ at hw
    rw [hposP, tapeWord_get htw' hlt_n] at hw
    rcases s₂ with _ | ⟨x, s₂'⟩
    · have hpad : (pref ++ [].map SimSym.sym ++ List.replicate k SimSym.pad)[pref.length]'(by
          rw [htw'.1]; exact hlt_n) = .pad := by
        rw [List.getElem_append_right (by simp)]
        simp
      rw [hpad] at hw
      cases hw
    · have hget : (pref ++ (x :: s₂').map SimSym.sym ++
          List.replicate k SimSym.pad)[pref.length]'(by rw [htw'.1]; exact hlt_n) = .sym x := by
        rw [List.getElem_append_left (by simp), List.getElem_append_right le_rfl]
        simp
      rw [hget] at hw
      have hx : x = next := by injection hw with h1; injection h1
      subst x
      have hset := tapeWord_set htw' hlt_n (.sym carry)
      have hlistEq : (pref ++ (next :: s₂').map SimSym.sym ++ List.replicate k SimSym.pad).set
          pref.length (.sym carry) =
          (p ++ (G.rules[r]).bottom.take ((G.rules[r]).top.length + j.val)).map SimSym.sym ++
            [SimSym.marked b] ++ ((s₁ ++ [carry]) ++ s₂').map SimSym.sym ++
            List.replicate k SimSym.pad := by
        have h1 : pref ++ (next :: s₂').map SimSym.sym ++ List.replicate k SimSym.pad =
            pref ++ .sym next :: (s₂'.map SimSym.sym ++ List.replicate k SimSym.pad) := by
          simp [List.append_assoc]
        rw [h1, list_set_append_cons]
        simp [pref, List.append_assoc]
      rw [hlistEq] at hset
      have hend' := endmarked_update_inner hend hlt_n (some (.sym carry))
      simp only [ReachInv, Action.apply, mkAct, SignType.cast, moveInputPos_signZero,
        Option.toList_none, List.append_nil, hposP]
      refine ⟨hne, hend', hinpos, hout, hlen, p, s₁ ++ [carry], s₂', k, ?_, ?_, hset⟩
      · simpa [List.append_assoc] using hder
      · simp [hprefLen]; omega
  · change c.workTapes 0 (c.workTapePos 0) = _ at hw
    rw [hposP, tapeWord_get htw' hlt_n] at hw
    rcases s₂ with _ | ⟨x, s₂'⟩
    · have hkPos : 0 < k := by
        have h1 := htw'.1; simp at h1; omega
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkPos)
      have hset := tapeWord_set htw' hlt_n (.sym carry)
      have hlistEq : (pref ++ [].map SimSym.sym ++ List.replicate (k' + 1) SimSym.pad).set
          pref.length (.sym carry) =
          (p ++ (G.rules[r]).bottom.take ((G.rules[r]).top.length + j.val)).map SimSym.sym ++
            [SimSym.marked b] ++ (s₁ ++ [carry]).map SimSym.sym ++
            List.replicate k' SimSym.pad := by
        have h1 : pref ++ [].map SimSym.sym ++ List.replicate (k' + 1) SimSym.pad =
            pref ++ .pad :: List.replicate k' SimSym.pad := by
          simp [List.replicate_succ]
        rw [h1, list_set_append_cons]
        simp [pref, List.append_assoc]
      rw [hlistEq] at hset
      have hend' := endmarked_update_inner hend hlt_n (some (.sym carry))
      simp only [ReachInv, Action.apply, mkAct, SignType.cast, moveInputPos_signZero,
        Option.toList_none, List.append_nil, hposP]
      refine ⟨hne, hend', hinpos, hout, hlen, p, s₁ ++ [carry], k', ?_, by omega, by omega, hset⟩
      simpa [List.append_assoc] using hder
    · have hget : (pref ++ (x :: s₂').map SimSym.sym ++
          List.replicate k SimSym.pad)[pref.length]'(by rw [htw'.1]; exact hlt_n) = .sym x := by
        rw [List.getElem_append_left (by simp), List.getElem_append_right le_rfl]
        simp
      rw [hget] at hw
      cases hw

private theorem reachInv_step_shiftRewind {G : PhraseStructureGrammar T} {w : List T}
    {c c' : Cfg 1 (SimSym T G.NT) (SimState T G) (simFramed G w)}
    {r : Fin G.rules.length}
    {j : Fin ((G.rules[r]).bottom.length - (G.rules[r]).top.length)}
    (hstep : (simNTM G).Step c c') (hinv : ReachInv G w c)
    (hq : c.state = some (.shiftRewind r j)) :
    ReachInv G w c' := by
  simp only [MultiTapeNTM.Step, hq, simNTM, simTr] at hstep
  rw [ReachInv, hq] at hinv
  rcases hinv with ⟨hne, hend, hinpos, hout, hlen, p, s, k, hder, hlo, hhi, htw⟩
  have htopEq : (G.rules[r]).top.length = (G.rules[r.val]).top.length := rfl
  have hbotEq : (G.rules[r]).bottom.length = (G.rules[r.val]).bottom.length := rfl
  have hidx : (G.rules[r]).top.length + j.val < (G.rules[r]).bottom.length := by
    have := j.isLt; omega
  let b := (G.rules[r]).bottom[(G.rules[r]).top.length + j.val]'hidx
  let markIdx := p.length + (G.rules[r]).top.length + j.val
  have hmin : min ((G.rules[r.val]).top.length + j.val) (G.rules[r.val]).bottom.length =
      (G.rules[r.val]).top.length + j.val :=
    Nat.min_eq_left (Nat.le_of_lt hidx)
  have hprefLen :
      ((p ++ (G.rules[r]).bottom.take ((G.rules[r]).top.length + j.val)).map SimSym.sym).length =
        markIdx := by
    simp [markIdx, hmin, Nat.add_assoc]
  have hcurIdx : (c.workTapePos 0 - 1).toNat < w.length := by omega
  have hposEq : c.workTapePos 0 = 1 + ((c.workTapePos 0 - 1).toNat : ℤ) := by omega
  have hread := tapeWord_get htw hcurIdx
  rw [← hposEq] at hread
  obtain ⟨act, ⟨hw, rfl⟩ | ⟨b', hw, rfl⟩, rfl⟩ := hstep
  · have hneMark : c.workTapePos 0 ≠ 1 + (markIdx : ℤ) := by
      intro heq
      have hidxEq : (c.workTapePos 0 - 1).toNat = markIdx := by omega
      simp only [Cfg.workTapeSymbols] at hw
      rw [hread] at hw
      have hget : ((p ++ (G.rules[r]).bottom.take ((G.rules[r]).top.length + j.val)).map
            SimSym.sym ++ [SimSym.marked b] ++ s.map SimSym.sym ++
            List.replicate k SimSym.pad)[(c.workTapePos 0 - 1).toNat]'(by
              rw [htw.1]; exact hcurIdx) = .marked b := by
        simp only [hidxEq]
        rw [List.getElem_append_left (by simp [hmin, markIdx]; omega),
          List.getElem_append_left (by simp [hmin, markIdx]; omega),
          List.getElem_append_right (by rw [hprefLen])]
        simp
      rw [hget] at hw
      rcases hw with ⟨_, h⟩ | h <;> cases h
    simp only [ReachInv, Action.apply, mkAct, SignType.cast, moveInputPos_signZero,
      Option.toList_none, List.append_nil]
    exact ⟨hne, hend, hinpos, hout, hlen, p, s, k, hder, by omega, by omega, htw⟩
  · have heqMark : (c.workTapePos 0 - 1).toNat = markIdx := by
      by_contra hne'
      have hgt : markIdx < (c.workTapePos 0 - 1).toNat := by omega
      change c.workTapes 0 (c.workTapePos 0) = _ at hw
      rw [hread] at hw
      have hmem : SimSym.marked b' ∈ s.map SimSym.sym ++ List.replicate k SimSym.pad := by
        have hget : ((p ++ (G.rules[r]).bottom.take ((G.rules[r]).top.length + j.val)).map
              SimSym.sym ++ [SimSym.marked b] ++ s.map SimSym.sym ++
              List.replicate k SimSym.pad)[(c.workTapePos 0 - 1).toNat]'(by
                rw [htw.1]; exact hcurIdx) ∈
            s.map SimSym.sym ++ List.replicate k SimSym.pad := by
          by_cases hltS : (c.workTapePos 0 - 1).toNat < markIdx + 1 + s.length
          · rw [List.getElem_append_left (by simp [hmin]; omega),
              List.getElem_append_right (by simp [hmin]; omega)]
            exact List.mem_append_left _ (List.getElem_mem _)
          · rw [List.getElem_append_right (by simp [hmin]; omega)]
            exact List.mem_append_right _ (List.getElem_mem _)
        rwa [Option.some.inj hw] at hget
      simp at hmem
    have hb' : b' = b := by
      change c.workTapes 0 (c.workTapePos 0) = _ at hw
      rw [hread] at hw
      have hget : ((p ++ (G.rules[r]).bottom.take ((G.rules[r]).top.length + j.val)).map
            SimSym.sym ++ [SimSym.marked b] ++ s.map SimSym.sym ++
            List.replicate k SimSym.pad)[(c.workTapePos 0 - 1).toNat]'(by
              rw [htw.1]; exact hcurIdx) = .marked b := by
        simp only [heqMark]
        rw [List.getElem_append_left (by simp [hmin, markIdx]; omega),
          List.getElem_append_left (by simp [hmin, markIdx]; omega),
          List.getElem_append_right (by rw [hprefLen])]
        simp
      rw [hget] at hw
      injection hw with h1; injection h1 with h2; exact h2.symm
    subst b'
    have hposM : c.workTapePos 0 = 1 + (markIdx : ℤ) := by omega
    have hmarkLt : markIdx < w.length := by omega
    have hset := tapeWord_set htw hmarkLt (.sym b)
    have hlistEq : ((p ++ (G.rules[r]).bottom.take ((G.rules[r]).top.length + j.val)).map
          SimSym.sym ++ [SimSym.marked b] ++ s.map SimSym.sym ++
          List.replicate k SimSym.pad).set markIdx (.sym b) =
        (p ++ (G.rules[r]).bottom.take ((G.rules[r]).top.length + j.val + 1) ++ s).map SimSym.sym ++
          List.replicate k SimSym.pad := by
      have h1 : (p ++ (G.rules[r]).bottom.take ((G.rules[r]).top.length + j.val)).map SimSym.sym ++
            [SimSym.marked b] ++ s.map SimSym.sym ++ List.replicate k SimSym.pad =
          (p ++ (G.rules[r]).bottom.take ((G.rules[r]).top.length + j.val)).map SimSym.sym ++
            SimSym.marked b :: (s.map SimSym.sym ++ List.replicate k SimSym.pad) := by
        simp [List.append_assoc]
      rw [h1, ← hprefLen, list_set_append_cons, list_take_succ_eq_append (G.rules[r]).bottom hidx]
      simp only [List.map_append, List.map_cons, List.append_assoc,
        List.cons_append, List.nil_append, b]
    rw [hlistEq] at hset
    have hend' := endmarked_update_inner hend hmarkLt (some (.sym b))
    simp only [ReachInv, Action.apply, mkAct, SignType.cast, moveInputPos_signZero,
      Option.toList_none, List.append_nil, hposM]
    unfold nextAfterInsert
    split_ifs with hj
    · exact ⟨hne, hend', hinpos, hout, hlen, p, s, k, hder, by dsimp only; omega, by
        dsimp only; rw [← Nat.add_assoc]; exact hset⟩
    · have hjEq : (G.rules[r]).top.length + j.val + 1 = (G.rules[r]).bottom.length := by
        have := j.isLt; omega
      have htake : (G.rules[r]).bottom.take ((G.rules[r]).top.length + j.val + 1) =
          (G.rules[r]).bottom := by
        rw [hjEq, List.take_length]
      rw [htake] at hset
      have hk : k = w.length - (p ++ (G.rules[r]).bottom ++ s).length := by
        have := hset.1
        simp only [List.length_append, List.length_map, List.length_replicate] at this ⊢
        omega
      rw [hk] at hset
      exact ⟨hne, by omega, by omega, hend', hinpos, hout,
        p ++ (G.rules[r]).bottom ++ s, hder, hset⟩

private theorem reachInv_step_verify {G : PhraseStructureGrammar T} {w : List T}
    {c c' : Cfg 1 (SimSym T G.NT) (SimState T G) (simFramed G w)}
    (hstep : (simNTM G).Step c c') (hinv : ReachInv G w c)
    (hq : c.state = some .verifyRewind ∨ c.state = some .verifyScan) :
    ReachInv G w c' := by
  rcases hq with hq | hq
  · simp only [MultiTapeNTM.Step, hq, simNTM, simTr] at hstep
    rw [ReachInv, hq] at hinv
    rcases hinv with ⟨hne, hlo, hhi, hend, hinLo, hinHi, hout, u, hder, htw⟩
    obtain ⟨act, htr, rfl⟩ := hstep
    have hposZeroOfLeft : c.workTapeSymbols 0 = some .leftEnd → c.workTapePos 0 = 0 := by
      intro hw
      rcases tapeWord_read_of_pos htw hend hlo hhi with ⟨h0, _⟩ | ⟨_, hR⟩ | ⟨idx, _, _, hget⟩
      · exact h0
      · change c.workTapes 0 (c.workTapePos 0) = _ at hw; rw [hR] at hw; cases hw
      · change c.workTapes 0 (c.workTapePos 0) = _ at hw; rw [hget] at hw
        have hmem : SimSym.leftEnd ∈
            u.map SimSym.sym ++ List.replicate (w.length - u.length) .pad := by
          rw [← Option.some.inj hw]; exact List.getElem_mem _
        simp at hmem
    have hinOneOfLeft : c.inputSymbol = some .leftEnd → c.inputPos.val = 1 := by
      intro hinp
      by_contra hne1
      by_cases hR : c.inputPos.val = w.length + 2
      · rw [inputSymbol_simFramed_right hR] at hinp; cases hinp
      · have hlt : c.inputPos.val - 2 < w.length := by omega
        rw [inputSymbol_simFramed_inner hlt (by omega)] at hinp; cases hinp
    rcases htr with ⟨hinp, hw, rfl⟩ | ⟨hinp, hw, _, rfl⟩ | ⟨hinp, hw, rfl⟩ | ⟨hinp, hw, _, rfl⟩
    · have h0 := hposZeroOfLeft hw
      have h1 := hinOneOfLeft hinp
      simp only [ReachInv, Action.apply, mkAct, SignType.cast, Option.toList_none, List.append_nil]
      refine ⟨hne, hend, hout, 0, u, Nat.zero_le _, by omega, ?_, hder, htw, fun i hi => by omega⟩
      rw [val_moveInputPos_pos (by have := simFramed_getElem G w; omega), h1]
    · have hposPos : 0 < c.workTapePos 0 := by
        by_contra hle; apply hw; change c.workTapes 0 _ = _
        have h0 : c.workTapePos 0 = 0 := by omega
        rw [h0, hend.1]
      have hinGt : 1 < c.inputPos.val := by
        by_contra hle; apply hinp
        exact inputSymbol_simFramed_zero (by omega)
      simp only [ReachInv, Action.apply, mkAct, SignType.cast, Option.toList_none, List.append_nil]
      refine ⟨hne, by omega, by omega, hend, ?_, ?_, hout, u, hder, htw⟩
      · rw [val_moveInputPos_neg (by omega)]; omega
      · rw [val_moveInputPos_neg (by omega)]; omega
    · have h0 := hposZeroOfLeft hw
      have hinGt : 1 < c.inputPos.val := by
        by_contra hle; apply hinp
        exact inputSymbol_simFramed_zero (by omega)
      simp only [ReachInv, Action.apply, mkAct, SignType.cast, Option.toList_none, List.append_nil]
      refine ⟨hne, by omega, by omega, hend, ?_, ?_, hout, u, hder, htw⟩
      · rw [val_moveInputPos_neg (by omega)]; omega
      · rw [val_moveInputPos_neg (by omega)]; omega
    · have hposPos : 0 < c.workTapePos 0 := by
        by_contra hle; apply hw; change c.workTapes 0 _ = _
        have h0 : c.workTapePos 0 = 0 := by omega
        rw [h0, hend.1]
      simp only [ReachInv, Action.apply, mkAct, SignType.cast, moveInputPos_signZero,
        Option.toList_none, List.append_nil]
      exact ⟨hne, by omega, by omega, hend, hinLo, hinHi, hout, u, hder, htw⟩
  · simp only [MultiTapeNTM.Step, hq, simNTM, simTr] at hstep
    rw [ReachInv, hq] at hinv
    rcases hinv with ⟨hne, hend, hout, m, u, hm, hpos, hinpos, hder, htw, hmatch⟩
    obtain ⟨act, ⟨a, hinp, hw, rfl⟩ | ⟨hinp, hw, rfl⟩, rfl⟩ := hstep
    · have hmlt : m < w.length := by
        by_contra hge
        have hmeq : m = w.length := by omega
        rw [inputSymbol_simFramed_right (by omega)] at hinp
        cases hinp
      have ha : a = w[m]'hmlt := by
        rw [inputSymbol_simFramed_inner hmlt hinpos] at hinp
        injection hinp with h1; injection h1 with h2; injection h2 with h3; exact h3.symm
      subst ha
      have hread := tapeWord_get htw hmlt
      change c.workTapes 0 (c.workTapePos 0) = _ at hw
      rw [hpos, hread] at hw
      simp only [ReachInv, Action.apply, mkAct, SignType.cast, Option.toList_none, List.append_nil]
      refine ⟨hne, hend, hout, m + 1, u, by omega, by omega, ?_, hder, htw, fun i hi => ?_⟩
      · rw [val_moveInputPos_pos (by have := simFramed_getElem G w; omega)]; omega
      · by_cases him : i = m
        · subst him
          rw [List.getElem?_eq_getElem (by rw [htw.1]; exact hmlt)]
          exact hw
        · exact hmatch i (by omega)
    · have hmeq : m = w.length := by
        by_contra hne'
        have hmlt : m < w.length := by omega
        rw [inputSymbol_simFramed_inner hmlt hinpos] at hinp
        cases hinp
      subst hmeq
      simp only [ReachInv, Action.apply, mkAct, SignType.cast, add_zero, moveInputPos_signZero,
        Option.toList_some, hout, List.nil_append]
      refine ⟨by omega, by omega, fun _ => ?_⟩
      have hxsEq : u.map SimSym.sym ++ List.replicate (w.length - u.length) .pad =
          (w.map Symbol.terminal).map SimSym.sym := by
        apply List.ext_getElem (by rw [htw.1]; simp)
        intro i hi1 hi2
        have hiw : i < w.length := by simpa using hi2
        have hmi := hmatch i hiw
        rw [List.getElem?_eq_getElem hi1] at hmi
        simpa using Option.some.inj hmi
      have hulen : u.length = w.length := by
        by_contra hne'
        have hle : u.length ≤ w.length := by have := htw.1; simp at this; omega
        have hlt : u.length < w.length := by omega
        have h1 := congrArg (·[u.length]?) hxsEq
        rw [List.getElem?_append_right (by simp), List.getElem?_replicate] at h1
        rw [List.getElem?_eq_getElem
          (by simp only [List.map_map, List.length_map]; exact hlt)] at h1
        simp [show 0 < w.length - u.length by omega] at h1
      rw [hulen, Nat.sub_self, List.replicate_zero, List.append_nil] at hxsEq
      have huEq : u = w.map Symbol.terminal :=
        List.map_injective_iff.mpr (fun _ _ h => by cases h; rfl) hxsEq
      change G.Derives [.nonterminal G.initial] (w.map Symbol.terminal)
      exact huEq ▸ hder

private theorem reachInv_step {G : PhraseStructureGrammar T} {w : List T}
    {c c' : Cfg 1 (SimSym T G.NT) (SimState T G) (simFramed G w)}
    (hstep : (simNTM G).Step c c') (hinv : ReachInv G w c) :
    ReachInv G w c' := by
  rcases hq : c.state with _ | q
  · rw [(MultiTapeNTM.step_of_halt hq).mp hstep]; exact hinv
  · cases q with
    | initStart => exact reachInv_step_init hstep hinv (Or.inl hq)
    | initCheckEmpty => exact reachInv_step_init hstep hinv (Or.inr (Or.inl hq))
    | initWriteStart => exact reachInv_step_init hstep hinv (Or.inr (Or.inr (Or.inl hq)))
    | initPad => exact reachInv_step_init hstep hinv (Or.inr (Or.inr (Or.inr hq)))
    | seek => exact reachInv_step_seek hstep hinv hq
    | matchRule r i => exact reachInv_step_matchRule hstep hinv hq
    | insertSym r j => exact reachInv_step_insert hstep hinv hq
    | shiftRight r j carry => exact reachInv_step_shiftRight hstep hinv hq
    | shiftRewind r j => exact reachInv_step_shiftRewind hstep hinv hq
    | verifyRewind => exact reachInv_step_verify hstep hinv (Or.inl hq)
    | verifyScan => exact reachInv_step_verify hstep hinv (Or.inr hq)

private theorem reachInv_of_computationPath {G : PhraseStructureGrammar T} {w : List T}
    (p : (simNTM G).ComputationPath (simFramed G w)) :
    ∀ c ∈ p.toRunPath, ReachInv G w c := by
  rintro c ⟨i, rfl⟩
  induction i using Fin.induction with
  | zero =>
    change ReachInv G w p.toRunPath.head
    rw [p.head_eq]
    exact reachInv_init G w
  | succ i ih => exact reachInv_step (p.toRunPath.step i) ih

private theorem simNTM_runsInSpace (G : PhraseStructureGrammar T) (w : List T) :
    (simNTM G).RunsInSpace (simFramed G w) (1 * w.length + 2) := by
  intro p
  have hcard := MultiTapeNTM.RunPath.space_le_sum_card p.toRunPath
    (S := fun _ => Finset.Icc (0 : ℤ) (w.length + 1))
    (fun c hc i => by fin_cases i; exact reachInv_pos_mem_Icc (reachInv_of_computationPath p c hc))
  have hIcc : (Finset.Icc (0 : ℤ) (w.length + 1)).card = 1 * w.length + 2 := by
    rw [Int.card_Icc]
    omega
  simpa [MultiTapeNTM.ComputationPath.space, hIcc] using hcard

private theorem simNTM_sound {G : PhraseStructureGrammar T} {w : List T}
    (hacc : ∃ p : (simNTM G).ComputationPath (simFramed G w),
      p.last.Halted ∧ p.last.output = [.leftEnd]) :
    w ∈ G.language := by
  obtain ⟨p, hhalt, hout⟩ := hacc
  have hinv := reachInv_of_computationPath p p.last p.toRunPath.last_mem
  rw [ReachInv, hhalt] at hinv
  exact hinv.2.2 hout

/-! ### Completeness: every grammar derivation is simulated by `simNTM G` -/

private theorem exists_computationPath_of_reflTransGen {k : ℕ} {Symbol State : Type*}
    {ntm : MultiTapeNTM k Symbol State} {input : List Symbol} {c : Cfg k Symbol State input}
    (h : ReflTransGen ntm.Step (ntm.initCfg input) c) :
    ∃ p : ntm.ComputationPath input, p.last = c := by
  induction h with
  | refl => exact ⟨⟨RelSeries.singleton _ _, rfl⟩, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨p, rfl⟩ := ih
    exact ⟨⟨p.toRunPath.snoc _ hstep, (RelSeries.head_snoc _ _ _).trans p.head_eq⟩,
      RelSeries.last_snoc p.toRunPath _ hstep⟩

private def mkCfg (G : PhraseStructureGrammar T) (w : List T) (q : Option (SimState T G))
    (inPos : Fin ((simFramed G w).length + 2)) (tape : ℤ → Option (SimSym T G.NT))
    (wPos : ℤ) (out : List (SimSym T G.NT)) :
    Cfg 1 (SimSym T G.NT) (SimState T G) (simFramed G w) :=
  ⟨q, inPos, fun _ => tape, fun _ => wPos, out⟩

private theorem step_of_simTr {G : PhraseStructureGrammar T} {w : List T}
    {q : SimState T G} {inPos : Fin ((simFramed G w).length + 2)}
    {tape : ℤ → Option (SimSym T G.NT)} {wPos : ℤ} {out : List (SimSym T G.NT)}
    {act : Action 1 (SimSym T G.NT) (SimState T G)}
    (htr : simTr G q (mkCfg G w (some q) inPos tape wPos out).inputSymbol
      (fun _ => tape wPos) act) :
    (simNTM G).Step (mkCfg G w (some q) inPos tape wPos out)
      (act.apply (mkCfg G w (some q) inPos tape wPos out)) :=
  ⟨act, htr, rfl⟩

private theorem reaches_init_to_seek {G : PhraseStructureGrammar T} {w : List T}
    (hne : 1 ≤ w.length) :
    ∃ tape : ℤ → Option (SimSym T G.NT),
      Endmarked tape w.length ∧
      TapeWord tape w.length
        ([.sym (.nonterminal G.initial)] ++ List.replicate (w.length - 1) .pad) ∧
      ReflTransGen (simNTM G).Step ((simNTM G).initCfg (simFramed G w))
        (mkCfg G w (some .seek) ⟨w.length + 2, by rw [simFramed_getElem]; omega⟩
          tape w.length []) := by
  have hxlen : (simFramed G w).length = w.length + 2 := simFramed_getElem G w
  let p2 : Fin ((simFramed G w).length + 2) := ⟨2, by omega⟩
  let p3 : Fin ((simFramed G w).length + 2) := ⟨3, by omega⟩
  let t1 : ℤ → Option (SimSym T G.NT) := Function.update (fun _ => none) 0 (some .leftEnd)
  let t2 : ℤ → Option (SimSym T G.NT) :=
    Function.update t1 1 (some (.sym (.nonterminal G.initial)))
  have hstep1 : (simNTM G).Step ((simNTM G).initCfg (simFramed G w))
      (mkCfg G w (some .initCheckEmpty) p2 t1 0 []) := by
    refine ⟨mkAct .pos (some (some .leftEnd)) .zero none (some .initCheckEmpty), ?_, ?_⟩
    · refine ⟨inputSymbol_simFramed_zero ?_, rfl⟩
      simp [MultiTapeNTM.initCfg, Cfg.init,
        Nat.mod_eq_of_lt (show 1 < (simFramed G w).length + 2 by omega)]
    · refine Cfg.ext rfl ?_ (funext fun i => by fin_cases i; rfl)
        (funext fun i => by fin_cases i; simp [Action.apply, mkAct, mkCfg]) rfl
      apply Fin.ext
      simp only [Action.apply, mkAct, mkCfg]
      rw [val_moveInputPos_pos]
      · simp [MultiTapeNTM.initCfg, Cfg.init, p2,
          Nat.mod_eq_of_lt (show 1 < (simFramed G w).length + 2 by omega)]
      · simp [MultiTapeNTM.initCfg, Cfg.init,
          Nat.mod_eq_of_lt (show 1 < (simFramed G w).length + 2 by omega)]
        omega
  have hstep2 : (simNTM G).Step (mkCfg G w (some .initCheckEmpty) p2 t1 0 [])
      (mkCfg G w (some .initWriteStart) p3 t1 1 []) := by
    refine ⟨mkAct .pos none .pos none (some .initWriteStart), Or.inr ⟨⟨w[0]'hne, ?_⟩, rfl⟩, ?_⟩
    · exact inputSymbol_simFramed_inner hne rfl
    · refine Cfg.ext rfl ?_ (funext fun i => by fin_cases i; rfl)
        (funext fun i => by fin_cases i; simp [Action.apply, mkAct, mkCfg]) rfl
      apply Fin.ext
      simp only [Action.apply, mkAct, mkCfg]
      rw [val_moveInputPos_pos (by simp [p2]; omega)]
  have hstep3 : (simNTM G).Step (mkCfg G w (some .initWriteStart) p3 t1 1 [])
      (mkCfg G w (some .initPad) p3 t2 2 []) := by
    refine ⟨mkAct .zero (some (some (.sym (.nonterminal G.initial)))) .pos none (some .initPad),
      rfl, ?_⟩
    refine Cfg.ext rfl (by simp [Action.apply, mkAct, mkCfg])
      (funext fun i => by fin_cases i; rfl)
      (funext fun i => by fin_cases i; simp [Action.apply, mkAct, mkCfg]) rfl
  have hpadLoop : ∀ m : ℕ, (hm : m ≤ w.length - 1) →
      ∃ tape : ℤ → Option (SimSym T G.NT),
        tape 0 = some .leftEnd ∧ tape 1 = some (.sym (.nonterminal G.initial)) ∧
        (∀ i : ℕ, 2 ≤ i → i < 2 + m → tape i = some .pad) ∧
        ReflTransGen (simNTM G).Step (mkCfg G w (some .initPad) p3 t2 2 [])
          (mkCfg G w (some .initPad) ⟨3 + m, by omega⟩ tape (2 + m : ℕ) []) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨t2, ?_, by simp [t2], fun i hi1 hi2 => by omega, ReflTransGen.refl⟩
      simp [t2, t1]
    | succ m ih =>
      intro hm
      obtain ⟨tape, h0, h1, hpads, hreach⟩ := ih (by omega)
      let tape' := Function.update tape (2 + m : ℕ) (some .pad)
      have hstep : (simNTM G).Step
          (mkCfg G w (some .initPad) ⟨3 + m, by omega⟩ tape (2 + m : ℕ) [])
          (mkCfg G w (some .initPad) ⟨3 + (m + 1), by omega⟩ tape' (2 + (m + 1) : ℕ) []) := by
        refine ⟨mkAct .pos (some (some .pad)) .pos none (some .initPad),
          Or.inl ⟨⟨w[1 + m]'(by omega),
            inputSymbol_simFramed_inner (by omega) (by simp [mkCfg]; omega)⟩, rfl⟩, ?_⟩
        refine Cfg.ext rfl ?_ (funext fun i => by fin_cases i; rfl)
          (funext fun i => by fin_cases i; simp [Action.apply, mkAct, mkCfg]; omega) rfl
        apply Fin.ext
        simp only [Action.apply, mkAct, mkCfg]
        rw [val_moveInputPos_pos (by simp; omega)]
        dsimp only; omega
      refine ⟨tape', ?_, ?_, ?_, hreach.tail hstep⟩
      · dsimp only [tape']; rw [Function.update_of_ne (by omega)]; exact h0
      · dsimp only [tape']; rw [Function.update_of_ne (by omega)]; exact h1
      · intro i hi1 hi2
        by_cases him : i = 2 + m
        · subst him; simp [tape']
        · dsimp only [tape']; rw [Function.update_of_ne (by omega)]; exact hpads i hi1 (by omega)
  obtain ⟨tape, h0, h1, hpads, hloop⟩ := hpadLoop (w.length - 1) le_rfl
  let tapeF := Function.update tape (w.length + 1 : ℤ) (some .rightEnd)
  have hfin : (simNTM G).Step
      (mkCfg G w (some .initPad) ⟨3 + (w.length - 1), by omega⟩ tape (2 + (w.length - 1) : ℕ) [])
      (mkCfg G w (some .seek) ⟨w.length + 2, by omega⟩ tapeF w.length []) := by
    refine ⟨mkAct .zero (some (some .rightEnd)) .neg none (some .seek),
      Or.inr ⟨inputSymbol_simFramed_right (by simp [mkCfg]; omega), rfl⟩, ?_⟩
    refine Cfg.ext rfl (by apply Fin.ext; simp [Action.apply, mkAct, mkCfg]; omega)
      (funext fun i => by
        fin_cases i
        simp only [Action.apply, mkAct, mkCfg, tapeF]
        congr 1; omega)
      (funext fun i => by fin_cases i; simp [Action.apply, mkAct, mkCfg]; omega) rfl
  refine ⟨tapeF, ⟨?_, by simp [tapeF]⟩, ⟨by simp; omega, fun i hi => ?_⟩,
    (ReflTransGen.head hstep1 (ReflTransGen.head hstep2 (ReflTransGen.head hstep3 hloop))).tail
      hfin⟩
  · dsimp only [tapeF]; rw [Function.update_of_ne (by omega)]; exact h0
  · have hi' : i < w.length := by simp at hi; omega
    dsimp only [tapeF]; rw [Function.update_of_ne (by omega)]
    cases i with
    | zero => simpa using h1
    | succ i' =>
      have : (1 + ((i' + 1 : ℕ) : ℤ)) = ((i' + 2 : ℕ) : ℤ) := by omega
      rw [this, hpads (i' + 2) (by omega) (by omega)]
      simp [List.getElem_cons_succ]

private theorem reaches_seek_move {G : PhraseStructureGrammar T} {w : List T}
    {tape : ℤ → Option (SimSym T G.NT)} {u : List (Symbol T G.NT)}
    (htw : TapeWord tape w.length (u.map .sym ++ List.replicate (w.length - u.length) .pad))
    (hend : Endmarked tape w.length)
    {inPos : Fin ((simFramed G w).length + 2)} {a b : ℕ} (ha : a ≤ w.length + 1)
    (hb : b ≤ w.length + 1) :
    ReflTransGen (simNTM G).Step (mkCfg G w (some .seek) inPos tape a [])
      (mkCfg G w (some .seek) inPos tape b []) := by
  have hstepRight : ∀ k : ℕ, k ≤ w.length →
      (simNTM G).Step (mkCfg G w (some .seek) inPos tape k [])
        (mkCfg G w (some .seek) inPos tape (k + 1 : ℕ) []) := by
    intro k hk
    refine ⟨mkAct .zero none .pos none (some .seek), ?_,
      Cfg.ext rfl (by simp [Action.apply, mkAct, mkCfg])
        (funext fun i => by fin_cases i; rfl)
        (funext fun i => by fin_cases i; simp [Action.apply, mkAct, mkCfg]) rfl⟩
    cases k with
    | zero => exact Or.inl ⟨by simpa [Cfg.workTapeSymbols, mkCfg] using hend.1, rfl⟩
    | succ k' =>
      have hk' : k' < w.length := by omega
      have hread := tapeWord_get htw hk'
      have hsym : tape ((k' : ℤ) + 1) =
          some ((u.map SimSym.sym ++ List.replicate (w.length - u.length) .pad)[k']'(by
            rw [htw.1]; exact hk')) := by
        simpa [add_comm] using hread
      have hmem : (u.map SimSym.sym ++ List.replicate (w.length - u.length) .pad)[k']'(by
          rw [htw.1]; exact hk') ∈
          u.map SimSym.sym ++ List.replicate (w.length - u.length) .pad :=
        List.getElem_mem _
      simp only [List.mem_append, List.mem_map, List.mem_replicate] at hmem
      refine Or.inr (Or.inr (Or.inl ⟨?_, Or.inr rfl⟩))
      rcases hmem with ⟨s, -, hs⟩ | ⟨-, hs⟩
      · exact Or.inl ⟨s, by simp [Cfg.workTapeSymbols, mkCfg, hsym, hs]⟩
      · exact Or.inr (by simp [Cfg.workTapeSymbols, mkCfg, hsym, hs])
  have hstepLeft : ∀ k : ℕ, 1 ≤ k → k ≤ w.length + 1 →
      (simNTM G).Step (mkCfg G w (some .seek) inPos tape k [])
        (mkCfg G w (some .seek) inPos tape (k - 1 : ℕ) []) := by
    intro k hk1 hk2
    refine ⟨mkAct .zero none .neg none (some .seek), ?_,
      Cfg.ext rfl (by simp [Action.apply, mkAct, mkCfg])
        (funext fun i => by fin_cases i; rfl)
        (funext fun i => by fin_cases i; simp [Action.apply, mkAct, mkCfg]; omega) rfl⟩
    by_cases hkEnd : k = w.length + 1
    · subst hkEnd
      exact Or.inr (Or.inl ⟨by simpa [Cfg.workTapeSymbols, mkCfg] using hend.2, rfl⟩)
    · have hk' : k - 1 < w.length := by omega
      have hread := tapeWord_get htw hk'
      have hsym : tape (k : ℤ) =
          some ((u.map SimSym.sym ++ List.replicate (w.length - u.length) .pad)[k - 1]'(by
            rw [htw.1]; exact hk')) := by
        have : (1 + ((k - 1 : ℕ) : ℤ)) = (k : ℤ) := by omega
        rwa [this] at hread
      have hmem : (u.map SimSym.sym ++ List.replicate (w.length - u.length) .pad)[k - 1]'(by
          rw [htw.1]; exact hk') ∈
          u.map SimSym.sym ++ List.replicate (w.length - u.length) .pad :=
        List.getElem_mem _
      simp only [List.mem_append, List.mem_map, List.mem_replicate] at hmem
      refine Or.inr (Or.inr (Or.inl ⟨?_, Or.inl rfl⟩))
      rcases hmem with ⟨s, -, hs⟩ | ⟨-, hs⟩
      · exact Or.inl ⟨s, by simp [Cfg.workTapeSymbols, mkCfg, hsym, hs]⟩
      · exact Or.inr (by simp [Cfg.workTapeSymbols, mkCfg, hsym, hs])
  rcases le_total a b with hab | hba
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => exact ReflTransGen.refl
    | succ d ih =>
      exact (ih (by omega)).tail (hstepRight (a + d) (by omega))
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
    clear hba
    induction d with
    | zero => exact ReflTransGen.refl
    | succ d ih =>
      refine ReflTransGen.head (hstepLeft (b + d + 1) (by omega) (by omega)) ?_
      simpa using ih (by omega)

private theorem reaches_applyRule {G : PhraseStructureGrammar T} {w : List T}
    {tape : ℤ → Option (SimSym T G.NT)} {p s : List (Symbol T G.NT)}
    {r : Fin G.rules.length} (hlen : (G.rules[r]).top.length ≤ (G.rules[r]).bottom.length)
    (hfit : (p ++ (G.rules[r]).bottom ++ s).length ≤ w.length)
    (htw : TapeWord tape w.length
      ((p ++ (G.rules[r]).top ++ s).map .sym ++
        List.replicate (w.length - (p ++ (G.rules[r]).top ++ s).length) .pad))
    (hend : Endmarked tape w.length)
    {inPos : Fin ((simFramed G w).length + 2)} :
    ∃ tape' : ℤ → Option (SimSym T G.NT),
      Endmarked tape' w.length ∧
      TapeWord tape' w.length
        ((p ++ (G.rules[r]).bottom ++ s).map .sym ++
          List.replicate (w.length - (p ++ (G.rules[r]).bottom ++ s).length) .pad) ∧
      ∃ pos' : ℕ, pos' ≤ w.length + 1 ∧
        ReflTransGen (simNTM G).Step (mkCfg G w (some .seek) inPos tape (1 + p.length : ℕ) [])
          (mkCfg G w (some .seek) inPos tape' pos' []) := by
  set d := G.rules[r]
  have htopPos : 0 < d.top.length := by
    obtain ⟨_, hn⟩ := G.hasNonterminal d (List.getElem_mem _)
    exact List.length_pos_of_mem hn
  have hpl : p.length < w.length := by simp at hfit; omega
  set k₀ := w.length - (p ++ d.top ++ s).length
  have hEnter : (simNTM G).Step (mkCfg G w (some .seek) inPos tape (1 + p.length : ℕ) [])
      (mkCfg G w (some (.matchRule r ⟨0, htopPos⟩)) inPos tape (1 + p.length : ℕ) []) := by
    have hread := tapeWord_get htw hpl
    have htop0 : (p ++ d.top ++ s)[p.length]'(by simp; omega) = d.top[0]'htopPos := by
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right le_rfl]
      simp
    have hget : ((p ++ d.top ++ s).map SimSym.sym ++
        List.replicate k₀ SimSym.pad)[p.length]'(by rw [htw.1]; exact hpl) =
        .sym (d.top[0]'htopPos) := by
      rw [List.getElem_append_left (by simp; omega), List.getElem_map, htop0]
    refine ⟨mkAct .zero none .zero none (some (.matchRule r ⟨0, htopPos⟩)),
      Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨d.top[0]'htopPos, ?_⟩, r, htopPos, hlen, rfl⟩))),
      Cfg.ext rfl (by simp [Action.apply, mkAct, mkCfg]) (funext fun i => by fin_cases i; rfl)
        (funext fun i => by fin_cases i; simp [Action.apply, mkAct, mkCfg]) rfl⟩
    change tape (1 + p.length : ℕ) = _
    rw [hget] at hread
    simpa [Nat.cast_add, Nat.cast_one] using hread
  -- Match loop for i = 0 .. d.top.length
  have hMatchLoop : ∀ i : ℕ, (hi : i ≤ d.top.length) →
      ∃ tape₁ : ℤ → Option (SimSym T G.NT),
        Endmarked tape₁ w.length ∧
        TapeWord tape₁ w.length
          ((p ++ d.bottom.take i ++ d.top.drop i ++ s).map .sym ++ List.replicate k₀ .pad) ∧
        ReflTransGen (simNTM G).Step
          (mkCfg G w (some (.matchRule r ⟨0, htopPos⟩)) inPos tape (1 + p.length : ℕ) [])
          (mkCfg G w (some (if h : i < d.top.length then .matchRule r ⟨i, h⟩
            else if hδ : 0 < d.bottom.length - d.top.length then
              .insertSym r ⟨0, hδ⟩ else .seek))
            inPos tape₁ (1 + (p.length + i) : ℕ) []) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨tape, hend, by simpa using htw, ?_⟩
      simp only [htopPos, ↓reduceDIte]
      exact ReflTransGen.refl
    | succ i ih =>
      intro hi
      have hilt : i < d.top.length := by omega
      obtain ⟨tape₁, hend₁, htw₁, hreach₁⟩ := ih (by omega)
      simp only [hilt, ↓reduceDIte] at hreach₁
      have hidxLt : p.length + i < w.length := by simp at hfit; omega
      have hiBot : i < d.bottom.length := lt_of_lt_of_le hilt hlen
      have hmin : min i d.bottom.length = i := Nat.min_eq_left (Nat.le_of_lt hiBot)
      have hdrop : d.top.drop i = d.top[i] :: d.top.drop (i + 1) := List.drop_eq_getElem_cons hilt
      have hread := tapeWord_get htw₁ hidxLt
      have hget : ((p ++ d.bottom.take i ++ d.top.drop i ++ s).map SimSym.sym ++
          List.replicate k₀ SimSym.pad)[p.length + i]'(by rw [htw₁.1]; exact hidxLt) =
          .sym d.top[i] := by
        rw [List.getElem_append_left (by simp [hmin]; omega), List.getElem_map]
        congr 1
        rw [List.getElem_append_left (by simp [hmin]; omega),
          List.getElem_append_right (by simp [hmin])]
        simp only [List.length_append, List.length_take, hmin, Nat.sub_self, hdrop,
          List.getElem_cons_zero]
      let tape₂ := Function.update tape₁ (1 + (p.length + i : ℤ)) (some (.sym (d.bottom[i]'hiBot)))
      have hstep : (simNTM G).Step
          (mkCfg G w (some (.matchRule r ⟨i, hilt⟩)) inPos tape₁ (1 + (p.length + i) : ℕ) [])
          (mkCfg G w (some (nextAfterMatch G r ⟨i, hilt⟩)) inPos tape₂
            (1 + (p.length + (i + 1)) : ℕ) []) := by
        refine ⟨mkAct .zero (some (some (.sym (d.bottom[i]'hiBot)))) .pos none
          (some (nextAfterMatch G r ⟨i, hilt⟩)), ⟨hlen, ?_, rfl⟩,
          Cfg.ext rfl (by simp [Action.apply, mkAct, mkCfg])
            (funext fun idx => by fin_cases idx; rfl)
            (funext fun idx => by fin_cases idx; simp [Action.apply, mkAct, mkCfg]; omega) rfl⟩
        change tape₁ (1 + (p.length + i) : ℕ) = _
        rw [hget] at hread
        simpa [d, Nat.cast_add, Nat.cast_one] using hread
      have hset := tapeWord_set htw₁ hidxLt (.sym (d.bottom[i]'hiBot))
      have hlistEq : ((p ++ d.bottom.take i ++ d.top.drop i ++ s).map SimSym.sym ++
          List.replicate k₀ SimSym.pad).set (p.length + i) (.sym (d.bottom[i]'hiBot)) =
          (p ++ d.bottom.take (i + 1) ++ d.top.drop (i + 1) ++ s).map SimSym.sym ++
            List.replicate k₀ SimSym.pad := by
        have h1 : (p ++ d.bottom.take i ++ d.top.drop i ++ s).map SimSym.sym ++
            List.replicate k₀ SimSym.pad =
            (p ++ d.bottom.take i).map SimSym.sym ++ SimSym.sym d.top[i] ::
              ((d.top.drop (i + 1) ++ s).map SimSym.sym ++ List.replicate k₀ SimSym.pad) := by
          simp only [List.map_append, List.append_assoc, hdrop, List.map_cons, List.cons_append]
        rw [h1, show p.length + i = ((p ++ d.bottom.take i).map SimSym.sym).length by
            simp [hmin], list_set_append_cons, list_take_succ_eq_append d.bottom hiBot]
        simp only [List.map_append, List.map_cons, List.append_assoc,
          List.cons_append, List.nil_append]
      rw [hlistEq] at hset
      refine ⟨tape₂, endmarked_update_inner hend₁ hidxLt _, hset, hreach₁.tail hstep⟩
  obtain ⟨tape₁, hend₁, htw₁, hreach₁⟩ := hMatchLoop d.top.length le_rfl
  simp only [lt_irrefl, ↓reduceDIte, List.drop_length, List.append_nil] at hreach₁ htw₁
  by_cases hδ : 0 < d.bottom.length - d.top.length
  · simp only [hδ, ↓reduceDIte] at hreach₁
    -- Insert loop for j = 0 .. d.bottom.length - d.top.length
    have hInsertLoop : ∀ j : ℕ, (hj : j ≤ d.bottom.length - d.top.length) →
        ∃ tape₂ : ℤ → Option (SimSym T G.NT),
          Endmarked tape₂ w.length ∧
          TapeWord tape₂ w.length
            ((p ++ d.bottom.take (d.top.length + j) ++ s).map .sym ++
              List.replicate (k₀ - j) .pad) ∧
          ReflTransGen (simNTM G).Step
            (mkCfg G w (some (.insertSym r ⟨0, hδ⟩)) inPos tape₁
              (1 + (p.length + d.top.length) : ℕ) [])
            (mkCfg G w (some (if hj' : j < d.bottom.length - d.top.length then
              .insertSym r ⟨j, hj'⟩ else .seek))
              inPos tape₂ (1 + (p.length + d.top.length + j) : ℕ) []) := by
      intro j
      induction j with
      | zero =>
        intro _
        refine ⟨tape₁, hend₁, by simpa using htw₁, ?_⟩
        simp only [hδ, ↓reduceDIte]
        exact ReflTransGen.refl
      | succ j ih =>
        intro hj
        have hjlt : j < d.bottom.length - d.top.length := by omega
        obtain ⟨tape₂, hend₂, htw₂, hreach₂⟩ := ih (by omega)
        simp only [hjlt, ↓reduceDIte] at hreach₂
        have hidx : d.top.length + j < d.bottom.length := by omega
        set b := d.bottom[d.top.length + j]'hidx
        have hmin : min (d.top.length + j) d.bottom.length = d.top.length + j :=
          Nat.min_eq_left (Nat.le_of_lt hidx)
        have hkPos : 0 < k₀ - j := by simp [k₀] at hfit ⊢; omega
        obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkPos)
        have hsub : k₀ - (j + 1) = k' := by omega
        have hposLt : p.length + d.top.length + j < w.length := by simp at hfit; omega
        cases hs : s with
        | nil =>
          rw [hs, hk'] at htw₂
          have hread := tapeWord_get htw₂ hposLt
          have hget : ((p ++ d.bottom.take (d.top.length + j) ++ []).map SimSym.sym ++
              List.replicate (k' + 1) SimSym.pad)[p.length + d.top.length + j]'(by
                rw [htw₂.1]; exact hposLt) = .pad := by
            rw [List.getElem_append_right (by simp [hmin]; omega)]
            simp
          let tape₃ := Function.update tape₂
            (1 + (p.length + d.top.length + j : ℤ)) (some (.sym b))
          have hstep : (simNTM G).Step
              (mkCfg G w (some (.insertSym r ⟨j, hjlt⟩)) inPos tape₂
                (1 + (p.length + d.top.length + j) : ℕ) [])
              (mkCfg G w (some (nextAfterInsert G r ⟨j, hjlt⟩)) inPos tape₃
                (1 + (p.length + d.top.length + (j + 1)) : ℕ) []) := by
            refine ⟨mkAct .zero (some (some (.sym b))) .pos none
              (some (nextAfterInsert G r ⟨j, hjlt⟩)),
              Or.inl ⟨?_, rfl⟩,
              Cfg.ext rfl (by simp [Action.apply, mkAct, mkCfg])
                (funext fun idx => by fin_cases idx; rfl)
                (funext fun idx => by fin_cases idx; simp [Action.apply, mkAct, mkCfg]; omega) rfl⟩
            change tape₂ (1 + (p.length + d.top.length + j) : ℕ) = _
            rw [hget] at hread
            simpa [Nat.cast_add, Nat.cast_one] using hread
          have hset := tapeWord_set htw₂ hposLt (.sym b)
          have hlistEq : ((p ++ d.bottom.take (d.top.length + j) ++ []).map SimSym.sym ++
              List.replicate (k' + 1) SimSym.pad).set (p.length + d.top.length + j) (.sym b) =
              (p ++ d.bottom.take (d.top.length + (j + 1)) ++ []).map SimSym.sym ++
                List.replicate (k₀ - (j + 1)) SimSym.pad := by
            have h1 : (p ++ d.bottom.take (d.top.length + j) ++ []).map SimSym.sym ++
                List.replicate (k' + 1) SimSym.pad =
                (p ++ d.bottom.take (d.top.length + j)).map SimSym.sym ++ SimSym.pad ::
                  List.replicate k' SimSym.pad := by simp [List.replicate_succ]
            rw [h1, show p.length + d.top.length + j =
                ((p ++ d.bottom.take (d.top.length + j)).map SimSym.sym).length by
                  simp [hmin, Nat.add_assoc],
              list_set_append_cons, show d.top.length + (j + 1) = d.top.length + j + 1 by omega,
              list_take_succ_eq_append d.bottom hidx, hsub]
            simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
              List.cons_append, List.nil_append, b]
          rw [hlistEq] at hset
          exact ⟨tape₃, endmarked_update_inner hend₂ hposLt _, hset, hreach₂.tail hstep⟩
        | cons old s' =>
          rw [hs, hk'] at htw₂
          have hread0 := tapeWord_get htw₂ hposLt
          have hget0 : ((p ++ d.bottom.take (d.top.length + j) ++ old :: s').map SimSym.sym ++
              List.replicate (k' + 1) SimSym.pad)[p.length + d.top.length + j]'(by
                rw [htw₂.1]; exact hposLt) = .sym old := by
            rw [List.getElem_append_left (by simp [hmin]; omega), List.getElem_map,
              List.getElem_append_right (by simp [hmin]; omega)]
            simp [hmin, Nat.add_assoc]
          let tapeM := Function.update tape₂
            (1 + (p.length + d.top.length + j : ℤ)) (some (.marked b))
          have hStepMark : (simNTM G).Step
              (mkCfg G w (some (.insertSym r ⟨j, hjlt⟩)) inPos tape₂
                (1 + (p.length + d.top.length + j) : ℕ) [])
              (mkCfg G w (some (.shiftRight r ⟨j, hjlt⟩ old)) inPos tapeM
                (1 + (p.length + d.top.length + j + 1) : ℕ) []) := by
            refine ⟨mkAct .zero (some (some (.marked b))) .pos none
              (some (.shiftRight r ⟨j, hjlt⟩ old)),
              Or.inr ⟨old, ?_, rfl⟩,
              Cfg.ext rfl (by simp [Action.apply, mkAct, mkCfg])
                (funext fun idx => by fin_cases idx; rfl)
                (funext fun idx => by fin_cases idx; simp [Action.apply, mkAct, mkCfg]; omega) rfl⟩
            change tape₂ (1 + (p.length + d.top.length + j) : ℕ) = _
            rw [hget0] at hread0
            simpa [Nat.cast_add, Nat.cast_one] using hread0
          have htwM : TapeWord tapeM w.length
              ((p ++ d.bottom.take (d.top.length + j)).map SimSym.sym ++ [.marked b] ++
                ([] ++ s').map SimSym.sym ++ List.replicate (k' + 1) .pad) := by
            have hset := tapeWord_set htw₂ hposLt (.marked b)
            have hlistEq : ((p ++ d.bottom.take (d.top.length + j) ++ old :: s').map SimSym.sym ++
                List.replicate (k' + 1) SimSym.pad).set (p.length + d.top.length + j) (.marked b) =
                (p ++ d.bottom.take (d.top.length + j)).map SimSym.sym ++ [SimSym.marked b] ++
                  ([] ++ s').map SimSym.sym ++ List.replicate (k' + 1) SimSym.pad := by
              have h1 : (p ++ d.bottom.take (d.top.length + j) ++ old :: s').map SimSym.sym ++
                  List.replicate (k' + 1) SimSym.pad =
                  (p ++ d.bottom.take (d.top.length + j)).map SimSym.sym ++ SimSym.sym old ::
                    (s'.map SimSym.sym ++ List.replicate (k' + 1) SimSym.pad) := by
                simp [List.append_assoc]
              rw [h1, show p.length + d.top.length + j =
                  ((p ++ d.bottom.take (d.top.length + j)).map SimSym.sym).length by
                    simp [hmin, Nat.add_assoc],
                list_set_append_cons]
              simp [List.append_assoc]
            rw [hlistEq] at hset
            exact hset
          have hendM := endmarked_update_inner hend₂ hposLt (some (.marked b))
          -- Shift right over s'
          have hShiftLoop : ∀ (s₁ s₂ : List (Symbol T G.NT)) (carry : Symbol T G.NT)
              (tapeS : ℤ → Option (SimSym T G.NT)),
              s₁.length + s₂.length = s'.length →
              Endmarked tapeS w.length →
              TapeWord tapeS w.length
                ((p ++ d.bottom.take (d.top.length + j)).map SimSym.sym ++ [.marked b] ++
                  (s₁ ++ s₂).map SimSym.sym ++ List.replicate (k' + 1) .pad) →
              ∃ tapeE : ℤ → Option (SimSym T G.NT),
                Endmarked tapeE w.length ∧
                TapeWord tapeE w.length
                  ((p ++ d.bottom.take (d.top.length + j)).map SimSym.sym ++ [.marked b] ++
                    (s₁ ++ carry :: s₂).map SimSym.sym ++ List.replicate k' .pad) ∧
                ReflTransGen (simNTM G).Step
                  (mkCfg G w (some (.shiftRight r ⟨j, hjlt⟩ carry)) inPos tapeS
                    (1 + (p.length + d.top.length + j + 1 + s₁.length) : ℕ) [])
                  (mkCfg G w (some (.shiftRewind r ⟨j, hjlt⟩)) inPos tapeE
                    (1 + (p.length + d.top.length + j + s₁.length + s₂.length) : ℕ) []) := by
            intro s₁ s₂
            induction s₂ generalizing s₁ with
            | nil =>
              intro carry tapeS hlenS hendS htwS
              set idx := p.length + d.top.length + j + 1 + s₁.length
              have hidxLt : idx < w.length := by
                have := htwS.1; simp [hmin] at this; omega
              have hreadS := tapeWord_get htwS hidxLt
              have hprefS : ((p ++ d.bottom.take (d.top.length + j)).map SimSym.sym ++
                  [SimSym.marked b] ++ (s₁ ++ []).map SimSym.sym).length = idx := by
                simp [idx, hmin]; omega
              have hgetS : ((p ++ d.bottom.take (d.top.length + j)).map SimSym.sym ++
                  [SimSym.marked b] ++ (s₁ ++ []).map SimSym.sym ++
                  List.replicate (k' + 1) SimSym.pad)[idx]'(by
                    rw [htwS.1]; exact hidxLt) = .pad := by
                rw [List.getElem_append_right (by omega)]; simp
              let tapeE := Function.update tapeS (1 + (idx : ℤ)) (some (.sym carry))
              have hstepE : (simNTM G).Step
                  (mkCfg G w (some (.shiftRight r ⟨j, hjlt⟩ carry)) inPos tapeS (1 + idx : ℕ) [])
                  (mkCfg G w (some (.shiftRewind r ⟨j, hjlt⟩)) inPos tapeE
                    (1 + (p.length + d.top.length + j + s₁.length + 0) : ℕ) []) := by
                refine ⟨mkAct .zero (some (some (.sym carry))) .neg none
                  (some (.shiftRewind r ⟨j, hjlt⟩)), Or.inr ⟨?_, rfl⟩,
                  Cfg.ext rfl (by simp [Action.apply, mkAct, mkCfg])
                    (funext fun i => by fin_cases i; rfl)
                    (funext fun i => by fin_cases i; simp [Action.apply, mkAct, mkCfg, idx]; omega)
                    rfl⟩
                change tapeS (1 + idx : ℕ) = _
                rw [hgetS] at hreadS
                simpa [Nat.cast_add, Nat.cast_one] using hreadS
              have hsetE := tapeWord_set htwS hidxLt (.sym carry)
              have hlistE : ((p ++ d.bottom.take (d.top.length + j)).map SimSym.sym ++
                  [SimSym.marked b] ++ (s₁ ++ []).map SimSym.sym ++
                  List.replicate (k' + 1) SimSym.pad).set idx (.sym carry) =
                  (p ++ d.bottom.take (d.top.length + j)).map SimSym.sym ++ [SimSym.marked b] ++
                    (s₁ ++ [carry]).map SimSym.sym ++ List.replicate k' SimSym.pad := by
                have h1 : (p ++ d.bottom.take (d.top.length + j)).map SimSym.sym ++
                    [SimSym.marked b] ++ (s₁ ++ []).map SimSym.sym ++
                    List.replicate (k' + 1) SimSym.pad =
                    ((p ++ d.bottom.take (d.top.length + j)).map SimSym.sym ++ [SimSym.marked b] ++
                      (s₁ ++ []).map SimSym.sym) ++ SimSym.pad :: List.replicate k' SimSym.pad := by
                  simp [List.replicate_succ]
                rw [h1, ← hprefS, list_set_append_cons]
                simp [List.append_assoc]
              rw [hlistE] at hsetE
              exact ⟨tapeE, endmarked_update_inner hendS hidxLt _, hsetE,
                ReflTransGen.single hstepE⟩
            | cons next s₂' ihS =>
              intro carry tapeS hlenS hendS htwS
              set idx := p.length + d.top.length + j + 1 + s₁.length
              have hidxLt : idx < w.length := by
                have := htwS.1; simp [hmin] at this; omega
              set prefL := (p ++ d.bottom.take (d.top.length + j)).map SimSym.sym ++
                [SimSym.marked b] ++ s₁.map SimSym.sym
              have hprefL : prefL.length = idx := by simp [prefL, idx, hmin]; omega
              have htwS' : TapeWord tapeS w.length
                  (prefL ++ SimSym.sym next ::
                    (s₂'.map SimSym.sym ++ List.replicate (k' + 1) SimSym.pad)) := by
                simpa [prefL, List.append_assoc] using htwS
              have hgetS : (prefL ++ SimSym.sym next :: (s₂'.map SimSym.sym ++
                  List.replicate (k' + 1) SimSym.pad))[idx]'(by rw [htwS'.1]; exact hidxLt) =
                  .sym next := by
                rw [List.getElem_append_right (by omega)]; simp [hprefL]
              let tapeN := Function.update tapeS (1 + (idx : ℤ)) (some (.sym carry))
              have hstepN : (simNTM G).Step
                  (mkCfg G w (some (.shiftRight r ⟨j, hjlt⟩ carry)) inPos tapeS (1 + idx : ℕ) [])
                  (mkCfg G w (some (.shiftRight r ⟨j, hjlt⟩ next)) inPos tapeN
                    (1 + (p.length + d.top.length + j + 1 + (s₁ ++ [carry]).length) : ℕ) []) := by
                refine ⟨mkAct .zero (some (some (.sym carry))) .pos none
                  (some (.shiftRight r ⟨j, hjlt⟩ next)), Or.inl ⟨next, ?_, rfl⟩,
                  Cfg.ext rfl (by simp [Action.apply, mkAct, mkCfg])
                    (funext fun i => by fin_cases i; rfl)
                    (funext fun i => by fin_cases i; simp [Action.apply, mkAct, mkCfg, idx]; omega)
                    rfl⟩
                change tapeS (1 + idx : ℕ) = _
                have hreadS := tapeWord_get htwS' hidxLt
                rw [hgetS] at hreadS
                simpa [Nat.cast_add, Nat.cast_one] using hreadS
              have htwN : TapeWord tapeN w.length
                  ((p ++ d.bottom.take (d.top.length + j)).map SimSym.sym ++ [SimSym.marked b] ++
                    ((s₁ ++ [carry]) ++ s₂').map SimSym.sym ++
                    List.replicate (k' + 1) SimSym.pad) := by
                have hset := tapeWord_set htwS' hidxLt (.sym carry)
                have hlistEq : (prefL ++ SimSym.sym next ::
                    (s₂'.map SimSym.sym ++ List.replicate (k' + 1) SimSym.pad)).set idx
                      (.sym carry) =
                    (p ++ d.bottom.take (d.top.length + j)).map SimSym.sym ++ [SimSym.marked b] ++
                      ((s₁ ++ [carry]) ++ s₂').map SimSym.sym ++
                      List.replicate (k' + 1) SimSym.pad := by
                  rw [← hprefL, list_set_append_cons]
                  simp [prefL, List.append_assoc]
                rw [hlistEq] at hset
                exact hset
              obtain ⟨tapeE, hendE, htwE, hreachE⟩ :=
                ihS (s₁ ++ [carry]) next tapeN (by simp at hlenS ⊢; omega)
                  (endmarked_update_inner hendS hidxLt _) htwN
              refine ⟨tapeE, hendE, by simpa [List.append_assoc] using htwE,
                ReflTransGen.head hstepN (by
                  convert hreachE using 2; simp; omega)⟩
          obtain ⟨tapeE, hendE, htwE, hreachShift⟩ :=
            hShiftLoop [] s' old tapeM (by simp) hendM htwM
          simp only [List.nil_append, List.length_nil, Nat.add_zero] at htwE hreachShift
          -- Rewind from 1 + (p.length + d.top.length + j + s'.length) back to mark
          have hRewindLoop : ∀ m : ℕ, m ≤ s'.length →
              ReflTransGen (simNTM G).Step
                (mkCfg G w (some (.shiftRewind r ⟨j, hjlt⟩)) inPos tapeE
                  (1 + (p.length + d.top.length + j + m) : ℕ) [])
                (mkCfg G w (some (.shiftRewind r ⟨j, hjlt⟩)) inPos tapeE
                  (1 + (p.length + d.top.length + j) : ℕ) []) := by
            intro m
            induction m with
            | zero => intro _; exact ReflTransGen.refl
            | succ m ihR =>
              intro hm
              set idx := p.length + d.top.length + j + (m + 1)
              have hidxLt : idx < w.length := by have := htwE.1; simp [hmin] at this; omega
              have hreadR := tapeWord_get htwE hidxLt
              have hgetR : ((p ++ d.bottom.take (d.top.length + j)).map SimSym.sym ++
                  [SimSym.marked b] ++ (old :: s').map SimSym.sym ++
                  List.replicate k' SimSym.pad)[idx]'(by rw [htwE.1]; exact hidxLt) =
                  .sym ((old :: s')[m]'(by simp; omega)) := by
                rw [List.getElem_append_left (by simp [hmin, idx]; omega),
                  List.getElem_append_right (by simp [hmin, idx]; omega), List.getElem_map]
                congr 2; simp [hmin, idx]; omega
              have hstepR : (simNTM G).Step
                  (mkCfg G w (some (.shiftRewind r ⟨j, hjlt⟩)) inPos tapeE (1 + idx : ℕ) [])
                  (mkCfg G w (some (.shiftRewind r ⟨j, hjlt⟩)) inPos tapeE
                    (1 + (p.length + d.top.length + j + m) : ℕ) []) := by
                refine ⟨mkAct .zero none .neg none (some (.shiftRewind r ⟨j, hjlt⟩)),
                  Or.inl ⟨Or.inl ⟨(old :: s')[m]'(by simp; omega), ?_⟩, rfl⟩,
                  Cfg.ext rfl (by simp [Action.apply, mkAct, mkCfg])
                    (funext fun i => by fin_cases i; rfl)
                    (funext fun i => by fin_cases i; simp [Action.apply, mkAct, mkCfg, idx]; omega)
                    rfl⟩
                change tapeE (1 + idx : ℕ) = _
                rw [hgetR] at hreadR
                simpa [Nat.cast_add, Nat.cast_one] using hreadR
              exact ReflTransGen.head hstepR (ihR (by omega))
          -- Unmark b and advance
          let tape₃ := Function.update tapeE
            (1 + (p.length + d.top.length + j : ℤ)) (some (.sym b))
          have hreadMark := tapeWord_get htwE hposLt
          have hgetMark : ((p ++ d.bottom.take (d.top.length + j)).map SimSym.sym ++
              [SimSym.marked b] ++ (old :: s').map SimSym.sym ++
              List.replicate k' SimSym.pad)[p.length + d.top.length + j]'(by
                rw [htwE.1]; exact hposLt) = .marked b := by
            rw [List.getElem_append_left (by simp [hmin]; omega),
              List.getElem_append_left (by simp [hmin]; omega),
              List.getElem_append_right (by simp [hmin]; omega)]
            simp [hmin, Nat.add_assoc]
          have hStepUnmark : (simNTM G).Step
              (mkCfg G w (some (.shiftRewind r ⟨j, hjlt⟩)) inPos tapeE
                (1 + (p.length + d.top.length + j) : ℕ) [])
              (mkCfg G w (some (nextAfterInsert G r ⟨j, hjlt⟩)) inPos tape₃
                (1 + (p.length + d.top.length + (j + 1)) : ℕ) []) := by
            refine ⟨mkAct .zero (some (some (.sym b))) .pos none
              (some (nextAfterInsert G r ⟨j, hjlt⟩)), Or.inr ⟨b, ?_, rfl⟩,
              Cfg.ext rfl (by simp [Action.apply, mkAct, mkCfg])
                (funext fun i => by fin_cases i; rfl)
                (funext fun i => by fin_cases i; simp [Action.apply, mkAct, mkCfg]; omega) rfl⟩
            change tapeE (1 + (p.length + d.top.length + j) : ℕ) = _
            rw [hgetMark] at hreadMark
            simpa [Nat.cast_add, Nat.cast_one] using hreadMark
          have htw₃ : TapeWord tape₃ w.length
              ((p ++ d.bottom.take (d.top.length + (j + 1)) ++ old :: s').map SimSym.sym ++
                List.replicate (k₀ - (j + 1)) .pad) := by
            have hset := tapeWord_set htwE hposLt (.sym b)
            have hlistEq : ((p ++ d.bottom.take (d.top.length + j)).map SimSym.sym ++
                [SimSym.marked b] ++ (old :: s').map SimSym.sym ++
                List.replicate k' SimSym.pad).set (p.length + d.top.length + j) (.sym b) =
                (p ++ d.bottom.take (d.top.length + (j + 1)) ++ old :: s').map SimSym.sym ++
                  List.replicate (k₀ - (j + 1)) SimSym.pad := by
              have h1 : (p ++ d.bottom.take (d.top.length + j)).map SimSym.sym ++
                  [SimSym.marked b] ++ (old :: s').map SimSym.sym ++
                  List.replicate k' SimSym.pad =
                  (p ++ d.bottom.take (d.top.length + j)).map SimSym.sym ++ SimSym.marked b ::
                    ((old :: s').map SimSym.sym ++ List.replicate k' SimSym.pad) := by
                simp [List.append_assoc]
              rw [h1, show p.length + d.top.length + j =
                  ((p ++ d.bottom.take (d.top.length + j)).map SimSym.sym).length by
                    simp [hmin, Nat.add_assoc],
                list_set_append_cons, show d.top.length + (j + 1) = d.top.length + j + 1 by omega,
                list_take_succ_eq_append d.bottom hidx, hsub]
              simp only [List.map_append, List.map_cons, List.append_assoc,
                List.cons_append, List.nil_append, b]
            rw [hlistEq] at hset
            exact hset
          exact ⟨tape₃, endmarked_update_inner hendE hposLt _, htw₃,
            (((hreach₂.tail hStepMark).trans hreachShift).trans (hRewindLoop s'.length le_rfl)).tail
              hStepUnmark⟩
    obtain ⟨tape₂, hend₂, htw₂, hreach₂⟩ := hInsertLoop (d.bottom.length - d.top.length) le_rfl
    simp only [lt_irrefl, ↓reduceDIte] at hreach₂
    have hsum : d.top.length + (d.bottom.length - d.top.length) = d.bottom.length := by omega
    have hk : k₀ - (d.bottom.length - d.top.length) = w.length - (p ++ d.bottom ++ s).length := by
      simp [k₀]; omega
    rw [hsum, List.take_length, hk] at htw₂
    refine ⟨tape₂, hend₂, htw₂, 1 + (p.length + d.top.length + (d.bottom.length - d.top.length)),
      by simp at hfit; omega, (ReflTransGen.head hEnter hreach₁).trans hreach₂⟩
  · simp only [hδ, ↓reduceDIte] at hreach₁
    have hlenEq : d.bottom.length = d.top.length := by omega
    rw [← hlenEq, List.take_length] at htw₁
    have hk : k₀ = w.length - (p ++ d.bottom ++ s).length := by simp [k₀, hlenEq]
    rw [hk] at htw₁
    exact ⟨tape₁, hend₁, htw₁, 1 + (p.length + d.top.length), by simp at hfit; omega,
      ReflTransGen.head hEnter hreach₁⟩

private theorem reaches_verify {G : PhraseStructureGrammar T} {w : List T}
    {tape : ℤ → Option (SimSym T G.NT)} (hne : 1 ≤ w.length)
    (htw : TapeWord tape w.length ((w.map Symbol.terminal).map .sym ++ List.replicate 0 .pad))
    (hend : Endmarked tape w.length) {pos : ℕ} (hpos : pos ≤ w.length + 1) :
    ∃ c' : Cfg 1 (SimSym T G.NT) (SimState T G) (simFramed G w),
      c'.Halted ∧ c'.output = [.leftEnd] ∧
      ReflTransGen (simNTM G).Step
        (mkCfg G w (some .seek) ⟨w.length + 2, by rw [simFramed_getElem]; omega⟩ tape pos [])
        c' := by
  have hxlen : (simFramed G w).length = w.length + 2 := simFramed_getElem G w
  have hEnter : (simNTM G).Step
      (mkCfg G w (some .seek) ⟨w.length + 2, by omega⟩ tape pos [])
      (mkCfg G w (some .verifyRewind) ⟨w.length + 2, by omega⟩ tape pos []) :=
    ⟨mkAct .zero none .zero none (some .verifyRewind), Or.inr (Or.inr (Or.inr (Or.inr rfl))),
      Cfg.ext rfl (by simp [Action.apply, mkAct, mkCfg]) (funext fun i => by fin_cases i; rfl)
        (funext fun i => by fin_cases i; simp [Action.apply, mkAct, mkCfg]) rfl⟩
  -- Rewind inputPos from a down to 1 and workPos from k down to 0
  have hRew : ∀ (fuel a k : ℕ), (a - 1) + k = fuel → 1 ≤ a → (ha2 : a ≤ w.length + 2) →
      k ≤ w.length + 1 →
      ReflTransGen (simNTM G).Step
        (mkCfg G w (some .verifyRewind) ⟨a, by omega⟩ tape k [])
        (mkCfg G w (some .verifyRewind) ⟨1, by omega⟩ tape 0 []) := by
    intro fuel
    induction fuel using Nat.strong_induction_on with
    | _ fuel ih =>
      intro a k hfuel ha1 ha2 hk
      have hneL : ∀ j : ℕ, 1 ≤ j → j ≤ w.length + 1 →
          tape (j : ℤ) ≠ some .leftEnd ∧ tape (j : ℤ) ≠ none := by
        intro j hj1 hj2
        by_cases hEnd : j = w.length + 1
        · subst hEnd; rw [Nat.cast_add, Nat.cast_one, hend.2]; simp
        · have hlt : j - 1 < w.length := by omega
          have hr := tapeWord_get htw hlt
          have : (1 + ((j - 1 : ℕ) : ℤ)) = (j : ℤ) := by omega
          rw [← this, hr]
          simp
      have hinNeL : ∀ b : ℕ, 2 ≤ b → (hb2 : b ≤ w.length + 2) →
          (mkCfg G w (some .verifyRewind) ⟨b, by omega⟩ tape k []).inputSymbol ≠ some .leftEnd := by
        intro b hb1 hb2
        by_cases hR : b = w.length + 2
        · rw [inputSymbol_simFramed_right (by simpa [mkCfg] using hR)]; simp
        · rw [inputSymbol_simFramed_inner (i := b - 2) (by omega) (by simp [mkCfg]; omega)]; simp
      by_cases ha : a = 1
      · subst ha
        by_cases hk0 : k = 0
        · subst hk0; exact ReflTransGen.refl
        · have hk1 : 1 ≤ k := by omega
          have hstep : (simNTM G).Step
              (mkCfg G w (some .verifyRewind) ⟨1, by omega⟩ tape k [])
              (mkCfg G w (some .verifyRewind) ⟨1, by omega⟩ tape (k - 1 : ℕ) []) :=
            ⟨mkAct .zero none .neg none (some .verifyRewind),
              Or.inr (Or.inr (Or.inr ⟨inputSymbol_simFramed_zero rfl, (hneL k hk1 hk).1,
                (hneL k hk1 hk).2, rfl⟩)),
              Cfg.ext rfl (by simp [Action.apply, mkAct, mkCfg])
                (funext fun i => by fin_cases i; rfl)
                (funext fun i => by fin_cases i; simp [Action.apply, mkAct, mkCfg]; omega) rfl⟩
          exact ReflTransGen.head hstep
            (ih (k - 1) (by omega) 1 (k - 1) (by omega) le_rfl (by omega) (by omega))
      · by_cases hk0 : k = 0
        · subst hk0
          have hstep : (simNTM G).Step
              (mkCfg G w (some .verifyRewind) ⟨a, by omega⟩ tape 0 [])
              (mkCfg G w (some .verifyRewind) ⟨a - 1, by omega⟩ tape 0 []) := by
            refine ⟨mkAct .neg none .zero none (some .verifyRewind),
              Or.inr (Or.inr (Or.inl ⟨hinNeL a (by omega) ha2,
                by simpa [Cfg.workTapeSymbols, mkCfg] using hend.1, rfl⟩)),
              Cfg.ext rfl ?_ (funext fun i => by fin_cases i; rfl)
                (funext fun i => by fin_cases i; simp [Action.apply, mkAct, mkCfg]) rfl⟩
            apply Fin.ext
            simp only [Action.apply, mkAct, mkCfg]
            rw [val_moveInputPos_neg (by simp; omega)]
          exact ReflTransGen.head hstep
            (ih ((a - 1) - 1) (by omega) (a - 1) 0 (by omega) (by omega) (by omega) (Nat.zero_le _))
        · have hk1 : 1 ≤ k := by omega
          have hstep : (simNTM G).Step
              (mkCfg G w (some .verifyRewind) ⟨a, by omega⟩ tape k [])
              (mkCfg G w (some .verifyRewind) ⟨a - 1, by omega⟩ tape (k - 1 : ℕ) []) := by
            refine ⟨mkAct .neg none .neg none (some .verifyRewind),
              Or.inr (Or.inl ⟨hinNeL a (by omega) ha2,
                (hneL k hk1 hk).1, (hneL k hk1 hk).2, rfl⟩),
              Cfg.ext rfl ?_ (funext fun i => by fin_cases i; rfl)
                (funext fun i => by fin_cases i; simp [Action.apply, mkAct, mkCfg]; omega) rfl⟩
            apply Fin.ext
            simp only [Action.apply, mkAct, mkCfg]
            rw [val_moveInputPos_neg (by simp; omega)]
          exact ReflTransGen.head hstep
            (ih (((a - 1) - 1) + (k - 1)) (by omega) (a - 1) (k - 1) rfl
              (by omega) (by omega) (by omega))
  have hStartScan : (simNTM G).Step
      (mkCfg G w (some .verifyRewind) ⟨1, by omega⟩ tape 0 [])
      (mkCfg G w (some .verifyScan) ⟨2, by omega⟩ tape 1 []) := by
    refine ⟨mkAct .pos none .pos none (some .verifyScan),
      Or.inl ⟨inputSymbol_simFramed_zero rfl,
        by simpa [Cfg.workTapeSymbols, mkCfg] using hend.1, rfl⟩,
      Cfg.ext rfl ?_ (funext fun i => by fin_cases i; rfl)
        (funext fun i => by fin_cases i; simp [Action.apply, mkAct, mkCfg]) rfl⟩
    apply Fin.ext
    simp only [Action.apply, mkAct, mkCfg]
    rw [val_moveInputPos_pos (by simp; omega)]
  have hScanLoop : ∀ m : ℕ, (hm : m ≤ w.length) →
      ReflTransGen (simNTM G).Step
        (mkCfg G w (some .verifyScan) ⟨2, by omega⟩ tape 1 [])
        (mkCfg G w (some .verifyScan) ⟨2 + m, by omega⟩ tape (1 + m : ℕ) []) := by
    intro m
    induction m with
    | zero => intro _; exact ReflTransGen.refl
    | succ m ih =>
      intro hm
      have hmlt : m < w.length := by omega
      have hread := tapeWord_get htw hmlt
      have hstep : (simNTM G).Step
          (mkCfg G w (some .verifyScan) ⟨2 + m, by omega⟩ tape (1 + m : ℕ) [])
          (mkCfg G w (some .verifyScan) ⟨2 + (m + 1), by omega⟩ tape (1 + (m + 1) : ℕ) []) := by
        refine ⟨mkAct .pos none .pos none (some .verifyScan),
          Or.inl ⟨w[m]'hmlt, inputSymbol_simFramed_inner hmlt rfl, ?_, rfl⟩,
          Cfg.ext rfl ?_ (funext fun i => by fin_cases i; rfl)
            (funext fun i => by fin_cases i; simp [Action.apply, mkAct, mkCfg]; omega) rfl⟩
        · change tape (1 + m : ℕ) = _
          simpa [Nat.cast_add, Nat.cast_one, List.getElem_append_left, hmlt] using hread
        · apply Fin.ext
          simp only [Action.apply, mkAct, mkCfg]
          rw [val_moveInputPos_pos (by simp; omega)]
          dsimp only; omega
      exact (ih (by omega)).tail hstep
  have hAccept : (simNTM G).Step
      (mkCfg G w (some .verifyScan) ⟨2 + w.length, by omega⟩ tape (1 + w.length : ℕ) [])
      (mkCfg G w none ⟨2 + w.length, by omega⟩ tape (1 + w.length : ℕ) [.leftEnd]) := by
    refine ⟨mkAct .zero none .zero (some .leftEnd) none,
      Or.inr ⟨inputSymbol_simFramed_right (by simp [mkCfg]; omega), ?_, rfl⟩,
      Cfg.ext rfl (by simp [Action.apply, mkAct, mkCfg])
        (funext fun i => by fin_cases i; rfl)
        (funext fun i => by fin_cases i; simp [Action.apply, mkAct, mkCfg]) rfl⟩
    change tape (1 + w.length : ℕ) = _
    simpa [Nat.cast_add, Nat.cast_one, add_comm] using hend.2
  refine ⟨mkCfg G w none ⟨2 + w.length, by omega⟩ tape (1 + w.length : ℕ) [.leftEnd], rfl, rfl, ?_⟩
  exact (((ReflTransGen.head hEnter (hRew _ _ _ rfl (by omega) le_rfl hpos)).tail hStartScan).trans
    (hScanLoop w.length le_rfl)).tail hAccept

private theorem simNTM_complete {G : PhraseStructureGrammar T} (hG : G.IsNoncontracting)
    {w : List T} (hw : w ∈ G.language) :
    ∃ p : (simNTM G).ComputationPath (simFramed G w),
      p.last.Halted ∧ p.last.output = [.leftEnd] := by
  cases w with
  | nil =>
    have hrule := hG.mem_language_nil_iff.mp hw
    let p2 : Fin ((simFramed G []).length + 2) := ⟨2, by simp [simFramed]⟩
    let t1 : ℤ → Option (SimSym T G.NT) := Function.update (fun _ => none) 0 (some .leftEnd)
    have h1 : (simNTM G).Step ((simNTM G).initCfg (simFramed G []))
        (mkCfg G [] (some .initCheckEmpty) p2 t1 0 []) := by
      refine ⟨mkAct .pos (some (some .leftEnd)) .zero none (some .initCheckEmpty),
        ⟨inputSymbol_simFramed_zero (by simp [MultiTapeNTM.initCfg, Cfg.init, simFramed]), rfl⟩,
        Cfg.ext rfl (by
          apply Fin.ext
          simp only [Action.apply, mkAct, mkCfg]
          rw [val_moveInputPos_pos (by simp [MultiTapeNTM.initCfg, Cfg.init, simFramed])]
          simp only [MultiTapeNTM.initCfg, Cfg.init, p2, simFramed,
            List.length_cons, List.length_append, List.length_map, List.length_nil,
            Fin.val_one'])
          (funext fun i => by fin_cases i; rfl)
          (funext fun i => by fin_cases i; simp [Action.apply, mkAct, mkCfg]) rfl⟩
    have h2 : (simNTM G).Step (mkCfg G [] (some .initCheckEmpty) p2 t1 0 [])
        (mkCfg G [] none p2 t1 0 [.leftEnd]) := by
      refine ⟨mkAct .zero none .zero (some .leftEnd) none,
        Or.inl ⟨inputSymbol_simFramed_right rfl, hrule, rfl⟩,
        Cfg.ext rfl (by simp [Action.apply, mkAct, mkCfg])
          (funext fun i => by fin_cases i; rfl)
          (funext fun i => by fin_cases i; simp [Action.apply, mkAct, mkCfg]) rfl⟩
    obtain ⟨p, hp⟩ := exists_computationPath_of_reflTransGen
      (ReflTransGen.head h1 (ReflTransGen.single h2))
    exact ⟨p, by rw [hp]; rfl, by rw [hp]; rfl⟩
  | cons a rest =>
    set w := a :: rest
    have hne : 1 ≤ w.length := by simp [w]
    have hnc := hG.derives_noncontracting_of_ne_nil (by simp [w]) hw
    obtain ⟨tape₀, hend₀, htw₀, hinit⟩ := reaches_init_to_seek (G := G) hne
    have hSim : ∀ u, ReflTransGen G.ProducesNoncontracting [.nonterminal G.initial] u →
        u.length ≤ w.length →
        ∃ tape : ℤ → Option (SimSym T G.NT),
          Endmarked tape w.length ∧
          TapeWord tape w.length (u.map .sym ++ List.replicate (w.length - u.length) .pad) ∧
          ∃ pos : ℕ, pos ≤ w.length + 1 ∧
            ReflTransGen (simNTM G).Step ((simNTM G).initCfg (simFramed G w))
              (mkCfg G w (some .seek) ⟨w.length + 2, by rw [simFramed_getElem]; omega⟩
                tape pos []) := by
      intro u hder huLen
      induction hder with
      | refl => exact ⟨tape₀, hend₀, htw₀, w.length, by omega, hinit⟩
      | @tail b c hprev hstep ih =>
        have hbLen : b.length ≤ w.length := hstep.length_le.trans huLen
        obtain ⟨tape, hend, htw, pos, hpos, hreach⟩ := ih hbLen
        obtain ⟨p, d, s, ⟨hd, hlen⟩, rfl, rfl⟩ := hstep
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hd
        have hmove := reaches_seek_move htw hend
          (inPos := ⟨w.length + 2, by rw [simFramed_getElem]; omega⟩)
          hpos (show 1 + p.length ≤ w.length + 1 by simp at hbLen; omega)
        obtain ⟨tape', hend', htw', pos', hpos', happly⟩ :=
          reaches_applyRule (r := ⟨idx, hidx⟩) hlen huLen htw hend
        exact ⟨tape', hend', htw', pos', hpos', (hreach.trans hmove).trans happly⟩
    obtain ⟨tapeF, hendF, htwF, posF, hposF, hreachF⟩ :=
      hSim (w.map Symbol.terminal) hnc (by simp)
    obtain ⟨c', hhalt, hout, hver⟩ := reaches_verify hne (by simpa using htwF) hendF hposF
    obtain ⟨p, hp⟩ := exists_computationPath_of_reflTransGen (hreachF.trans hver)
    exact ⟨p, hp ▸ hhalt, hp ▸ hout⟩

/-- **Grammar-to-LBA translation** [Mateescu and Salomaa, Section 2.4][MateescuSalomaa1997]:
every noncontracting (and in particular every context-sensitive) grammar `G` over a finite
terminal alphabet `T` is recognized by a linear-bounded automaton `M` with matching language and
explicit linear work-tape bound `1 * w.length + 2` (`w.length + 2`, the length of the endmarked
input `¢ w $`). -/
theorem IsNoncontracting.exists_linearBoundedAutomaton [Finite T] {G : PhraseStructureGrammar T}
    (hG : G.IsNoncontracting) :
    ∃ M : LinearBoundedAutomaton T,
      M.language = G.language ∧ M.spaceCoeff = 1 ∧ M.spaceConst = 2 := by
  let M : LinearBoundedAutomaton T := {
    Symbol := SimSym T G.NT
    finiteSymbol := have := G.finiteNT; finite_simSym
    State := SimState T G
    finiteState := finite_simState G
    embed := simEmbed G
    leftEnd := .leftEnd
    rightEnd := .rightEnd
    leftEnd_ne_rightEnd := by intro h; cases h
    leftEnd_notMem_range := by rintro ⟨a, ha⟩; cases ha
    rightEnd_notMem_range := by rintro ⟨a, ha⟩; cases ha
    acceptSymbol := .leftEnd
    ntm := simNTM G
    spaceCoeff := 1
    spaceConst := 2
    runsInLinearSpace := simNTM_runsInSpace G
  }
  refine ⟨M, ?_, rfl, rfl⟩
  ext w
  simp only [LinearBoundedAutomaton.mem_language_iff, LinearBoundedAutomaton.Accepts]
  exact ⟨simNTM_sound, simNTM_complete hG⟩

end GrammarToLBA

end Cslib.PhraseStructureGrammar
