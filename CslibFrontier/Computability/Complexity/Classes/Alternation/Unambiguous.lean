/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Alternation
public import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial

/-!
# Unambiguous alternating polynomial time

An existential node has at most one accepting child, and a universal node at most one rejecting
child. This restriction applies globally throughout the computation tree, including descendants of
a branch that does not determine its parent's result. We use the binary branching model, counting
the two moves separately, as in the binary normal form of
[Niedermeier and Rossmanith][NiedermeierRossmanith1998], Definition 11 and Theorem 13.

Unlike ordinary `Cslib.Complexity.AP`, the unambiguity condition constrains every reachable node,
and unlike promise or undefined-behavior conventions, the machine is required to be globally
unambiguous on every encoded input. A separate all-branches polynomial halting clock
(`Turing.MultiTapeATM.DecidesInTime`) ensures that clock exhaustion cannot hide an ambiguous
running subtree. The test suite provides concrete finite-machine witnesses both inside `UAP` and
failing `UnambiguousWithin` on an unused branch.

## Main definitions

* `Turing.MultiTapeATM.UnambiguousWithin`: local unambiguity throughout a clocked tree.
* `Cslib.Complexity.UAP`: languages decided in alternating polynomial time under that restriction.

## Main results

* `Cslib.Complexity.UAP_subset_AP`: forgetting the unambiguity restriction gives `AP`.
* `Cslib.Complexity.P_subset_UAP`: deterministic polynomial time embeds into `UAP` by sending the
  unused existential move to an immediate rejecting halt.
* `Cslib.Complexity.compl_mem_UAP_iff`: `UAP` is closed under complement.

## References

* [R. Niedermeier, P. Rossmanith, *Unambiguous Computations and Locally Definable Acceptance
  Types*][NiedermeierRossmanith1998]
-/

public section

namespace Turing.MultiTapeATM

/-- Every existential node before the clock expires has at most one accepting move.
Every universal node has at most one rejecting move. Child values use the remaining clock.
A separate halting condition is needed to guarantee that the clock includes the whole tree. -/
@[expose] def UnambiguousWithin {k : ℕ} {State : Type} (M : MultiTapeATM k Bool State)
    {input : List Bool} : ℕ → Cfg k Bool State input → Prop
  | 0, _ => True
  | n + 1, c => match c.state with
    | none => True
    | some q =>
      (if M.universal q then
        M.AcceptsWithin n (M.next false c) ∨ M.AcceptsWithin n (M.next true c)
      else
        ¬ (M.AcceptsWithin n (M.next false c) ∧ M.AcceptsWithin n (M.next true c))) ∧
      ∀ b, M.UnambiguousWithin n (M.next b c)

/-! ### Complementing an alternating machine -/

/-- Track whether the original output tape is `[]` (`none`), `[true]` (`some true`), or any other
word (`some false`). -/
private def outTag : List Bool → Option Bool
  | [] => none
  | [true] => some true
  | _ => some false

/-- The tag of an output word after one more optional symbol is emitted
(`outTag_append`). -/
private def updateOutTag : Option Bool → Option Bool → Option Bool
  | s, none => s
  | none, some true => some true
  | _, some _ => some false

private theorem outTag_append (l : List Bool) (o : Option Bool) :
    outTag (l ++ o.toList) = updateOutTag (outTag l) o := by
  cases o with
  | none => simp [updateOutTag]
  | some b =>
    cases l with
    | nil => cases b <;> rfl
    | cons x xs =>
      cases xs with
      | nil => cases x <;> cases b <;> rfl
      | cons y ys => simp [outTag, updateOutTag]

private theorem outTag_eq_some_true_iff (l : List Bool) :
    outTag l = some true ↔ l = [true] := by
  cases l with
  | nil => simp [outTag]
  | cons x xs =>
    cases xs with
    | nil => cases x <;> simp [outTag]
    | cons y ys => simp [outTag]

/-- The complement's action for an action of the original machine: the same tape moves, with the
output withheld while running and the opposite verdict emitted on halting. -/
private def complementAction {k : ℕ} {State : Type} (s : Option Bool)
    (act : Turing.Action k Bool State) : Turing.Action k Bool (State × Option Bool) where
  inputTape := act.inputTape
  workTapes := act.workTapes
  output := match act.state with
    | some _ => none
    | none => if updateOutTag s act.output = some true then none else some true
  state := act.state.map fun q' => (q', updateOutTag s act.output)

/-- Flip existential and universal states and negate the halted `[true]` acceptance condition by
tracking whether the simulated output word equals `[true]` in the finite control. -/
private def complement {k : ℕ} {State : Type} (M : MultiTapeATM k Bool State) :
    MultiTapeATM k Bool (State × Option Bool) where
  toPTM :=
    { initial := (M.toPTM.initial, none)
      tr := fun ⟨q, s⟩ symbol work _ b =>
        .step (complementAction s (M.action q symbol work b)) Empty.elim Empty.elim }
  universal := fun ⟨q, _⟩ => !M.universal q

/-- The simulation relation between a configuration of a machine and one of its complement: the
tapes agree, and the complement either runs in the same state with the output tag in its control,
or has halted with the opposite verdict. -/
private structure ComplementRel {k : ℕ} {State : Type} {input : List Bool}
    (c : Cfg k Bool State input) (c' : Cfg k Bool (State × Option Bool) input) : Prop where
  inputPos : c'.inputPos = c.inputPos
  workTapes : c'.workTapes = c.workTapes
  workTapePos : c'.workTapePos = c.workTapePos
  state : match c.state with
    | none => c'.state = none ∧ (c'.output = [true] ↔ c.output ≠ [true])
    | some q => c'.state = some (q, outTag c.output) ∧ c'.output = []

/-- At a halted configuration the complement has halted with the opposite verdict. -/
private theorem ComplementRel.of_halted {k : ℕ} {State : Type} {input : List Bool}
    {c : Cfg k Bool State input} {c' : Cfg k Bool (State × Option Bool) input}
    (h : ComplementRel c c') (hcs : c.state = none) :
    c'.state = none ∧ (c'.output = [true] ↔ c.output ≠ [true]) := by
  have hst := h.state
  rw [hcs] at hst
  exact hst

/-- At a running configuration the complement runs in the same state, remembers the output so
far in its control, and has emitted nothing. -/
private theorem ComplementRel.of_state {k : ℕ} {State : Type} {input : List Bool}
    {c : Cfg k Bool State input} {c' : Cfg k Bool (State × Option Bool) input}
    (h : ComplementRel c c') {q : State} (hcs : c.state = some q) :
    c'.state = some (q, outTag c.output) ∧ c'.output = [] := by
  have hst := h.state
  rw [hcs] at hst
  exact hst

private theorem complementRel_init {k : ℕ} {State : Type} (M : MultiTapeATM k Bool State)
    (input : List Bool) :
    ComplementRel (M.toPTM.toNTM.initCfg input) (M.complement.toPTM.toNTM.initCfg input) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem complementRel_next {k : ℕ} {State : Type} (M : MultiTapeATM k Bool State)
    {input : List Bool} {c : Cfg k Bool State input}
    {c' : Cfg k Bool (State × Option Bool) input} (h : ComplementRel c c') (b : Bool) :
    ComplementRel (M.next b c) (M.complement.next b c') := by
  rcases hcs : c.state with _ | q
  · rw [M.next_of_halted hcs, M.complement.next_of_halted (h.of_halted hcs).1]
    exact h
  · have hst := h.of_state hcs
    have hin : c'.inputSymbol = c.inputSymbol := by
      simp only [Cfg.inputSymbol, h.inputPos]
    have hws : c'.workTapeSymbols = c.workTapeSymbols := by
      funext i
      simp only [Cfg.workTapeSymbols, h.workTapes, h.workTapePos]
    rw [M.next_of_state hcs, M.complement.next_of_state hst.1, hin, hws]
    change ComplementRel ((M.action q c.inputSymbol c.workTapeSymbols b).apply c)
      ((complementAction (outTag c.output)
        (M.action q c.inputSymbol c.workTapeSymbols b)).apply c')
    set act := M.action q c.inputSymbol c.workTapeSymbols b
    refine ⟨by simp [Action.apply, complementAction, h.inputPos],
      by funext i; simp [Action.apply, complementAction, h.workTapes, h.workTapePos],
      by funext i; simp [Action.apply, complementAction, h.workTapePos], ?_⟩
    rcases hact : act.state with _ | q'
    · simp only [Action.apply, complementAction, hact, Option.map_none, hst.2, List.nil_append,
        true_and, ← outTag_append, outTag_eq_some_true_iff]
      split_ifs with hout <;> simp [hout]
    · simp only [Action.apply, complementAction, hact, Option.map_some, hst.2, List.nil_append,
        Option.toList_none, outTag_append, and_self]

private theorem complementRel_stepCoins {k : ℕ} {State : Type} (M : MultiTapeATM k Bool State)
    {input : List Bool} (coins : List Bool) {c : Cfg k Bool State input}
    {c' : Cfg k Bool (State × Option Bool) input} (h : ComplementRel c c') :
    ComplementRel (M.toPTM.stepCoins coins c) (M.complement.toPTM.stepCoins coins c') := by
  induction coins generalizing c c' with
  | nil => exact h
  | cons b coins ih =>
    rw [M.stepCoins_cons, M.complement.stepCoins_cons]
    exact ih (complementRel_next M h b)

private theorem runsInTime_complement {k : ℕ} {State : Type} (M : MultiTapeATM k Bool State)
    {input : List Bool} {t : ℕ} (h : M.toPTM.toNTM.RunsInTime input t) :
    M.complement.toPTM.toNTM.RunsInTime input t := by
  refine runsInTime_iff_stepCoins.mpr fun coins hlen => ?_
  exact ((complementRel_stepCoins M coins (complementRel_init M input)).of_halted
    (state_stepCoins_eq_none h hlen)).1

private theorem acceptsWithin_complement_iff {k : ℕ} {State : Type} (M : MultiTapeATM k Bool State)
    {input : List Bool} {n : ℕ} {c : Cfg k Bool State input}
    {c' : Cfg k Bool (State × Option Bool) input} (hrel : ComplementRel c c')
    (hhalt : ∀ coins : List Bool, coins.length = n → (M.toPTM.stepCoins coins c).state = none) :
    M.complement.AcceptsWithin n c' ↔ ¬ M.AcceptsWithin n c := by
  induction n generalizing c c' with
  | zero =>
    have hcs : c.state = none := hhalt [] rfl
    have hst := hrel.of_halted hcs
    simp only [AcceptsWithin, hcs, hst.1, true_and]
    exact hst.2
  | succ n ih =>
    rcases hcs : c.state with _ | q
    · have hst := hrel.of_halted hcs
      rw [M.complement.acceptsWithin_of_halted hst.1, M.acceptsWithin_of_halted hcs]
      exact hst.2
    · have hst := hrel.of_state hcs
      have hchild : ∀ b,
          M.complement.AcceptsWithin n (M.complement.next b c') ↔
            ¬ M.AcceptsWithin n (M.next b c) := fun b =>
        ih (complementRel_next M hrel b) fun coins hlen => by
          simpa only [M.stepCoins_cons] using hhalt (b :: coins) (by simp [hlen])
      cases hu : M.universal q with
      | false =>
        rw [M.acceptsWithin_succ_of_existential hcs hu,
          M.complement.acceptsWithin_succ_of_universal hst.1 (by simp [complement, hu])]
        simp only [hchild, not_exists]
      | true =>
        rw [M.acceptsWithin_succ_of_universal hcs hu,
          M.complement.acceptsWithin_succ_of_existential hst.1 (by simp [complement, hu])]
        simp only [hchild, not_forall]

private theorem unambiguousWithin_complement_iff {k : ℕ} {State : Type}
    (M : MultiTapeATM k Bool State) {input : List Bool} {n : ℕ} {c : Cfg k Bool State input}
    {c' : Cfg k Bool (State × Option Bool) input} (hrel : ComplementRel c c')
    (hhalt : ∀ coins : List Bool, coins.length = n → (M.toPTM.stepCoins coins c).state = none) :
    M.complement.UnambiguousWithin n c' ↔ M.UnambiguousWithin n c := by
  induction n generalizing c c' with
  | zero => rfl
  | succ n ih =>
    rcases hcs : c.state with _ | q
    · simp only [UnambiguousWithin, hcs, (hrel.of_halted hcs).1]
    · have hst := hrel.of_state hcs
      have hsub : ∀ b coins, coins.length = n →
          (M.toPTM.stepCoins coins (M.next b c)).state = none := fun b coins hlen => by
        simpa only [M.stepCoins_cons] using hhalt (b :: coins) (by simp [hlen])
      have hacc : ∀ b,
          M.complement.AcceptsWithin n (M.complement.next b c') ↔
            ¬ M.AcceptsWithin n (M.next b c) := fun b =>
        acceptsWithin_complement_iff M (complementRel_next M hrel b) (hsub b)
      have hunamb : ∀ b,
          M.complement.UnambiguousWithin n (M.complement.next b c') ↔
            M.UnambiguousWithin n (M.next b c) := fun b =>
        ih (complementRel_next M hrel b) (hsub b)
      have huniv : M.complement.universal (q, outTag c.output) = !M.universal q := rfl
      simp only [UnambiguousWithin, hcs, hst.1, huniv, hacc, hunamb]
      cases M.universal q <;>
        simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
        exact and_congr_left fun _ => by tauto

/-! ### Embedding deterministic machines into unambiguous alternating machines -/

/-- Embed a deterministic machine into an existential alternating machine whose `true` move
follows the deterministic transition and whose `false` move halts immediately with a `false`
symbol appended to the output (preventing output `[true]`). -/
private noncomputable def ofDeterministic {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) : MultiTapeATM k Bool State where
  toPTM :=
    { initial := tm.q₀
      tr := fun q symbol work _ b =>
        if b then
          .step (tm.tr q symbol work) Empty.elim Empty.elim
        else
          .step ⟨0, fun _ => (none, 0), some false, none⟩ Empty.elim Empty.elim }
  universal _ := false

private theorem next_ofDeterministic_true {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) {input : List Bool} (c : Cfg k Bool State input) :
    (ofDeterministic tm).next true c = tm.step c := by
  rcases hcs : c.state with _ | q
  · rw [(ofDeterministic tm).next_of_halted hcs, MultiTapeTM.step_of_halt hcs]
  · rw [(ofDeterministic tm).next_of_state hcs, MultiTapeTM.step_of_state hcs]
    rfl

private theorem next_ofDeterministic_false_of_state {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) {input : List Bool} {c : Cfg k Bool State input} {q : State}
    (hcs : c.state = some q) :
    ((ofDeterministic tm).next false c).state = none ∧
      ((ofDeterministic tm).next false c).output = c.output ++ [false] := by
  rw [(ofDeterministic tm).next_of_state hcs]
  exact ⟨rfl, rfl⟩

private theorem not_acceptsWithin_ofDeterministic_false {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) {input : List Bool} {n : ℕ} {c : Cfg k Bool State input}
    {q : State} (hcs : c.state = some q) :
    ¬ (ofDeterministic tm).AcceptsWithin n ((ofDeterministic tm).next false c) := by
  have ⟨hhalted, hout⟩ := next_ofDeterministic_false_of_state tm hcs
  rw [(ofDeterministic tm).acceptsWithin_of_halted hhalted, hout]
  intro h
  have hlast := congrArg List.getLast? h
  simp at hlast

private theorem unambiguousWithin_ofDeterministic {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) {input : List Bool} (n : ℕ) (c : Cfg k Bool State input) :
    (ofDeterministic tm).UnambiguousWithin n c := by
  induction n generalizing c with
  | zero => trivial
  | succ n ih =>
    rcases hcs : c.state with _ | q
    · simp only [UnambiguousWithin, hcs]
    · simp only [UnambiguousWithin, hcs, ofDeterministic, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun ⟨hfalse, _⟩ => not_acceptsWithin_ofDeterministic_false tm hcs hfalse,
        fun b => ih ((ofDeterministic tm).next b c)⟩

private theorem acceptsWithin_ofDeterministic_iff {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) {input : List Bool} (n : ℕ) (c : Cfg k Bool State input) :
    (ofDeterministic tm).AcceptsWithin n c ↔
      (tm.runFrom c n).state = none ∧ (tm.runFrom c n).output = [true] := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rcases hcs : c.state with _ | q
    · rw [(ofDeterministic tm).acceptsWithin_of_halted hcs,
        tm.runFrom_eq_of_halt c (Nat.zero_le (n + 1)) hcs]
      simp [MultiTapeTM.runFrom, hcs]
    · rw [(ofDeterministic tm).acceptsWithin_succ_of_existential hcs rfl]
      constructor
      · rintro ⟨b, hb⟩
        cases b with
        | false => exact False.elim (not_acceptsWithin_ofDeterministic_false tm hcs hb)
        | true =>
          rw [next_ofDeterministic_true, ih] at hb
          simpa only [MultiTapeTM.runFrom, Function.iterate_succ_apply] using hb
      · intro h
        refine ⟨true, ?_⟩
        rw [next_ofDeterministic_true, ih]
        simpa only [MultiTapeTM.runFrom, Function.iterate_succ_apply] using h

private theorem state_stepCoins_ofDeterministic_eq_none {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) {input : List Bool} (coins : List Bool)
    {c : Cfg k Bool State input} (h : (tm.runFrom c coins.length).state = none) :
    ((ofDeterministic tm).toPTM.stepCoins coins c).state = none := by
  induction coins generalizing c with
  | nil => exact h
  | cons b coins ih =>
    rw [(ofDeterministic tm).stepCoins_cons]
    rcases hcs : c.state with _ | q
    · rw [(ofDeterministic tm).next_of_halted hcs, (ofDeterministic tm).stepCoins_of_halted hcs]
      exact hcs
    · cases b with
      | false =>
        have hhalted := (next_ofDeterministic_false_of_state tm hcs).1
        rw [(ofDeterministic tm).stepCoins_of_halted hhalted]
        exact hhalted
      | true =>
        rw [next_ofDeterministic_true]
        exact ih (by simpa only [MultiTapeTM.runFrom, List.length_cons,
          Function.iterate_succ_apply] using h)

end Turing.MultiTapeATM

namespace Cslib.Complexity

open Turing

variable {α : Type} {enc : α ↪ List Bool} {A : Set α}

/-- Unambiguous alternating polynomial time, with one finite machine and a polynomial clock
[Niedermeier and Rossmanith, Definition 11 and Theorem 13][NiedermeierRossmanith1998]. -/
@[expose] def UAP (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (t : α → ℕ), MultiTapeTM.PolyBounded (fun a => (enc a).length) t ∧
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : MultiTapeATM k Bool State),
      M.DecidesInTime enc A t ∧
      ∀ a, M.UnambiguousWithin (t a) (M.toPTM.toNTM.initCfg (enc a))}

/-- Forgetting the unambiguity restriction gives ordinary alternating polynomial time. -/
theorem UAP_subset_AP : UAP enc ⊆ AP enc := by
  rintro A ⟨t, ht, k, State, hfinite, M, hM, _⟩
  exact ⟨t, ht, k, State, hfinite, M, hM⟩

/-- **Deterministic polynomial time is contained in `UAP`**: simulate the deterministic machine on
the `true` move of an existential alternating machine while sending every `false` move to an
immediate rejecting halt. -/
theorem P_subset_UAP : P enc ⊆ UAP enc := by
  rintro A ⟨f, ⟨t, s, ht, _, k, State, hfinite, tm, htm⟩, hA⟩
  let M := MultiTapeATM.ofDeterministic tm
  refine ⟨fun a => t (enc a).length,
    MultiTapeTM.PolyBounded.of_polynomiallyBounded (fun a => (enc a).length) ht,
    k, State, hfinite, M, fun a => ?_,
    fun a => MultiTapeATM.unambiguousWithin_ofDeterministic tm _ _⟩
  have hhalt : (tm.runFrom (tm.initCfg (enc a)) (t (enc a).length)).state = none :=
    (htm a).2.1 (MultiTapeNTM.ComputationPath.ofDeterministic tm (enc a) (t (enc a).length)) le_rfl
  have hrun : M.toPTM.toNTM.RunsInTime (enc a) (t (enc a).length) :=
    MultiTapeATM.runsInTime_iff_stepCoins.mpr fun coins hlen =>
      MultiTapeATM.state_stepCoins_ofDeterministic_eq_none tm coins (hlen ▸ hhalt)
  refine ⟨hrun, ?_⟩
  rw [MultiTapeATM.accepts_iff_acceptsWithin hrun]
  change a ∈ A ↔ M.AcceptsWithin (t (enc a).length) (tm.initCfg (enc a))
  rw [MultiTapeATM.acceptsWithin_ofDeterministic_iff, and_iff_right hhalt]
  obtain ⟨u, hu, hout⟩ := (htm a).1
  have heq : tm.runFrom (tm.initCfg (enc a)) (t (enc a).length) =
      tm.runFrom (tm.initCfg (enc a)) u := by
    rcases le_total u (t (enc a).length) with hle | hle
    · exact tm.runFrom_eq_of_halt _ hle hu
    · exact (tm.runFrom_eq_of_halt _ hle hhalt).symm
  rw [heq, hout, hA a]
  cases f a <;> simp [MultiTapeTM.encBool]

private theorem compl_mem_UAP (hA : A ∈ UAP enc) : Aᶜ ∈ UAP enc := by
  obtain ⟨t, ht, k, State, hfinite, M, hM, hunamb⟩ := hA
  refine ⟨t, ht, k, State × Option Bool, inferInstance, M.complement, fun a => ?_, fun a => ?_⟩
  · have hrun : M.complement.toPTM.toNTM.RunsInTime (enc a) (t a) :=
      MultiTapeATM.runsInTime_complement M (hM a).1
    refine ⟨hrun, ?_⟩
    rw [Set.mem_compl_iff, (hM a).2, MultiTapeATM.accepts_iff_acceptsWithin (hM a).1,
      MultiTapeATM.accepts_iff_acceptsWithin hrun,
      MultiTapeATM.acceptsWithin_complement_iff M (MultiTapeATM.complementRel_init M (enc a))
        fun _ hlen => MultiTapeATM.state_stepCoins_eq_none (hM a).1 hlen]
  · exact (MultiTapeATM.unambiguousWithin_complement_iff M
      (MultiTapeATM.complementRel_init M (enc a))
      fun _ hlen => MultiTapeATM.state_stepCoins_eq_none (hM a).1 hlen).mpr (hunamb a)

/-- **`UAP` is closed under complement**: exchanging existential and universal states while
negating the halted acceptance condition preserves global tree unambiguity. -/
theorem compl_mem_UAP_iff : Aᶜ ∈ UAP enc ↔ A ∈ UAP enc :=
  ⟨fun h => compl_compl A ▸ compl_mem_UAP h, compl_mem_UAP⟩

end Cslib.Complexity
