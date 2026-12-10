/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.KtTournament.KwProtocol

/-!
# Checked tests for `KtTournament.KwProtocol`

Exercises concrete boundary behavior in both directions of the paired-polarity circuit/protocol
correspondence:
* `circuitToKw` followed by `kwToCircuit` on a multi-output circuit whose selected wire `out = 3`
  has a parent computing the same function and differs from `outputs = [0, 4]`, verifying the
  recovered root/output list, canonical portal label, negation wire, rectangle membership, and
  concrete evaluation on both input fibers;
* a custom sparse-portal `ConsistentKwProtocol` with portal label `2 : Fin 3` assigned to its
  unique negation gate at wire `2` over `{.input, .and, .not}`, verifying concrete negation count,
  negation wire, portal label, and synthesized circuit outputs on both input fibers.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Boolean.KtTournament.KwProtocol

open Cslib.Circuits.Boolean.KtTournament

/-- Concrete 1-input 1-NOT circuit with two designated outputs `[0, 4]` and a selected non-output
wire `3` that has a parent (`wire 4`) computing the same function `!x 0`:
wire 0 is `.input 0`, wire 1 is `.const false`, wire 2 is `.or 0 1`, wire 3 is `.not 2`, and
wire 4 is `.or 3 1`. -/
private def negConstCircuit : NotCircuit 1 5 where
  gates
    | ⟨0, _⟩ => .input 0
    | ⟨1, _⟩ => .const false
    | ⟨2, _⟩ => .or ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
    | ⟨3, _⟩ => .not ⟨2, Nat.lt_succ_self 2⟩
    | ⟨4, _⟩ => .or ⟨3, Nat.lt_succ_self 3⟩ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩
  outputs := [⟨0, by decide⟩, ⟨4, by decide⟩]

private def negConstFn (x : Fin 1 → Bool) : Bool :=
  !x 0

private theorem negConstCircuit_computes (x : Fin 1 → Bool) :
    negConstCircuit.evalWire x ⟨3, by decide⟩ = negConstFn x := by
  rw [NotCircuit.evalWire_eq_match]
  change (!negConstCircuit.evalWire x ⟨2, by decide⟩) = !x 0
  rw [NotCircuit.evalWire_eq_match]
  change (!(negConstCircuit.evalWire x ⟨0, by decide⟩ ||
      negConstCircuit.evalWire x ⟨1, by decide⟩)) = !x 0
  rw [NotCircuit.evalWire_eq_match]
  have h1 : negConstCircuit.evalWire x ⟨1, by decide⟩ = false := by
    rw [NotCircuit.evalWire_eq_match]
    rfl
  rw [h1, Bool.or_false]
  rfl

private noncomputable def negConstProto : ConsistentKwProtocol 1 1 5 negConstFn :=
  circuitToKw negConstCircuit ⟨3, by decide⟩ negConstFn negConstCircuit_computes

private theorem negConstProto_gates :
    (kwToCircuit negConstProto).gates = negConstCircuit.gates :=
  funext (kwToCircuit_circuitToKw_gates negConstCircuit ⟨3, by decide⟩ negConstFn
    negConstCircuit_computes)

private theorem negConstProto_notCount :
    (kwToCircuit negConstProto).notCount = 1 := by
  have h : (kwToCircuit negConstProto).notCount = negConstCircuit.notCount := by
    simp only [NotCircuit.notCount, NotCircuit.notList, NotCircuit.isNotGate, negConstProto_gates]
  exact h.trans rfl

private theorem negConstProto_zero_lt_notCount :
    0 < (kwToCircuit negConstProto).notCount := by
  rw [negConstProto_notCount]
  exact Nat.zero_lt_one

/-- Synthesizing from `circuitToKw` recovers the chosen wire `3` as its sole output, distinct from
the original circuit's designated output list `[0, 4]`. -/
example :
    negConstProto.dag.root = ⟨3, by decide⟩ ∧
    (kwToCircuit negConstProto).outputs = [⟨3, by decide⟩] ∧
    (kwToCircuit negConstProto).outputs ≠ negConstCircuit.outputs := by
  have hroot : negConstProto.dag.root = ⟨3, by decide⟩ :=
    circuitToKw_root negConstCircuit ⟨3, by decide⟩ negConstFn negConstCircuit_computes
  refine ⟨hroot, ?_, ?_⟩
  · change [negConstProto.dag.root] = [⟨3, by decide⟩]
    rw [hroot]
  · change [negConstProto.dag.root] ≠ [⟨0, by decide⟩, ⟨4, by decide⟩]
    rw [hroot]
    decide

/-- Canonical portal assignment of `circuitToKw` maps the unique negation position `0` (wire `3`)
to portal `0` in `Fin 1`, and the synthesized circuit evaluates to `negConstFn` on both input fibers
at wire `3`. -/
example :
    (kwToCircuit negConstProto).notGate ⟨0, negConstProto_zero_lt_notCount⟩ = ⟨3, by decide⟩ ∧
    (negConstProto.dag.portalOf ⟨0, negConstProto_zero_lt_notCount⟩).val = 0 ∧
    (kwToCircuit negConstProto).evalWire (fun _ => false) ⟨3, by decide⟩ = true ∧
    (kwToCircuit negConstProto).evalWire (fun _ => true) ⟨3, by decide⟩ = false := by
  have hroot : negConstProto.dag.root = ⟨3, by decide⟩ :=
    circuitToKw_root negConstCircuit ⟨3, by decide⟩ negConstFn negConstCircuit_computes
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hlist : (kwToCircuit negConstProto).notList = negConstCircuit.notList := by
      simp only [NotCircuit.notList, NotCircuit.isNotGate, negConstProto_gates]
    have hget : (kwToCircuit negConstProto).notGate ⟨0, negConstProto_zero_lt_notCount⟩ =
        (kwToCircuit negConstProto).notList[0]'negConstProto_zero_lt_notCount :=
      List.get_eq_getElem
    rw [hget]
    simp only [hlist]
    rfl
  · exact circuitToKw_portalOf_val negConstCircuit ⟨3, by decide⟩ negConstFn
      negConstCircuit_computes ⟨0, negConstProto_zero_lt_notCount⟩
  · rw [← hroot, kwToCircuit_computes]
    rfl
  · rw [← hroot, kwToCircuit_computes]
    rfl

/-- Concrete rectangle boundary check via `circuitToKw_rectA_iff`: `x = false` enters the positive
rectangle at wire `3` and is excluded from the positive rectangle at the `.const false` wire `1`. -/
example :
    negConstProto.rectA ⟨3, by decide⟩ .pos (fun _ => false) ∧
    ¬negConstProto.rectA ⟨1, by decide⟩ .pos (fun _ => false) := by
  refine ⟨?_, ?_⟩
  · exact (circuitToKw_rectA_iff negConstCircuit ⟨3, by decide⟩ negConstFn
      negConstCircuit_computes ⟨3, by decide⟩ .pos (fun _ => false)).mpr
      ⟨rfl, negConstCircuit_computes (fun _ => false)⟩
  · intro h
    have hval := ((circuitToKw_rectA_iff negConstCircuit ⟨3, by decide⟩ negConstFn
      negConstCircuit_computes ⟨1, by decide⟩ .pos (fun _ => false)).mp h).2
    rw [NotCircuit.evalWire_eq_match] at hval
    exact Bool.noConfusion hval

/-- Target function `x 0 && !x 1` for a sparse-portal custom protocol with `t = 3` portals
(`portalOf` assigns the single negation gate at wire `2` to portal `2 : Fin 3`). -/
private def andNotFn (x : Fin 2 → Bool) : Bool :=
  x 0 && !x 1

private def sparseGates : (k : Fin 4) → Gate 2 k.val
  | ⟨0, _⟩ => .input 0
  | ⟨1, _⟩ => .input 1
  | ⟨2, _⟩ => .not ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
  | ⟨3, _⟩ => .and ⟨0, Nat.zero_lt_succ 2⟩
      ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩

private def sparseNotDAG : UnpolDAG 2 3 4 where
  gates := sparseGates
  root := ⟨3, by decide⟩
  portalOf :=
    ⟨fun _ => ⟨2, by decide⟩,
     fun a b _ => by
       have ha : a.val < 1 := a.isLt
       have hb : b.val < 1 := b.isLt
       exact Fin.ext (by omega)⟩

private def sparseExpectedA (u : Fin 4) (σ : Polarity) (x : Fin 2 → Bool) : Prop :=
  andNotFn x = true ∧
    match u.val, σ with
    | 0, .pos => x 0 = true
    | 0, .neg => x 0 = false
    | 1, .pos => x 1 = true
    | 1, .neg => x 1 = false
    | 2, .pos => x 1 = false
    | 2, .neg => x 1 = true
    | 3, .pos => True
    | 3, .neg => False
    | _, _ => False

private def sparseExpectedB (u : Fin 4) (σ : Polarity) (y : Fin 2 → Bool) : Prop :=
  andNotFn y = false ∧
    match u.val, σ with
    | 0, .pos => y 0 = false
    | 0, .neg => y 0 = true
    | 1, .pos => y 1 = false
    | 1, .neg => y 1 = true
    | 2, .pos => y 1 = true
    | 2, .neg => y 1 = false
    | 3, .pos => True
    | 3, .neg => False
    | _, _ => False

private def sparseProto : ConsistentKwProtocol 2 3 4 andNotFn where
  dag := sparseNotDAG
  rectA := sparseExpectedA
  rectB := sparseExpectedB
  rectA_sub _ _ _ h := h.1
  rectB_sub _ _ _ h := h.1
  root_cover_A x hx := ⟨hx, trivial⟩
  root_cover_B y hy := ⟨hy, trivial⟩
  input_valid u i hg := by
    rcases u with ⟨u, hu⟩
    match u with
    | 0 =>
      have hi : i = 0 := Gate.input.inj hg.symm
      subst hi
      exact ⟨fun x hx => hx.2, fun y hy => hy.2, fun x hx => hx.2, fun y hy => hy.2⟩
    | 1 =>
      have hi : i = 1 := Gate.input.inj hg.symm
      subst hi
      exact ⟨fun x hx => hx.2, fun y hy => hy.2, fun x hx => hx.2, fun y hy => hy.2⟩
    | 2 => cases hg
    | 3 => cases hg
    | n + 4 => omega
  const_valid u c hg := by
    rcases u with ⟨u, hu⟩
    match u with
    | 0 | 1 | 2 | 3 => cases hg
    | n + 4 => omega
  or_valid u c₁ c₂ hg := by
    rcases u with ⟨u, hu⟩
    match u with
    | 0 | 1 | 2 | 3 => cases hg
    | n + 4 => omega
  and_valid u c₁ c₂ hg := by
    rcases u with ⟨u, hu⟩
    match u with
    | 0 | 1 | 2 => cases hg
    | 3 =>
      injection hg with hc₁ hc₂
      subst hc₁
      subst hc₂
      refine ⟨fun x hx => ?_, fun y hy => ?_, fun x hx => ?_, fun y hy => ?_⟩
      · have h01 := Bool.and_eq_true_iff.mp hx.1
        exact ⟨⟨hx.1, h01.1⟩, ⟨hx.1, by simpa using h01.2⟩⟩
      · have h01 := Bool.and_eq_false_iff.mp hy.1
        cases h01 with
        | inl h0 => exact Or.inl ⟨hy.1, h0⟩
        | inr h1 => exact Or.inr ⟨hy.1, by simpa using h1⟩
      · exact False.elim hx.2
      · exact False.elim hy.2
    | n + 4 => omega
  not_valid u h hg σ := by
    rcases u with ⟨u, hu⟩
    match u with
    | 0 | 1 | 3 => cases hg
    | 2 =>
      injection hg with hh
      subst hh
      cases σ
      · exact ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
      · exact ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
    | n + 4 => omega

/-- Sparse-portal boundary witness: exactly `1` negation gate (strictly below `t = 3`), located at
concrete wire `2`, mapped to sparse portal label `2 : Fin 3`, and synthesized to compute `andNotFn`
on both input fibers. -/
example :
    (kwToCircuit sparseProto).notCount = 1 ∧
    (kwToCircuit sparseProto).notGate ⟨0, by decide⟩ = ⟨2, by decide⟩ ∧
    sparseProto.dag.portalOf ⟨0, by decide⟩ = ⟨2, by decide⟩ ∧
    (kwToCircuit sparseProto).evalWire (fun i => decide (i.val = 0)) ⟨3, by decide⟩ = true ∧
    (kwToCircuit sparseProto).evalWire (fun _ => true) ⟨3, by decide⟩ = false := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · exact (kwToCircuit_computes sparseProto (fun i => decide (i.val = 0))).trans rfl
  · exact (kwToCircuit_computes sparseProto (fun _ => true)).trans rfl

end CslibFrontierTests.Computability.Circuit.Boolean.KtTournament.KwProtocol
