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

Exercises both directions of the paired-polarity circuit/protocol correspondence:
* `circuitToKw` followed by `kwToCircuit` on a circuit combining `.input`, `.const`, `.or`, and
  `.not`, verifying gate round-trip, synthesis soundness, `notCount` bound, and disjointness;
* a custom sparse-portal `ConsistentKwProtocol` with portal ID `2 : Fin 3` for `1` negation gate
  over `{.input, .and, .not}`, verifying synthesis to `NotCircuit` and concrete outputs.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Boolean.KtTournament.KwProtocol

open Cslib.Circuits.Boolean.KtTournament

/-- Concrete 1-input 1-NOT circuit computing `fun x => !(x 0 || false)`:
wire 0 is `.input 0`, wire 1 is `.const false`, wire 2 is `.or 0 1`, wire 3 is `.not 2`. -/
private def negConstCircuit : NotCircuit 1 4 where
  gates
    | ⟨0, _⟩ => .input 0
    | ⟨1, _⟩ => .const false
    | ⟨2, _⟩ => .or ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
    | ⟨3, _⟩ => .not ⟨2, Nat.lt_succ_self 2⟩
  outputs := [⟨3, Nat.lt_succ_self 3⟩]

private def negConstFn (x : Fin 1 → Bool) : Bool :=
  !x 0

private theorem negConstCircuit_computes (x : Fin 1 → Bool) :
    negConstCircuit.evalWire x ⟨3, Nat.lt_succ_self 3⟩ = negConstFn x := by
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

private noncomputable def negConstProto : ConsistentKwProtocol 1 1 4 negConstFn :=
  circuitToKw negConstCircuit ⟨3, by decide⟩ negConstFn negConstCircuit_computes

example : (kwToCircuit negConstProto).gates = negConstCircuit.gates :=
  funext (kwToCircuit_circuitToKw_gates negConstCircuit ⟨3, by decide⟩ negConstFn
    negConstCircuit_computes)

example : (kwToCircuit negConstProto).notCount ≤ 1 :=
  kwToCircuit_notCount_le negConstProto

example (x : Fin 1 → Bool) :
    (kwToCircuit negConstProto).evalWire x negConstProto.dag.root = negConstFn x :=
  kwToCircuit_computes negConstProto x

example (u : Fin 4) (y : Fin 1 → Bool) :
    ¬(negConstProto.rectB u .pos y ∧ negConstProto.rectB u .neg y) :=
  negConstProto.disjoint_B u y

/-- Target function `x 0 && !x 1` for a sparse-portal custom protocol with `t = 3` portals
(`portalOf` assigns the single negation gate at wire 2 to portal `2 : Fin 3`). -/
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

example : (kwToCircuit sparseProto).notCount ≤ 3 :=
  kwToCircuit_notCount_le sparseProto

example (x : Fin 2 → Bool) :
    (kwToCircuit sparseProto).evalWire x sparseProto.dag.root = andNotFn x :=
  kwToCircuit_computes sparseProto x

example (u : Fin 4) (x : Fin 2 → Bool) :
    ¬(sparseProto.rectA u .pos x ∧ sparseProto.rectA u .neg x) :=
  sparseProto.disjoint_A u x

end CslibFrontierTests.Computability.Circuit.Boolean.KtTournament.KwProtocol
