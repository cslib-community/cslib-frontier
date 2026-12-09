/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.ClosedRun
public import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith

/-!
# Invariants of machines with imports, through composition

A machine `M` that imports an interface is run in front of a closed machine `H` answering its
imports. Facts about `M`'s own state are stated about `M`'s activations **against every stateful
oracle**: the oracle stands for whatever answers the activation's device operations and import
calls, so that one hypothesis serves for every `H`.

An activation of `M.comp H` against a stateful oracle `o` is the activation of `M` against the
stateful oracle on `H.State × τ` that runs `H`'s activations against `o`, with the states put back
(`QMachine.runWith_comp_handle_outer`). Every "against every oracle" fact about `M`'s activations
is thereby one about those of `M.comp H`, on `M`'s component of the state. An invariant that
relates the states of **both** machines is read instead from the possible results
(`OracleComp.support`, every reply possible) of `M`'s activation run against `H` placed below it
(`QMachine.comp_handle_run_below`).

## Main definitions

* `QMachine.Preserves M Inv`: every activation from a state `Inv`, against every stateful oracle,
  ends in states `Inv`.

## Main results

* `QMachine.comp_init_eval`, `QMachine.mem_support_comp_init_fst`: the initial law of a
  composition.
* `QMachine.runWith_comp_handle_outer`: an activation of a composition, seen from the outer machine.
* `QMachine.Preserves.of_support`, `QMachine.Preserves.comp`: invariants from possible results, and
  through composition.
* `QMachine.runState_support_inv` (closed `M`), `QMachine.runState_comp_support_inv` (`M.comp H`,
  `H` closed): **an invariant holds on the support of `runState`** if it holds on the support of
  `M.init` and every activation preserves it.
* `mem_support_simulate_wireMap`: renaming the wires keeps the possible results.
* `QMachine.mem_support_below_query_inl`, `QMachine.mem_support_below_query_inr`: a call to a
  machine placed below a caller.
* `QMachine.mem_support_comp_handle`: an activation of a composition, from its outer activation run
  against the inner machine placed below.
* `QMachine.runState_comp_support_joint`: **a joint invariant holds on the support of `runState`**
  of a composition with a closed inner machine.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum

variable {O OA OP : Type} {ιI ιJ ιE : Type} {LI : ιI → Type} {I : ιI → Type}
  {LJ : ιJ → Type} {J : ιJ → Type} {LE : ιE → Type} {E : ιE → Type} {α : Type}

/-- **Renaming the wires keeps the possible results**: the renamed program makes the same calls,
on other wires, with the same replies. -/
theorem mem_support_simulate_wireMap {ιP : Type} {L Q : ιP → Type} {V V' : Type} (f : V ↪ V')
    (p : ProbOracleComp (QPorts V L Q) α) {x : α} :
    x ∈ OracleComp.support (ProbOracleComp.simulate (wireMap f) p) ↔
      x ∈ OracleComp.support p := by
  induction p using ProbOracleComp.induction with
  | pure a => exact Iff.rfl
  | sample_bind n cont ih =>
    rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
      OracleComp.mem_supportWith_bind_iff, OracleComp.mem_supportWith_bind_iff]
    exact exists_congr fun a => and_congr Iff.rfl (ih a)
  | query_bind q cont ih =>
    rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      OracleComp.mem_supportWith_bind_iff, OracleComp.mem_supportWith_bind_iff]
    rcases q with op | ⟨g, e⟩
    · constructor
      · rintro ⟨a, -, ha⟩
        exact ⟨a, by simp, (ih a).mp ha⟩
      · rintro ⟨a, -, ha⟩
        exact ⟨a, by simp [wireMap], (ih a).mpr ha⟩
    · constructor
      · rintro ⟨a, -, ha⟩
        exact ⟨a, by simp, (ih a).mp ha⟩
      · rintro ⟨a, -, ha⟩
        exact ⟨a, by simp [wireMap], (ih a).mpr ha⟩

namespace QMachine

/-! ### The initial law of a composition -/

/-- **The initial law of a composition**: `H`'s initial state, then `M`'s. -/
theorem comp_init_eval (M : QMachine OA LJ J LE E) (H : QMachine OP LI I LJ J) :
    (M.comp H).init.eval = H.init.eval.bind fun sH => M.init.eval.map (·, sH) := by
  simp only [QMachine.comp, ProbComp.eval_bind, ProbComp.eval_pure]
  rfl

/-- The outer component of an initial state of a composition is an initial state of the outer
machine. -/
theorem mem_support_comp_init_fst (M : QMachine OA LJ J LE E) (H : QMachine OP LI I LJ J)
    {s : M.State × H.State} (hs : s ∈ (M.comp H).init.eval.support) :
    s.1 ∈ M.init.eval.support := by
  rw [comp_init_eval, PMF.mem_support_bind_iff] at hs
  obtain ⟨sH, -, hs⟩ := hs
  rw [PMF.mem_support_map_iff] at hs
  obtain ⟨sM, hsM, rfl⟩ := hs
  exact hsM

/-! ### An activation of a composition, seen from the outer machine -/

/-- **An activation of `M.comp H` against a stateful oracle** is the activation of `M` against the
stateful oracle on `H.State × τ` that answers `M`'s calls by running `H` (placed below `M`'s
activation) against `o`; the states are put back in place. -/
theorem runWith_comp_handle_outer (M : QMachine OA LJ J LE E) (H : QMachine OP LI I LJ J)
    (q : ιE) (sM : M.State) (sH : H.State) {τ : Type}
    (o : (x : _) → StateT τ PMF (QPorts ((OA ⊕ OP) ⊕ LE q) LI I x)) (t : τ) :
    ∃ o' : (x : _) → StateT (H.State × τ) PMF (QPorts (OA ⊕ LE q) LJ J x),
      ProbOracleComp.runWith o (((M.comp H).handle q).run (sM, sH)) t =
        (ProbOracleComp.runWith o' ((M.handle q).run sM) (sH, t)).map
          fun ⟨⟨reply, outer⟩, inner, oracle⟩ => ((reply, (outer, inner)), oracle) := by
  refine ⟨fun x st => (ProbOracleComp.runWith o
      (((H.below OA (Function.Embedding.refl _)).handle x).run st.1) st.2).map
        fun y => (y.1.1, y.1.2, y.2), ?_⟩
  rw [QMachine.comp_handle_run_below, ProbOracleComp.runWith_map]
  unfold Machine.runFrom Machine.handler
  rw [ProbOracleComp.runWith_run_interpret, PMF.map_comp]
  rfl

/-! ### Invariants -/

/-- **`M` preserves `Inv`**: every activation from a state `Inv`, against every stateful oracle
answering its device operations and import calls, ends in states `Inv`. -/
@[expose] def Preserves (M : QMachine O LI I LE E) (Inv : M.State → Prop) : Prop :=
  ∀ (q : ιE) (s : M.State), Inv s → ∀ {τ : Type}
    (oracle : (x : _) → StateT τ PMF (QPorts (O ⊕ LE q) LI I x)) (t : τ)
    (x : (E q × M.State) × τ),
    x ∈ (ProbOracleComp.runWith oracle ((M.handle q).run s) t).support → Inv (activationState x)

/-- An activation whose possible results (every reply possible) end in states `Inv` ends there
against every stateful oracle. -/
theorem Preserves.of_support {M : QMachine O LI I LE E} {Inv : M.State → Prop}
    (h : ∀ q s, Inv s → ∀ x ∈ OracleComp.support ((M.handle q).run s), Inv x.2) :
    M.Preserves Inv := by
  intro q s hs τ oracle t x hx
  exact h q s hs x.1 (ProbOracleComp.mem_support_of_mem oracle (s := t) (s' := x.2) hx)

/-- **Invariants pass through composition**: if `M` preserves `Inv`, then `M.comp H` preserves
`Inv` on `M`'s component of the state, for every `H`. -/
theorem Preserves.comp {M : QMachine OA LJ J LE E} {Inv : M.State → Prop}
    (h : M.Preserves Inv) (H : QMachine OP LI I LJ J) :
    (M.comp H).Preserves fun s => Inv s.1 := by
  rintro q ⟨sM, sH⟩ hs τ o t x hx
  obtain ⟨o', ho'⟩ := runWith_comp_handle_outer M H q sM sH o t
  rw [ho', PMF.mem_support_map_iff] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact h q sM hs o' (sH, t) y hy

section Closed

variable {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- **An invariant holds on the support of `runState`** (closed machine): it holds on the support
of the initial law, and every activation preserves it. -/
theorem runState_support_inv [Wires O]
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E) (Inv : M.State → Prop)
    (hinit : ∀ s ∈ M.init.eval.support, Inv s) (h : M.Preserves Inv)
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    ∀ x ∈ (M.runState Z ρ).support, Inv x.2 := by
  intro x hx
  rw [QMachine.runState_eq_closedCall, PMF.mem_support_bind_iff] at hx
  obtain ⟨s, hs, hx⟩ := hx
  rw [PMF.mem_support_map_iff] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  refine ProbOracleComp.runWith_invariant (closedCall M WZ Ref) (fun st => Inv st.1) ?_ Z _
    (hinit s hs) y.1 y.2 hy
  rintro (op | ⟨i, e⟩) st hst a st' hz
  · rw [QMachine.closedCall_inl, PMF.mem_support_map_iff] at hz
    obtain ⟨w, -, ⟨⟩⟩ := hz
    exact hst
  · rw [QMachine.closedCall_inr_eq_map, PMF.mem_support_map_iff] at hz
    obtain ⟨w, hw, ⟨⟩⟩ := hz
    exact h i st.1 hst _ st.2 w hw

/-- **An invariant of the outer machine holds on the support of `runState` of a composition**,
for every closed inner machine `H`: it holds on the support of `M.init`, and every activation of
`M`, against every stateful oracle, preserves it. -/
theorem runState_comp_support_inv [Wires OA] [Wires OP] (M : QMachine OA LJ J LE E)
    (H : QMachine OP (fun _ : Empty => Empty) OracleSpec.empty LJ J) (Inv : M.State → Prop)
    (hinit : ∀ s ∈ M.init.eval.support, Inv s) (h : M.Preserves Inv)
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    ∀ x ∈ ((M.comp H).runState Z ρ).support, Inv (outerState x) :=
  runState_support_inv (M.comp H) (fun s => Inv s.1)
    (fun s hs => hinit s.1 (mem_support_comp_init_fst M H hs)) (h.comp H) Z ρ

end Closed

/-! ### A machine placed below a caller, and joint invariants -/

/-- **A device call of the caller** leaves the state of the machine placed below. -/
theorem mem_support_below_query_inl (P : QMachine OP LI I LJ J) (OA : Type) {L V : Type}
    (ρ : (OA ⊕ OP) ⊕ L ↪ V) (op : QOp (OA ⊕ L)) (s : P.State)
    {x : QDevice (OA ⊕ L) op × P.State}
    (hx : x ∈ OracleComp.support ((P.below OA ρ).runFrom
      (ProbOracleComp.query (spec := QPorts (OA ⊕ L) LJ J) (.inl op)) s)) :
    x.2 = s := by
  rw [Machine.runFrom_query, QMachine.below_handle_inl] at hx
  obtain ⟨a, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
  rfl

/-- **A port call of the caller** returns a possible result of the activation of the machine
placed below. -/
theorem mem_support_below_query_inr (P : QMachine OP LI I LJ J) (OA : Type) {L V : Type}
    (ρ : (OA ⊕ OP) ⊕ L ↪ V) (j : ιJ) (f : LJ j ↪ OA ⊕ L) (s : P.State) {x : J j × P.State}
    (hx : x ∈ OracleComp.support ((P.below OA ρ).runFrom
      (ProbOracleComp.query (spec := QPorts (OA ⊕ L) LJ J) (.inr ⟨j, f⟩)) s)) :
    x ∈ OracleComp.support ((P.handle j).run s) := by
  rw [Machine.runFrom_query, QMachine.below_handle_inr, mem_support_simulate_wireMap] at hx
  exact hx

/-- **An activation of a composition**: its possible results are those of the outer activation
run against the inner machine placed below, with the states put back in place. -/
theorem mem_support_comp_handle (A : QMachine OA LJ J LE E) (P : QMachine OP LI I LJ J) (q : ιE)
    (s : (A.comp P).State) {x : E q × (A.comp P).State}
    (hx : x ∈ OracleComp.support (((A.comp P).handle q).run s)) :
    ∃ y ∈ OracleComp.support
        ((P.below OA (Function.Embedding.refl _)).runFrom ((A.handle q).run s.1) s.2),
      x = (let ((reply, outer), inner) := y; (reply, (outer, inner))) := by
  rw [QMachine.comp_handle_run_below] at hx
  obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
  exact ⟨y, hy, rfl⟩

variable {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- **A joint invariant holds on the support of `runState` of a composition** with a closed inner
machine `P`: it holds on the support of the composite's initial law, and from every pair of states
with the invariant, every possible result of the outer activation run against `P` placed below
ends in a pair with the invariant. -/
theorem runState_comp_support_joint [Wires OA] [Wires OP] (A : QMachine OA LJ J LE E)
    (P : QMachine OP (fun _ : Empty => Empty) OracleSpec.empty LJ J)
    (Inv : A.State × P.State → Prop) (hinit : ∀ s ∈ (A.comp P).init.eval.support, Inv s)
    (h : ∀ q sA sP, Inv (sA, sP) → ∀ y ∈ OracleComp.support
      ((P.below OA (Function.Embedding.refl _)).runFrom ((A.handle q).run sA) sP),
        Inv (activationState y, y.2))
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    ∀ x ∈ ((A.comp P).runState Z ρ).support, Inv x.2 :=
  runState_support_inv (A.comp P) Inv hinit (Preserves.of_support fun q s hs x hx => by
    obtain ⟨y, hy, rfl⟩ := mem_support_comp_handle A P q s hx
    exact h q s.1 s.2 hs y hy) Z ρ

end QMachine

end Cslib.Crypto.Protocols.UC.Quantum
