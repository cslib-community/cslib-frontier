/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.ChopMDBasic
public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.PrefixFreeMDSim

import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.UntilBad.Quadratic
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Ring

/-!
# Chop-MD: Two-Phase Coupling, Bad-Event Bound, and Invariants

This module defines the two-phase coupled execution (`chopCoupledRun`) for Chop-MD
indifferentiability, proves that its first marginal recovers the ideal game
`(indiffLazyUniformRO M O, simChopMD iv encInv)` (`chopCoupledRun_map_fst`), proves the explicit
`Q^2 / |C|` bad-event upper bound (`Internal.chopCoupledRun_bad_le`), and establishes the
structural tree and cache invariants (`ChopMDGoodInv`) preserved on good executions
(`chopCoupledRun_good_inv_and_done`).

It is imported privately by `CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.ChopMD` so
internal coupling state and invariants are not re-exported.

## Scope

* **Citation status:** `[CoronDodisMalinaudPuniya2005]` is recorded from `references.bib`
  metadata without primary PDF inspection; exact theorem/page locators are marked `unverified` in
  `CslibFrontierResults.Entries.IndiffChopMD`.

## Main definitions

* `Cslib.Crypto.ChopMDCoupledState`, `Cslib.Crypto.chopPhase1Handler`,
  `Cslib.Crypto.chopPhase2All`, `Cslib.Crypto.chopCoupledRun`: two-phase coupled execution.
* `Cslib.Crypto.ChopMDGoodInv`, `Cslib.Crypto.chopPending`, `Cslib.Crypto.chopConsistent`,
  `Cslib.Crypto.Internal.chopWeight`: structural invariants, consistency, and extension weight.

## Main results

* `Cslib.Crypto.chopCoupledRun_map_fst`: coupled marginal matches the ideal game.
* `Cslib.Crypto.Internal.chopCoupledRun_bad_le`: explicit `Q^2 / |C|` bad-event upper bound.
* `Cslib.Crypto.chopCoupledRun_good_inv_and_done`: good terminal states satisfy `ChopMDGoodInv`
  and `chopConsistent iv enc f st` for every compression function `f` agreeing with `st.table`.
* `Cslib.Crypto.Internal.chopWeighted_P_step`, `Cslib.Crypto.Internal.chopWeighted_H_step`,
  `Cslib.Crypto.Internal.chopPhase2All_weighted`: weighted consistency tower bounds.

## References

* [J.-S. Coron, Y. Dodis, C. Malinaud, and P. Puniya, *Merkle-Damgard Revisited: How to Construct
  a Hash Function*][CoronDodisMalinaudPuniya2005].
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.OracleComp Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

/-! ### Coupled state and two-phase execution -/

/-- Two-phase coupled state for Chop-MD indifferentiability. -/
structure ChopMDCoupledState (M O C B : Type) where
  /-- Lazy cache for the ideal random oracle `F`. -/
  cacheF : List (M × O)
  /-- Messages queried by `D` to `H`, completed in Phase 2. -/
  hQueries : List M
  /-- Recorded compression input-output pairs. -/
  table : List (((O × C) × B) × (O × C))
  /-- Partial tree map assigning block paths to reachable chaining values. -/
  tree : (O × C) → Option (List B)
  /-- Collision bad-event flag. -/
  bad : Bool

/-- Initial coupled state with `iv` mapped to `[]`. -/
@[expose] def chopInit {M O C B : Type} [DecidableEq O] [DecidableEq C] (iv : O × C) :
    ChopMDCoupledState M O C B :=
  ⟨[], [], [], fun h => if h = iv then some [] else none, false⟩

/-- Coupled state update after an uncached `H(m)` query returning `z`. -/
@[expose] def chopStepHMiss {M O C B : Type} (st : ChopMDCoupledState M O C B) (m : M) (z : O) :
    ChopMDCoupledState M O C B :=
  { st with cacheF := (m, z) :: st.cacheF, hQueries := m :: st.hQueries }

/-- Coupled state update on a fresh compression edge `p -> y` (tracking tree and collisions). -/
@[expose] def chopStepEdge {M O C B : Type} [DecidableEq O] [DecidableEq C]
    (iv : O × C) (st : ChopMDCoupledState M O C B) (p : (O × C) × B) (y : O × C) :
    ChopMDCoupledState M O C B :=
  { st with
    table := (p, y) :: st.table
    tree := mdIndiffUpdateTree st.tree p y
    bad := st.bad || mdIndiffTouchedBool iv st.table y }

/-- Coupled state update on a fresh compression edge decoding to uncached `m`. -/
@[expose] def chopStepLeafMiss {M O C B : Type} [DecidableEq O] [DecidableEq C]
    (iv : O × C) (st : ChopMDCoupledState M O C B) (p : (O × C) × B) (m : M) (y : O × C) :
    ChopMDCoupledState M O C B :=
  { chopStepEdge iv st p y with cacheF := (m, y.1) :: st.cacheF }

/-- Phase 1 coupled handler for Chop-MD indifferentiability. -/
@[expose] noncomputable def chopPhase1Handler {M O C B : Type} [DecidableEq M]
    [Fintype O] [Nonempty O] [DecidableEq O]
    [Fintype C] [Nonempty C] [DecidableEq C] [DecidableEq B]
    (iv : O × C) (encInv : List B → Option M) :
    (q : ℕ ⊕ (M ⊕ ((O × C) × B))) →
      StateT (ChopMDCoupledState M O C B) PMF
        (probOracleSpec (IndiffSpec M O ((O × C) × B) (O × C)) q)
  | .inl n => StateT.lift (ProbComp.unifOracle n)
  | .inr (.inl m) => fun st =>
      match st.cacheF.lookup m with
      | some z => PMF.pure (z, { st with hQueries := m :: st.hQueries })
      | none => (PMF.uniformOfFintype O).map fun z => (z, chopStepHMiss st m z)
  | .inr (.inr p) => fun st =>
      match st.table.lookup p with
      | some y => PMF.pure (y, st)
      | none =>
        match st.tree p.1 with
        | some pref =>
          match encInv (pref ++ [p.2]) with
          | some m =>
            match st.cacheF.lookup m with
            | some o =>
              (PMF.uniformOfFintype C).map fun c => ((o, c), chopStepEdge iv st p (o, c))
            | none =>
              (PMF.uniformOfFintype (O × C)).map fun y => (y, chopStepLeafMiss iv st p m y)
          | none => (PMF.uniformOfFintype (O × C)).map fun y => (y, chopStepEdge iv st p y)
        | none => (PMF.uniformOfFintype (O × C)).map fun y => (y, chopStepEdge iv st p y)

/-- Phase 2 completion of a block list starting from chaining value `h`. -/
@[expose] noncomputable def chopPhase2Blocks {M O C B : Type} [DecidableEq M]
    [Fintype O] [Nonempty O] [DecidableEq O]
    [Fintype C] [Nonempty C] [DecidableEq C] [DecidableEq B]
    (iv : O × C) (encInv : List B → Option M) :
    O × C → List B → StateT (ChopMDCoupledState M O C B) PMF (O × C)
  | h, [] => pure h
  | h, b :: bs => do
    let h' ← chopPhase1Handler iv encInv (.inr (.inr (h, b)))
    chopPhase2Blocks iv encInv h' bs

private theorem chopPhase2Blocks_eq_foldlM {M O C B : Type} [DecidableEq M]
    [Fintype O] [Nonempty O] [DecidableEq O]
    [Fintype C] [Nonempty C] [DecidableEq C] [DecidableEq B]
    (iv : O × C) (encInv : List B → Option M) (h : O × C) (bs : List B) :
    chopPhase2Blocks iv encInv h bs =
      bs.foldlM (fun acc b => chopPhase1Handler iv encInv (.inr (.inr (acc, b)))) h := by
  induction bs generalizing h with
  | nil => rfl
  | cons b bs ih =>
    simp only [chopPhase2Blocks, List.foldlM_cons]
    exact congrArg (Bind.bind _) (funext ih)

/-- Phase 2 completion of all recorded `H`-queries `ms`. -/
@[expose] noncomputable def chopPhase2All {M O C B : Type} [DecidableEq M]
    [Fintype O] [Nonempty O] [DecidableEq O]
    [Fintype C] [Nonempty C] [DecidableEq C] [DecidableEq B]
    (iv : O × C) (enc : M → List B) (encInv : List B → Option M) :
    List M → StateT (ChopMDCoupledState M O C B) PMF Unit
  | [] => pure ()
  | m :: ms => do
    let _ ← chopPhase2Blocks iv encInv iv (enc m)
    chopPhase2All iv enc encInv ms

private theorem chopPhase2All_eq_foldlM {M O C B : Type} [DecidableEq M]
    [Fintype O] [Nonempty O] [DecidableEq O]
    [Fintype C] [Nonempty C] [DecidableEq C] [DecidableEq B]
    (iv : O × C) (enc : M → List B) (encInv : List B → Option M) (ms : List M)
    (st : ChopMDCoupledState M O C B) :
    (chopPhase2All iv enc encInv ms).run st =
      (ms.foldlM (fun _ m =>
        (fun _ : O × C => ()) <$> chopPhase2Blocks iv encInv iv (enc m)) ()).run st := by
  induction ms generalizing st with
  | nil => rfl
  | cons m ms ih =>
    simp only [chopPhase2All, List.foldlM_cons, rhl_inline]
    exact congrArg (PMF.bind _) (funext fun y => ih y.2)

/-- Two-phase coupled execution starting from state `st`. -/
@[expose] noncomputable def chopCoupledFrom {M O C B : Type} [DecidableEq M]
    [Fintype O] [Nonempty O] [DecidableEq O]
    [Fintype C] [Nonempty C] [DecidableEq C] [DecidableEq B]
    (iv : O × C) (enc : M → List B) (encInv : List B → Option M)
    (D : IndiffDistinguisher M O ((O × C) × B) (O × C)) (st : ChopMDCoupledState M O C B) :
    PMF (Bool × ChopMDCoupledState M O C B) :=
  ((interpret (chopPhase1Handler iv encInv) D).run st).bind fun (out, st₁) =>
    ((chopPhase2All iv enc encInv st₁.hQueries).run st₁).map fun (_, st₂) => (out, st₂)

/-- Full two-phase coupled execution from `chopInit iv`. -/
@[expose] noncomputable def chopCoupledRun {M O C B : Type} [DecidableEq M]
    [Fintype O] [Nonempty O] [DecidableEq O]
    [Fintype C] [Nonempty C] [DecidableEq C] [DecidableEq B]
    (iv : O × C) (enc : M → List B) (encInv : List B → Option M)
    (D : IndiffDistinguisher M O ((O × C) × B) (O × C)) :
    PMF (Bool × ChopMDCoupledState M O C B) :=
  chopCoupledFrom iv enc encInv D (chopInit iv)

/-! ### Phase 1 branch classification and ideal marginal -/

private theorem chopPhase1_P_cases {M O C B : Type} [DecidableEq M]
    [Fintype O] [Nonempty O] [DecidableEq O]
    [Fintype C] [Nonempty C] [DecidableEq C] [DecidableEq B]
    {iv : O × C} {encInv : List B → Option M} {p : (O × C) × B}
    {st st' : ChopMDCoupledState M O C B} {a : O × C}
    (hmem : (a, st') ∈ (chopPhase1Handler iv encInv (.inr (.inr p)) st).support) :
    (st.table.lookup p = some a ∧ st' = st) ∨
    (st.table.lookup p = none ∧
      (∀ pref, st.tree p.1 = some pref → encInv (pref ++ [p.2]) = none) ∧
      st' = chopStepEdge iv st p a) ∨
    (st.table.lookup p = none ∧ ∃ pref m, st.tree p.1 = some pref ∧
      encInv (pref ++ [p.2]) = some m ∧ st.cacheF.lookup m = some a.1 ∧
      st' = chopStepEdge iv st p a) ∨
    (st.table.lookup p = none ∧ ∃ pref m, st.tree p.1 = some pref ∧
      encInv (pref ++ [p.2]) = some m ∧ st.cacheF.lookup m = none ∧
      st' = chopStepLeafMiss iv st p m a) := by
  unfold chopPhase1Handler at hmem
  cases h1 : st.table.lookup p with
  | some y => simp only [h1] at hmem; supp_cases hmem; exact Or.inl ⟨rfl, rfl⟩
  | none =>
    simp only [h1] at hmem
    cases h2 : st.tree p.1 with
    | none =>
      simp only [h2] at hmem; supp_cases hmem
      exact Or.inr (Or.inl ⟨rfl, fun _ h => by simp at h, rfl⟩)
    | some pref =>
      simp only [h2] at hmem
      cases h3 : encInv (pref ++ [p.2]) with
      | none =>
        simp only [h3] at hmem; supp_cases hmem
        exact Or.inr (Or.inl ⟨rfl, fun pref' h => by cases h; exact h3, rfl⟩)
      | some m =>
        simp only [h3] at hmem
        cases h4 : st.cacheF.lookup m with
        | some o =>
          simp only [h4] at hmem; supp_cases hmem
          exact Or.inr (Or.inr (Or.inl ⟨rfl, pref, m, rfl, h3, h4, rfl⟩))
        | none =>
          simp only [h4] at hmem; supp_cases hmem
          exact Or.inr (Or.inr (Or.inr ⟨rfl, pref, m, rfl, h3, h4, rfl⟩))

private theorem chopPhase1_map_state_P {M O C B : Type} [DecidableEq M]
    [Fintype O] [Nonempty O] [DecidableEq O]
    [Fintype C] [Nonempty C] [DecidableEq C] [DecidableEq B]
    (iv : O × C) (encInv : List B → Option M) (p : (O × C) × B)
    (st : ChopMDCoupledState M O C B) :
    (chopPhase1Handler iv encInv (.inr (.inr p)) st).map
        (fun x => (x.1, (RandomOracle.ofList x.2.cacheF,
          MDIndiffSimState.mk x.2.table x.2.tree))) =
      ((interpret (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
        (RandomOracle.answer (fun _ => PMF.uniformOfFintype O)))
        ((simChopMD iv encInv).sim p ⟨st.table, st.tree⟩)).run
          (RandomOracle.ofList st.cacheF)).map fun ((r, s'), f') => (r, (f', s')) := by
  unfold chopPhase1Handler simChopMD
  dsimp only
  cases ht : st.table.lookup p with
  | some y => simp only [interp_norm, rhl_inline]
  | none =>
    cases htr : st.tree p.1 with
    | none => simp only [chopStepEdge, mdIndiffUpdateTree, htr, interp_norm,
        ProbComp.eval_uniform, rhl_inline]; rfl
    | some pref =>
      cases hinv : encInv (pref ++ [p.2]) with
      | none => simp only [chopStepEdge, mdIndiffUpdateTree, htr, hinv, interp_norm,
          ProbComp.eval_uniform, rhl_inline]; rfl
      | some m =>
        simp only [hinv, interp_norm, rhl_inline]
        dsimp only [StateT.run]
        cases hc : st.cacheF.lookup m with
        | some o =>
          rw [RandomOracle.answer_of_some (fun _ => PMF.uniformOfFintype O)
            (RandomOracle.ofList st.cacheF) m o hc]
          simp only [chopStepEdge, mdIndiffUpdateTree, htr, ProbComp.eval_uniform, rhl_inline]; rfl
        | none =>
          rw [RandomOracle.answer_of_none (fun _ => PMF.uniformOfFintype O)
            (RandomOracle.ofList st.cacheF) m hc]
          dsimp only
          rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
          simp only [chopStepLeafMiss, chopStepEdge, mdIndiffUpdateTree, htr,
            ProbComp.eval_uniform, rhl_inline, RandomOracle.ofList_cons]
          rfl

private theorem chopPhase1_map_state {M O C B : Type} [DecidableEq M]
    [Fintype O] [Nonempty O] [DecidableEq O]
    [Fintype C] [Nonempty C] [DecidableEq C] [DecidableEq B]
    (iv : O × C) (encInv : List B → Option M)
    (D : IndiffDistinguisher M O ((O × C) × B) (O × C)) :
    ((interpret (chopPhase1Handler iv encInv) D).run (chopInit iv)).map
        (fun (a, st) => (a, (RandomOracle.ofList st.cacheF,
          MDIndiffSimState.mk st.table st.tree))) =
      (interpret (indiffIdealHandler (indiffLazyUniformRO M O) (simChopMD iv encInv)) D).run
        (fun _ => none, (simChopMD iv encInv).init) := by
  refine run_interpret_map_state _ _
    (fun st : ChopMDCoupledState M O C B =>
      (RandomOracle.ofList st.cacheF, MDIndiffSimState.mk st.table st.tree))
    (fun q st => ?_) D (chopInit iv)
  rcases q with n | (m | p)
  · simp only [chopPhase1Handler, indiffIdealHandler, sumHandler, StateT.lift, PMF.map,
      rhl_inline]; rfl
  · unfold chopPhase1Handler indiffIdealHandler
    dsimp only [sumHandler, indiffLazyUniformRO]
    cases hc : st.cacheF.lookup m with
    | some z =>
      rw [RandomOracle.answer_of_some (fun _ => PMF.uniformOfFintype O)
        (RandomOracle.ofList st.cacheF) m z hc]
      simp only [rhl_inline]; rfl
    | none =>
      rw [RandomOracle.answer_of_none (fun _ => PMF.uniformOfFintype O)
        (RandomOracle.ofList st.cacheF) m hc]
      simp only [chopStepHMiss, rhl_inline, RandomOracle.ofList_cons]
      rfl
  · exact chopPhase1_map_state_P iv encInv p st

/-- The first marginal of `chopCoupledRun` equals the Chop-MD ideal game. -/
theorem chopCoupledRun_map_fst {M O C B : Type} [DecidableEq M]
    [Fintype O] [Nonempty O] [DecidableEq O]
    [Fintype C] [Nonempty C] [DecidableEq C] [DecidableEq B]
    (iv : O × C) (enc : M → List B) (encInv : List B → Option M)
    (D : IndiffDistinguisher M O ((O × C) × B) (O × C)) :
    (chopCoupledRun iv enc encInv D).map Prod.fst =
      indiffIdealGame (indiffLazyUniformRO M O) (simChopMD iv encInv) D := by
  unfold chopCoupledRun chopCoupledFrom indiffIdealGame
  rw [indiffCoupledFrom_map_fst _ fun st₁ => (chopPhase2All iv enc encInv st₁.hQueries).run st₁]
  have h := congrArg (PMF.map Prod.fst) (chopPhase1_map_state iv encInv D)
  simpa only [indiffLazyUniformRO, rhl_inline] using h

/-! ### Quadratic bad-event bound and monotonicity -/

private theorem chopPhase1_P_bad {M O C B : Type} [DecidableEq M]
    [Fintype O] [Nonempty O] [DecidableEq O]
    [Fintype C] [Nonempty C] [DecidableEq C] [DecidableEq B]
    (iv : O × C) (encInv : List B → Option M) (p : (O × C) × B)
    (st : ChopMDCoupledState M O C B) (hs : st.bad = false) :
    (chopPhase1Handler iv encInv (.inr (.inr p)) st).toOuterMeasure {x | x.2.bad = true} ≤
      (2 * st.table.length + 1 : ℕ) * (Fintype.card C : ℝ≥0∞)⁻¹ := by
  have hcard_le : (Fintype.card (O × C) : ℝ≥0∞)⁻¹ ≤ (Fintype.card C : ℝ≥0∞)⁻¹ := by
    rw [Fintype.card_prod]
    exact ENNReal.inv_le_inv.mpr (by
      exact_mod_cast Nat.le_mul_of_pos_left (Fintype.card C) Fintype.card_pos)
  have hfull (F : O × C → ChopMDCoupledState M O C B)
      (hF : ∀ y, (F y).bad = true → mdIndiffTouched iv st.table y) :
      ((PMF.uniformOfFintype (O × C)).map fun y => (y, F y)).toOuterMeasure
          {x | x.2.bad = true} ≤
        (2 * st.table.length + 1 : ℕ) * (Fintype.card C : ℝ≥0∞)⁻¹ :=
    (toOuterMeasure_uniformOfFintype_touched_le iv (fun q => q.1.1) Prod.snd st.table
      id F (fun s => s.bad = true) fun y hy => by
        rcases hF y hy with h | ⟨⟨⟨s, _⟩, o⟩, hq, h1 | h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨((s, _), o), hq, Or.inl h1⟩
        · exact Or.inr ⟨((s, _), o), hq, Or.inr h2⟩).trans (by gcongr)
  have hedge := hfull (chopStepEdge iv st p) fun y hy =>
    (mdIndiffTouchedBool_eq_true_iff iv st.table y).mp (by simpa [chopStepEdge, hs] using hy)
  dsimp only [chopPhase1Handler]
  split
  · simp only [PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq, hs, Bool.false_eq_true,
      ↓reduceIte, zero_le]
  · split
    · split
      · split
        · exact toOuterMeasure_uniformOfFintype_touched_le iv.2
            (fun q => q.1.1.2) (fun q => q.2.2) st.table
            (fun c => (_, c)) (fun c => chopStepEdge iv st p (_, c)) (fun s => s.bad = true)
            fun c hy => by
              rcases (mdIndiffTouchedBool_eq_true_iff iv st.table _).mp
                (by simpa [chopStepEdge, hs] using hy) with heq | ⟨q, hq, h1 | h2⟩
              · exact Or.inl (congrArg Prod.snd heq)
              · exact Or.inr ⟨q, hq, Or.inl (congrArg Prod.snd h1)⟩
              · exact Or.inr ⟨q, hq, Or.inr (congrArg Prod.snd h2)⟩
        · exact hfull _ fun y hy => (mdIndiffTouchedBool_eq_true_iff iv st.table y).mp
            (by simpa [chopStepLeafMiss, chopStepEdge, hs] using hy)
      · exact hedge
    · exact hedge

private theorem chopPhase1_P_grow {M O C B : Type} [DecidableEq M]
    [Fintype O] [Nonempty O] [DecidableEq O]
    [Fintype C] [Nonempty C] [DecidableEq C] [DecidableEq B]
    (iv : O × C) (encInv : List B → Option M) (p : (O × C) × B)
    (st : ChopMDCoupledState M O C B) {x : (O × C) × ChopMDCoupledState M O C B}
    (hx : x ∈ (chopPhase1Handler iv encInv (.inr (.inr p)) st).support) :
    x.2.table.length ≤ st.table.length + 1 ∧ x.2.hQueries = st.hQueries := by
  rcases x with ⟨a, st'⟩
  rcases chopPhase1_P_cases hx with
    ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;>
    simp only [chopStepLeafMiss, chopStepEdge, List.length_cons, le_refl, and_self,
      Nat.le_succ]

private theorem chopPhase1_step_mono {M O C B : Type} [DecidableEq M]
    [Fintype O] [Nonempty O] [DecidableEq O]
    [Fintype C] [Nonempty C] [DecidableEq C] [DecidableEq B]
    (iv : O × C) (encInv : List B → Option M) (q : ℕ ⊕ (M ⊕ ((O × C) × B)))
    (st : ChopMDCoupledState M O C B)
    (a : probOracleSpec (IndiffSpec M O ((O × C) × B) (O × C)) q)
    (st' : ChopMDCoupledState M O C B)
    (hp : (a, st') ∈ (chopPhase1Handler iv encInv q st).support) :
    (st.bad = true → st'.bad = true) ∧
      (∀ e ∈ st.table, e ∈ st'.table) ∧ (∀ e ∈ st.cacheF, e ∈ st'.cacheF) := by
  rcases q with n | (m | p)
  · supp_cases hp [chopPhase1Handler, StateT.lift]
    exact ⟨id, fun _ h => h, fun _ h => h⟩
  · unfold chopPhase1Handler at hp
    cases hc : st.cacheF.lookup m <;> simp only [hc] at hp
    · supp_cases hp; exact ⟨id, fun _ h => h, fun _ h => List.mem_cons_of_mem _ h⟩
    · supp_cases hp; exact ⟨id, fun _ h => h, fun _ h => h⟩
  · rcases chopPhase1_P_cases hp with
      ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
    · exact ⟨id, fun _ h => h, fun _ h => h⟩
    · exact ⟨fun h => by simp [chopStepEdge, h], fun _ h => List.mem_cons_of_mem _ h,
        fun _ h => h⟩
    · exact ⟨fun h => by simp [chopStepEdge, h], fun _ h => List.mem_cons_of_mem _ h,
        fun _ h => h⟩
    · exact ⟨fun h => by simp [chopStepLeafMiss, chopStepEdge, h],
        fun _ h => List.mem_cons_of_mem _ h, fun _ h => List.mem_cons_of_mem _ h⟩

/-- A Phase 1 `P`-step records `(p, x.1)` in `x.2.table`. -/
theorem chopPhase1_P_mem_table {M O C B : Type} [DecidableEq M]
    [Fintype O] [Nonempty O] [DecidableEq O]
    [Fintype C] [Nonempty C] [DecidableEq C] [DecidableEq B]
    (iv : O × C) (encInv : List B → Option M) (p : (O × C) × B)
    (st : ChopMDCoupledState M O C B) {x : (O × C) × ChopMDCoupledState M O C B}
    (hx : x ∈ (chopPhase1Handler iv encInv (.inr (.inr p)) st).support) :
    (p, x.1) ∈ x.2.table := by
  rcases x with ⟨a, st'⟩
  rcases chopPhase1_P_cases hx with
    ⟨hlu, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
  · exact List.mem_of_lookup_eq_some hlu
  · exact List.mem_cons_self
  · exact List.mem_cons_self
  · exact List.mem_cons_self

/-- Monotonicity and table growth across `chopPhase2Blocks`. -/
theorem chopPhase2Blocks_grow {M O C B : Type} [DecidableEq M]
    [Fintype O] [Nonempty O] [DecidableEq O]
    [Fintype C] [Nonempty C] [DecidableEq C] [DecidableEq B]
    (iv : O × C) (encInv : List B → Option M) (h : O × C) (bs : List B)
    (st : ChopMDCoupledState M O C B) (x : (O × C) × ChopMDCoupledState M O C B)
    (hx : x ∈ ((chopPhase2Blocks iv encInv h bs).run st).support) :
    x.2.table.length ≤ st.table.length + bs.length ∧
      (st.bad = true → x.2.bad = true) ∧
      (∀ e ∈ st.table, e ∈ x.2.table) ∧
      (∀ e ∈ st.cacheF, e ∈ x.2.cacheF) ∧ x.2.hQueries = st.hQueries := by
  induction bs generalizing h st with
  | nil =>
    supp_cases hx [chopPhase2Blocks, StateT.run_pure]
    exact ⟨by simp, id, fun _ h => h, fun _ h => h, rfl⟩
  | cons b bs ih =>
    supp_cases hx [chopPhase2Blocks, StateT.run_bind] with ⟨y, hy, hrest⟩
    obtain ⟨hl1, hq1⟩ := chopPhase1_P_grow iv encInv (h, b) st hy
    obtain ⟨hb1, ht1, hc1⟩ := chopPhase1_step_mono iv encInv (.inr (.inr (h, b))) st y.1 y.2 hy
    obtain ⟨hl2, hb2, ht2, hc2, hq2⟩ := ih y.1 y.2 hrest
    exact ⟨by simp only [List.length_cons]; omega, fun hb => hb2 (hb1 hb),
      fun e he => ht2 e (ht1 e he), fun e he => hc2 e (hc1 e he), hq2.trans hq1⟩

/-- Monotonicity across `chopPhase2All`. -/
theorem chopPhase2All_mono {M O C B : Type} [DecidableEq M]
    [Fintype O] [Nonempty O] [DecidableEq O]
    [Fintype C] [Nonempty C] [DecidableEq C] [DecidableEq B]
    (iv : O × C) (enc : M → List B) (encInv : List B → Option M)
    (ms : List M) (st : ChopMDCoupledState M O C B) (x : Unit × ChopMDCoupledState M O C B)
    (hx : x ∈ ((chopPhase2All iv enc encInv ms).run st).support) :
    (st.bad = true → x.2.bad = true) ∧
      (∀ e ∈ st.table, e ∈ x.2.table) ∧
      (∀ e ∈ st.cacheF, e ∈ x.2.cacheF) ∧ x.2.hQueries = st.hQueries := by
  induction ms generalizing st with
  | nil =>
    supp_cases hx [chopPhase2All, StateT.run_pure]
    exact ⟨id, fun _ h => h, fun _ h => h, rfl⟩
  | cons m ms ih =>
    supp_cases hx [chopPhase2All, StateT.run_bind] with ⟨y, hy1, hy2⟩
    obtain ⟨_, hb1, ht1, hc1, hq1⟩ := chopPhase2Blocks_grow iv encInv iv (enc m) st y hy1
    obtain ⟨hb2, ht2, hc2, hq2⟩ := ih y.2 hy2
    exact ⟨fun h => hb2 (hb1 h), fun e he => ht2 e (ht1 e he),
      fun e he => hc2 e (hc1 e he), hq2.trans hq1⟩

private theorem chopPhase2All_bad_le {M O C B : Type} [DecidableEq M]
    [Fintype O] [Nonempty O] [DecidableEq O]
    [Fintype C] [Nonempty C] [DecidableEq C] [DecidableEq B]
    (iv : O × C) (enc : M → List B) (encInv : List B → Option M)
    (ms : List M) (st : ChopMDCoupledState M O C B) (hs : st.bad = false) :
    ((chopPhase2All iv enc encInv ms).run st).toOuterMeasure {x | x.2.bad = true} ≤
      ((ms.map fun m => (enc m).length).sum *
        (2 * st.table.length + (ms.map fun m => (enc m).length).sum) : ℕ) *
        (Fintype.card C : ℝ≥0∞)⁻¹ := by
  rw [chopPhase2All_eq_foldlM]
  refine foldlM_toOuterMeasure_bad_quad_le
    (step := fun (_ : Unit) m => (fun _ : O × C => ()) <$> chopPhase2Blocks iv encInv iv (enc m))
    (bad := fun s => s.bad = true) (fun m => (enc m).length) (fun s => s.table.length)
    (Fintype.card C : ℝ≥0∞)⁻¹ (fun _ m s hsb => ?_) (fun _ m s _ x hx _ => ?_)
    ms () st (by simp [hs])
  · rw [show (((fun _ : O × C => ()) <$> chopPhase2Blocks iv encInv iv (enc m)) s) =
        ((chopPhase2Blocks iv encInv iv (enc m)).run s).map (fun x => ((), x.2)) from rfl,
      PMF.toOuterMeasure_map_apply, chopPhase2Blocks_eq_foldlM]
    simpa only [Set.preimage_ofPred_eq, List.map_const', List.sum_replicate, smul_eq_mul,
      mul_one] using
      foldlM_toOuterMeasure_bad_quad_le
        (step := fun acc b => chopPhase1Handler iv encInv (.inr (.inr (acc, b))))
        (bad := fun s => s.bad = true) (fun _ => 1) (fun s => s.table.length)
        (Fintype.card C : ℝ≥0∞)⁻¹
        (fun acc b t htb => by
          simpa only [one_mul] using
            chopPhase1_P_bad iv encInv (acc, b) t (Bool.eq_false_iff.mpr htb))
        (fun acc b t _ x hx _ => (chopPhase1_P_grow iv encInv (acc, b) t hx).1)
        (enc m) iv s hsb
  · change x ∈ (((chopPhase2Blocks iv encInv iv (enc m)).run s).map
      fun y => ((), y.2)).support at hx
    supp_cases hx with ⟨y, hy, rfl⟩
    exact (chopPhase2Blocks_grow iv encInv iv (enc m) s y hy).1

namespace Internal

/-- Quadratic bad-event upper bound `Q^2 / |C|` for `chopCoupledRun`. -/
theorem chopCoupledRun_bad_le {M O C B : Type} [DecidableEq M]
    [Fintype O] [Nonempty O] [DecidableEq O]
    [Fintype C] [Nonempty C] [DecidableEq C] [DecidableEq B]
    (iv : O × C) (enc : M → List B) (encInv : List B → Option M)
    {D : IndiffDistinguisher M O ((O × C) × B) (O × C)} {Q : ℕ}
    (hQ : D.CostBounded (mdIndiffCost enc) Q) :
    (chopCoupledRun iv enc encInv D).toOuterMeasure {x | x.2.bad = true} ≤
      ((Q ^ 2 : ℕ) : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹ := by
  have h : (chopCoupledRun iv enc encInv D).toOuterMeasure {x | x.2.bad = true} ≤
      ((Q + (((chopInit (M := M) (B := B) iv).hQueries).map fun m => (enc m).length).sum) *
        (2 * (chopInit (M := M) (B := B) iv).table.length + Q +
          (((chopInit (M := M) (B := B) iv).hQueries).map fun m => (enc m).length).sum) : ℕ) *
        (Fintype.card C : ℝ≥0∞)⁻¹ := by
    unfold chopCoupledRun chopCoupledFrom
    refine indiffCoupled_bad_le (fun m => (enc m).length) (chopPhase1Handler iv encInv)
      (chopPhase2All iv enc encInv) (fun s => s.bad) (fun s => s.table.length)
      (fun s => s.hQueries) (Fintype.card C : ℝ≥0∞)⁻¹ (fun _ => rfl) ?_ ?_
      (fun p st hs => chopPhase1_P_bad iv encInv p st hs)
      (fun p st _ _ hy => chopPhase1_P_grow iv encInv p st hy)
      (fun ms st hs => chopPhase2All_bad_le iv enc encInv ms st hs) (D := D) (Q := Q)
      (by convert hQ using 1; funext q; cases q <;> rfl) (chopInit iv) rfl
    · intro m st hs
      dsimp only [chopPhase1Handler]
      cases st.cacheF.lookup m with
      | some _ => simp only [PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq, hs,
          Bool.false_eq_true, ↓reduceIte]
      | none =>
        rw [PMF.toOuterMeasure_map_apply]
        have hpre : (fun z : O => (z, chopStepHMiss st m z)) ⁻¹' {x | x.2.bad = true} = ∅ := by
          ext z; simp [chopStepHMiss, hs]
        rw [hpre]; simp
    · intro m st _ y hy
      unfold chopPhase1Handler at hy
      cases hc : st.cacheF.lookup m <;> simp only [hc] at hy <;>
        (supp_cases hy; exact ⟨le_rfl, rfl⟩)
  simpa [chopInit, sq] using h

end Internal

/-! ### Structural invariants for Chop-MD -/

/-- Structural invariant maintained on good executions (`bad = false`). -/
structure ChopMDGoodInv {M O C B : Type} [DecidableEq M]
    [DecidableEq O] [DecidableEq C] [DecidableEq B]
    (iv : O × C) (enc : M → List B) (st : ChopMDCoupledState M O C B) : Prop where
  /-- Recorded compression table has no duplicate inputs. -/
  table_nodup : st.table.Pairwise (fun a b => a.1 ≠ b.1)
  /-- Lazy `F`-cache has no duplicate message keys. -/
  cacheF_nodup : st.cacheF.Pairwise (fun a b => a.1 ≠ b.1)
  /-- Initial chaining value `iv` maps to `[]`. -/
  tree_iv : st.tree iv = some []
  /-- Every chaining value in `tree` is `iv` or a table output. -/
  tree_dom : ∀ v, (st.tree v).isSome → v = iv ∨ ∃ p ∈ st.table, p.2 = v
  /-- Every `tree` entry walks from `iv` in `table`. -/
  tree_walk : ∀ v blks, st.tree v = some blks → mdIndiffWalk st.table iv blks = some v
  /-- Every table transition from a `tree` node extends `tree`. -/
  tree_step : ∀ v blks b y, st.tree v = some blks → st.table.lookup (v, b) = some y →
    st.tree y = some (blks ++ [b])
  /-- Every completed message walk matches the first component in `cacheF`. -/
  completed_eq_cache : ∀ m v, mdIndiffWalk st.table iv (enc m) = some v →
    st.cacheF.lookup m = some v.1
  /-- Every cached message not yet completed in `table` lies in `hQueries`. -/
  pending_in_hQueries : ∀ m, (st.cacheF.lookup m).isSome →
    (mdIndiffWalk st.table iv (enc m)).isNone → m ∈ st.hQueries
  /-- Every message in `hQueries` is cached in `cacheF`. -/
  hQueries_in_cache : ∀ m ∈ st.hQueries, (st.cacheF.lookup m).isSome

/-- Number of cached messages whose walk is not yet completed in `table`. -/
@[expose] def chopPending {M O C B : Type} [DecidableEq O] [DecidableEq C] [DecidableEq B]
    (iv : O × C) (enc : M → List B) (st : ChopMDCoupledState M O C B) : ℕ :=
  (st.cacheF.filter fun p => (mdIndiffWalk st.table iv (enc p.1)).isNone).length

/-- Pointwise consistency of coupled state `st` with a deterministic compression function `f`. -/
@[expose] def chopConsistent {M O C B : Type} [DecidableEq M]
    [DecidableEq O] [DecidableEq C] [DecidableEq B]
    (iv : O × C) (enc : M → List B) (f : (O × C) × B → O × C)
    (st : ChopMDCoupledState M O C B) : Prop :=
  st.bad = false ∧
  ChopMDGoodInv iv enc st ∧
  (∀ p ∈ st.table, f p.1 = p.2) ∧
  (∀ p ∈ st.cacheF, (mdEval f iv (enc p.1)).1 = p.2)

/-- Concatenation rule for `mdIndiffWalk`. -/
theorem chopWalk_concat {H B : Type} [DecidableEq H] [DecidableEq B]
    (T : List ((H × B) × H)) (h : H) (a : List B) (b : B) :
    mdIndiffWalk T h (a ++ [b]) = (mdIndiffWalk T h a).bind fun h' => T.lookup (h', b) := by
  induction a generalizing h with
  | nil =>
    simp only [List.nil_append, mdIndiffWalk, Option.bind_some]
    cases T.lookup (h, b) <;> rfl
  | cons x xs ih =>
    simp only [List.cons_append, mdIndiffWalk]
    cases T.lookup (h, x) <;> simp [ih]

/-- Prepending a fresh key to `T` preserves every existing `mdIndiffWalk`. -/
theorem chopWalk_cons_preserve {H B : Type} [DecidableEq H] [DecidableEq B]
    {T : List ((H × B) × H)} {p : H × B} {y : H}
    (hp : T.lookup p = none) {h v : H} {bs : List B} (hw : mdIndiffWalk T h bs = some v) :
    mdIndiffWalk ((p, y) :: T) h bs = some v := by
  induction bs generalizing h with
  | nil => exact hw
  | cons b bs ih =>
    simp only [mdIndiffWalk, Option.bind_eq_some_iff] at hw ⊢
    obtain ⟨h', hl, hrest⟩ := hw
    have hne : (h, b) ≠ p := fun heq => by rw [heq, hp] at hl; cases hl
    exact ⟨h', by rw [List.lookup_cons_of_ne hne, hl], ih hrest⟩

/-- Initial coupled state satisfies `ChopMDGoodInv`. -/
theorem chopGoodInv_init {M O C B : Type} [DecidableEq M]
    [DecidableEq O] [DecidableEq C] [DecidableEq B]
    (iv : O × C) (enc : M → List B) (henc_ne : ∀ m, enc m ≠ []) :
    ChopMDGoodInv iv enc (chopInit iv) where
  table_nodup := List.Pairwise.nil
  cacheF_nodup := List.Pairwise.nil
  tree_iv := by simp [chopInit]
  tree_dom v hv := by
    by_cases h : v = iv
    · exact Or.inl h
    · simp [chopInit, h] at hv
  tree_walk v blks hv := by
    simp only [chopInit] at hv; split_ifs at hv with h; cases hv; subst h; rfl
  tree_step _ _ _ _ _ hl := by simp [chopInit] at hl
  completed_eq_cache m v hw := by
    cases h : enc m with
    | nil => exact absurd h (henc_ne m)
    | cons b bs => simp [chopInit, h, mdIndiffWalk] at hw
  pending_in_hQueries _ hc _ := by simp [chopInit] at hc
  hQueries_in_cache _ hm := by simp [chopInit] at hm

private theorem chopGoodInv_walk_tree {M O C B : Type} [DecidableEq M]
    [DecidableEq O] [DecidableEq C] [DecidableEq B]
    {iv : O × C} {enc : M → List B} {st : ChopMDCoupledState M O C B}
    (hinv : ChopMDGoodInv iv enc st) {blks : List B} {v : O × C}
    (hw : mdIndiffWalk st.table iv blks = some v) : st.tree v = some blks := by
  induction blks using List.reverseRecOn generalizing v with
  | nil => cases hw; exact hinv.tree_iv
  | append_singleton a b ih =>
    rw [chopWalk_concat, Option.bind_eq_some_iff] at hw
    obtain ⟨u, hu, hl⟩ := hw
    exact hinv.tree_step u a b v (ih hu) hl

private theorem chopFresh_tree_none {M O C B : Type} [DecidableEq M]
    [DecidableEq O] [DecidableEq C] [DecidableEq B]
    {iv : O × C} {enc : M → List B} {st : ChopMDCoupledState M O C B}
    (hinv : ChopMDGoodInv iv enc st) {y : O × C} (hfresh : ¬mdIndiffTouched iv st.table y) :
    st.tree y = none := by
  cases h : st.tree y with
  | none => rfl
  | some _ =>
    rcases hinv.tree_dom y (by simp [h]) with rfl | ⟨q, hq, rfl⟩
    · exact absurd (Or.inl rfl) hfresh
    · exact absurd (Or.inr ⟨q, hq, Or.inr rfl⟩) hfresh

private theorem chopUpdateTree_iff {O C B : Type} [DecidableEq O] [DecidableEq C]
    {tree : O × C → Option (List B)} {p : (O × C) × B} {y : O × C} (hy : tree y = none)
    {v : O × C} {blks : List B} :
    mdIndiffUpdateTree tree p y v = some blks ↔
      tree v = some blks ∨ (v = y ∧ ∃ pref, tree p.1 = some pref ∧ blks = pref ++ [p.2]) := by
  unfold mdIndiffUpdateTree
  cases tree p.1 with
  | none => simp
  | some pref =>
    simp only [hy]
    by_cases hvy : v = y <;> simp [hvy, Function.update_of_ne, hy, eq_comm]

private theorem chopWalk_cons_fresh {M O C B : Type} [DecidableEq M]
    [DecidableEq O] [DecidableEq C] [DecidableEq B]
    {iv : O × C} {enc : M → List B} {st : ChopMDCoupledState M O C B}
    (hinv : ChopMDGoodInv iv enc st) {p : (O × C) × B} {y : O × C}
    (hfresh : ¬mdIndiffTouched iv st.table y) {blks : List B} {v : O × C}
    (hw : mdIndiffWalk ((p, y) :: st.table) iv blks = some v) :
    mdIndiffWalk st.table iv blks = some v ∨
      (∃ pref, st.tree p.1 = some pref ∧ blks = pref ++ [p.2] ∧ v = y) := by
  have hy_tree := chopFresh_tree_none hinv hfresh
  induction blks using List.reverseRecOn generalizing v with
  | nil => exact Or.inl hw
  | append_singleton a b ih =>
    rw [chopWalk_concat, Option.bind_eq_some_iff] at hw
    obtain ⟨u, hu, hl⟩ := hw
    rcases ih hu with huold | ⟨pref, htp, rfl, rfl⟩
    · by_cases heq : (u, b) = p
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        simp only [List.lookup_cons_self, Option.some.injEq] at hl
        exact Or.inr ⟨a, chopGoodInv_walk_tree hinv huold, rfl, hl.symm⟩
      · rw [List.lookup_cons_of_ne heq] at hl
        exact Or.inl (by rw [chopWalk_concat, huold]; exact hl)
    · by_cases heq : (u, b) = p
      · rw [← (Prod.mk.inj heq).1, hy_tree] at htp; cases htp
      · rw [List.lookup_cons_of_ne heq] at hl
        exact absurd (Or.inr ⟨_, List.mem_of_lookup_eq_some hl, Or.inl rfl⟩) hfresh

/-- Adding a fresh edge `(p, y)` leaves `mdIndiffWalk` unchanged on every path other than the
unique extension `pref ++ [p.2]` from `p.1`. -/
theorem chopWalk_cons_eq_of_ne {M O C B : Type} [DecidableEq M]
    [DecidableEq O] [DecidableEq C] [DecidableEq B]
    {iv : O × C} {enc : M → List B} {st : ChopMDCoupledState M O C B}
    (hinv : ChopMDGoodInv iv enc st) {p : (O × C) × B} {y : O × C}
    (hp : st.table.lookup p = none) (hfresh : ¬mdIndiffTouched iv st.table y)
    {blks : List B} (hne : ∀ pref, st.tree p.1 = some pref → blks ≠ pref ++ [p.2]) :
    mdIndiffWalk ((p, y) :: st.table) iv blks = mdIndiffWalk st.table iv blks := by
  cases hw : mdIndiffWalk ((p, y) :: st.table) iv blks with
  | none =>
    cases hw' : mdIndiffWalk st.table iv blks with
    | none => rfl
    | some v => rw [chopWalk_cons_preserve hp hw'] at hw; cases hw
  | some v =>
    rcases chopWalk_cons_fresh hinv hfresh hw with hold | ⟨pref, htp, heq, _⟩
    · exact hold.symm
    · exact absurd heq (hne pref htp)

private theorem chopGoodInv_cons_edge {M O C B : Type} [DecidableEq M]
    [DecidableEq O] [DecidableEq C] [DecidableEq B]
    {iv : O × C} {enc : M → List B} {st : ChopMDCoupledState M O C B}
    (hinv : ChopMDGoodInv iv enc st) {p : (O × C) × B} {y : O × C} {cf' : List (M × O)}
    (hp : st.table.lookup p = none) (hfresh : ¬mdIndiffTouched iv st.table y)
    (hcf_nd : cf'.Pairwise (fun a b => a.1 ≠ b.1)) (hcf_ext : ∀ e ∈ st.cacheF, e ∈ cf')
    (hcf_new : ∀ m, (∃ pref, st.tree p.1 = some pref ∧ enc m = pref ++ [p.2]) →
      cf'.lookup m = some y.1)
    (hcf_old : ∀ m, (∀ pref, st.tree p.1 = some pref → enc m ≠ pref ++ [p.2]) →
      cf'.lookup m = st.cacheF.lookup m) (b' : Bool) :
    ChopMDGoodInv iv enc ⟨cf', st.hQueries, (p, y) :: st.table,
      mdIndiffUpdateTree st.tree p y, b'⟩ := by
  have hy_tree := chopFresh_tree_none hinv hfresh
  have hupd := @chopUpdateTree_iff O C B _ _ st.tree p y hy_tree
  refine {
    table_nodup := List.pairwise_cons.mpr
      ⟨fun q hq => bne_iff_ne.mp (List.lookup_eq_none_iff.mp hp q hq), hinv.table_nodup⟩
    cacheF_nodup := hcf_nd
    tree_iv := hupd.mpr (Or.inl hinv.tree_iv)
    tree_dom := fun v hv => by
      obtain ⟨blks, hblks⟩ := Option.isSome_iff_exists.mp hv
      rcases hupd.mp hblks with h | ⟨rfl, _⟩
      · exact (hinv.tree_dom v (by simp [h])).imp id fun ⟨q, hq, hq'⟩ =>
          ⟨q, List.mem_cons_of_mem _ hq, hq'⟩
      · exact Or.inr ⟨(p, v), List.mem_cons_self, rfl⟩
    tree_walk := fun v blks htv => by
      rcases hupd.mp htv with h | ⟨rfl, pref, htp, rfl⟩
      · exact chopWalk_cons_preserve hp (hinv.tree_walk v blks h)
      · rw [chopWalk_concat, chopWalk_cons_preserve hp (hinv.tree_walk p.1 pref htp)]; simp
    tree_step := fun v blks b w htv hl => by
      have htv0 : st.tree v = some blks := by
        rcases hupd.mp htv with h | ⟨rfl, pref, htp, rfl⟩
        · exact h
        · by_cases heq : (v, b) = p
          · rw [← (Prod.mk.inj heq).1, hy_tree] at htp; cases htp
          · rw [List.lookup_cons_of_ne heq] at hl
            exact absurd (Or.inr ⟨_, List.mem_of_lookup_eq_some hl, Or.inl rfl⟩) hfresh
      by_cases heq : (v, b) = p
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        simp only [List.lookup_cons_self, Option.some.injEq] at hl; subst hl
        exact hupd.mpr (Or.inr ⟨rfl, blks, htv0, rfl⟩)
      · rw [List.lookup_cons_of_ne heq] at hl
        exact hupd.mpr (Or.inl (hinv.tree_step v blks b w htv0 hl))
    completed_eq_cache := fun m v hw => by
      rcases chopWalk_cons_fresh hinv hfresh hw with hold | ⟨pref, htp, heq, rfl⟩
      · by_cases hhit : ∃ pref, st.tree p.1 = some pref ∧ enc m = pref ++ [p.2]
        · obtain ⟨pref, htp, hm⟩ := hhit
          rw [hm, chopWalk_concat, hinv.tree_walk p.1 pref htp, Option.bind_some, hp] at hold
          cases hold
        · push Not at hhit; rw [hcf_old m hhit]; exact hinv.completed_eq_cache m v hold
      · exact hcf_new m ⟨pref, htp, heq⟩
    pending_in_hQueries := fun m hc hnone => by
      have hhit : ∀ pref, st.tree p.1 = some pref → enc m ≠ pref ++ [p.2] := fun pref htp heq =>
        by rw [heq, chopWalk_concat, chopWalk_cons_preserve hp (hinv.tree_walk p.1 pref htp)]
            at hnone; simp at hnone
      rw [hcf_old m hhit] at hc; rw [chopWalk_cons_eq_of_ne hinv hp hfresh hhit] at hnone
      exact hinv.pending_in_hQueries m hc hnone
    hQueries_in_cache := fun m hm => by
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hinv.hQueries_in_cache m hm)
      simp [(List.lookup_eq_some_iff_mem (List.nodup_iff_pairwise_ne.mpr
        (List.pairwise_map.mpr hcf_nd))).mpr (hcf_ext _ (List.mem_of_lookup_eq_some hv))]
  }

/-- Unchanged `cacheF` and message walks preserve `chopPending`. -/
theorem chopPending_eq_of_walk_eq {M O C B : Type}
    [DecidableEq O] [DecidableEq C] [DecidableEq B]
    {iv : O × C} {enc : M → List B} {st st' : ChopMDCoupledState M O C B}
    (hcf : st'.cacheF = st.cacheF)
    (hw : ∀ m, mdIndiffWalk st'.table iv (enc m) = mdIndiffWalk st.table iv (enc m)) :
    chopPending iv enc st' = chopPending iv enc st := by
  unfold chopPending; rw [hcf]
  exact congrArg List.length (List.filter_congr fun q _ => by rw [hw q.1])

/-- Completing a cached message's walk decreases `chopPending` by `1`. -/
theorem chopPending_leaf_hit {M O C B : Type} [DecidableEq M]
    [DecidableEq O] [DecidableEq C] [DecidableEq B]
    {iv : O × C} {enc : M → List B} {st st' : ChopMDCoupledState M O C B}
    {m : M} {y : O × C} (hcf : st'.cacheF = st.cacheF)
    (hnodup : st.cacheF.Pairwise (fun a b => a.1 ≠ b.1))
    (hmem : (st.cacheF.lookup m).isSome)
    (hnew : mdIndiffWalk st'.table iv (enc m) = some y)
    (hold : mdIndiffWalk st.table iv (enc m) = none)
    (hother : ∀ m', m' ≠ m →
      mdIndiffWalk st'.table iv (enc m') = mdIndiffWalk st.table iv (enc m')) :
    chopPending iv enc st = chopPending iv enc st' + 1 := by
  unfold chopPending; rw [hcf]
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hmem
  have hm_in : (m, z) ∈ st.cacheF := List.mem_of_lookup_eq_some hz
  clear hcf hmem hz; generalize st.cacheF = cf at hm_in hnodup ⊢
  induction cf with
  | nil => simp at hm_in
  | cons e rest ih =>
    rcases List.pairwise_cons.mp hnodup with ⟨hfresh, hrest⟩
    rcases List.mem_cons.mp hm_in with rfl | hm_rest
    · have hflt : rest.filter (fun q => (mdIndiffWalk st'.table iv (enc q.1)).isNone) =
          rest.filter (fun q => (mdIndiffWalk st.table iv (enc q.1)).isNone) :=
        List.filter_congr fun q hq => by rw [hother q.1 (Ne.symm (hfresh q hq))]
      simp [hnew, hold, hflt]
    · simp only [List.filter_cons, hother e.1 (hfresh (m, z) hm_rest)]
      cases (mdIndiffWalk st.table iv (enc e.1)).isNone <;> simp [ih hm_rest hrest]

private theorem chopPhase1_P_leaf_ne {M O C B : Type} [DecidableEq M]
    [DecidableEq O] [DecidableEq C] [DecidableEq B]
    {iv : O × C} {enc : M → List B} {encInv : List B → Option M}
    (hencInv : ∀ blks m, encInv blks = some m ↔ enc m = blks)
    {st : ChopMDCoupledState M O C B} (hinv : ChopMDGoodInv iv enc st)
    {p : (O × C) × B} {pref : List B} {m m' : M} {a : O × C}
    (hl : st.table.lookup p = none) (ht : st.tree p.1 = some pref)
    (hi : encInv (pref ++ [p.2]) = some m)
    (hnone : (mdIndiffWalk ((p, a) :: st.table) iv (enc m')).isNone = true) :
    ∀ pref', st.tree p.1 = some pref' → enc m' ≠ pref' ++ [p.2] := by
  intro pref' htp' heq'
  have h1 := (hencInv _ m').mpr (by rw [heq', Option.some.inj (htp'.symm.trans ht)])
  have heq_m : m' = m := Option.some.inj (h1.symm.trans hi)
  have hpfm : enc m' = pref ++ [p.2] := heq_m ▸ (hencInv _ m).mp hi
  rw [hpfm, chopWalk_concat, chopWalk_cons_preserve hl (hinv.tree_walk p.1 pref ht)] at hnone
  simp at hnone

/-- Good Phase 1 `P`-steps preserve `ChopMDGoodInv` and only resolve pending queries. -/
theorem chopPhase1_P_preserves_goodInv {M O C B : Type} [DecidableEq M]
    [Fintype O] [Nonempty O] [DecidableEq O]
    [Fintype C] [Nonempty C] [DecidableEq C] [DecidableEq B]
    {iv : O × C} {enc : M → List B} {encInv : List B → Option M}
    (hencInv : ∀ blks m, encInv blks = some m ↔ enc m = blks)
    {p : (O × C) × B} {st : ChopMDCoupledState M O C B} (hinv : ChopMDGoodInv iv enc st)
    {a : O × C} {st' : ChopMDCoupledState M O C B}
    (hmem : (a, st') ∈ (chopPhase1Handler iv encInv (.inr (.inr p)) st).support)
    (hs' : st'.bad = false) :
    ChopMDGoodInv iv enc st' ∧
      ∀ m', (st'.cacheF.lookup m').isSome → (mdIndiffWalk st'.table iv (enc m')).isNone →
        (st.cacheF.lookup m').isSome ∧ (mdIndiffWalk st.table iv (enc m')).isNone := by
  have hfr (hb : (st.bad || mdIndiffTouchedBool iv st.table a) = false) :
      ¬mdIndiffTouched iv st.table a := by
    rw [← mdIndiffTouchedBool_eq_true_iff]
    simp only [Bool.or_eq_false_iff] at hb; simp [hb.2]
  have huniq {pref : List B} {m m' : M} (ht : st.tree p.1 = some pref)
      (hi : encInv (pref ++ [p.2]) = some m) {pref' : List B}
      (htp' : st.tree p.1 = some pref') (heq' : enc m' = pref' ++ [p.2]) : m' = m :=
    Option.some.inj (((hencInv _ m').mpr
      (by rw [heq', Option.some.inj (htp'.symm.trans ht)])).symm.trans hi)
  rcases chopPhase1_P_cases hmem with
    ⟨_, rfl⟩ | ⟨hl, hnl, rfl⟩ | ⟨hl, pref, m, ht, hi, hc, rfl⟩ | ⟨hl, pref, m, ht, hi, hc, rfl⟩
  · exact ⟨hinv, fun _ h1 h2 => ⟨h1, h2⟩⟩
  · have hfresh := hfr (by simpa [chopStepEdge] using hs')
    have hne : ∀ m' pref', st.tree p.1 = some pref' → enc m' ≠ pref' ++ [p.2] :=
      fun m' pref' htp' heq' => by
        have h1 := (hencInv _ m').mpr heq'; rw [hnl pref' htp'] at h1; cases h1
    refine ⟨chopGoodInv_cons_edge hinv hl hfresh hinv.cacheF_nodup (fun _ h => h)
      (fun m' ⟨pref', htp', heq'⟩ => absurd heq' (hne m' pref' htp'))
      (fun _ _ => rfl) _, fun m' h1 h2 => ⟨h1, ?_⟩⟩
    dsimp only [chopStepEdge] at h2
    rwa [chopWalk_cons_eq_of_ne hinv hl hfresh (hne m')] at h2
  · have hfresh := hfr (by simpa [chopStepEdge] using hs')
    refine ⟨chopGoodInv_cons_edge hinv hl hfresh hinv.cacheF_nodup (fun _ h => h)
      (fun m' ⟨pref', htp', heq'⟩ => huniq ht hi htp' heq' ▸ hc)
      (fun _ _ => rfl) _, fun m' h1 h2 => ⟨h1, ?_⟩⟩
    dsimp only [chopStepEdge] at h2
    rwa [chopWalk_cons_eq_of_ne hinv hl hfresh (chopPhase1_P_leaf_ne hencInv hinv hl ht hi h2)]
      at h2
  · have hfresh := hfr (by simpa [chopStepLeafMiss, chopStepEdge] using hs')
    have hpfm : enc m = pref ++ [p.2] := (hencInv _ m).mp hi
    refine ⟨chopGoodInv_cons_edge hinv hl hfresh
      (List.pairwise_cons.mpr
        ⟨fun q hq => bne_iff_ne.mp (List.lookup_eq_none_iff.mp hc q hq), hinv.cacheF_nodup⟩)
      (fun _ h => List.mem_cons_of_mem _ h)
      (fun m' ⟨pref', htp', heq'⟩ => by rw [huniq ht hi htp' heq']; simp)
      (fun m' hne => List.lookup_cons_of_ne (fun heq => by subst heq; exact hne pref ht hpfm)) _,
      fun m' h1 h2 => ?_⟩
    dsimp only [chopStepLeafMiss, chopStepEdge] at h1 h2
    have hne := chopPhase1_P_leaf_ne hencInv hinv hl ht hi h2
    have hne_m : m' ≠ m := fun heq => hne pref ht (heq ▸ hpfm)
    rw [List.lookup_cons_of_ne hne_m] at h1
    rw [chopWalk_cons_eq_of_ne hinv hl hfresh hne] at h2
    exact ⟨h1, h2⟩

/-- Every good Phase 1 step preserves `ChopMDGoodInv`. -/
theorem chopPhase1_preserves_goodInv {M O C B : Type} [DecidableEq M]
    [Fintype O] [Nonempty O] [DecidableEq O]
    [Fintype C] [Nonempty C] [DecidableEq C] [DecidableEq B]
    {iv : O × C} {enc : M → List B} {encInv : List B → Option M}
    (hencInv : ∀ blks m, encInv blks = some m ↔ enc m = blks)
    (q : ℕ ⊕ (M ⊕ ((O × C) × B))) (st : ChopMDCoupledState M O C B)
    (hinv : ChopMDGoodInv iv enc st)
    (a : probOracleSpec (IndiffSpec M O ((O × C) × B) (O × C)) q)
    (st' : ChopMDCoupledState M O C B)
    (hmem : (a, st') ∈ (chopPhase1Handler iv encInv q st).support) (hs' : st'.bad = false) :
    ChopMDGoodInv iv enc st' := by
  rcases q with n | (m | p)
  · supp_cases hmem [chopPhase1Handler, StateT.lift]; exact hinv
  · unfold chopPhase1Handler at hmem
    cases hc : st.cacheF.lookup m with
    | some z =>
      simp only [hc] at hmem; supp_cases hmem
      exact { hinv with
        pending_in_hQueries := fun m' hlu hn =>
          List.mem_cons_of_mem _ (hinv.pending_in_hQueries m' hlu hn)
        hQueries_in_cache := fun m' hm' =>
          (List.mem_cons.mp hm').elim (fun h => by simp [h, hc]) (hinv.hQueries_in_cache m') }
    | none =>
      simp only [hc] at hmem; supp_cases hmem
      exact { hinv with
        cacheF_nodup := List.pairwise_cons.mpr
          ⟨fun q hq => bne_iff_ne.mp (List.lookup_eq_none_iff.mp hc q hq), hinv.cacheF_nodup⟩
        completed_eq_cache := fun m' v hw => by
          dsimp only [chopStepHMiss] at hw ⊢
          have hne : m' ≠ m := fun h => by
            have := hinv.completed_eq_cache m v (h ▸ hw); simp [hc] at this
          rw [List.lookup_cons_of_ne hne]; exact hinv.completed_eq_cache m' v hw
        pending_in_hQueries := fun m' hlu hn => by
          dsimp only [chopStepHMiss] at hlu hn ⊢
          by_cases hmm : m' = m
          · exact hmm ▸ List.mem_cons_self
          · rw [List.lookup_cons_of_ne hmm] at hlu
            exact List.mem_cons_of_mem _ (hinv.pending_in_hQueries m' hlu hn)
        hQueries_in_cache := fun m' hm' => by
          dsimp only [chopStepHMiss] at hm' ⊢
          by_cases hmm : m' = m
          · simp [hmm]
          · rw [List.lookup_cons_of_ne hmm]
            exact hinv.hQueries_in_cache m' ((List.mem_cons.mp hm').resolve_left hmm) }
  · exact (chopPhase1_P_preserves_goodInv hencInv hinv hmem hs').1

/-- Good `chopPhase2Blocks` runs preserve `ChopMDGoodInv`, extend the walk, and only resolve
pending queries. -/
theorem chopPhase2Blocks_preserves_goodInv {M O C B : Type} [DecidableEq M]
    [Fintype O] [Nonempty O] [DecidableEq O]
    [Fintype C] [Nonempty C] [DecidableEq C] [DecidableEq B]
    {iv : O × C} {enc : M → List B} {encInv : List B → Option M}
    (hencInv : ∀ blks m, encInv blks = some m ↔ enc m = blks)
    {pref suf : List B} {h : O × C} {st : ChopMDCoupledState M O C B}
    (hinv : ChopMDGoodInv iv enc st) (hpref : mdIndiffWalk st.table iv pref = some h)
    {x : (O × C) × ChopMDCoupledState M O C B}
    (hx : x ∈ ((chopPhase2Blocks iv encInv h suf).run st).support) (hxbad : x.2.bad = false) :
    ChopMDGoodInv iv enc x.2 ∧ mdIndiffWalk x.2.table iv (pref ++ suf) = some x.1 ∧
      ∀ m', (x.2.cacheF.lookup m').isSome → (mdIndiffWalk x.2.table iv (enc m')).isNone →
        (st.cacheF.lookup m').isSome ∧ (mdIndiffWalk st.table iv (enc m')).isNone := by
  induction suf generalizing pref h st with
  | nil =>
    supp_cases hx [chopPhase2Blocks, StateT.run_pure]
    exact ⟨hinv, by simp [hpref], fun _ h1 h2 => ⟨h1, h2⟩⟩
  | cons b bs ih =>
    supp_cases hx [chopPhase2Blocks, StateT.run_bind] with ⟨y, hy1, hy2⟩
    have hybad : y.2.bad = false := Bool.eq_false_iff.mpr fun hb =>
      Bool.noConfusion (((chopPhase2Blocks_grow iv encInv y.1 bs y.2 x hy2).2.1 hb).symm.trans
        hxbad)
    obtain ⟨hyinv, hy_pend⟩ := chopPhase1_P_preserves_goodInv hencInv hinv hy1 hybad
    have hsub := (chopPhase1_step_mono iv encInv (.inr (.inr (h, b))) st y.1 y.2 hy1).2.1
    have hywalk : mdIndiffWalk y.2.table iv (pref ++ [b]) = some y.1 := by
      rw [chopWalk_concat, mdIndiffWalk_mono_of_sub hsub hyinv.table_nodup hpref]
      exact (List.lookup_eq_some_iff_mem
        (List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr hyinv.table_nodup))).mpr
        (chopPhase1_P_mem_table iv encInv (h, b) st hy1)
    obtain ⟨hxinv, hxwalk, hx_pend⟩ := ih hyinv hywalk hy2
    exact ⟨hxinv, by simpa [List.append_assoc] using hxwalk,
      fun m' h1 h2 => let hp := hx_pend m' h1 h2; hy_pend m' hp.1 hp.2⟩

private theorem chopPhase2All_preserves_goodInv {M O C B : Type} [DecidableEq M]
    [Fintype O] [Nonempty O] [DecidableEq O]
    [Fintype C] [Nonempty C] [DecidableEq C] [DecidableEq B]
    {iv : O × C} {enc : M → List B} {encInv : List B → Option M}
    (hencInv : ∀ blks m, encInv blks = some m ↔ enc m = blks)
    (ms : List M) (st : ChopMDCoupledState M O C B) (hinv : ChopMDGoodInv iv enc st)
    {x : Unit × ChopMDCoupledState M O C B}
    (hx : x ∈ ((chopPhase2All iv enc encInv ms).run st).support) (hxbad : x.2.bad = false) :
    ChopMDGoodInv iv enc x.2 ∧ ∀ m ∈ ms, (mdIndiffWalk x.2.table iv (enc m)).isSome := by
  induction ms generalizing st with
  | nil =>
    supp_cases hx [chopPhase2All, StateT.run_pure]
    exact ⟨hinv, fun _ hm => absurd hm List.not_mem_nil⟩
  | cons m ms ih =>
    supp_cases hx [chopPhase2All, StateT.run_bind] with ⟨y, hy1, hy2⟩
    have hmon := chopPhase2All_mono iv enc encInv ms y.2 x hy2
    have hybad : y.2.bad = false := Bool.eq_false_iff.mpr fun hb =>
      Bool.noConfusion ((hmon.1 hb).symm.trans hxbad)
    obtain ⟨hyinv, hym, _⟩ := chopPhase2Blocks_preserves_goodInv hencInv
      (pref := []) (suf := enc m) hinv rfl hy1 hybad
    obtain ⟨hxinv, hxms⟩ := ih y.2 hyinv hy2
    refine ⟨hxinv, fun m' hm' => (List.mem_cons.mp hm').elim (fun h => ?_) (hxms m')⟩
    subst h; simp only [List.nil_append] at hym
    simp [mdIndiffWalk_mono_of_sub hmon.2.1 hxinv.table_nodup hym]

/-- Good terminal states of `chopCoupledRun` satisfy `ChopMDGoodInv` and are consistent with
every compression function agreeing with `st.table`. -/
theorem chopCoupledRun_good_inv_and_done {M O C B : Type} [DecidableEq M]
    [Fintype O] [Nonempty O] [DecidableEq O]
    [Fintype C] [Nonempty C] [DecidableEq C] [DecidableEq B]
    {iv : O × C} {enc : M → List B} (henc_ne : ∀ m, enc m ≠ [])
    {encInv : List B → Option M} (hencInv : ∀ blks m, encInv blks = some m ↔ enc m = blks)
    (D : IndiffDistinguisher M O ((O × C) × B) (O × C))
    {b : Bool} {st : ChopMDCoupledState M O C B}
    (hmem : (b, st) ∈ (chopCoupledRun iv enc encInv D).support) (hbad : st.bad = false) :
    ChopMDGoodInv iv enc st ∧
      ∀ f : (O × C) × B → O × C, (∀ p ∈ st.table, f p.1 = p.2) →
        chopConsistent iv enc f st := by
  obtain ⟨st₁, _, h2, _, hinv1⟩ := indiffCoupledFrom_good_phase1
    (chopPhase1Handler iv encInv) (fun s => (chopPhase2All iv enc encInv s.hQueries).run s)
    (·.bad) (ChopMDGoodInv iv enc)
    (fun q s a s' hp => (chopPhase1_step_mono iv encInv q s a s' hp).1)
    (fun s x hx => (chopPhase2All_mono iv enc encInv s.hQueries s x hx).1)
    (fun q s a s' hp _ hinv hs' =>
      chopPhase1_preserves_goodInv hencInv q s hinv a s' hp hs')
    D (chopGoodInv_init iv enc henc_ne) hmem hbad
  have hmon2 := chopPhase2All_mono iv enc encInv st₁.hQueries st₁ ((), st) h2
  obtain ⟨hinv2, hdone⟩ := chopPhase2All_preserves_goodInv hencInv st₁.hQueries st₁ hinv1 h2 hbad
  refine ⟨hinv2, fun f hf => ⟨hbad, hinv2, hf, fun p hp => ?_⟩⟩
  have hlu := (List.lookup_eq_some_iff_mem
    (List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr hinv2.cacheF_nodup))).mpr hp
  cases hw : mdIndiffWalk st.table iv (enc p.1) with
  | some v =>
    have hv := hinv2.completed_eq_cache p.1 v hw
    exact (Option.some.inj (hv.symm.trans hlu)).symm ▸
      congrArg Prod.fst (mdIndiffWalk_eq_some_mdEval hf hw)
  | none =>
    have hdone_m := hdone p.1 (hmon2.2.2.2 ▸ hinv2.pending_in_hQueries p.1 (by simp [hlu])
      (by simp [hw]))
    simp [hw] at hdone_m

/-- Monotonicity of `(bad, table, cacheF)` across `chopCoupledFrom`. -/
theorem chopCoupled_run_mono {M O C B : Type} [DecidableEq M]
    [Fintype O] [Nonempty O] [DecidableEq O]
    [Fintype C] [Nonempty C] [DecidableEq C] [DecidableEq B]
    (iv : O × C) (enc : M → List B) (encInv : List B → Option M)
    (D : IndiffDistinguisher M O ((O × C) × B) (O × C))
    (s0 st' : ChopMDCoupledState M O C B) (b : Bool)
    (hmem : (b, st') ∈ (chopCoupledFrom iv enc encInv D s0).support) :
    (s0.bad = true → st'.bad = true) ∧
      (∀ e ∈ s0.table, e ∈ st'.table) ∧ (∀ e ∈ s0.cacheF, e ∈ st'.cacheF) :=
  indiffCoupledFrom_mono (chopPhase1Handler iv encInv)
    (fun s => (chopPhase2All iv enc encInv s.hQueries).run s)
    (·.bad) (·.table) (·.cacheF)
    (chopPhase1_step_mono iv encInv)
    (fun s x hx =>
      let hm := chopPhase2All_mono iv enc encInv s.hQueries s x hx
      ⟨hm.1, hm.2.1, hm.2.2.1⟩)
    D s0 st' b hmem

/-! ### Weight function and weighted consistency tower -/

open Cslib.Probability.PMF

namespace Internal

/-- Extension weight `|O * C|^|table| * |O|^pending` for a coupled state. -/
@[expose] noncomputable def chopWeight {M O C B : Type}
    [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C] [DecidableEq B]
    (iv : O × C) (enc : M → List B) (st : ChopMDCoupledState M O C B) : ℝ≥0∞ :=
  (Fintype.card (O × C) : ℝ≥0∞) ^ st.table.length *
    (Fintype.card O : ℝ≥0∞) ^ chopPending iv enc st

private theorem chopWalk_leaf_transition {M O C B : Type} [DecidableEq M]
    [DecidableEq O] [DecidableEq C] [DecidableEq B]
    {iv : O × C} {enc : M → List B} {encInv : List B → Option M}
    (hencInv : ∀ blks m, encInv blks = some m ↔ enc m = blks)
    {p : (O × C) × B} {pref : List B} {m : M} {y : O × C} {st : ChopMDCoupledState M O C B}
    (hinv : ChopMDGoodInv iv enc st) (hl : st.table.lookup p = none)
    (ht : st.tree p.1 = some pref) (hi : encInv (pref ++ [p.2]) = some m)
    (hfresh : ¬mdIndiffTouched iv st.table y) :
    mdIndiffWalk st.table iv (enc m) = none ∧
      mdIndiffWalk ((p, y) :: st.table) iv (enc m) = some y ∧
      ∀ m', m' ≠ m →
        mdIndiffWalk ((p, y) :: st.table) iv (enc m') = mdIndiffWalk st.table iv (enc m') := by
  have hpfm : enc m = pref ++ [p.2] := (hencInv _ m).mp hi
  refine ⟨by rw [hpfm, chopWalk_concat, hinv.tree_walk p.1 pref ht, Option.bind_some, hl],
    by rw [hpfm, chopWalk_concat, chopWalk_cons_preserve hl (hinv.tree_walk p.1 pref ht)]; simp,
    fun m' hne => chopWalk_cons_eq_of_ne hinv hl hfresh fun pref' htp' heq' =>
      hne (Option.some.inj (((hencInv _ m').mpr
        (by rw [heq', Option.some.inj (htp'.symm.trans ht)])).symm.trans hi))⟩

private theorem chopFresh_of_edge_bad {M O C B : Type} [DecidableEq O] [DecidableEq C]
    {iv : O × C} {st : ChopMDCoupledState M O C B} {y : O × C}
    (hs : st.bad = false) (hb : (st.bad || mdIndiffTouchedBool iv st.table y) = false) :
    ¬mdIndiffTouched iv st.table y := by
  rw [← mdIndiffTouchedBool_eq_true_iff]
  simpa [hs] using hb

private theorem chopStep_leaf_hit_weight {M O C B : Type} [DecidableEq M]
    [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C] [DecidableEq B]
    {iv : O × C} {enc : M → List B} {encInv : List B → Option M}
    (hencInv : ∀ blks m, encInv blks = some m ↔ enc m = blks)
    {p : (O × C) × B} {pref : List B} {m : M} {y : O × C} {st : ChopMDCoupledState M O C B}
    (hinv : ChopMDGoodInv iv enc st) (hs : st.bad = false) (hl : st.table.lookup p = none)
    (ht : st.tree p.1 = some pref) (hi : encInv (pref ++ [p.2]) = some m)
    (hc : (st.cacheF.lookup m).isSome) (hb : (chopStepEdge iv st p y).bad = false) :
    chopWeight iv enc (chopStepEdge iv st p y) =
      chopWeight iv enc st * (Fintype.card C : ℝ≥0∞) := by
  obtain ⟨hold, hnew, hother⟩ :=
    chopWalk_leaf_transition hencInv hinv hl ht hi (chopFresh_of_edge_bad hs hb)
  have hpend := chopPending_leaf_hit (st := st) (st' := chopStepEdge iv st p y)
    rfl hinv.cacheF_nodup hc hnew hold hother
  rw [chopWeight, chopWeight, hpend]
  simp only [chopStepEdge, List.length_cons, pow_succ, Fintype.card_prod, Nat.cast_mul]; ring

private theorem chopStep_leaf_miss_weight {M O C B : Type} [DecidableEq M]
    [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C] [DecidableEq B]
    {iv : O × C} {enc : M → List B} {encInv : List B → Option M}
    (hencInv : ∀ blks m, encInv blks = some m ↔ enc m = blks)
    {p : (O × C) × B} {pref : List B} {m : M} {y : O × C} {st : ChopMDCoupledState M O C B}
    (hinv : ChopMDGoodInv iv enc st) (hs : st.bad = false) (hl : st.table.lookup p = none)
    (ht : st.tree p.1 = some pref) (hi : encInv (pref ++ [p.2]) = some m)
    (hc : st.cacheF.lookup m = none) (hb : (chopStepLeafMiss iv st p m y).bad = false) :
    chopWeight iv enc (chopStepLeafMiss iv st p m y) =
      chopWeight iv enc st * (Fintype.card (O × C) : ℝ≥0∞) := by
  obtain ⟨_, hnew, hother⟩ :=
    chopWalk_leaf_transition hencInv hinv hl ht hi (chopFresh_of_edge_bad hs hb)
  have hp : chopPending iv enc (chopStepLeafMiss iv st p m y) = chopPending iv enc st := by
    simp only [chopPending, chopStepLeafMiss, chopStepEdge, List.filter_cons, hnew,
      Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    exact congrArg List.length (List.filter_congr fun q hq => by
      rw [hother q.1 fun heq => bne_iff_ne.mp (List.lookup_eq_none_iff.mp hc q hq) heq.symm])
  rw [chopWeight, chopWeight, hp]
  simp only [chopStepLeafMiss, chopStepEdge, List.length_cons, pow_succ]; ring

private theorem chopWeighted_P_full {M O C B : Type} [DecidableEq M]
    [Fintype O] [Nonempty O] [DecidableEq O]
    [Fintype C] [Nonempty C] [DecidableEq C] [DecidableEq B]
    {iv : O × C} {enc : M → List B} {encInv : List B → Option M}
    {f : (O × C) × B → O × C} {p : (O × C) × B} {st : ChopMDCoupledState M O C B}
    {R : ℝ≥0∞} {g : (O × C) × ChopMDCoupledState M O C B → ℝ≥0∞}
    (hg : ∀ y ∈ (chopPhase1Handler iv encInv (.inr (.inr p)) st).support,
      chopConsistent iv enc f y.2 → y.1 = f p → g y ≤ R * chopWeight iv enc y.2)
    (F : O × C → ChopMDCoupledState M O C B)
    (heq : chopPhase1Handler iv encInv (.inr (.inr p)) st =
      (PMF.uniformOfFintype (O × C)).map fun y => (y, F y))
    (hw : chopConsistent iv enc f (F (f p)) →
      chopWeight iv enc (F (f p)) = chopWeight iv enc st * (Fintype.card (O × C) : ℝ≥0∞)) :
    weightedSupportSum (chopPhase1Handler iv encInv (.inr (.inr p)) st)
        (fun y => chopConsistent iv enc f y.2 ∧ y.1 = f p) g ≤
      R * chopWeight iv enc st := by
  rw [heq]
  refine weightedSupportSum_uniformOfFintype_map_le _ _ g (f p) _ (fun v hv hq => hv hq.2)
    fun hq => ?_
  have hs1 := hg (f p, F (f p)) (heq ▸ (PMF.mem_support_map_iff _ _ _).mpr
    ⟨f p, by rw [PMF.mem_support_iff, PMF.uniformOfFintype_apply]
             exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _), rfl⟩) hq.1 hq.2
  rw [hw hq.1, ← mul_assoc] at hs1; exact hs1

/-- Per-step weighted consistency bound for a Phase 1 `P`-call. -/
theorem chopWeighted_P_step {M O C B : Type} [DecidableEq M]
    [Fintype O] [Nonempty O] [DecidableEq O]
    [Fintype C] [Nonempty C] [DecidableEq C] [DecidableEq B]
    {iv : O × C} {enc : M → List B} {encInv : List B → Option M}
    (hencInv : ∀ blks m, encInv blks = some m ↔ enc m = blks)
    (f : (O × C) × B → O × C) (p : (O × C) × B) (st : ChopMDCoupledState M O C B)
    (hc : chopConsistent iv enc f st) (R : ℝ≥0∞)
    (g : (O × C) × ChopMDCoupledState M O C B → ℝ≥0∞)
    (hg : ∀ y ∈ (chopPhase1Handler iv encInv (.inr (.inr p)) st).support,
      chopConsistent iv enc f y.2 → y.1 = f p → g y ≤ R * chopWeight iv enc y.2) :
    weightedSupportSum (chopPhase1Handler iv encInv (.inr (.inr p)) st)
        (fun y => chopConsistent iv enc f y.2 ∧ y.1 = f p) g ≤
      R * chopWeight iv enc st := by
  have hedge_w (hnl : ∀ pref, st.tree p.1 = some pref → encInv (pref ++ [p.2]) = none)
      (hl : st.table.lookup p = none) (hc' : chopConsistent iv enc f (chopStepEdge iv st p (f p))) :
      chopWeight iv enc (chopStepEdge iv st p (f p)) =
        chopWeight iv enc st * (Fintype.card (O × C) : ℝ≥0∞) := by
    have hfresh := chopFresh_of_edge_bad hc.1 hc'.1
    have hp := chopPending_eq_of_walk_eq (st := st) (st' := chopStepEdge iv st p (f p)) rfl
      fun m => chopWalk_cons_eq_of_ne hc.2.1 hl hfresh (blks := enc m) fun pref' htp' heq' => by
        have h1 := (hencInv _ m).mpr heq'; rw [hnl pref' htp'] at h1; cases h1
    rw [chopWeight, chopWeight, hp]; simp only [chopStepEdge, List.length_cons, pow_succ]; ring
  cases hlu : st.table.lookup p with
  | some y =>
    have heq : chopPhase1Handler iv encInv (.inr (.inr p)) st = PMF.pure (y, st) := by
      simp [chopPhase1Handler, hlu]
    rw [heq, weightedSupportSum_pure]; split_ifs with h
    · exact hg _ (heq ▸ by simp) h.1 h.2
    · exact zero_le
  | none =>
    cases htr : st.tree p.1 with
    | none =>
      exact chopWeighted_P_full hg (chopStepEdge iv st p)
        (by simp [chopPhase1Handler, hlu, htr]) (hedge_w (fun _ h => by simp [htr] at h) hlu)
    | some pref =>
      cases hi : encInv (pref ++ [p.2]) with
      | none =>
        exact chopWeighted_P_full hg (chopStepEdge iv st p)
          (by simp [chopPhase1Handler, hlu, htr, hi])
          (hedge_w (fun pref' h => by rw [htr] at h; cases h; exact hi) hlu)
      | some m =>
        cases hcm : st.cacheF.lookup m with
        | some o =>
          have heq : chopPhase1Handler iv encInv (.inr (.inr p)) st =
              (PMF.uniformOfFintype C).map fun c => ((o, c), chopStepEdge iv st p (o, c)) := by
            simp [chopPhase1Handler, hlu, htr, hi, hcm]
          rw [heq]
          by_cases ho : o = (f p).1
          · refine weightedSupportSum_uniformOfFintype_map_le _ _ g (f p).2 _
              (fun c hc' hq => hc' (congrArg Prod.snd hq.2)) fun hq => ?_
            have hs1 := hg ((o, (f p).2), chopStepEdge iv st p (o, (f p).2))
              (heq ▸ by simp) hq.1 (Prod.ext ho rfl)
            rw [chopStep_leaf_hit_weight hencInv hc.2.1 hc.1 hlu htr hi (by simp [hcm]) hq.1.1,
              ← mul_assoc] at hs1; exact hs1
          · rw [weightedSupportSum_map, weightedSupportSum]
            refine le_of_eq_of_le (tsum_eq_zero_iff.mpr fun c => ?_) zero_le
            simp [show (o, c) ≠ f p from fun h => ho (congrArg Prod.fst h)]
        | none =>
          exact chopWeighted_P_full hg (chopStepLeafMiss iv st p m)
            (by simp [chopPhase1Handler, hlu, htr, hi, hcm]) fun hc' =>
            chopStep_leaf_miss_weight hencInv hc.2.1 hc.1 hlu htr hi hcm hc'.1

/-- Per-step weighted consistency bound for a Phase 1 `H`-call. -/
theorem chopWeighted_H_step {M O C B : Type} [DecidableEq M]
    [Fintype O] [Nonempty O] [DecidableEq O]
    [Fintype C] [Nonempty C] [DecidableEq C] [DecidableEq B]
    {iv : O × C} {enc : M → List B} {encInv : List B → Option M}
    (f : (O × C) × B → O × C) (m : M) (st : ChopMDCoupledState M O C B)
    (hc : chopConsistent iv enc f st) (R : ℝ≥0∞)
    (g : O × ChopMDCoupledState M O C B → ℝ≥0∞)
    (hg : ∀ y ∈ (chopPhase1Handler iv encInv (.inr (.inl m)) st).support,
      chopConsistent iv enc f y.2 → y.1 = (mdEval f iv (enc m)).1 →
      g y ≤ R * chopWeight iv enc y.2) :
    weightedSupportSum (chopPhase1Handler iv encInv (.inr (.inl m)) st)
        (fun y => chopConsistent iv enc f y.2 ∧ y.1 = (mdEval f iv (enc m)).1) g ≤
      R * chopWeight iv enc st := by
  cases hcm : st.cacheF.lookup m with
  | some z =>
    have heq : chopPhase1Handler iv encInv (.inr (.inl m)) st =
        PMF.pure (z, { st with hQueries := m :: st.hQueries }) := by
      simp [chopPhase1Handler, hcm]
    rw [heq, weightedSupportSum_pure]; split_ifs with h
    · exact hg _ (heq ▸ by simp) h.1 h.2
    · exact zero_le
  | none =>
    have heq : chopPhase1Handler iv encInv (.inr (.inl m)) st =
        (PMF.uniformOfFintype O).map fun z => (z, chopStepHMiss st m z) := by
      simp [chopPhase1Handler, hcm]
    rw [heq]
    refine weightedSupportSum_uniformOfFintype_map_le _ _ g (mdEval f iv (enc m)).1 _
      (fun v hv hq => hv hq.2) fun hq => ?_
    have hnone_m : mdIndiffWalk st.table iv (enc m) = none := by
      cases hw : mdIndiffWalk st.table iv (enc m) with
      | none => rfl
      | some v => have := hc.2.1.completed_eq_cache m v hw; simp [hcm] at this
    have hs1 := hg _ (heq ▸ by simp) hq.1 hq.2
    have hp : chopPending iv enc (chopStepHMiss st m (mdEval f iv (enc m)).1) =
        chopPending iv enc st + 1 := by simp [chopStepHMiss, chopPending, hnone_m]
    rw [chopWeight, hp] at hs1; rw [chopWeight]
    refine hs1.trans_eq ?_; simp only [chopStepHMiss, pow_succ]; ring

open scoped Classical in
private theorem chopPhase2Blocks_weighted {M O C B : Type} [DecidableEq M]
    [Fintype O] [Nonempty O] [DecidableEq O]
    [Fintype C] [Nonempty C] [DecidableEq C] [DecidableEq B]
    {iv : O × C} {enc : M → List B} {encInv : List B → Option M}
    (hencInv : ∀ blks m, encInv blks = some m ↔ enc m = blks)
    (f : (O × C) × B → O × C) (h : O × C) (suf : List B)
    (st : ChopMDCoupledState M O C B) (hc : chopConsistent iv enc f st) :
    weightedSupportSum ((chopPhase2Blocks iv encInv h suf).run st)
        (fun x => chopConsistent iv enc f x.2) (fun x => chopWeight iv enc x.2) ≤
      chopWeight iv enc st := by
  induction suf generalizing h st with
  | nil =>
    simp only [chopPhase2Blocks, rhl_inline, weightedSupportSum_pure, ite_eq_left hc, le_refl]
  | cons b bs ih =>
    simp only [chopPhase2Blocks, rhl_inline]
    refine (weightedSupportSum_bind_le _ _
      (fun y : (O × C) × ChopMDCoupledState M O C B =>
        chopConsistent iv enc f y.2 ∧ y.1 = f (h, b))
      (fun x : (O × C) × ChopMDCoupledState M O C B => chopConsistent iv enc f x.2)
      (fun x => chopWeight iv enc x.2) (fun y => chopWeight iv enc y.2)
      (fun y hy1 x hx2 hxcons => by
        have hgrow2 := chopPhase2Blocks_grow iv encInv y.1 bs y.2 x hx2
        have hybad : y.2.bad = false := Bool.eq_false_iff.mpr fun hb =>
          Bool.noConfusion ((hgrow2.2.1 hb).symm.trans hxcons.1)
        exact ⟨⟨hybad, (chopPhase1_P_preserves_goodInv hencInv hc.2.1 hy1 hybad).1,
            fun e he => hxcons.2.2.1 e (hgrow2.2.2.1 e he),
            fun e he => hxcons.2.2.2 e (hgrow2.2.2.2.1 e he)⟩,
          (hxcons.2.2.1 _ (hgrow2.2.2.1 _ (chopPhase1_P_mem_table iv encInv (h, b) st hy1))).symm⟩)
      (fun y _ ⟨hycons, _⟩ => ih y.1 y.2 hycons)).trans ?_
    simpa only [StateT.run, one_mul] using chopWeighted_P_step hencInv f (h, b) st hc 1
      (fun y => chopWeight iv enc y.2) (fun _ _ _ _ => by rw [one_mul])

/-- Weighted consistency bound for Phase 2 completion of all pending queries in `ms`. -/
theorem chopPhase2All_weighted {M O C B : Type} [DecidableEq M]
    [Fintype O] [Nonempty O] [DecidableEq O]
    [Fintype C] [Nonempty C] [DecidableEq C] [DecidableEq B]
    {iv : O × C} {enc : M → List B} {encInv : List B → Option M}
    (hencInv : ∀ blks m, encInv blks = some m ↔ enc m = blks)
    (f : (O × C) × B → O × C) (ms : List M) (st : ChopMDCoupledState M O C B)
    (hc : chopConsistent iv enc f st)
    (hpend : ∀ m, (st.cacheF.lookup m).isSome →
      (mdIndiffWalk st.table iv (enc m)).isNone → m ∈ ms) :
    weightedSupportSum ((chopPhase2All iv enc encInv ms).run st)
        (fun x => chopConsistent iv enc f x.2)
        (fun x => (Fintype.card (O × C) : ℝ≥0∞) ^ x.2.table.length) ≤
      chopWeight iv enc st := by
  induction ms generalizing st with
  | nil =>
    have hp0 : chopPending iv enc st = 0 :=
      List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr fun p hp hnone =>
        List.not_mem_nil (hpend p.1 (Option.isSome_iff_exists.mpr ⟨p.2,
          (List.lookup_eq_some_iff_mem (List.nodup_iff_pairwise_ne.mpr
            (List.pairwise_map.mpr hc.2.1.cacheF_nodup))).mpr hp⟩) hnone))
    simp only [chopPhase2All, chopWeight, rhl_inline, weightedSupportSum_pure, hc, ↓reduceIte,
      hp0, pow_zero, mul_one, le_refl]
  | cons m ms ih =>
    simp only [chopPhase2All, rhl_inline]
    refine (weightedSupportSum_bind_le _ _
      (fun y : (O × C) × ChopMDCoupledState M O C B => chopConsistent iv enc f y.2)
      (fun x : Unit × ChopMDCoupledState M O C B => chopConsistent iv enc f x.2)
      (fun x => (Fintype.card (O × C) : ℝ≥0∞) ^ x.2.table.length)
      (fun y => chopWeight iv enc y.2)
      (fun y hy1 x hx2 hxcons => by
        have hmon2 := chopPhase2All_mono iv enc encInv ms y.2 x hx2
        have hybad : y.2.bad = false := Bool.eq_false_iff.mpr fun hb =>
          Bool.noConfusion ((hmon2.1 hb).symm.trans hxcons.1)
        exact ⟨hybad, (chopPhase2Blocks_preserves_goodInv hencInv
            (pref := []) (suf := enc m) hc.2.1 rfl hy1 hybad).1,
          fun e he => hxcons.2.2.1 e (hmon2.2.1 e he),
          fun e he => hxcons.2.2.2 e (hmon2.2.2.1 e he)⟩)
      (fun y hy1 hycons => by
        obtain ⟨_, hym, hy_pend⟩ := chopPhase2Blocks_preserves_goodInv hencInv
          (pref := []) (suf := enc m) hc.2.1 rfl hy1 hycons.1
        refine ih y.2 hycons fun m' hm' hnone => ?_
        have hne : m' ≠ m := fun heq => by
          subst heq; simp only [List.nil_append] at hym; simp [hym] at hnone
        have hold := hy_pend m' hm' hnone
        exact (List.mem_cons.mp (hpend m' hold.1 hold.2)).resolve_left hne)).trans ?_
    exact chopPhase2Blocks_weighted hencInv f iv (enc m) st hc

end Internal

end Cslib.Crypto
