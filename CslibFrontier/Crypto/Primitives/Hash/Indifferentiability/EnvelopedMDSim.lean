/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.EnvelopedMDBasic

import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Ring

/-!
# Enveloped Merkle-Damgard: Two-Phase Coupling, Bad-Event Bound, and Invariants

This module defines the two-phase coupled execution (`emdCoupledRun`) for Enveloped Merkle-Damgard
indifferentiability, proves that its marginal matches the ideal game `(indiffLazyUniformRO, simEMD)`
(`emdCoupledRun_map_fst`), proves the quadratic bad-event bound `Q * (Q + 1) / |H|`
(`Internal.emdCoupledRun_bad_le`), and proves preservation of the structural invariants
`EMDGoodInv` on good executions (`emdCoupledRun_good_inv_and_done`).

It is imported privately by `CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.EnvelopedMD`
so internal coupling state and invariants are not re-exported.

## Main definitions

* `Cslib.Crypto.emdInnerWalk`, `Cslib.Crypto.emdWalk`: partial inner and full EMD table walks.
* `Cslib.Crypto.emdTouched`, `Cslib.Crypto.emdTouchedBool`: chaining values touched by `iv1`,
  `iv2`, or recorded table entries (including embedded inner values of `iv2` entries).
* `Cslib.Crypto.EMDCoupledState`, `Cslib.Crypto.emdPhase1Handler`, `Cslib.Crypto.emdPhase2Msg`,
  `Cslib.Crypto.emdPhase2All`, `Cslib.Crypto.emdCoupledRun`: two-phase coupled execution.
* `Cslib.Crypto.EMDGoodInv`, `Cslib.Crypto.emdPending`, `Cslib.Crypto.emdConsistent`: structural
  invariants, pending count, and pointwise consistency predicate.

## Main results

* `Cslib.Crypto.emdCoupledRun_map_fst`: coupled marginal matches the ideal game.
* `Cslib.Crypto.Internal.emdCoupledRun_bad_le`: explicit `Q * (Q + 1) / |H|` bad-event upper bound.
* `Cslib.Crypto.emdCoupledRun_good_inv_and_done`: good terminal states satisfy `EMDGoodInv` and
  `emdConsistent` for every compression function agreeing with `table`.

## References

* M. Bellare and T. Ristenpart, *Multi-Property-Preserving Hash Domain Extension and the EMD
  Transform*, ASIACRYPT 2006 (background credit only; no primary-PDF locator claimed).
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.OracleComp Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

/-! ### Internal partial walks, touched values, and coupled state -/

/-- Follow inner compression steps along `table` from chaining value `h`. -/
@[expose] def emdInnerWalk {H B : Type} [DecidableEq H] [DecidableEq B]
    (table : List ((H × B) × H)) : H → List B → Option H
  | h, [] => some h
  | h, b :: bs => (table.lookup (h, b)).bind fun h' => emdInnerWalk table h' bs

theorem emdInnerWalk_concat {H B : Type} [DecidableEq H] [DecidableEq B]
    (table : List ((H × B) × H)) (h : H) (a : List B) (b : B) :
    emdInnerWalk table h (a ++ [b]) = (emdInnerWalk table h a).bind fun h' =>
      table.lookup (h', b) := by
  induction a generalizing h with
  | nil => simp [emdInnerWalk]
  | cons x xs ih =>
    simp only [List.cons_append, emdInnerWalk]
    cases table.lookup (h, x) <;> simp [ih]

/-- Follow a full EMD evaluation (inner chain from `iv1` then outer step at `iv2`) in `table`. -/
@[expose] def emdWalk {H B T : Type} [DecidableEq H] [DecidableEq B]
    (table : List ((H × B) × H)) (iv₁ iv₂ : H) (env : B ≃ H × T) (p : List B × T) : Option H :=
  (emdInnerWalk table iv₁ p.1).bind fun h => table.lookup (iv₂, env.symm (h, p.2))

/-- Chaining values touched by `iv1`, `iv2`, table outputs, non-`iv2` sources, or embedded inner
chaining values of `iv2` entries. -/
@[expose] def emdTouched {H B T : Type} (iv₁ iv₂ : H) (env : B ≃ H × T)
    (table : List ((H × B) × H)) (y : H) : Prop :=
  y = iv₁ ∨ y = iv₂ ∨
    ∃ p ∈ table,
      match p with
      | ((u, b), w) => (u = iv₂ ∧ (env b).1 = y) ∨ (u ≠ iv₂ ∧ u = y) ∨ w = y

/-- Decidable boolean test for `emdTouched`. -/
@[expose] def emdTouchedBool {H B T : Type} [DecidableEq H] (iv₁ iv₂ : H) (env : B ≃ H × T)
    (table : List ((H × B) × H)) (y : H) : Bool :=
  decide (y = iv₁) || decide (y = iv₂) ||
    table.any fun ((u, b), w) => decide ((if u = iv₂ then (env b).1 else u) = y ∨ w = y)

theorem emdTouchedBool_eq_true_iff {H B T : Type} [DecidableEq H]
    (iv₁ iv₂ : H) (env : B ≃ H × T) (table : List ((H × B) × H)) (y : H) :
    emdTouchedBool iv₁ iv₂ env table y = true ↔ emdTouched iv₁ iv₂ env table y := by
  simp only [emdTouchedBool, emdTouched, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    or_assoc]
  refine or_congr_right (or_congr_right
    (exists_congr fun ⟨⟨u, _⟩, _⟩ => and_congr_right fun _ => ?_))
  by_cases h : u = iv₂ <;> simp [h]

private theorem toOuterMeasure_uniformOfFintype_emdTouched_le {H B T β γ : Type}
    [Fintype H] [Nonempty H]
    (iv₁ iv₂ : H) (env : B ≃ H × T) (table : List ((H × B) × H))
    (out : H → β) (F : H → γ) (bad : γ → Prop)
    (hbad : ∀ y, bad (F y) → emdTouched iv₁ iv₂ env table y) :
    ((PMF.uniformOfFintype H).map fun y => (out y, F y)).toOuterMeasure {x | bad x.2} ≤
      (2 * table.length + 2 : ℕ) * (Fintype.card H : ℝ≥0∞)⁻¹ := by
  classical
  let proj₁ : (H × B) × H → H := fun p => if p.1.1 = iv₂ then (env p.1.2).1 else p.1.1
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFintype]
  gcongr
  have hsub : (Finset.univ.filter fun y : H => y ∈ (fun y => (out y, F y)) ⁻¹' {x | bad x.2}) ⊆
      ({iv₁, iv₂} ∪ (table.map proj₁).toFinset) ∪ (table.map Prod.snd).toFinset := by
    intro y hy
    rcases hbad y (Finset.mem_filter.mp hy).2 with
      rfl | rfl | ⟨⟨⟨u, b⟩, w⟩, hp, ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (List.mem_toFinset.mpr (List.mem_map.mpr ⟨((u, b), w), hp, by simp [proj₁, h1]⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (List.mem_toFinset.mpr (List.mem_map.mpr ⟨((u, b), w), hp, by simp [proj₁, h1]⟩)))
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem hp))
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le ({iv₁, iv₂} ∪ (table.map proj₁).toFinset)
    (table.map Prod.snd).toFinset
  have h3 := Finset.card_union_le ({iv₁, iv₂} : Finset H) (table.map proj₁).toFinset
  have h4 := Finset.card_le_two (a := iv₁) (b := iv₂)
  have h5 : (table.map proj₁).toFinset.card ≤ table.length :=
    (List.toFinset_card_le _).trans (by simp)
  have h6 : (table.map Prod.snd).toFinset.card ≤ table.length :=
    (List.toFinset_card_le _).trans (by simp)
  exact_mod_cast (show _ ≤ 2 * table.length + 2 by omega)

/-- Two-phase coupled state for Enveloped Merkle-Damgard indifferentiability. -/
structure EMDCoupledState (M H B : Type) where
  /-- Lazy cache for the ideal random oracle `F`. -/
  cacheF : List (M × H)
  /-- Messages queried by `D` to `H`, completed in Phase 2. -/
  hQueries : List M
  /-- Recorded compression input-output pairs `((h, b), h')`. -/
  table : List ((H × B) × H)
  /-- Partial inner-chain path map rooted at `iv1`. -/
  tree : H → Option (List B)
  /-- Collision bad-event flag. -/
  bad : Bool

/-- Initial coupled state with `iv1` mapped to `[]`. -/
@[expose] def emdCoupledInit {M H B : Type} [DecidableEq H] (iv₁ : H) :
    EMDCoupledState M H B :=
  ⟨[], [], [], fun h => if h = iv₁ then some [] else none, false⟩

/-- Update `tree` upon recording a fresh inner transition from `p` to `y`. -/
@[expose] def emdUpdateTree {H B : Type} [DecidableEq H]
    (tree : H → Option (List B)) (p : H × B) (y : H) : H → Option (List B) :=
  match tree p.1 with
  | some pref =>
    match tree y with
    | some _ => tree
    | none => Function.update tree y (some (pref ++ [p.2]))
  | none => tree

/-- Coupled state update after an uncached `H(m)` query returning `z`. -/
@[expose] def emdStepHMiss {M H B : Type} (st : EMDCoupledState M H B) (m : M) (z : H) :
    EMDCoupledState M H B :=
  { st with cacheF := (m, z) :: st.cacheF, hQueries := m :: st.hQueries }

/-- Coupled state update on a fresh leaf outer query `p` decoding to uncached `m`. -/
@[expose] def emdStepLeafMiss {M H B : Type} (st : EMDCoupledState M H B)
    (p : H × B) (m : M) (y : H) : EMDCoupledState M H B :=
  { st with cacheF := (m, y) :: st.cacheF, table := (p, y) :: st.table }

/-- Coupled state update on a fresh inner tree-extending query `p` returning `y`. -/
@[expose] def emdStepInner {M H B T : Type} [DecidableEq H] (iv₁ iv₂ : H) (env : B ≃ H × T)
    (st : EMDCoupledState M H B) (p : H × B) (y : H) : EMDCoupledState M H B :=
  { st with
    table := (p, y) :: st.table
    tree := emdUpdateTree st.tree p y
    bad := st.bad || emdTouchedBool iv₁ iv₂ env st.table y }

/-! ### Coupled execution and ideal-world marginal -/

/-- Phase 1 coupled handler for Enveloped Merkle-Damgard indifferentiability. -/
@[expose] noncomputable def emdPhase1Handler {M H B T : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv₁ iv₂ : H) (env : B ≃ H × T) (encInv : List B × T → Option M) :
    (q : ℕ ⊕ (M ⊕ (H × B))) →
      StateT (EMDCoupledState M H B) PMF (probOracleSpec (IndiffSpec M H (H × B) H) q)
  | .inl n => StateT.lift (ProbComp.unifOracle n)
  | .inr (.inl m) => fun st =>
      match st.cacheF.lookup m with
      | some z => PMF.pure (z, { st with hQueries := m :: st.hQueries })
      | none => (PMF.uniformOfFintype H).map fun z => (z, emdStepHMiss st m z)
  | .inr (.inr p) => fun st =>
      match st.table.lookup p with
      | some y => PMF.pure (y, st)
      | none =>
        if p.1 = iv₂ then
          let ht := env p.2
          match st.tree ht.1 with
          | some pref =>
            match encInv (pref, ht.2) with
            | some m =>
              match st.cacheF.lookup m with
              | some y => PMF.pure (y, { st with table := (p, y) :: st.table })
              | none => (PMF.uniformOfFintype H).map fun y => (y, emdStepLeafMiss st p m y)
            | none => (PMF.uniformOfFintype H).map fun y =>
                (y, { st with table := (p, y) :: st.table })
          | none => (PMF.uniformOfFintype H).map fun y =>
              (y, { st with table := (p, y) :: st.table })
        else
          match st.tree p.1 with
          | some _ => (PMF.uniformOfFintype H).map fun y => (y, emdStepInner iv₁ iv₂ env st p y)
          | none => (PMF.uniformOfFintype H).map fun y =>
              (y, { st with table := (p, y) :: st.table })

/-- Phase 2 completion of an inner block list from chaining value `h`. -/
@[expose] noncomputable def emdPhase2Blocks {M H B T : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv₁ iv₂ : H) (env : B ≃ H × T) (encInv : List B × T → Option M) :
    H → List B → StateT (EMDCoupledState M H B) PMF H
  | h, [] => pure h
  | h, b :: bs => do
    let h' ← emdPhase1Handler iv₁ iv₂ env encInv (.inr (.inr (h, b)))
    emdPhase2Blocks iv₁ iv₂ env encInv h' bs

/-- Phase 2 completion of a single message `m` (inner chain from `iv1` then outer step at `iv2`). -/
@[expose] noncomputable def emdPhase2Msg {M H B T : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv₁ iv₂ : H) (env : B ≃ H × T) (enc : M → List B × T) (encInv : List B × T → Option M)
    (m : M) : StateT (EMDCoupledState M H B) PMF Unit := do
  let h ← emdPhase2Blocks iv₁ iv₂ env encInv iv₁ (enc m).1
  let _ ← emdPhase1Handler iv₁ iv₂ env encInv (.inr (.inr (iv₂, env.symm (h, (enc m).2))))
  pure ()

/-- Phase 2 completion of all recorded `H`-queries `ms`. -/
@[expose] noncomputable def emdPhase2All {M H B T : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv₁ iv₂ : H) (env : B ≃ H × T) (enc : M → List B × T) (encInv : List B × T → Option M) :
    List M → StateT (EMDCoupledState M H B) PMF Unit
  | [] => pure ()
  | m :: ms => do
    emdPhase2Msg iv₁ iv₂ env enc encInv m
    emdPhase2All iv₁ iv₂ env enc encInv ms

/-- Two-phase coupled execution starting from state `st`. -/
@[expose] noncomputable def emdCoupledFrom {M H B T : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv₁ iv₂ : H) (env : B ≃ H × T) (enc : M → List B × T) (encInv : List B × T → Option M)
    (D : IndiffDistinguisher M H (H × B) H) (st : EMDCoupledState M H B) :
    PMF (Bool × EMDCoupledState M H B) :=
  ((interpret (emdPhase1Handler iv₁ iv₂ env encInv) D).run st).bind fun (out, st₁) =>
    ((emdPhase2All iv₁ iv₂ env enc encInv st₁.hQueries).run st₁).map fun (_, st₂) => (out, st₂)

/-- Full two-phase coupled execution from `emdCoupledInit iv1`. -/
@[expose] noncomputable def emdCoupledRun {M H B T : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv₁ iv₂ : H) (env : B ≃ H × T) (enc : M → List B × T) (encInv : List B × T → Option M)
    (D : IndiffDistinguisher M H (H × B) H) : PMF (Bool × EMDCoupledState M H B) :=
  emdCoupledFrom iv₁ iv₂ env enc encInv D (emdCoupledInit iv₁)

section EMDHelpers

variable {M H B T : Type} [DecidableEq M] [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]

theorem emdPhase1_P_support_cases
    {iv₁ iv₂ : H} {env : B ≃ H × T} {encInv : List B × T → Option M} {p : H × B}
    {st : EMDCoupledState M H B} {a : H} {st' : EMDCoupledState M H B}
    (hmem : (a, st') ∈ (emdPhase1Handler iv₁ iv₂ env encInv (.inr (.inr p)) st).support) :
    (st.table.lookup p = some a ∧ st' = st) ∨
    (st.table.lookup p = none ∧ p.1 ≠ iv₂ ∧ (st.tree p.1).isSome ∧
      st' = emdStepInner iv₁ iv₂ env st p a) ∨
    (st.table.lookup p = none ∧ ∃ pref m, p.1 = iv₂ ∧ st.tree (env p.2).1 = some pref ∧
      encInv (pref, (env p.2).2) = some m ∧ st.cacheF.lookup m = some a ∧
      st' = { st with table := (p, a) :: st.table }) ∨
    (st.table.lookup p = none ∧ ∃ pref m, p.1 = iv₂ ∧ st.tree (env p.2).1 = some pref ∧
      encInv (pref, (env p.2).2) = some m ∧ st.cacheF.lookup m = none ∧
      st' = emdStepLeafMiss st p m a) ∨
    (st.table.lookup p = none ∧
      (p.1 = iv₂ → ∀ pref, st.tree (env p.2).1 = some pref → encInv (pref, (env p.2).2) = none) ∧
      (p.1 ≠ iv₂ → st.tree p.1 = none) ∧
      st' = { st with table := (p, a) :: st.table }) := by
  unfold emdPhase1Handler at hmem
  cases h1 : st.table.lookup p with
  | some y =>
    simp only [h1] at hmem
    supp_cases hmem
    exact Or.inl ⟨rfl, rfl⟩
  | none =>
    simp only [h1] at hmem
    by_cases h2 : p.1 = iv₂
    · simp only [h2, ↓reduceIte] at hmem
      cases h3 : st.tree (env p.2).1 with
      | none =>
        simp only [h3] at hmem
        supp_cases hmem
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, fun _ _ h => by simp at h,
          fun hn => absurd h2 hn, rfl⟩)))
      | some pref =>
        simp only [h3] at hmem
        cases h4 : encInv (pref, (env p.2).2) with
        | none =>
          simp only [h4] at hmem
          supp_cases hmem
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,
            fun _ p' hp' => by cases hp'; exact h4, fun hn => absurd h2 hn, rfl⟩)))
        | some m =>
          simp only [h4] at hmem
          cases h5 : st.cacheF.lookup m with
          | some y =>
            simp only [h5] at hmem
            supp_cases hmem
            exact Or.inr (Or.inr (Or.inl ⟨rfl, pref, m, h2, rfl, h4, h5, rfl⟩))
          | none =>
            simp only [h5] at hmem
            supp_cases hmem
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, pref, m, h2, rfl, h4, h5, rfl⟩)))
    · simp only [h2, ↓reduceIte] at hmem
      cases h3 : st.tree p.1 with
      | some pref =>
        simp only [h3] at hmem
        supp_cases hmem
        exact Or.inr (Or.inl ⟨rfl, h2, by simp, rfl⟩)
      | none =>
        simp only [h3] at hmem
        supp_cases hmem
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, fun he => absurd he h2, fun _ => rfl, rfl⟩)))

private theorem emdPhase1_map_state_P (iv₁ iv₂ : H) (env : B ≃ H × T)
    (encInv : List B × T → Option M) (p : H × B) (st : EMDCoupledState M H B) :
    (emdPhase1Handler iv₁ iv₂ env encInv (.inr (.inr p)) st).map
        (fun x => (x.1, (RandomOracle.ofList x.2.cacheF,
          EMDSimState.mk x.2.table x.2.tree))) =
      ((interpret (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
        (RandomOracle.answer (fun _ => PMF.uniformOfFintype H)))
        ((simEMD iv₁ iv₂ env encInv).sim p ⟨st.table, st.tree⟩)).run
          (RandomOracle.ofList st.cacheF)).map fun ((r, s'), f') => (r, (f', s')) := by
  unfold emdPhase1Handler simEMD
  dsimp only
  cases ht : st.table.lookup p with
  | some y => simp only [interp_norm, rhl_inline]
  | none =>
    by_cases h2 : p.1 = iv₂
    · simp only [h2, ↓reduceIte]
      cases htr : st.tree (env p.2).1 with
      | none =>
        simp only [interp_norm, ProbComp.eval_uniform, PMF.map, rhl_inline]
      | some pref =>
        cases hinv : encInv (pref, (env p.2).2) with
        | none =>
          simp only [hinv, interp_norm, ProbComp.eval_uniform, PMF.map, rhl_inline]
        | some m =>
          simp only [hinv, interp_norm, rhl_inline]
          cases hc : st.cacheF.lookup m with
          | some y =>
            simp only [StateT.run, RandomOracle.answer_of_some _ (RandomOracle.ofList st.cacheF) m y
              hc, rhl_inline]
          | none =>
            simp only [StateT.run, RandomOracle.answer_of_none _ (RandomOracle.ofList st.cacheF) m
              hc, emdStepLeafMiss, RandomOracle.ofList_cons, PMF.map, rhl_inline]
    · simp only [h2, ↓reduceIte]
      cases htr : st.tree p.1 with
      | none => simp only [interp_norm, ProbComp.eval_uniform, PMF.map, rhl_inline]
      | some pref =>
        simp only [emdStepInner, emdUpdateTree, htr, interp_norm, ProbComp.eval_uniform, PMF.map,
          rhl_inline]
        refine congrArg (PMF.bind _) (funext fun x => ?_)
        cases st.tree x <;> dsimp only

/-- The first projection of `emdCoupledRun` matches the ideal indifferentiability game. -/
theorem emdCoupledRun_map_fst (iv₁ iv₂ : H) (env : B ≃ H × T)
    (enc : M → List B × T) (encInv : List B × T → Option M)
    (D : IndiffDistinguisher M H (H × B) H) :
    (emdCoupledRun iv₁ iv₂ env enc encInv D).map Prod.fst =
      indiffIdealGame (indiffLazyUniformRO M H) (simEMD iv₁ iv₂ env encInv) D := by
  unfold emdCoupledRun emdCoupledFrom indiffIdealGame
  rw [indiffCoupledFrom_map_fst _ fun st₁ =>
    (emdPhase2All iv₁ iv₂ env enc encInv st₁.hQueries).run st₁]
  have hmap := run_interpret_map_state
    (emdPhase1Handler iv₁ iv₂ env encInv)
    (indiffIdealHandler (indiffLazyUniformRO M H) (simEMD iv₁ iv₂ env encInv))
    (fun st : EMDCoupledState M H B =>
      (RandomOracle.ofList st.cacheF, EMDSimState.mk st.table st.tree))
    (fun q st => by
      rcases q with n | (m | p)
      · simp only [emdPhase1Handler, indiffIdealHandler, sumHandler, StateT.lift, PMF.map,
          rhl_inline]
      · unfold emdPhase1Handler indiffIdealHandler
        dsimp only [sumHandler, indiffLazyUniformRO]
        cases hc : st.cacheF.lookup m with
        | some z =>
          simp only [RandomOracle.answer_of_some _ (RandomOracle.ofList st.cacheF) m z hc,
            rhl_inline]
        | none =>
          simp only [RandomOracle.answer_of_none _ (RandomOracle.ofList st.cacheF) m hc,
            emdStepHMiss, RandomOracle.ofList_cons, PMF.map, rhl_inline]
      · exact emdPhase1_map_state_P iv₁ iv₂ env encInv p st)
    D (emdCoupledInit iv₁)
  simpa only [indiffLazyUniformRO, rhl_inline, emdCoupledInit, simEMD,
    RandomOracle.ofList_nil] using congrArg (PMF.map Prod.fst) hmap

/-! ### Quadratic bad-event bound `Q * (Q + 1) / |H|` -/

private theorem emdFoldl_bad_le {α β σ : Type}
    (step : β → α → StateT σ PMF β) (bad : σ → Prop)
    (cost : α → ℕ) (size : σ → ℕ) (δ : ℝ≥0∞)
    (hstep : ∀ acc a s, ¬bad s →
      (step acc a s).toOuterMeasure {x | bad x.2} ≤
        (cost a * (2 * size s + cost a + 1) : ℕ) * δ)
    (hgrow : ∀ acc a s, ¬bad s → ∀ x ∈ (step acc a s).support, ¬bad x.2 →
      size x.2 ≤ size s + cost a)
    (xs : List α) (acc : β) (s : σ) (hs : ¬bad s) :
    ((xs.foldlM step acc).run s).toOuterMeasure {x | bad x.2} ≤
      ((xs.map cost).sum * (2 * size s + (xs.map cost).sum + 1) : ℕ) * δ := by
  induction xs generalizing acc s with
  | nil =>
    simp only [List.foldlM_nil, StateT.run_pure, PMF.monad_pure_eq_pure,
      PMF.toOuterMeasure_pure_apply, ite_eq_right (show (acc, s) ∉ {x : β × σ | bad x.2} from hs)]
    exact zero_le
  | cons a xs ih =>
    simp only [List.foldlM_cons, StateT.run_bind, PMF.monad_bind_eq_bind,
      List.map_cons, List.sum_cons]
    set S : ℕ := (xs.map cost).sum
    set M' : ℕ := S * (2 * (size s + cost a) + S + 1)
    have halg : cost a * (2 * size s + cost a + 1) + M' =
        (cost a + S) * (2 * size s + (cost a + S) + 1) := by dsimp only [M']; ring
    calc
      ((step acc a s).bind fun y => (xs.foldlM step y.1).run y.2).toOuterMeasure {x | bad x.2}
          ≤ (step acc a s).toOuterMeasure {x | bad x.2} + (M' : ℝ≥0∞) * δ :=
            PMF.toOuterMeasure_bind_le_add _ _ _ _ _ fun y hmem hy =>
              (ih y.1 y.2 hy).trans (by simp only [M']; gcongr; exact hgrow acc a s hs y hmem hy)
      _ ≤ (cost a * (2 * size s + cost a + 1) : ℕ) * δ + (M' : ℝ≥0∞) * δ :=
            add_le_add (hstep acc a s hs) le_rfl
      _ = ((cost a + S) * (2 * size s + (cost a + S) + 1) : ℕ) * δ := by
            rw [← add_mul, ← Nat.cast_add, halg]

omit [DecidableEq M] [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B] in
/-- Generic two-phase quadratic bad-event bound with `(2 * tableLen + 2) * delta` per `P`-call. -/
theorem Internal.emdCoupled_bad_le {σ : Type}
    (hCost : M → ℕ)
    (handler : (q : ℕ ⊕ (M ⊕ (H × B))) →
      StateT σ PMF (probOracleSpec (IndiffSpec M H (H × B) H) q))
    (phase2 : List M → StateT σ PMF Unit)
    (bad : σ → Bool) (tableLen : σ → ℕ) (hQueries : σ → List M) (δ : ℝ≥0∞)
    (hunif : ∀ n, handler (.inl n) = StateT.lift (ProbComp.unifOracle n))
    (hH_bad : ∀ m st, bad st = false →
      (handler (.inr (.inl m)) st).toOuterMeasure {x | bad x.2 = true} = 0)
    (hH_grow : ∀ m st, bad st = false → ∀ y ∈ (handler (.inr (.inl m)) st).support,
      tableLen y.2 ≤ tableLen st ∧ hQueries y.2 = m :: hQueries st)
    (hP_bad : ∀ p st, bad st = false →
      (handler (.inr (.inr p)) st).toOuterMeasure {x | bad x.2 = true} ≤
        (2 * tableLen st + 2 : ℕ) * δ)
    (hP_grow : ∀ p st, bad st = false → ∀ y ∈ (handler (.inr (.inr p)) st).support,
      tableLen y.2 ≤ tableLen st + 1 ∧ hQueries y.2 = hQueries st)
    (hP2_bad : ∀ ms st, bad st = false →
      ((phase2 ms).run st).toOuterMeasure {x | bad x.2 = true} ≤
        ((ms.map hCost).sum * (2 * tableLen st + (ms.map hCost).sum + 1) : ℕ) * δ)
    {D : IndiffDistinguisher M H (H × B) H} {Q : ℕ}
    (hQ : D.CostBounded (fun | .inl m => hCost m | .inr _ => 1) Q)
    (st : σ) (hs : bad st = false) :
    (((interpret handler D).run st).bind fun (out, st₁) =>
        ((phase2 (hQueries st₁)).run st₁).map fun (_, st₂) => (out, st₂)).toOuterMeasure
        {x | bad x.2 = true} ≤
      ((Q + ((hQueries st).map hCost).sum) *
        (2 * tableLen st + Q + ((hQueries st).map hCost).sum + 1) : ℕ) * δ := by
  induction hQ generalizing st with
  | pure a Q =>
    simp only [run_interpret_pure, pmf_norm, PMF.toOuterMeasure_map_apply]
    exact (hP2_bad (hQueries st) st hs).trans (by gcongr <;> omega)
  | liftBind q cont a _ ih =>
    simp only [run_interpret_bind, run_interpret_query, pmf_norm]
    set L : ℕ := ((hQueries st).map hCost).sum
    rcases q with n | (m | p)
    · simp only [hunif, StateT.lift, Sum.elim_inl, Nat.add_zero, pmf_norm]
      refine (PMF.toOuterMeasure_bind_le_add (ProbComp.unifOracle n) _ ∅ _ _
        fun i _ _ => ih i st hs).trans_eq (by simp [L])
    · refine (PMF.toOuterMeasure_bind_le_add _ _ {x | bad x.2 = true} _ _
        fun y hmem hy => ?_).trans_eq (by rw [hH_bad m st hs, zero_add])
      obtain ⟨ht, hq⟩ := hH_grow m st hs y hmem
      refine (ih y.1 y.2 (Bool.eq_false_iff.mpr hy)).trans ?_
      rw [hq, List.map_cons, List.sum_cons]
      have halg : (a + (hCost m + L)) * (2 * tableLen st + a + (hCost m + L) + 1) =
          (a + hCost m + L) * (2 * tableLen st + (a + hCost m) + L + 1) := by ring
      calc
        _ ≤ ((a + (hCost m + L)) * (2 * tableLen st + a + (hCost m + L) + 1) : ℕ) * δ := by gcongr
        _ = _ := by rw [halg]; rfl
    · set M' : ℕ := (a + L) * (2 * (tableLen st + 1) + a + L + 1)
      have halg : (2 * tableLen st + 2) + M' =
          (a + 1 + L) * (2 * tableLen st + (a + 1) + L + 1) := by dsimp [M']; ring
      refine (PMF.toOuterMeasure_bind_le_add _ _ {x | bad x.2 = true} _
        ((M' : ℝ≥0∞) * δ) fun y hmem hy => ?_).trans
          ((add_le_add (hP_bad p st hs) le_rfl).trans
            (by rw [← add_mul, ← Nat.cast_add, halg]; rfl))
      obtain ⟨ht, hq⟩ := hP_grow p st hs y hmem
      refine (ih y.1 y.2 (Bool.eq_false_iff.mpr hy)).trans ?_
      rw [hq]; simp only [M']; gcongr

private theorem emdPhase1_P_bad (iv₁ iv₂ : H) (env : B ≃ H × T) (encInv : List B × T → Option M)
    (p : H × B) (st : EMDCoupledState M H B) (hs : st.bad = false) :
    (emdPhase1Handler iv₁ iv₂ env encInv (.inr (.inr p)) st).toOuterMeasure
        {x | x.2.bad = true} ≤
      (2 * st.table.length + 2 : ℕ) * (Fintype.card H : ℝ≥0∞)⁻¹ := by
  have hzero (F : H → EMDCoupledState M H B) (hF : ∀ y, (F y).bad = false) :
      ((PMF.uniformOfFintype H).map fun y => (y, F y)).toOuterMeasure {x | x.2.bad = true} ≤
        (2 * st.table.length + 2 : ℕ) * (Fintype.card H : ℝ≥0∞)⁻¹ := by
    rw [PMF.toOuterMeasure_map_apply]
    have hpre : (fun y : H => (y, F y)) ⁻¹' {x | x.2.bad = true} = ∅ := by
      ext y; simp [hF y]
    simp [hpre]
  have hinner := toOuterMeasure_uniformOfFintype_emdTouched_le iv₁ iv₂ env st.table
    id (emdStepInner iv₁ iv₂ env st p) (fun s : EMDCoupledState M H B => s.bad = true)
    fun y hy => (emdTouchedBool_eq_true_iff iv₁ iv₂ env st.table y).mp (by
      simpa [emdStepInner, hs] using hy)
  dsimp only [emdPhase1Handler]
  split
  · simp [hs, PMF.toOuterMeasure_pure_apply]
  · split_ifs
    · split
      · split
        · split
          · simp [hs, PMF.toOuterMeasure_pure_apply]
          · exact hzero _ fun y => by simp [emdStepLeafMiss, hs]
        · exact hzero _ fun _ => hs
      · exact hzero _ fun _ => hs
    · split
      · exact hinner
      · exact hzero _ fun _ => hs

private theorem emdPhase1_P_grow (iv₁ iv₂ : H) (env : B ≃ H × T) (encInv : List B × T → Option M)
    (p : H × B) (st : EMDCoupledState M H B) {x : H × EMDCoupledState M H B}
    (hx : x ∈ (emdPhase1Handler iv₁ iv₂ env encInv (.inr (.inr p)) st).support) :
    x.2.table.length ≤ st.table.length + 1 ∧ x.2.hQueries = st.hQueries := by
  rcases x with ⟨a, st'⟩
  rcases emdPhase1_P_support_cases hx with
    ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
    simp [emdStepInner, emdStepLeafMiss]

theorem emdPhase1_step_mono (iv₁ iv₂ : H) (env : B ≃ H × T) (encInv : List B × T → Option M)
    (q : ℕ ⊕ (M ⊕ (H × B))) (st : EMDCoupledState M H B)
    (a : probOracleSpec (IndiffSpec M H (H × B) H) q) (st' : EMDCoupledState M H B)
    (hp : (a, st') ∈ (emdPhase1Handler iv₁ iv₂ env encInv q st).support) :
    (st.bad = true → st'.bad = true) ∧
      (∀ e ∈ st.table, e ∈ st'.table) ∧ (∀ e ∈ st.cacheF, e ∈ st'.cacheF) := by
  rcases q with n | (m | p)
  · supp_cases hp [emdPhase1Handler, StateT.lift]; exact ⟨id, fun _ h => h, fun _ h => h⟩
  · unfold emdPhase1Handler at hp
    cases hc : st.cacheF.lookup m <;> simp only [hc] at hp
    · supp_cases hp; exact ⟨id, fun _ h => h, fun _ h => List.mem_cons_of_mem _ h⟩
    · supp_cases hp; exact ⟨id, fun _ h => h, fun _ h => h⟩
  · rcases emdPhase1_P_support_cases hp with
      ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
    · exact ⟨id, fun _ h => h, fun _ h => h⟩
    · exact ⟨fun h => by simp [emdStepInner, h], fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩
    · exact ⟨id, fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩
    · exact ⟨id, fun _ h => List.mem_cons_of_mem _ h, fun _ h => List.mem_cons_of_mem _ h⟩
    · exact ⟨id, fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩

theorem emdPhase1_P_mem_table (iv₁ iv₂ : H) (env : B ≃ H × T) (encInv : List B × T → Option M)
    (p : H × B) (st : EMDCoupledState M H B) {x : H × EMDCoupledState M H B}
    (hx : x ∈ (emdPhase1Handler iv₁ iv₂ env encInv (.inr (.inr p)) st).support) :
    (p, x.1) ∈ x.2.table := by
  rcases x with ⟨a, st'⟩
  rcases emdPhase1_P_support_cases hx with
    ⟨hlu, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
  · exact List.mem_of_lookup_eq_some hlu
  · exact List.mem_cons_self
  · exact List.mem_cons_self
  · exact List.mem_cons_self
  · exact List.mem_cons_self

theorem emdPhase2Blocks_grow (iv₁ iv₂ : H) (env : B ≃ H × T) (encInv : List B × T → Option M)
    (h : H) (bs : List B) (st : EMDCoupledState M H B) (x : H × EMDCoupledState M H B)
    (hx : x ∈ ((emdPhase2Blocks iv₁ iv₂ env encInv h bs).run st).support) :
    x.2.table.length ≤ st.table.length + bs.length ∧
      (st.bad = true → x.2.bad = true) ∧
      (∀ e ∈ st.table, e ∈ x.2.table) ∧
      (∀ e ∈ st.cacheF, e ∈ x.2.cacheF) ∧ x.2.hQueries = st.hQueries := by
  induction bs generalizing h st with
  | nil =>
    supp_cases hx [emdPhase2Blocks, StateT.run_pure]
    exact ⟨by simp, id, fun _ h => h, fun _ h => h, rfl⟩
  | cons b bs ih =>
    supp_cases hx [emdPhase2Blocks, StateT.run_bind] with ⟨y, hy, hrest⟩
    obtain ⟨hl1, hq1⟩ := emdPhase1_P_grow iv₁ iv₂ env encInv (h, b) st hy
    obtain ⟨hb1, ht1, hc1⟩ :=
      emdPhase1_step_mono iv₁ iv₂ env encInv (.inr (.inr (h, b))) st y.1 y.2 hy
    obtain ⟨hl2, hb2, ht2, hc2, hq2⟩ := ih y.1 y.2 hrest
    exact ⟨by simp only [List.length_cons]; omega, fun hb => hb2 (hb1 hb),
      fun e he => ht2 e (ht1 e he), fun e he => hc2 e (hc1 e he), hq2.trans hq1⟩

theorem emdPhase2Msg_grow (iv₁ iv₂ : H) (env : B ≃ H × T) (enc : M → List B × T)
    (encInv : List B × T → Option M) (m : M) (st : EMDCoupledState M H B)
    (x : Unit × EMDCoupledState M H B)
    (hx : x ∈ ((emdPhase2Msg iv₁ iv₂ env enc encInv m).run st).support) :
    x.2.table.length ≤ st.table.length + ((enc m).1.length + 1) ∧
      (st.bad = true → x.2.bad = true) ∧
      (∀ e ∈ st.table, e ∈ x.2.table) ∧
      (∀ e ∈ st.cacheF, e ∈ x.2.cacheF) ∧ x.2.hQueries = st.hQueries := by
  supp_cases hx [emdPhase2Msg, StateT.run_bind, StateT.run_pure] with ⟨y, hy1, hz, hz2, hre⟩
  subst hre
  obtain ⟨hl1, hb1, ht1, hc1, hq1⟩ := emdPhase2Blocks_grow iv₁ iv₂ env encInv iv₁ (enc m).1 st y hy1
  obtain ⟨hl2, hq2⟩ :=
    emdPhase1_P_grow iv₁ iv₂ env encInv (iv₂, env.symm (y.1, (enc m).2)) y.2 hz2
  obtain ⟨hb2, ht2, hc2⟩ := emdPhase1_step_mono iv₁ iv₂ env encInv
    (.inr (.inr (iv₂, env.symm (y.1, (enc m).2)))) y.2 hz.1 hz.2 hz2
  exact ⟨by dsimp only; omega, fun hb => hb2 (hb1 hb), fun e he => ht2 e (ht1 e he),
    fun e he => hc2 e (hc1 e he), hq2.trans hq1⟩

theorem emdPhase2All_mono (iv₁ iv₂ : H) (env : B ≃ H × T) (enc : M → List B × T)
    (encInv : List B × T → Option M) (ms : List M) (st : EMDCoupledState M H B)
    (x : Unit × EMDCoupledState M H B)
    (hx : x ∈ ((emdPhase2All iv₁ iv₂ env enc encInv ms).run st).support) :
    (st.bad = true → x.2.bad = true) ∧
      (∀ e ∈ st.table, e ∈ x.2.table) ∧
      (∀ e ∈ st.cacheF, e ∈ x.2.cacheF) ∧ x.2.hQueries = st.hQueries := by
  induction ms generalizing st with
  | nil =>
    supp_cases hx [emdPhase2All, StateT.run_pure]
    exact ⟨id, fun _ h => h, fun _ h => h, rfl⟩
  | cons m ms ih =>
    supp_cases hx [emdPhase2All, StateT.run_bind] with ⟨y, hy1, hy2⟩
    obtain ⟨_, hb1, ht1, hc1, hq1⟩ := emdPhase2Msg_grow iv₁ iv₂ env enc encInv m st y hy1
    obtain ⟨hb2, ht2, hc2, hq2⟩ := ih y.2 hy2
    exact ⟨fun h => hb2 (hb1 h), fun e he => ht2 e (ht1 e he),
      fun e he => hc2 e (hc1 e he), hq2.trans hq1⟩

/-- Quadratic bad-event bound for Phase 2 inner block completion. -/
theorem Internal.emdPhase2Blocks_bad_le (iv₁ iv₂ : H) (env : B ≃ H × T)
    (encInv : List B × T → Option M) (h : H) (bs : List B) (st : EMDCoupledState M H B)
    (hs : st.bad = false) :
    ((emdPhase2Blocks iv₁ iv₂ env encInv h bs).run st).toOuterMeasure {x | x.2.bad = true} ≤
      (bs.length * (2 * st.table.length + bs.length + 1) : ℕ) * (Fintype.card H : ℝ≥0∞)⁻¹ := by
  have heq : emdPhase2Blocks iv₁ iv₂ env encInv h bs =
      bs.foldlM (fun acc b => emdPhase1Handler iv₁ iv₂ env encInv (.inr (.inr (acc, b)))) h := by
    induction bs generalizing h with
    | nil => rfl
    | cons b bs ih =>
      simp only [emdPhase2Blocks, List.foldlM_cons]
      exact congrArg (Bind.bind _) (funext ih)
  rw [heq]
  simpa only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] using
    emdFoldl_bad_le
      (step := fun acc b => emdPhase1Handler iv₁ iv₂ env encInv (.inr (.inr (acc, b))))
      (bad := fun s => s.bad = true) (fun _ => 1) (fun s => s.table.length)
      (Fintype.card H : ℝ≥0∞)⁻¹
      (fun acc b t htb => by
        simpa only [one_mul, Nat.add_assoc] using
          emdPhase1_P_bad iv₁ iv₂ env encInv (acc, b) t (Bool.eq_false_iff.mpr htb))
      (fun acc b t _ x hx _ => (emdPhase1_P_grow iv₁ iv₂ env encInv (acc, b) t hx).1)
      bs h st (by simp [hs])

/-- Quadratic bad-event bound for Phase 2 completion of all recorded `H`-queries. -/
theorem Internal.emdPhase2All_bad_le (iv₁ iv₂ : H) (env : B ≃ H × T)
    (enc : M → List B × T) (encInv : List B × T → Option M) (ms : List M)
    (st : EMDCoupledState M H B) (hs : st.bad = false) :
    ((emdPhase2All iv₁ iv₂ env enc encInv ms).run st).toOuterMeasure {x | x.2.bad = true} ≤
      ((ms.map fun m => (enc m).1.length + 1).sum *
        (2 * st.table.length + (ms.map fun m => (enc m).1.length + 1).sum + 1) : ℕ) *
        (Fintype.card H : ℝ≥0∞)⁻¹ := by
  have heq (l : List M) (s : EMDCoupledState M H B) :
      (emdPhase2All iv₁ iv₂ env enc encInv l).run s =
        (l.foldlM (fun _ m => emdPhase2Msg iv₁ iv₂ env enc encInv m) ()).run s := by
    induction l generalizing s with
    | nil => rfl
    | cons m l ih => simp only [emdPhase2All, List.foldlM_cons, rhl_inline, ih]
  rw [heq]
  refine emdFoldl_bad_le (step := fun _ m => emdPhase2Msg iv₁ iv₂ env enc encInv m)
    (bad := fun s => s.bad = true) (fun m => (enc m).1.length + 1) (fun s => s.table.length)
    (Fintype.card H : ℝ≥0∞)⁻¹ (fun _ m s hsb => ?_)
    (fun _ m s _ x hx _ => (emdPhase2Msg_grow iv₁ iv₂ env enc encInv m s x hx).1)
    ms () st (by simp [hs])
  change (((emdPhase2Blocks iv₁ iv₂ env encInv iv₁ (enc m).1).run s).bind fun y =>
    (emdPhase1Handler iv₁ iv₂ env encInv (.inr (.inr (iv₂, env.symm (y.1, (enc m).2)))) y.2).map
      fun z => ((), z.2)).toOuterMeasure {x | x.2.bad = true} ≤ _
  have houter (y : H × EMDCoupledState M H B)
      (_ : y ∈ ((emdPhase2Blocks iv₁ iv₂ env encInv iv₁ (enc m).1).run s).support)
      (hy : y ∉ {x : H × EMDCoupledState M H B | x.2.bad = true}) :
      ((emdPhase1Handler iv₁ iv₂ env encInv (.inr (.inr (iv₂, env.symm (y.1, (enc m).2)))) y.2).map
        fun z => ((), z.2)).toOuterMeasure {x | x.2.bad = true} ≤ 0 := by
    have hyb : y.2.bad = false := Bool.eq_false_iff.mpr hy
    rw [PMF.toOuterMeasure_map_apply]
    refine le_of_eq ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr
      (Set.disjoint_left.mpr fun z hz hbad => ?_))
    rcases z with ⟨a, st'⟩
    have hbad' : st'.bad = true := hbad
    rcases emdPhase1_P_support_cases hz with
      ⟨_, rfl⟩ | ⟨_, hne, _, _⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
    · simp [hyb] at hbad'
    · exact absurd rfl hne
    · simp [hyb] at hbad'
    · simp [emdStepLeafMiss, hyb] at hbad'
    · simp [hyb] at hbad'
  refine (PMF.toOuterMeasure_bind_le_add _ _ {x | x.2.bad = true} _ 0 houter).trans ?_
  rw [add_zero]
  exact (Internal.emdPhase2Blocks_bad_le iv₁ iv₂ env encInv iv₁ (enc m).1 s
    (Bool.eq_false_iff.mpr hsb)).trans (by gcongr <;> omega)

/-- Explicit quadratic bad-event upper bound `Q * (Q + 1) / |H|` for `emdCoupledRun`. -/
theorem Internal.emdCoupledRun_bad_le (iv₁ iv₂ : H) (env : B ≃ H × T)
    (enc : M → List B × T) (encInv : List B × T → Option M)
    {D : IndiffDistinguisher M H (H × B) H} {Q : ℕ}
    (hQ : D.CostBounded (emdIndiffCost enc) Q) :
    (emdCoupledRun iv₁ iv₂ env enc encInv D).toOuterMeasure {x | x.2.bad = true} ≤
      ((Q * (Q + 1) : ℕ) : ℝ≥0∞) * (Fintype.card H : ℝ≥0∞)⁻¹ := by
  have h : (emdCoupledRun iv₁ iv₂ env enc encInv D).toOuterMeasure {x | x.2.bad = true} ≤
      ((Q + (((emdCoupledInit (M := M) (B := B) iv₁).hQueries).map
          fun m => (enc m).1.length + 1).sum) *
        (2 * (emdCoupledInit (M := M) (B := B) iv₁).table.length + Q +
          (((emdCoupledInit (M := M) (B := B) iv₁).hQueries).map
            fun m => (enc m).1.length + 1).sum + 1) : ℕ) * (Fintype.card H : ℝ≥0∞)⁻¹ := by
    unfold emdCoupledRun emdCoupledFrom
    refine Internal.emdCoupled_bad_le (fun m => (enc m).1.length + 1)
      (emdPhase1Handler iv₁ iv₂ env encInv)
      (emdPhase2All iv₁ iv₂ env enc encInv) (fun s => s.bad) (fun s => s.table.length)
      (fun s => s.hQueries) (Fintype.card H : ℝ≥0∞)⁻¹ (fun _ => rfl) ?_ ?_
      (fun p st hs => emdPhase1_P_bad iv₁ iv₂ env encInv p st hs)
      (fun p st _ _ hy => emdPhase1_P_grow iv₁ iv₂ env encInv p st hy)
      (fun ms st hs => Internal.emdPhase2All_bad_le iv₁ iv₂ env enc encInv ms st hs)
      (D := D) (Q := Q) ?_
      (emdCoupledInit iv₁) rfl
    · intro m st hs
      dsimp only [emdPhase1Handler]
      cases st.cacheF.lookup m with
      | some _ => simp [hs, PMF.toOuterMeasure_pure_apply]
      | none =>
        rw [PMF.toOuterMeasure_map_apply]
        have hpre : (fun z : H => (z, emdStepHMiss st m z)) ⁻¹' {x | x.2.bad = true} = ∅ := by
          ext z; simp [emdStepHMiss, hs]
        simp [hpre]
    · intro m st _ y hy
      unfold emdPhase1Handler at hy
      cases hc : st.cacheF.lookup m <;> simp only [hc] at hy <;>
        (supp_cases hy; exact ⟨le_rfl, rfl⟩)
    · convert hQ using 1; funext q; cases q <;> rfl
  simpa [emdCoupledInit] using h

end EMDHelpers

/-! ### Structural invariants for Enveloped Merkle-Damgard -/

/-- Structural invariant maintained on good executions (`bad = false`). -/
structure EMDGoodInv {M H B T : Type} [DecidableEq M] [DecidableEq H] [DecidableEq B]
    (iv₁ iv₂ : H) (env : B ≃ H × T) (enc : M → List B × T)
    (st : EMDCoupledState M H B) : Prop where
  /-- Recorded compression table has no duplicate inputs. -/
  table_nodup : st.table.Pairwise (fun a b => a.1 ≠ b.1)
  /-- Lazy `F`-cache has no duplicate message keys. -/
  cacheF_nodup : st.cacheF.Pairwise (fun a b => a.1 ≠ b.1)
  /-- Initial inner chaining value `iv1` maps to `[]`. -/
  tree_iv1 : st.tree iv₁ = some []
  /-- Outer chaining value `iv2` never enters the inner tree. -/
  tree_iv2 : st.tree iv₂ = none
  /-- Every chaining value in `tree` is `iv1` or a table output. -/
  tree_dom : ∀ v, (st.tree v).isSome → v = iv₁ ∨ ∃ p ∈ st.table, p.2 = v
  /-- Every `tree` entry walks from `iv1` in `table`. -/
  tree_walk : ∀ v blks, st.tree v = some blks → emdInnerWalk st.table iv₁ blks = some v
  /-- Every table transition from a `tree` node extends `tree`. -/
  tree_step : ∀ v blks b y, st.tree v = some blks → st.table.lookup (v, b) = some y →
    st.tree y = some (blks ++ [b])
  /-- Every completed EMD walk matches `cacheF`. -/
  completed_eq_cache : ∀ m v, emdWalk st.table iv₁ iv₂ env (enc m) = some v →
    st.cacheF.lookup m = some v
  /-- Every cached message not yet completed in `table` lies in `hQueries`. -/
  pending_in_hQueries : ∀ m, (st.cacheF.lookup m).isSome →
    (emdWalk st.table iv₁ iv₂ env (enc m)).isNone → m ∈ st.hQueries
  /-- Every message in `hQueries` is cached in `cacheF`. -/
  hQueries_in_cache : ∀ m ∈ st.hQueries, (st.cacheF.lookup m).isSome

/-- Number of cached messages whose EMD walk is not yet completed in `table`. -/
@[expose] def emdPending {M H B T : Type} [DecidableEq H] [DecidableEq B]
    (iv₁ iv₂ : H) (env : B ≃ H × T) (enc : M → List B × T) (st : EMDCoupledState M H B) : ℕ :=
  (st.cacheF.filter fun p => (emdWalk st.table iv₁ iv₂ env (enc p.1)).isNone).length

/-- Pointwise consistency of coupled state `st` with a deterministic compression function `f`. -/
@[expose] def emdConsistent {M H B T : Type} [DecidableEq M] [DecidableEq H] [DecidableEq B]
    (iv₁ iv₂ : H) (env : B ≃ H × T) (enc : M → List B × T)
    (f : H × B → H) (st : EMDCoupledState M H B) : Prop :=
  st.bad = false ∧
  EMDGoodInv iv₁ iv₂ env enc st ∧
  (∀ p ∈ st.table, f p.1 = p.2) ∧
  (∀ p ∈ st.cacheF, emdEval f iv₁ iv₂ env enc p.1 = p.2)

section EMDInv

variable {M H B T : Type} [DecidableEq M] [DecidableEq H] [DecidableEq B]

theorem emdGoodInv_init {iv₁ iv₂ : H} (hiv : iv₁ ≠ iv₂) (env : B ≃ H × T) (enc : M → List B × T) :
    EMDGoodInv iv₁ iv₂ env enc (emdCoupledInit iv₁) where
  table_nodup := List.Pairwise.nil
  cacheF_nodup := List.Pairwise.nil
  tree_iv1 := by simp [emdCoupledInit]
  tree_iv2 := by simp [emdCoupledInit, hiv.symm]
  tree_dom v hv := by
    by_cases h : v = iv₁
    · exact Or.inl h
    · simp [emdCoupledInit, h] at hv
  tree_walk v blks hv := by
    simp only [emdCoupledInit] at hv
    split_ifs at hv with h
    · cases hv; subst h; rfl
  tree_step _ _ _ _ _ hl := by simp [emdCoupledInit] at hl
  completed_eq_cache m v hw := by simp [emdCoupledInit, emdWalk] at hw
  pending_in_hQueries _ hc _ := by simp [emdCoupledInit] at hc
  hQueries_in_cache _ hm := by simp [emdCoupledInit] at hm

theorem emdInnerWalk_mono_of_sub {T₁ T₂ : List ((H × B) × H)} (hsub : ∀ e ∈ T₁, e ∈ T₂)
    (hnd : T₂.Pairwise (fun a b => a.1 ≠ b.1))
    {h v : H} {bs : List B} (hw : emdInnerWalk T₁ h bs = some v) :
    emdInnerWalk T₂ h bs = some v := by
  induction bs generalizing h with
  | nil => exact hw
  | cons b bs ih =>
    simp only [emdInnerWalk, Option.bind_eq_some_iff] at hw ⊢
    obtain ⟨h', hl, hrest⟩ := hw
    exact ⟨h', (List.lookup_eq_some_iff_mem
      (List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr hnd))).mpr
        (hsub _ (List.mem_of_lookup_eq_some hl)), ih hrest⟩

private theorem emdInnerWalk_eq_some_mdEval {f : H × B → H} {table : List ((H × B) × H)}
    (hf : ∀ p ∈ table, f p.1 = p.2) {h v : H} {bs : List B}
    (hw : emdInnerWalk table h bs = some v) : mdEval f h bs = v := by
  induction bs generalizing h with
  | nil => exact Option.some.inj hw
  | cons b bs ih =>
    simp only [emdInnerWalk, Option.bind_eq_some_iff] at hw
    obtain ⟨h', hl, hrest⟩ := hw
    rw [mdEval_cons, hf _ (List.mem_of_lookup_eq_some hl)]
    exact ih hrest

omit [DecidableEq M] in
private theorem emdWalk_eq_some_emdEval {f : H × B → H} {table : List ((H × B) × H)}
    (hf : ∀ p ∈ table, f p.1 = p.2) {iv₁ iv₂ : H} {env : B ≃ H × T} {enc : M → List B × T}
    {m : M} {v : H} (hw : emdWalk table iv₁ iv₂ env (enc m) = some v) :
    emdEval f iv₁ iv₂ env enc m = v := by
  simp only [emdWalk, Option.bind_eq_some_iff] at hw
  obtain ⟨h, hi, hl⟩ := hw
  rw [emdEval, emdInnerWalk_eq_some_mdEval hf hi, hf _ (List.mem_of_lookup_eq_some hl)]

private theorem emdInnerWalk_cons_preserve {table : List ((H × B) × H)} {p : H × B} {y : H}
    (hp : table.lookup p = none) {h v : H} {bs : List B} (hw : emdInnerWalk table h bs = some v) :
    emdInnerWalk ((p, y) :: table) h bs = some v := by
  induction bs generalizing h with
  | nil => exact hw
  | cons b bs ih =>
    simp only [emdInnerWalk, Option.bind_eq_some_iff] at hw ⊢
    obtain ⟨h', hl, hrest⟩ := hw
    have hne : (h, b) ≠ p := fun heq => by rw [heq, hp] at hl; cases hl
    exact ⟨h', by rw [List.lookup_cons_of_ne hne, hl], ih hrest⟩

private theorem emdGoodInv_walk_tree {iv₁ iv₂ : H} {env : B ≃ H × T} {enc : M → List B × T}
    {st : EMDCoupledState M H B} (hinv : EMDGoodInv iv₁ iv₂ env enc st)
    {blks : List B} {v : H} (hw : emdInnerWalk st.table iv₁ blks = some v) :
    st.tree v = some blks := by
  induction blks using List.reverseRecOn generalizing v with
  | nil => cases hw; exact hinv.tree_iv1
  | append_singleton a b ih =>
    rw [emdInnerWalk_concat, Option.bind_eq_some_iff] at hw
    obtain ⟨u, hu, hl⟩ := hw
    exact hinv.tree_step u a b v (ih hu) hl

theorem emdWalk_mono_of_sub {T₁ T₂ : List ((H × B) × H)} (hsub : ∀ e ∈ T₁, e ∈ T₂)
    (hnd : T₂.Pairwise (fun a b => a.1 ≠ b.1))
    {iv₁ iv₂ : H} {env : B ≃ H × T} {p : List B × T} {v : H}
    (hw : emdWalk T₁ iv₁ iv₂ env p = some v) : emdWalk T₂ iv₁ iv₂ env p = some v := by
  simp only [emdWalk, Option.bind_eq_some_iff] at hw ⊢
  obtain ⟨h, hi, hl⟩ := hw
  exact ⟨h, emdInnerWalk_mono_of_sub hsub hnd hi, (List.lookup_eq_some_iff_mem
    (List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr hnd))).mpr
      (hsub _ (List.mem_of_lookup_eq_some hl))⟩

private theorem emdFresh_tree_none {iv₁ iv₂ : H} {env : B ≃ H × T} {enc : M → List B × T}
    {st : EMDCoupledState M H B} (hinv : EMDGoodInv iv₁ iv₂ env enc st)
    {y : H} (hfresh : ¬emdTouched iv₁ iv₂ env st.table y) : st.tree y = none := by
  cases h : st.tree y with
  | none => rfl
  | some _ =>
    rcases hinv.tree_dom y (by simp [h]) with rfl | ⟨⟨⟨u, b⟩, w⟩, hq, rfl⟩
    · exact absurd (Or.inl rfl) hfresh
    · exact absurd (Or.inr (Or.inr ⟨((u, b), w), hq, Or.inr (Or.inr rfl)⟩)) hfresh

omit [DecidableEq B] in
private theorem emdUpdateTree_eq_some_iff {tree : H → Option (List B)} {p : H × B} {y : H}
    (hy : tree y = none) {v : H} {blks : List B} :
    emdUpdateTree tree p y v = some blks ↔
      tree v = some blks ∨ (v = y ∧ ∃ pref, tree p.1 = some pref ∧ blks = pref ++ [p.2]) := by
  unfold emdUpdateTree
  cases htp : tree p.1 with
  | none => simp
  | some pref =>
    simp only [hy]
    by_cases hvy : v = y <;> simp [hvy, Function.update_of_ne, hy, eq_comm]

private theorem emdInnerWalk_cons_inner_cases {iv₁ iv₂ : H} {env : B ≃ H × T}
    {enc : M → List B × T} {st : EMDCoupledState M H B} (hinv : EMDGoodInv iv₁ iv₂ env enc st)
    {p : H × B} {y : H} (hfresh : ¬emdTouched iv₁ iv₂ env st.table y)
    {blks : List B} {v : H} (hw : emdInnerWalk ((p, y) :: st.table) iv₁ blks = some v) :
    emdInnerWalk st.table iv₁ blks = some v ∨
      (∃ pref, st.tree p.1 = some pref ∧ blks = pref ++ [p.2] ∧ v = y) := by
  have hy_tree := emdFresh_tree_none hinv hfresh
  induction blks using List.reverseRecOn generalizing v with
  | nil => exact Or.inl hw
  | append_singleton a b ih =>
    rw [emdInnerWalk_concat, Option.bind_eq_some_iff] at hw
    obtain ⟨u, hu, hl⟩ := hw
    rcases ih hu with huold | ⟨pref, htp, rfl, rfl⟩
    · by_cases heq : (u, b) = p
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        simp only [List.lookup_cons_self, Option.some.injEq] at hl
        exact Or.inr ⟨a, emdGoodInv_walk_tree hinv huold, rfl, hl.symm⟩
      · rw [List.lookup_cons_of_ne heq] at hl
        exact Or.inl (by rw [emdInnerWalk_concat, huold]; exact hl)
    · by_cases heq : (u, b) = p
      · rw [← (Prod.mk.inj heq).1, hy_tree] at htp; cases htp
      · rw [List.lookup_cons_of_ne heq] at hl
        have hne_iv2 : u ≠ iv₂ := fun h => hfresh (Or.inr (Or.inl h))
        exact absurd (Or.inr (Or.inr ⟨((u, b), v), List.mem_of_lookup_eq_some hl,
          Or.inr (Or.inl ⟨hne_iv2, rfl⟩)⟩)) hfresh

theorem emdWalk_cons_inner_eq {iv₁ iv₂ : H} {env : B ≃ H × T} {enc : M → List B × T}
    {st : EMDCoupledState M H B} (hinv : EMDGoodInv iv₁ iv₂ env enc st)
    {p : H × B} {y : H} (hp : st.table.lookup p = none) (hp_ne : p.1 ≠ iv₂)
    (hfresh : ¬emdTouched iv₁ iv₂ env st.table y) (q : List B × T) :
    emdWalk ((p, y) :: st.table) iv₁ iv₂ env q = emdWalk st.table iv₁ iv₂ env q := by
  unfold emdWalk
  cases hw : emdInnerWalk ((p, y) :: st.table) iv₁ q.1 with
  | none =>
    cases hw' : emdInnerWalk st.table iv₁ q.1 with
    | none => rfl
    | some u => rw [emdInnerWalk_cons_preserve hp hw'] at hw; cases hw
  | some u =>
    rcases emdInnerWalk_cons_inner_cases hinv hfresh hw with huold | ⟨_, _, _, rfl⟩
    · rw [huold]
      have hne : (iv₂, env.symm (u, q.2)) ≠ p := fun h => hp_ne (congrArg Prod.fst h).symm
      simp [List.lookup_cons_of_ne hne]
    · have hne : (iv₂, env.symm (u, q.2)) ≠ p := fun h => hp_ne (congrArg Prod.fst h).symm
      have hnone1 : ((p, u) :: st.table).lookup (iv₂, env.symm (u, q.2)) = none := by
        rw [List.lookup_cons_of_ne hne]
        refine List.lookup_eq_none_of_forall_ne fun ⟨⟨ru, rb⟩, rw⟩ hr heq => ?_
        have h1 : ru = iv₂ := congrArg Prod.fst heq
        have h2 : (env rb).1 = u := by
          rw [show rb = env.symm (u, q.2) from congrArg Prod.snd heq, Equiv.apply_symm_apply]
        exact hfresh (Or.inr (Or.inr ⟨((ru, rb), rw), hr, Or.inl ⟨h1, h2⟩⟩))
      have hnone2 : emdInnerWalk st.table iv₁ q.1 = none := by
        cases hw' : emdInnerWalk st.table iv₁ q.1 with
        | none => rfl
        | some v =>
          have h1 := emdInnerWalk_cons_preserve (y := u) hp hw'
          rw [hw] at h1; cases h1
          have htree := emdGoodInv_walk_tree hinv hw'
          rcases hinv.tree_dom u (by simp [htree]) with rfl | ⟨⟨⟨ru, rb⟩, rw⟩, hr, rfl⟩
          · exact absurd (Or.inl rfl) hfresh
          · exact absurd (Or.inr (Or.inr ⟨((ru, rb), rw), hr, Or.inr (Or.inr rfl)⟩)) hfresh
      simp [hnone1, hnone2]

/-- Preservation of `EMDGoodInv` across a fresh collision-free inner tree-extending transition. -/
theorem emdGoodInv_cons_inner {iv₁ iv₂ : H} {env : B ≃ H × T} {enc : M → List B × T}
    {st : EMDCoupledState M H B} (hinv : EMDGoodInv iv₁ iv₂ env enc st)
    {p : H × B} {y : H} (hp : st.table.lookup p = none) (hp_ne : p.1 ≠ iv₂)
    (hfresh : ¬emdTouched iv₁ iv₂ env st.table y) (b' : Bool) :
    EMDGoodInv iv₁ iv₂ env enc
      { st with table := (p, y) :: st.table, tree := emdUpdateTree st.tree p y, bad := b' } := by
  have hy_tree := emdFresh_tree_none hinv hfresh
  have hwalk_eq := emdWalk_cons_inner_eq hinv hp hp_ne hfresh
  have hupd {v : H} {blks : List B} :
      emdUpdateTree st.tree p y v = some blks ↔
        st.tree v = some blks ∨
          (v = y ∧ ∃ pref, st.tree p.1 = some pref ∧ blks = pref ++ [p.2]) :=
    emdUpdateTree_eq_some_iff hy_tree
  refine {
    table_nodup := List.pairwise_cons.mpr
      ⟨fun q hq => bne_iff_ne.mp (List.lookup_eq_none_iff.mp hp q hq), hinv.table_nodup⟩
    cacheF_nodup := hinv.cacheF_nodup
    tree_iv1 := hupd.mpr (Or.inl hinv.tree_iv1)
    tree_iv2 := by
      cases hv : emdUpdateTree st.tree p y iv₂ with
      | none => exact hv
      | some blks =>
        rcases hupd.mp hv with h | ⟨heq, _⟩
        · rw [hinv.tree_iv2] at h; cases h
        · exact absurd heq.symm fun h => hfresh (Or.inr (Or.inl h))
    tree_dom := fun v hv => by
      obtain ⟨blks, hblks⟩ := Option.isSome_iff_exists.mp hv
      rcases hupd.mp hblks with h | ⟨rfl, _⟩
      · exact (hinv.tree_dom v (by simp [h])).imp id fun ⟨q, hq, hq'⟩ =>
          ⟨q, List.mem_cons_of_mem _ hq, hq'⟩
      · exact Or.inr ⟨(p, v), List.mem_cons_self, rfl⟩
    tree_walk := fun v blks htv => by
      rcases hupd.mp htv with h | ⟨rfl, pref, htp, rfl⟩
      · exact emdInnerWalk_cons_preserve hp (hinv.tree_walk v blks h)
      · rw [emdInnerWalk_concat, emdInnerWalk_cons_preserve hp (hinv.tree_walk p.1 pref htp)]
        simp
    tree_step := fun v blks b w htv hl => by
      have htv0 : st.tree v = some blks := by
        rcases hupd.mp htv with h | ⟨rfl, pref, htp, rfl⟩
        · exact h
        · by_cases heq : (v, b) = p
          · rw [← (Prod.mk.inj heq).1, hy_tree] at htp; cases htp
          · rw [List.lookup_cons_of_ne heq] at hl
            have hne_iv2 : v ≠ iv₂ := fun h => hfresh (Or.inr (Or.inl h))
            exact absurd (Or.inr (Or.inr ⟨((v, b), w), List.mem_of_lookup_eq_some hl,
              Or.inr (Or.inl ⟨hne_iv2, rfl⟩)⟩)) hfresh
      by_cases heq : (v, b) = p
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        simp only [List.lookup_cons_self, Option.some.injEq] at hl; subst hl
        exact hupd.mpr (Or.inr ⟨rfl, blks, htv0, rfl⟩)
      · rw [List.lookup_cons_of_ne heq] at hl
        exact hupd.mpr (Or.inl (hinv.tree_step v blks b w htv0 hl))
    completed_eq_cache := fun m v hw => hinv.completed_eq_cache m v (by rwa [hwalk_eq] at hw)
    pending_in_hQueries := fun m hc hnone =>
      hinv.pending_in_hQueries m hc (by rwa [hwalk_eq] at hnone)
    hQueries_in_cache := hinv.hQueries_in_cache }

private theorem emdInnerWalk_cons_of_tree_none {iv₁ iv₂ : H} {env : B ≃ H × T}
    {enc : M → List B × T} {st : EMDCoupledState M H B} (hinv : EMDGoodInv iv₁ iv₂ env enc st)
    {p : H × B} {y : H} (hp_tree : st.tree p.1 = none) (blks : List B) :
    emdInnerWalk ((p, y) :: st.table) iv₁ blks = emdInnerWalk st.table iv₁ blks := by
  induction blks using List.reverseRecOn with
  | nil => rfl
  | append_singleton a b ih =>
    rw [emdInnerWalk_concat, emdInnerWalk_concat, ih]
    cases hw : emdInnerWalk st.table iv₁ a with
    | none => rfl
    | some u =>
      have hne : (u, b) ≠ p := fun h => by
        have ht := emdGoodInv_walk_tree hinv hw
        rw [(Prod.mk.inj h).1, hp_tree] at ht; cases ht
      simp only [Option.bind_some, List.lookup_cons_of_ne hne]

private theorem emdWalk_cons_of_tree_none {iv₁ iv₂ : H} {env : B ≃ H × T}
    {enc : M → List B × T} {st : EMDCoupledState M H B} (hinv : EMDGoodInv iv₁ iv₂ env enc st)
    {p : H × B} {y : H} (hp_tree : st.tree p.1 = none) {m' : M}
    (hne_leaf : p.1 = iv₂ → ∀ pref, st.tree (env p.2).1 = some pref →
      enc m' ≠ (pref, (env p.2).2)) :
    emdWalk ((p, y) :: st.table) iv₁ iv₂ env (enc m') = emdWalk st.table iv₁ iv₂ env (enc m') := by
  unfold emdWalk
  rw [emdInnerWalk_cons_of_tree_none hinv hp_tree]
  cases hw : emdInnerWalk st.table iv₁ (enc m').1 with
  | none => rfl
  | some h =>
    simp only [Option.bind_some]
    by_cases heq : (iv₂, env.symm (h, (enc m').2)) = p
    · have hp1 : p.1 = iv₂ := (congrArg Prod.fst heq).symm
      have hpair : (h, (enc m').2) = env p.2 := by
        have := congrArg env (congrArg Prod.snd heq)
        simpa only [Equiv.apply_symm_apply] using this
      have htr := emdGoodInv_walk_tree hinv hw
      rw [show h = (env p.2).1 from congrArg Prod.fst hpair] at htr
      have hsnd : (enc m').2 = (env p.2).2 := congrArg Prod.snd hpair
      exact False.elim (hne_leaf hp1 (enc m').1 htr (Prod.ext rfl hsnd))
    · rw [List.lookup_cons_of_ne heq]

private theorem emdGoodInv_cons_of_tree_none {iv₁ iv₂ : H} {env : B ≃ H × T}
    {enc : M → List B × T} {st : EMDCoupledState M H B} (hinv : EMDGoodInv iv₁ iv₂ env enc st)
    {p : H × B} {y : H} (hp : st.table.lookup p = none) (hp_tree : st.tree p.1 = none)
    {cf' : List (M × H)} (hcf_nodup : cf'.Pairwise (fun a b => a.1 ≠ b.1))
    (hstep_cache : ∀ m' v, emdWalk ((p, y) :: st.table) iv₁ iv₂ env (enc m') = some v →
      cf'.lookup m' = some v)
    (hstep_pend : ∀ m', (cf'.lookup m').isSome →
      (emdWalk ((p, y) :: st.table) iv₁ iv₂ env (enc m')).isNone → m' ∈ st.hQueries)
    (hstep_hq : ∀ m' ∈ st.hQueries, (cf'.lookup m').isSome) :
    EMDGoodInv iv₁ iv₂ env enc { st with cacheF := cf', table := (p, y) :: st.table } where
  table_nodup := List.pairwise_cons.mpr
    ⟨fun q hq => bne_iff_ne.mp (List.lookup_eq_none_iff.mp hp q hq), hinv.table_nodup⟩
  cacheF_nodup := hcf_nodup
  tree_iv1 := hinv.tree_iv1
  tree_iv2 := hinv.tree_iv2
  tree_dom := fun v hv => (hinv.tree_dom v hv).imp id fun ⟨q, hq, h⟩ =>
    ⟨q, List.mem_cons_of_mem _ hq, h⟩
  tree_walk := fun v blks htv => by
    rw [emdInnerWalk_cons_of_tree_none hinv hp_tree]
    exact hinv.tree_walk v blks htv
  tree_step := fun v blks b w htv hl => by
    have hne : (v, b) ≠ p := fun h => by rw [(Prod.mk.inj h).1, hp_tree] at htv; cases htv
    rw [List.lookup_cons_of_ne hne] at hl
    exact hinv.tree_step v blks b w htv hl
  completed_eq_cache := hstep_cache
  pending_in_hQueries := hstep_pend
  hQueries_in_cache := hstep_hq

theorem emdGoodInv_cons_leaf {iv₁ iv₂ : H} {env : B ≃ H × T}
    {enc : M → List B × T} {encInv : List B × T → Option M}
    (hencInv : ∀ p m, encInv p = some m ↔ enc m = p)
    {st : EMDCoupledState M H B} (hinv : EMDGoodInv iv₁ iv₂ env enc st)
    {p : H × B} {pref : List B} {m : M} {y : H} {cf' : List (M × H)}
    (hp : st.table.lookup p = none) (hp2 : p.1 = iv₂)
    (htr : st.tree (env p.2).1 = some pref) (hdec : encInv (pref, (env p.2).2) = some m)
    (hcf_nodup : cf'.Pairwise (fun a b => a.1 ≠ b.1))
    (hcf_m : cf'.lookup m = some y)
    (hcf_other : ∀ m', m' ≠ m → cf'.lookup m' = st.cacheF.lookup m') :
    let st' : EMDCoupledState M H B := { st with cacheF := cf', table := (p, y) :: st.table }
    EMDGoodInv iv₁ iv₂ env enc st' ∧
      emdWalk st'.table iv₁ iv₂ env (enc m) = some y ∧
      emdWalk st.table iv₁ iv₂ env (enc m) = none ∧
      ∀ m', m' ≠ m →
        emdWalk st'.table iv₁ iv₂ env (enc m') = emdWalk st.table iv₁ iv₂ env (enc m') := by
  have henc_m : enc m = (pref, (env p.2).2) := (hencInv _ _).mp hdec
  have hp_tree : st.tree p.1 = none := hp2 ▸ hinv.tree_iv2
  have hpeq : (iv₂, env.symm ((env p.2).1, (env p.2).2)) = p :=
    Prod.ext hp2.symm (by simpa only [Prod.mk.eta] using env.symm_apply_apply p.2)
  have hwalk_old : emdWalk st.table iv₁ iv₂ env (enc m) = none := by
    rw [emdWalk, henc_m, hinv.tree_walk _ pref htr, Option.bind_some, hpeq, hp]
  have hwalk_new : emdWalk ((p, y) :: st.table) iv₁ iv₂ env (enc m) = some y := by
    rw [emdWalk, emdInnerWalk_cons_of_tree_none hinv hp_tree, henc_m,
      hinv.tree_walk _ pref htr, Option.bind_some, hpeq, List.lookup_cons_self]
  have hwalk_other (m' : M) (hne : m' ≠ m) :
      emdWalk ((p, y) :: st.table) iv₁ iv₂ env (enc m') = emdWalk st.table iv₁ iv₂ env (enc m') :=
    emdWalk_cons_of_tree_none hinv hp_tree fun _ pref' htr' heq => by
      have hp' : pref' = pref := Option.some.inj (htr'.symm.trans htr)
      have henc_eq : enc m' = enc m := by rw [heq, hp', henc_m]
      have h1 : encInv (enc m') = some m := by rw [henc_eq]; exact (hencInv _ _).mpr rfl
      exact hne (Option.some.inj (((hencInv _ _).mpr rfl).symm.trans h1))
  refine ⟨emdGoodInv_cons_of_tree_none hinv hp hp_tree hcf_nodup ?_ ?_ ?_,
    hwalk_new, hwalk_old, hwalk_other⟩
  · intro m' v hw
    by_cases hmm : m' = m
    · subst hmm
      rw [hwalk_new] at hw
      cases hw
      exact hcf_m
    · rw [hcf_other m' hmm]
      exact hinv.completed_eq_cache m' v (by rwa [hwalk_other m' hmm] at hw)
  · intro m' hc hn
    by_cases hmm : m' = m
    · subst hmm
      simp [hwalk_new] at hn
    · rw [hcf_other m' hmm] at hc
      rw [hwalk_other m' hmm] at hn
      exact hinv.pending_in_hQueries m' hc hn
  · intro m' hm'
    by_cases hmm : m' = m
    · subst hmm
      simp [hcf_m]
    · rw [hcf_other m' hmm]
      exact hinv.hQueries_in_cache m' hm'

theorem emdGoodInv_cons_plain {iv₁ iv₂ : H} {env : B ≃ H × T}
    {enc : M → List B × T} {encInv : List B × T → Option M}
    (hencInv : ∀ p m, encInv p = some m ↔ enc m = p)
    {st : EMDCoupledState M H B} (hinv : EMDGoodInv iv₁ iv₂ env enc st)
    {p : H × B} {y : H} (hp : st.table.lookup p = none)
    (houter : p.1 = iv₂ → ∀ pref, st.tree (env p.2).1 = some pref →
      encInv (pref, (env p.2).2) = none)
    (hinner : p.1 ≠ iv₂ → st.tree p.1 = none) :
    EMDGoodInv iv₁ iv₂ env enc { st with table := (p, y) :: st.table } ∧
      ∀ m', emdWalk ((p, y) :: st.table) iv₁ iv₂ env (enc m') =
        emdWalk st.table iv₁ iv₂ env (enc m') := by
  have hp_tree : st.tree p.1 = none := by
    by_cases h : p.1 = iv₂
    · exact h ▸ hinv.tree_iv2
    · exact hinner h
  have hwalk_eq (m' : M) := emdWalk_cons_of_tree_none (m' := m') (y := y) hinv hp_tree
    fun h2 pref htr heq => by
      have hsome := (hencInv _ m').mpr heq
      rw [houter h2 pref htr] at hsome; cases hsome
  exact ⟨emdGoodInv_cons_of_tree_none hinv hp hp_tree hinv.cacheF_nodup
    (fun m' v hw => hinv.completed_eq_cache m' v (by rwa [hwalk_eq] at hw))
    (fun m' hc hn => hinv.pending_in_hQueries m' hc (by rwa [hwalk_eq] at hn))
    hinv.hQueries_in_cache, hwalk_eq⟩

theorem emdPending_leaf_hit {iv₁ iv₂ : H} {env : B ≃ H × T} {enc : M → List B × T}
    {st st' : EMDCoupledState M H B} {m : M} {y : H}
    (hcf : st'.cacheF = st.cacheF) (hnodup : st.cacheF.Pairwise (fun a b => a.1 ≠ b.1))
    (hmem : (st.cacheF.lookup m).isSome)
    (hnew : emdWalk st'.table iv₁ iv₂ env (enc m) = some y)
    (hold : emdWalk st.table iv₁ iv₂ env (enc m) = none)
    (hother : ∀ m', m' ≠ m →
      emdWalk st'.table iv₁ iv₂ env (enc m') = emdWalk st.table iv₁ iv₂ env (enc m')) :
    emdPending iv₁ iv₂ env enc st = emdPending iv₁ iv₂ env enc st' + 1 := by
  unfold emdPending; rw [hcf]
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hmem
  have hm_in : (m, z) ∈ st.cacheF := List.mem_of_lookup_eq_some hz
  clear hcf hmem hz
  generalize st.cacheF = cf at hm_in hnodup ⊢
  induction cf with
  | nil => simp at hm_in
  | cons e rest ih =>
    rcases List.pairwise_cons.mp hnodup with ⟨hfresh, hrest⟩
    rcases List.mem_cons.mp hm_in with rfl | hm_rest
    · have hfilt : rest.filter (fun q => (emdWalk st'.table iv₁ iv₂ env (enc q.1)).isNone) =
          rest.filter (fun q => (emdWalk st.table iv₁ iv₂ env (enc q.1)).isNone) :=
        List.filter_congr fun q hq => by rw [hother q.1 (Ne.symm (hfresh q hq))]
      simp [hnew, hold, hfilt]
    · simp only [List.filter_cons, hother e.1 (hfresh (m, z) hm_rest)]
      cases (emdWalk st.table iv₁ iv₂ env (enc e.1)).isNone <;> simp [ih hm_rest hrest]

end EMDInv

/-! ### Invariant preservation across Phase 1 and Phase 2 -/

section EMDPreserve

variable {M H B T : Type} [DecidableEq M] [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]

theorem emdCoupled_run_mono (iv₁ iv₂ : H) (env : B ≃ H × T)
    (enc : M → List B × T) (encInv : List B × T → Option M)
    (D : IndiffDistinguisher M H (H × B) H) (s0 st' : EMDCoupledState M H B) (b : Bool)
    (hmem : (b, st') ∈ (emdCoupledFrom iv₁ iv₂ env enc encInv D s0).support) :
    (s0.bad = true → st'.bad = true) ∧
      (∀ e ∈ s0.table, e ∈ st'.table) ∧ (∀ e ∈ s0.cacheF, e ∈ st'.cacheF) :=
  indiffCoupledFrom_mono (emdPhase1Handler iv₁ iv₂ env encInv)
    (fun s => (emdPhase2All iv₁ iv₂ env enc encInv s.hQueries).run s)
    (·.bad) (·.table) (·.cacheF)
    (emdPhase1_step_mono iv₁ iv₂ env encInv)
    (fun s x hx =>
      let hm := emdPhase2All_mono iv₁ iv₂ env enc encInv s.hQueries s x hx
      ⟨hm.1, hm.2.1, hm.2.2.1⟩)
    D s0 st' b hmem

theorem emdPhase1_preserves_goodInv {iv₁ iv₂ : H} {env : B ≃ H × T}
    {enc : M → List B × T} {encInv : List B × T → Option M}
    (hencInv : ∀ p m, encInv p = some m ↔ enc m = p)
    (q : ℕ ⊕ (M ⊕ (H × B))) (st : EMDCoupledState M H B)
    (hinv : EMDGoodInv iv₁ iv₂ env enc st) (a : probOracleSpec (IndiffSpec M H (H × B) H) q)
    (st' : EMDCoupledState M H B)
    (hmem : (a, st') ∈ (emdPhase1Handler iv₁ iv₂ env encInv q st).support)
    (hs' : st'.bad = false) : EMDGoodInv iv₁ iv₂ env enc st' := by
  rcases q with n | (m | p)
  · supp_cases hmem [emdPhase1Handler, StateT.lift]; exact hinv
  · unfold emdPhase1Handler at hmem
    cases hc : st.cacheF.lookup m <;> simp only [hc] at hmem
    · supp_cases hmem
      exact { hinv with
        cacheF_nodup := List.pairwise_cons.mpr
          ⟨fun q hq => bne_iff_ne.mp (List.lookup_eq_none_iff.mp hc q hq), hinv.cacheF_nodup⟩
        completed_eq_cache := fun m' v hw => by
          dsimp only [emdStepHMiss] at hw ⊢
          have hne : m' ≠ m := fun h => by
            have := hinv.completed_eq_cache m v (h ▸ hw); simp [hc] at this
          rw [List.lookup_cons_of_ne hne]; exact hinv.completed_eq_cache m' v hw
        pending_in_hQueries := fun m' hlu hn => by
          dsimp only [emdStepHMiss] at hlu hn ⊢
          by_cases hmm : m' = m
          · exact hmm ▸ List.mem_cons_self
          · rw [List.lookup_cons_of_ne hmm] at hlu
            exact List.mem_cons_of_mem _ (hinv.pending_in_hQueries m' hlu hn)
        hQueries_in_cache := fun m' hm' => by
          dsimp only [emdStepHMiss] at hm' ⊢
          by_cases hmm : m' = m
          · simp [hmm]
          · rw [List.lookup_cons_of_ne hmm]
            exact hinv.hQueries_in_cache m' ((List.mem_cons.mp hm').resolve_left hmm) }
    · supp_cases hmem
      exact { hinv with
        pending_in_hQueries := fun m' hlu hn =>
          List.mem_cons_of_mem _ (hinv.pending_in_hQueries m' hlu hn)
        hQueries_in_cache := fun m' hm' =>
          (List.mem_cons.mp hm').elim (fun h => by simp [h, hc]) (hinv.hQueries_in_cache m') }
  · rcases emdPhase1_P_support_cases hmem with
      ⟨_, rfl⟩ | ⟨hl, hne, _, rfl⟩ | ⟨hl, pref, m, hp2, ht, hi, hc, rfl⟩ |
      ⟨hl, pref, m, hp2, ht, hi, hc, rfl⟩ | ⟨hl, ho, hin, rfl⟩
    · exact hinv
    · have hfr : ¬emdTouched iv₁ iv₂ env st.table a := by
        rw [← emdTouchedBool_eq_true_iff]
        simp only [emdStepInner, Bool.or_eq_false_iff] at hs'
        simp [hs'.2]
      exact emdGoodInv_cons_inner hinv hl hne hfr _
    · exact (emdGoodInv_cons_leaf hencInv hinv hl hp2 ht hi hinv.cacheF_nodup hc
        (fun _ _ => rfl)).1
    · exact (emdGoodInv_cons_leaf hencInv hinv hl hp2 ht hi
        (List.pairwise_cons.mpr
          ⟨fun q hq => bne_iff_ne.mp (List.lookup_eq_none_iff.mp hc q hq), hinv.cacheF_nodup⟩)
        (by simp) (fun _ hne => List.lookup_cons_of_ne hne)).1
    · exact (emdGoodInv_cons_plain hencInv hinv hl ho hin).1

theorem emdPhase2Blocks_preserves_goodInv {iv₁ iv₂ : H} {env : B ≃ H × T}
    {enc : M → List B × T} {encInv : List B × T → Option M}
    (hencInv : ∀ p m, encInv p = some m ↔ enc m = p)
    {pref suf : List B} {h : H} {st : EMDCoupledState M H B}
    (hinv : EMDGoodInv iv₁ iv₂ env enc st)
    (hpref : emdInnerWalk st.table iv₁ pref = some h)
    {x : H × EMDCoupledState M H B}
    (hx : x ∈ ((emdPhase2Blocks iv₁ iv₂ env encInv h suf).run st).support)
    (hxbad : x.2.bad = false) :
    EMDGoodInv iv₁ iv₂ env enc x.2 ∧
      emdInnerWalk x.2.table iv₁ (pref ++ suf) = some x.1 ∧
      x.2.cacheF = st.cacheF := by
  induction suf generalizing pref h st with
  | nil =>
    supp_cases hx [emdPhase2Blocks, StateT.run_pure]
    exact ⟨hinv, by simpa using hpref, rfl⟩
  | cons b bs ih =>
    supp_cases hx [emdPhase2Blocks, StateT.run_bind] with ⟨y, hy1, hy2⟩
    have hgrow := emdPhase2Blocks_grow iv₁ iv₂ env encInv y.1 bs y.2 x hy2
    have hybad : y.2.bad = false := Bool.eq_false_iff.mpr fun hb =>
      Bool.noConfusion ((hgrow.2.1 hb).symm.trans hxbad)
    have htr_h := emdGoodInv_walk_tree hinv hpref
    have hne_iv2 : h ≠ iv₂ := fun heq => by rw [heq, hinv.tree_iv2] at htr_h; cases htr_h
    have hyinv := emdPhase1_preserves_goodInv hencInv (.inr (.inr (h, b))) st hinv
      y.1 y.2 hy1 hybad
    have hywalk : emdInnerWalk y.2.table iv₁ (pref ++ [b]) = some y.1 := by
      have hsub := (emdPhase1_step_mono iv₁ iv₂ env encInv (.inr (.inr (h, b))) st y.1 y.2 hy1).2.1
      rw [emdInnerWalk_concat, emdInnerWalk_mono_of_sub hsub hyinv.table_nodup hpref]
      exact (List.lookup_eq_some_iff_mem
        (List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr hyinv.table_nodup))).mpr
        (emdPhase1_P_mem_table iv₁ iv₂ env encInv (h, b) st hy1)
    have hycf : y.2.cacheF = st.cacheF := by
      rcases emdPhase1_P_support_cases hy1 with
        ⟨_, heq⟩ | ⟨_, _, _, heq⟩ | ⟨_, _, _, hp2, _, _, _, _⟩ |
        ⟨_, _, _, hp2, _, _, _, _⟩ | ⟨_, _, _, heq⟩
      · rw [heq]
      · rw [heq]; rfl
      · exact absurd hp2 hne_iv2
      · exact absurd hp2 hne_iv2
      · rw [heq]
    obtain ⟨hxinv, hxwalk, hxcf⟩ := ih (pref := pref ++ [b]) hyinv hywalk hy2
    exact ⟨hxinv, by simpa [List.append_assoc] using hxwalk, hxcf.trans hycf⟩

theorem emdPhase2Msg_preserves_goodInv {iv₁ iv₂ : H} {env : B ≃ H × T}
    {enc : M → List B × T} {encInv : List B × T → Option M}
    (hencInv : ∀ p m, encInv p = some m ↔ enc m = p)
    {m : M} {st : EMDCoupledState M H B}
    (hinv : EMDGoodInv iv₁ iv₂ env enc st) (hmc : (st.cacheF.lookup m).isSome)
    {x : Unit × EMDCoupledState M H B}
    (hx : x ∈ ((emdPhase2Msg iv₁ iv₂ env enc encInv m).run st).support)
    (hxbad : x.2.bad = false) :
    EMDGoodInv iv₁ iv₂ env enc x.2 ∧
      (emdWalk x.2.table iv₁ iv₂ env (enc m)).isSome ∧ x.2.cacheF = st.cacheF := by
  supp_cases hx [emdPhase2Msg, StateT.run_bind, StateT.run_pure] with ⟨y, hy1, hz, hz2, hre⟩
  subst hre
  have hsub2 := emdPhase1_step_mono iv₁ iv₂ env encInv
    (.inr (.inr (iv₂, env.symm (y.1, (enc m).2)))) y.2 hz.1 hz.2 hz2
  have hybad : y.2.bad = false := Bool.eq_false_iff.mpr fun hb =>
    Bool.noConfusion ((hsub2.1 hb).symm.trans hxbad)
  obtain ⟨hyinv, hywalk, hycf⟩ :=
    emdPhase2Blocks_preserves_goodInv hencInv (pref := []) hinv rfl hy1 hybad
  have hzinv := emdPhase1_preserves_goodInv hencInv
    (.inr (.inr (iv₂, env.symm (y.1, (enc m).2)))) y.2 hyinv hz.1 hz.2 hz2 hxbad
  have hdone : (emdWalk hz.2.table iv₁ iv₂ env (enc m)).isSome := by
    rw [emdWalk, emdInnerWalk_mono_of_sub hsub2.2.1 hzinv.table_nodup (by simpa using hywalk),
      Option.bind_some]
    exact Option.isSome_iff_exists.mpr ⟨hz.1, (List.lookup_eq_some_iff_mem
      (List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr hzinv.table_nodup))).mpr
        (emdPhase1_P_mem_table iv₁ iv₂ env encInv
          (iv₂, env.symm (y.1, (enc m).2)) y.2 hz2)⟩
  have hzcf : hz.2.cacheF = y.2.cacheF := by
    rcases emdPhase1_P_support_cases hz2 with
      ⟨_, heq⟩ | ⟨_, hne, _, _⟩ | ⟨_, _, _, _, _, _, _, heq⟩ |
      ⟨_, pref', m', _, ht', hi', hc', _⟩ | ⟨_, _, _, heq⟩
    · rw [heq]
    · exact absurd rfl hne
    · rw [heq]
    · have htr := emdGoodInv_walk_tree hyinv (by simpa using hywalk)
      simp only [Equiv.apply_symm_apply] at ht' hi'
      have hpr : pref' = (enc m).1 := Option.some.inj (ht'.symm.trans htr)
      have hm_eq : m' = m := by
        have h1 : encInv (enc m) = some m' := by
          rw [show enc m = (pref', (enc m).2) by rw [hpr]]
          exact hi'
        exact Option.some.inj (h1.symm.trans ((hencInv _ _).mpr rfl))
      subst hm_eq; rw [hycf] at hc'; simp [hc'] at hmc
    · rw [heq]
  exact ⟨hzinv, hdone, hzcf.trans hycf⟩

private theorem emdPhase2All_preserves_goodInv {iv₁ iv₂ : H} {env : B ≃ H × T}
    {enc : M → List B × T} {encInv : List B × T → Option M}
    (hencInv : ∀ p m, encInv p = some m ↔ enc m = p)
    (ms : List M) (st : EMDCoupledState M H B)
    (hinv : EMDGoodInv iv₁ iv₂ env enc st) (hmc : ∀ m ∈ ms, (st.cacheF.lookup m).isSome)
    {x : Unit × EMDCoupledState M H B}
    (hx : x ∈ ((emdPhase2All iv₁ iv₂ env enc encInv ms).run st).support)
    (hxbad : x.2.bad = false) :
    EMDGoodInv iv₁ iv₂ env enc x.2 ∧
      ∀ m ∈ ms, (emdWalk x.2.table iv₁ iv₂ env (enc m)).isSome := by
  induction ms generalizing st with
  | nil =>
    supp_cases hx [emdPhase2All, StateT.run_pure]
    exact ⟨hinv, fun _ hm => absurd hm List.not_mem_nil⟩
  | cons m ms ih =>
    supp_cases hx [emdPhase2All, StateT.run_bind] with ⟨y, hy1, hy2⟩
    have hmon := emdPhase2All_mono iv₁ iv₂ env enc encInv ms y.2 x hy2
    have hybad : y.2.bad = false := Bool.eq_false_iff.mpr fun hb =>
      Bool.noConfusion ((hmon.1 hb).symm.trans hxbad)
    obtain ⟨hyinv, hym, hycf⟩ :=
      emdPhase2Msg_preserves_goodInv hencInv hinv (hmc m List.mem_cons_self) hy1 hybad
    obtain ⟨hxinv, hxms⟩ := ih y.2 hyinv
      (fun m' hm' => hycf ▸ hmc m' (List.mem_cons_of_mem _ hm')) hy2
    refine ⟨hxinv, fun m' hm' => (List.mem_cons.mp hm').elim (fun h => ?_) (hxms m')⟩
    subst h
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hym
    rw [emdWalk_mono_of_sub hmon.2.1 hxinv.table_nodup hv]
    rfl

/-- Every good terminal state of `emdCoupledRun` satisfies `EMDGoodInv` and `emdConsistent` for
every compression function agreeing with `st.table`. -/
theorem emdCoupledRun_good_inv_and_done {iv₁ iv₂ : H} (hiv : iv₁ ≠ iv₂) {env : B ≃ H × T}
    {enc : M → List B × T} {encInv : List B × T → Option M}
    (hencInv : ∀ p m, encInv p = some m ↔ enc m = p)
    (D : IndiffDistinguisher M H (H × B) H) {b : Bool} {st : EMDCoupledState M H B}
    (hmem : (b, st) ∈ (emdCoupledRun iv₁ iv₂ env enc encInv D).support) (hbad : st.bad = false) :
    EMDGoodInv iv₁ iv₂ env enc st ∧
      ∀ f : H × B → H, (∀ p ∈ st.table, f p.1 = p.2) →
        emdConsistent iv₁ iv₂ env enc f st := by
  obtain ⟨st₁, _, h2, _, hinv1⟩ := indiffCoupledFrom_good_phase1
    (emdPhase1Handler iv₁ iv₂ env encInv)
    (fun s => (emdPhase2All iv₁ iv₂ env enc encInv s.hQueries).run s)
    (·.bad) (EMDGoodInv iv₁ iv₂ env enc)
    (fun q s a s' hp => (emdPhase1_step_mono iv₁ iv₂ env encInv q s a s' hp).1)
    (fun s x hx => (emdPhase2All_mono iv₁ iv₂ env enc encInv s.hQueries s x hx).1)
    (fun q s a s' hp _ hinv hs' =>
      emdPhase1_preserves_goodInv hencInv q s hinv a s' hp hs')
    D (emdGoodInv_init hiv env enc) hmem hbad
  have hmon2 := emdPhase2All_mono iv₁ iv₂ env enc encInv st₁.hQueries st₁ ((), st) h2
  obtain ⟨hinv2, hdone⟩ := emdPhase2All_preserves_goodInv hencInv st₁.hQueries st₁
    hinv1 hinv1.hQueries_in_cache h2 hbad
  refine ⟨hinv2, fun f hf => ⟨hbad, hinv2, hf, fun p hp => ?_⟩⟩
  have hlu := (List.lookup_eq_some_iff_mem
    (List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr hinv2.cacheF_nodup))).mpr hp
  cases hw : emdWalk st.table iv₁ iv₂ env (enc p.1) with
  | some v =>
    have hv := hinv2.completed_eq_cache p.1 v hw
    rw [hlu] at hv; cases hv
    exact emdWalk_eq_some_emdEval hf hw
  | none =>
    have hdone_m := hdone p.1 (hmon2.2.2.2 ▸ hinv2.pending_in_hQueries p.1 (by simp [hlu])
      (by simp [hw]))
    simp [hw] at hdone_m

end EMDPreserve

end Cslib.Crypto
