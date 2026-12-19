/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.Simulator
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Tactic.SuppCases

/-!
# Closed-Form `runWith` Step Semantics for Local-RO `PAKE-to-aPAKE`

This module lowers both sides of the local programmable-RO `(fpake, fro)`-hybrid `PAKE-to-aPAKE`
UC execution—the real composed protocol `pakeToApakeLocalProtocol` / `pakeToApakeStaticProtocol`
with `dummyAdversary` and the ideal functionality `fapakeUniform` / `fapakeStaticUniform` with
`pakeToApakeSim`—to plain `ProbOracleComp.runWith` stateful `PMF` handlers (`realLocalStep` and
`idealLocalStep`).

Eliminating the outer `corruptRouter`, `composeHetFamily`, `SSP.parFinDep`, and `execMachine`
layers once here allows the downstream security proof (`Realize.lean`) to operate directly via
`ProbOracleComp.runWith_simulation_of_invariant` and `ProbOracleComp.IdenticalUntilBad`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.PAKEtoAPAKELocalExecSpec`: execution oracle interface of
  local-RO `PAKE-to-aPAKE` with `dummyAdversary`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.RealLocalState`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.realLocalInit`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.realLocalStep`: flat real-world state and single-step
  `PMF` handler.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.idealLocalInit`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.idealLocalStep`: flat ideal-world state and single-step
  `PMF` handler for `(fapake/fapakeStatic, pakeToApakeSim)`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.NoCompromiseLocalEnv`: predicate excluding
  `(0, .compromiseFile _)` party queries on the local-RO execution interface.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.realLocalStep_preserves_inv`: `realLocalStep` preserves
  `RealLocalInv κ C`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.eval_exec_pakeToApakeLocal_eq_runWith`: exact reduction
  of real local-RO execution to `ProbOracleComp.runWith realLocalStep`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.eval_exec_fapake_sim_eq_runWith`: exact reduction of
  ideal `(fapake/fapakeStatic, pakeToApakeSim)` execution to `ProbOracleComp.runWith`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

open Polynomial Probability
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE

/-- Execution oracle signature of local-RO `PAKE-to-aPAKE` against `dummyAdversary`. -/
abbrev PAKEtoAPAKELocalExecSpec :=
  execSpec 2 APAKEInput (APAKEOutput (List Bool))
    (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
    (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR)

/-- Environment query predicate excluding `(0, .compromiseFile _)` on both the honest party port
and the routed corrupt-party port. -/
@[expose] def NoCompromiseLocalQuery :
    (Fin 2 × APAKEInput) ⊕ RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ → Prop
  | .inl (0, .compromiseFile _) => False
  | .inr (.inl (0, .compromiseFile _)) => False
  | _ => True

/-- Local-RO environment making no `(0, .compromiseFile _)` party queries. -/
@[expose] def NoCompromiseLocalEnv
    (Z : Environment 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR)) : Prop :=
  ∀ κ z, ProbOracleComp.QueriesSatisfy NoCompromiseLocalQuery (Z κ z)

/-! ### 1. Flat real-world local-RO handler -/

/-- Flat state of the real local-RO `(fpakeBundle, froBits)`-hybrid `PAKE-to-aPAKE` execution. -/
structure RealLocalState : Type where
  /-- Outer protocol state (`files`, `serverSessions`, `clientSessions`). -/
  proto : PAKEtoAPAKEState
  /-- Subroutine `0` (`fpakeBundle`) state. -/
  pake : PAKEState PAKEKeyBundle
  /-- Subroutine `1` (`froBits`) association-list cache. -/
  ro : List (PAKEtoAPAKEHashQuery × List Bool)
  deriving DecidableEq

/-- Initial flat state of `pakeToApakeLocalProtocol` / `pakeToApakeStaticProtocol`. -/
@[expose] def realLocalInit (κ : ℕ) (C : Finset (Fin 2)) : RealLocalState :=
  { proto := {
      secParam := κ
      serverCorrupt := decide ((0 : Fin 2) ∈ C)
      clientCorrupt := decide ((1 : Fin 2) ∈ C)
    }
    pake := {
      secParam := κ
      corrupt0 := decide ((0 : Fin 2) ∈ C)
      corrupt1 := decide ((1 : Fin 2) ∈ C)
    }
    ro := [] }

/-- Real-world structural invariant: `secParam` and corruption flags remain synchronized with
`(κ, C)`. -/
@[expose] def RealLocalInv (κ : ℕ) (C : Finset (Fin 2)) (st : RealLocalState) : Prop :=
  st.proto.secParam = κ ∧
  st.proto.serverCorrupt = decide ((0 : Fin 2) ∈ C) ∧
  st.proto.clientCorrupt = decide ((1 : Fin 2) ∈ C) ∧
  st.pake.secParam = κ ∧
  st.pake.corrupt0 = decide ((0 : Fin 2) ∈ C) ∧
  st.pake.corrupt1 = decide ((1 : Fin 2) ∈ C)

/-- Party-port transition of the flat real local-RO `PAKE-to-aPAKE` handler. -/
@[expose] noncomputable def realLocalStepParty (allowEnvCompromise : Bool)
    (saltLen outLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : APAKEInput)
    (st : RealLocalState) : PMF (Option (APAKEOutput (List Bool)) × RealLocalState) :=
  if i ∈ C then PMF.pure (none, st)
  else match x with
    | .storePwdFile uid pw =>
      match st.proto.getFile uid with
      | some _ => PMF.pure (none, st)
      | none =>
        (BitString.uniformList (saltLen κ)).bind fun salt =>
          (memoize (fun _ => BitString.uniformList (outLen κ))
            { uid := uid, salt := salt, pw := pw } st.ro).map fun (rw, ro') =>
            let entry : PwdFileEntry :=
              { salt := salt, rw := rw, compromised := st.proto.serverCorrupt }
            (none, { st with proto := st.proto.setFile uid entry, ro := ro' })
    | .compromiseFile uid =>
      if allowEnvCompromise && decide (i = 0) then
        match st.proto.getFile uid with
        | some f =>
          PMF.pure (none,
            { st with proto := st.proto.setFile uid { f with compromised := true } })
        | none => PMF.pure (none, st)
      else PMF.pure (none, st)
    | .serverSession sid uid =>
      if i = 0 then
        match st.proto.getFile uid, st.proto.getServer sid with
        | some f, none =>
          PMF.pure (none,
            { st with
              proto := st.proto.setServer sid { uid := uid, salt := f.salt }
              pake := (fpakeOnInput 0 (.newSession sid f.rw) st.pake).2 })
        | _, _ => PMF.pure (none, st)
      else PMF.pure (none, st)
    | .clientSession sid uid pw =>
      if i = 1 then
        match st.proto.getClient sid with
        | none =>
          PMF.pure (none, { st with proto := st.proto.setClient sid { uid := uid, pw := pw } })
        | some _ => PMF.pure (none, st)
      else PMF.pure (none, st)
    | .poll sid =>
      if i = 0 then PMF.pure ((st.proto.getServer sid).bind ServerSessionRec.outcome, st)
      else PMF.pure ((st.proto.getClient sid).bind ClientSessionRec.outcome, st)

/-- Outer-network transition of the flat real local-RO `PAKE-to-aPAKE` handler. -/
@[expose] noncomputable def realLocalStepOuterNet (outLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (nq : PAKEtoAPAKENetQ) (st : RealLocalState) :
    PMF (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR × RealLocalState) :=
  match nq with
  | .readPwdFile uid =>
    let res : PAKEtoAPAKENetR :=
      match st.proto.getFile uid with
      | some f => if f.compromised then .pwdFile (some (f.salt, f.rw)) else .pwdFile none
      | none => .pwdFile none
    PMF.pure (.inr (.inl res), st)
  | .readServerSalt sid =>
    if (0 : Fin 2) ∈ C then PMF.pure (.inr (.inl (.serverSalt none)), st)
    else
      let res := (st.proto.getServer sid).map fun r => (r.uid, r.salt)
      PMF.pure (.inr (.inl (.serverSalt res)), st)
  | .deliverSalt sid salt =>
    if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl (.ack false)), st)
    else match st.proto.getClient sid with
      | some r =>
        match r.salt with
        | none =>
          (memoize (fun _ => BitString.uniformList (outLen κ))
            { uid := r.uid, salt := salt, pw := r.pw } st.ro).map fun (rw, ro') =>
            (.inr (.inl (.ack true)),
              { proto := st.proto.setClient sid { r with salt := some salt }
                pake := (fpakeOnInput 1 (.newSession sid rw) st.pake).2
                ro := ro' })
        | some _ => PMF.pure (.inr (.inl (.ack false)), st)
      | none => PMF.pure (.inr (.inl (.ack false)), st)
  | .readServerConfirm sid =>
    if (0 : Fin 2) ∈ C then PMF.pure (.inr (.inl (.confirmTag none)), st)
    else match st.proto.getServer sid with
      | some _ =>
        let out := (fpakeOnInput 0 (.poll sid) st.pake).1
        PMF.pure (.inr (.inl (.confirmTag ((extractBundle out).map PAKEKeyBundle.kcS))), st)
      | none => PMF.pure (.inr (.inl (.confirmTag none)), st)
  | .readClientConfirm sid =>
    if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl (.confirmTag none)), st)
    else match st.proto.getClient sid with
      | some r =>
        if r.salt.isSome then
          let out := (fpakeOnInput 1 (.poll sid) st.pake).1
          PMF.pure (.inr (.inl (.confirmTag ((extractBundle out).map PAKEKeyBundle.kcC))), st)
        else PMF.pure (.inr (.inl (.confirmTag none)), st)
      | none => PMF.pure (.inr (.inl (.confirmTag none)), st)
  | .deliverServerConfirm sid tagS =>
    if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl (.ack false)), st)
    else match st.proto.getClient sid with
      | some r =>
        if r.salt.isSome && r.outcome.isNone then
          match extractBundle (fpakeOnInput 1 (.poll sid) st.pake).1 with
          | some b =>
            let dec : APAKEOutput (List Bool) := if tagS = b.kcS then .key b.key else .abort
            PMF.pure (.inr (.inl (.ack true)),
              { st with proto := st.proto.setClient sid { r with outcome := some dec } })
          | none => PMF.pure (.inr (.inl (.ack false)), st)
        else PMF.pure (.inr (.inl (.ack false)), st)
      | none => PMF.pure (.inr (.inl (.ack false)), st)
  | .deliverClientConfirm sid tagC =>
    if (0 : Fin 2) ∈ C then PMF.pure (.inr (.inl (.ack false)), st)
    else match st.proto.getServer sid with
      | some r =>
        if r.outcome.isNone then
          match extractBundle (fpakeOnInput 0 (.poll sid) st.pake).1 with
          | some b =>
            let dec : APAKEOutput (List Bool) := if tagC = b.kcC then .key b.key else .abort
            PMF.pure (.inr (.inl (.ack true)),
              { st with proto := st.proto.setServer sid { r with outcome := some dec } })
          | none => PMF.pure (.inr (.inl (.ack false)), st)
        else PMF.pure (.inr (.inl (.ack false)), st)
      | none => PMF.pure (.inr (.inl (.ack false)), st)

/-- Subroutine-port (`fpakeBundle` / `froBits`) transition of the flat real local-RO handler. -/
@[expose] noncomputable def realLocalStepSub (outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (j : Fin 2)
    (sq : RoutedNetQ 2 (pakeToApakeSubIn j) (pakeToApakeSubBackQ j))
    (st : RealLocalState) :
    PMF (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR × RealLocalState) :=
  match j, sq with
  | 0, .inl _ => PMF.pure (.inr (.inr ⟨0, .inl none⟩), st)
  | 0, .inr bq =>
    (fpakeOnBackdoor (sampleKeyBundle keyLen kcLen) bq st.pake).eval.map fun (br, pake') =>
      (.inr (.inr ⟨0, .inr br⟩), { st with pake := pake' })
  | 1, .inl (i, hq) =>
    if i ∈ C then
      (memoize (fun _ => BitString.uniformList (outLen κ)) hq st.ro).map fun (v, ro') =>
        (.inr (.inr ⟨1, .inl (some v)⟩), { st with ro := ro' })
    else PMF.pure (.inr (.inr ⟨1, .inl none⟩), st)
  | 1, .inr hq =>
    (memoize (fun _ => BitString.uniformList (outLen κ)) hq st.ro).map fun (v, ro') =>
      (.inr (.inr ⟨1, .inr v⟩), { st with ro := ro' })

/-- Closed-form single-step `PMF` handler of `corruptRouter C (composeHetFamily
(pakeToApakeLocalHybrid allowEnvCompromise saltLen) (pakeToApakeSubProtocols outLen keyLen kcLen))`.
-/
@[expose] noncomputable def realLocalStep (allowEnvCompromise : Bool)
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × APAKEInput) ⊕ RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
    (st : RealLocalState) : PMF (PAKEtoAPAKELocalExecSpec q × RealLocalState) :=
  match q with
  | .inl (i, x) => realLocalStepParty allowEnvCompromise saltLen outLen κ C i x st
  | .inr (.inl _) => PMF.pure (.inl none, st)
  | .inr (.inr (.outer nq)) => realLocalStepOuterNet outLen κ C nq st
  | .inr (.inr (.sub j sq)) => realLocalStepSub outLen keyLen kcLen κ C j sq st

private theorem realLocalInit_inv (κ : ℕ) (C : Finset (Fin 2)) :
    RealLocalInv κ C (realLocalInit κ C) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem fpakeOnInput_preserves_meta (i : Fin 2) (x : PAKEInput)
    (p : PAKEState PAKEKeyBundle) :
    (fpakeOnInput i x p).2.secParam = p.secParam ∧
    (fpakeOnInput i x p).2.corrupt0 = p.corrupt0 ∧
    (fpakeOnInput i x p).2.corrupt1 = p.corrupt1 := by
  dsimp only [fpakeOnInput]
  split_ifs
  · exact ⟨rfl, rfl, rfl⟩
  · cases x with
    | newSession sid pw =>
      dsimp only
      cases p.getRecord i sid <;> exact ⟨rfl, rfl, rfl⟩
    | poll sid =>
      dsimp only
      cases p.getRecord i sid <;> exact ⟨rfl, rfl, rfl⟩

/-- `fpakeOnBackdoor` preserves `secParam`, `corrupt0`, and `corrupt1`. -/
theorem fpakeOnBackdoor_preserves_meta {keyLen kcLen : ℕ → ℕ}
    {bq : PAKEBackQ PAKEKeyBundle} {p p' : PAKEState PAKEKeyBundle} {br : PAKEBackR}
    (h : (br, p') ∈ (fpakeOnBackdoor (sampleKeyBundle keyLen kcLen) bq p).eval.support) :
    p'.secParam = p.secParam ∧ p'.corrupt0 = p.corrupt0 ∧ p'.corrupt1 = p.corrupt1 := by
  cases bq with
  | listSessions | readSession _ _ =>
    dsimp only [fpakeOnBackdoor] at h
    supp_cases h
    exact ⟨rfl, rfl, rfl⟩
  | testPwd sid party pwGuess =>
    dsimp only [fpakeOnBackdoor] at h
    cases hrec : p.getRecord party sid with
    | none =>
      rw [hrec] at h
      supp_cases h
      exact ⟨rfl, rfl, rfl⟩
    | some rec =>
      rw [hrec] at h
      dsimp only at h
      split_ifs at h <;>
        (supp_cases h
         exact ⟨rfl, rfl, rfl⟩)
  | newKey sid party chosen? =>
    dsimp only [fpakeOnBackdoor] at h
    cases hrec : p.getRecord party sid with
    | none =>
      rw [hrec] at h
      supp_cases h
      exact ⟨rfl, rfl, rfl⟩
    | some rec =>
      rw [hrec] at h
      dsimp only at h
      split_ifs at h
      · supp_cases h
        exact ⟨rfl, rfl, rfl⟩
      · cases hst : rec.status with
        | compromised =>
          rw [hst] at h
          cases chosen? <;>
            (supp_cases h
             exact ⟨rfl, rfl, rfl⟩)
        | interrupted =>
          rw [hst] at h
          supp_cases h
          exact ⟨rfl, rfl, rfl⟩
        | fresh =>
          rw [hst] at h
          cases hfp : p.freshPartnerKey party sid rec.password <;>
            (rw [hfp] at h
             supp_cases h
             exact ⟨rfl, rfl, rfl⟩)

/-- `realLocalStepParty` preserves `RealLocalInv κ C`. -/
theorem realLocalStepParty_preserves_inv (allowEnvCompromise : Bool) (saltLen outLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : APAKEInput) (st : RealLocalState)
    (hinv : RealLocalInv κ C st) (r : Option (APAKEOutput (List Bool))) (st' : RealLocalState)
    (hm : (r, st') ∈ (realLocalStepParty allowEnvCompromise saltLen outLen κ C i x st).support) :
    RealLocalInv κ C st' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hinv
  dsimp only [realLocalStepParty] at hm
  by_cases hi : i ∈ C
  · rw [ite_eq_left hi] at hm
    supp_cases hm
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · rw [ite_eq_right hi] at hm
    cases x with
    | storePwdFile uid pw =>
      dsimp only at hm
      cases hgf : st.proto.getFile uid <;>
        (rw [hgf] at hm
         supp_cases hm
         exact ⟨h1, h2, h3, h4, h5, h6⟩)
    | compromiseFile uid =>
      dsimp only at hm
      split_ifs at hm
      · cases hgf : st.proto.getFile uid <;>
          (rw [hgf] at hm
           supp_cases hm
           exact ⟨h1, h2, h3, h4, h5, h6⟩)
      · supp_cases hm
        exact ⟨h1, h2, h3, h4, h5, h6⟩
    | serverSession sid uid =>
      dsimp only at hm
      split_ifs at hm
      · cases hgf : st.proto.getFile uid with
        | none =>
          rw [hgf] at hm
          supp_cases hm
          exact ⟨h1, h2, h3, h4, h5, h6⟩
        | some f =>
          rw [hgf] at hm
          cases hgs : st.proto.getServer sid with
          | some _ =>
            rw [hgs] at hm
            supp_cases hm
            exact ⟨h1, h2, h3, h4, h5, h6⟩
          | none =>
            rw [hgs] at hm
            supp_cases hm
            have hm' := fpakeOnInput_preserves_meta 0 (.newSession sid f.rw) st.pake
            exact ⟨h1, h2, h3, hm'.1.trans h4, hm'.2.1.trans h5, hm'.2.2.trans h6⟩
      · supp_cases hm
        exact ⟨h1, h2, h3, h4, h5, h6⟩
    | clientSession sid uid pw =>
      dsimp only at hm
      split_ifs at hm
      · cases hgc : st.proto.getClient sid <;>
          (rw [hgc] at hm
           supp_cases hm
           exact ⟨h1, h2, h3, h4, h5, h6⟩)
      · supp_cases hm
        exact ⟨h1, h2, h3, h4, h5, h6⟩
    | poll sid =>
      dsimp only at hm
      split_ifs at hm <;>
        (supp_cases hm
         exact ⟨h1, h2, h3, h4, h5, h6⟩)

/-- `realLocalStepOuterNet` preserves `RealLocalInv κ C`. -/
theorem realLocalStepOuterNet_preserves_inv (outLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (nq : PAKEtoAPAKENetQ) (st : RealLocalState) (hinv : RealLocalInv κ C st)
    (r : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR) (st' : RealLocalState)
    (hm : (r, st') ∈ (realLocalStepOuterNet outLen κ C nq st).support) :
    RealLocalInv κ C st' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hinv
  cases nq <;> dsimp only [realLocalStepOuterNet] at hm
  · supp_cases hm
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · split_ifs at hm <;>
      (supp_cases hm
       exact ⟨h1, h2, h3, h4, h5, h6⟩)
  · split_ifs at hm
    · supp_cases hm
      exact ⟨h1, h2, h3, h4, h5, h6⟩
    · cases hcl : st.proto.getClient _ with
      | none =>
        rw [hcl] at hm
        supp_cases hm
        exact ⟨h1, h2, h3, h4, h5, h6⟩
      | some cl =>
        rw [hcl] at hm
        dsimp only at hm
        cases hs : cl.salt with
        | some _ =>
          rw [hs] at hm
          supp_cases hm
          exact ⟨h1, h2, h3, h4, h5, h6⟩
        | none =>
          rw [hs] at hm
          supp_cases hm
          refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
          · exact (fpakeOnInput_preserves_meta 1 _ st.pake).1.trans h4
          · exact (fpakeOnInput_preserves_meta 1 _ st.pake).2.1.trans h5
          · exact (fpakeOnInput_preserves_meta 1 _ st.pake).2.2.trans h6
  · split_ifs at hm
    · supp_cases hm
      exact ⟨h1, h2, h3, h4, h5, h6⟩
    · cases hgs : st.proto.getServer _ <;>
        (rw [hgs] at hm
         supp_cases hm
         exact ⟨h1, h2, h3, h4, h5, h6⟩)
  · split_ifs at hm
    · supp_cases hm
      exact ⟨h1, h2, h3, h4, h5, h6⟩
    · cases hgc : st.proto.getClient _ with
      | none =>
        rw [hgc] at hm
        supp_cases hm
        exact ⟨h1, h2, h3, h4, h5, h6⟩
      | some _ =>
        rw [hgc] at hm
        dsimp only at hm
        split_ifs at hm <;>
          (supp_cases hm
           exact ⟨h1, h2, h3, h4, h5, h6⟩)
  · split_ifs at hm
    · supp_cases hm
      exact ⟨h1, h2, h3, h4, h5, h6⟩
    · cases hgc : st.proto.getClient _ with
      | none =>
        rw [hgc] at hm
        supp_cases hm
        exact ⟨h1, h2, h3, h4, h5, h6⟩
      | some _ =>
        rw [hgc] at hm
        dsimp only at hm
        split_ifs at hm
        · cases hbe : extractBundle (fpakeOnInput 1 (.poll _) st.pake).1 <;>
            (rw [hbe] at hm
             supp_cases hm
             exact ⟨h1, h2, h3, h4, h5, h6⟩)
        · supp_cases hm
          exact ⟨h1, h2, h3, h4, h5, h6⟩
  · split_ifs at hm
    · supp_cases hm
      exact ⟨h1, h2, h3, h4, h5, h6⟩
    · cases hgs : st.proto.getServer _ with
      | none =>
        rw [hgs] at hm
        supp_cases hm
        exact ⟨h1, h2, h3, h4, h5, h6⟩
      | some _ =>
        rw [hgs] at hm
        dsimp only at hm
        split_ifs at hm
        · cases hbe : extractBundle (fpakeOnInput 0 (.poll _) st.pake).1 <;>
            (rw [hbe] at hm
             supp_cases hm
             exact ⟨h1, h2, h3, h4, h5, h6⟩)
        · supp_cases hm
          exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- `realLocalStepSub` preserves `RealLocalInv κ C`. -/
theorem realLocalStepSub_preserves_inv (outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (j : Fin 2)
    (sq : RoutedNetQ 2 (pakeToApakeSubIn j) (pakeToApakeSubBackQ j))
    (st : RealLocalState) (hinv : RealLocalInv κ C st)
    (r : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR) (st' : RealLocalState)
    (hm : (r, st') ∈ (realLocalStepSub outLen keyLen kcLen κ C j sq st).support) :
    RealLocalInv κ C st' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hinv
  fin_cases j
  · rcases sq with ⟨_, _⟩ | bq
    · dsimp only [realLocalStepSub] at hm
      supp_cases hm
      exact ⟨h1, h2, h3, h4, h5, h6⟩
    · dsimp only [realLocalStepSub] at hm
      supp_cases hm
      have hm' := fpakeOnBackdoor_preserves_meta ‹_›
      exact ⟨h1, h2, h3, hm'.1.trans h4, hm'.2.1.trans h5, hm'.2.2.trans h6⟩
  · rcases sq with ⟨_, _⟩ | _
    · dsimp only [realLocalStepSub] at hm
      split_ifs at hm <;>
        (supp_cases hm
         exact ⟨h1, h2, h3, h4, h5, h6⟩)
    · dsimp only [realLocalStepSub] at hm
      supp_cases hm
      exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- `realLocalStep` preserves `RealLocalInv κ C`. -/
theorem realLocalStep_preserves_inv (allowEnvCompromise : Bool)
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × APAKEInput) ⊕ RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
    (st : RealLocalState) (hinv : RealLocalInv κ C st)
    (r : PAKEtoAPAKELocalExecSpec q) (st' : RealLocalState)
    (hm : (r, st') ∈
      (realLocalStep allowEnvCompromise saltLen outLen keyLen kcLen κ C q st).support) :
    RealLocalInv κ C st' := by
  rcases q with ⟨i, x⟩ | ⟨⟨_, _⟩ | ⟨nq | ⟨j, sq⟩⟩⟩
  · exact realLocalStepParty_preserves_inv allowEnvCompromise saltLen outLen κ C i x st hinv r st'
      hm
  · dsimp only [realLocalStep] at hm
    supp_cases hm
    exact hinv
  · exact realLocalStepOuterNet_preserves_inv outLen κ C nq st hinv r st' hm
  · exact realLocalStepSub_preserves_inv outLen keyLen kcLen κ C j sq st hinv r st' hm

/-! ### 2. Packing `RealLocalState` into the composed local-RO machine -/

/-- Dependent subroutine state family for `(fpakeBundle, froBits)`. -/
abbrev realLocalSubState (outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :=
  (j : Fin 2) → (corruptRouter C (pakeToApakeSubProtocols outLen keyLen kcLen j κ C)).State

/-- Pack `(pake, ro)` into the dependent subroutine state family. -/
@[expose] def realLocalSubPack (outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (pake : PAKEState PAKEKeyBundle) (ro : List (PAKEtoAPAKEHashQuery × List Bool)) :
    realLocalSubState outLen keyLen kcLen κ C
  | 0 => pake
  | 1 => ({ secParam := κ, cache := ro } : RandomOracleState PAKEtoAPAKEHashQuery (List Bool))

private theorem update_realLocalSubPack_zero (outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (pake pake' : PAKEState PAKEKeyBundle)
    (ro : List (PAKEtoAPAKEHashQuery × List Bool)) :
    Function.update (realLocalSubPack outLen keyLen kcLen κ C pake ro) 0 pake' =
      realLocalSubPack outLen keyLen kcLen κ C pake' ro := by
  funext j
  fin_cases j <;> rfl

private theorem update_realLocalSubPack_one (outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (pake : PAKEState PAKEKeyBundle)
    (ro ro' : List (PAKEtoAPAKEHashQuery × List Bool)) :
    Function.update (realLocalSubPack outLen keyLen kcLen κ C pake ro) 1
        ({ secParam := κ, cache := ro' } : RandomOracleState PAKEtoAPAKEHashQuery (List Bool)) =
      realLocalSubPack outLen keyLen kcLen κ C pake ro' := by
  funext j
  fin_cases j <;> rfl

/-- Composed local-RO protocol machine routed through `corruptRouter C`. -/
abbrev realLocalMachine (allowEnvCompromise : Bool)
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    Machine OracleSpec.empty PAKEtoAPAKELocalExecSpec :=
  corruptRouter C (composeHetFamily (pakeToApakeLocalHybrid allowEnvCompromise saltLen)
    (pakeToApakeSubProtocols outLen keyLen kcLen) κ C)

/-- Embed flat `RealLocalState` into the composed `realLocalMachine` state. -/
@[expose] def realLocalPack (allowEnvCompromise : Bool)
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (st : RealLocalState) :
    (realLocalMachine allowEnvCompromise saltLen outLen keyLen kcLen κ C).State :=
  (st.proto, realLocalSubPack outLen keyLen kcLen κ C st.pake st.ro)

private theorem eval_evalRandomOracle_froBits (outLen : ℕ → ℕ) (κ : ℕ)
    (hq : PAKEtoAPAKEHashQuery) (ro : List (PAKEtoAPAKEHashQuery × List Bool)) :
    ((evalRandomOracle (fun k (_ : PAKEtoAPAKEHashQuery) => BitString.uniformBits (outLen k))
        hq).run { secParam := κ, cache := ro }).eval =
      (memoize (fun _ => BitString.uniformList (outLen κ)) hq ro).map fun (v, ro') =>
        (v, ({ secParam := κ, cache := ro' } :
          RandomOracleState PAKEtoAPAKEHashQuery (List Bool))) := by
  unfold evalRandomOracle memoize
  cases h : ro.lookup hq with
  | some v =>
    simp only [StateT.run, h, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    change PMF.pure _ = (PMF.pure (v, ro)).map _
    rw [PMF.pure_map]
  | none =>
    simp only [StateT.run, h, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_uniformBits,
      PMF.bind_bind, PMF.pure_bind]
    change (BitString.uniformList (outLen κ)).bind _ =
      ((BitString.uniformList (outLen κ)).bind fun value =>
        PMF.pure (value, (hq, value) :: ro)).map _
    rw [PMF.map_bind]
    congr 1
    funext value
    rw [PMF.pure_map]

private theorem hetRouter_pake_party {outLen keyLen kcLen : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) (x : PAKEInput) (pake : PAKEState PAKEKeyBundle)
    (ro : List (PAKEtoAPAKEHashQuery × List Bool)) :
    ((hetSessionRouter C fun j => pakeToApakeSubProtocols outLen keyLen kcLen j κ C).handle
        ⟨0, .inl (i, x)⟩).run (realLocalSubPack outLen keyLen kcLen κ C pake ro) =
      pure ((fpakeOnInput i x pake).1,
        realLocalSubPack outLen keyLen kcLen κ C (fpakeOnInput i x pake).2 ro) := by
  erw [SSP.parFinDep_handle]
  change (fun y : Option (PAKEOutput PAKEKeyBundle) × PAKEState PAKEKeyBundle =>
      (y.1, Function.update (realLocalSubPack outLen keyLen kcLen κ C pake ro) 0 y.2)) <$>
    ((corruptRouter C ((fpakeBundle keyLen kcLen).toProtocol κ C)).handle
      (.inl (i, x))).run pake = _
  rw [corruptRouter_handle_inl_of_notMem C _ hi]
  change (fun y : Option (PAKEOutput PAKEKeyBundle) × PAKEState PAKEKeyBundle =>
      (y.1, Function.update (realLocalSubPack outLen keyLen kcLen κ C pake ro) 0 y.2)) <$>
    ProbOracleComp.sample (pure (fpakeOnInput i x pake)) = _
  rw [ProbOracleComp.sample_pure, map_pure, update_realLocalSubPack_zero]

private theorem hetRouter_ro_party {outLen keyLen kcLen : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) (hq : PAKEtoAPAKEHashQuery) (pake : PAKEState PAKEKeyBundle)
    (ro : List (PAKEtoAPAKEHashQuery × List Bool)) :
    Machine.closeEval (((hetSessionRouter C fun j =>
        pakeToApakeSubProtocols outLen keyLen kcLen j κ C).handle
        ⟨1, .inl (i, hq)⟩).run (realLocalSubPack outLen keyLen kcLen κ C pake ro)) =
      (memoize (fun _ => BitString.uniformList (outLen κ)) hq ro).map fun (v, ro') =>
        (some v, realLocalSubPack outLen keyLen kcLen κ C pake ro') := by
  erw [SSP.parFinDep_handle]
  change Machine.closeEval ((fun y : Option (List Bool) ×
        RandomOracleState PAKEtoAPAKEHashQuery (List Bool) =>
      (y.1, Function.update (realLocalSubPack outLen keyLen kcLen κ C pake ro) 1 y.2)) <$>
    ((corruptRouter C ((froBits outLen).toProtocol κ C)).handle (.inl (i, hq))).run
      { secParam := κ, cache := ro }) = _
  rw [corruptRouter_handle_inl_of_notMem C _ hi]
  erw [Machine.closeEval_map]
  change PMF.map _ (Machine.closeEval (ProbOracleComp.sample ((do
      let v ← evalRandomOracle (fun k _ => BitString.uniformBits (outLen k)) hq
      return some v).run { secParam := κ, cache := ro }))) = _
  rw [Machine.closeEval_sample, StateT.run_bind, ProbComp.eval_bind,
    eval_evalRandomOracle_froBits, PMF.map_bind, PMF.bind_map]
  congr 1
  funext ⟨v, ro'⟩
  simp only [Function.comp_def, StateT.run_pure, ProbComp.eval_pure, PMF.map, PMF.pure_bind,
    update_realLocalSubPack_one]
  rfl

private theorem liftHetMultiParty_sample {m n : ℕ} {SubIn SubOut NQ NR : Fin m → Type} {α : Type}
    (p : ProbComp α) :
    liftHetMultiParty (NQ := NQ) (NR := NR)
        (ProbOracleComp.sample (spec := hetMultiPartySpec m n SubIn SubOut) p) =
      ProbOracleComp.sample p := by
  dsimp only [liftHetMultiParty]
  induction p using OracleComp.induction with
  | pure a => rfl
  | query_bind d cont ih =>
    have hq : ProbOracleComp.sample
        (spec := SSP.depSessionSpec fun j => protocolSpec n (SubIn j) (SubOut j) (NQ j) (NR j))
        (OracleComp.query d) = OracleComp.query (Sum.inl d) := OracleComp.substitute_query _ _
    have hq' : ProbOracleComp.sample
        (spec := hetMultiPartySpec m n SubIn SubOut)
        (OracleComp.query d) = OracleComp.query (Sum.inl d) := OracleComp.substitute_query _ _
    rw [ProbOracleComp.sample_freeMBind, ProbOracleComp.sample_freeMBind, hq, hq']
    simp only [PFunctor.FreeM.bind_eq_bind]
    exact congrArg (OracleComp.query (Sum.inl d) >>= ·) (funext ih)

private theorem fpakeOnInput_poll_snd (i : Fin 2) (sid : PAKESessionId)
    (p : PAKEState PAKEKeyBundle) :
    (fpakeOnInput i (.poll sid) p).2 = p := by
  dsimp only [fpakeOnInput]
  split_ifs
  · rfl
  · cases p.getRecord i sid <;> rfl

private theorem realLocalMachine_handle_pure_inl (allowEnvCompromise : Bool)
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (st : RealLocalState)
    {i : Fin 2} (hi : i ∉ C) {x : APAKEInput} {r : Option (APAKEOutput (List Bool))}
    {p' : PAKEtoAPAKEState}
    (hp : ((pakeToApakeLocalHybrid allowEnvCompromise saltLen κ C).handle (.inl (i, x))).run
        st.proto = pure (r, p')) :
    Machine.closeEval
        (((realLocalMachine allowEnvCompromise saltLen outLen keyLen kcLen κ C).handle
          (.inl (i, x))).run
          (realLocalPack allowEnvCompromise saltLen outLen keyLen kcLen κ C st)) =
      PMF.pure (r, realLocalPack allowEnvCompromise saltLen outLen keyLen kcLen κ C
        { st with proto := p' }) := by
  let R := hetSessionRouter C fun j => pakeToApakeSubProtocols outLen keyLen kcLen j κ C
  let W := pkgMultiHybridWrap
    (NQ := fun j => RoutedNetQ 2 (pakeToApakeSubIn j) (pakeToApakeSubBackQ j))
    (hetReplyPkg 2 pakeToApakeSubOut pakeToApakeSubBackR).inj
    (pakeToApakeLocalHybrid allowEnvCompromise saltLen κ C)
  change Machine.closeEval (((corruptRouter C (W.comp R)).handle (.inl (i, x))).run
      (st.proto, realLocalSubPack outLen keyLen kcLen κ C st.pake st.ro)) = _
  rw [corruptRouter_handle_inl_of_notMem C _ hi]
  erw [Machine.closeEval_comp_handle W R]
  have hw : (W.handle (.inl (i, x))).run st.proto = pure (r, p') := by
    change liftHetMultiParty (((pakeToApakeLocalHybrid allowEnvCompromise saltLen κ C).handle
      (.inl (i, x))).run st.proto) = _
    rw [hp]
    rfl
  rw [hw]
  erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  rfl

private theorem realLocalMachine_handle_outer_reduce (allowEnvCompromise : Bool)
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (st : RealLocalState)
    (nq : PAKEtoAPAKENetQ) :
    let R := hetSessionRouter C fun j => pakeToApakeSubProtocols outLen keyLen kcLen j κ C
    Machine.closeEval
        (((realLocalMachine allowEnvCompromise saltLen outLen keyLen kcLen κ C).handle
          (.inr (.inr (.outer nq)))).run
          (realLocalPack allowEnvCompromise saltLen outLen keyLen kcLen κ C st)) =
      PMF.map (fun p => (Sum.inr p.1, p.2))
        (PMF.map (Equiv.prodAssoc _ _ _)
          (Machine.closeEval
            (R.runFrom
              (liftHetMultiParty
                (Prod.map Sum.inl id <$>
                  ((pakeToApakeLocalHybrid allowEnvCompromise saltLen κ C).handle
                    (.inr nq)).run st.proto))
              (realLocalSubPack outLen keyLen kcLen κ C st.pake st.ro)))) := by
  let R := hetSessionRouter C fun j => pakeToApakeSubProtocols outLen keyLen kcLen j κ C
  let W := pkgMultiHybridWrap
    (NQ := fun j => RoutedNetQ 2 (pakeToApakeSubIn j) (pakeToApakeSubBackQ j))
    (hetReplyPkg 2 pakeToApakeSubOut pakeToApakeSubBackR).inj
    (pakeToApakeLocalHybrid allowEnvCompromise saltLen κ C)
  dsimp only
  change Machine.closeEval (((corruptRouter C (W.comp R)).handle
      (.inr (.inr (.outer nq)))).run
      (st.proto, realLocalSubPack outLen keyLen kcLen κ C st.pake st.ro)) = _
  rw [corruptRouter_handle_inr_inr]
  erw [StateT.run_map, Machine.closeEval_map, Machine.closeEval_comp_handle W R]
  have hw : (W.handle (.inr (.outer nq))).run st.proto =
      liftHetMultiParty (Prod.map Sum.inl id <$>
        ((pakeToApakeLocalHybrid allowEnvCompromise saltLen κ C).handle (.inr nq)).run st.proto) :=
    congrArg liftHetMultiParty (StateT.run_map Sum.inl _ st.proto)
  rw [hw]
  rfl

private theorem realLocalMachine_handle_pure_outer (allowEnvCompromise : Bool)
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (st : RealLocalState)
    {nq : PAKEtoAPAKENetQ} {nr : PAKEtoAPAKENetR} {p' : PAKEtoAPAKEState}
    (hp : ((pakeToApakeLocalHybrid allowEnvCompromise saltLen κ C).handle (.inr nq)).run st.proto =
      pure (nr, p')) :
    Machine.closeEval
        (((realLocalMachine allowEnvCompromise saltLen outLen keyLen kcLen κ C).handle
          (.inr (.inr (.outer nq)))).run
          (realLocalPack allowEnvCompromise saltLen outLen keyLen kcLen κ C st)) =
      PMF.pure (.inr (.inl nr),
        realLocalPack allowEnvCompromise saltLen outLen keyLen kcLen κ C
          { st with proto := p' }) := by
  rw [realLocalMachine_handle_outer_reduce, hp]
  erw [map_pure, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map, PMF.pure_map]
  rfl

private theorem realLocalMachine_handle_poll_outer (allowEnvCompromise : Bool)
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (st : RealLocalState)
    {p : Fin 2} (hp : p ∉ C) (sid : PAKESessionId) {nq : PAKEtoAPAKENetQ}
    (cont : Option (PAKEOutput PAKEKeyBundle) → PAKEtoAPAKENetR × PAKEtoAPAKEState)
    (hcore : ((pakeToApakeLocalHybrid allowEnvCompromise saltLen κ C).handle (.inr nq)).run
        st.proto =
      (ProbOracleComp.query
          (spec := hetMultiPartySpec 2 2 pakeToApakeSubIn pakeToApakeSubOut) ⟨0, p, .poll sid⟩ >>=
        fun out => pure (cont out))) :
    let res := cont (fpakeOnInput p (.poll sid) st.pake).1
    Machine.closeEval
        (((realLocalMachine allowEnvCompromise saltLen outLen keyLen kcLen κ C).handle
          (.inr (.inr (.outer nq)))).run
          (realLocalPack allowEnvCompromise saltLen outLen keyLen kcLen κ C st)) =
      PMF.pure (.inr (.inl res.1),
        realLocalPack allowEnvCompromise saltLen outLen keyLen kcLen κ C
          { st with proto := res.2 }) := by
  dsimp only
  rw [realLocalMachine_handle_outer_reduce, hcore]
  erw [map_bind, liftHetMultiParty_bind, liftHetMultiParty_query_inr,
    Machine.runFrom_bind, Machine.runFrom_query,
    hetRouter_pake_party (outLen := outLen) (keyLen := keyLen) (kcLen := kcLen) hp, pure_bind]
  dsimp only
  rw [fpakeOnInput_poll_snd]
  erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map, PMF.pure_map]
  rfl

/-- `storePwdFile` party-port handle agreement between `realLocalMachine` and `realLocalStepParty`.
-/
theorem realLocalMachine_handle_storePwdFile_eq (allowEnvCompromise : Bool)
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {i : Fin 2} (hi : i ∉ C) (uid : APAKEUserId) (pw : List Bool) (st : RealLocalState) :
    Machine.closeEval (((realLocalMachine allowEnvCompromise saltLen outLen keyLen kcLen κ C).handle
        (.inl (i, .storePwdFile uid pw))).run
        (realLocalPack allowEnvCompromise saltLen outLen keyLen kcLen κ C st)) =
      (realLocalStepParty allowEnvCompromise saltLen outLen κ C i (.storePwdFile uid pw) st).map
        fun (r, st') =>
          (r, realLocalPack allowEnvCompromise saltLen outLen keyLen kcLen κ C st') := by
  let R := hetSessionRouter C fun j => pakeToApakeSubProtocols outLen keyLen kcLen j κ C
  let W := pkgMultiHybridWrap
    (NQ := fun j => RoutedNetQ 2 (pakeToApakeSubIn j) (pakeToApakeSubBackQ j))
    (hetReplyPkg 2 pakeToApakeSubOut pakeToApakeSubBackR).inj
    (pakeToApakeLocalHybrid allowEnvCompromise saltLen κ C)
  dsimp only [realLocalStepParty]
  rw [ite_eq_right hi]
  cases hfile : st.proto.getFile uid with
  | some _ =>
    dsimp only
    rw [PMF.pure_map]
    refine realLocalMachine_handle_pure_inl _ _ _ _ _ _ _ _ hi ?_
    simp only [pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run, hi, ↓reduceIte, hfile]
  | none =>
    dsimp only
    change Machine.closeEval (((corruptRouter C (W.comp R)).handle
        (.inl (i, .storePwdFile uid pw))).run
        (st.proto, realLocalSubPack outLen keyLen kcLen κ C st.pake st.ro)) = _
    rw [corruptRouter_handle_inl_of_notMem C _ hi]
    erw [Machine.closeEval_comp_handle W R]
    have hcore : ((pakeToApakeLocalHybrid allowEnvCompromise saltLen κ C).handle
        (.inl (i, .storePwdFile uid pw))).run st.proto =
        (do
          let salt ← ProbOracleComp.sample (BitString.uniformBits (saltLen κ))
          let rw ← (·.getD []) <$> ProbOracleComp.query
            (spec := hetMultiPartySpec 2 2 pakeToApakeSubIn pakeToApakeSubOut)
            ⟨1, i, { uid := uid, salt := salt, pw := pw }⟩
          pure ((none : Option (APAKEOutput (List Bool))),
            st.proto.setFile uid
              { salt := salt, rw := rw, compromised := st.proto.serverCorrupt })) := by
      simp only [pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run, hi, ↓reduceIte, hfile]
    change PMF.map _ (Machine.closeEval (R.runFrom (liftHetMultiParty
        (((pakeToApakeLocalHybrid allowEnvCompromise saltLen κ C).handle
          (.inl (i, .storePwdFile uid pw))).run st.proto)) _)) = _
    rw [hcore, liftHetMultiParty_bind, liftHetMultiParty_sample]
    erw [Machine.runFrom_sample_bind, Machine.closeEval_bind, Machine.closeEval_sample,
      BitString.eval_uniformBits, PMF.map_bind, PMF.map_bind]
    congr 1
    funext salt
    rw [bind_map_left, liftHetMultiParty_bind]
    erw [liftHetMultiParty_query_inr, Machine.runFrom_bind, Machine.runFrom_query,
      Machine.closeEval_bind]
    have hro := hetRouter_ro_party (outLen := outLen) (keyLen := keyLen) (kcLen := kcLen)
      (κ := κ) hi { uid := uid, salt := salt, pw := pw } st.pake st.ro
    change PMF.map _ ((Machine.closeEval ((R.handle ⟨1, .inl (i, _)⟩).run _)).bind _) = _
    rw [hro]
    erw [PMF.bind_map, PMF.map_bind, PMF.map_comp]
    congr 1
    funext ⟨rw, ro'⟩
    dsimp only [Function.comp_def, Option.getD_some]
    change PMF.map (Equiv.prodAssoc _ _ _) (Machine.closeEval (R.runFrom (pure _) _)) = _
    erw [Machine.runFrom_pure, Machine.closeEval_pure]
    simp only [PMF.pure_map, Equiv.prodAssoc_apply, realLocalPack]
    rfl

/-- Party-port handle agreement between `realLocalMachine` and `realLocalStepParty`. -/
theorem realLocalMachine_handle_party_eq (allowEnvCompromise : Bool)
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : APAKEInput) (st : RealLocalState) :
    Machine.closeEval (((realLocalMachine allowEnvCompromise saltLen outLen keyLen kcLen κ C).handle
        (.inl (i, x))).run (realLocalPack allowEnvCompromise saltLen outLen keyLen kcLen κ C st)) =
      (realLocalStepParty allowEnvCompromise saltLen outLen κ C i x st).map fun (r, st') =>
        (r, realLocalPack allowEnvCompromise saltLen outLen keyLen kcLen κ C st') := by
  let R := hetSessionRouter C fun j => pakeToApakeSubProtocols outLen keyLen kcLen j κ C
  let W := pkgMultiHybridWrap
    (NQ := fun j => RoutedNetQ 2 (pakeToApakeSubIn j) (pakeToApakeSubBackQ j))
    (hetReplyPkg 2 pakeToApakeSubOut pakeToApakeSubBackR).inj
    (pakeToApakeLocalHybrid allowEnvCompromise saltLen κ C)
  by_cases hi : i ∈ C
  · dsimp only [realLocalStepParty]
    rw [ite_eq_left hi, PMF.pure_map]
    change Machine.closeEval (((corruptRouter C (W.comp R)).handle (.inl (i, x))).run _) = _
    rw [corruptRouter_handle_inl_of_mem C _ hi]
    exact Machine.closeEval_pure _
  · cases x with
    | storePwdFile uid pw =>
      exact realLocalMachine_handle_storePwdFile_eq allowEnvCompromise saltLen outLen keyLen kcLen
        κ C hi uid pw st
    | compromiseFile uid =>
      dsimp only [realLocalStepParty]
      rw [ite_eq_right hi]
      cases hc : (allowEnvCompromise && decide (i = 0))
      · simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_map]
        refine realLocalMachine_handle_pure_inl _ _ _ _ _ _ _ _ hi ?_
        simp only [pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run, hi, hc,
          Bool.false_eq_true, ↓reduceIte]
      · cases hfile : st.proto.getFile uid <;>
          (simp only [↓reduceIte, PMF.pure_map]
           refine realLocalMachine_handle_pure_inl _ _ _ _ _ _ _ _ hi ?_
           simp only [pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run, hi, hc, ↓reduceIte,
             hfile])
    | serverSession sid uid =>
      dsimp only [realLocalStepParty]
      rw [ite_eq_right hi]
      by_cases hi0 : i = 0
      · subst hi0
        simp only [↓reduceIte]
        cases hfile : st.proto.getFile uid with
        | none =>
          simp only [PMF.pure_map]
          refine realLocalMachine_handle_pure_inl _ _ _ _ _ _ _ _ hi ?_
          simp only [pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run, hi, ↓reduceIte, hfile]
        | some f =>
          cases hsv : st.proto.getServer sid with
          | some _ =>
            simp only [PMF.pure_map]
            refine realLocalMachine_handle_pure_inl _ _ _ _ _ _ _ _ hi ?_
            simp only [pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run, hi, ↓reduceIte, hfile,
              hsv]
          | none =>
            simp only [PMF.pure_map]
            change Machine.closeEval (((corruptRouter C (W.comp R)).handle
                (.inl (0, .serverSession sid uid))).run
                (st.proto, realLocalSubPack outLen keyLen kcLen κ C st.pake st.ro)) = _
            rw [corruptRouter_handle_inl_of_notMem C _ hi]
            erw [Machine.closeEval_comp_handle W R]
            have hcore : ((pakeToApakeLocalHybrid allowEnvCompromise saltLen κ C).handle
                (.inl (0, .serverSession sid uid))).run st.proto =
                (ProbOracleComp.query
                    (spec := hetMultiPartySpec 2 2 pakeToApakeSubIn pakeToApakeSubOut)
                    ⟨0, 0, .newSession sid f.rw⟩ >>= fun _ =>
                  pure ((none : Option (APAKEOutput (List Bool))),
                    st.proto.setServer sid { uid := uid, salt := f.salt })) := by
              simp only [pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run, hi, ↓reduceIte, hfile,
                hsv]
              rfl
            change PMF.map _ (Machine.closeEval (R.runFrom (liftHetMultiParty
                (((pakeToApakeLocalHybrid allowEnvCompromise saltLen κ C).handle
                  (.inl (0, .serverSession sid uid))).run st.proto)) _)) = _
            rw [hcore]
            erw [liftHetMultiParty_bind, liftHetMultiParty_query_inr, Machine.runFrom_bind,
              Machine.runFrom_query,
              hetRouter_pake_party (outLen := outLen) (keyLen := keyLen) (kcLen := kcLen) hi,
              pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
            rfl
      · simp only [hi0, ↓reduceIte, PMF.pure_map]
        refine realLocalMachine_handle_pure_inl _ _ _ _ _ _ _ _ hi ?_
        simp only [pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run, hi, hi0, ↓reduceIte]
    | clientSession sid uid pw =>
      dsimp only [realLocalStepParty]
      rw [ite_eq_right hi]
      by_cases hi1 : i = 1
      · subst hi1
        cases hcl : st.proto.getClient sid <;>
          (simp only [↓reduceIte, PMF.pure_map]
           refine realLocalMachine_handle_pure_inl _ _ _ _ _ _ _ _ hi ?_
           simp only [pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run, hi, ↓reduceIte, hcl])
      · simp only [hi1, ↓reduceIte, PMF.pure_map]
        refine realLocalMachine_handle_pure_inl _ _ _ _ _ _ _ _ hi ?_
        simp only [pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run, hi, hi1, ↓reduceIte]
    | poll sid =>
      dsimp only [realLocalStepParty]
      rw [ite_eq_right hi]
      by_cases hi0 : i = 0 <;>
        (simp only [hi0, ↓reduceIte, PMF.pure_map]
         refine realLocalMachine_handle_pure_inl _ _ _ _ _ _ _ _ hi ?_
         simp only [pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run, hi, ↓reduceIte]
         simp only [hi0, ↓reduceIte])

/-- `deliverSalt` outer-network handle agreement between `realLocalMachine` and
`realLocalStepOuterNet`. -/
theorem realLocalMachine_handle_deliverSalt_eq (allowEnvCompromise : Bool)
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sid : PAKESessionId) (salt : List Bool) (st : RealLocalState) :
    Machine.closeEval (((realLocalMachine allowEnvCompromise saltLen outLen keyLen kcLen κ C).handle
        (.inr (.inr (.outer (.deliverSalt sid salt))))).run
        (realLocalPack allowEnvCompromise saltLen outLen keyLen kcLen κ C st)) =
      (realLocalStepOuterNet outLen κ C (.deliverSalt sid salt) st).map fun (r, st') =>
        (r, realLocalPack allowEnvCompromise saltLen outLen keyLen kcLen κ C st') := by
  let R := hetSessionRouter C fun j => pakeToApakeSubProtocols outLen keyLen kcLen j κ C
  let W := pkgMultiHybridWrap
    (NQ := fun j => RoutedNetQ 2 (pakeToApakeSubIn j) (pakeToApakeSubBackQ j))
    (hetReplyPkg 2 pakeToApakeSubOut pakeToApakeSubBackR).inj
    (pakeToApakeLocalHybrid allowEnvCompromise saltLen κ C)
  dsimp only [realLocalStepOuterNet]
  by_cases h1c : (1 : Fin 2) ∈ C
  · simp only [h1c, ↓reduceIte, PMF.pure_map]
    refine realLocalMachine_handle_pure_outer _ _ _ _ _ _ _ _ ?_
    simp only [pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run, h1c, ↓reduceIte]
  · simp only [h1c, ↓reduceIte]
    cases hcl : st.proto.getClient sid with
    | none =>
      dsimp only
      rw [PMF.pure_map]
      refine realLocalMachine_handle_pure_outer _ _ _ _ _ _ _ _ ?_
      simp only [pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run, h1c, ↓reduceIte, hcl]
    | some r =>
      dsimp only
      cases hs : r.salt with
      | some _ =>
        dsimp only
        rw [PMF.pure_map]
        refine realLocalMachine_handle_pure_outer _ _ _ _ _ _ _ _ ?_
        simp only [pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run, h1c, ↓reduceIte, hcl, hs]
      | none =>
        dsimp only
        change Machine.closeEval (((corruptRouter C (W.comp R)).handle
            (.inr (.inr (.outer (.deliverSalt sid salt))))).run
            (st.proto, realLocalSubPack outLen keyLen kcLen κ C st.pake st.ro)) = _
        rw [corruptRouter_handle_inr_inr]
        erw [StateT.run_map, Machine.closeEval_map, Machine.closeEval_comp_handle W R]
        have hcore : ((pakeToApakeLocalHybrid allowEnvCompromise saltLen κ C).handle
            (.inr (.deliverSalt sid salt))).run st.proto =
            (do
              let rw ← (·.getD []) <$> ProbOracleComp.query
                (spec := hetMultiPartySpec 2 2 pakeToApakeSubIn pakeToApakeSubOut)
                ⟨1, 1, { uid := r.uid, salt := salt, pw := r.pw }⟩
              let _ ← ProbOracleComp.query
                (spec := hetMultiPartySpec 2 2 pakeToApakeSubIn pakeToApakeSubOut)
                ⟨0, 1, .newSession sid rw⟩
              pure (PAKEtoAPAKENetR.ack true,
                st.proto.setClient sid { r with salt := some salt })) := by
          simp only [pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run, h1c, ↓reduceIte, hcl, hs]
          rfl
        have hw : (W.handle (.inr (.outer (.deliverSalt sid salt)))).run st.proto =
            liftHetMultiParty (Prod.map Sum.inl id <$>
              ((pakeToApakeLocalHybrid allowEnvCompromise saltLen κ C).handle
                (.inr (.deliverSalt sid salt))).run st.proto) :=
          congrArg liftHetMultiParty (StateT.run_map Sum.inl _ st.proto)
        rw [hw, hcore, map_bind, bind_map_left, liftHetMultiParty_bind]
        erw [liftHetMultiParty_query_inr, Machine.runFrom_bind, Machine.runFrom_query,
          Machine.closeEval_bind]
        have hro := hetRouter_ro_party (outLen := outLen) (keyLen := keyLen) (kcLen := kcLen)
          (κ := κ) h1c { uid := r.uid, salt := salt, pw := r.pw } st.pake st.ro
        change PMF.map _ (PMF.map _ ((Machine.closeEval ((R.handle ⟨1, .inl (1, _)⟩).run _)).bind
          _)) = _
        rw [hro]
        erw [PMF.bind_map, PMF.map_comp, PMF.map_bind, PMF.map_comp]
        change PMF.bind (memoize _ _ st.ro) _ = PMF.bind (memoize _ _ st.ro) _
        congr 1
        funext ⟨rw, ro'⟩
        dsimp only [Function.comp, Option.getD_some]
        erw [map_bind, liftHetMultiParty_bind, liftHetMultiParty_query_inr,
          Machine.runFrom_bind, Machine.runFrom_query,
          hetRouter_pake_party (outLen := outLen) (keyLen := keyLen) (kcLen := kcLen) h1c,
          pure_bind]
        dsimp only
        change PMF.map _ (Machine.closeEval (R.runFrom (pure _) _)) = _
        erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
        rfl

private theorem realLocalMachine_handle_confirm_dispatch {α : Type} (allowEnvCompromise : Bool)
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (st : RealLocalState)
    (p : Fin 2) (sid : PAKESessionId) {nq : PAKEtoAPAKENetQ} (opt : Option α)
    (guard : α → Bool) (mkProto : α → PAKEKeyBundle → PAKEtoAPAKEState)
    (hcore : ((pakeToApakeLocalHybrid allowEnvCompromise saltLen κ C).handle (.inr nq)).run
        st.proto =
      if p ∈ C then pure (PAKEtoAPAKENetR.ack false, st.proto)
      else match opt with
        | some r =>
          if guard r then
            ProbOracleComp.query
                (spec := hetMultiPartySpec 2 2 pakeToApakeSubIn pakeToApakeSubOut)
                ⟨0, p, .poll sid⟩ >>= fun out =>
              match extractBundle out with
              | some b => pure (PAKEtoAPAKENetR.ack true, mkProto r b)
              | none => pure (PAKEtoAPAKENetR.ack false, st.proto)
          else pure (PAKEtoAPAKENetR.ack false, st.proto)
        | none => pure (PAKEtoAPAKENetR.ack false, st.proto)) :
    Machine.closeEval
        (((realLocalMachine allowEnvCompromise saltLen outLen keyLen kcLen κ C).handle
          (.inr (.inr (.outer nq)))).run
          (realLocalPack allowEnvCompromise saltLen outLen keyLen kcLen κ C st)) =
      (if p ∈ C then
          PMF.pure ((.inr (.inl (.ack false)) :
            RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR), st)
        else match (generalizing := false) opt with
          | some r =>
            if guard r then
              match extractBundle (fpakeOnInput p (.poll sid) st.pake).1 with
              | some b =>
                PMF.pure ((.inr (.inl (.ack true)) :
                  RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR),
                  { st with proto := mkProto r b })
              | none =>
                PMF.pure ((.inr (.inl (.ack false)) :
                  RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR), st)
            else
              PMF.pure ((.inr (.inl (.ack false)) :
                RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR), st)
          | none =>
            PMF.pure ((.inr (.inl (.ack false)) :
              RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR), st)).map fun x =>
          (x.1, realLocalPack allowEnvCompromise saltLen outLen keyLen kcLen κ C x.2) := by
  by_cases hp : p ∈ C
  · simp only [hp, ↓reduceIte, PMF.pure_map]
    refine realLocalMachine_handle_pure_outer _ _ _ _ _ _ _ _ ?_
    simpa only [hp, ↓reduceIte] using hcore
  · simp only [hp, ↓reduceIte]
    cases opt with
    | none =>
      dsimp only
      rw [PMF.pure_map]
      refine realLocalMachine_handle_pure_outer _ _ _ _ _ _ _ _ ?_
      simpa only [hp, ↓reduceIte] using hcore
    | some r =>
      dsimp only
      cases hg : guard r
      · simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_map]
        refine realLocalMachine_handle_pure_outer _ _ _ _ _ _ _ _ ?_
        simpa only [hp, hg, Bool.false_eq_true, ↓reduceIte] using hcore
      · simp only [↓reduceIte]
        have h := realLocalMachine_handle_poll_outer allowEnvCompromise saltLen outLen keyLen kcLen
          κ C st hp sid (nq := nq)
          (fun out => match extractBundle out with
            | some b => (.ack true, mkProto r b)
            | none => (.ack false, st.proto))
          (by
            rw [hcore]
            simp only [hp, hg, ↓reduceIte]
            congr 1
            funext out
            cases extractBundle out <;> rfl)
        dsimp only at h
        cases hbn : extractBundle (fpakeOnInput p (.poll sid) st.pake).1 <;>
          simpa only [hbn, PMF.pure_map] using h

/-- Confirmation-delivery outer-network handle agreement between `realLocalMachine` and
`realLocalStepOuterNet` (`deliverServerConfirm` and `deliverClientConfirm`). -/
theorem realLocalMachine_handle_deliverConfirm_eq (allowEnvCompromise : Bool)
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (isClient : Bool) (sid : PAKESessionId) (tag : List Bool) (st : RealLocalState) :
    let nq := cond isClient (PAKEtoAPAKENetQ.deliverServerConfirm sid tag)
              (PAKEtoAPAKENetQ.deliverClientConfirm sid tag)
    Machine.closeEval (((realLocalMachine allowEnvCompromise saltLen outLen keyLen kcLen κ C).handle
        (.inr (.inr (.outer nq)))).run
        (realLocalPack allowEnvCompromise saltLen outLen keyLen kcLen κ C st)) =
      (realLocalStepOuterNet outLen κ C nq st).map fun (r, st') =>
        (r, realLocalPack allowEnvCompromise saltLen outLen keyLen kcLen κ C st') := by
  cases isClient with
  | true =>
    dsimp only [cond, realLocalStepOuterNet]
    rw [realLocalMachine_handle_confirm_dispatch allowEnvCompromise saltLen outLen keyLen kcLen
      κ C st 1 sid (nq := .deliverServerConfirm sid tag) (st.proto.getClient sid)
      (fun r => r.salt.isSome && r.outcome.isNone)
      (fun r b => st.proto.setClient sid
        { r with outcome := some (if tag = b.kcS then .key b.key else .abort) })
      (by
        dsimp only [pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run]
        split_ifs
        · rfl
        · cases st.proto.getClient sid <;> rfl)]
    congr 1
    split_ifs
    · rfl
    · cases st.proto.getClient sid <;> rfl
  | false =>
    dsimp only [cond, realLocalStepOuterNet]
    rw [realLocalMachine_handle_confirm_dispatch allowEnvCompromise saltLen outLen keyLen kcLen
      κ C st 0 sid (nq := .deliverClientConfirm sid tag) (st.proto.getServer sid)
      (fun r => r.outcome.isNone)
      (fun r b => st.proto.setServer sid
        { r with outcome := some (if tag = b.kcC then .key b.key else .abort) })
      (by
        dsimp only [pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run]
        split_ifs
        · rfl
        · cases st.proto.getServer sid <;> rfl)]
    congr 1
    split_ifs
    · rfl
    · cases st.proto.getServer sid <;> rfl

/-- Outer-network handle agreement between `realLocalMachine` and `realLocalStepOuterNet`. -/
theorem realLocalMachine_handle_outerNet_eq (allowEnvCompromise : Bool)
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (nq : PAKEtoAPAKENetQ) (st : RealLocalState) :
    Machine.closeEval (((realLocalMachine allowEnvCompromise saltLen outLen keyLen kcLen κ C).handle
        (.inr (.inr (.outer nq)))).run
        (realLocalPack allowEnvCompromise saltLen outLen keyLen kcLen κ C st)) =
      (realLocalStepOuterNet outLen κ C nq st).map fun (r, st') =>
        (r, realLocalPack allowEnvCompromise saltLen outLen keyLen kcLen κ C st') := by
  cases nq with
  | readPwdFile uid =>
    dsimp only [realLocalStepOuterNet]
    rw [PMF.pure_map]
    refine realLocalMachine_handle_pure_outer _ _ _ _ _ _ _ _ ?_
    cases hfile : st.proto.getFile uid with
    | none => simp only [pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run, hfile]
    | some f =>
      cases hc : f.compromised <;>
        simp only [pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run, hfile, hc,
          Bool.false_eq_true, ↓reduceIte]
  | readServerSalt sid =>
    dsimp only [realLocalStepOuterNet]
    by_cases h0 : (0 : Fin 2) ∈ C
    · simp only [h0, ↓reduceIte, PMF.pure_map]
      refine realLocalMachine_handle_pure_outer _ _ _ _ _ _ _ _ ?_
      simp only [pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run, h0, ↓reduceIte]
    · simp only [h0, ↓reduceIte, PMF.pure_map]
      refine realLocalMachine_handle_pure_outer _ _ _ _ _ _ _ _ ?_
      cases hsv : st.proto.getServer sid <;>
        simp only [pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run, h0, ↓reduceIte, hsv,
          Option.map_none, Option.map_some]
  | deliverSalt sid salt =>
    exact realLocalMachine_handle_deliverSalt_eq allowEnvCompromise saltLen outLen keyLen kcLen
      κ C sid salt st
  | readServerConfirm sid =>
    dsimp only [realLocalStepOuterNet]
    by_cases h0 : (0 : Fin 2) ∈ C
    · simp only [h0, ↓reduceIte, PMF.pure_map]
      refine realLocalMachine_handle_pure_outer _ _ _ _ _ _ _ _ ?_
      simp only [pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run, h0, ↓reduceIte]
    · simp only [h0, ↓reduceIte]
      cases hsv : st.proto.getServer sid with
      | none =>
        dsimp only
        rw [PMF.pure_map]
        refine realLocalMachine_handle_pure_outer _ _ _ _ _ _ _ _ ?_
        simp only [pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run, h0, ↓reduceIte, hsv]
      | some _ =>
        dsimp only
        rw [PMF.pure_map]
        exact realLocalMachine_handle_poll_outer _ _ _ _ _ _ _ _ h0 sid
          (fun out => (.confirmTag ((extractBundle out).map PAKEKeyBundle.kcS), st.proto))
          (by
            simp only [pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run, h0, ↓reduceIte, hsv]
            rfl)
  | readClientConfirm sid =>
    dsimp only [realLocalStepOuterNet]
    by_cases h1c : (1 : Fin 2) ∈ C
    · simp only [h1c, ↓reduceIte, PMF.pure_map]
      refine realLocalMachine_handle_pure_outer _ _ _ _ _ _ _ _ ?_
      simp only [pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run, h1c, ↓reduceIte]
    · simp only [h1c, ↓reduceIte]
      cases hcl : st.proto.getClient sid with
      | none =>
        dsimp only
        rw [PMF.pure_map]
        refine realLocalMachine_handle_pure_outer _ _ _ _ _ _ _ _ ?_
        simp only [pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run, h1c, ↓reduceIte, hcl]
      | some r =>
        dsimp only
        cases hs : r.salt.isSome
        · simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_map]
          refine realLocalMachine_handle_pure_outer _ _ _ _ _ _ _ _ ?_
          simp only [pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run, h1c, ↓reduceIte, hcl, hs,
            Bool.false_eq_true]
        · simp only [↓reduceIte, PMF.pure_map]
          exact realLocalMachine_handle_poll_outer _ _ _ _ _ _ _ _ h1c sid
            (fun out => (.confirmTag ((extractBundle out).map PAKEKeyBundle.kcC), st.proto))
            (by
              simp only [pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run, h1c, ↓reduceIte, hcl,
                hs]
              rfl)
  | deliverServerConfirm sid tagS =>
    exact realLocalMachine_handle_deliverConfirm_eq allowEnvCompromise saltLen outLen keyLen kcLen
      κ C true sid tagS st
  | deliverClientConfirm sid tagC =>
    exact realLocalMachine_handle_deliverConfirm_eq allowEnvCompromise saltLen outLen keyLen kcLen
      κ C false sid tagC st

private theorem realLocalMachine_handle_sub_reduce (allowEnvCompromise : Bool)
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (j : Fin 2) (sq : RoutedNetQ 2 (pakeToApakeSubIn j) (pakeToApakeSubBackQ j))
    (st : RealLocalState) :
    let R := hetSessionRouter C fun j => pakeToApakeSubProtocols outLen keyLen kcLen j κ C
    Machine.closeEval (((realLocalMachine allowEnvCompromise saltLen outLen keyLen kcLen κ C).handle
        (.inr (.inr (.sub j sq)))).run
        (realLocalPack allowEnvCompromise saltLen outLen keyLen kcLen κ C st)) =
      (Machine.closeEval ((R.handle ⟨j, .inr sq⟩).run
          (realLocalSubPack outLen keyLen kcLen κ C st.pake st.ro))).map fun (sr, sub') =>
        (.inr (.inr ⟨j, sr⟩), (st.proto, sub')) := by
  let R := hetSessionRouter C fun j => pakeToApakeSubProtocols outLen keyLen kcLen j κ C
  let W := pkgMultiHybridWrap
    (NQ := fun j => RoutedNetQ 2 (pakeToApakeSubIn j) (pakeToApakeSubBackQ j))
    (hetReplyPkg 2 pakeToApakeSubOut pakeToApakeSubBackR).inj
    (pakeToApakeLocalHybrid allowEnvCompromise saltLen κ C)
  dsimp only
  change Machine.closeEval (((corruptRouter C (W.comp R)).handle
      (.inr (.inr (.sub j sq)))).run
      (st.proto, realLocalSubPack outLen keyLen kcLen κ C st.pake st.ro)) = _
  rw [corruptRouter_handle_inr_inr]
  erw [StateT.run_map, Machine.closeEval_map, Machine.closeEval_comp_handle W R]
  have hw : (W.handle (.inr (.sub j sq))).run st.proto =
      (fun r => (Sum.inr ⟨j, r⟩, st.proto)) <$>
        ProbOracleComp.query
          (spec := hetSessionSpec 2 pakeToApakeSubIn pakeToApakeSubOut
            (fun j => RoutedNetQ 2 (pakeToApakeSubIn j) (pakeToApakeSubBackQ j))
            (fun j => RoutedNetR (pakeToApakeSubOut j) (pakeToApakeSubBackR j)))
          ⟨j, .inr sq⟩ := by
    dsimp only [W, pkgMultiHybridWrap, hetReplyPkg, StateT.lift, StateT.run]
    rw [bind_map_left]
    rfl
  rw [hw]
  erw [Machine.runFrom_map, Machine.runFrom_query, Machine.closeEval_map]
  change PMF.map _ (PMF.map _ (PMF.map _ _)) = _
  erw [PMF.map_comp, PMF.map_comp]
  rfl

private theorem hetRouter_sub_inl_of_notMem {outLen keyLen kcLen : ℕ → ℕ} {κ : ℕ}
    {C : Finset (Fin 2)} (j : Fin 2) {i : Fin 2} (hi : i ∉ C) (x : pakeToApakeSubIn j)
    (pake : PAKEState PAKEKeyBundle) (ro : List (PAKEtoAPAKEHashQuery × List Bool)) :
    Machine.closeEval (((hetSessionRouter C fun j =>
        pakeToApakeSubProtocols outLen keyLen kcLen j κ C).handle ⟨j, .inr (.inl (i, x))⟩).run
        (realLocalSubPack outLen keyLen kcLen κ C pake ro)) =
      PMF.pure (.inl none, realLocalSubPack outLen keyLen kcLen κ C pake ro) := by
  erw [SSP.parFinDep_handle]
  change Machine.closeEval ((fun y :
        RoutedNetR (pakeToApakeSubOut j) (pakeToApakeSubBackR j) ×
        (corruptRouter C (pakeToApakeSubProtocols outLen keyLen kcLen j κ C)).State =>
      (y.1, Function.update (realLocalSubPack outLen keyLen kcLen κ C pake ro) j y.2)) <$>
    ((corruptRouter C (pakeToApakeSubProtocols outLen keyLen kcLen j κ C)).handle
      (.inr (.inl (i, x)))).run (realLocalSubPack outLen keyLen kcLen κ C pake ro j)) = _
  erw [Machine.closeEval_map]
  rw [corruptRouter_handle_inr_inl_of_notMem C _ hi]
  change PMF.map _ (Machine.closeEval (pure (Sum.inl none, _))) = _
  rw [Machine.closeEval_pure]
  erw [PMF.pure_map]
  simp only [Function.update_eq_self]

/-- `fpakeBundle` subroutine-port (`j = 0`) handle agreement. -/
theorem realLocalMachine_handle_pakeSub_eq (allowEnvCompromise : Bool)
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sq : RoutedNetQ 2 (pakeToApakeSubIn 0) (pakeToApakeSubBackQ 0))
    (st : RealLocalState) (hinv : RealLocalInv κ C st) :
    Machine.closeEval (((realLocalMachine allowEnvCompromise saltLen outLen keyLen kcLen κ C).handle
        (.inr (.inr (.sub 0 sq)))).run
        (realLocalPack allowEnvCompromise saltLen outLen keyLen kcLen κ C st)) =
      (realLocalStepSub outLen keyLen kcLen κ C 0 sq st).map fun (r, st') =>
        (r, realLocalPack allowEnvCompromise saltLen outLen keyLen kcLen κ C st') := by
  obtain ⟨_, _, _, _, h5, h6⟩ := hinv
  let R := hetSessionRouter C fun j => pakeToApakeSubProtocols outLen keyLen kcLen j κ C
  let mkSub (pake : PAKEState PAKEKeyBundle) (ro : List (PAKEtoAPAKEHashQuery × List Bool)) :
      R.State := realLocalSubPack outLen keyLen kcLen κ C pake ro
  rw [realLocalMachine_handle_sub_reduce]
  rcases sq with ⟨i, px⟩ | bq
  · dsimp only [realLocalStepSub]
    by_cases hi : i ∈ C
    · have hsub : Machine.closeEval ((R.handle ⟨0, .inr (.inl (i, px))⟩).run
          (mkSub st.pake st.ro)) = PMF.pure (.inl none, mkSub st.pake st.ro) := by
        erw [SSP.parFinDep_handle]
        change Machine.closeEval ((fun y : RoutedNetR (PAKEOutput PAKEKeyBundle) PAKEBackR ×
              PAKEState PAKEKeyBundle =>
            (y.1, Function.update (mkSub st.pake st.ro) 0 y.2)) <$>
          ((corruptRouter C ((fpakeBundle keyLen kcLen).toProtocol κ C)).handle
            (.inr (.inl (i, px)))).run st.pake) = _
        erw [Machine.closeEval_map]
        rw [corruptRouter_handle_inr_inl_of_mem C _ hi]
        erw [StateT.run_map, Machine.closeEval_map]
        have hcor : st.pake.isCorrupt i = true := by
          fin_cases i
          · simpa [PAKEState.isCorrupt, h5] using hi
          · simpa [PAKEState.isCorrupt, h6] using hi
        change PMF.map _ (PMF.map _ (Machine.closeEval
          (ProbOracleComp.sample (pure (fpakeOnInput i px st.pake))))) = _
        rw [ProbOracleComp.sample_pure, Machine.closeEval_pure]
        erw [PMF.pure_map, PMF.pure_map]
        simp only [fpakeOnInput, hcor, ↓reduceIte, update_realLocalSubPack_zero, mkSub]
        rfl
      erw [hsub, PMF.pure_map, PMF.pure_map]
      rfl
    · erw [hetRouter_sub_inl_of_notMem 0 hi px st.pake st.ro, PMF.pure_map, PMF.pure_map]
      rfl
  · dsimp only [realLocalStepSub]
    have hsub : Machine.closeEval ((R.handle ⟨0, .inr (.inr bq)⟩).run (mkSub st.pake st.ro)) =
        (fpakeOnBackdoor (sampleKeyBundle keyLen kcLen) bq st.pake).eval.map fun (br, pake') =>
          (.inr br, mkSub pake' st.ro) := by
      erw [SSP.parFinDep_handle]
      change Machine.closeEval ((fun y : RoutedNetR (PAKEOutput PAKEKeyBundle) PAKEBackR ×
            PAKEState PAKEKeyBundle =>
          (y.1, Function.update (mkSub st.pake st.ro) 0 y.2)) <$>
        ((corruptRouter C ((fpakeBundle keyLen kcLen).toProtocol κ C)).handle
          (.inr (.inr bq))).run st.pake) = _
      erw [Machine.closeEval_map]
      rw [corruptRouter_handle_inr_inr]
      erw [StateT.run_map, Machine.closeEval_map]
      change PMF.map _ (PMF.map _ (Machine.closeEval (ProbOracleComp.sample
        (fpakeOnBackdoor (sampleKeyBundle keyLen kcLen) bq st.pake)))) = _
      rw [Machine.closeEval_sample]
      erw [PMF.map_comp]
      congr 1
      funext ⟨br, pake'⟩
      simp only [update_realLocalSubPack_zero, mkSub]
      rfl
    erw [hsub, PMF.map_comp, PMF.map_comp]
    rfl

/-- `froBits` subroutine-port (`j = 1`) handle agreement. -/
theorem realLocalMachine_handle_roSub_eq (allowEnvCompromise : Bool)
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sq : RoutedNetQ 2 (pakeToApakeSubIn 1) (pakeToApakeSubBackQ 1))
    (st : RealLocalState) :
    Machine.closeEval (((realLocalMachine allowEnvCompromise saltLen outLen keyLen kcLen κ C).handle
        (.inr (.inr (.sub 1 sq)))).run
        (realLocalPack allowEnvCompromise saltLen outLen keyLen kcLen κ C st)) =
      (realLocalStepSub outLen keyLen kcLen κ C 1 sq st).map fun (r, st') =>
        (r, realLocalPack allowEnvCompromise saltLen outLen keyLen kcLen κ C st') := by
  let R := hetSessionRouter C fun j => pakeToApakeSubProtocols outLen keyLen kcLen j κ C
  let mkSub (pake : PAKEState PAKEKeyBundle) (ro : List (PAKEtoAPAKEHashQuery × List Bool)) :
      R.State := realLocalSubPack outLen keyLen kcLen κ C pake ro
  rw [realLocalMachine_handle_sub_reduce]
  rcases sq with ⟨i, hq⟩ | hq
  · dsimp only [realLocalStepSub]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte]
      have hsub : Machine.closeEval ((R.handle ⟨1, .inr (.inl (i, hq))⟩).run
          (mkSub st.pake st.ro)) =
          (memoize (fun _ => BitString.uniformList (outLen κ)) hq st.ro).map fun (v, ro') =>
            (.inl (some v), mkSub st.pake ro') := by
        erw [SSP.parFinDep_handle]
        change Machine.closeEval ((fun y : RoutedNetR (List Bool) (List Bool) ×
              RandomOracleState PAKEtoAPAKEHashQuery (List Bool) =>
            (y.1, Function.update (mkSub st.pake st.ro) 1 y.2)) <$>
          ((corruptRouter C ((froBits outLen).toProtocol κ C)).handle
            (.inr (.inl (i, hq)))).run { secParam := κ, cache := st.ro }) = _
        erw [Machine.closeEval_map]
        rw [corruptRouter_handle_inr_inl_of_mem C _ hi]
        erw [StateT.run_map, Machine.closeEval_map]
        change PMF.map _ (PMF.map _ (Machine.closeEval (ProbOracleComp.sample ((do
            let v ← evalRandomOracle (fun k _ => BitString.uniformBits (outLen k)) hq
            return some v).run { secParam := κ, cache := st.ro })))) = _
        rw [Machine.closeEval_sample, StateT.run_bind, ProbComp.eval_bind,
          eval_evalRandomOracle_froBits, PMF.bind_map]
        dsimp only [mkSub]
        erw [PMF.map_comp, PMF.map_bind]
        change PMF.bind (memoize _ hq st.ro) _ = PMF.bind (memoize _ hq st.ro) _
        congr 1
        funext ⟨v, ro'⟩
        dsimp only [Function.comp]
        rw [StateT.run_pure, ProbComp.eval_pure, PMF.pure_map]
        dsimp only [Function.comp]
        rw [update_realLocalSubPack_one]
        rfl
      erw [hsub, PMF.map_comp, PMF.map_comp]
      rfl
    · simp only [hi, ↓reduceIte]
      erw [hetRouter_sub_inl_of_notMem 1 hi hq st.pake st.ro, PMF.pure_map, PMF.pure_map]
      rfl
  · dsimp only [realLocalStepSub]
    have hsub : Machine.closeEval ((R.handle ⟨1, .inr (.inr hq)⟩).run (mkSub st.pake st.ro)) =
        (memoize (fun _ => BitString.uniformList (outLen κ)) hq st.ro).map fun (v, ro') =>
          (.inr v, mkSub st.pake ro') := by
      erw [SSP.parFinDep_handle]
      change Machine.closeEval ((fun y : RoutedNetR (List Bool) (List Bool) ×
            RandomOracleState PAKEtoAPAKEHashQuery (List Bool) =>
          (y.1, Function.update (mkSub st.pake st.ro) 1 y.2)) <$>
        ((corruptRouter C ((froBits outLen).toProtocol κ C)).handle
          (.inr (.inr hq))).run { secParam := κ, cache := st.ro }) = _
      erw [Machine.closeEval_map]
      rw [corruptRouter_handle_inr_inr]
      erw [StateT.run_map, Machine.closeEval_map]
      change PMF.map _ (PMF.map _ (Machine.closeEval (ProbOracleComp.sample
        ((evalRandomOracle (fun k _ => BitString.uniformBits (outLen k)) hq).run
          { secParam := κ, cache := st.ro })))) = _
      rw [Machine.closeEval_sample, eval_evalRandomOracle_froBits]
      erw [PMF.map_comp, PMF.map_comp]
      congr 1
      funext ⟨v, ro'⟩
      dsimp only [Function.comp, mkSub]
      rw [update_realLocalSubPack_one]
      rfl
    erw [hsub, PMF.map_comp, PMF.map_comp]
    rfl

/-- Exact reduction of real local-RO `(fpakeBundle, froBits)`-hybrid execution against
`dummyAdversary` to `ProbOracleComp.runWith realLocalStep`. -/
theorem eval_exec_pakeToApakeLocal_eq_runWith (allowEnvCompromise : Bool)
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (composeHetFamily (pakeToApakeLocalHybrid allowEnvCompromise saltLen)
        (pakeToApakeSubProtocols outLen keyLen kcLen))
      (dummyAdversary 2 _ _) C Z κ z).eval =
    (ProbOracleComp.runWith
      (realLocalStep allowEnvCompromise saltLen outLen keyLen kcLen κ C)
      (Z κ z) (realLocalInit κ C)).map Prod.fst := by
  let M := realLocalMachine allowEnvCompromise saltLen outLen keyLen kcLen κ C
  rw [exec_dummyAdversary]
  change (M.run (Z κ z)).eval = _
  have hinit : M.init.eval = PMF.pure (realLocalPack allowEnvCompromise saltLen outLen keyLen kcLen
      κ C (realLocalInit κ C)) := by
    have hpi : ProbComp.eval (OracleComp.pi fun j =>
        (corruptRouter C (pakeToApakeSubProtocols outLen keyLen kcLen j κ C)).init) =
        PMF.pure (realLocalSubPack outLen keyLen kcLen κ C
          (realLocalInit κ C).pake (realLocalInit κ C).ro) := by
      have harg : (fun j =>
          (corruptRouter C (pakeToApakeSubProtocols outLen keyLen kcLen j κ C)).init) =
          (fun j => pure (realLocalSubPack outLen keyLen kcLen κ C
            (realLocalInit κ C).pake (realLocalInit κ C).ro j)) := by
        funext j
        fin_cases j <;> rfl
      rw [harg, ProbComp.eval_pi_pure]
    change ProbComp.eval ((pakeToApakeLocalHybrid allowEnvCompromise saltLen κ C).init >>= fun s₁ =>
      (OracleComp.pi fun j =>
        (corruptRouter C (pakeToApakeSubProtocols outLen keyLen kcLen j κ C)).init) >>=
        fun s₂ => pure (s₁, s₂)) = _
    rw [ProbComp.eval_bind, show ProbComp.eval
        (pakeToApakeLocalHybrid allowEnvCompromise saltLen κ C).init =
        PMF.pure (realLocalInit κ C).proto from ProbComp.eval_pure _]
    erw [PMF.pure_bind, ProbComp.eval_bind, hpi, PMF.pure_bind, ProbComp.eval_pure]
    rfl
  rw [Machine.eval_run_of_init_pure M (Z κ z) hinit, Machine.closeEval_runFrom]
  refine (ProbOracleComp.runWith_map_fst_of_invariant
    (realLocalStep allowEnvCompromise saltLen outLen keyLen kcLen κ C)
    (fun q t => Machine.closeEval ((M.handle q).run t))
    (realLocalPack allowEnvCompromise saltLen outLen keyLen kcLen κ C)
    (RealLocalInv κ C)
    (realLocalStep_preserves_inv allowEnvCompromise saltLen outLen keyLen kcLen κ C)
    ?_ (Z κ z) (realLocalInit κ C) (realLocalInit_inv κ C)).symm
  intro q st hinv
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨nq | ⟨j, sq⟩⟩⟩
  · exact (realLocalMachine_handle_party_eq allowEnvCompromise saltLen outLen keyLen kcLen κ C
      i x st).symm
  · dsimp only [realLocalStep]
    rw [PMF.pure_map]
    symm
    let R := hetSessionRouter C fun j => pakeToApakeSubProtocols outLen keyLen kcLen j κ C
    let W := pkgMultiHybridWrap
      (NQ := fun j => RoutedNetQ 2 (pakeToApakeSubIn j) (pakeToApakeSubBackQ j))
      (hetReplyPkg 2 pakeToApakeSubOut pakeToApakeSubBackR).inj
      (pakeToApakeLocalHybrid allowEnvCompromise saltLen κ C)
    change Machine.closeEval (((corruptRouter C (W.comp R)).handle
        (.inr (.inl (i, x)))).run
        (st.proto, realLocalSubPack outLen keyLen kcLen κ C st.pake st.ro)) = _
    by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inr_inl_of_mem C _ hi]
      erw [StateT.run_map, Machine.closeEval_map, Machine.closeEval_comp_handle W R]
      have hw : (W.handle (.inl (i, x))).run st.proto = pure (none, st.proto) := by
        change liftHetMultiParty (((pakeToApakeLocalHybrid allowEnvCompromise saltLen κ C).handle
          (.inl (i, x))).run st.proto) = _
        simp only [pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run, hi, ↓reduceIte]
        rfl
      rw [hw]
      erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map, PMF.pure_map]
      rfl
    · rw [corruptRouter_handle_inr_inl_of_notMem C _ hi]
      exact Machine.closeEval_pure _
  · exact (realLocalMachine_handle_outerNet_eq allowEnvCompromise saltLen outLen keyLen kcLen κ C
      nq st).symm
  · fin_cases j
    · exact (realLocalMachine_handle_pakeSub_eq allowEnvCompromise saltLen outLen keyLen kcLen κ C
        sq st hinv).symm
    · exact (realLocalMachine_handle_roSub_eq allowEnvCompromise saltLen outLen keyLen kcLen κ C
        sq st).symm

/-! ### 3. Flat ideal-world `(fapake/fapakeStatic, pakeToApakeSim)` handler -/

/-! ### Static-corruption aPAKE ideal functionality (`fapakeStatic`) -/

/-- Party-port transition of `fapakeStatic`: identical to `fapakeOnInput` except that
`compromiseFile` on an honest server `0 ∉ C` is a no-op, so server compromise is modeled
exclusively through static corruption `0 ∈ C`. -/
@[expose] def fapakeStaticOnInput {Key : Type} (i : Fin 2) (x : APAKEInput) (s : APAKEState Key) :
    Option (APAKEOutput Key) × APAKEState Key :=
  match x with
  | .compromiseFile _ => (none, s)
  | _ => fapakeOnInput i x s

/-- Static-corruption augmented PAKE ideal functionality `fapakeStatic`: shares `APAKEInput`,
`APAKEOutput`, `APAKEBackQ`, `APAKEBackR`, `APAKEState`, and `fapakeOnBackdoor` with `fapake`,
differing solely in ignoring `compromiseFile` on honest server `0`. -/
@[expose] def fapakeStatic {Key : Type} (sampleKey : ℕ → ProbComp Key) :
    IdealFunctionality 2 APAKEInput (APAKEOutput Key) (APAKEBackQ Key) APAKEBackR where
  State := APAKEState Key
  init κ C := (fapake sampleKey).init κ C
  onInput i x s := pure (fapakeStaticOnInput i x s)
  onBackdoor q s := fapakeOnBackdoor sampleKey q s

/-- Uniform `keyLen κ`-bit key specialization of `fapakeStatic`. -/
abbrev fapakeStaticUniform (keyLen : ℕ → ℕ) :
    IdealFunctionality 2 APAKEInput (APAKEOutput (List Bool)) (APAKEBackQ (List Bool)) APAKEBackR :=
  fapakeStatic (fun κ => BitString.uniformBits (keyLen κ))

/-- `fapakeStaticUniform keyLen` has unconditional polynomial call budget `1`. -/
theorem fapakeStaticUniform_polyBounded (keyLen : ℕ → ℕ) :
    (fapakeStaticUniform keyLen).toProtocol.PolyBounded 1 := fun κ C => by
  rw [Polynomial.eval_one]
  refine ⟨OracleComp.IsCostBounded.pure _ 1, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | bq
  · exact Machine.isQueryBounded_sample (OracleComp.IsCostBounded.pure _ 1)
  · have h := (fapakeUniform_polyBounded keyLen κ C).2 (.inr bq) s
    rw [Polynomial.eval_one] at h
    exact h

/-- When server `0` is statically corrupted (`s.serverCorrupt = true`), `fapakeStaticOnInput` and
`fapakeOnInput` agree identically on every input `x` and party `i`. -/
theorem fapakeStaticOnInput_eq_of_serverCorrupt {Key : Type} {s : APAKEState Key}
    (hs : s.serverCorrupt = true) (i : Fin 2) (x : APAKEInput) :
    fapakeStaticOnInput i x s = fapakeOnInput i x s := by
  cases x with
  | compromiseFile uid =>
    dsimp only [fapakeStaticOnInput, fapakeOnInput]
    by_cases hi : i = 0
    · subst hi
      simp only [APAKEState.isCorrupt, hs, ↓reduceIte]
    · simp only [APAKEState.isCorrupt, hi, ↓reduceIte]
      split_ifs <;> rfl
  | storePwdFile _ _ | serverSession _ _ | clientSession _ _ _ | poll _ => rfl

/-- On any input other than `compromiseFile` on server `0`, `fapakeStaticOnInput` agrees with
`fapakeOnInput` verbatim. -/
theorem fapakeStaticOnInput_eq_of_noCompromise {Key : Type} (s : APAKEState Key)
    (i : Fin 2) (x : APAKEInput) (h : ∀ u, i = 0 → x ≠ .compromiseFile u) :
    fapakeStaticOnInput i x s = fapakeOnInput i x s := by
  cases x with
  | compromiseFile uid =>
    dsimp only [fapakeStaticOnInput, fapakeOnInput]
    by_cases hi : i = 0
    · exact absurd rfl (h uid hi)
    · simp only [hi, ↓reduceIte]
      split_ifs <;> rfl
  | storePwdFile _ _ | serverSession _ _ | clientSession _ _ _ | poll _ => rfl

/-- Static-corruption local-RO `(fpakeBundle, froBits)`-hybrid `PAKE-to-aPAKE` protocol ignoring
`compromiseFile` on honest server `0` (matching `fapakeStatic`). -/
@[expose] def pakeToApakeStaticProtocol (saltLen outLen keyLen kcLen : ℕ → ℕ) :
    Protocol 2 APAKEInput (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetQ PAKEtoAPAKELocalNetR :=
  composeHetFamily (pakeToApakeLocalHybrid false saltLen)
    (pakeToApakeSubProtocols outLen keyLen kcLen)

/-- `pakeToApakeStaticProtocol` has constant polynomial call budget `27`. -/
theorem pakeToApakeStaticProtocol_polyBounded (saltLen outLen keyLen kcLen : ℕ → ℕ) :
    (pakeToApakeStaticProtocol saltLen outLen keyLen kcLen).PolyBounded 27 := by
  have hsub : ∀ j : Fin 2,
      (pakeToApakeSubProtocols outLen keyLen kcLen j).PolyBounded (Polynomial.C 3)
    | 0 => fpakeBundle_polyBounded keyLen kcLen
    | 1 => fun κ C => (froBits_polyBounded outLen κ C).mono (by
        simp only [Polynomial.eval_one, Polynomial.eval_C]; omega)
  have h := composeHetFamily_polyBounded (pakeToApakeLocalHybrid_polyBounded false saltLen) hsub
  intro κ C
  refine (h κ C).mono ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_ofNat,
    Polynomial.eval_C]
  norm_num

/-- Ideal functionality selector (`true ↦ fapakeUniform`, `false ↦ fapakeStaticUniform`). -/
@[expose] def selectFapake (allowEnvCompromise : Bool) (keyLen : ℕ → ℕ) :
    IdealFunctionality 2 APAKEInput (APAKEOutput (List Bool)) (APAKEBackQ (List Bool))
      APAKEBackR where
  State := APAKEState (List Bool)
  init := fun κ C => pure {
    secParam := κ
    serverCorrupt := decide ((0 : Fin 2) ∈ C)
    clientCorrupt := decide ((1 : Fin 2) ∈ C)
  }
  onInput := fun i x s =>
    pure (if allowEnvCompromise then fapakeOnInput i x s else fapakeStaticOnInput i x s)
  onBackdoor := fun q s => fapakeOnBackdoor (fun k => BitString.uniformBits (keyLen k)) q s

/-- Initial flat state of `(selectFapake allowEnvCompromise keyLen, pakeToApakeSim)`. -/
@[expose] def idealLocalInit (κ : ℕ) (C : Finset (Fin 2)) :
    PAKEtoAPAKESimState × APAKEState (List Bool) :=
  ({ secParam := κ
     serverCorrupt := decide ((0 : Fin 2) ∈ C)
     clientCorrupt := decide ((1 : Fin 2) ∈ C) },
   { secParam := κ
     serverCorrupt := decide ((0 : Fin 2) ∈ C)
     clientCorrupt := decide ((1 : Fin 2) ∈ C) })

/-- Single-step routed handler of `selectFapake allowEnvCompromise keyLen` as a `StateT` `PMF`
kernel, used to interpret simulator queries inside `idealLocalStep`. -/
@[expose] noncomputable def fapakeRoutedKernel (allowEnvCompromise : Bool) (keyLen : ℕ → ℕ)
    (C : Finset (Fin 2))
    (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
    (f : APAKEState (List Bool)) :
    PMF (APAKEIdealNetSpec q × APAKEState (List Bool)) :=
  match q with
  | .inl (i, x) =>
    if i ∈ C then
      let res := if allowEnvCompromise then fapakeOnInput i x f else fapakeStaticOnInput i x f
      PMF.pure (.inl res.1, res.2)
    else PMF.pure (.inl none, f)
  | .inr bq =>
    (fapakeOnBackdoor (fun k => BitString.uniformBits (keyLen k)) bq f).eval.map
      fun (br, f') => (.inr br, f')

/-- Closed-form single-step `PMF` handler of `execMachine ((selectFapake allowEnvCompromise
keyLen).toProtocol κ C) (pakeToApakeSim saltLen outLen keyLen kcLen κ C)`. -/
@[expose] noncomputable def idealLocalStep (allowEnvCompromise : Bool)
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × APAKEInput) ⊕ RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
    (st : PAKEtoAPAKESimState × APAKEState (List Bool)) :
    PMF (PAKEtoAPAKELocalExecSpec q × (PAKEtoAPAKESimState × APAKEState (List Bool))) :=
  let (s, f) := st
  match q with
  | .inl (i, x) =>
    if i ∈ C then PMF.pure (none, (s, f))
    else
      let res := if allowEnvCompromise then fapakeOnInput i x f else fapakeStaticOnInput i x f
      PMF.pure (res.1, (s, res.2))
  | .inr aq =>
    (ProbOracleComp.runWith (fapakeRoutedKernel allowEnvCompromise keyLen C)
      (((pakeToApakeSim saltLen outLen keyLen kcLen κ C).handle aq).run s) f).map
      fun ((r, s'), f') => (r, (s', f'))

private theorem interpret_inl_eq_sample_local {ι : Type} {spec : ι → Type} {α : Type}
    (p : ProbComp α) :
    OracleComp.interpret (fun n => ProbOracleComp.sample (spec := spec) (ProbComp.unifFin n)) p =
      ProbOracleComp.sample (spec := spec) p := by
  induction p using OracleComp.induction with
  | pure a => rfl
  | query_bind n k ih =>
    simp only [ProbOracleComp.sample, ProbComp.unifFin, OracleComp.substitute_bind,
      OracleComp.substitute_query]
    exact congrArg _ (funext ih)

private theorem liftNet_sample_bind {n : ℕ} {In Out NetQ NetR α β : Type}
    (p : ProbComp α) (k : α → ProbOracleComp (netSpec NetQ NetR) β) :
    liftNet (n := n) (In := In) (Out := Out) (ProbOracleComp.sample p >>= k) =
      ProbOracleComp.sample (spec := protocolSpec n In Out NetQ NetR) p >>=
        fun a => liftNet (k a) := by
  simp only [liftNet, Machine.liftRightProgram, OracleComp.interpret_bind,
    ProbOracleComp.interpret_sample]
  exact congrArg (· >>= _) (interpret_inl_eq_sample_local p)

/-- Lowering `liftNet prog` through `corruptRouter C ((selectFapake ...).toProtocol κ C)` agrees
with `ProbOracleComp.runWith (fapakeRoutedKernel ...)`. -/
theorem closeEval_fapake_liftNet (allowEnvCompromise : Bool) (keyLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) {α : Type}
    (prog : ProbOracleComp APAKEIdealNetSpec α) (f : APAKEState (List Bool)) :
    Machine.closeEval ((corruptRouter C
        ((selectFapake allowEnvCompromise keyLen).toProtocol κ C)).runFrom (liftNet prog) f) =
      ProbOracleComp.runWith (fapakeRoutedKernel allowEnvCompromise keyLen C) prog f := by
  let F := corruptRouter C ((selectFapake allowEnvCompromise keyLen).toProtocol κ C)
  let mkF (s : APAKEState (List Bool)) : F.State := s
  change Machine.closeEval (F.runFrom (liftNet prog) (mkF f)) = _
  induction prog using ProbOracleComp.induction generalizing f with
  | pure a =>
    change Machine.closeEval (F.runFrom (pure a) (mkF f)) = _
    rw [Machine.runFrom_pure, Machine.closeEval_pure, ProbOracleComp.runWith_pure]
    rfl
  | sample_bind p k ih =>
    rw [liftNet_sample_bind, Machine.runFrom_sample_bind, Machine.closeEval_bind,
      Machine.closeEval_sample, ProbOracleComp.runWith_sample_bind]
    congr 1
    funext a
    exact ih a f
  | query_bind nq k ih =>
    have hlift : liftNet (n := 2) (In := APAKEInput) (Out := APAKEOutput (List Bool))
        (ProbOracleComp.query nq >>= k) =
        ProbOracleComp.query (Sum.inr nq) >>= fun a => liftNet (k a) := by
      simp only [liftNet, Machine.liftRightProgram, OracleComp.interpret_bind]
      rfl
    rw [hlift, Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    have hstep : Machine.closeEval ((F.handle (.inr nq)).run (mkF f)) =
        fapakeRoutedKernel allowEnvCompromise keyLen C nq f := by
      rcases nq with ⟨i, x⟩ | bq
      · dsimp only [fapakeRoutedKernel]
        by_cases hi : i ∈ C
        · simp only [hi, ↓reduceIte]
          dsimp only [F, mkF]
          rw [corruptRouter_handle_inr_inl_of_mem C _ hi]
          erw [StateT.run_map, Machine.closeEval_map]
          change PMF.map _ (Machine.closeEval (ProbOracleComp.sample (pure _))) = _
          rw [Machine.closeEval_sample]
          erw [ProbComp.eval_pure, PMF.pure_map]
          rfl
        · simp only [hi, ↓reduceIte]
          dsimp only [F, mkF]
          rw [corruptRouter_handle_inr_inl_of_notMem C _ hi]
          change Machine.closeEval (pure (Sum.inl none, f)) = _
          rw [Machine.closeEval_pure]
      · dsimp only [F, mkF, fapakeRoutedKernel]
        rw [corruptRouter_handle_inr_inr]
        erw [StateT.run_map, Machine.closeEval_map]
        change PMF.map _ (Machine.closeEval (ProbOracleComp.sample _)) = _
        erw [Machine.closeEval_sample]
        rfl
    rw [hstep]
    congr 1
    funext ⟨r, f'⟩
    exact ih r f'

/-- Exact reduction of ideal `(selectFapake allowEnvCompromise keyLen, pakeToApakeSim)` execution
to `ProbOracleComp.runWith idealLocalStep`. -/
theorem eval_exec_fapake_sim_eq_runWith (allowEnvCompromise : Bool)
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (selectFapake allowEnvCompromise keyLen).toProtocol
      (pakeToApakeSim saltLen outLen keyLen kcLen) C Z κ z).eval =
    (ProbOracleComp.runWith
      (idealLocalStep allowEnvCompromise saltLen outLen keyLen kcLen κ C)
      (Z κ z) (idealLocalInit κ C)).map Prod.fst := by
  let F := corruptRouter C ((selectFapake allowEnvCompromise keyLen).toProtocol κ C)
  let LA := liftAdversary (n := 2) (In := APAKEInput) (Out := APAKEOutput (List Bool))
    (pakeToApakeSim saltLen outLen keyLen kcLen κ C)
  let M := execMachine ((selectFapake allowEnvCompromise keyLen).toProtocol)
    (pakeToApakeSim saltLen outLen keyLen kcLen) κ C
  have hinit : M.init.eval = PMF.pure (idealLocalInit κ C) := by
    simp only [M, execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      selectFapake, IdealFunctionality.toProtocol, pakeToApakeSim, idealLocalInit,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  change (M.run (Z κ z)).eval = _
  rw [Machine.eval_run_of_init_pure M (Z κ z) hinit]
  erw [Machine.closeEval_runFrom]
  congr 1
  have hstep : (fun q st => Machine.closeEval ((M.handle q).run st)) =
      idealLocalStep allowEnvCompromise saltLen outLen keyLen kcLen κ C := by
    funext q ⟨s, f⟩
    rcases q with ⟨i, x⟩ | aq
    · dsimp only [idealLocalStep]
      change Machine.closeEval (((LA.comp F).handle (.inl (i, x))).run (s, f)) = _
      rw [Machine.closeEval_comp_handle LA F]
      have hLA : (LA.handle (.inl (i, x))).run s =
          (fun r => (r, s)) <$> ProbOracleComp.query
            (spec := protocolSpec 2 APAKEInput (APAKEOutput (List Bool))
              (RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
              (RoutedNetR (APAKEOutput (List Bool)) APAKEBackR)) (.inl (i, x)) := by
        dsimp only [LA, liftAdversary, Machine.liftRight, StateT.lift, StateT.run]
        simp only [map_eq_pure_bind]
      rw [hLA, Machine.runFrom_map, Machine.runFrom_query, Machine.closeEval_map]
      by_cases hi : i ∈ C
      · simp only [hi, ↓reduceIte]
        dsimp only [F]
        rw [corruptRouter_handle_inl_of_mem C _ hi]
        change PMF.map _ (PMF.map _ (Machine.closeEval (pure (none, f)))) = _
        rw [Machine.closeEval_pure]; erw [PMF.pure_map, PMF.pure_map]
        rfl
      · simp only [hi, ↓reduceIte]
        dsimp only [F]
        rw [corruptRouter_handle_inl_of_notMem C _ hi]
        change PMF.map _ (PMF.map _ (Machine.closeEval (ProbOracleComp.sample (pure _)))) = _
        rw [Machine.closeEval_sample]; erw [ProbComp.eval_pure, PMF.pure_map, PMF.pure_map]
        rfl
    · dsimp only [idealLocalStep]
      change Machine.closeEval (((LA.comp F).handle (.inr aq)).run (s, f)) = _
      rw [Machine.closeEval_comp_handle LA F]
      have hLA : (LA.handle (.inr aq)).run s =
          liftNet (((pakeToApakeSim saltLen outLen keyLen kcLen κ C).handle aq).run s) := rfl
      erw [hLA, closeEval_fapake_liftNet]
      rfl
  rw [hstep]
  rfl

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE
