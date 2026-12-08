/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCJointStateCRS.Defs

/-!
# Shared-CRS Simulator Core for `UCJointStateCRS`

This module defines the unified dummy-adversary simulator `jucCRSSim` (and its parameterized
building block `jucCRSSimWith`) for `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSProtocol F d m`
against `(fcom.multiSession (Fin m)).toProtocol`, together with its state type `JucCRSSimState`,
entry/exit sanitizer `sanitizeJucCRSSimState`, and ideal-execution step helpers under
`JointStateCRSInternal` (#8377, #5293).

## Design

* `JucCRSSimState m` holds one shared CRS (`x, s, wh, wu, wv, wDelta`) and an array
  `slots : Fin m → JucCRSSimSlot` of per-session equivocation commits (`0 ∉ C`), receiver phases,
  and extracted bits (`0 ∈ C`).
* Every activation sanitizes the state on entry and exit (`sanitizeJucCRSSimState`) by reducing all
  exponents modulo `F.order desc` and clamping all stored words and per-session commitments to
  `elemLenBound F desc`.

## Model boundary

All definitions are for this library's fixed-`m`, single-committer (`0 → 1`), single static
corruption set `C`, pull-based UC execution model with approximate exponent sampling
(`PrimeOrderGroupFamily.sampleExp`). Security and simulation proofs live in
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCJointStateCRS.Simulation`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.JointStateCRS.JucCRSSimSlot`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.JucCRSSimState`: per-session and `m`-session simulator
  state.
* `Cslib.Crypto.Protocols.UC.JointStateCRS.sanitizeJucCRSSimSlot`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.sanitizeJucCRSSimState`: entry/exit word-length and
  exponent sanitization.
* `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSSimWith`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSSim`: parameterized and concrete dummy-adversary
  simulators for `jucCRSProtocol F d m`.

## Main results

* `Cslib.Crypto.Protocols.UC.JointStateCRS.sanitizeJucCRSSimState_idem`: idempotence of entry/exit
  simulator state sanitization.
-/

public section

namespace Cslib.Crypto.Protocols.UC.JointStateCRS

open Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC

/-! ### Multi-session simulator state and sanitization -/

/-- Per-session state tracked by `jucCRSSim`: an optional lazy equivocation commitment (`0 ∉ C`),
receiver `1`'s phase, and a straight-line extracted bit (`0 ∈ C`). -/
structure JucCRSSimSlot : Type where
  /-- Lazily sampled equivocable commitment when `0 ∉ C`. -/
  simCommit : Option CRSSimCommit := none
  /-- Receiver `1`'s phase as tracked by the simulator. -/
  recState : CRSSimRec := .waiting
  /-- Straight-line extracted bit for `0 ∈ C`, if extraction succeeded. -/
  extracted : Option Bool := none
  deriving DecidableEq, Repr

/-- Unified dummy-adversary simulator state across `m` commitment sessions sharing one CRS. -/
structure JucCRSSimState (m : ℕ) : Type where
  /-- Shared CRS trapdoor exponent `x` (`h = x • g`). -/
  x : ℕ := 0
  /-- Shared CRS trapdoor exponent `s` (`u = s • g`). -/
  s : ℕ := 0
  /-- Shared encoded CRS element `h = x • g`. -/
  wh : List Bool := []
  /-- Shared encoded CRS element `u = s • g`. -/
  wu : List Bool := []
  /-- Shared encoded CRS element `v = t • g`. -/
  wv : List Bool := []
  /-- Shared extraction delta `(t - x * s) • g` (empty when `0 ∉ C`). -/
  wDelta : List Bool := []
  /-- Per-session simulator slots `j : Fin m`. -/
  slots : Fin m → JucCRSSimSlot := fun _ => {}

/-- Sanitize one `JucCRSSimSlot` by clamping stored words to `B` and reducing `rand % q`. -/
@[expose] def sanitizeJucCRSSimSlot (B q : ℕ) (slot : JucCRSSimSlot) : JucCRSSimSlot :=
  { simCommit := slot.simCommit.map fun sc =>
      { msg := { c₁ := clampWord B sc.msg.c₁, c₂ := clampWord B sc.msg.c₂ }, rand := sc.rand % q }
    recState := match slot.recState with
      | .committed (some c) =>
        if c.c₁.length ≤ B ∧ c.c₂.length ≤ B then .committed (some c) else .committed none
      | other => other
    extracted := slot.extracted }

/-- Sanitize a `JucCRSSimState m` by clamping all shared words and slots to `B` and reducing all
exponents modulo `q`. -/
@[expose] def sanitizeJucCRSSimState {m : ℕ} (B q : ℕ) (st : JucCRSSimState m) :
    JucCRSSimState m :=
  { x := st.x % q
    s := st.s % q
    wh := clampWord B st.wh
    wu := clampWord B st.wu
    wv := clampWord B st.wv
    wDelta := clampWord B st.wDelta
    slots := fun j => sanitizeJucCRSSimSlot B q (st.slots j) }

private theorem sanitizeJucCRSSimSlot_idem (B q : ℕ) (sl : JucCRSSimSlot) :
    sanitizeJucCRSSimSlot B q (sanitizeJucCRSSimSlot B q sl) = sanitizeJucCRSSimSlot B q sl := by
  have hsc : Option.map (fun sc : CRSSimCommit =>
        ({ msg := { c₁ := clampWord B sc.msg.c₁, c₂ := clampWord B sc.msg.c₂ },
           rand := sc.rand % q } : CRSSimCommit))
      (Option.map (fun sc : CRSSimCommit =>
        ({ msg := { c₁ := clampWord B sc.msg.c₁, c₂ := clampWord B sc.msg.c₂ },
           rand := sc.rand % q } : CRSSimCommit)) sl.simCommit) =
      Option.map (fun sc : CRSSimCommit =>
        ({ msg := { c₁ := clampWord B sc.msg.c₁, c₂ := clampWord B sc.msg.c₂ },
           rand := sc.rand % q } : CRSSimCommit)) sl.simCommit := by
    cases sl.simCommit <;>
      simp only [Option.map_none, Option.map_some, clampWord_clampWord, Nat.mod_mod]
  dsimp only [sanitizeJucCRSSimSlot]
  cases sl.recState with
  | waiting | opened => simp only [hsc]
  | committed c? =>
    cases c? with
    | none => simp only [hsc]
    | some c => by_cases hv : c.c₁.length ≤ B ∧ c.c₂.length ≤ B <;>
        simp only [hv, and_self, ↓reduceIte, hsc]

/-- Idempotence of entry/exit simulator state sanitization. -/
theorem sanitizeJucCRSSimState_idem {m : ℕ} (B q : ℕ) (st : JucCRSSimState m) :
    sanitizeJucCRSSimState B q (sanitizeJucCRSSimState B q st) = sanitizeJucCRSSimState B q st := by
  dsimp only [sanitizeJucCRSSimState]
  simp only [Nat.mod_mod, clampWord_clampWord]
  congr 1; funext j; exact sanitizeJucCRSSimSlot_idem B q (st.slots j)

/-! ### Multi-session simulator `jucCRSSimWith` and `jucCRSSim` -/

/-- Parameterized unified simulator using `sampleInit` for the single shared CRS and `sampleR`
for per-session lazy equivocation randomness (`0 ∉ C`). -/
@[expose] noncomputable def jucCRSSimWith (F : PrimeOrderGroupFamily) (desc : F.Desc) (m : ℕ)
    (C : Finset (Fin 2)) (sampleInit sampleR : ProbComp ℕ) :
    Machine (netSpec (JucIdealNetQ m) JucIdealNetR) (netSpec (JucCRSRoutedQ m) JucCRSRoutedR) where
  State := JucCRSSimState m
  init :=
    let q := F.order desc
    let wg := F.encode desc (F.generator desc)
    if (0 : Fin 2) ∈ C then do
      let x ← sampleInit
      let s ← sampleInit
      let t ← sampleInit
      let delta := (t + q - (x * s) % q) % q
      return { x := x % q, s := s % q
               wh := F.smul (desc, x, wg)
               wu := F.smul (desc, s, wg)
               wv := F.smul (desc, t, wg)
               wDelta := F.smul (desc, delta, wg) }
    else do
      let x ← sampleInit
      let s ← sampleInit
      let t := (x * s) % q
      return { x := x % q, s := s % q
               wh := F.smul (desc, x, wg)
               wu := F.smul (desc, s, wg)
               wv := F.smul (desc, t, wg)
               wDelta := [] }
  handle qIn stRaw :=
    let q := F.order desc
    let B := elemLenBound F desc
    let wg := F.encode desc (F.generator desc)
    let st := sanitizeJucCRSSimState B q stRaw
    let crs : CRSTriple := { h := st.wh, u := st.wu, v := st.wv }
    let ret (r : JucCRSRoutedR) (st' : JucCRSSimState m) :=
      pure (r, sanitizeJucCRSSimState B q st')
    let upd (j : Fin m) (sl' : JucCRSSimSlot) : JucCRSSimState m :=
      { st with slots := Function.update st.slots j sl' }
    match qIn with
    | .inl _ => ret (.inl none) st
    | .inr (.inr (.inl (i, ()))) =>
      if i ∈ C then ret (.inr (.inr (.inl (some crs)))) st
      else ret (.inr (.inr (.inl none))) st
    | .inr (.inr (.inr ())) => ret (.inr (.inr (.inr crs))) st
    | .inr (.inl ⟨j, .readCommit⟩) =>
      let sl := st.slots j
      if (0 : Fin 2) ∈ C then ret (.inr (.inl (.commitMsg none))) st
      else match sl.simCommit with
      | some sc => ret (.inr (.inl (.commitMsg (some sc.msg)))) st
      | none => do
        let res ← queryNet (.inr ⟨j, .query⟩)
        match res with
        | .inr (some _) =>
          let r₀ ← ProbOracleComp.sample sampleR
          let msg : CRSCommitMsg :=
            { c₁ := F.smul (desc, r₀, wg), c₂ := F.smul (desc, (r₀ * st.x) % q, wg) }
          ret (.inr (.inl (.commitMsg (some msg))))
            (upd j { sl with simCommit := some { msg := msg, rand := r₀ % q } })
        | _ => ret (.inr (.inl (.commitMsg none))) st
    | .inr (.inl ⟨j, .readOpen⟩) =>
      let sl := st.slots j
      if (0 : Fin 2) ∈ C then ret (.inr (.inl (.openMsg none))) st
      else do
        let res ← queryNet (.inr ⟨j, .query⟩)
        match res with
        | .inr (some (.opened b)) =>
          match sl.simCommit with
          | some sc =>
            let rOpen := if b then (sc.rand + q - st.s) % q else sc.rand
            ret (.inr (.inl (.openMsg (some { bit := b, rand := rOpen })))) st
          | none =>
            let r₀ ← ProbOracleComp.sample sampleR
            let r₀' := r₀ % q
            let msg : CRSCommitMsg :=
              { c₁ := F.smul (desc, r₀', wg), c₂ := F.smul (desc, (r₀' * st.x) % q, wg) }
            let rOpen := if b then (r₀' + q - st.s) % q else r₀'
            ret (.inr (.inl (.openMsg (some { bit := b, rand := rOpen }))))
              (upd j { sl with simCommit := some { msg := msg, rand := r₀' } })
        | _ => ret (.inr (.inl (.openMsg none))) st
    | .inr (.inl ⟨j, .deliverCommit c⟩) =>
      let sl := st.slots j
      if (1 : Fin 2) ∈ C then ret (.inr (.inl .ack)) st
      else match sl.recState with
      | .waiting =>
        if (0 : Fin 2) ∈ C then do
          let validLen := decide (c.c₁.length ≤ B ∧ c.c₂.length ≤ B)
          let ext := if validLen then dualModeExtract F desc st.x st.wDelta c else none
          let _ ← queryNet (.inl (0, ⟨j, .commit (ext.getD false)⟩))
          let _ ← queryNet (.inr ⟨j, .deliverCommit⟩)
          ret (.inr (.inl .ack))
            (upd j { sl with recState := .committed (if validLen then some c else none),
                             extracted := ext })
        else match sl.simCommit with
        | some sc =>
          if c = sc.msg then do
            let _ ← queryNet (.inr ⟨j, .deliverCommit⟩)
            ret (.inr (.inl .ack)) (upd j { sl with recState := .committed none })
          else ret (.inr (.inl .ack)) st
        | none => do
          let res ← queryNet (.inr ⟨j, .query⟩)
          match res with
          | .inr (some _) =>
            let r₀ ← ProbOracleComp.sample sampleR
            let r₀' := r₀ % q
            let msg : CRSCommitMsg :=
              { c₁ := F.smul (desc, r₀', wg), c₂ := F.smul (desc, (r₀' * st.x) % q, wg) }
            let sl1 := { sl with simCommit := some { msg := msg, rand := r₀' } }
            if c = msg then do
              let _ ← queryNet (.inr ⟨j, .deliverCommit⟩)
              ret (.inr (.inl .ack)) (upd j { sl1 with recState := .committed none })
            else ret (.inr (.inl .ack)) (upd j sl1)
          | _ => ret (.inr (.inl .ack)) st
      | _ => ret (.inr (.inl .ack)) st
    | .inr (.inl ⟨j, .deliverOpen o⟩) =>
      let sl := st.slots j
      if (1 : Fin 2) ∈ C then ret (.inr (.inl .ack)) st
      else match sl.recState with
      | .committed c? =>
        if (0 : Fin 2) ∈ C then
          match c? with
          | some c =>
            if dualModeVerify F desc crs c o && (sl.extracted == some o.bit) then do
              let _ ← queryNet (.inl (0, ⟨j, .openCom⟩))
              let _ ← queryNet (.inr ⟨j, .deliverOpen⟩)
              ret (.inr (.inl .ack)) (upd j { sl with recState := .opened })
            else ret (.inr (.inl .ack)) st
          | none => ret (.inr (.inl .ack)) st
        else match sl.simCommit with
        | some sc => do
          let res ← queryNet (.inr ⟨j, .query⟩)
          match res with
          | .inr (some (.opened b')) =>
            let rOpen := if b' then (sc.rand + q - st.s) % q else sc.rand
            if o = { bit := b', rand := rOpen } then do
              let _ ← queryNet (.inr ⟨j, .deliverOpen⟩)
              ret (.inr (.inl .ack)) (upd j { sl with recState := .opened })
            else ret (.inr (.inl .ack)) st
          | _ => ret (.inr (.inl .ack)) st
        | none => ret (.inr (.inl .ack)) st
      | _ => ret (.inr (.inl .ack)) st

/-- Unified dummy-adversary simulator for `jucCRSProtocol F d m` against
`(fcom.multiSession (Fin m)).toProtocol`. -/
@[expose] noncomputable def jucCRSSim (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (m : ℕ) :
    ExecAdversary 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (SubSessionBackdoor (Fin m) CommitmentBackdoor) (Option CommitmentOutput)
      (JucCRSRoutedQ m) JucCRSRoutedR :=
  fun κ C => jucCRSSimWith F (d κ) m C (F.sampleExp κ (d κ)) (F.sampleExp κ (d κ))

/-! ### Internal `evalMultiFcomSimProg` and ideal-execution helpers -/

namespace JointStateCRSInternal

/-- Closed PMF evaluator running a simulator program against `corruptRouter C (fcom.multiSession)`
from a `MultiSessionState`. -/
noncomputable def evalMultiFcomSimProg {m : ℕ} {α : Type} (κ : ℕ) (C : Finset (Fin 2))
    (p : ProbOracleComp (netSpec (JucIdealNetQ m) JucIdealNetR) α)
    (fSt : MultiSessionState 2 (Fin m) CommitmentState) :
    PMF (α × MultiSessionState 2 (Fin m) CommitmentState) :=
  Machine.closeEval
    ((corruptRouter C ((fcom.multiSession (Fin m)).toProtocol κ C)).runFrom
      (Machine.liftRightProgram _ p) fSt)

/-- `evalMultiFcomSimProg` maps `pure a` to `PMF.pure (a, fSt)`. -/
theorem evalMultiFcomSimProg_pure {m : ℕ} {α : Type} (κ : ℕ) (C : Finset (Fin 2)) (a : α)
    (fSt : MultiSessionState 2 (Fin m) CommitmentState) :
    evalMultiFcomSimProg κ C (pure a) fSt = PMF.pure (a, fSt) := by
  unfold evalMultiFcomSimProg
  rfl

/-- Bind law for `evalMultiFcomSimProg`. -/
theorem evalMultiFcomSimProg_bind {m : ℕ} {α β : Type} (κ : ℕ) (C : Finset (Fin 2))
    (p : ProbOracleComp (netSpec (JucIdealNetQ m) JucIdealNetR) α)
    (k : α → ProbOracleComp (netSpec (JucIdealNetQ m) JucIdealNetR) β)
    (fSt : MultiSessionState 2 (Fin m) CommitmentState) :
    evalMultiFcomSimProg κ C (p >>= k) fSt =
      (evalMultiFcomSimProg κ C p fSt).bind fun x => evalMultiFcomSimProg κ C (k x.1) x.2 := by
  dsimp only [evalMultiFcomSimProg]
  erw [Machine.liftRightProgram_bind, Machine.runFrom_bind, Machine.closeEval_bind]
  rfl

/-- Coin-oracle query law for `evalMultiFcomSimProg`. -/
theorem evalMultiFcomSimProg_query_coin {m : ℕ} (κ : ℕ) (C : Finset (Fin 2)) (n : ℕ)
    (fSt : MultiSessionState 2 (Fin m) CommitmentState) :
    evalMultiFcomSimProg κ C (OracleComp.query (.inl n)) fSt =
      (ProbComp.unifFin n).eval.map (·, fSt) := by
  dsimp only [evalMultiFcomSimProg]
  have hs : Machine.liftRightProgram
        (partySpec 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput)
        (OracleComp.query (spec := probOracleSpec (netSpec (JucIdealNetQ m) JucIdealNetR))
          (.inl n)) =
      ProbOracleComp.sample (ProbComp.unifFin n) :=
    Machine.liftRightProgram_sample _ (ProbComp.unifFin n)
  erw [hs, Machine.runFrom_sample, Machine.closeEval_map, Machine.closeEval_sample]
  rfl

/-- Backdoor query law for `evalMultiFcomSimProg` against `fcom.multiSession`. -/
theorem evalMultiFcomSimProg_query_inr {m : ℕ} (κ : ℕ) (C : Finset (Fin 2)) (j : Fin m)
    (bd : CommitmentBackdoor) (fSt : MultiSessionState 2 (Fin m) CommitmentState) :
    evalMultiFcomSimProg κ C (queryNet (.inr ⟨j, bd⟩)) fSt =
      let st0 := (fSt.sessions j).getD .idle
      let step := st0.stepBackdoor bd
      PMF.pure (.inr step.1,
        { fSt with sessions := Function.update fSt.sessions j (some step.2) }) := by
  have h := closeEval_ideal_queryNet_inr (fcom.multiSession (Fin m)) κ C ⟨j, bd⟩ fSt
  dsimp only [IdealFunctionality.multiSession, lazySessionStep, fcom, fcomVal, StateT.run] at h
  cases hs : fSt.sessions j <;>
    simp only [hs, Option.getD_none, Option.getD_some, pure_bind,
      ProbComp.eval_pure, PMF.pure_map] at h ⊢
  all_goals exact h

/-- Corrupted-party input query law for `evalMultiFcomSimProg` against `fcom.multiSession`. -/
theorem evalMultiFcomSimProg_query_inl_of_mem {m : ℕ} (κ : ℕ) {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∈ C) (j : Fin m) (inp : CommitmentInput)
    (fSt : MultiSessionState 2 (Fin m) CommitmentState) :
    evalMultiFcomSimProg κ C (queryNet (.inl (i, ⟨j, inp⟩))) fSt =
      let st0 := (fSt.sessions j).getD .idle
      let step := st0.stepInput 0 i inp
      PMF.pure (.inl step.1,
        { fSt with sessions := Function.update fSt.sessions j (some step.2) }) := by
  have h := closeEval_ideal_queryNet_inl (fcom.multiSession (Fin m)) κ C i ⟨j, inp⟩ fSt
  dsimp only [IdealFunctionality.multiSession, lazySessionStep, fcom, fcomVal, StateT.run] at h
  cases hs : fSt.sessions j <;>
    simp only [hi, ↓reduceIte, hs, Option.getD_none, Option.getD_some, pure_bind,
      ProbComp.eval_pure, PMF.pure_map] at h ⊢
  all_goals exact h

/-- Bind law for `evalMultiFcomSimProg` on a backdoor query to session `j`. -/
theorem evalMultiFcomSimProg_bind_query {m : ℕ} {α : Type} (κ : ℕ) (C : Finset (Fin 2))
    (j : Fin m) (fSt : MultiSessionState 2 (Fin m) CommitmentState)
    (k : JucIdealNetR → ProbOracleComp (netSpec (JucIdealNetQ m) JucIdealNetR) α) :
    let cs := (fSt.sessions j).getD .idle
    let fSt' := { fSt with sessions := Function.update fSt.sessions j (some cs) }
    evalMultiFcomSimProg κ C (queryNet (.inr ⟨j, .query⟩) >>= k) fSt =
      evalMultiFcomSimProg κ C (k (.inr cs.backdoorView)) fSt' := by
  rw [evalMultiFcomSimProg_bind, evalMultiFcomSimProg_query_inr, PMF.pure_bind]; rfl

/-- Evaluating an embedded private-coin sampler under `evalMultiFcomSimProg` leaves the ideal
state untouched. -/
theorem evalMultiFcomSimProg_sample {m : ℕ} {α : Type} (κ : ℕ) (C : Finset (Fin 2))
    (sp : ProbComp α) (fSt : MultiSessionState 2 (Fin m) CommitmentState) :
    evalMultiFcomSimProg κ C (ProbOracleComp.sample sp) fSt = sp.eval.map (·, fSt) := by
  dsimp only [evalMultiFcomSimProg]
  erw [Machine.liftRightProgram_sample, Machine.runFrom_sample, Machine.closeEval_map,
    Machine.closeEval_sample]
  rfl

/-- Bind law for `evalMultiFcomSimProg` on an embedded private-coin sampler. -/
theorem evalMultiFcomSimProg_bind_sample {m : ℕ} {α β : Type} (κ : ℕ)
    (C : Finset (Fin 2)) (sp : ProbComp α) (fSt : MultiSessionState 2 (Fin m) CommitmentState)
    (k : α → ProbOracleComp (netSpec (JucIdealNetQ m) JucIdealNetR) β) :
    evalMultiFcomSimProg κ C (ProbOracleComp.sample sp >>= k) fSt =
      sp.eval.bind fun a => evalMultiFcomSimProg κ C (k a) fSt := by
  rw [evalMultiFcomSimProg_bind, evalMultiFcomSimProg_sample, PMF.bind_map]; rfl

/-- Honest-party input query law for `evalMultiFcomSimProg` against `fcom.multiSession`. -/
theorem evalMultiFcomSimProg_query_inl_of_notMem {m : ℕ} (κ : ℕ) {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) (j : Fin m) (inp : CommitmentInput)
    (fSt : MultiSessionState 2 (Fin m) CommitmentState) :
    evalMultiFcomSimProg κ C (queryNet (.inl (i, ⟨j, inp⟩))) fSt = PMF.pure (.inl none, fSt) := by
  have h := closeEval_ideal_queryNet_inl (fcom.multiSession (Fin m)) κ C i ⟨j, inp⟩ fSt
  simp only [hi, ↓reduceIte] at h
  exact h

/-- Closed PMF step of an ideal multi-session `fcom` execution on an adversary query. -/
theorem closeEval_execIdeal_inr (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (m κ : ℕ)
    (C : Finset (Fin 2)) (q : JucCRSRoutedQ m) (stS : JucCRSSimState m)
    (fSt : MultiSessionState 2 (Fin m) CommitmentState) :
    Machine.closeEval
        (((execMachine (fcom.multiSession (Fin m)).toProtocol (jucCRSSim F d m) κ C).handle
          (.inr q)).run (stS, fSt)) =
      (evalMultiFcomSimProg κ C (((jucCRSSim F d m κ C).handle q).run stS) fSt).map
        fun ((reply, simState), idealState) => (reply, (simState, idealState)) :=
  Machine.closeEval_comp_handle (liftAdversary (jucCRSSim F d m κ C))
    (corruptRouter C ((fcom.multiSession (Fin m)).toProtocol κ C)) (.inr q) stS fSt

/-- Closed PMF step of an ideal multi-session `fcom` execution on a corrupted party's input. -/
theorem closeEval_execIdeal_inl_of_mem (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (m κ : ℕ)
    {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∈ C) (req : SubSessionInput (Fin m) CommitmentInput)
    (stS : JucCRSSimState m) (fSt : MultiSessionState 2 (Fin m) CommitmentState) :
    Machine.closeEval
        (((execMachine (fcom.multiSession (Fin m)).toProtocol (jucCRSSim F d m) κ C).handle
          (.inl (i, req))).run (stS, fSt)) = PMF.pure (none, (stS, fSt)) := by
  rw [execMachine_handle_inl_of_mem (fcom.multiSession (Fin m)).toProtocol (jucCRSSim F d m) κ C hi]
  exact Machine.closeEval_pure (none, (stS, fSt))

/-- Closed PMF step of an ideal multi-session `fcom` execution on an honest party's input. -/
theorem closeEval_execIdeal_inl_of_notMem (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (m κ : ℕ)
    {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∉ C) (req : SubSessionInput (Fin m) CommitmentInput)
    (stS : JucCRSSimState m) (fSt : MultiSessionState 2 (Fin m) CommitmentState) :
    Machine.closeEval
        (((execMachine (fcom.multiSession (Fin m)).toProtocol (jucCRSSim F d m) κ C).handle
          (.inl (i, req))).run (stS, fSt)) =
      let st0 := (fSt.sessions req.ssid).getD .idle
      let step := st0.stepInput 0 i req.input
      PMF.pure (step.1, (stS, { fSt with
        sessions := Function.update fSt.sessions req.ssid (some step.2) })) := by
  rw [execMachine_handle_inl_of_notMem (fcom.multiSession (Fin m)).toProtocol
      (jucCRSSim F d m) κ C hi req (stS, fSt),
    Machine.closeEval_map]
  dsimp only [IdealFunctionality.toProtocol, IdealFunctionality.multiSession, lazySessionStep,
    fcom, fcomVal, StateT.run]
  rw [Machine.closeEval_sample]
  cases hs : fSt.sessions req.ssid <;>
    simp only [Option.getD_none, Option.getD_some, pure_bind, ProbComp.eval_pure, PMF.pure_map] <;>
    rfl

end JointStateCRSInternal

end Cslib.Crypto.Protocols.UC.JointStateCRS
