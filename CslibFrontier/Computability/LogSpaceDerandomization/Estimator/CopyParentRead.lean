/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CursorMoves
public import CslibFrontier.Computability.StreamArithmetic.NumProc
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcSystemEval
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcAnswer
import Mathlib.Tactic.DeriveFintype

/-!
# Reading at the parent of a copy

A copy can ask its parent for a digit or a port test without storing the source cursor.
It enters through its source symbol, reads the answer at the parent, and appends the same
source symbol to restore the cursor. A rejected entry needs no parent answer.
For terminal motion, a successful child can return directly at its destination. On failure
the child leaves the cursor at the source parent, so the same restore request applies.

## Main results

* `CopyParentRead.run_proc`: the three local operations and their result.
* `CopyParentRead.run_proc_of_copy`: the accepted read uses the mathematical parent and
  restores the original cursor when the read preserves it.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment.CopyParentRead

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Cslib.StreamArithmetic

/-- The three actions of a copy read. The caller reconstructs the source symbol, child task
and digit place from the waiting frames. -/
inductive Request where
  /-- Enter the parent through the source symbol. -/
  | enter
  /-- Obtain the row or detector digit at the parent. -/
  | read
  /-- Restore the source cursor through the source symbol. -/
  | restore
  deriving Fintype

/-- The entry result or the answer to the operation at the parent. -/
abbrev Answer (R : Type) := Bool ⊕ R

noncomputable section

private inductive Phase (R : Type) where
  | start
  | entered
  | reading
  | restoring (result : R)
  deriving Fintype

private instance {R : Type} [Finite R] : Finite (Phase R) :=
  letI : Fintype R := Fintype.ofFinite R
  Finite.of_fintype _

private def reply {R : Type} (fallback : R) : Answer R → R := Sum.elim (fun _ => fallback) id

private def view {R : Type} (fallback : R) (restoreAfter : R → Bool) :
    Phase R × Option (Answer R) → (Phase R × Request) ⊕ R
  | (.start, _) => .inl (.entered, .enter)
  | (.entered, some (.inl true)) => .inl (.reading, .read)
  | (.entered, _) => .inr fallback
  | (.reading, some a) =>
    let result := reply fallback a
    if restoreAfter result then .inl (.restoring result, .restore) else .inr result
  | (.reading, none) => .inr fallback
  | (.restoring result, _) => .inr result

private def script {R : Type} (fallback : R) (restoreAfter : R → Bool) :
    Script Request (Answer R) R :=
  .ask .enter fun
    | .inl true => .ask .read fun a =>
      let r := reply fallback a
      if restoreAfter r then .ask .restore fun _ => .ret r else .ret r
    | _ => .ret fallback

/-- Read a finite answer at the parent. By default, restore the cursor afterward. A terminal
caller may use the answer to decide whether to restore. -/
noncomputable def proc {R : Type} [Finite R] (fallback : R)
    (restoreAfter : R → Bool := fun _ => true) :
    Proc encUnit (encFinite Request) (encFinite (Answer R)) (encFinite R) where
  Z := Phase R
  enc := encFinite _
  start _ := .start
  view x := view fallback restoreAfter x.2
  script _ := script fallback restoreAfter
  Saves _ z q := ∃ state, view fallback restoreAfter state = .inl (z, q)
  Res _ _ := True
  start_space := budget_const _
  view_space := of_finite _
  follows := by
    intro x
    refine ⟨.entered, rfl, ⟨(.start, none), rfl⟩, ?_⟩
    rintro (accepted | _)
    · cases accepted
      · rfl
      · refine ⟨.reading, rfl, ⟨(.entered, some (.inl true)), rfl⟩, fun a => ?_⟩
        dsimp only
        by_cases h : restoreAfter (reply fallback a)
        · rw [ite_eq_left h]
          have hv : view fallback restoreAfter (.reading, some a) =
              .inl (.restoring (reply fallback a), .restore) := by
            simp only [view, h, ↓reduceIte]
          exact ⟨.restoring (reply fallback a), hv, ⟨(.reading, some a), hv⟩, fun _ => rfl⟩
        · rw [ite_eq_right h]
          simp only [Script.Follows, view, h, Bool.false_eq_true, ↓reduceIte]
    · rfl
  all := by
    have h (q : Script Request (Answer R) R) : q.All (fun _ => True) := by
      induction q with
      | pure => trivial
      | liftBind _ _ ih => exact ih
    exact fun _ => h (script fallback restoreAfter)

/-- The saved frame and child request have fixed finite size. -/
theorem proc_lengths {R : Type} [Finite R] (fallback : R)
    (restoreAfter : R → Bool := fun _ => true) :
    ∃ C : ℕ, ∀ (z : (proc fallback restoreAfter).Z) (q : Request),
      ((proc fallback restoreAfter).enc z).length + (encFinite Request q).length ≤ C :=
  ⟨Nat.card (Phase R) + Nat.card Request, fun z q =>
    Nat.add_le_add (length_encFinite_lt (α := Phase R) z).le (length_encFinite_lt q).le⟩

section HostStack

variable {α Q B R S : Type} [Finite R]
  {ep : α ↪ List Bool} {eq : Q ↪ List Bool} {eb : B ↪ List Bool}

variable (fallback : R) (route : Request → Q)
  (decode : B → Answer R)
  (decodeSpace : ComputableInSpace decode eb (encFinite (Answer R)) fun x => (eb x).length)
  (encode : R → B)
  (encodeSpace : ComputableInSpace encode (encFinite R) eb fun x => (encFinite R x).length)

/-- Place the restoring copy controller on a host stack. Its three requests are
fixed tags, so the saved controller never stores the parent cursor or child row. -/
noncomputable def hostProc : Proc ep eq eb eb :=
  let step := (proc fallback).comap (fun _ : α => ()) (budget_const ())
  let routed := step.mapAsk (fun x => route x.2)
    (budget_comp_linear (of_finite route) (snd ep (encFinite Request)))
  let answered := routed.mapAns decode decodeSpace
  answered.map (fun x => encode x.2) (budget_comp_linear encodeSpace (snd ep (encFinite R)))

/-- The host controller preserves the narrow copy run, translating each incoming
reply and returning the weighted digit in the host reply format. -/
theorem hostProc_runsTo (args : α) (s : S) (out : R × S)
    (narrow : Request → S → Answer R × S) (wide : Q → S → B × S)
    (agree : ∀ q live, (wide (route q) live).map decode id = narrow q live)
    (ran : (proc fallback).raw.RunsTo () narrow ((proc fallback).start (), none) s out) :
    let k := hostProc (ep := ep) (eq := eq) fallback route decode decodeSpace encode encodeSpace
    k.raw.RunsTo args wide (k.start args, none) s (out.map encode id) := by
  intro k
  have original := (proc fallback).runsTo_raw () narrow s
  have result := original.unique ran
  have lifted := k.runsTo_raw args wide s
  suffices eq : (k.script args).run wide s = out.map encode id by
    exact eq ▸ lifted
  let routeOracle (q : Q) (live : S) := (wide q live).map decode id
  simp only [k, hostProc, Proc.script_map, Script.run_bind]
  rw [Proc.run_mapAns _ decodeSpace (oracle := routeOracle) (fun _ _ => rfl)]
  change (let result := (((proc fallback).script ()).mapAsk route).run routeOracle s
    (encode result.1, result.2)) = _
  rw [Proc.run_mapAsk route _ agree, result]
  rfl

/-- Only one of the three fixed requests can suspend the host copy controller,
and the saved phase has a uniform encoded length. -/
theorem hostProc_saves :
    let k := hostProc (ep := ep) (eq := eq) fallback route decode decodeSpace encode encodeSpace
    ∃ C : ℕ, ∀ {args : α} {z : k.Z} {q : Q}, k.Saves args z q →
      (k.enc z).length ≤ C ∧ ∃ action : Request, q = route action := by
  intro k
  obtain ⟨C, bound⟩ := proc_lengths fallback
  refine ⟨C, ?_⟩
  intro args z q saved
  obtain ⟨action, _, rfl⟩ := saved
  exact ⟨(Nat.le_add_right ..).trans (bound z action), action, rfl⟩

end HostStack

section Install

variable {α Par Q B R S : Type} [Finite R]
  {ea : α ↪ List Bool} {ep : Par ↪ List Bool} {eq : Q ↪ List Bool}
  {eb : B ↪ List Bool} {es : S ↪ List Bool}

private def ordinaryRequest : Q ⊕ Unit → Option Q :=
  Sum.elim some (fun _ => none)

private def hostTrace (P : ProcSystem ea ep eq eb es) (idle : Q)
    {Z : Type} (x : (Q ⊕ Unit) × List ((Q ⊕ Unit) × Z)) : Q × List P.Frame :=
  ((ordinaryRequest x.1).getD idle,
    x.2.filterMap fun f => (ordinaryRequest f.1).map (fun q => (q, none)))

private theorem hostTrace_space (P : ProcSystem ea ep eq eb es) (idle : Q)
    {Z : Type} {ez : Z ↪ List Bool} :
    let _ := P.finite
    let enc := ProcSystem.encRequestStack (encSum eq encUnit) ez
    ComputableInSpace (hostTrace P idle) enc (ProcSystem.encRequestStack eq (encOption P.encZ))
      fun x => (enc x).length := by
  let _ := P.finite
  exact ProcSystem.projectRequests_space ordinaryRequest idle (none : Option (Σ k, (P.proc k).Z))
    (sumElim (budget_optionSome (budget_id (.refl _))) (budget_const none))

variable (P : ProcSystem ea ep eq eb es) (idle : Q)
  (fallback : R) (route : Request → Q) (decode : B → Answer R)
  (decodeSpace : ComputableInSpace decode eb (encFinite (Answer R)) fun x => (eb x).length)
  (encode : R → B)
  (encodeSpace : ComputableInSpace encode (encFinite R) eb fun x => (encFinite R x).length)

/-- Install a copy parent entry on a request-replaying host. The three copy actions
go to ordinary host requests and execute on this same stack. Host parameter and
leaf reconstruction see the original request history with procedure states erased. -/
noncomputable def withHostStack :
    ProcSystem ea ep (encSum eq encUnit) eb es := by
  let _ := P.finite
  let enc := encSum eq encUnit
  let controller : P.κ ⊕ Unit → RawProc ep enc eb eb :=
    Sum.elim (fun k => (P.proc k).mapAsk (fun x => .inl x.2)
      (budget_sumInl (encC := encUnit) (snd ep eq)))
      (fun _ => (hostProc fallback (Sum.inl ∘ route) decode decodeSpace encode encodeSpace).raw)
  let frameEncoding := encOption (encSigma (encFinite (P.κ ⊕ Unit)) fun k => (controller k).enc)
  let traceEncoding := ProcSystem.encRequestStack enc frameEncoding
  refine {
    κ := P.κ ⊕ Unit
    finite := inferInstance
    kind := Sum.elim (fun q => (P.kind q).map Sum.inl) (fun _ => some (.inr ()))
    proc := controller
    par := fun (trace, a) => P.par (hostTrace P idle trace, a)
    leaf := fun ((trace, s), a) => P.leaf ((hostTrace P idle trace, s), a)
    kind_space := ?_
    leaf_space := ?_
    par_space := ?_ }
  · let target := encOption (encFinite (P.κ ⊕ Unit))
    have tag : ComputableInSpace (fun k : Option P.κ => k.map Sum.inl)
        (encOption (encFinite P.κ)) target fun k => (encOption (encFinite P.κ) k).length :=
      budget_finite (fun k : Option P.κ => k.map Sum.inl) (budget_id (.refl _))
    let copyKind : Option (P.κ ⊕ Unit) := some (.inr ())
    exact sumElim (budget_comp_linear tag P.kind_space) (budget_const copyKind)
  · let regs := encPair traceEncoding es
    let V (x : _ × α) := (regs x.1).length + (ea x.2).length.log2
    have cover : CoversContext regs ea V := .refl _
    have input : (fun x : _ × α => (ea x.2).length.log2) ≼ V :=
      .of_le fun _ => Nat.le_add_left _ _
    have live := budget_registers cover
    have args := budget_prod (budget_comp_linear (hostTrace_space P idle) live.fst') live.snd'
    exact budget_let (S := fun a => (ea a).length.log2) args P.leaf_space cover input
  · let V (x : _ × α) := (traceEncoding x.1).length + (ea x.2).length.log2
    have cover : CoversContext traceEncoding ea V := .refl _
    have input : (fun x : _ × α => (ea x.2).length.log2) ≼ V :=
      .of_le fun _ => Nat.le_add_left _ _
    have trace := budget_comp_linear (hostTrace_space P idle) (budget_registers cover)
    exact budget_let (S := fun a => (ea a).length.log2) trace P.par_space cover input

/-- The added entry dispatches to the copy parent controller. -/
theorem withHostStack_entry :
    let sys := withHostStack P idle fallback route decode decodeSpace encode encodeSpace
    ∃ k : sys.κ, sys.kind (.inr ()) = some k ∧
      sys.proc k =
        (hostProc (ep := ep) (eq := encSum eq encUnit) fallback (Sum.inl ∘ route)
          decode decodeSpace encode encodeSpace).raw :=
  ⟨.inr (), rfl, rfl⟩

end Install

/-- Interpret the entry, read, and restore requests. -/
def oracle {S R : Type} (enter : S → Bool × S) (read : S → R × S) (restore : S → S) :
    Request → S → Answer R × S
  | .enter, s => (.inl (enter s).1, (enter s).2)
  | .read, s => (.inr (read s).1, (read s).2)
  | .restore, s => (.inl true, restore s)

/-- Entry and restoration return guard replies. -/
theorem oracle_local {S R : Type} (enter : S → Bool × S) (read : S → R × S)
    (restore : S → S) (s : S) :
    oracle enter read restore .enter s = (.inl (enter s).1, (enter s).2) ∧
    oracle enter read restore .restore s = (.inl true, restore s) := ⟨rfl, rfl⟩

/-- The read request passes through the parent's answer and its resulting state. -/
theorem oracle_read {S R : Type} (enter : S → Bool × S) (read : S → R × S)
    (restore : S → S) (s : S) :
    oracle enter read restore .read s = ((read s).map Sum.inr id) := by
  rfl

/-- On accepted entry the run returns the parent operation's answer. The configured predicate
determines whether the procedure restores the cursor before returning. -/
theorem run_proc_if {S R : Type} [Finite R] (fallback : R) (restoreAfter : R → Bool)
    (enter : S → Bool × S)
    (read : S → R × S) (restore : S → S) (s : S) :
    ((proc fallback restoreAfter).script ()).run (oracle enter read restore) s =
      if (enter s).1 then
        let r := read (enter s).2
        (r.1, if restoreAfter r.1 then restore r.2 else r.2)
      else (fallback, (enter s).2) := by
  cases he : enter s with
  | mk accepted z =>
    cases accepted
    · simp only [proc, script, Script.run_ask, Script.run_ret, oracle, he,
        Bool.false_eq_true, ↓reduceIte]
    · by_cases hr : restoreAfter (read z).1 <;>
        simp only [proc, script, Script.run_ask, Script.run_ret, oracle, he, reply,
          Sum.elim_inr, id_eq, hr, ↓reduceIte, Bool.false_eq_true]

/-- Restore the cursor unconditionally after an accepted parent read. -/
theorem run_proc {S R : Type} [Finite R] (fallback : R) (enter : S → Bool × S)
    (read : S → R × S) (restore : S → S) (s : S) :
    ((proc fallback).script ()).run (oracle enter read restore) s =
      if (enter s).1 then
        let r := read (enter s).2
        (r.1, restore r.2)
      else (fallback, (enter s).2) := by
  simpa using
    run_proc_if fallback (fun _ => true) enter read restore s

/-- The guarded digit at a copy vertex, from a digit function evaluated at its parent. -/
@[expose] def digit {m : ℕ} (i : Fin (m + 1)) (atParent : ℕ → Dig) (x : ℕ) : Dig :=
  let move := copyEnter m i x
  if move.1 then atParent move.2 else zeroDig

/-- Use the checked copy entry and completion leaves. A matching source symbol moves to its
parent before the digit read and restores the original vertex afterward. -/
theorem run_proc_of_copy {HP : Matrix.FourthRootHierarchyParams 16 1 16 32 8}
    {P : ℕ} [Fact P.Prime] (i : Fin (HP.m + 1)) (x : ZMod P)
    (hi : HierarchyBase.symbol HP x = i) (read : ℕ → Dig × ℕ)
    (hr : (read (HierarchyBase.parent HP x).val).2 = (HierarchyBase.parent HP x).val) :
    ((proc zeroDig).script ()).run (oracle (copyEnter HP.m i) read
      (fun z => (copyComplete HP.m P i z).2)) x.val =
      ((read (HierarchyBase.parent HP x).val).1, x.val) := by
  let parent := HierarchyBase.parent HP x
  have he := (copyEnter_eq_true_iff i x parent).mpr ⟨hi, rfl⟩
  have hc := (copyEnter_eq_true_iff_copyComplete x.val_lt).mp he
  rw [run_proc, he]
  change ((read parent.val).1, (copyComplete HP.m P i (read parent.val).2).2) = _
  have hr' : (read parent.val).2 = parent.val := hr
  rw [hr', hc]

/-- Realize a guarded parent digit with the reversible copy moves. The read callback is
constrained only when the copy symbol matches. -/
theorem run_digit {HP : Matrix.FourthRootHierarchyParams 16 1 16 32 8}
    {P : ℕ} [Fact P.Prime] (i : Fin (HP.m + 1)) (x : ZMod P)
    (atParent : ℕ → Dig) (read : ℕ → Dig × ℕ)
    (hr : HierarchyBase.symbol HP x = i →
      let z := (HierarchyBase.parent HP x).val
      read z = (atParent z, z)) :
    ((proc zeroDig).script ()).run (oracle (copyEnter HP.m i) read
      (fun z => (copyComplete HP.m P i z).2)) x.val = (digit i atParent x.val, x.val) := by
  by_cases hi : HierarchyBase.symbol HP x = i
  · have he := (copyEnter_eq_true_iff i x (HierarchyBase.parent HP x)).mpr ⟨hi, rfl⟩
    rw [run_proc_of_copy i x hi read (congrArg Prod.snd (hr hi))]
    simp only [digit, he, ↓reduceIte, hr hi]
  · simp [run_proc, digit, copyEnter_of_symbol_ne i x hi]

end

end Matrix.HierarchyParams.H4RankEnvironment.CopyParentRead
