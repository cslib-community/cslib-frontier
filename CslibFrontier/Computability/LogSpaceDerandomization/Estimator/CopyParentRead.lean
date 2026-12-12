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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FoldRight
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

/-- The reserved copy entry runs on the installed stack. The three
callbacks use the original entry in their waiting history and run with the
space left after its suspended frame. -/
structure EntryRun (T : ProcSystem ea ep eq eb es) (q : Q) (route : Request → Q)
    (fallback : R) where
  /-- Read the guard result or parent digit from a host reply. -/
  decode : B → Answer R
  /-- Return the copy digit as a host reply. -/
  encode : R → B
  /-- The uniform overhead for the finite tag, phase, and framing. -/
  overhead : ℕ
  /-- Run the reserved entry with certified enter, read, and restore callbacks. -/
  calls : ∀ (a : α) (waiting : List T.Frame) (s : S) (out : R × S)
      (wide : Q → S → B × S) (Inv : S → Prop) (AnswerOk : B → Prop)
      (W budget : ℕ) (need : Request → ℕ),
      let narrow : Request → S → Answer R × S := fun action state =>
        (wide (route action) state).map decode id
      let charge := 2 * (eq q).length + overhead
      (proc fallback).raw.RunsTo () narrow ((proc fallback).start (), none) s out →
      (T.encFrame (q, none)).length ≤ W → charge ≤ W →
      (∀ state, Inv state → (es state).length ≤ W) → Inv s → AnswerOk (encode out.1) →
      (∀ action, charge + need action ≤ budget) →
      (∀ (action : Request) (saved : T.Frame) (state : S), saved.1 = q →
        (T.encFrame saved).length + 1 ≤ charge → Inv state →
        Inv (wide (route action) state).2 ∧
          Calls T.body T.encFrame es a W (saved :: waiting) (((route action, none), none), state)
            (need action) (wide (route action) state) AnswerOk) →
      Calls T.body T.encFrame es a W waiting (((q, none), none), s)
        budget (out.map encode id) AnswerOk

/-- Express a certified entry using equal request labels while keeping its
reply codec and frame overhead available to the caller. -/
@[expose] def EntryRun.relabel {T : ProcSystem ea ep eq eb es} {q q' : Q}
    {route route' : Request → Q} {fallback : R} (run : EntryRun T q route fallback)
    (rootEq : q = q') (routeEq : route = route') : EntryRun T q' route' fallback where
  decode := run.decode
  encode := run.encode
  overhead := run.overhead
  calls := by subst q'; subst route'; exact run.calls

private def hostTrace (P : ProcSystem ea ep eq eb es)
    {Z : Type} (x : Q × List (Q × Z)) : Q × List P.Frame :=
  (x.1, x.2.map fun f => (f.1, none))

private theorem hostTrace_space (P : ProcSystem ea ep eq eb es)
    {Z : Type} {ez : Z ↪ List Bool} :
    let _ := P.finite
    let enc := ProcSystem.encRequestStack eq ez
    ComputableInSpace (hostTrace P) enc (ProcSystem.encRequestStack eq (encOption P.encZ))
      fun x => (enc x).length := by
  let _ := P.finite
  exact budget_prod (fst eq _) (budget_listMap
    (budget_prod (fst eq ez) (budget_const (encB := encOption P.encZ) none)) (snd eq _))

variable (P : ProcSystem ea ep eq eb es) (entry : Q → Bool)
  (entrySpace : ComputableInSpace entry eq encBool fun x => (eq x).length)
  (fallback : R) (route : Request → Q) (decode : B → Answer R)
  (decodeSpace : ComputableInSpace decode eb (encFinite (Answer R)) fun x => (eb x).length)
  (encode : R → B)
  (encodeSpace : ComputableInSpace encode (encFinite R) eb fun x => (encFinite R x).length)

/-- Route a reserved host request to the copy parent controller. Host procedures
can issue that request directly. The entry and its three actions remain on the
same stack and the original request history is replayed with local states erased. -/
noncomputable def withHostStack :
    ProcSystem ea ep eq eb es := by
  let _ := P.finite
  let controller : P.κ ⊕ Unit → RawProc ep eq eb eb :=
    Sum.elim P.proc
      (fun _ => (hostProc fallback route decode decodeSpace encode encodeSpace).raw)
  let frameEncoding := encOption (encSigma (encFinite (P.κ ⊕ Unit)) fun k => (controller k).enc)
  let traceEncoding := ProcSystem.encRequestStack eq frameEncoding
  refine {
    κ := P.κ ⊕ Unit
    finite := inferInstance
    kind := fun q => if entry q then some (.inr ()) else (P.kind q).map Sum.inl
    proc := controller
    par := fun (trace, a) => P.par (hostTrace P trace, a)
    leaf := fun ((trace, s), a) => P.leaf ((hostTrace P trace, s), a)
    kind_space := ?_
    leaf_space := ?_
    par_space := ?_ }
  · let target := encOption (encFinite (P.κ ⊕ Unit))
    have tag : ComputableInSpace (fun k : Option P.κ => k.map Sum.inl)
        (encOption (encFinite P.κ)) target fun k => (encOption (encFinite P.κ) k).length :=
      budget_finite (fun k : Option P.κ => k.map Sum.inl) (budget_id (.refl _))
    let copyKind : Option (P.κ ⊕ Unit) := some (.inr ())
    exact budget_ite entrySpace (budget_const copyKind) (budget_comp_linear tag P.kind_space)
  · let regs := encPair traceEncoding es
    let V (x : _ × α) := (regs x.1).length + (ea x.2).length.log2
    have cover : CoversContext regs ea V := .refl _
    have input : (fun x : _ × α => (ea x.2).length.log2) ≼ V :=
      .of_le fun _ => Nat.le_add_left _ _
    have live := budget_registers cover
    have args := budget_prod (budget_comp_linear (hostTrace_space P) live.fst') live.snd'
    exact budget_let (S := fun a => (ea a).length.log2) args P.leaf_space cover input
  · let V (x : _ × α) := (traceEncoding x.1).length + (ea x.2).length.log2
    have cover : CoversContext traceEncoding ea V := .refl _
    have input : (fun x : _ × α => (ea x.2).length.log2) ≼ V :=
      .of_le fun _ => Nat.le_add_left _ _
    have trace := budget_comp_linear (hostTrace_space P) (budget_registers cover)
    exact budget_let (S := fun a => (ea a).length.log2) trace P.par_space cover input

/-- A recognized request dispatches to the copy parent controller. -/
theorem withHostStack_entry (q : Q) (h : entry q = true) :
    let sys := withHostStack P entry entrySpace fallback route decode decodeSpace encode encodeSpace
    ∃ k : sys.κ, sys.kind q = some k ∧
      sys.proc k = (hostProc (ep := ep) (eq := eq) fallback route
        decode decodeSpace encode encodeSpace).raw := by
  exact ⟨.inr (), ite_eq_left h, rfl⟩

local notation "installed" =>
  withHostStack P entry entrySpace fallback route decode decodeSpace encode encodeSpace

/-- Give the reserved entry a run on the installed evaluator using the
script's finite phases. The frame charge includes the actual encoded entry
request, both tags, and the stack delimiter. -/
noncomputable def withHostStack_entryRun (q : Q) (selected : entry q = true) :
    EntryRun (installed) q route fallback := by
  let tag : (installed).κ := by
    change P.κ ⊕ Unit
    exact Sum.inr ()
  have kind : (installed).kind q = some tag := by
    change (if entry q then some (Sum.inr ()) else (P.kind q).map Sum.inl) = some (Sum.inr ())
    exact ite_eq_left selected
  let host := hostProc (ep := ep) (eq := eq) fallback route decode decodeSpace encode encodeSpace
  let bounded := hostProc_saves (ep := ep) (eq := eq) fallback route decode decodeSpace
    encode encodeSpace
  let C := bounded.choose
  let overhead := 2 * Nat.card (installed).κ + C + 4
  refine ⟨decode, encode, overhead, ?_⟩
  intro a waiting s out wide Inv AnswerOk W budget need narrow charge run entryRoom room stateRoom
    live accepted affordable subcall
  let args := (installed).par ((q, waiting), a)
  have execution := hostProc_runsTo (ep := ep) (eq := eq) fallback route decode decodeSpace
    encode encodeSpace args s out narrow wide (fun _ _ => rfl) run
  have ran : ((installed).proc tag).RunsTo args wide
      (((installed).proc tag).start args, none) s (out.map encode id) := by
    change host.raw.RunsTo args wide (host.start args, none) s (out.map encode id)
    exact execution
  have frame {z child} (saved : ((installed).proc tag).Saves args z child) :
      ((installed).encFrame (q, some ⟨tag, z⟩)).length + 1 ≤ charge ∧
        ∃ action : Request, child = route action := by
    have save : host.Saves args z child := saved
    obtain ⟨localRoom, action, outRoute⟩ := bounded.choose_spec save
    refine ⟨?_, action, outRoute⟩
    let _ := (installed).finite
    rw [ProcSystem.length_encFrame_some]
    have tagRoom := (length_encFinite_lt tag).le
    change (host.enc z).length ≤ C at localRoom
    change 2 * (eq q).length + 2 * (encFinite (installed).κ tag).length +
      (host.enc z).length + 3 + 1 ≤ 2 * (eq q).length + (2 * Nat.card (installed).κ + C + 4)
    omega
  refine (installed).calls_raw (Inv := Inv) kind rfl ran entryRoom ?_ stateRoom ?_ live accepted
  · intro z child saved
    have paid := (frame saved).1
    omega
  · intro z child state saved ready
    obtain ⟨paid, action, rfl⟩ := frame saved
    obtain ⟨preserves, childRun⟩ := subcall action (q, some ⟨tag, z⟩) state rfl paid ready
    exact ⟨preserves, need action, (Nat.add_le_add_right paid _).trans (affordable action),
      childRun⟩

/-- The installed entry uses the supplied guard decoder and digit encoder. -/
theorem withHostStack_entryRun_codecs (q : Q) (selected : entry q = true) :
    let run := withHostStack_entryRun P entry entrySpace fallback route decode decodeSpace
      encode encodeSpace q selected
    run.decode = decode ∧ run.encode = encode := by
  unfold withHostStack_entryRun
  exact ⟨rfl, rfl⟩

/-- The parent controller forwards all requests except its reserved entry,
with the same parameters and one additional finite kind tag. -/
noncomputable def withHostStack_forwarding : P.Forwarding (installed) := by
  let tag : P.κ ↪ (installed).κ := ⟨Sum.inl, Sum.inl_injective⟩
  let frame := P.forwardFrame (installed) id tag (fun _ z => z)
  let projection (l : List (installed).Frame) : List P.Frame :=
    l.map fun f => (f.1, none)
  refine {
    request := id
    frame := frame
    frame_request := fun _ => rfl
    waiting := projection
    waiting_erase := ?_
    push := fun _ _ => rfl
    admits := fun q => entry q = false
    step := ?_
    factor := 2 * Nat.card (installed).κ + 1
    charge := P.forwardFrame_charge (installed) id tag (fun _ z => z) 0
      (fun _ => le_rfl) (fun _ _ => le_rfl) }
  · intro l
    simp only [projection, List.map_map, Function.comp_def]
  · rintro a waiting ⟨⟨q, saved⟩, reply⟩ s openHost
    have selected : (installed).kind q = (P.kind q).map tag := by
      change (if entry q then some (.inr ()) else (P.kind q).map Sum.inl) = _
      have closed : entry q ≠ true := by simp [show entry q = false from openHost]
      exact ite_eq_right closed
    cases hk : P.kind q with
    | none =>
      rw [hk, Option.map_none] at selected
      change (installed).body (((((q, (frame (q, saved)).2), reply), waiting), s), a) = _
      rw [(installed).body_leaf_of_kind selected, P.body_leaf_of_kind hk]
      rfl
    | some k =>
      rw [hk, Option.map_some] at selected
      apply P.body_forward_proc (installed) id tag (fun _ z => z) a (projection waiting)
        waiting q k hk selected
      intro state answer
      change (P.proc k).again (P.par ((q, projection waiting), a)) (state.map id) answer = _
      rw [show state.map id = state by cases state <;> rfl]
      cases (P.proc k).again (P.par ((q, projection waiting), a)) state answer <;> rfl

/-- Installing the reserved entry preserves the request and empty local state
of a fresh host frame. -/
theorem withHostStack_forwarding_empty (q : Q) :
    (withHostStack_forwarding P entry entrySpace fallback route
      decode decodeSpace encode encodeSpace).frame (q, none) = (q, none) := by
  unfold withHostStack_forwarding
  rfl

/-- The reserved entry is the only request consumed by the parent controller. -/
theorem withHostStack_forwarding_admits (q : Q) :
    (withHostStack_forwarding P entry entrySpace fallback route
      decode decodeSpace encode encodeSpace).admits q ↔ entry q = false :=
  Iff.rfl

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

/-- The restoring result depends on the state returned by the final action.
Its reply flag is immaterial once the read has supplied a digit. -/
theorem run_proc_of_answers {S R : Type} [Finite R] (fallback : R)
    (answer : Request → S → Answer R × S) (s moved back : S) (accepted : Bool) (value : R)
    (entry : answer .enter s = (.inl accepted, moved))
    (read : answer .read moved = (.inr value, moved))
    (restore : (answer .restore moved).2 = back) :
    ((proc fallback).script ()).run answer s =
      if accepted then (value, back) else (fallback, moved) := by
  cases accepted
  · simp only [proc, script, Script.run_ask, Script.run_ret, entry,
      Bool.false_eq_true, ↓reduceIte]
  · simp only [proc, script, Script.run_ask, Script.run_ret, entry, read, restore,
      reply, Sum.elim_inr, id_eq, ↓reduceIte]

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
