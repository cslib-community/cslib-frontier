/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FiniteSigma
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.RawProc
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp

/-!
# Systems of procedures

Finitely many procedures that call each other, as one recursion. A frame holds the request that it
answers and the frame of the procedure of this request. The parameters of a procedure are not
stored: they are computed from the request, the waiting frames and the input. A leaf reads the
state as well and may change it. So only what the procedures save at their requests is charged along
a chain of calls.

To evaluate a system, one gives an answer for every request and shows that the script of its
procedure, run with these answers, returns it (`ProcSystem.calls_proc`), by induction along the
calls.

## Main definitions

* `Turing.MultiTapeTM.ProcSystem`: systems of procedures.
* `Turing.MultiTapeTM.ProcSystem.body`: the body of the recursion.

## Main results

* `Turing.MultiTapeTM.ProcSystem.calls_leaf`, `Turing.MultiTapeTM.ProcSystem.calls_raw`,
  `Turing.MultiTapeTM.ProcSystem.calls_proc`: the runs of a request.
* `Turing.MultiTapeTM.ProcSystem.computableInSpace_with_answers`: the value of a system in
  small space, with an input-dependent bound on its answers.
* `Turing.MultiTapeTM.ProcSystem.computableInSpace`: the same with a fixed answer-size bound.
-/

public section

namespace Turing.MultiTapeTM

open ComputableInSpace Cslib.Encoding

/-- A system of procedures. The kind of a request is a procedure, or a *leaf*, which answers at once
and may change the state. The parameters of a request are computed from the waiting frames and the
input; a leaf also reads the state. -/
structure ProcSystem {α Par Req β σ : Type} (encA : α ↪ List Bool) (encPar : Par ↪ List Bool)
    (encReq : Req ↪ List Bool) (encB : β ↪ List Bool) (encS : σ ↪ List Bool) where
  /-- The kinds of procedures. -/
  κ : Type
  finite : Finite κ
  /-- The kind of a request; a request without a kind is a leaf. -/
  kind : Req → Option κ
  /-- The procedures. -/
  proc : κ → RawProc encPar encReq encB encB
  /-- The answers of the leaves. -/
  leaf : (((Req × List (Req × Option (Σ k, (proc k).Z))) × σ) × α) → β × σ
  /-- The parameters of a request above waiting frames. -/
  par : (Req × List (Req × Option (Σ k, (proc k).Z))) × α → Par
  kind_space : ComputableInSpace kind encReq (encOption (encFinite _)) fun q => (encReq q).length
  leaf_space : ComputableInSpace leaf
    (encPair (encPair (encPair encReq (encList (encPair encReq (encOption
      (encSigma (encFinite _) fun k => (proc k).enc))))) encS) encA) (encPair encB encS) fun x =>
        (encPair (encPair encReq (encList (encPair encReq (encOption
          (encSigma (encFinite _) fun k => (proc k).enc))))) encS x.1).length +
            Nat.log2 (encA x.2).length
  par_space : ComputableInSpace par
    (encPair (encPair encReq (encList (encPair encReq (encOption
      (encSigma (encFinite _) fun k => (proc k).enc))))) encA) encPar fun x =>
        (encPair encReq (encList (encPair encReq (encOption
          (encSigma (encFinite _) fun k => (proc k).enc)))) x.1).length + Nat.log2 (encA x.2).length

namespace ProcSystem

variable {α Par Req β σ : Type} {encA : α ↪ List Bool} {encPar : Par ↪ List Bool}
  {encReq : Req ↪ List Bool} {encB : β ↪ List Bool} {encS : σ ↪ List Bool}
  (P : ProcSystem encA encPar encReq encB encS)

/-- The frames: a request, and the frame of its procedure unless it has not started. -/
abbrev Frame : Type := Req × Option (Σ k, (P.proc k).Z)

/-- The encoding of the frames of the procedures. -/
noncomputable abbrev encZ : (Σ k, (P.proc k).Z) ↪ List Bool :=
  let _ := P.finite
  encSigma (encFinite _) fun k => (P.proc k).enc

/-- The encoding of the frames. -/
noncomputable abbrev encFrame : P.Frame ↪ List Bool :=
  let _ := P.finite
  encPair encReq (encOption P.encZ)

/-- A suspended frame delimits its incoming request and kind, then stores its local
state. The option tag and both delimiters contribute three bits. -/
theorem length_encFrame_some (q : Req) (k : P.κ) (z : (P.proc k).Z) :
    let _ := P.finite
    (P.encFrame (q, some ⟨k, z⟩)).length =
      2 * (encReq q).length + 2 * (encFinite P.κ k).length + ((P.proc k).enc z).length + 3 := by
  let _ := P.finite
  change (encPair encReq (encOption P.encZ) (q, some ⟨k, z⟩)).length = _
  simp only [length_encPair, encOption_some, List.length_cons]
  rw [show (P.encZ ⟨k, z⟩).length =
    2 * (encFinite P.κ k).length + 1 + ((P.proc k).enc z).length from length_encSigma _ _ _]
  omega

/-- The answer of a procedure, as that of the system. -/
private def wrap (q : Req) (k : P.κ) :
    (((P.proc k).Z × Req) ⊕ β) → (P.Frame × P.Frame) ⊕ β :=
  Sum.map (fun x => ((q, some ⟨k, x.1⟩), (x.2, none))) id

/-- What a procedure computes from: the parameters and the request, its frame and the returned
value, and the state. -/
private abbrev Data : Type := ((Par × Req) × Option (Σ k, (P.proc k).Z) × Option β) × σ

/-- The answer of a procedure from the data. -/
private noncomputable def ansProc (k : P.κ) : P.Data → ((P.Frame × P.Frame) ⊕ β) × σ :=
  fun (((p, q), z, o), s) => (P.wrap q k ((P.proc k).again p (z.bind (untag k)) o), s)

/-- The answer of a frame in control, for a kind of its request. -/
private noncomputable def ans (t : Option P.κ) :
    (((P.Frame × Option β) × List P.Frame) × σ) × α → ((P.Frame × P.Frame) ⊕ β) × σ :=
  fun ((((qz, o), l), s), a) => t.elim
    (let (v, s') := P.leaf (((qz.1, l), s), a); (.inr v, s'))
    fun k => P.ansProc k (((P.par ((qz.1, l), a), qz.1), (qz.2, o)), s)

/-- The body of the recursion. -/
noncomputable def body (x : (((P.Frame × Option β) × List P.Frame) × σ) × α) :
    ((P.Frame × P.Frame) ⊕ β) × σ :=
  let ((((qz, _), _), _), _) := x
  P.ans (P.kind qz.1) x

/-- The evaluator body returns a leaf's reply and updated shared state. -/
theorem body_leaf_of_kind {q : Req} (h : P.kind q = none) (z : Option (Σ k, (P.proc k).Z))
    (o : Option β) (waiting : List P.Frame) (s : σ) (a : α) :
    P.body (((((q, z), o), waiting), s), a) =
      (P.leaf (((q, waiting), s), a)).map Sum.inr id := by
  simp only [body, ans, h, Option.elim_none]
  rfl

/-- A procedure step reconstructs its parameters, decodes the saved state, and
either returns or suspends the controller above its fresh child. -/
theorem body_proc_of_kind {q : Req} {k : P.κ} (h : P.kind q = some k)
    (z : Option (Σ k, (P.proc k).Z)) (o : Option β) (waiting : List P.Frame) (s : σ) (a : α) :
    P.body (((((q, z), o), waiting), s), a) =
      (((P.proc k).again (P.par ((q, waiting), a)) (z.bind (untag k)) o).map
        (fun (localState, child) => ((q, some ⟨k, localState⟩), (child, none))) id, s) := by
  simp only [body, ans, h, Option.elim_some]
  rfl

section Forward

variable {Par' Req' : Type} {encPar' : Par' ↪ List Bool} {encReq' : Req' ↪ List Bool}
  (T : ProcSystem encA encPar' encReq' encB encS)
  (request : Req → Req') (tag : P.κ ↪ T.κ)
  (save : ∀ k, (P.proc k).Z → (T.proc (tag k)).Z)

/-- Translate the request and its optional suspended local state. -/
@[expose] def forwardFrame (f : P.Frame) : T.Frame :=
  (request f.1, f.2.map fun ⟨k, z⟩ => ⟨tag k, save k z⟩)

/-- Forwarded frames pay for the request tags and the target's finite kind tag,
as well as the original procedure's saved state. -/
theorem forwardFrame_charge (extra : ℕ)
    (hrequest : ∀ q, (encReq' (request q)).length ≤ (encReq q).length + extra)
    (hlocal : ∀ k z, ((T.proc (tag k)).enc (save k z)).length ≤ ((P.proc k).enc z).length)
    (f : P.Frame) :
    (T.encFrame (forwardFrame P T request tag save f)).length + 1 ≤
      (2 * Nat.card T.κ + 2 * extra + 1) * ((P.encFrame f).length + 1) := by
  let _ := P.finite
  let _ := T.finite
  obtain ⟨q, _ | ⟨k, z⟩⟩ := f
  · have src : (P.encFrame (q, none)).length = 2 * (encReq q).length + 1 := by
      simp only [encFrame, length_encPair, encOption_none, List.length_nil, Nat.add_zero]
    have dst : (T.encFrame (forwardFrame P T request tag save (q, none))).length =
        2 * (encReq' (request q)).length + 1 := by
      simp only [forwardFrame, Option.map_none, encFrame, length_encPair, encOption_none,
        List.length_nil, Nat.add_zero]
    have scaled := Nat.le_mul_of_pos_right (2 * Nat.card T.κ + 2 * extra)
      (Nat.succ_pos (P.encFrame (q, none)).length)
    change 2 * Nat.card T.κ + 2 * extra ≤
      (2 * Nat.card T.κ + 2 * extra) * ((P.encFrame (q, none)).length + 1) at scaled
    rw [dst, Nat.add_mul, Nat.one_mul]
    have := hrequest q
    omega
  · change (T.encFrame (request q, some ⟨tag k, save k z⟩)).length + 1 ≤
      (2 * Nat.card T.κ + 2 * extra + 1) * ((P.encFrame (q, some ⟨k, z⟩)).length + 1)
    have scaled := Nat.le_mul_of_pos_right (2 * Nat.card T.κ + 2 * extra)
      (Nat.succ_pos (P.encFrame (q, some ⟨k, z⟩)).length)
    change 2 * Nat.card T.κ + 2 * extra ≤
      (2 * Nat.card T.κ + 2 * extra) * ((P.encFrame (q, some ⟨k, z⟩)).length + 1) at scaled
    simp only [length_encFrame_some] at scaled ⊢
    rw [Nat.add_mul, Nat.one_mul]
    have hkind := length_encFinite_lt (tag k)
    have hreq := hrequest q
    have hstate := hlocal k z
    omega

/-- A host controller step forwards its call and its suspended local state when
the target selects the corresponding procedure and runs the same transition. -/
theorem body_forward_proc (a : α) (l : List P.Frame) (waiting : List T.Frame)
    (q : Req) (k : P.κ) (selected : P.kind q = some k)
    (forwarded : T.kind (request q) = some (tag k))
    (again : ∀ z reply,
      (T.proc (tag k)).again (T.par ((request q, waiting), a)) (z.map (save k)) reply =
        ((P.proc k).again (P.par ((q, l), a)) z reply).map
          (Prod.map (save k) request) id)
    (z : Option (Σ k, (P.proc k).Z)) (reply : Option β) (s : σ) :
    T.body ((((forwardFrame P T request tag save (q, z), reply), waiting), s), a) =
      (P.body (((((q, z), reply), l), s), a)).map
        (Sum.map (Prod.map (forwardFrame P T request tag save)
          (forwardFrame P T request tag save)) id) id := by
  change T.body (((((request q, z.map (fun ⟨j, c⟩ => ⟨tag j, save j c⟩)), reply),
    waiting), s), a) = _
  rw [T.body_proc_of_kind forwarded, P.body_proc_of_kind selected]
  rw [untag_map (Z' := fun j => (T.proc j).Z) tag save, again]
  cases (P.proc k).again (P.par ((q, l), a)) (z.bind (untag k)) reply <;> rfl

/-- A call wrapper preserves host steps on a specified request set.
The projection retains ordinary requests with their local states erased. -/
structure Forwarding where
  /-- Embed a host request. -/
  request : Req → Req'
  /-- Embed a host frame, including its suspended local state. -/
  frame : P.Frame → T.Frame
  /-- A translated frame carries the translated request. -/
  frame_request : ∀ f, (frame f).1 = request f.1
  /-- Project the requests visible to the host. -/
  waiting : List T.Frame → List P.Frame
  /-- The projection depends only on the waiting requests. -/
  waiting_erase : ∀ l, waiting (l.map fun f => (f.1, none)) = waiting l
  /-- A translated suspension pushes one ordinary request. -/
  push : ∀ f l, waiting (frame f :: l) = (f.1, none) :: waiting l
  /-- The wrapper forwards these requests. -/
  admits : Req → Prop
  /-- Host steps preserve the reply and shared state. -/
  step : ∀ a l (c : P.Frame × Option β) s,
    let (active, reply) := c
    admits active.1 →
    T.body ((((frame active, reply), l), s), a) =
      (P.body (((c, waiting l), s), a)).map (Sum.map (Prod.map frame frame) id) id
  /-- Uniform overhead for the translated frame and delimiter. -/
  factor : ℕ
  /-- Account for the translated frame and delimiter together. -/
  charge : ∀ f, (T.encFrame (frame f)).length + 1 ≤ factor * ((P.encFrame f).length + 1)

namespace Forwarding

variable {P T} {Par'' Req'' : Type} {encPar'' : Par'' ↪ List Bool} {encReq'' : Req'' ↪ List Bool}
  {U : ProcSystem encA encPar'' encReq'' encB encS}

/-- Compose wrappers by replaying the outer projection before the inner one.
An ordinary request must be admitted by both wrappers at its respective tags. -/
@[expose] def comp (outer : Forwarding T U) (inner : Forwarding P T) : Forwarding P U where
  request := outer.request ∘ inner.request
  frame := outer.frame ∘ inner.frame
  frame_request f := (outer.frame_request (inner.frame f)).trans
    (congrArg outer.request (inner.frame_request f))
  waiting := inner.waiting ∘ outer.waiting
  waiting_erase l := congrArg inner.waiting (outer.waiting_erase l)
  push f l := by
    change inner.waiting (outer.waiting (outer.frame (inner.frame f) :: l)) = _
    rw [outer.push]
    let base := outer.waiting l
    calc
      _ = inner.waiting ((((inner.frame f).1, none) :: base).map fun g => (g.1, none)) :=
        (inner.waiting_erase _).symm
      _ = inner.waiting (inner.frame f :: base) := inner.waiting_erase (inner.frame f :: base)
      _ = _ := inner.push f base
  admits q := inner.admits q ∧ outer.admits (inner.request q)
  step a l c s allowed := by
    have tag : outer.admits (inner.frame c.1).1 := by
      rw [inner.frame_request]
      exact allowed.2
    change U.body ((((outer.frame (inner.frame c.1), c.2), l), s), a) = _
    rw [outer.step a l (inner.frame c.1, c.2) s tag,
      inner.step a (outer.waiting l) c s allowed.1]
    simp only [Function.comp_apply]
    obtain ⟨step, state⟩ := P.body (((c, inner.waiting (outer.waiting l)), s), a)
    cases step <;> rfl
  factor := outer.factor * inner.factor
  charge f :=
    (outer.charge (inner.frame f)).trans
      ((Nat.mul_le_mul_left _ (inner.charge f)).trans (Nat.mul_assoc ..).ge)

/-- A forwarded procedure step decodes the host control and translates only
the two frames of an outgoing call. -/
theorem body_proc (lift : Forwarding P T) (a : α) (l : List T.Frame)
    {q : Req} {k : P.κ} (allowed : lift.admits q) (kind : P.kind q = some k)
    (z : Option (Σ k, (P.proc k).Z)) (answer : Option β) (state : σ) :
    T.body ((((lift.frame (q, z), answer), l), state), a) =
      (((P.proc k).again (P.par ((q, lift.waiting l), a)) (z.bind (untag k)) answer).map
        (fun (localState, child) =>
          (lift.frame (q, some ⟨k, localState⟩), lift.frame (child, none))) id, state) := by
  have step := lift.step a l ((q, z), answer) state allowed
  change T.body ((((lift.frame (q, z), answer), l), state), a) = _ at step
  rw [step, P.body_proc_of_kind kind]
  cases (P.proc k).again (P.par ((q, lift.waiting l), a)) (z.bind (untag k)) answer <;> rfl

/-- Run one forwarded controller on the target stack. Its subcalls are certified
on the target stack and pay the actual translated frame and delimiter. -/
theorem calls_raw (lift : Forwarding P T) (a : α) (l : List T.Frame)
    {q : Req} {k : P.κ} (allowed : lift.admits q) (kind : P.kind q = some k)
    {oracle : Req → σ → β × σ} {s : σ} {out : β × σ} {W budget : ℕ}
    {Inv : σ → Prop} {AnswerOk : β → Prop} :
    let args := P.par ((q, lift.waiting l), a)
    let proc := P.proc k
    proc.RunsTo args oracle (proc.start args, none) s out →
    (T.encFrame (lift.frame (q, none))).length ≤ W →
    (∀ state, Inv state → (encS state).length ≤ W) →
    (∀ z child state, proc.Saves args z child → Inv state →
      let saved := lift.frame (q, some ⟨k, z⟩)
      (T.encFrame saved).length ≤ W ∧ Inv (oracle child state).2 ∧
        ∃ remaining, (T.encFrame saved).length + 1 + remaining ≤ budget ∧
          Calls T.body T.encFrame encS a W (saved :: l)
            ((lift.frame (child, none), none), state) remaining (oracle child state) AnswerOk) →
    Inv s → AnswerOk out.1 →
    Calls T.body T.encFrame encS a W l ((lift.frame (q, none), none), s) budget out AnswerOk := by
  intro args proc run entry stateRoom subcalls live good
  refine run.calls (body := T.body) (encF := T.encFrame) (encS := encS) (Inv := Inv)
    (frame := fun z => lift.frame (q, some ⟨k, z⟩)) (child := fun c => lift.frame (c, none))
    (c₀ := (lift.frame (q, none), none)) ?_ ?_ entry ?_ stateRoom AnswerOk ?_ live good
  · intro state _
    rw [lift.body_proc a l allowed kind, RawProc.again_eq, Option.bind_none, Option.elim_none]
  · rintro ⟨z, reply⟩ state _
    rw [lift.body_proc a l allowed kind, RawProc.again_eq, Option.bind_some, untag_mk,
      Option.elim_some]
  · intro z child saved
    exact (subcalls z child s saved live).1
  · intro z child state saved ready
    exact (subcalls z child state saved ready).2

/-- Realize a forwarded call tree. A non-forwarded return has a certified
replacement on the final stack, with the same reply and live state. -/
theorem calls_of_return (lift : Forwarding P T) (a : α)
    (erased : ∀ l c s, P.body (((c, l.map fun f => (f.1, none)), s), a) =
      P.body (((c, l), s), a))
    (admitCall : ∀ {l : List P.Frame} {c : P.Frame × Option β} {s : σ}
      {saved child : P.Frame} {s' : σ},
      let (active, _) := c
      P.body (((c, l), s), a) = (.inl (saved, child), s') → lift.admits active.1)
    {W W' n H : ℕ} (width : lift.factor * (W + 1) ≤ W')
    {AnswerOk : β → Prop}
    (replace : ∀ {l : List P.Frame} {l' : List T.Frame} {c : P.Frame × Option β}
      {s : σ} {v : β} {s' : σ}, lift.waiting l' = l.map (fun f => (f.1, none)) →
      let (active, reply) := c
      ¬lift.admits active.1 → P.body (((c, l), s), a) = (.inr v, s') →
      (P.encFrame active).length ≤ W → (encS s).length ≤ W → AnswerOk v →
      Calls T.body T.encFrame encS a W' l' ((lift.frame active, reply), s)
        H (v, s') AnswerOk)
    {l : List P.Frame} {l' : List T.Frame}
    (projection : lift.waiting l' = l.map (fun f => (f.1, none)))
    {c : (P.Frame × Option β) × σ} {out : β × σ}
    (h : Calls P.body P.encFrame encS a W l c n out AnswerOk) :
    let ((active, reply), state) := c
    Calls T.body T.encFrame encS a W' l' ((lift.frame active, reply), state)
      (lift.factor * n + H) out AnswerOk := by
  have positive : 0 < lift.factor := by
    have := lift.charge c.1.1
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at this
  have widthState : W ≤ W' :=
    (Nat.le_succ W).trans ((Nat.le_mul_of_pos_left _ positive).trans width)
  let Related (l : List P.Frame) (l' : List T.Frame) :=
    lift.waiting l' = l.map fun f => (f.1, none)
  have push {l l'} (rel : Related l l') (f : P.Frame) :
      Related (f :: l) (lift.frame f :: l') :=
    (lift.push f l').trans (congrArg ((f.1, none) :: ·) rel)
  have step {l l' c s} (rel : Related l l') (allowed : lift.admits c.1.1) :
      T.body ((((lift.frame c.1, c.2.map id), l'), s), a) =
      (P.body (((c, l), s), a)).map (Sum.map (Prod.map lift.frame lift.frame) id) id := by
    rw [show c.2.map id = c.2 by cases c.2 <;> rfl, lift.step a l' c s allowed, rel, erased]
  have result := h.map_of_return (body' := T.body) (encF' := T.encFrame) (encS' := encS)
    lift.frame id id Related (fun rel _ => push rel _) (H := H) (AnswerOk' := AnswerOk)
    (fun {_ _ ctrl s _ _} rel done hf hs ok => by
      by_cases admitted : lift.admits ctrl.1.1
      · have frameWidth := (lift.charge ctrl.1).trans
          ((Nat.mul_le_mul_left lift.factor (Nat.succ_le_succ hf)).trans width)
        exact .ret (by simp only [id_eq]; rw [step rel admitted, done]; rfl)
          ((Nat.le_succ _).trans frameWidth) (hs.trans widthState) ok
      · rw [show ctrl.2.map id = ctrl.2 by cases ctrl.2 <;> rfl]
        exact replace rel admitted done hf hs ok)
    (fun rel ask => by simp only [id_eq]; rw [step rel (admitCall ask), ask]; rfl)
    lift.charge width (fun _ fit => fit.trans widthState) projection
  simpa only [Prod.map, id_eq, Option.map_id] using result

end Forwarding

end Forward

variable {P} {W n : ℕ} {a : α} {l : List P.Frame}

/-- **A leaf** answers at once. -/
theorem calls_leaf {q : Req} (hq : P.kind q = none) {s : σ}
    (hf : (P.encFrame (q, none)).length ≤ W) (hs : (encS s).length ≤ W)
    (AnswerOk : β → Prop := fun _ => True) (hanswer : AnswerOk (P.leaf (((q, l), s), a)).1 :=
      by trivial) :
    Calls P.body P.encFrame encS a W l (((q, none), none), s) n
      (P.leaf (((q, l), s), a)) AnswerOk := by
  exact .ret (P.body_leaf_of_kind hq none none l s a) hf hs hanswer

/-- Realize a native request from a raw run whose invariant includes the controller's current
frame and reply. The actual view determines which subcall needs a certificate. -/
theorem calls_raw_of_control {q : Req} {k : P.κ} (hq : P.kind q = some k) {p : Par}
    {Inv : ((P.proc k).Z × Option β) → σ → Prop}
    {AnswerOk : β → Prop}
    {oracle : Req → σ → β × σ} (hp : P.par ((q, l), a) = p) {s : σ} {t : β × σ}
    (hrun : (P.proc k).RunsTo p oracle ((P.proc k).start p, none) s t)
    (hlen₀ : (P.encFrame (q, none)).length ≤ W)
    (hlen : ∀ z q', (P.proc k).Saves p z q' → (P.encFrame (q, some ⟨k, z⟩)).length ≤ W)
    (hS : ∀ c s, Inv c s → (encS s).length ≤ W)
    (hchild : ∀ c z q' s, (P.proc k).view (p, c) = .inl (z, q') →
      (P.proc k).Saves p z q' → Inv c s → Inv (z, some (oracle q' s).1) (oracle q' s).2 ∧
      ∃ n₁, (P.encFrame (q, some ⟨k, z⟩)).length + 1 + n₁ ≤ n ∧
        Calls P.body P.encFrame encS a W ((q, some ⟨k, z⟩) :: l) (((q', none), none), s) n₁
          (oracle q' s) AnswerOk)
    (hs : Inv ((P.proc k).start p, none) s) (hanswer : AnswerOk t.1) :
    Calls P.body P.encFrame encS a W l (((q, none), none), s) n t AnswerOk := by
  have hbody (z : Option (Σ k, (P.proc k).Z)) (o : Option β) (c : (P.proc k).Z × Option β)
      (hz : z.bind (untag k) = some c.1 ∧ o = c.2 ∨ z = none ∧ c = ((P.proc k).start p, none))
      (s : σ) : P.body ((((((q, z) : P.Frame), o), l), s), a) =
        (((P.proc k).view (p, c)).map (fun q' => (((q, some ⟨k, q'.1⟩) : P.Frame),
          ((q'.2, none) : P.Frame))) id, s) := by
    rcases hz with ⟨hz, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [body, ans, ansProc, hq, Option.elim_some, hp, RawProc.again_eq, hz, wrap]
    · simp only [body, ans, ansProc, hq, Option.elim_some, hp, RawProc.again_eq,
        Option.bind_none, Option.elim_none, wrap]
  exact hrun.calls_of_control (body := P.body) (encF := P.encFrame) (encS := encS)
    (frame := fun z => (q, some ⟨k, z⟩)) (child := fun q' => (q', none)) (c₀ := ((q, none), none))
    (fun s _ => hbody _ _ _ (.inr ⟨rfl, rfl⟩) s)
    (fun c s _ => hbody _ _ c (.inl ⟨by rw [Option.bind_some, untag_mk], rfl⟩) s)
    hlen₀ hlen hS AnswerOk hchild hs hanswer

/-- **A request is answered by the run of its procedure**, if its requests are answered by `oracle`.
Only the frames that the procedure saves have to be short. The answer of a request may depend on
the request and the state, and not on the frame that waits. -/
theorem calls_raw {q : Req} {k : P.κ} (hq : P.kind q = some k) {p : Par} {Inv : σ → Prop}
    {AnswerOk : β → Prop}
    {oracle : Req → σ → β × σ} (hp : P.par ((q, l), a) = p) {s : σ} {t : β × σ}
    (hrun : (P.proc k).RunsTo p oracle ((P.proc k).start p, none) s t)
    (hlen₀ : (P.encFrame (q, none)).length ≤ W)
    (hlen : ∀ z q', (P.proc k).Saves p z q' → (P.encFrame (q, some ⟨k, z⟩)).length ≤ W)
    (hS : ∀ s, Inv s → (encS s).length ≤ W)
    (hchild : ∀ z q' s, (P.proc k).Saves p z q' → Inv s → Inv (oracle q' s).2 ∧
      ∃ n₁, (P.encFrame (q, some ⟨k, z⟩)).length + 1 + n₁ ≤ n ∧
        Calls P.body P.encFrame encS a W ((q, some ⟨k, z⟩) :: l) (((q', none), none), s) n₁
          (oracle q' s) AnswerOk)
    (hs : Inv s) (hanswer : AnswerOk t.1) :
    Calls P.body P.encFrame encS a W l (((q, none), none), s) n t AnswerOk :=
  P.calls_raw_of_control (Inv := fun _ => Inv) hq hp hrun hlen₀ hlen (fun _ => hS)
    (fun _ z q s _ => hchild z q s) hs hanswer

/-- **A request is answered by the run of the script of its procedure**, if this is the procedure
`p₀`. -/
theorem calls_proc {q : Req} {k : P.κ} (hq : P.kind q = some k) {p : Par} {Inv : σ → Prop}
    {oracle : Req → σ → β × σ} (hp : P.par ((q, l), a) = p)
    {p₀ : Proc encPar encReq encB encB} (hk : P.proc k = p₀.raw)
    (hlen₀ : (P.encFrame (q, none)).length ≤ W)
    (hlen : ∀ z q', (P.proc k).Saves p z q' → (P.encFrame (q, some ⟨k, z⟩)).length ≤ W)
    (hS : ∀ s, Inv s → (encS s).length ≤ W)
    (hchild : ∀ z q' s, (P.proc k).Saves p z q' → Inv s → Inv (oracle q' s).2 ∧
      ∃ n₁, (P.encFrame (q, some ⟨k, z⟩)).length + 1 + n₁ ≤ n ∧
        Calls P.body P.encFrame encS a W ((q, some ⟨k, z⟩) :: l) (((q', none), none), s) n₁
          (oracle q' s))
    {s : σ} (hs : Inv s) :
    Calls P.body P.encFrame encS a W l (((q, none), none), s) n ((p₀.script p).run oracle s) :=
  calls_raw hq hp (hk ▸ p₀.runsTo_raw p oracle s) hlen₀ hlen hS hchild hs trivial


/-! ### The space of the body -/

section Space

variable (P)

/-- The encoding of the data. -/
private noncomputable abbrev encData : P.Data ↪ List Bool :=
  let _ := P.finite
  encPair (encPair (encPair encPar encReq)
    (encPair (encOption P.encZ) (encOption encB))) encS

/-- The encoding of the answers. -/
private noncomputable abbrev encAns : ((P.Frame × P.Frame) ⊕ β) × σ ↪ List Bool :=
  encPair (encSum (encPair P.encFrame P.encFrame) encB) encS

private theorem ansProc_space (k : P.κ) : ComputableInSpace (P.ansProc k) P.encData P.encAns
    fun x => (P.encData x).length := by
  let _ := P.finite
  have hx := fst (encPair (encPair encPar encReq) (encPair (encOption (encSigma (encFinite _)
    fun k => (P.proc k).enc)) (encOption encB))) encS
  have hs := snd (encPair (encPair encPar encReq) (encPair (encOption (encSigma (encFinite _)
    fun k => (P.proc k).enc)) (encOption encB))) encS
  have hz := hx.snd'.fst'
  have hu : ComputableInSpace (fun z : Option (Σ k, (P.proc k).Z) => z.bind (untag k))
      (encOption P.encZ) (encOption (P.proc k).enc)
      fun z => (encOption P.encZ z).length := by
    have h := optionElim (encA := P.encZ) (encE := encOption (P.proc
      k).enc)
      none (budget_untag (fun k => (P.proc k).enc) k (budget_id (.refl _)))
    exact h.of_enc_eq fun z => by cases z <;> rfl
  have hag := budget_comp_linear (P.proc k).again_space (budget_prod (budget_prod hx.fst'.fst'
    hx.snd'.snd') (budget_comp_linear hu hz))
  have hwrap : ComputableInSpace (fun y : Req × (((P.proc k).Z × Req) ⊕ β) => P.wrap y.1 k y.2)
      (encPair encReq (encSum (encPair (P.proc k).enc encReq) encB))
      (encSum (encPair P.encFrame P.encFrame) encB)
      fun y => (encPair encReq (encSum (encPair (P.proc k).enc encReq) encB) y).length := by
    have hq := fst encReq (encPair (P.proc k).enc encReq)
    have hy := snd encReq (encPair (P.proc k).enc encReq)
    have h₁ : ComputableInSpace (fun y : Req × ((P.proc k).Z × Req) =>
        (Sum.inl (((y.1, some ⟨k, y.2.1⟩) : P.Frame), ((y.2.2, none) : P.Frame)) :
          (P.Frame × P.Frame) ⊕ β)) (encPair encReq (encPair (P.proc k).enc encReq))
        (encSum (encPair P.encFrame P.encFrame) encB)
        fun y => (encPair encReq (encPair (P.proc k).enc encReq) y).length :=
      budget_sumInl (budget_prod (budget_prod hq (budget_optionSome
        (budget_tag (fun k => (P.proc k).enc) k hy.fst')))
        (budget_prod hy.snd' (budget_const none)))
    have h₂ := budget_sumInr (encB := encPair P.encFrame P.encFrame) (snd encReq encB)
    refine (sumElimSnd h₁ h₂).of_enc_eq fun y => ?_
    obtain ⟨q, y | v⟩ := y <;> rfl
  exact budget_prod (budget_comp_linear hwrap (budget_prod hx.fst'.snd' hag)) hs

private theorem length_req_le (q : Req) (z : Option (Σ k, (P.proc k).Z)) :
    (encReq q).length ≤ (P.encFrame (q, z)).length := by
  let _ := P.finite
  have h : (encPair encReq (encOption P.encZ) (q, z)).length =
      2 * (encReq q).length + 1 + (encOption P.encZ z).length :=
    length_encPair _
  change _ ≤ (encPair encReq (encOption P.encZ) (q, z)).length
  omega

section Regs

variable (encF : P.Frame ↪ List Bool)

/-- The request and the waiting frames, from the registers. -/
private theorem reqs_space (hF : encF = P.encFrame) : ComputableInLogSpace
    (fun y : ((P.Frame × Option β) × List P.Frame) × σ => ((y.1.1.1.1, y.1.2) :
      Req × List P.Frame))
    (encPair (encPair (encPair encF (encOption encB)) (encList encF)) encS)
    (encPair encReq (encList encF)) := by
  have hq : ComputableInLogSpace (fun y : P.Frame => y.1) encF encReq := by
    rw [hF]
    exact .fst encReq (encOption P.encZ)
  have h₁ := ComputableInLogSpace.fst (encPair (encPair encF (encOption encB)) (encList encF)) encS
  exact .pair (hq.comp' ((ComputableInLogSpace.fst encF (encOption encB)).comp'
    ((ComputableInLogSpace.fst _ _).comp' h₁))) ((ComputableInLogSpace.snd _ _).comp' h₁)

/-- The parameters, next to the registers. -/
private theorem par_regs_space (hF : encF = P.encFrame) :
    ComputableInSpace (fun x : ((((P.Frame × Option β) × List P.Frame) × σ) × α) =>
      P.par ((x.1.1.1.1.1, x.1.1.2), x.2))
      (encPair (encPair (encPair (encPair encF (encOption encB)) (encList encF)) encS) encA) encPar
      fun x => (encPair (encPair (encPair encF (encOption encB)) (encList encF)) encS x.1).length +
        Nat.log2 (encA x.2).length := by
  let _ := P.finite
  have hpar : ComputableInSpace P.par (encPair (encPair encReq (encList encF)) encA) encPar fun x =>
      (encPair encReq (encList encF) x.1).length + Nat.log2 (encA x.2).length := by
    rw [hF]
    exact P.par_space
  refine budget_subst (f := fun x : ((((P.Frame × Option β) × List P.Frame) × σ) × α) =>
    ((x.1.1.1.1.1, x.1.1.2) : Req × List P.Frame)) hpar
    ((P.reqs_space encF hF).comp' (.fst _ encA)) (.of_le fun _ => le_rfl) (.of_le fun x => ?_)
  obtain ⟨⟨⟨⟨⟨q, z⟩, o⟩, l⟩, s⟩, a⟩ := x
  have h := hF ▸ P.length_req_le q z
  simp only [length_encPair]
  omega

/-- The answer of a leaf, next to the registers. -/
private theorem leaf_regs_space (hF : encF = P.encFrame) :
    ComputableInSpace (fun x : ((((P.Frame × Option β) × List P.Frame) × σ) × α) =>
      P.leaf (((x.1.1.1.1.1, x.1.1.2), x.1.2), x.2))
      (encPair (encPair (encPair (encPair encF (encOption encB)) (encList encF)) encS) encA)
      (encPair encB encS)
      fun x => (encPair (encPair (encPair encF (encOption encB)) (encList encF)) encS x.1).length +
        Nat.log2 (encA x.2).length := by
  let _ := P.finite
  have hleaf : ComputableInSpace P.leaf
      (encPair (encPair (encPair encReq (encList encF)) encS) encA) (encPair encB encS) fun x =>
        (encPair (encPair encReq (encList encF)) encS x.1).length + Nat.log2 (encA x.2).length := by
    rw [hF]
    exact P.leaf_space
  refine budget_subst (f := fun x : ((((P.Frame × Option β) × List P.Frame) × σ) × α) =>
    (((x.1.1.1.1.1, x.1.1.2), x.1.2) : (Req × List P.Frame) × σ)) hleaf
    ((ComputableInLogSpace.pair (P.reqs_space encF hF) (.snd _ encS)).comp' (.fst _ encA))
    (.of_le fun _ => le_rfl) (.of_le fun x => ?_)
  obtain ⟨⟨⟨⟨⟨q, z⟩, o⟩, l⟩, s⟩, a⟩ := x
  have h := hF ▸ P.length_req_le q z
  simp only [length_encPair]
  omega

end Regs

/-- **The body** works in space linear in what it reads, and logarithmic in the input. -/
private theorem body_space : ComputableInSpace P.body
    (encPair (encPair (encPair (encPair P.encFrame (encOption encB)) (encList P.encFrame)) encS)
      encA)
    P.encAns fun x => (encPair (encPair (encPair P.encFrame (encOption encB))
      (encList P.encFrame)) encS x.1).length + Nat.log2 (encA x.2).length := by
  let _ := P.finite
  have hreg := budget_registers (encR := encPair (encPair (encPair P.encFrame (encOption encB))
    (encList P.encFrame)) encS) (encA := encA) (Bs := fun x => (encPair (encPair (encPair P.encFrame
      (encOption encB)) (encList P.encFrame)) encS x.1).length + Nat.log2 (encA x.2).length)
    (.of_le fun _ => le_rfl)
  have hf := hreg.fst'.fst'.fst'
  have hl := hreg.fst'.snd'
  have hleaf := P.leaf_regs_space (encB := encB) P.encFrame rfl
  have hpar := P.par_regs_space (encB := encB) (encS := encS) P.encFrame rfl
  have hdata := budget_prod (budget_prod (budget_prod hpar hf.fst')
    (budget_prod hf.snd' hreg.fst'.fst'.snd')) hreg.snd'
  have hans (t : Option P.κ) : ComputableInSpace (P.ans t)
      (encPair (encPair (encPair (encPair P.encFrame (encOption encB)) (encList P.encFrame)) encS)
        encA) P.encAns fun x => (encPair (encPair (encPair P.encFrame (encOption encB))
          (encList P.encFrame)) encS x.1).length + Nat.log2 (encA x.2).length := by
    cases t with
    | none => exact budget_prod (budget_sumInr hleaf.fst') hleaf.snd'
    | some k =>
      have h := budget_comp_linear (P.ansProc_space k) hdata
      exact h
  have hk := budget_comp_linear P.kind_space hf.fst'
  have h := finite_cases (Tag := Option P.κ) (tagEncoding := encOption (encFinite P.κ))
    (branch := P.ans) (output := P.encAns) hk hans
  exact h

end Space

/-- **The value of a system of procedures.** If the frames in control and the states have length at
most `W`, and the saved frames along any chain of calls have cost at most `B`, then the space is
`O(S + W + B + b + log n)`, where `S` is that of the first request. The answer bound `b`
only applies to values admitted by the run predicate. See
`Turing.MultiTapeTM.ComputableInSpace.recWithCalls`. -/
theorem computableInSpace_with_answers (P : ProcSystem encA encPar encReq encB encS)
    {init : α → Req × σ}
    {f : α → β × σ} {S W B b : α → ℕ} {AnswerOk : α → β → Prop}
    (hinit : ComputableInSpace init encA (encPair encReq encS) S)
    (hb : ∀ a v, AnswerOk a v → (encB v).length ≤ b a)
    (h : ∀ a, Calls P.body P.encFrame encS a (W a) [] ((((init a).1, none), none), (init a).2) (B a)
      (f a) (AnswerOk a)) :
    ComputableInSpace f encA (encPair encB encS)
      fun a => S a + W a + B a + b a + Nat.log2 (encA a).length := by
  let _ := P.finite
  have hinit' : ComputableInSpace (fun a => ((((init a).1, none) : P.Frame), (init a).2)) encA
      (encPair P.encFrame encS) S :=
    budget_prod (budget_prod hinit.fst' (budget_const none)) hinit.snd'
  exact ComputableInSpace.recWithCalls hinit' P.body_space hb h

/-- A fixed bound on all answer words is absorbed into the space constant. -/
theorem computableInSpace (P : ProcSystem encA encPar encReq encB encS) {init : α → Req × σ}
    {f : α → β × σ} {S W B : α → ℕ} {b : ℕ}
    (hinit : ComputableInSpace init encA (encPair encReq encS) S)
    (hb : ∀ v : β, (encB v).length ≤ b)
    (h : ∀ a, Calls P.body P.encFrame encS a (W a) [] ((((init a).1, none), none), (init a).2) (B a)
      (f a)) :
    ComputableInSpace f encA (encPair encB encS)
      fun a => S a + W a + B a + Nat.log2 (encA a).length := by
  refine (P.computableInSpace_with_answers hinit (b := fun _ => b)
    (fun _ v _ => hb v) h).weaken ⟨b + 1, fun a => ?_⟩
  have h₁ : b ≤ b * (S a + W a + B a + Nat.log2 (encA a).length + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  dsimp only
  rw [Nat.add_mul, Nat.one_mul]
  omega

end ProcSystem

end Turing.MultiTapeTM
