/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FiniteSigma
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Proc
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp

/-!
# Systems of procedures

Finitely many procedures that call each other, as one recursion. A frame holds the request that it
answers and the frame of the procedure of this request. The parameters of a procedure are not
stored: they are computed from the requests of the waiting frames. So only what the procedures save
at their requests is charged along a chain of calls.

To evaluate a system, one gives an answer for every request and shows that the script of its
procedure, run with these answers, returns it (`ProcSystem.calls_proc`), by induction along the
calls.

## Main definitions

* `Turing.MultiTapeTM.ProcSystem`: systems of procedures.
* `Turing.MultiTapeTM.ProcSystem.body`: the body of the recursion.

## Main results

* `Turing.MultiTapeTM.ProcSystem.calls_leaf`, `Turing.MultiTapeTM.ProcSystem.calls_proc`: the runs
  of a request.
* `Turing.MultiTapeTM.ProcSystem.computableInSpace`: the value of a system in small space.
-/

public section

namespace Turing.MultiTapeTM

open ComputableInSpace Cslib.Encoding

/-- A system of procedures. The kind of a request is a procedure, or a *leaf*, which answers at once
and may change the state. The parameters of a request are computed from the waiting frames, the
public part of the state and the input. -/
structure ProcSystem {α Par Req β σ : Type} (encA : α ↪ List Bool) (encPar : Par ↪ List Bool)
    (encReq : Req ↪ List Bool) (encB : β ↪ List Bool) (encS : σ ↪ List Bool) where
  /-- The kinds of procedures. -/
  κ : Type
  finite : Finite κ
  /-- The kind of a request; a request without a kind is a leaf. -/
  kind : Req → Option κ
  /-- The procedures. -/
  proc : κ → Proc encPar encReq encB encB
  /-- The answers of the leaves. -/
  leaf : (Par × Req) × σ → β × σ
  /-- The parameters of a request above waiting frames. -/
  par : (((Req × List (Req × Option (Σ k, (proc k).Z))) × σ) × α) → Par
  kind_space : ComputableInSpace kind encReq (encOption (encFinite _)) fun q => (encReq q).length
  leaf_space : ComputableInSpace leaf (encPair (encPair encPar encReq) encS) (encPair encB encS)
    fun x => (encPair (encPair encPar encReq) encS x).length
  par_space : ComputableInSpace par
    (encPair (encPair (encPair encReq (encList (encPair encReq (encOption
      (encSigma (encFinite _) fun k => (proc k).enc))))) encS) encA) encPar fun x =>
        (encPair (encPair encReq (encList (encPair encReq (encOption
          (encSigma (encFinite _) fun k => (proc k).enc))))) encS x.1).length +
            Nat.log2 (encA x.2).length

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

/-- The answer of a procedure, as that of the system. -/
private def wrap (q : Req) (k : P.κ) :
    (((P.proc k).Z × Req) ⊕ β) → (P.Frame × P.Frame) ⊕ β :=
  Sum.map (fun x => ((q, some ⟨k, x.1⟩), (x.2, none))) id

/-- What the body computes from: the parameters and the request, the frame of the procedure and the
returned value, and the state. -/
private abbrev Data : Type := ((Par × Req) × Option (Σ k, (P.proc k).Z) × Option β) × σ

/-- The data of a frame in control. -/
private def data : (((P.Frame × Option β) × List P.Frame) × σ) × α → P.Data :=
  fun (((((q, z), o), l), s), a) => (((P.par (((q, l), s), a), q), (z, o)), s)

/-- The answer of a procedure from the data. -/
private noncomputable def ansProc (k : P.κ) : P.Data → ((P.Frame × P.Frame) ⊕ β) × σ :=
  fun (((p, q), z, o), s) => (P.wrap q k ((P.proc k).again p (z.bind (untag k)) o), s)

/-- The answer of a leaf from the data. -/
private def ansLeaf : P.Data → ((P.Frame × P.Frame) ⊕ β) × σ :=
  fun ((pq, _), s) => let (v, s') := P.leaf (pq, s); (.inr v, s')

/-- The answer from the data. -/
private noncomputable def ans (x : P.Data) : ((P.Frame × P.Frame) ⊕ β) × σ :=
  let ((pq, _), _) := x
  (P.kind pq.2).elim (P.ansLeaf x) fun k => P.ansProc k x

/-- The body of the recursion. -/
noncomputable def body (x : (((P.Frame × Option β) × List P.Frame) × σ) × α) :
    ((P.Frame × P.Frame) ⊕ β) × σ := P.ans (P.data x)

variable {P} {W n : ℕ} {a : α} {l : List P.Frame}

/-- **A leaf** answers at once. -/
theorem calls_leaf {q : Req} (hq : P.kind q = none) {s : σ}
    (hf : (P.encFrame (q, none)).length ≤ W) (hs : (encS s).length ≤ W) :
    Calls P.body P.encFrame encS a W l (((q, none), none), s) n
      (P.leaf ((P.par (((q, l), s), a), q), s)) := by
  refine .ret ?_ hf hs
  simp only [body, data, ans, ansLeaf, hq, Option.elim_none]

/-- **A request is answered by the run of the script of its procedure**, if the requests of the
script are answered by `oracle`. The parameters do not depend on the states that occur. Only the
frames that the procedure saves have to be short. -/
theorem calls_proc {q : Req} {k : P.κ} (hq : P.kind q = some k) {p : Par} {Inv : σ → Prop}
    {oracle : Req → σ → β × σ} (hp : ∀ s, Inv s → P.par (((q, l), s), a) = p)
    (hlen₀ : (P.encFrame (q, none)).length ≤ W)
    (hlen : ∀ z q', (P.proc k).Saves p z q' → (P.encFrame (q, some ⟨k, z⟩)).length ≤ W)
    (hS : ∀ s, Inv s → (encS s).length ≤ W)
    (hchild : ∀ z q' s, (P.proc k).Saves p z q' → Inv s → Inv (oracle q' s).2 ∧
      ∃ n₁, (P.encFrame (q, some ⟨k, z⟩)).length + 1 + n₁ ≤ n ∧
        Calls P.body P.encFrame encS a W ((q, some ⟨k, z⟩) :: l) (((q', none), none), s) n₁
          (oracle q' s))
    {s : σ} (hs : Inv s) :
    Calls P.body P.encFrame encS a W l (((q, none), none), s) n
      (((P.proc k).script p).run oracle s) := by
  have hbody (z : Option (Σ k, (P.proc k).Z)) (o : Option β) (c : (P.proc k).Z × Option β)
      (hz : z.bind (untag k) = some c.1 ∧ o = c.2 ∨ z = none ∧ c = ((P.proc k).start p, none))
      (s : σ) (hs : Inv s) : P.body ((((((q, z) : P.Frame), o), l), s), a) =
        (((P.proc k).view (p, c)).map (fun q' => (((q, some ⟨k, q'.1⟩) : P.Frame),
          ((q'.2, none) : P.Frame))) id, s) := by
    rcases hz with ⟨hz, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [body, data, ans, ansProc, hq, Option.elim_some, hp s hs, Proc.again_eq, hz, wrap]
    · simp only [body, data, ans, ansProc, hq, Option.elim_some, hp s hs, Proc.again_eq,
        Option.bind_none, Option.elim_none, wrap]
  exact ((P.proc k).follows p).calls (body := P.body) (encF := P.encFrame) (encS := encS)
    (frame := fun z => (q, some ⟨k, z⟩)) (child := fun q' => (q', none)) (c₀ := ((q, none), none))
    (hbody _ _ _ (.inr ⟨rfl, rfl⟩))
    (fun c => hbody _ _ c (.inl ⟨by rw [Option.bind_some, untag_mk], rfl⟩))
    hlen₀ hlen hS hchild hs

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

private theorem ansLeaf_space : ComputableInSpace P.ansLeaf P.encData P.encAns
    fun x => (P.encData x).length := by
  have hx := fst (encPair (encPair encPar encReq)
    (encPair (encOption P.encZ) (encOption encB))) encS
  have hl := budget_comp_linear P.leaf_space (budget_prod hx.fst' (snd (encPair (encPair encPar
    encReq) (encPair (encOption P.encZ)
      (encOption encB))) encS))
  exact budget_prod (budget_sumInr hl.fst') hl.snd'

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

private theorem ans_space :
    ComputableInSpace P.ans P.encData P.encAns fun x => (P.encData x).length := by
  let _ := P.finite
  have hx := fst (encPair (encPair encPar encReq) (encPair (encOption (encSigma (encFinite _)
    fun k => (P.proc k).enc)) (encOption encB))) encS
  have hk := budget_comp_linear P.kind_space hx.fst'.snd'
  have h := finite_cases (Tag := Option P.κ) (tagEncoding := encOption (encFinite P.κ))
    (tag := fun x : P.Data => P.kind x.1.1.2)
    (branch := fun t x => t.elim (P.ansLeaf x) fun k => P.ansProc k x) (output := P.encAns) hk
    (fun t => by
      cases t with
      | none => exact P.ansLeaf_space
      | some k => exact P.ansProc_space k)
  exact h

private theorem length_req_le (q : Req) (z : Option (Σ k, (P.proc k).Z)) :
    (encReq q).length ≤ (P.encFrame (q, z)).length := by
  let _ := P.finite
  have h : (encPair encReq (encOption P.encZ) (q, z)).length =
      2 * (encReq q).length + 1 + (encOption P.encZ z).length :=
    length_encPair _
  change _ ≤ (encPair encReq (encOption P.encZ) (q, z)).length
  omega

/-- The parameters, next to the registers. -/
private theorem par_regs_space (encF : P.Frame ↪ List Bool) (hF : encF = P.encFrame) :
    ComputableInSpace (fun x : ((((P.Frame × Option β) × List P.Frame) × σ) × α) =>
      P.par (((x.1.1.1.1.1, x.1.1.2), x.1.2), x.2))
      (encPair (encPair (encPair (encPair encF (encOption encB)) (encList encF)) encS) encA) encPar
      fun x => (encPair (encPair (encPair encF (encOption encB)) (encList encF)) encS x.1).length +
        Nat.log2 (encA x.2).length := by
  let _ := P.finite
  have hq : ComputableInLogSpace (fun y : P.Frame => y.1) encF encReq := by
    rw [hF]
    exact .fst encReq (encOption P.encZ)
  have hproj : ComputableInLogSpace
      (fun y : ((P.Frame × Option β) × List P.Frame) × σ => (((y.1.1.1.1, y.1.2), y.2) :
        (Req × List P.Frame) × σ))
      (encPair (encPair (encPair encF (encOption encB)) (encList encF)) encS)
      (encPair (encPair encReq (encList encF)) encS) := by
    have h₁ := ComputableInLogSpace.fst (encPair (encPair encF (encOption encB)) (encList encF))
      encS
    exact .pair (.pair (hq.comp' ((ComputableInLogSpace.fst encF (encOption encB)).comp'
      ((ComputableInLogSpace.fst _ _).comp' h₁))) ((ComputableInLogSpace.snd _ _).comp' h₁))
      (.snd _ _)
  have hpar : ComputableInSpace P.par
      (encPair (encPair (encPair encReq (encList encF)) encS) encA) encPar fun x =>
        (encPair (encPair encReq (encList encF)) encS x.1).length + Nat.log2 (encA x.2).length := by
    rw [hF]
    exact P.par_space
  refine budget_subst (f := fun x : ((((P.Frame × Option β) × List P.Frame) × σ) × α) =>
    (((x.1.1.1.1.1, x.1.1.2), x.1.2) : (Req × List P.Frame) × σ)) hpar
    (hproj.comp' (.fst _ encA)) (.of_le fun _ => le_rfl) (.of_le fun x => ?_)
  obtain ⟨⟨⟨⟨⟨q, z⟩, o⟩, l⟩, s⟩, a⟩ := x
  have h := hF ▸ P.length_req_le q z
  simp only [length_encPair]
  omega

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
  have hp := P.par_regs_space (encA := encA) (encB := encB) P.encFrame rfl
  have hdata := budget_prod (budget_prod (budget_prod hp hf.fst')
    (budget_prod hf.snd' hreg.fst'.fst'.snd')) hreg.snd'
  have hdata' : ComputableInSpace P.data
      (encPair (encPair (encPair (encPair P.encFrame (encOption encB)) (encList P.encFrame)) encS)
        encA) P.encData _ := hdata
  have h := budget_comp_linear (g := P.ans) P.ans_space hdata'
  exact h

end Space

/-- **The value of a system of procedures.** If the frames in control and the states have length at
most `W`, and the saved frames along any chain of calls have cost at most `B`, then the space is
`O(S + W + B + log n)`, where `S` is that of the first request. Answers have bounded length. See
`Turing.MultiTapeTM.ComputableInSpace.recWithCalls`. -/
theorem computableInSpace (P : ProcSystem encA encPar encReq encB encS) {init : α → Req × σ}
    {f : α → β × σ} {S W B : α → ℕ} {b : ℕ}
    (hinit : ComputableInSpace init encA (encPair encReq encS) S)
    (hb : ∀ v : β, (encB v).length ≤ b)
    (h : ∀ a, Calls P.body P.encFrame encS a (W a) [] ((((init a).1, none), none), (init a).2) (B a)
      (f a)) :
    ComputableInSpace f encA (encPair encB encS)
      fun a => S a + W a + B a + Nat.log2 (encA a).length := by
  let _ := P.finite
  have hinit' : ComputableInSpace (fun a => ((((init a).1, none) : P.Frame), (init a).2)) encA
      (encPair P.encFrame encS) S :=
    budget_prod (budget_prod hinit.fst' (budget_const none)) hinit.snd'
  exact ComputableInSpace.recWithCalls hinit' P.body_space hb h

end ProcSystem

end Turing.MultiTapeTM
