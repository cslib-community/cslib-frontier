/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.PFunctor.Basic
public import Cslib.Foundations.Data.PFunctor.Free
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.CallRecursion

/-!
# Scripts of calls

A script is a decision tree of calls: it returns a value, or makes a request and goes on with the
answer. A body of a recursion follows a script if its frames are the nodes of the script. Then the
runs of the body are those of the script, and the correctness of a procedure with loops is a
statement about a tree, without the recursion.

## Main definitions

* `Turing.MultiTapeTM.Script`: scripts, with their runs (`Script.run`) on a shared state.
* `Turing.MultiTapeTM.Script.Follows`: a body follows a script.

## Main results

* `Turing.MultiTapeTM.Script.Follows.bind`: following a composed script.
* `Turing.MultiTapeTM.Script.Follows.calls`: the runs of a body that follows a script.

## Implementation notes

Scripts are programs of the free monad `PFunctor.FreeM` over the signature of one operation.
-/

public section

namespace Turing.MultiTapeTM

open CallStack

/-- Scripts with requests `Q`, answers `β` and results `R`: free programs of one operation. -/
abbrev Script (Q β R : Type) : Type := (PFunctor.monomial Q β).FreeM R

namespace Script

variable {Q β R R' σ : Type}

/-- Return a value. -/
@[match_pattern] abbrev ret (r : R) : Script Q β R := PFunctor.FreeM.pure r

/-- Make a request, and go on with the answer. -/
@[match_pattern] abbrev ask (q : Q) (next : β → Script Q β R) : Script Q β R :=
  PFunctor.FreeM.liftBind (P := PFunctor.monomial Q β) q next

/-- The result and the final state, if `oracle` answers the requests: the interpretation of the
program in the state monad. -/
@[expose] def run (oracle : Q → σ → β × σ) (p : Script Q β R) (s : σ) : R × σ :=
  PFunctor.FreeM.liftM (m := StateM σ) (fun q : (PFunctor.monomial Q β).A => oracle q) p s

theorem run_ret (oracle : Q → σ → β × σ) (r : R) (s : σ) : run oracle (ret r) s = (r, s) := rfl

theorem run_ask (oracle : Q → σ → β × σ) (q : Q) (next : β → Script Q β R) (s : σ) :
    run oracle (ask q next) s = run oracle (next (oracle q s).1) (oracle q s).2 := rfl

theorem run_bind (oracle : Q → σ → β × σ) (p : Script Q β R) (f : R → Script Q β R') (s : σ) :
    run oracle (p.bind f) s = run oracle (f (run oracle p s).1) (run oracle p s).2 :=
  congrFun (PFunctor.FreeM.liftM_bind (m := StateM σ)
    (fun q : (PFunctor.monomial Q β).A => oracle q) p f) s

/-- All results of a script, for any answers, have a property. -/
@[expose] def All (P : R → Prop) : Script Q β R → Prop
  | ret r => P r
  | ask _ next => ∀ b, All P (next b)

theorem All.mono {P P' : R → Prop} (h : ∀ r, P r → P' r) {p : Script Q β R} (hp : p.All P) :
    p.All P' := by
  induction p with
  | pure r => exact h r hp
  | liftBind q next ih => exact fun b => ih b (hp b)

theorem All.bind {P : R → Prop} {P' : R' → Prop} {p : Script Q β R} {f : R → Script Q β R'}
    (hp : p.All P) (hf : ∀ r, P r → (f r).All P') : All P' (p.bind f) := by
  induction p with
  | pure r => exact hf r hp
  | liftBind q next ih => exact fun b => ih b (hp b)

/-- The frames `z` of a body follow a script. The body answers on a frame and the value that has
just been returned to it, if any, by `view`: a request with the frame to be saved, or a result.
Saved frames and requests satisfy `Ok`. -/
@[expose] def Follows {Z : Type} (view : Z × Option β → (Z × Q) ⊕ R) (Ok : Z → Q → Prop) :
    Script Q β R → Z × Option β → Prop
  | ret r, c => view c = .inr r
  | ask q next, c => ∃ z, view c = .inl (z, q) ∧ Ok z q ∧
      ∀ b, Follows view Ok (next b) (z, some b)

/-- The script with other requests. -/
@[expose] def mapAsk {Q' : Type} (f : Q → Q') (p : Script Q β R) : Script Q' β R :=
  PFunctor.FreeM.liftM (m := (PFunctor.monomial Q' β).FreeM)
    (fun q : (PFunctor.monomial Q β).A => PFunctor.FreeM.lift (P := PFunctor.monomial Q' β) (f q)) p

theorem mapAsk_ask {Q' : Type} (f : Q → Q') (q : Q) (next : β → Script Q β R) :
    mapAsk f (ask q next) = ask (f q) fun b => mapAsk f (next b) := rfl

theorem All.mapAsk {Q' : Type} {f : Q → Q'} {P : R → Prop} {p : Script Q β R} (h : p.All P) :
    (p.mapAsk f).All P := by
  induction p with
  | pure r => exact h
  | liftBind q next ih => exact fun b => ih b (h b)

/-- **Following a composed script.** The frames `c'` of a body simulate the frames `c` of a body
that follows `p`: the body goes on with the same requests, up to their names, and at a result it
follows the rest of the script. -/
theorem Follows.mapAsk_bind {Z Z' Q' : Type} {view : Z × Option β → (Z × Q) ⊕ R}
    {Ok : Z → Q → Prop} {view' : Z' × Option β → (Z' × Q') ⊕ R'} {Ok' : Z' → Q' → Prop}
    {f : Q → Q'} {Res : R → Prop} {k : R → Script Q' β R'}
    (Rel : Z × Option β → Z' × Option β → Prop)
    (hask : ∀ c c' z q, Rel c c' → view c = .inl (z, q) → Ok z q →
      ∃ z', view' c' = .inl (z', f q) ∧ Ok' z' (f q) ∧ ∀ b, Rel (z, some b) (z', some b))
    (hret : ∀ c c' r, Rel c c' → Res r → view c = .inr r → Follows view' Ok' (k r) c')
    {p : Script Q β R} (hres : p.All Res) {c : Z × Option β} {c' : Z' × Option β} (hc : Rel c c')
    (h : Follows view Ok p c) : Follows view' Ok' ((p.mapAsk f).bind k) c' := by
  induction p generalizing c c' with
  | pure r => exact hret c c' r hc hres h
  | liftBind q next ih =>
    obtain ⟨z, hz, hok, hnext⟩ := h
    obtain ⟨z', hz', hok', hrel⟩ := hask c c' z q hc hz hok
    exact ⟨z', hz', hok', fun b => ih b (hres b) (hrel b) (hnext b)⟩

/-- Following a script in sequence. -/
theorem Follows.bind {Z Z' : Type} {view : Z × Option β → (Z × Q) ⊕ R}
    {Ok : Z → Q → Prop} {view' : Z' × Option β → (Z' × Q) ⊕ R'} {Ok' : Z' → Q → Prop}
    {Res : R → Prop} {k : R → Script Q β R'} (Rel : Z × Option β → Z' × Option β → Prop)
    (hask : ∀ c c' z q, Rel c c' → view c = .inl (z, q) → Ok z q →
      ∃ z', view' c' = .inl (z', q) ∧ Ok' z' q ∧ ∀ b, Rel (z, some b) (z', some b))
    (hret : ∀ c c' r, Rel c c' → Res r → view c = .inr r → Follows view' Ok' (k r) c')
    {p : Script Q β R} (hres : p.All Res) {c : Z × Option β} {c' : Z' × Option β} (hc : Rel c c')
    (h : Follows view Ok p c) : Follows view' Ok' (p.bind k) c' :=
  (show p.mapAsk id = p from PFunctor.FreeM.liftM_lift_eq_self p) ▸
    Follows.mapAsk_bind (f := id) Rel hask hret hres hc h

/-- Following a script with other requests. -/
theorem Follows.mapAsk {Z Q' : Type} {view : Z × Option β → (Z × Q) ⊕ R} {Ok : Z → Q → Prop}
    {f : Q → Q'} {p : Script Q β R} {c : Z × Option β} (h : Follows view Ok p c) :
    Follows (fun c => (view c).map (Prod.map id f) id) (fun z q' => ∃ q, Ok z q ∧ q' = f q)
      (p.mapAsk f) c := by
  rw [← PFunctor.FreeM.bind_pure (p.mapAsk f)]
  refine Follows.mapAsk_bind (Res := fun _ => True) Eq ?_ ?_ ?_ rfl h
  · rintro c _ z q rfl hz hok
    exact ⟨z, by rw [hz]; rfl, ⟨q, hok, rfl⟩, fun _ => rfl⟩
  · rintro c _ r rfl - hr
    change Sum.map _ _ (view c) = _
    rw [hr]; rfl
  · clear h
    induction p with
    | pure r => trivial
    | liftBind q next ih => exact ih

variable {α φ : Type} {body : (((φ × Option β) × List φ) × σ) × α → ((φ × φ) ⊕ β) × σ}
  {encF : φ ↪ List Bool} {encS : σ ↪ List Bool} {a : α} {W n : ℕ} {l : List φ} {Z : Type}
  {view : Z × Option β → (Z × Q) ⊕ β} {Ok : Z → Q → Prop} {frame : Z → φ} {child : Q → φ}
  {oracle : Q → σ → β × σ} {Inv : σ → Prop}

/-- **A body that follows a script runs it.** The first control `c₀` is answered like the first
frame `c` of the script. Above the waiting frames `l` the body answers on the frames `frame z` by
`view`, without a change of the state, and requests are answered by the runs of their frames. Only
the frames that the script saves have to be short. -/
theorem Follows.calls {p : Script Q β β} {c : Z × Option β} (hp : Follows view Ok p c)
    {c₀ : φ × Option β} (h₀ : ∀ s, Inv s → body (((c₀, l), s), a) =
      ((view c).map (fun q => (frame q.1, child q.2)) id, s))
    (hbody : ∀ (c : Z × Option β) s, Inv s → body ((((frame c.1, c.2), l), s), a) =
      ((view c).map (fun q => (frame q.1, child q.2)) id, s))
    (hlen₀ : (encF c₀.1).length ≤ W) (hlen : ∀ z q, Ok z q → (encF (frame z)).length ≤ W)
    (hS : ∀ s, Inv s → (encS s).length ≤ W)
    (hchild : ∀ z q s, Ok z q → Inv s → Inv (oracle q s).2 ∧
      ∃ n₁, (encF (frame z)).length + 1 + n₁ ≤ n ∧
        Calls body encF encS a W (frame z :: l) ((child q, none), s) n₁ (oracle q s))
    {s : σ} (hs : Inv s) : Calls body encF encS a W l (c₀, s) n (run oracle p s) := by
  induction p generalizing c c₀ s with
  | pure r =>
    have hv : view c = .inr r := hp
    exact .ret (by rw [h₀ s hs, hv]; rfl) hlen₀ (hS s hs)
  | liftBind q next ih =>
    obtain ⟨z, hv, hok, hnext⟩ := hp
    obtain ⟨hs', n₁, hn₁, hrun⟩ := hchild z q s hok hs
    exact .call (by rw [h₀ s hs, hv]; rfl) hlen₀ (hS s hs) hrun
      (ih _ (hnext _) (hbody (z, some _)) (hlen z q hok) hs') hn₁ le_rfl

end Script

end Turing.MultiTapeTM
