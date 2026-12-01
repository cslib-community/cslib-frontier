/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.CallRecursion

/-!
# Scripts of calls

A script is a decision tree of calls: it returns a value, or makes a request and goes on with the
answer. A body of a recursion follows a script if its frames are the nodes of the script. Then the
runs of the body are those of the script, and the correctness of a procedure with loops is a
statement about a tree, without the recursion.

## Main definitions

* `Turing.MultiTapeTM.Script`: scripts, with their runs (`Script.run`) on a shared state, their
  sequence (`Script.bind`) and their loops (`Script.foldl`).
* `Turing.MultiTapeTM.Script.Follows`: a body follows a script.

## Main results

* `Turing.MultiTapeTM.Script.Follows.calls`: the runs of a body that follows a script.
-/

public section

namespace Turing.MultiTapeTM

open CallStack

/-- Scripts with requests `Q`, answers `β` and results `R`. -/
inductive Script (Q β R : Type) : Type
  /-- Return a value. -/
  | ret (r : R)
  /-- Make a request, and go on with the answer. -/
  | ask (q : Q) (next : β → Script Q β R)

namespace Script

variable {Q β R R' σ : Type}

/-- The result and the final state, if `oracle` answers the requests. -/
@[expose] def run (oracle : Q → σ → β × σ) : Script Q β R → σ → R × σ
  | ret r, s => (r, s)
  | ask q next, s => run oracle (next (oracle q s).1) (oracle q s).2

/-- Two scripts in sequence. -/
@[expose] def bind : Script Q β R → (R → Script Q β R') → Script Q β R'
  | ret r, f => f r
  | ask q next, f => ask q fun b => (next b).bind f

/-- A loop over a list. -/
@[expose] def foldl {ι : Type} (f : R → ι → Script Q β R) : R → List ι → Script Q β R
  | r, [] => ret r
  | r, i :: L => (f r i).bind fun r' => foldl f r' L

theorem run_bind (oracle : Q → σ → β × σ) (p : Script Q β R) (f : R → Script Q β R') (s : σ) :
    (p.bind f).run oracle s = (f (p.run oracle s).1).run oracle (p.run oracle s).2 := by
  induction p generalizing s with
  | ret r => rfl
  | ask q next ih => exact ih _ _

/-- The run of a loop whose rounds restore the state. -/
theorem run_foldl {ι : Type} {oracle : Q → σ → β × σ} {f : R → ι → Script Q β R} {g : R → ι → R}
    {s : σ} (P : R → Prop) (L : List ι) (hf : ∀ r, P r → ∀ i ∈ L, (f r i).run oracle s = (g r i, s))
    (hP : ∀ r, P r → ∀ i ∈ L, P (g r i)) {r : R} (hr : P r) :
    (foldl f r L).run oracle s = (L.foldl g r, s) := by
  induction L generalizing r with
  | nil => rfl
  | cons i L ih =>
    rw [foldl, run_bind, hf r hr i List.mem_cons_self]
    exact ih (fun r hr i hi => hf r hr i (List.mem_cons_of_mem _ hi))
      (fun r hr i hi => hP r hr i (List.mem_cons_of_mem _ hi)) (hP r hr i List.mem_cons_self)

/-- All results of a script, for any answers, have a property. -/
@[expose] def All (P : R → Prop) : Script Q β R → Prop
  | ret r => P r
  | ask _ next => ∀ b, All P (next b)

theorem All.mono {P P' : R → Prop} (h : ∀ r, P r → P' r) {p : Script Q β R} (hp : p.All P) :
    p.All P' := by
  induction p with
  | ret r => exact h r hp
  | ask q next ih => exact fun b => ih b (hp b)

theorem All.bind {P : R → Prop} {P' : R' → Prop} {p : Script Q β R} {f : R → Script Q β R'}
    (hp : p.All P) (hf : ∀ r, P r → (f r).All P') : (p.bind f).All P' := by
  induction p with
  | ret r => exact hf r hp
  | ask q next ih => exact fun b => ih b (hp b)

/-- The frames `z` of a body follow a script. The body answers on a frame and the value that has
just been returned to it, if any, by `view`: a request with the frame to be saved, or a result.
Saved frames and requests satisfy `Ok`. -/
@[expose] def Follows {Z : Type} (view : Z × Option β → (Z × Q) ⊕ R) (Ok : Z → Q → Prop) :
    Script Q β R → Z × Option β → Prop
  | ret r, c => view c = .inr r
  | ask q next, c => ∃ z, view c = .inl (z, q) ∧ Ok z q ∧
      ∀ b, Follows view Ok (next b) (z, some b)

variable {α φ : Type} {body : (((φ × Option β) × List φ) × σ) × α → ((φ × φ) ⊕ β) × σ}
  {encF : φ ↪ List Bool} {encS : σ ↪ List Bool} {a : α} {W n : ℕ} {l : List φ} {Z : Type}
  {view : Z × Option β → (Z × Q) ⊕ β} {Ok : Z → Q → Prop} {frame : Z → φ} {child : Q → φ}
  {oracle : Q → σ → β × σ} {Inv : σ → Prop}

/-- **A body that follows a script runs it.** Above the waiting frames `l` the body answers on
the frames `frame z` by `view`, without a change of the state, and requests are answered by the
runs of their frames. -/
theorem Follows.calls {p : Script Q β β} {c : Z × Option β} (hp : Follows view Ok p c)
    (hbody : ∀ (c : Z × Option β) s, Inv s → body ((((frame c.1, c.2), l), s), a) =
      ((view c).map (fun q => (frame q.1, child q.2)) id, s))
    (hlen : ∀ (c : Z × Option β) s, Inv s → (encF (frame c.1)).length ≤ W ∧ (encS s).length ≤ W)
    (hchild : ∀ z q s, Ok z q → Inv s → Inv (oracle q s).2 ∧
      ∃ n₁, (encF (frame z)).length + 1 + n₁ ≤ n ∧
        Calls body encF encS a W (frame z :: l) ((child q, none), s) n₁ (oracle q s))
    {s : σ} (hs : Inv s) :
    Calls body encF encS a W l ((frame c.1, c.2), s) n (p.run oracle s) := by
  induction p generalizing c s with
  | ret r =>
    obtain ⟨h₁, h₂⟩ := hlen c s hs
    have hv : view c = .inr r := hp
    exact .ret (by rw [hbody c s hs, hv]; rfl) h₁ h₂
  | ask q next ih =>
    obtain ⟨h₁, h₂⟩ := hlen c s hs
    obtain ⟨z, hv, hok, hnext⟩ := hp
    obtain ⟨hs', n₁, hn₁, hrun⟩ := hchild z q s hok hs
    exact .call (by rw [hbody c s hs, hv]; rfl) h₁ h₂ hrun (ih _ (hnext _) hs') hn₁ le_rfl

end Script

end Turing.MultiTapeTM
