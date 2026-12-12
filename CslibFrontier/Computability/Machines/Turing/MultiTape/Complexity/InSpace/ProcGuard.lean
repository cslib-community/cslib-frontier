/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Proc
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp

/-!
# Procedures guarded by a parameter test

A guarded procedure either continues with its original procedure or returns a fixed result
without making a request. The test is recomputed from the parameters, with the original
saved-frame encoding.

* `Turing.MultiTapeTM.Proc.guard` tests the parameters before making any request.
* `Turing.MultiTapeTM.Proc.askGuard` checks a subcall's answer before starting the body.

## Main results

* `Turing.MultiTapeTM.Proc.run_guard`: the conditional run, including the unchanged state
  when the guard fails.
-/

public section

namespace Turing.MultiTapeTM.Proc

open ComputableInSpace

variable {Par Q β R S : Type} {encP : Par ↪ List Bool} {encQ : Q ↪ List Bool}
  {encB : β ↪ List Bool} {encR : R ↪ List Bool} (k : Proc encP encQ encB encR)
  {enabled : Par → Bool} (fallback : R)
  (he : ComputableInSpace enabled encP encBool fun x => (encP x).length)

/-- Run the procedure if the parameter test passes, and otherwise return the fallback. -/
@[expose] def guard : Proc encP encQ encB encR where
  Z := k.Z
  enc := k.enc
  start := k.start
  view x := if enabled x.1 then k.view x else .inr fallback
  script x := if enabled x then k.script x else .ret fallback
  Saves x z q := if enabled x then k.Saves x z q else False
  Res x r := if enabled x then k.Res x r else r = fallback
  start_space := k.start_space
  view_space := budget_ite (budget_comp_linear he (fst encP _)) k.view_space (budget_const _)
  follows x := by
    by_cases h : enabled x
    · simpa only [h, ↓reduceIte] using k.follows x
    · simp [h, Script.Follows]
  all x := by
    by_cases h : enabled x
    · simpa only [h, ↓reduceIte] using k.all x
    · simp [h, Script.All]

/-- A rejected guard returns the fallback and preserves the state. -/
theorem run_guard (oracle : Q → S → β × S) (x : Par) (s : S) :
    ((k.guard fallback he).script x).run oracle s =
      if enabled x then (k.script x).run oracle s else (fallback, s) := by
  by_cases h : enabled x
  · simp only [guard, h, ↓reduceIte]
  · simp only [guard, h, Bool.false_eq_true, ↓reduceIte, Script.run_ret]

section AskGuard

variable (request : Q) (fallback : R) (accept : β → Bool)

private def guardBodyView (x : (Par × Option β) × Option k.Z) :
    (Option k.Z × Q) ⊕ R :=
  (k.again x.1.1 x.2 x.1.2).elim (fun (z, r) => .inl (some z, r)) .inr

private theorem guardBodyView_space :
    let input := encPair (encPair encP (encOption encB)) (encOption k.enc)
    ComputableInSpace (guardBodyView k) input (encProcViewOutput (encOption k.enc) encQ encR)
      fun x => (input x).length := by
  have h := budget_sumInl (encC := encR) (budget_prod
    (budget_optionSome (fst k.enc encQ)) (snd k.enc encQ))
  exact (budget_comp_linear (sumElim h (budget_sumInr (budget_id (.refl _))))
    k.again_space).of_enc_eq fun _ => rfl

private def askGuardView (x : Par × Option k.Z × Option β) : (Option k.Z × Q) ⊕ R :=
  let (p, saved, answer) := x
  saved.elim
    (answer.elim (.inl (none, request)) fun b =>
      if accept b then guardBodyView k ((p, none), none) else .inr fallback)
    (fun z => guardBodyView k ((p, answer), some z))

private theorem askGuardView_space
    (haccept : ComputableInSpace accept encB encBool fun b => (encB b).length) :
    let input := encProcViewInput encP (encOption k.enc) encB
    ComputableInSpace (askGuardView k request fallback accept)
      input (encProcViewOutput (encOption k.enc) encQ encR) fun x => (input x).length := by
  let eo := encOption encB
  let ef := encOption k.enc
  let out := encProcViewOutput ef encQ encR
  have hstart := budget_comp_linear (guardBodyView_space k)
    (budget_prod (budget_prod (fst encP encB) (budget_const none)) (budget_const none))
  have hcompare := optionElimSnd
    (budget_const (encIn := encP) (encB := out) (.inl (none, request)))
    (budget_ite (budget_comp_linear haccept (snd encP encB))
      hstart (budget_const (.inr fallback)))
  have hresume := budget_comp_linear (guardBodyView_space k)
    (budget_prod (fst (encPair encP eo) k.enc)
      (budget_optionSome (snd (encPair encP eo) k.enc)))
  let x := fst encP (encPair ef eo)
  let f := snd encP (encPair ef eo)
  exact (budget_comp_linear (optionElimSnd hcompare hresume)
    (budget_prod (budget_prod x f.snd') f.fst')).of_enc_eq fun _ => rfl

/-- Issue one guard request and enter the body on acceptance. The initial local frame
is empty. After acceptance only the tagged body frame is saved. -/
def askGuard
    (haccept : ComputableInSpace accept encB encBool fun b => (encB b).length) :
    Proc encP encQ encB encR where
  Z := Option k.Z
  enc := encOption k.enc
  start _ := none
  view := askGuardView k request fallback accept
  script p := .ask request fun b => if accept b then k.script p else .ret fallback
  Saves p z r := z.elim (r = request) fun z => k.Saves p z r
  Res _ _ := True
  start_space := budget_const none
  view_space := askGuardView_space k request fallback accept haccept
  follows p := by
    refine ⟨none, rfl, rfl, ?_⟩
    intro b
    by_cases h : accept b
    · simp only [h, ↓reduceIte]
      rw [← PFunctor.FreeM.bind_pure (k.script p)]
      refine Script.Follows.bind (fun c c' =>
        askGuardView k request fallback accept (p, c') =
          (k.view (p, c)).elim (fun (z, r) => .inl (some z, r)) .inr)
        ?_ ?_ (k.all p) ?_ (k.follows p)
      · intro c c' z r hrel hview hsave
        refine ⟨some z, ?_, hsave, fun _ => rfl⟩
        rw [hrel, hview]
        rfl
      · intro c c' r hrel _ hview
        change askGuardView k request fallback accept (p, c') = .inr r
        rw [hrel, hview]
        rfl
      · simp only [askGuardView, Option.elim_none, Option.elim_some, h, ↓reduceIte]
        rfl
    · change Script.Follows _ _ (if accept b then k.script p else .ret fallback) (none, some b)
      rw [ite_eq_right h]
      change askGuardView k request fallback accept (p, none, some b) = .inr fallback
      simp [askGuardView, h]
  all p := by
    intro b
    dsimp only
    split
    · exact (k.all p).mono fun _ _ => trivial
    · trivial

/-- The guarded entry first emits its one guard request. -/
theorem askGuard_initial
    (haccept : ComputableInSpace accept encB encBool fun b => (encB b).length) (p : Par) :
    let proc := k.askGuard request fallback accept haccept
    proc.view (p, proc.start p, none) = .inl (proc.start p, request) := by
  unfold askGuard
  rfl

/-- A rejected guard reply returns the fallback immediately from the initial frame. -/
theorem askGuard_rejected
    (haccept : ComputableInSpace accept encB encBool fun b => (encB b).length)
    (p : Par) (reply : β) (rejected : accept reply = false) :
    let proc := k.askGuard request fallback accept haccept
    proc.view (p, proc.start p, some reply) = .inr fallback := by
  simp [askGuard, askGuardView, rejected]

/-- Only the accepted branch runs the body. -/
theorem askGuard_script
    (haccept : ComputableInSpace accept encB encBool fun b => (encB b).length) (p : Par) :
    (k.askGuard request fallback accept haccept).script p =
      .ask request fun b => if accept b then k.script p else .ret fallback := by
  unfold askGuard
  rfl

/-- The guard saves an empty frame, and the body saves its own frame with one tag bit. -/
theorem askGuard_saves
    (haccept : ComputableInSpace accept encB encBool fun b => (encB b).length)
    {p : Par} {q : Q} :
    let proc := k.askGuard request fallback accept haccept
    ∀ {z : proc.Z}, proc.Saves p z q →
      (q = request ∧ (proc.enc z).length = 0) ∨
        ∃ frame, k.Saves p frame q ∧ (proc.enc z).length = (k.enc frame).length + 1 := by
  intro proc z h
  change Option k.Z at z
  cases z with
  | none => exact .inl ⟨h, rfl⟩
  | some frame => exact .inr ⟨frame, h, rfl⟩

end AskGuard

end Turing.MultiTapeTM.Proc
