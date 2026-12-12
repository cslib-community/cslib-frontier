/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.RawProc
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp

/-!
# Procedures with other answers

A procedure whose requests are answered with values of a larger type, as part of a system of
procedures with several types of answers.

## Main definitions

* `Turing.MultiTapeTM.Proc.mapAns`: change of the answers.

## Main results

* `Turing.MultiTapeTM.Proc.run_mapAns`: the runs.
* `Turing.MultiTapeTM.RawProc.RunsTo.mapAnswers`: lift runs through reply and result tags.
-/

public section

namespace Turing.MultiTapeTM

open ComputableInSpace

namespace Script

variable {Q β β' R : Type}

/-- The script with other answers. -/
@[expose] def mapAns (g : β' → β) : Script Q β R → Script Q β' R
  | ret r => ret r
  | ask q next => ask q fun b => mapAns g (next (g b))

theorem All.mapAns {g : β' → β} {P : R → Prop} {p : Script Q β R} (h : p.All P) :
    (p.mapAns g).All P := by
  induction p with
  | pure r => exact h
  | liftBind q next ih => exact fun b => ih (g b) (h (g b))

/-- Following a script with other answers. -/
theorem Follows.mapAns {Z : Type} {view : Z × Option β → (Z × Q) ⊕ R} {Ok : Z → Q → Prop}
    {g : β' → β} {p : Script Q β R} {z : Z} {o : Option β'} (h : Follows view Ok p (z, o.map g)) :
    Follows (fun c => view (c.1, c.2.map g)) Ok (p.mapAns g) (z, o) := by
  induction p generalizing z o with
  | pure r => exact h
  | liftBind q next ih =>
    obtain ⟨z', hz, hok, hnext⟩ := h
    exact ⟨z', hz, hok, fun b => ih (g b) (o := some b) (hnext (g b))⟩

end Script

namespace RawProc

variable {Par Q β β' R R' σ : Type} {encP : Par ↪ List Bool} {encQ : Q ↪ List Bool}
  {encB : β ↪ List Bool} {encB' : β' ↪ List Bool}
  {encR : R ↪ List Bool} {encR' : R' ↪ List Bool}

/-- Decode the replies and encode the result of a procedure in a combined evaluator.
A reply with the wrong tag is presented to the procedure as a missing reply.
The procedure keeps its own suspended state and issues the same requests. -/
@[expose] def mapAnswers (p : RawProc encP encQ encB encR)
    (decode : β' → Option β) (encode : R → R')
    (hdecode : ComputableInSpace decode encB' (encOption encB) fun b => (encB' b).length)
    (hencode : ComputableInSpace encode encR encR' fun r => (encR r).length) :
    RawProc encP encQ encB' encR' where
  Z := p.Z
  enc := p.enc
  start := p.start
  Saves := p.Saves
  view := fun (params, saved, answer) => (p.view (params, saved, answer.bind decode)).map id encode
  start_space := p.start_space
  view_space := by
    let es := encPair p.enc (encOption encB')
    have h := snd encP es
    have hd := budget_comp_linear (optionElim none hdecode) h.snd'
    have hv := budget_comp_linear p.view_space
      (budget_prod (fst encP es) (budget_prod h.fst' hd))
    have hr := sumElim (encE := encProcViewOutput p.enc encQ encR')
      (budget_sumInl (budget_id (enc := encPair p.enc encQ) (.refl _)))
      (budget_sumInr hencode)
    refine (budget_comp_linear hr hv).of_enc_eq ?_
    rintro ⟨a, z, o⟩
    have he : o.elim none decode = o.bind decode := by cases o <;> rfl
    change (encProcViewOutput p.enc encQ encR')
        ((p.view (a, z, o.bind decode)).map id encode) =
      (encProcViewOutput p.enc encQ encR')
        ((p.view (a, z, o.elim none decode)).elim Sum.inl (Sum.inr ∘ encode))
    rw [he]
    cases p.view (a, z, o.bind decode) <;> rfl

/-- Replay an included controller with translated parameters, requests, and replies.
A tagged reply is passed through the decoder only when a saved state exists. -/
theorem again_routed
    {Par' Q' : Type} {encP' : Par' ↪ List Bool} {encQ' : Q' ↪ List Bool}
    (p : RawProc encP encQ encB encR)
    {project : Par' → Par}
    (hproject : ComputableInSpace project encP' encP fun x => (encP' x).length)
    {decode : β' → Option β} {encode : R → R'}
    (hdecode : ComputableInSpace decode encB' (encOption encB) fun b => (encB' b).length)
    (hencode : ComputableInSpace encode encR encR' fun r => (encR r).length)
    {route : Par' × Q → Q'}
    (hroute : ComputableInSpace route (encPair encP' encQ) encQ'
      fun x => (encPair encP' encQ x).length)
    (x : Par') (z : Option p.Z) (o : Option β') :
    let lifted := ((p.comap project hproject).mapAnswers decode encode hdecode hencode).mapAsk
      route hroute
    lifted.again x z o =
      (p.again (project x) z (o.bind decode)).map (Prod.map id fun q => route (x, q)) encode := by
  intro lifted
  cases z with
  | none =>
    change (((p.view (project x, p.start (project x), none)).map id encode).map
      (Prod.map id fun q => route (x, q)) id) = _
    simp only [again, Option.elim_none]
    cases p.view (project x, p.start (project x), none) <;> rfl
  | some z =>
    change (((p.view (project x, z, o.bind decode)).map id encode).map
      (Prod.map id fun q => route (x, q)) id) = _
    simp only [again, Option.elim_some]
    cases p.view (project x, z, o.bind decode) <;> rfl

/-- Translate replies and results along a run. Only requests that the
procedure can save at an invariant state need to decode. -/
theorem RunsTo.mapAnswers_of_saves {p : RawProc encP encQ encB encR}
    {decode : β' → Option β} {encode : R → R'}
    {hdecode : ComputableInSpace decode encB' (encOption encB) fun b => (encB' b).length}
    {hencode : ComputableInSpace encode encR encR' fun r => (encR r).length}
    {a : Par} {oracle : Q → σ → β × σ} {oracle' : Q → σ → β' × σ}
    {c : p.Z × Option β'} {s : σ} {out : R × σ}
    (h : p.RunsTo a oracle (c.1, c.2.bind decode) s out)
    {Inv : σ → Prop}
    (ho : ∀ z q s, p.Saves a z q → Inv s →
      decode (oracle' q s).1 = some (oracle q s).1 ∧
        (oracle' q s).2 = (oracle q s).2 ∧ Inv (oracle q s).2)
    (live : Inv s) :
    (p.mapAnswers decode encode hdecode hencode).RunsTo a oracle' c s (encode out.1, out.2) := by
  generalize he : (c.1, c.2.bind decode) = c' at h
  induction h generalizing c with
  | ret hv =>
    refine .ret ?_
    change (p.view (a, (c.1, c.2.bind decode))).map id encode = _
    rw [he, hv]
    rfl
  | @ask c' s z q out hv hs _ ih =>
    refine RawProc.RunsTo.ask (k := p.mapAnswers decode encode hdecode hencode)
      (z := z) (q := q) ?_ hs ?_
    · change (p.view (a, (c.1, c.2.bind decode))).map id encode = _
      rw [he, hv]
      rfl
    · obtain ⟨same, state, next⟩ := ho z q s hs live
      rw [state]
      exact ih (c := (z, some (oracle' q s).1))
        next (by simp only [Option.bind_some, same])

/-- A run lifts through the reply and result tags when the tagged oracle returns the
same decoded reply and next shared state. -/
theorem RunsTo.mapAnswers {p : RawProc encP encQ encB encR}
    {decode : β' → Option β} {encode : R → R'}
    {hdecode : ComputableInSpace decode encB' (encOption encB) fun b => (encB' b).length}
    {hencode : ComputableInSpace encode encR encR' fun r => (encR r).length}
    {a : Par} {oracle : Q → σ → β × σ} {oracle' : Q → σ → β' × σ}
    {c : p.Z × Option β'} {s : σ} {out : R × σ}
    (h : p.RunsTo a oracle (c.1, c.2.bind decode) s out)
    (ho : ∀ q s, decode (oracle' q s).1 = some (oracle q s).1 ∧
      (oracle' q s).2 = (oracle q s).2) :
    (p.mapAnswers decode encode hdecode hencode).RunsTo a oracle' c s (encode out.1, out.2) :=
  h.mapAnswers_of_saves (Inv := fun _ => True) (fun _ q s _ _ =>
    ⟨(ho q s).1, (ho q s).2, trivial⟩) trivial

end RawProc

namespace Proc

variable {Par Q β β' R σ : Type} {encP : Par ↪ List Bool} {encQ : Q ↪ List Bool}
  {encB : β ↪ List Bool} {encB' : β' ↪ List Bool} {encR : R ↪ List Bool}

/-- A function of the answers. -/
@[expose] def mapAns (p : Proc encP encQ encB encR) (g : β' → β)
    (hg : ComputableInSpace g encB' encB fun b => (encB' b).length) :
    Proc encP encQ encB' encR where
  Z := p.Z
  enc := p.enc
  start := p.start
  view := fun (params, saved, answer) => p.view (params, saved, answer.map g)
  script x := (p.script x).mapAns g
  Saves := p.Saves
  Res := p.Res
  start_space := p.start_space
  view_space := by
    have ho := optionElim (encA := encB') (encE := encOption encB) none (budget_optionSome hg)
    have ho' : ComputableInSpace (fun o : Option β' => o.map g) (encOption encB') (encOption encB)
        fun o => (encOption encB' o).length := ho.of_enc_eq fun o => by cases o <;> rfl
    have hc := snd encP (encPair p.enc (encOption encB'))
    exact budget_comp_linear p.view_space (budget_prod (fst encP (encPair p.enc (encOption encB')))
      (budget_prod hc.fst' (budget_comp_linear ho' hc.snd')))
  follows x := Script.Follows.mapAns (o := none) (p.follows x)
  all x := (p.all x).mapAns

/-- **The run with other answers.** -/
theorem run_mapAns (p : Proc encP encQ encB encR) {g : β' → β}
    (hg : ComputableInSpace g encB' encB fun b => (encB' b).length) {oracle : Q → σ → β × σ}
    {oracle' : Q → σ → β' × σ}
    (h : ∀ q s, (g (oracle' q s).1, (oracle' q s).2) = oracle q s) (x : Par) (s : σ) :
    ((p.mapAns g hg).script x).run oracle' s = (p.script x).run oracle s := by
  change ((p.script x).mapAns g).run oracle' s = _
  induction p.script x generalizing s with
  | pure r => rfl
  | liftBind q next ih =>
    refine (ih (g (oracle' q s).1) (oracle' q s).2).trans ?_
    change _ = Script.run oracle (next (oracle q s).1) (oracle q s).2
    rw [← h]

end Proc

end Turing.MultiTapeTM
