/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Cursor
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.RunsBetween

/-! # Running a physical-cursor word transformation on selected work tapes -/

public section

namespace Turing.MultiTapeTM

/-- Run a cursor subroutine in an arbitrary configuration. The selected tapes hold their words
with their heads at cell zero. All other tape contents and head positions are preserved. -/
theorem TransformsWordsAt.runsBetween_extendTapes {k K : ℕ} {Symbol State : Type*}
    {tm : MultiTapeTM k Symbol State} {x output : List Symbol} {p p' t s : ℕ}
    {ws ws' : Fin k → List Symbol} (h : TransformsWordsAt tm x p p' ws ws' output t s)
    (e : Fin k ↪ Fin K) (c : Cfg K Symbol Unit x) (hpos : c.inputPos.val = p)
    {tapes : Fin K → ℤ → Option Symbol}
    (hi : ∀ i, c.workTapes (e i) = tapeOfList (ws i))
    (hhead : ∀ i, c.workTapePos (e i) = 0)
    (ho : ∀ i, tapes (e i) = tapeOfList (ws' i))
    (hframe : ∀ i ∉ Set.range e, tapes i = c.workTapes i) :
    ∃ pos' : Fin (x.length + 2), pos'.val = p' ∧
      RunsBetween (tm.extendTapes e) c
        { c with inputPos := pos', workTapes := tapes, output := c.output ++ output }
        t (s + (K - k)) := by
  obtain ⟨pos', final, emitted, hrun, ⟨_, hp', hfinal, hemitted⟩, hspace⟩ :=
    h x c.inputPos ws c.output ⟨rfl, hpos, rfl⟩
  subst final emitted
  let finish := wordsCfgAt x pos' (none : Option Unit) ws' (c.output ++ output)
  have hstart : viewCfg e c = wordsCfgAt x c.inputPos c.state ws c.output :=
    Cfg.ext rfl rfl (funext hi) (funext hhead) rfl
  have hbody : RunsBetween tm (viewCfg e c) finish t s := hstart ▸ ⟨hrun, hspace⟩
  have hend : embed e finish c.workTapes c.workTapePos =
      { c with
        state := none
        inputPos := pos'
        workTapes := tapes
        output := c.output ++ output } := by
    refine Cfg.ext rfl rfl (funext fun i => ?_) (funext fun i => ?_) rfl <;>
      by_cases hm : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hm
      simp [finish, embed, wordsCfgAt, ho]
    · simp [embed, partialInv_eq_none e hm, hframe i hm]
    · obtain ⟨j, rfl⟩ := hm
      simp [finish, embed, hhead]
    · simp [embed, partialInv_eq_none e hm]
  have he := hbody.extendTapes e
  rw [hend] at he
  exact ⟨pos', hp', he⟩

/-- Run a cursor subroutine on designated work tapes, preserving all unselected words. -/
theorem TransformsWordsAt.extendTapes {k K : ℕ} {Symbol State : Type*}
    {tm : MultiTapeTM k Symbol State} {x output : List Symbol} {p p' t s : ℕ}
    {ws ws' : Fin k → List Symbol} (h : TransformsWordsAt tm x p p' ws ws' output t s)
    (e : Fin k ↪ Fin K) {big big' : Fin K → List Symbol}
    (hi : ∀ i, big (e i) = ws i) (ho : ∀ i, big' (e i) = ws' i)
    (hextra : ∀ i ∉ Set.range e, big' i = big i) :
    TransformsWordsAt (tm.extendTapes e) x p p' big big' output t (s + (K - k)) := by
  rintro raw pos initial out ⟨eqraw, hp, eqinitial⟩
  subst raw initial
  obtain ⟨pos', hp', he⟩ := h.runsBetween_extendTapes e (wordsCfgAt x pos none big out) hp
    (tapes := fun i => tapeOfList (big' i)) (fun i => congrArg tapeOfList (hi i)) (fun _ => rfl)
    (fun i => congrArg tapeOfList (ho i)) (fun i him => congrArg tapeOfList (hextra i him))
  exact ⟨pos', big', output, he.1, ⟨rfl, hp', rfl, rfl⟩, he.2⟩

end Turing.MultiTapeTM
