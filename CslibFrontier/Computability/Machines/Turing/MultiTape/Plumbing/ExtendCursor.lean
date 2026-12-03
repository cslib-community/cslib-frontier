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
  obtain ⟨pos', final, emitted, hrun, ⟨_, hp', hfinal, hemitted⟩, hs⟩ :=
    h x pos ws out ⟨rfl, hp, rfl⟩
  subst final emitted
  let start := wordsCfgAt (State := Unit) x pos none big out
  let small := wordsCfgAt (State := Unit) x pos' none ws' (out ++ output)
  have hstart : viewCfg e start = wordsCfgAt x pos none ws out := by
    refine Cfg.ext rfl rfl ?_ rfl rfl
    exact funext fun i => congrArg tapeOfList (hi i)
  have hbody : RunsBetween tm (viewCfg e start) small t s := hstart ▸ ⟨hrun, hs⟩
  have hend : embed e small start.workTapes start.workTapePos =
      wordsCfgAt x pos' none big' (out ++ output) := by
    refine Cfg.ext rfl rfl (funext fun i => ?_) (funext fun i => ?_) rfl <;>
      by_cases hm : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hm
      simpa [small, wordsCfgAt] using (congrArg tapeOfList (ho j)).symm
    · simp [embed, partialInv_eq_none e hm, start, wordsCfgAt, hextra i hm]
    · obtain ⟨j, rfl⟩ := hm
      simp [small, wordsCfgAt]
    · simp [embed, partialInv_eq_none e hm, start, wordsCfgAt]
  have he := hbody.extendTapes e
  rw [hend] at he
  exact ⟨pos', big', output, he.1, ⟨rfl, hp', rfl, rfl⟩, he.2⟩

end Turing.MultiTapeTM
