/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Cursor
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.OutputToTape
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.RunsBetween
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ForwardWork
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step

/-!
# Capturing an input-cursor computation's output on a work word

A subroutine may move the read-only input head and emit a bounded local result. Append that
result to the word on a fresh last tape, preserving its prefix and bringing its head back to
the first cell. The other work tapes and the physical input head follow the subroutine.
-/

@[expose] public section

namespace Turing.MultiTapeTM

variable {k : ℕ} {Symbol State : Type*} {input : List Symbol}

private theorem RunsBetween.prependOut {tm : MultiTapeTM k Symbol State}
    {c c' : Cfg k Symbol Unit input} {t s : ℕ} (h : RunsBetween tm c c' t s)
    (out : List Symbol) : RunsBetween tm (c.prependOutput out) (c'.prependOutput out) t s := by
  let f := tm.prependOutputHom out (input := input)
  have hr (m : ℕ) :
      tm.runFrom ((c.withState (some tm.q₀)).prependOutput out) m =
        (tm.runFrom (c.withState (some tm.q₀)) m).prependOutput out := runFrom_map f _ _
  refine ⟨(hr _).trans (congrArg (·.prependOutput out) h.1), ?_⟩
  exact (space_eq_of_workTapePos (tm := tm) _ (c.withState (some tm.q₀)) t fun m _ => by
    change (tm.runFrom ((c.withState (some tm.q₀)).prependOutput out) m).workTapePos = _
    rw [hr]; rfl).le.trans h.2

/-- Redirect the output of a bounded run to a last work tape. Its head starts at the end of
the old output and advances over precisely the newly emitted symbols. -/
theorem RunsBetween.outputToTape {tm : MultiTapeTM k Symbol State}
    {c c' : Cfg k Symbol Unit input} {t s : ℕ} (h : RunsBetween tm c c' t s) :
    RunsBetween tm.outputToTape (outCfg c) (outCfg c') t (s + (c'.output.length + 1)) := by
  let start := c.withState (some tm.q₀)
  let path := MultiTapeNTM.RunPath.ofDeterministic tm start t
  have hl : path.last = c'.withState none := h.1
  have hs := space_map_outCfgHom_le tm path
  rw [MultiTapeNTM.RunPath.map_ofDeterministic, hl] at hs
  exact ⟨(runFrom_map (outCfgHom tm) start t).trans (congrArg outCfg h.1),
    hs.trans (Nat.add_le_add_right h.2 _)⟩

/-- Append a physical-input subroutine's output to the last work tape. -/
noncomputable def appendOutput (tm : MultiTapeTM k Symbol State) :=
  ((forwardWork Symbol).extendTapes (tapeEmb (Fin.last k))).seq tm.outputToWord

private def cursorCfg (p : Fin (input.length + 2)) (ws : Fin k → List Symbol)
    (last : List Symbol) (head : ℕ) (out : List Symbol) : Cfg (k + 1) Symbol Unit input :=
  ⟨none, p, Fin.snoc (fun i => tapeOfList (ws i)) (tapeOfList last),
    Fin.snoc (fun _ => 0) (head : ℤ), out⟩

private theorem cursorCfg_out (p : Fin (input.length + 2)) (ws : Fin k → List Symbol)
    (last : List Symbol) :
    cursorCfg p ws last last.length [] = outCfg (wordsCfgAt input p none ws last) := by
  tm_step [cursorCfg, outCfg, wordsCfgAt, Fin.snoc_castSucc, Fin.snoc_last]

private theorem cursorCfg_zero (p : Fin (input.length + 2)) (ws : Fin k → List Symbol)
    (last out : List Symbol) :
    cursorCfg p ws last 0 out = wordsCfgAt input p none (Fin.snoc ws last) out := by
  refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext i <;> induction i using Fin.lastCases <;>
    simp [cursorCfg, wordsCfgAt]

private theorem cursorCfg_move (p : Fin (input.length + 2)) (ws : Fin k → List Symbol)
    (v : List Symbol) (i j : ℕ) {Q : Type*} (tm : MultiTapeTM 1 Symbol Q) {time : ℕ}
    (hr : tm.runFrom
      (⟨some tm.q₀, p, fun _ => tapeOfList v, fun _ => (i : ℤ), []⟩ : Cfg 1 Symbol Q input) time =
      ⟨none, p, fun _ => tapeOfList v, fun _ => (j : ℤ), []⟩) :
    RunsBetween (tm.extendTapes (tapeEmb (Fin.last k))) (cursorCfg p ws v i [])
      (cursorCfg p ws v j []) time (time + 1 + k) := by
  let small (h : ℕ) : Cfg 1 Symbol Unit input := ⟨none, p, fun _ => tapeOfList v, fun _ => h, []⟩
  have hsmall : RunsBetween tm (small i) (small j) time (time + 1) := by
    simpa only [one_mul] using RunsBetween.of_runFrom (tm := tm) (c := small i) (c' := small j) hr
  have hv : viewCfg (tapeEmb (Fin.last k)) (cursorCfg p ws v i []) = small i := by
    have hlast (l : Fin 1) : tapeEmb (Fin.last k) l = Fin.last k := rfl
    tm_step [viewCfg, cursorCfg, small, hlast, Fin.snoc_last]
  have hrest : embed (tapeEmb (Fin.last k)) (small j) (cursorCfg p ws v i []).workTapes
      (cursorCfg p ws v i []).workTapePos = cursorCfg p ws v j [] := by
    rw [embed_tapeEmb]
    tm_step [cursorCfg, small, Fin.snoc_last, Fin.snoc_castSucc]
  have he := RunsBetween.extendTapes (e := tapeEmb (Fin.last k)) (c := cursorCfg p ws v i [])
    (d := small j) (t := time) (s := time + 1) (tm := tm) (hv ▸ hsmall)
  simpa only [hrest, Nat.add_sub_cancel] using he

/-- On a prepared last work word, a cursor computation appends its emitted word and restores the
work head. The external output is unchanged. The space bound charges the stored words and the
subroutine workspace, independently of the running time. -/
theorem TransformsWordsAt.appendOutput {tm : MultiTapeTM k Symbol State} {x e : List Symbol}
    {p p' t s : ℕ} {ws ws' : Fin k → List Symbol}
    (h : TransformsWordsAt tm x p p' ws ws' e t s) (v : List Symbol) :
    TransformsWordsAt tm.appendOutput x p p' (Fin.snoc ws v) (Fin.snoc ws' (v ++ e)) []
      ((v.length + 1) + (t + ((v ++ e).length + 2)))
      ((v.length + 2 + k) + ((s + ((v ++ e).length + 1)) + ((v ++ e).length + 3 + k))) := by
  rintro raw q work out ⟨heq, hq, hw⟩
  subst raw work
  obtain ⟨q', actual, emitted, hr, ⟨_, hq', hactual, hemitted⟩, hs⟩ := h x q ws v ⟨rfl, hq, rfl⟩
  subst actual emitted
  have htm : RunsBetween tm (wordsCfgAt x q none ws v) (wordsCfgAt x q' none ws' (v ++ e)) t s :=
    ⟨hr, hs⟩
  have hforward := cursorCfg_move q ws v 0 v.length (forwardWork Symbol)
    (runFrom_forwardWork (input := x) q v [] (p := 0) (n := v.length) (by simp))
  have hrewind := cursorCfg_move q' ws' (v ++ e) (v ++ e).length 0 (rewindWork Symbol)
    (runFrom_rewindWork_none (input := x) q' (tapeOfList (v ++ e)) [] rfl le_rfl)
  have hmiddle := htm.outputToTape
  rw [← cursorCfg_out, ← cursorCfg_out] at hmiddle
  have hresult := (hforward.seq (hmiddle.seq hrewind)).prependOut out
  rw [cursorCfg_zero, cursorCfg_zero] at hresult
  refine ⟨q', Fin.snoc ws' (v ++ e), [], ?_, ⟨rfl, hq', rfl, rfl⟩, ?_⟩
  · simpa only [MultiTapeTM.appendOutput, outputToWord, wordsCfgAt, Cfg.prependOutput,
      Cfg.withState,
      List.append_nil] using hresult.1
  · simpa only [MultiTapeTM.appendOutput, outputToWord, wordsCfgAt, Cfg.prependOutput,
      Cfg.withState,
      List.append_nil] using hresult.2

end Turing.MultiTapeTM
