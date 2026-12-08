/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ThreeSum.ChanHe.TraversalPending
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.ChanHe.TraversalTime

/-!
# Native dispatch after popping a Chan–He entry

The zero-fuel and empty-array cases execute their actual branch paths. Live calls execute the
complete visit followed by all three native child pushes. No guard is evaluated by a host
program, and skipped entries retain the same charged pop as live entries.

## Main results

* `body_skip`: actual pop and dispatch for every skipped entry.
* `body_live`: the four actual negative branches connect a pop to the complete live suffix.

These control-flow composition proofs are original.
-/

public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.Traversal

open Cslib.WordRAM

/-- A zero fuel or length skips the live-node continuation in at most eight instructions. -/
theorem dispatch_skip {w r : ℕ} (bank : Fin 128 → Fin r) (live : Code .standard r)
    {y : Data r} {e : Entry} (hl : e.Loaded (y.comap bank)) (hz : y.regs (bank zero) = 0)
    (hskip : e.fuel = 0 ∨ (e.data 0).length = 0 ∨
      (e.data 1).length = 0 ∨ (e.data 2).length = 0) :
    ExecWithin w (dispatch bank live) y y 8 := by
  have idle : Exec (B := .standard) w (.op (.copy (bank (slot 0)) (bank (slot 0)))) y y 1 :=
    Exec.copy_self
  have pos {r n} (hr : (y.comap bank).regs r = n) (hn : n = 0) :
      (Cond.eq (bank r) (bank zero)).Holds y := hr.trans (hn.trans hz.symm)
  have neg {r n} (hr : (y.comap bank).regs r = n) (hn : n ≠ 0) :
      ¬(Cond.eq (bank r) (bank zero)).Holds y := fun hc => hn (hr.symm.trans (hc.trans hz))
  by_cases hf : e.fuel = 0
  · exact (Exec.branch_pos (pos hl.1 hf) idle).within.mono (by decide)
  by_cases h₀ : (e.data 0).length = 0
  · exact (Exec.branch_neg (neg hl.1 hf) (.branch_pos (pos (hl.2.2 0) h₀) idle)).within.mono
      (by decide)
  by_cases h₁ : (e.data 1).length = 0
  · exact (Exec.branch_neg (neg hl.1 hf) (.branch_neg (neg (hl.2.2 0) h₀)
      (.branch_pos (pos (hl.2.2 1) h₁) idle))).within.mono (by decide)
  exact (Exec.branch_neg (neg hl.1 hf) (.branch_neg (neg (hl.2.2 0) h₀)
    (.branch_neg (neg (hl.2.2 1) h₁)
      (.branch_pos (pos (hl.2.2 2) (by lia)) idle)))).within.mono (by decide)

/-- A live descriptor reaches its continuation after four native negative branches. -/
theorem dispatch_live {w r T : ℕ} (bank : Fin 128 → Fin r) {live : Code .standard r}
    {x y : Data r} {e : Entry} (hl : e.Loaded (x.comap bank)) (hz : x.regs (bank zero) = 0)
    (hf : e.fuel ≠ 0) (hn : ∀ j, (e.data j).length ≠ 0) (h : ExecWithin w live x y T) :
    ExecWithin w (dispatch bank live) x y (T + 8) := by
  have neg {r n} (hr : (x.comap bank).regs r = n) (hn : n ≠ 0) :
      ¬(Cond.eq (bank r) (bank zero)).Holds x := fun hc => hn (hr.symm.trans (hc.trans hz))
  exact (((h.branch_neg (neg (hl.2.2 2) (hn 2))).branch_neg (neg (hl.2.2 1) (hn 1))).branch_neg
    (neg (hl.2.2 0) (hn 0))).branch_neg (neg hl.1 hf)

/-- Every skipped entry executes the actual seven-word pop and the appropriate guard path.
The resulting data is exactly the pop result; the self-copy does not change it. -/
theorem body_skip {w : ℕ} {x y : Data 128} {e : Entry}
    (hp : Exec w popFrame x y 17) (hl : e.Loaded y) (hz : y.regs zero = 0)
    (hskip : e.fuel = 0 ∨ (e.data 0).length = 0 ∨
      (e.data 1).length = 0 ∨ (e.data 2).length = 0) :
    ExecWithin w body x y 107 :=
  (hp.within.seq (dispatch_skip id _ hl hz hskip)).mono (by decide)

/-- A live entry takes all four native negative branches before executing the supplied actual
visit and three-push executions. The bound charges the pop and eight branch/jump steps. -/
theorem body_live {w T : ℕ} {x a b y : Data 128} {e : Entry}
    (hp : Exec w popFrame x a 17) (hl : e.Loaded a) (hz : a.regs zero = 0)
    (hf : e.fuel ≠ 0) (hn : ∀ j, (e.data j).length ≠ 0)
    (hv : ExecWithin w visit a b T) (hc : Exec w pushChildren b y 66) :
    ExecWithin w body x y (T + 314) := by
  exact (hp.within.seq (dispatch_live id hl hz hf hn (hv.seq hc.within))).mono (by lia)

end Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.Traversal
