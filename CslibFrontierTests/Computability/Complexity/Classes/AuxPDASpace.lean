/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.AuxPDASpace
import CslibFrontier.Tactic.PolyTime

/-!
# Tests for `AuxPDASpace`

Concrete boundary and client checks for Cook's theorem (1971) characterizing `P` via deterministic
and nondeterministic logarithmic-space auxiliary pushdown automata, including determinism vs.
nondeterminism witnesses, non-halting recognition vs. halting decision, and the main class
equalities.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.AuxPDASpace

open Cslib.Complexity Turing Turing.AuxPDA Turing.MultiTapeTM

/-- Boundary witnesses: a deterministic 0-tape `AuxPDA` that loops in `q₀` (`RecognizesInSpace`
without `DecidesInSpace`, yet still in `AL` via `mem_AL_of_auxPDA_recognizesInSpace`), and a
0-tape `AuxPDA` with two distinct transitions (`¬ IsDeterministic`). -/
example :
    ∃ (Mloop Mnondet : AuxPDA 0 Bool Unit Unit),
      Mloop.IsDeterministic ∧
      Mloop.RecognizesInSpace encBits ∅ (fun _ => 0) ∧
      ¬ Mloop.DecidesInSpace encBits ∅ (fun _ => 0) ∧
      ¬ Mnondet.IsDeterministic ∧
      (∅ : Set (List Bool)) ∈ AL encBits := by
  let loopAct : AuxPDA.Action 0 Bool Unit Unit :=
    ⟨{ inputTape := 0, workTapes := Fin.elim0, output := none, state := some () }, .stay⟩
  let haltAct : AuxPDA.Action 0 Bool Unit Unit :=
    ⟨{ inputTape := 0, workTapes := Fin.elim0, output := some true, state := none }, .stay⟩
  let Mloop : AuxPDA 0 Bool Unit Unit :=
    { q₀ := (), Tr := fun _ _ _ _ act => act = loopAct }
  let Mnondet : AuxPDA 0 Bool Unit Unit :=
    { q₀ := (), Tr := fun _ _ _ _ act => act = loopAct ∨ act = haltAct }
  have hstep_loop (x : List Bool) : Mloop.Step (Mloop.initCfg x) (Mloop.initCfg x) := by
    refine ⟨loopAct, rfl, ?_⟩
    simp only [AuxPDA.Action.apply?, loopAct, StackOp.apply?_stay, Option.map_some,
      Option.some.injEq]
    exact AuxPDA.Cfg.ext
      (Turing.Cfg.ext rfl rfl (funext fun i => i.elim0) (funext fun i => i.elim0) rfl) rfl
  have hstate (x : List Bool) (p : Mloop.ComputationPath x) :
      p.last.tapes.state = some () := by
    have hrun : ∀ q : Mloop.RunPath x,
        q.head.tapes.state = some () → q.last.tapes.state = some () := by
      intro q hq
      induction q using RelSeries.inductionOn' with
      | singleton c => exact hq
      | snoc q c hc ih =>
        have hlast : q.last.tapes.state = some () :=
          ih (by simpa [RelSeries.head_snoc] using hq)
        change Mloop.Step q.last c at hc
        simp only [AuxPDA.Step, hlast] at hc
        obtain ⟨act, rfl, hact⟩ := hc
        simp only [AuxPDA.Action.apply?, loopAct, StackOp.apply?_stay, Option.map_some,
          Option.some.injEq] at hact
        simp only [RelSeries.last_snoc]
        rw [← hact]
        rfl
    exact hrun p.toRunPath (by rw [p.head_eq]; rfl)
  have hrec (s : List Bool → ℕ) : Mloop.RecognizesInSpace encBits ∅ s := by
    intro x
    refine ⟨runsInSpace_zero_tapes Mloop (encBits x) (s x), ?_⟩
    simp only [Set.mem_empty_iff_false, false_iff, AuxPDA.Accepts, not_exists, not_and]
    intro p hp _
    exact absurd (hp.symm.trans (hstate (encBits x) p)) (by decide)
  refine ⟨Mloop, Mnondet, fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂.symm, hrec _, ?_, ?_,
    mem_AL_of_auxPDA_recognizesInSpace (c := 0) (hrec _)⟩
  · rintro ⟨-, htime⟩
    obtain ⟨t, ht⟩ := htime []
    let p : Mloop.ComputationPath [] :=
      ⟨⟨t, fun _ => Mloop.initCfg [], fun _ => hstep_loop []⟩, rfl⟩
    have hh : p.last.Halted := ht p le_rfl
    exact absurd (hh.symm.trans (hstate [] p)) (by decide)
  · intro hdet
    have heq := hdet () none Fin.elim0 none loopAct haltAct (Or.inl rfl) (Or.inr rfl)
    have : (none : Option Bool) = some true := congrArg (fun a => a.tape.output) heq
    exact absurd this (by decide)

/-- Cook's (1971) headlines and inclusions on a concrete polynomial-time language. -/
example :
    let A : Set (List Bool) := {x | x.getD 0 false = true}
    A ∈ DetAuxPDASpace encBits Nat.log2 ∧
    A ∈ AuxPDASpace encBits Nat.log2 ∧
    LogCFL encBits ⊆ AuxPDASpace encBits Nat.log2 ∧
    AuxPDASpace encBits Nat.log2 ⊆ P encBits ∧
    DetAuxPDASpace encBits Nat.log2 = P encBits ∧
    AuxPDASpace encBits Nat.log2 = P encBits ∧
    DetAuxPDASpace encBits Nat.log2 = AuxPDASpace encBits Nat.log2 := by
  intro A
  have hP : A ∈ P encBits := ⟨fun x => x.getD 0 false, by polytime, fun _ => Iff.rfl⟩
  have hDet : A ∈ DetAuxPDASpace encBits Nat.log2 := DetAuxPDASpace_log_eq_P.symm.subset hP
  exact ⟨hDet,
    DetAuxPDASpace_subset_AuxPDASpace Nat.log2 hDet,
    LogCFL_subset_AuxPDASpace_log,
    AuxPDASpace_log_eq_P.subset,
    DetAuxPDASpace_log_eq_P,
    AuxPDASpace_log_eq_P,
    DetAuxPDASpace_log_eq_AuxPDASpace_log⟩

end CslibFrontierTests.Computability.Complexity.Classes.AuxPDASpace
