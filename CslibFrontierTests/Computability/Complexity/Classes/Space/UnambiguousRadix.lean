/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.Space.UnambiguousRadix

/-! # Unambiguous space equals nondeterministic space without constructibility

Non-vacuity witnesses (including a concrete non-halting cyclic recognizer) for
`Classes.Space.UnambiguousRadix`.
-/

namespace CslibFrontierTests.Space.UnambiguousRadix

open Cslib.Complexity Turing Turing.MultiTapeTM

/-- Non-vacuity witness on the infinite binary-word domain `List Bool`: a concrete cyclic
(non-halting) 0-work-tape NTM recognizes `{w | w.head? = some true}` in zero work space, so both
the language and its complement lie in `USPACE encBits Nat.log2` via
`mem_USPACE_of_recognizesInSpace` and `compl_mem_USPACE`. -/
example :
    {w : List Bool | w.head? = some true} ∈ USPACE encBits Nat.log2 ∧
    ({w : List Bool | w.head? = some true}ᶜ : Set (List Bool)) ∈ USPACE encBits Nat.log2 := by
  let loopAction : Action 0 Bool Bool :=
    { inputTape := 0, workTapes := Fin.elim0, output := none, state := some false }
  let acceptAction : Action 0 Bool Bool :=
    { inputTape := 0, workTapes := Fin.elim0, output := some true, state := none }
  let cyclicBitRecognizer : MultiTapeNTM 0 Bool Bool :=
    { q₀ := false
      Tr := fun q bit _ act =>
        (q = false ∧ act = loopAction) ∨ (q = false ∧ bit = some true ∧ act = acceptAction) }
  have hacc (w : List Bool) : cyclicBitRecognizer.Accepts w ↔ w.head? = some true := by
    constructor
    · rintro ⟨p, hhalt, _⟩
      have hinv : ∀ i : Fin (p.toRunPath.length + 1),
          ((p.toRunPath i).state = some false ∧ (p.toRunPath i).inputPos = 1 ∧
            (p.toRunPath i).output = []) ∨
          ((p.toRunPath i).state = none ∧ w.head? = some true ∧
            (p.toRunPath i).output = [true]) := by
        intro i
        induction i using Fin.induction with
        | zero =>
          left
          have hhead : p.toRunPath 0 = Cfg.init cyclicBitRecognizer.q₀ w := p.head_eq
          simp [hhead, Cfg.init, cyclicBitRecognizer]
        | succ j ih =>
          have hstep : cyclicBitRecognizer.Step (p.toRunPath j.castSucc) (p.toRunPath j.succ) :=
            p.toRunPath.step j
          rcases ih with ⟨hq, hpos, hout₀⟩ | ⟨hnone, hw, hout₁⟩
          · simp only [MultiTapeNTM.Step, hq] at hstep
            obtain ⟨act, htr, hnext⟩ := hstep
            simp only [cyclicBitRecognizer] at htr
            rcases htr with ⟨-, rfl⟩ | ⟨-, hbit, rfl⟩
            · left
              refine ⟨?_, ?_, ?_⟩ <;> simp [hnext, Action.apply, loopAction, hpos, hout₀]
            · right
              have hw : w.head? = some true := by
                cases w with
                | nil => simp [Cfg.inputSymbol, hpos] at hbit
                | cons b bs => simpa [Cfg.inputSymbol, hpos] using hbit
              refine ⟨?_, hw, ?_⟩ <;> simp [hnext, Action.apply, acceptAction, hout₀]
          · right
            simp only [MultiTapeNTM.Step, hnone] at hstep
            exact ⟨hstep ▸ hnone, hw, hstep ▸ hout₁⟩
      rcases hinv (Fin.last p.toRunPath.length) with ⟨hq, -, -⟩ | ⟨-, hw, -⟩
      · have hlast : p.last.state = none := hhalt
        rw [show p.last = p.toRunPath (Fin.last p.toRunPath.length) from rfl, hq] at hlast
        cases hlast
      · exact hw
    · intro hw
      cases w with
      | nil => cases hw
      | cons b bs =>
        obtain rfl : b = true := Option.some.inj hw
        let c0 : Cfg 0 Bool Bool (true :: bs) := cyclicBitRecognizer.initCfg (true :: bs)
        let c1 : Cfg 0 Bool Bool (true :: bs) := acceptAction.apply c0
        have hstep : cyclicBitRecognizer.Step c0 c1 := ⟨acceptAction, Or.inr ⟨rfl, rfl, rfl⟩, rfl⟩
        exact ⟨⟨RelSeries.cons (RelSeries.singleton _ c1) c0 hstep, rfl⟩, rfl, rfl⟩
  have hmem : {w : List Bool | w.head? = some true} ∈ USPACE encBits Nat.log2 := by
    refine mem_USPACE_of_recognizesInSpace (fun _ => le_rfl)
      (k := 0) (c₁ := 0) (c₂ := 0) (ntm := cyclicBitRecognizer) fun w => ⟨?_, ?_⟩
    · intro p
      simp [MultiTapeNTM.ComputationPath.space, MultiTapeNTM.RunPath.space]
    · simpa [encBits_apply] using (hacc w).symm
  exact ⟨hmem, compl_mem_USPACE (fun _ => le_rfl) hmem⟩

/-- `NSPACE_eq_USPACE` applies on the infinite binary-word domain `List Bool` for arbitrary
non-constructible space bounds `s ≥ Nat.log2`. -/
example (f : ℕ → ℕ) :
    NSPACE encBits (fun n => Nat.log2 n + f n) = USPACE encBits (fun n => Nat.log2 n + f n) :=
  NSPACE_eq_USPACE encBits fun _ => Nat.le_add_right _ _

/-- Non-monotone space bound witness: `NSPACE` and `USPACE` coincide even on oscillating bounds
with no space-constructibility assumption. -/
example :
    NSPACE encBits (fun n => Nat.log2 n + if n % 2 = 0 then 0 else n) =
      USPACE encBits (fun n => Nat.log2 n + if n % 2 = 0 then 0 else n) :=
  NSPACE_eq_USPACE encBits fun _ => Nat.le_add_right _ _

end CslibFrontierTests.Space.UnambiguousRadix
