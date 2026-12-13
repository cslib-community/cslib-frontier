/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Reversible

/-!
# Client tests and boundary witnesses for `Reversible`

Verifies via ordinary `import` (no `import all`):
1. `moveInputPos_injective_of_noClamp` on the `n = 0` (`input = []`) boundary.
2. A concrete 0-work-tape halting `MultiTapeTM` proved `IsReversible` via `IsReversible.of_local`
   and computing `[true]` in time `1` and space `0` on every input (including `[]`).
3. Clean-halting witness (including `inputPos` reset) for `bennett73TM` on empty and non-empty
   inputs, and a non-vacuity membership witness `Set.univ ∈ RevDTIME encBits (fun _ => 1)`.
4. Canonical ordinary-import checks for `BdState`, `normalizeBoundaryTM`, `histWidth`,
   `Bennett73State`, and `bennett73TM` (`DecidableEq`, `Fintype`, `.q₀`/`.tr` equations, and
   `histWidth_le`).
-/

public section

namespace CslibFrontierTests.Computability.Machines.Turing.MultiTape.Reversible

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Encodings
open Cslib.Complexity

/-- Concrete 1-state, 0-work-tape reversible machine that halts in 1 step emitting `true`. -/
private noncomputable def constTrueRevTM : MultiTapeTM 0 Bool Unit :=
  ofTr () fun _ _ _ =>
    { state := none
      output := some true
      inputTape := 0
      workTapes := fun i => Fin.elim0 i }

private theorem constTrueRevTM_step_init (input : List Bool) :
    constTrueRevTM.runFrom (constTrueRevTM.initCfg input) 1 =
      Cfg.mk none (constTrueRevTM.initCfg input).inputPos
        (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) [true] := by
  rw [runFrom, Function.iterate_one, step_of_state (q := ()) rfl, constTrueRevTM, tr_ofTr]
  refine Cfg.ext rfl (by simp [Action.apply_inputPos])
    (funext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i) rfl

private theorem constTrueRevTM_noInputClamp (input : List Bool) (c : Cfg 0 Bool Unit input) :
    constTrueRevTM.NoInputClamp c := by
  unfold MultiTapeTM.NoInputClamp
  cases c.state with
  | none => trivial
  | some _ =>
    refine ⟨fun _ h => ?_, fun _ h => ?_⟩ <;>
      simp [constTrueRevTM, tr_ofTr] at h

/-- Non-vacuity witness for `IsReversible.of_local` on `constTrueRevTM`. -/
private theorem constTrueRevTM_isReversible : constTrueRevTM.IsReversible :=
  IsReversible.of_local (fun input _ => constTrueRevTM_noInputClamp input _)
    (fun _ _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ _ => ⟨rfl, fun i => Fin.elim0 i⟩)
    (fun q₁ q₂ _ _ _ _ _ _ => ⟨by cases q₁; cases q₂; rfl, funext fun i => Fin.elim0 i⟩)

/-- `constTrueRevTM` halts with `[true]` in time `1` and space `0` on every input. -/
private theorem constTrueRevTM_computes (input : List Bool) :
    constTrueRevTM.ComputesInTimeAndSpace input [true] 1 0 := by
  have h1 := constTrueRevTM_step_init input
  refine ⟨⟨1, by rw [h1], by rw [h1]⟩, runsInTime_of_halted (by rw [h1]), fun p => ?_⟩
  simp [MultiTapeNTM.ComputationPath.space, MultiTapeNTM.RunPath.space]

/-- Boundary witness for `moveInputPos_injective_of_noClamp` at `n = 0`. -/
theorem moveInputPos_zero_len_inj (p₁ p₂ : Fin 2)
    (heq : moveInputPos p₁ 0 = moveInputPos p₂ 0) : p₁ = p₂ :=
  moveInputPos_injective_of_noClamp
    ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
    ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩ heq

/-- Boundary witness for `moveInputPos_clampInputMove` at `n = 0`. -/
example (pos : Fin 2) (d : SignType) :
    moveInputPos pos (clampInputMove (posBd pos) d) = moveInputPos pos d :=
  moveInputPos_clampInputMove pos d

/-- Boundary witness for `posBd_after_checkBd` at `dAct = .zero`. -/
example {input : List Bool} (pos : Fin (input.length + 2)) (hbd1 : posBd pos = 1) :
    (match inputAt input (moveInputPos pos .zero).val with
      | some _ => (1 : Fin 3)
      | none => if decide ((SignType.zero : SignType) = .pos) then 2 else 0) =
    posBd (moveInputPos pos .zero) :=
  posBd_after_checkBd pos .zero hbd1

/-- Concrete non-vacuity and clean-halting witness for `bennett73TM_isReversible` and
`bennett73TM_spec` on every input (including `input = []` and `input = [false]`). -/
private theorem bennett73TM_clean_witness (input : List Bool) :
    (bennett73TM constTrueRevTM true).IsReversible ∧
      ∃ T ≤ (4 * histWidth 0 Unit + 5) * 4 + 6,
        ((bennett73TM constTrueRevTM true).runFrom
          ((bennett73TM constTrueRevTM true).initCfg input) T).Halted ∧
        ((bennett73TM constTrueRevTM true).runFrom
          ((bennett73TM constTrueRevTM true).initCfg input) T).output = [true] ∧
        ((bennett73TM constTrueRevTM true).runFrom
          ((bennett73TM constTrueRevTM true).initCfg input) T).workTapes = (fun _ _ => none) ∧
        ((bennett73TM constTrueRevTM true).runFrom
          ((bennett73TM constTrueRevTM true).initCfg input) T).workTapePos = (fun _ => 0) ∧
        ((bennett73TM constTrueRevTM true).runFrom
          ((bennett73TM constTrueRevTM true).initCfg input) T).inputPos =
          ((bennett73TM constTrueRevTM true).initCfg input).inputPos :=
  ⟨bennett73TM_isReversible constTrueRevTM true,
    (bennett73TM_spec constTrueRevTM true (constTrueRevTM_computes input) (fun _ => rfl)).2⟩

/-- Non-vacuity witness that `Set.univ ∈ RevDTIME encBits (fun _ => 1)`. -/
theorem univ_mem_revDTIME : (Set.univ : Set (List Bool)) ∈ RevDTIME encBits (fun _ => 1) := by
  refine ⟨1, 0, 0, Unit, inferInstance, constTrueRevTM, constTrueRevTM_isReversible, fun a => ?_⟩
  have h := constTrueRevTM_computes (encBits a)
  simp only [indicator, encBool_apply, Set.mem_univ]
  exact ⟨h.1, h.2.1.mono (by omega), h.2.2.mono (by omega)⟩

/-- Ordinary-import checks for `BdState` and `Bennett73State` `DecidableEq`/`Fintype` instances,
`histWidth_le`, and canonical `.q₀`/`.tr` laws of `normalizeBoundaryTM` and `bennett73TM`. -/
example :
    let _ : DecidableEq (BdState Unit) := inferInstance
    let _ : Fintype (BdState Unit) := inferInstance
    let _ : DecidableEq (Bennett73State 0 Unit) := inferInstance
    let _ : Fintype (Bennett73State 0 Unit) := inferInstance
    (BdState.init : BdState Unit) ≠ BdState.emitHalt true ∧
    Function.Injective (BdState.emitHalt (State := Unit)) ∧
    (Bennett73State.boot : Bennett73State 0 Unit) ≠ Bennett73State.finishHalt true ∧
    Function.Injective (Bennett73State.finishHalt (k := 0) (State := Unit)) ∧
    0 < Fintype.card (BdState Unit) ∧
    0 < Fintype.card (Bennett73State 0 Unit) ∧
    (normalizeBoundaryTM constTrueRevTM true).q₀ = BdState.init ∧
    ((normalizeBoundaryTM constTrueRevTM true).tr BdState.init none (fun _ => none)).state =
      some (BdState.emitHalt true) ∧
    ((normalizeBoundaryTM constTrueRevTM true).tr (BdState.emitHalt true) none
      (fun _ => none)).state = none ∧
    ((normalizeBoundaryTM constTrueRevTM true).tr BdState.init (some false)
      (fun _ => none)).output = none ∧
    (∀ q inp w, ((normalizeBoundaryTM constTrueRevTM true).tr q inp w).state ≠
      some BdState.init) ∧
    (∀ q inp w,
      (((normalizeBoundaryTM constTrueRevTM true).tr q inp w).state = none ↔
          ∃ ans, q = BdState.emitHalt ans) ∧
        (((normalizeBoundaryTM constTrueRevTM true).tr q inp w).output.isSome = true ↔
          ∃ ans, q = BdState.emitHalt ans)) ∧
    (1 ≤ histWidth 0 Unit ∧
      histWidth 0 Unit ≤ 2 * 0 + Nat.log2 (15 * Fintype.card Unit + 1) + 4) ∧
    (bennett73TM constTrueRevTM true).q₀ = Bennett73State.boot ∧
    ((bennett73TM constTrueRevTM true).tr Bennett73State.boot none
      (fun _ => none)).output = none ∧
    ((bennett73TM constTrueRevTM true).tr (Bennett73State.finishHalt true) none
      (fun _ => none)).output = some true ∧
    (∀ q inp w, ((bennett73TM constTrueRevTM true).tr q inp w).state ≠
      some Bennett73State.boot) ∧
    (∀ q inp w,
      (((bennett73TM constTrueRevTM true).tr q inp w).state = none ↔
          ∃ v, q = Bennett73State.finishHalt v) ∧
        (((bennett73TM constTrueRevTM true).tr q inp w).output.isSome = true ↔
          ∃ v, q = Bennett73State.finishHalt v)) := by
  refine ⟨BdState.init_ne_emitHalt true, BdState.emitHalt_injective,
    Bennett73State.boot_ne_finishHalt true, Bennett73State.finishHalt_injective,
    Fintype.card_pos_iff.mpr ⟨BdState.init⟩,
    Fintype.card_pos_iff.mpr ⟨Bennett73State.boot⟩,
    normalizeBoundaryTM_q₀ _ _, ?_, ?_, ?_,
    normalizeBoundaryTM_tr_state_ne_init _ _,
    normalizeBoundaryTM_tr_halt_and_out_iff _ _,
    ⟨histWidth_pos 0 Unit, histWidth_le 0 Unit⟩,
    bennett73TM_q₀ _ _, ?_, ?_, bennett73TM_tr_state_ne_boot _ _,
    bennett73TM_tr_halt_and_out_iff _ _⟩
  · rw [normalizeBoundaryTM_tr_init_none]
  · rw [normalizeBoundaryTM_tr_emitHalt]
  · exact (normalizeBoundaryTM_tr_init_some _ _ _ _).2.2.1
  · exact (bennett73TM_tr_boot _ _ _ _).2.2.2.2.1
  · rw [bennett73TM_tr_finishHalt]

end CslibFrontierTests.Computability.Machines.Turing.MultiTape.Reversible
