/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Counting
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.GapL.SharpLAdd
public import Mathlib.Algebra.Ring.Subsemiring.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Execution

/-!
# Multiplicative closure and semiring structure of `#L`

Proves that `Cslib.Complexity.SharpL` is closed under pointwise multiplication on native
logarithmic-space counting machines (`Turing.MultiTapeCTM`), bundling `SharpL` as a
`Subsemiring (α → ℕ)`.

## Main definitions

* `Cslib.Complexity.SharpL.subsemiring`: `#L` as a subsemiring of `α → ℕ`.

## Main results

* `Cslib.Complexity.SharpL.mul_mem`: `SharpL` is closed under pointwise multiplication.

## Implementation notes

* `mulCTM M₁ M₂` runs in three disjoint control phases (`MulState`):
  1. **Phase 1 (`first`)**: executes `M₁` on the lower `k₁` work tapes while tracking whether `M₁`'s
     output equals `[true]` in a 3-state automaton (`outTag : List Bool → Fin 3`), suppressing all
     output writes; accepting halts transition to `rewindStart` while non-accepting halts halt with
     empty output.
  2. **Phase 2 (`rewindStart` / `rewindScan`)**: deterministically scans the input head left to the
     left sentinel `0` and steps right to `1` in `O(n)` steps and `0` work-tape moves.
  3. **Phase 3 (`second`)**: executes `M₂` on the untouched upper `k₂` work tapes, emitting `M₂`'s
     output directly.
* Lower `k₁` tapes move only in Phase 1 (`mulCTM_lower_space_le`) and upper `k₂` tapes move only
  in Phase 3 (`mulCTM_upper_space_le`), yielding exact additive work space `s₁ + s₂`.
* Structural invariants (`CfgTapeEq`, `MulStepNotSecond`) record multi-field configuration
  agreements via named fields instead of nested conjunctions.
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeCTM Finset

variable {α : Type}

/-! ### Finite-control output monitor and product counting machine -/

/-- Finite-control summary of an output word for checking `output = [true]`:
`0` = `[]`, `1` = `[true]`, `2` = any other word. -/
private def outTag : List Bool → Fin 3
  | [] => 0
  | [true] => 1
  | _ => 2

private def stepOutTag (tag : Fin 3) (b : Option Bool) : Fin 3 :=
  match b with
  | none => tag
  | some true => if tag = 0 then 1 else 2
  | some false => 2

private theorem outTag_append (w : List Bool) (b : Option Bool) :
    outTag (w ++ b.toList) = stepOutTag (outTag w) b := by
  cases b with
  | none => simp only [Option.toList_none, List.append_nil, stepOutTag]
  | some b =>
    cases w with
    | nil => cases b <;> rfl
    | cons x xs => cases x <;> cases xs <;> cases b <;> rfl

private theorem outTag_eq_one_iff (w : List Bool) : outTag w = 1 ↔ w = [true] := by
  cases w with
  | nil => decide
  | cons x xs => cases x <;> cases xs <;> simp [outTag]

/-- Control state for logspace multiplication of two counting machines:
run `M₁` on tapes `0 .. k₁ - 1` monitoring `[true]` in `Fin 3`, rewind the input head in `0` extra
work space, then run `M₂` on blank tapes `k₁ .. k₁ + k₂ - 1`. -/
private inductive MulState (S₁ S₂ : Type) where
  | first (q : S₁) (tag : Fin 3)
  | rewindStart
  | rewindScan
  | second (q : S₂)

private instance instFiniteMulState {S₁ S₂ : Type} [Finite S₁] [Finite S₂] :
    Finite (MulState S₁ S₂) := by
  refine Finite.of_injective (f := fun s : MulState S₁ S₂ =>
    match s with
    | .first q t => Sum.inl (q, t)
    | .rewindStart => Sum.inr (Sum.inl false)
    | .rewindScan => Sum.inr (Sum.inl true)
    | .second q => Sum.inr (Sum.inr q)) ?_
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

/-- Native counting machine multiplying the accepting branch counts of `M₁` and `M₂` in additive
work space `s₁ + s₂`. -/
private def mulCTM {k₁ k₂ : ℕ} {S₁ S₂ : Type}
    (M₁ : MultiTapeCTM k₁ Bool S₁) (M₂ : MultiTapeCTM k₂ Bool S₂) :
    MultiTapeCTM (k₁ + k₂) Bool (MulState S₁ S₂) where
  initial := .first M₁.initial 0
  tr state sym work _ :=
    match state with
    | .first q tag =>
      (M₁.tr q sym (fun i => work (Fin.castAdd k₂ i)) Empty.elim).map fun a0 =>
        let act := MultiTapeMachine.Action.emptyOracleEquiv a0
        let tag' := stepOutTag tag act.output
        let nextSt : Option (MulState S₁ S₂) :=
          match act.state with
          | some q' => some (.first q' tag')
          | none => if tag' = 1 then some .rewindStart else none
        MultiTapeMachine.Action.emptyOracleEquiv.symm
          { inputTape := act.inputTape
            workTapes := Fin.addCases act.workTapes fun _ => (none, 0)
            output := none
            state := nextSt }
    | .rewindStart =>
      [MultiTapeMachine.Action.emptyOracleEquiv.symm
        { inputTape := -1
          workTapes := fun _ => (none, 0)
          output := none
          state := some .rewindScan }]
    | .rewindScan =>
      match sym with
      | some _ =>
        [MultiTapeMachine.Action.emptyOracleEquiv.symm
          { inputTape := -1
            workTapes := fun _ => (none, 0)
            output := none
            state := some .rewindScan }]
      | none =>
        [MultiTapeMachine.Action.emptyOracleEquiv.symm
          { inputTape := 1
            workTapes := fun _ => (none, 0)
            output := none
            state := some (.second M₂.initial) }]
    | .second q =>
      (M₂.tr q sym (fun j => work (Fin.natAdd k₁ j)) Empty.elim).map fun a0 =>
        let act := MultiTapeMachine.Action.emptyOracleEquiv a0
        MultiTapeMachine.Action.emptyOracleEquiv.symm
          { inputTape := act.inputTape
            workTapes := Fin.addCases (fun _ => (none, 0)) act.workTapes
            output := act.output
            state := act.state.map .second }

/-- Combine `M₁`-tapes and `M₂`-tapes into a single `(k₁ + k₂)`-tape configuration of `mulCTM`. -/
private def mulCfg {k₁ k₂ : ℕ} {S₁ S₂ : Type} {input : List Bool}
    (st : Option (MulState S₁ S₂)) (inPos : Fin (input.length + 2))
    (wt₁ : Fin k₁ → ℤ → Option Bool) (wp₁ : Fin k₁ → ℤ)
    (wt₂ : Fin k₂ → ℤ → Option Bool) (wp₂ : Fin k₂ → ℤ)
    (out : List Bool) : Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input where
  state := st
  inputPos := inPos
  workTapes := Fin.addCases wt₁ wt₂
  workTapePos := Fin.addCases wp₁ wp₂
  output := out

/-- Phase 1 control state of `mulCTM` corresponding to a configuration of `M₁`. -/
private def mulPhase1State {k₁ : ℕ} {S₁ S₂ : Type} {input : List Bool}
    (c₁ : Cfg k₁ Bool S₁ input) : Option (MulState S₁ S₂) :=
  match c₁.state with
  | some q => some (.first q (outTag c₁.output))
  | none => if outTag c₁.output = 1 then some .rewindStart else none

/-- Configuration of `mulCTM` representing `c₁` in Phase 1 with blank upper tapes. -/
private def mulPhase1Cfg {k₁ k₂ : ℕ} {S₁ S₂ : Type} {input : List Bool}
    (c₁ : Cfg k₁ Bool S₁ input) : Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input :=
  mulCfg (mulPhase1State c₁) c₁.inputPos c₁.workTapes c₁.workTapePos
    (fun _ _ => none) (fun _ => 0) []

/-- Configuration of `mulCTM` in Phase 2 (`rewindStart` or `rewindScan`) with frozen lower tapes
and blank upper tapes. -/
private def mulRewindCfg {k₁ k₂ : ℕ} {S₁ S₂ : Type} {input : List Bool}
    (st : MulState S₁ S₂) (inPos : Fin (input.length + 2))
    (wt₁ : Fin k₁ → ℤ → Option Bool) (wp₁ : Fin k₁ → ℤ) :
    Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input :=
  mulCfg (some st) inPos wt₁ wp₁ (fun _ _ => none) (fun _ => 0) []

/-- Configuration of `mulCTM` representing `c₂` in Phase 3 with frozen lower tapes `(wt₁, wp₁)`. -/
private def mulPhase3Cfg {k₁ k₂ : ℕ} {S₁ S₂ : Type} {input : List Bool}
    (wt₁ : Fin k₁ → ℤ → Option Bool) (wp₁ : Fin k₁ → ℤ)
    (c₂ : Cfg k₂ Bool S₂ input) : Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input :=
  mulCfg (c₂.state.map .second) c₂.inputPos wt₁ wp₁ c₂.workTapes c₂.workTapePos c₂.output

/-! ### Phase 1–3 halting and branch-count correctness -/

section MulCount

variable {k₁ k₂ : ℕ} {S₁ S₂ : Type} {input : List Bool}

/-- A single deterministic counting step preserves `HaltsWithin` and `acceptCount`. -/
private theorem haltsWithin_acceptCount_singleton {k : ℕ} {State : Type}
    {M : MultiTapeCTM k Bool State} {cfg : Cfg k Bool State input}
    {q : State} (hq : cfg.state = some q) {act : Turing.Action k Bool State}
    (hact : M.actions cfg = [act]) {t : ℕ} {cfg' : Cfg k Bool State input}
    (hnext : act.apply cfg = cfg') (hh : M.HaltsWithin t cfg') :
    M.HaltsWithin (t + 1) cfg ∧ M.acceptCount (t + 1) cfg = M.acceptCount t cfg' := by
  have hne : M.actions cfg ≠ [] := by
    rw [hact]
    simp
  refine ⟨HaltsWithin.step hne fun idx => ?_, ?_⟩
  · have h0 : idx.val = 0 :=
      Nat.lt_one_iff.mp (by simpa only [hact, List.length_singleton] using idx.isLt)
    change M.HaltsWithin t ((M.actions cfg)[idx.val].apply cfg)
    simpa only [hact, h0, List.getElem_cons_zero, hnext] using hh
  · rw [MultiTapeCTM.acceptCount, ← countP_runList, runList_succ _ cfg t q hq, hact,
      List.flatMap_singleton, hnext]
    exact countP_runList M (· == [true]) t cfg'

/-- Mapped actions transfer `HaltsWithin` one step. -/
private theorem haltsWithin_of_actions_map
    {M₁ : MultiTapeCTM k₁ Bool S₁} {M₂ : MultiTapeCTM k₂ Bool S₂}
    {c₁ : Cfg k₁ Bool S₁ input} {c₂ : Cfg k₂ Bool S₂ input}
    {lift : Turing.Action k₁ Bool S₁ → Turing.Action k₂ Bool S₂}
    (hne : M₁.actions c₁ ≠ []) (hact : M₂.actions c₂ = (M₁.actions c₁).map lift) {fuel : ℕ}
    (ih : ∀ idx : Fin (M₁.actions c₁).length,
      M₂.HaltsWithin fuel ((lift (M₁.actions c₁)[idx]).apply c₂)) :
    M₂.HaltsWithin (fuel + 1) c₂ := by
  have hne₂ : M₂.actions c₂ ≠ [] := by
    rw [hact]
    exact mt List.map_eq_nil_iff.1 hne
  refine HaltsWithin.step hne₂ fun idx => ?_
  have hlt : idx.val < (M₁.actions c₁).length := by
    simpa only [hact, List.length_map] using idx.isLt
  have hget : (M₂.actions c₂)[idx] = lift ((M₁.actions c₁)[idx.val]'hlt) := by
    change (M₂.actions c₂)[idx.val] = _
    simp only [hact, List.getElem_map]
  rw [hget]
  exact ih ⟨idx.val, hlt⟩

/-- Phase 3 of `mulCTM`: running `M₂` on the upper `k₂` tapes preserves `HaltsWithin` and exact
`acceptCount`. -/
private theorem mulCTM_phase3
    (M₁ : MultiTapeCTM k₁ Bool S₁) (M₂ : MultiTapeCTM k₂ Bool S₂)
    (wt₁ : Fin k₁ → ℤ → Option Bool) (wp₁ : Fin k₁ → ℤ)
    {t₂ : ℕ} {c₂ : Cfg k₂ Bool S₂ input} (h₂ : M₂.HaltsWithin t₂ c₂) :
    (mulCTM M₁ M₂).HaltsWithin t₂ (mulPhase3Cfg wt₁ wp₁ c₂) ∧
      (mulCTM M₁ M₂).acceptCount t₂ (mulPhase3Cfg wt₁ wp₁ c₂) = M₂.acceptCount t₂ c₂ := by
  induction h₂ with
  | @halt fuel c₂ hh =>
    have hst : (c₂.state.map MulState.second : Option (MulState S₁ S₂)) = none := by
      simp [hh]
    refine ⟨HaltsWithin.halt hst, ?_⟩
    rw [MultiTapeCTM.acceptCount, MultiTapeCTM.acceptCount, ← countP_runList, ← countP_runList,
      runList_halted _ hst, runList_halted _ hh]
    simp [mulPhase3Cfg, mulCfg, hh]
  | @step fuel c₂ hne hnext ih =>
    cases hs : c₂.state with
    | none => exact absurd (M₂.actions_of_halted hs) hne
    | some q =>
      -- Relate the Phase-3 actions and their results to `M₂`'s actions.
      let lift2 (act : Turing.Action k₂ Bool S₂) : Turing.Action (k₁ + k₂) Bool (MulState S₁ S₂) :=
        { inputTape := act.inputTape, workTapes := Fin.addCases (fun _ => (none, 0)) act.workTapes,
          output := act.output, state := act.state.map .second }
      let cfg : Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input :=
        mulCfg (some (.second q)) c₂.inputPos wt₁ wp₁ c₂.workTapes c₂.workTapePos c₂.output
      have hcfg_eq : mulPhase3Cfg wt₁ wp₁ c₂ = cfg := by
        simp [mulPhase3Cfg, cfg, hs]
      have hact : (mulCTM M₁ M₂).actions cfg = (M₂.actions c₂).map lift2 := by
        have hws : (fun j : Fin k₂ => cfg.workTapeSymbols (Fin.natAdd k₁ j)) =
            c₂.workTapeSymbols := funext fun j => by simp [Cfg.workTapeSymbols, cfg, mulCfg]
        have hin : cfg.inputSymbol = c₂.inputSymbol := by
          rw [Cfg.inputSymbol_eq_inputAt, Cfg.inputSymbol_eq_inputAt]
          rfl
        rw [actions, actions, hs]
        change ((mulCTM M₁ M₂).tr (.second q) cfg.inputSymbol cfg.workTapeSymbols Empty.elim).map
            MultiTapeMachine.Action.emptyOracleEquiv = _
        dsimp only [mulCTM]
        rw [hin, hws, List.map_map, List.map_map]
        exact List.map_congr_left fun a0 _ => by simp [lift2]
      have happly (act : Turing.Action k₂ Bool S₂) :
          (lift2 act).apply cfg = mulPhase3Cfg wt₁ wp₁ (act.apply c₂) := by
        apply Cfg.ext
        · rfl
        · rfl
        · funext i z
          induction i using Fin.addCases <;>
            simp [Turing.Action.apply_workTapes, lift2, cfg, mulPhase3Cfg, mulCfg]
        · funext i
          induction i using Fin.addCases <;>
            simp [Turing.Action.apply_workTapePos, lift2, cfg, mulPhase3Cfg, mulCfg]
        · rfl
      -- Lift both `HaltsWithin` and `acceptCount` across the mapped branch step.
      rw [hcfg_eq]
      refine ⟨haltsWithin_of_actions_map hne hact fun idx => by
        rw [happly]
        exact (ih idx).1, ?_⟩
      rw [MultiTapeCTM.acceptCount, MultiTapeCTM.acceptCount, ← countP_runList, ← countP_runList,
        runList_succ _ cfg fuel (.second q) rfl, runList_succ _ c₂ fuel q hs,
        hact, List.flatMap_map, List.countP_flatMap, List.countP_flatMap]
      congr 1
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp only [List.length_map] at hi
      simp only [List.getElem_map, happly]
      have hi_eq := (ih ⟨i, hi⟩).2
      rw [MultiTapeCTM.acceptCount, MultiTapeCTM.acceptCount, ← countP_runList,
        ← countP_runList] at hi_eq
      exact hi_eq

/-- Phase 2 of `mulCTM`: deterministic input-head rewind from any position in `Fin (n + 2)` to `1`,
taking at most `n + 3` steps and `0` work-tape moves, then handing off to Phase 3. -/
private theorem mulCTM_phase2
    (M₁ : MultiTapeCTM k₁ Bool S₁) (M₂ : MultiTapeCTM k₂ Bool S₂)
    (wt₁ : Fin k₁ → ℤ → Option Bool) (wp₁ : Fin k₁ → ℤ)
    (inPos : Fin (input.length + 2))
    {t₂ : ℕ} (h₂ : M₂.HaltsWithin t₂ (Cfg.init M₂.initial input)) :
    (mulCTM M₁ M₂).HaltsWithin (input.length + 2 + t₂)
        (mulRewindCfg .rewindStart inPos wt₁ wp₁) ∧
      (mulCTM M₁ M₂).acceptCount (input.length + 2 + t₂)
        (mulRewindCfg .rewindStart inPos wt₁ wp₁) =
        M₂.acceptCount t₂ (Cfg.init M₂.initial input) := by
  let stepRight : Turing.Action (k₁ + k₂) Bool (MulState S₁ S₂) :=
    { inputTape := 1, workTapes := fun _ => (none, 0), output := none,
      state := some (.second M₂.initial) }
  let stepLeft : Turing.Action (k₁ + k₂) Bool (MulState S₁ S₂) :=
    { inputTape := -1, workTapes := fun _ => (none, 0), output := none, state := some .rewindScan }
  have happly_left (st : MulState S₁ S₂) (p : Fin (input.length + 2)) :
      stepLeft.apply (mulRewindCfg st p wt₁ wp₁) =
        mulRewindCfg .rewindScan (moveInputPos p (-1)) wt₁ wp₁ :=
    Cfg.ext rfl rfl (funext fun _ => funext fun _ => rfl)
      (funext fun _ => by simp [Turing.Action.apply_workTapePos, stepLeft, mulRewindCfg, mulCfg])
      (by simp [Turing.Action.apply_output, stepLeft, mulRewindCfg, mulCfg])
  -- Induction on the remaining distance `m = p.val ≤ input.length` to the left sentinel `0`.
  have hscan : ∀ (m : ℕ) (p : Fin (input.length + 2)), p.val = m → p.val ≤ input.length →
      (mulCTM M₁ M₂).HaltsWithin (p.val + 1 + t₂) (mulRewindCfg .rewindScan p wt₁ wp₁) ∧
        (mulCTM M₁ M₂).acceptCount (p.val + 1 + t₂) (mulRewindCfg .rewindScan p wt₁ wp₁) =
          M₂.acceptCount t₂ (Cfg.init M₂.initial input) := by
    intro m
    induction m with
    | zero =>
      intro p hm _
      let sc : Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input := mulRewindCfg .rewindScan p wt₁ wp₁
      have hsym : sc.inputSymbol = none := by
        rw [Cfg.inputSymbol_eq_inputAt]
        simp [sc, mulRewindCfg, mulCfg, inputAt, hm]
      have hst : sc.state = some .rewindScan := rfl
      have hact : (mulCTM M₁ M₂).actions sc = [stepRight] := by
        simp only [actions, hst, mulCTM, hsym]
        rfl
      have hnext : stepRight.apply sc = mulPhase3Cfg wt₁ wp₁ (Cfg.init M₂.initial input) :=
        Cfg.ext rfl (Fin.ext (by
          change (moveInputPos p 1).val = 1
          rw [val_moveInputPos_eq_moveInputPosNat, hm]
          simp only [moveInputPosNat, SignType.coe_one]
          omega))
          (funext fun _ => funext fun _ => rfl)
          (funext fun _ => by
            simp [Turing.Action.apply_workTapePos, stepRight, sc, mulRewindCfg, mulPhase3Cfg,
              mulCfg, Cfg.init])
          (by
            simp [Turing.Action.apply_output, stepRight, sc, mulRewindCfg, mulPhase3Cfg, mulCfg,
              Cfg.init])
      have h3 := mulCTM_phase3 M₁ M₂ wt₁ wp₁ h₂
      have hstep := haltsWithin_acceptCount_singleton (q := .rewindScan) rfl hact hnext h3.1
      have htime : p.val + 1 + t₂ = t₂ + 1 := by omega
      rw [htime]
      exact ⟨hstep.1, hstep.2.trans h3.2⟩
    | succ m ih =>
      intro p hm hp
      let sc : Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input := mulRewindCfg .rewindScan p wt₁ wp₁
      have hsym : sc.inputSymbol = some (input[m]'(by omega)) := by
        rw [Cfg.inputSymbol_eq_inputAt]
        simp [sc, mulRewindCfg, mulCfg, inputAt, hm,
          List.getElem?_eq_getElem (by omega : m < input.length)]
      have hst : sc.state = some .rewindScan := rfl
      have hact : (mulCTM M₁ M₂).actions sc = [stepLeft] := by
        simp only [actions, hst, mulCTM, hsym]
        rfl
      let p' : Fin (input.length + 2) := moveInputPos p (-1)
      have hp'_val : p'.val = m := by
        rw [val_moveInputPos_eq_moveInputPosNat, hm]
        simp only [moveInputPosNat, SignType.coe_neg_one]
        omega
      have hrec := ih p' hp'_val (by omega)
      have hstep := haltsWithin_acceptCount_singleton (q := .rewindScan) rfl hact
        (happly_left .rewindScan p) hrec.1
      have htime : p.val + 1 + t₂ = (p'.val + 1 + t₂) + 1 := by omega
      rw [htime]
      exact ⟨hstep.1, hstep.2.trans hrec.2⟩
  -- Take the initial left step from `rewindStart`, guaranteeing `p₁.val ≤ input.length`.
  let p₁ : Fin (input.length + 2) := moveInputPos inPos (-1)
  have hp₁_le : p₁.val ≤ input.length := by
    have hin := inPos.isLt
    rw [val_moveInputPos_eq_moveInputPosNat]
    simp only [moveInputPosNat, SignType.coe_neg_one]
    omega
  have hact0 : (mulCTM M₁ M₂).actions (mulRewindCfg .rewindStart inPos wt₁ wp₁) = [stepLeft] := by
    simp [actions, mulCTM, mulRewindCfg, mulCfg, stepLeft]
  have hsc := hscan p₁.val p₁ rfl hp₁_le
  have hstep0 := haltsWithin_acceptCount_singleton (q := .rewindStart) rfl hact0
    (happly_left .rewindStart inPos)
    (hsc.1.mono (by omega : p₁.val + 1 + t₂ ≤ input.length + 1 + t₂))
  have htime0 : input.length + 2 + t₂ = (input.length + 1 + t₂) + 1 := by omega
  rw [htime0]
  exact ⟨hstep0.1, hstep0.2.trans ((hsc.1.branchCount_eq (by omega) _).trans hsc.2)⟩

/-- Phase 1 of `mulCTM`: running `M₁` on the lower `k₁` tapes multiplies accepting counts by
`M₂.acceptCount t₂ (init input)`. -/
private theorem mulCTM_phase1
    (M₁ : MultiTapeCTM k₁ Bool S₁) (M₂ : MultiTapeCTM k₂ Bool S₂)
    {t₁ t₂ : ℕ} (h₂ : M₂.HaltsWithin t₂ (Cfg.init M₂.initial input))
    {c₁ : Cfg k₁ Bool S₁ input} (h₁ : M₁.HaltsWithin t₁ c₁) :
    (mulCTM M₁ M₂).HaltsWithin (t₁ + (input.length + 2 + t₂)) (mulPhase1Cfg c₁) ∧
      (mulCTM M₁ M₂).acceptCount (t₁ + (input.length + 2 + t₂)) (mulPhase1Cfg c₁) =
        M₁.acceptCount t₁ c₁ * M₂.acceptCount t₂ (Cfg.init M₂.initial input) := by
  induction h₁ with
  | @halt fuel c₁ hh =>
    have hcnt₁ : M₁.acceptCount fuel c₁ = if c₁.output = [true] then 1 else 0 := by
      rw [MultiTapeCTM.acceptCount, ← countP_runList, runList_halted _ hh]
      simp [hh]
    rw [hcnt₁]
    by_cases hout : c₁.output = [true]
    · have hp2 := mulCTM_phase2 M₁ M₂ c₁.workTapes c₁.workTapePos c₁.inputPos h₂
      have hcfg_rw : mulPhase1Cfg (k₂ := k₂) (S₂ := S₂) c₁ =
          mulRewindCfg .rewindStart c₁.inputPos c₁.workTapes c₁.workTapePos := by
        simp [mulPhase1Cfg, mulPhase1State, mulRewindCfg, hh, hout, outTag]
      rw [hcfg_rw]
      simp only [hout, ↓reduceIte, one_mul]
      exact ⟨hp2.1.mono (Nat.le_add_left _ _),
        (hp2.1.branchCount_eq (Nat.le_add_left _ _) _).trans hp2.2⟩
    · have htag : outTag c₁.output ≠ 1 := fun h => hout ((outTag_eq_one_iff _).1 h)
      have hst_none : (mulPhase1Cfg (k₂ := k₂) (S₂ := S₂) c₁).state = none := by
        simp [mulPhase1Cfg, mulPhase1State, mulCfg, hh, htag]
      simp only [hout, ↓reduceIte, zero_mul]
      refine ⟨HaltsWithin.halt hst_none, ?_⟩
      rw [MultiTapeCTM.acceptCount, ← countP_runList, runList_halted _ hst_none]
      simp [mulPhase1Cfg, mulCfg]
  | @step fuel c₁ hne hnext ih =>
    cases hs : c₁.state with
    | none => exact absurd (M₁.actions_of_halted hs) hne
    | some q =>
      -- Lift each `M₁` action to a Phase-1 action updating the `Fin 3` output tag.
      let lift1 (act : Turing.Action k₁ Bool S₁) : Turing.Action (k₁ + k₂) Bool (MulState S₁ S₂) :=
        let tag' := stepOutTag (outTag c₁.output) act.output
        { inputTape := act.inputTape, workTapes := Fin.addCases act.workTapes fun _ => (none, 0),
          output := none,
          state := match act.state with
            | some q' => some (.first q' tag')
            | none => if tag' = 1 then some .rewindStart else none }
      let cfg : Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input :=
        mulCfg (some (.first q (outTag c₁.output))) c₁.inputPos c₁.workTapes
          c₁.workTapePos (fun _ _ => none) (fun _ => 0) []
      have hcfg_eq : mulPhase1Cfg (k₂ := k₂) (S₂ := S₂) c₁ = cfg := by
        simp [mulPhase1Cfg, mulPhase1State, cfg, hs]
      have hact : (mulCTM M₁ M₂).actions cfg = (M₁.actions c₁).map lift1 := by
        have hws : (fun i : Fin k₁ => cfg.workTapeSymbols (Fin.castAdd k₂ i)) =
            c₁.workTapeSymbols := funext fun i => by simp [Cfg.workTapeSymbols, cfg, mulCfg]
        have hin : cfg.inputSymbol = c₁.inputSymbol := rfl
        rw [actions, actions, hs]
        change ((mulCTM M₁ M₂).tr (.first q (outTag c₁.output)) cfg.inputSymbol
            cfg.workTapeSymbols Empty.elim).map MultiTapeMachine.Action.emptyOracleEquiv = _
        dsimp only [mulCTM]
        rw [hin, hws, List.map_map, List.map_map]
        exact List.map_congr_left fun a0 _ => by simp [lift1]
      have happly (act : Turing.Action k₁ Bool S₁) :
          (lift1 act).apply cfg = mulPhase1Cfg (act.apply c₁) := by
        apply Cfg.ext
        · change (lift1 act).state = mulPhase1State (act.apply c₁)
          simp only [lift1, mulPhase1State, Turing.Action.apply_state, Turing.Action.apply_output,
            outTag_append]
        · rfl
        · funext i z
          induction i using Fin.addCases <;>
            simp [Turing.Action.apply_workTapes, lift1, cfg, mulPhase1Cfg, mulCfg]
        · funext i
          induction i using Fin.addCases <;>
            simp [Turing.Action.apply_workTapePos, lift1, cfg, mulPhase1Cfg, mulCfg]
        · simp [Turing.Action.apply_output, lift1, cfg, mulPhase1Cfg, mulCfg]
      -- Combine the lifted branch counts using `List.sum_map_mul_right`.
      have htime : fuel + 1 + (input.length + 2 + t₂) = (fuel + (input.length + 2 + t₂)) + 1 := by
        omega
      rw [hcfg_eq]
      refine ⟨htime ▸ haltsWithin_of_actions_map hne hact fun idx => happly _ ▸ (ih idx).1, ?_⟩
      rw [htime, MultiTapeCTM.acceptCount, MultiTapeCTM.acceptCount, ← countP_runList,
        ← countP_runList,
        runList_succ _ cfg (fuel + (input.length + 2 + t₂)) (.first q (outTag c₁.output)) rfl,
        runList_succ _ c₁ fuel q hs,
        hact, List.flatMap_map, List.countP_flatMap, List.countP_flatMap,
        ← List.sum_map_mul_right]
      congr 1
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp only [List.length_map] at hi
      simp only [List.getElem_map, happly]
      have hi_eq := (ih ⟨i, hi⟩).2
      rw [MultiTapeCTM.acceptCount, MultiTapeCTM.acceptCount, ← countP_runList,
        ← countP_runList] at hi_eq
      exact hi_eq

end MulCount

/-! ### Phase invariants and additive space bound for `mulCTM` -/

section MulSpace

variable {k₁ k₂ : ℕ} {S₁ S₂ : Type} {input : List Bool}

private theorem runPath_zero {k : ℕ} {State : Type} {M : MultiTapeNTM k Bool State}
    (p : M.ComputationPath input) :
    p.toRunPath 0 = M.initCfg input :=
  p.head_eq

private theorem visitedByTapeHead_card_le_one_of_eq_zero {k : ℕ} {State : Type}
    {M : MultiTapeNTM k Bool State} (p : M.RunPath input) (i : Fin k)
    (h0 : ∀ m : Fin (p.length + 1), (p m).workTapePos i = 0) :
    (MultiTapeNTM.RunPath.visitedByTapeHead p i).card ≤ 1 := by
  refine (Finset.card_le_card (t := ({0} : Finset ℤ)) fun z hz => ?_).trans (by simp)
  simp only [MultiTapeNTM.RunPath.visitedByTapeHead, Finset.mem_image, Finset.mem_univ,
    true_and] at hz
  obtain ⟨m, rfl⟩ := hz
  rw [h0 m, Finset.mem_singleton]

private def mulIsFirst : Option (MulState S₁ S₂) → Bool
  | some (.first _ _) => true
  | _ => false

private def mulIsSecond : Option (MulState S₁ S₂) → Bool
  | some (.second _) => true
  | _ => false

private def mulUnFirst : Option (MulState S₁ S₂) → Option S₁
  | some (.first q _) => some q
  | _ => none

private def mulUnSecond : Option (MulState S₁ S₂) → Option S₂
  | some (.second q) => some q
  | _ => none

private def mulProj1 (c : Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input) : Cfg k₁ Bool S₁ input where
  state := mulUnFirst c.state
  inputPos := c.inputPos
  workTapes := fun i => c.workTapes (Fin.castAdd k₂ i)
  workTapePos := fun i => c.workTapePos (Fin.castAdd k₂ i)
  output := []

private def mulProj2 (c : Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input) : Cfg k₂ Bool S₂ input where
  state := mulUnSecond c.state
  inputPos := c.inputPos
  workTapes := fun j => c.workTapes (Fin.natAdd k₁ j)
  workTapePos := fun j => c.workTapePos (Fin.natAdd k₁ j)
  output := c.output

/-- Agreement of two configurations on control state, input head, work tapes, and work heads
(ignoring the output tape). -/
private structure CfgTapeEq {k : ℕ} {State : Type}
    (c₁ c₂ : Cfg k Bool State input) : Prop where
  state_eq : c₁.state = c₂.state
  inputPos_eq : c₁.inputPos = c₂.inputPos
  workTapes_eq : c₁.workTapes = c₂.workTapes
  workTapePos_eq : c₁.workTapePos = c₂.workTapePos

/-- Entry condition when `mulCTM` transitions into Phase 3 (`second`) from `rewindScan`. -/
private structure MulEnterSecond (M₂ : MultiTapeCTM k₂ Bool S₂)
    (c c' : Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input) : Prop where
  source_state_eq : c.state = some .rewindScan
  inputSymbol_eq : c.inputSymbol = none
  target_state_eq : c'.state = some (.second M₂.initial)
  inputPos_eq : c'.inputPos = moveInputPos c.inputPos 1

/-- Step invariants for `mulCTM` while not yet in Phase 3 (`second`). -/
private structure MulStepNotSecond (M₂ : MultiTapeCTM k₂ Bool S₂)
    (c c' : Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input) : Prop where
  upperTapes_eq : ∀ j : Fin k₂, c'.workTapes (Fin.natAdd k₁ j) = c.workTapes (Fin.natAdd k₁ j)
  upperPos_eq : ∀ j : Fin k₂, c'.workTapePos (Fin.natAdd k₁ j) = c.workTapePos (Fin.natAdd k₁ j)
  output_eq : c'.output = c.output
  enterSecond : mulIsSecond c'.state → MulEnterSecond M₂ c c'

/-- Prefix invariant before the first Phase-3 index `r₀`. -/
private structure MulBeforeSecond {M₁ : MultiTapeCTM k₁ Bool S₁} {M₂ : MultiTapeCTM k₂ Bool S₂}
    (p : (mulCTM M₁ M₂).toNTM.ComputationPath input)
    (r₀ : Fin (p.toRunPath.length + 1)) (m : ℕ) (hm : m < r₀.val + 1) : Prop where
  not_second : m < r₀.val → ¬ mulIsSecond (p.toRunPath ⟨m, by omega⟩).state
  output_eq : (p.toRunPath ⟨m, by omega⟩).output = []
  upperTapes_blank : ∀ j : Fin k₂,
    (p.toRunPath ⟨m, by omega⟩).workTapes (Fin.natAdd k₁ j) = (fun _ => none)
  upperPos_zero : ∀ j : Fin k₂,
    (p.toRunPath ⟨m, by omega⟩).workTapePos (Fin.natAdd k₁ j) = 0

/-- Step characterization for `mulCTM` while in Phase 1 (`first`). -/
private theorem mulCTM_step_first
    {M₁ : MultiTapeCTM k₁ Bool S₁} {M₂ : MultiTapeCTM k₂ Bool S₂}
    {c c' : Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input}
    (hst : (mulCTM M₁ M₂).toNTM.Step c c') {q : S₁} {tag : Fin 3}
    (hcs : c.state = some (.first q tag)) :
    ∃ act : Turing.Action k₁ Bool S₁,
      M₁.toNTM.Tr q c.inputSymbol (mulProj1 c).workTapeSymbols act ∧
      CfgTapeEq (mulProj1 c') (act.apply (mulProj1 c)) := by
  simp only [MultiTapeNTM.Step, hcs] at hst
  obtain ⟨act, htr, rfl⟩ := hst
  simp only [MultiTapeCTM.toNTM, mulCTM, List.mem_map] at htr
  obtain ⟨a0, ha0_mem, ha0_eq⟩ := htr
  have hact := (congrArg MultiTapeMachine.Action.emptyOracleEquiv ha0_eq).symm
  simp only [Equiv.apply_symm_apply] at hact
  subst hact
  have htr₁ : M₁.toNTM.Tr q c.inputSymbol (mulProj1 c).workTapeSymbols
      (MultiTapeMachine.Action.emptyOracleEquiv a0) := by
    simp only [MultiTapeCTM.toNTM, Equiv.symm_apply_apply]
    exact ha0_mem
  refine ⟨MultiTapeMachine.Action.emptyOracleEquiv a0, htr₁, ⟨?_, rfl,
    funext fun _ => funext fun _ => by simp [mulProj1, Turing.Action.apply_workTapes],
    funext fun _ => by simp [mulProj1, Turing.Action.apply_workTapePos]⟩⟩
  cases hst' : (MultiTapeMachine.Action.emptyOracleEquiv a0).state with
  | some q' => simp [mulProj1, mulUnFirst, Turing.Action.apply_state, hst']
  | none =>
    simp only [mulProj1, Turing.Action.apply_state, hst']
    split_ifs <;> rfl

/-- Outside Phase 1, `mulCTM` freezes lower tapes and never re-enters Phase 1. -/
private theorem mulCTM_step_not_first
    {M₁ : MultiTapeCTM k₁ Bool S₁} {M₂ : MultiTapeCTM k₂ Bool S₂}
    {c c' : Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input}
    (hst : (mulCTM M₁ M₂).toNTM.Step c c') (hnot : ¬ mulIsFirst c.state) :
    ¬ mulIsFirst c'.state ∧
      ∀ i : Fin k₁, c'.workTapePos (Fin.castAdd k₂ i) = c.workTapePos (Fin.castAdd k₂ i) := by
  cases hcs : c.state with
  | none =>
    rw [(MultiTapeNTM.step_of_halt hcs).mp hst]
    exact ⟨hnot, fun _ => rfl⟩
  | some st =>
    simp only [MultiTapeNTM.Step, hcs] at hst
    obtain ⟨act, htr, rfl⟩ := hst
    cases st with
    | first _ _ => simp [mulIsFirst, hcs] at hnot
    | rewindStart =>
      simp only [MultiTapeCTM.toNTM, mulCTM, List.mem_singleton] at htr
      obtain rfl := MultiTapeMachine.Action.emptyOracleEquiv.symm.injective htr
      exact ⟨by simp [Turing.Action.apply_state, mulIsFirst],
        fun _ => by simp [Turing.Action.apply_workTapePos]⟩
    | rewindScan =>
      cases hsym : c.inputSymbol <;>
        (simp only [MultiTapeCTM.toNTM, mulCTM, hsym, List.mem_singleton] at htr
         obtain rfl := MultiTapeMachine.Action.emptyOracleEquiv.symm.injective htr
         exact ⟨by simp [Turing.Action.apply_state, mulIsFirst],
           fun _ => by simp [Turing.Action.apply_workTapePos]⟩)
    | second q =>
      simp only [MultiTapeCTM.toNTM, mulCTM, List.mem_map] at htr
      obtain ⟨a0, -, ha0_eq⟩ := htr
      obtain rfl := MultiTapeMachine.Action.emptyOracleEquiv.symm.injective ha0_eq.symm
      exact ⟨by cases (MultiTapeMachine.Action.emptyOracleEquiv a0).state <;>
          simp [Turing.Action.apply_state, mulIsFirst],
        fun _ => by simp [Turing.Action.apply_workTapePos]⟩

/-- Step invariants for `mulCTM` before entering Phase 3 (`second`). -/
private theorem mulCTM_step_not_second
    {M₁ : MultiTapeCTM k₁ Bool S₁} {M₂ : MultiTapeCTM k₂ Bool S₂}
    {c c' : Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input}
    (hst : (mulCTM M₁ M₂).toNTM.Step c c') (hnot : ¬ mulIsSecond c.state) :
    MulStepNotSecond M₂ c c' := by
  cases hcs : c.state with
  | none =>
    rw [(MultiTapeNTM.step_of_halt hcs).mp hst]
    exact ⟨fun _ => rfl, fun _ => rfl, rfl, fun h => absurd h hnot⟩
  | some st =>
    simp only [MultiTapeNTM.Step, hcs] at hst
    obtain ⟨act, htr, rfl⟩ := hst
    cases st with
    | first q tag =>
      simp only [MultiTapeCTM.toNTM, mulCTM, List.mem_map] at htr
      obtain ⟨a0, -, ha0_eq⟩ := htr
      obtain rfl := MultiTapeMachine.Action.emptyOracleEquiv.symm.injective ha0_eq.symm
      refine ⟨fun _ => funext fun _ => by simp [Turing.Action.apply_workTapes],
        fun _ => by simp [Turing.Action.apply_workTapePos],
        by simp [Turing.Action.apply_output], fun h2 => ?_⟩
      cases hst' : (MultiTapeMachine.Action.emptyOracleEquiv a0).state with
      | some _ => simp [Turing.Action.apply_state, mulIsSecond, hst'] at h2
      | none =>
        simp only [Turing.Action.apply_state, hst'] at h2
        split_ifs at h2 <;> simp [mulIsSecond] at h2
    | rewindStart =>
      simp only [MultiTapeCTM.toNTM, mulCTM, List.mem_singleton] at htr
      obtain rfl := MultiTapeMachine.Action.emptyOracleEquiv.symm.injective htr
      exact ⟨fun _ => funext fun _ => rfl, fun _ => by simp [Turing.Action.apply_workTapePos],
        by simp [Turing.Action.apply_output],
        fun h2 => by simp [Turing.Action.apply_state, mulIsSecond] at h2⟩
    | rewindScan =>
      cases hsym : c.inputSymbol with
      | some b =>
        simp only [MultiTapeCTM.toNTM, mulCTM, hsym, List.mem_singleton] at htr
        obtain rfl := MultiTapeMachine.Action.emptyOracleEquiv.symm.injective htr
        exact ⟨fun _ => funext fun _ => rfl, fun _ => by simp [Turing.Action.apply_workTapePos],
          by simp [Turing.Action.apply_output],
          fun h2 => by simp [Turing.Action.apply_state, mulIsSecond] at h2⟩
      | none =>
        simp only [MultiTapeCTM.toNTM, mulCTM, hsym, List.mem_singleton] at htr
        obtain rfl := MultiTapeMachine.Action.emptyOracleEquiv.symm.injective htr
        exact ⟨fun _ => funext fun _ => rfl, fun _ => by simp [Turing.Action.apply_workTapePos],
          by simp [Turing.Action.apply_output], fun _ => ⟨hcs, hsym, rfl, rfl⟩⟩
    | second _ => simp [mulIsSecond, hcs] at hnot

/-- Step characterization for `mulCTM` once in Phase 3 (`second`) or halted. -/
private theorem mulCTM_step_second
    {M₁ : MultiTapeCTM k₁ Bool S₁} {M₂ : MultiTapeCTM k₂ Bool S₂}
    {c c' : Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input}
    (hst : (mulCTM M₁ M₂).toNTM.Step c c') (h2 : mulIsSecond c.state ∨ c.state = none) :
    (mulIsSecond c'.state ∨ c'.state = none) ∧ M₂.toNTM.Step (mulProj2 c) (mulProj2 c') := by
  cases hcs : c.state with
  | none =>
    rw [(MultiTapeNTM.step_of_halt hcs).mp hst]
    exact ⟨Or.inr hcs,
      (MultiTapeNTM.step_of_halt (by simp [mulProj2, mulUnSecond, hcs])).mpr rfl⟩
  | some st =>
    cases st with
    | second q =>
      simp only [MultiTapeNTM.Step, hcs] at hst
      obtain ⟨act, htr, rfl⟩ := hst
      simp only [MultiTapeCTM.toNTM, mulCTM, List.mem_map] at htr
      obtain ⟨a0, ha0_mem, ha0_eq⟩ := htr
      obtain rfl := MultiTapeMachine.Action.emptyOracleEquiv.symm.injective ha0_eq.symm
      refine ⟨by cases (MultiTapeMachine.Action.emptyOracleEquiv a0).state <;>
          simp [Turing.Action.apply_state, mulIsSecond], ?_⟩
      simp only [MultiTapeNTM.Step, mulProj2, mulUnSecond, hcs]
      have ha0_tr : MultiTapeMachine.Action.emptyOracleEquiv.symm
          (MultiTapeMachine.Action.emptyOracleEquiv a0) ∈
          M₂.tr q c.inputSymbol (fun j => c.workTapeSymbols (Fin.natAdd k₁ j)) Empty.elim := by
        simpa only [Equiv.symm_apply_apply] using ha0_mem
      refine ⟨MultiTapeMachine.Action.emptyOracleEquiv a0, ha0_tr, ?_⟩
      apply Cfg.ext
      · simp only [Turing.Action.apply_state]
        cases (MultiTapeMachine.Action.emptyOracleEquiv a0).state <;> rfl
      · rfl
      · funext j z
        simp only [Turing.Action.apply_workTapes, Fin.addCases_right]
      · funext j
        simp only [Turing.Action.apply_workTapePos, Fin.addCases_right]
      · rfl
    | _ => simp [mulIsSecond, hcs] at h2

/-- Any `rewindScan` configuration reached along a `mulCTM` path has `inputPos ≤ input.length`,
so a blank symbol there implies `inputPos = 0` and the next step moves to `1`. -/
private theorem mulCTM_rewindScan_pos_le
    {M₁ : MultiTapeCTM k₁ Bool S₁} {M₂ : MultiTapeCTM k₂ Bool S₂}
    (p : (mulCTM M₁ M₂).toNTM.ComputationPath input) (m : Fin (p.toRunPath.length + 1))
    (h : (p.toRunPath m).state = some .rewindScan) :
    (p.toRunPath m).inputPos.val ≤ input.length := by
  have hmove_left (pos : Fin (input.length + 2)) : (moveInputPos pos (-1)).val ≤ input.length := by
    have hin := pos.isLt
    rw [val_moveInputPos_eq_moveInputPosNat]
    simp only [moveInputPosNat, SignType.coe_neg_one]
    omega
  cases m using Fin.cases with
  | zero =>
    rw [runPath_zero] at h
    cases h
  | succ m =>
    have hst := p.toRunPath.step m
    cases hcs : (p.toRunPath m.castSucc).state with
    | none =>
      rw [(MultiTapeNTM.step_of_halt hcs).mp hst, hcs] at h
      cases h
    | some st =>
      change (mulCTM M₁ M₂).toNTM.Step _ _ at hst
      simp only [MultiTapeNTM.Step, hcs] at hst
      obtain ⟨act, htr, hnext⟩ := hst
      cases st with
      | first q tag =>
        simp only [MultiTapeCTM.toNTM, mulCTM, List.mem_map] at htr
        obtain ⟨a0, -, ha0_eq⟩ := htr
        obtain rfl := MultiTapeMachine.Action.emptyOracleEquiv.symm.injective ha0_eq.symm
        rw [hnext, Turing.Action.apply_state] at h
        cases hst' : (MultiTapeMachine.Action.emptyOracleEquiv a0).state with
        | some _ => simp [hst'] at h
        | none =>
          by_cases h1 : stepOutTag tag (MultiTapeMachine.Action.emptyOracleEquiv a0).output = 1 <;>
            simp [hst', h1] at h
      | rewindStart =>
        simp only [MultiTapeCTM.toNTM, mulCTM, List.mem_singleton] at htr
        obtain rfl := MultiTapeMachine.Action.emptyOracleEquiv.symm.injective htr
        rw [hnext, Turing.Action.apply_inputPos]
        exact hmove_left _
      | rewindScan =>
        cases hsym : (p.toRunPath m.castSucc).inputSymbol with
        | some b =>
          simp only [MultiTapeCTM.toNTM, mulCTM, hsym, List.mem_singleton] at htr
          obtain rfl := MultiTapeMachine.Action.emptyOracleEquiv.symm.injective htr
          rw [hnext, Turing.Action.apply_inputPos]
          exact hmove_left _
        | none =>
          simp only [MultiTapeCTM.toNTM, mulCTM, hsym, List.mem_singleton] at htr
          obtain rfl := MultiTapeMachine.Action.emptyOracleEquiv.symm.injective htr
          rw [hnext, Turing.Action.apply_state] at h
          cases h
      | second q =>
        simp only [MultiTapeCTM.toNTM, mulCTM, List.mem_map] at htr
        obtain ⟨a0, -, ha0_eq⟩ := htr
        obtain rfl := MultiTapeMachine.Action.emptyOracleEquiv.symm.injective ha0_eq.symm
        rw [hnext, Turing.Action.apply_state] at h
        cases hst' : (MultiTapeMachine.Action.emptyOracleEquiv a0).state <;> simp [hst'] at h

/-- Prefix simulation of Phase 1 of `mulCTM` on `M₁`. -/
private theorem mulCTM_prefix_sim
    {M₁ : MultiTapeCTM k₁ Bool S₁} {M₂ : MultiTapeCTM k₂ Bool S₂}
    (p : (mulCTM M₁ M₂).toNTM.ComputationPath input) :
    ∀ t (ht : t < p.toRunPath.length + 1),
      (∀ r (hr : r < t), mulIsFirst (p.toRunPath ⟨r, by omega⟩).state) →
      ∃ q₁ : M₁.toNTM.ComputationPath input, ∃ hqlen : q₁.toRunPath.length = t,
        ∀ r (hr : r < t + 1),
          CfgTapeEq (q₁.toRunPath ⟨r, by omega⟩) (mulProj1 (p.toRunPath ⟨r, by omega⟩)) := by
  intro t
  induction t with
  | zero =>
    intro _ _
    refine ⟨⟨RelSeries.singleton _ (M₁.toNTM.initCfg input), rfl⟩, rfl, fun r hr => ?_⟩
    obtain rfl : r = 0 := by omega
    have h0 : p.toRunPath ⟨0, by omega⟩ = (mulCTM M₁ M₂).toNTM.initCfg input := runPath_zero p
    rw [h0]
    exact ⟨rfl, rfl, rfl, rfl⟩
  | succ t ih =>
    intro ht hall
    obtain ⟨q₁, hqlen, hqeq⟩ := ih (by omega) fun r hr => hall r (by omega)
    have hst := p.toRunPath.step ⟨t, by omega⟩
    rw [Fin.castSucc_mk] at hst
    have hfirst := hall t (Nat.lt_succ_self t)
    cases hcs : (p.toRunPath ⟨t, by omega⟩).state with
    | none => simp [mulIsFirst, hcs] at hfirst
    | some st =>
      cases st with
      | first q tag =>
        -- Transport the Phase-1 step from `p` to the last configuration of `q₁`.
        obtain ⟨act, htr, hstep_eq⟩ := mulCTM_step_first hst hcs
        have hlast : q₁.toRunPath.last = q₁.toRunPath ⟨t, by omega⟩ :=
          congrArg q₁.toRunPath (Fin.ext (by simp [hqlen]))
        have hlast_eq := hqeq t (Nat.lt_succ_self t)
        have hlast_st : q₁.toRunPath.last.state = some q := by
          rw [hlast, hlast_eq.state_eq]
          simp [mulProj1, mulUnFirst, hcs]
        have hlast_sym :
            q₁.toRunPath.last.inputSymbol = (p.toRunPath ⟨t, by omega⟩).inputSymbol := by
          simp only [Cfg.inputSymbol_eq_inputAt, hlast, hlast_eq.inputPos_eq, mulProj1]
        have hlast_ws : q₁.toRunPath.last.workTapeSymbols =
            (mulProj1 (p.toRunPath ⟨t, by omega⟩)).workTapeSymbols := by
          funext i
          simp only [Cfg.workTapeSymbols, hlast, hlast_eq.workTapes_eq, hlast_eq.workTapePos_eq]
        have hstep1 : M₁.toNTM.Step q₁.toRunPath.last (act.apply q₁.toRunPath.last) := by
          simp only [MultiTapeNTM.Step, hlast_st]
          refine ⟨act, ?_, rfl⟩
          rw [hlast_sym, hlast_ws]
          exact htr
        -- Extend `q₁` by one step and verify agreement on all indices `r ≤ t + 1`.
        refine ⟨⟨q₁.toRunPath.snoc _ hstep1, by simpa using q₁.head_eq⟩,
          by simp [hqlen], fun r hr => ?_⟩
        by_cases hrt : r < t + 1
        · have hr_lt : r < (q₁.toRunPath.snoc _ hstep1).length + 1 := by
            simp only [RelSeries.snoc_length, hqlen]
            omega
          have heq : (q₁.toRunPath.snoc _ hstep1) ⟨r, hr_lt⟩ = q₁.toRunPath ⟨r, by omega⟩ := by
            rw [← RelSeries.snoc_cast_castSucc q₁.toRunPath _ hstep1 ⟨r, by omega⟩]
            rfl
          rw [heq]
          exact hqeq r hrt
        · obtain rfl : r = t + 1 := by omega
          have heq : (q₁.toRunPath.snoc _ hstep1) ⟨t + 1, by simp [hqlen]⟩ =
              act.apply q₁.toRunPath.last :=
            (congrArg (q₁.toRunPath.snoc _ hstep1) (Fin.ext (by simp [hqlen]))).trans
              (RelSeries.last_snoc _ _ _)
          have hsucc : (⟨t + 1, by omega⟩ : Fin (p.toRunPath.length + 1)) =
              (⟨t, by omega⟩ : Fin p.toRunPath.length).succ := rfl
          rw [heq, hsucc]
          refine ⟨hstep_eq.state_eq.symm, ?_, ?_, ?_⟩
          · rw [hstep_eq.inputPos_eq, Turing.Action.apply_inputPos, Turing.Action.apply_inputPos,
              hlast, hlast_eq.inputPos_eq]
          · rw [hstep_eq.workTapes_eq]
            exact funext fun i => funext fun z => by
              simp only [Turing.Action.apply_workTapes, hlast, hlast_eq.workTapes_eq,
                hlast_eq.workTapePos_eq]
          · rw [hstep_eq.workTapePos_eq]
            exact funext fun i => by
              simp only [Turing.Action.apply_workTapePos, hlast, hlast_eq.workTapePos_eq]
      | _ => simp [mulIsFirst, hcs] at hfirst

/-- Lower `k₁` tapes of `mulCTM M₁ M₂` visit at most `s₁` cells. -/
private theorem mulCTM_lower_space_le
    {M₁ : MultiTapeCTM k₁ Bool S₁} {M₂ : MultiTapeCTM k₂ Bool S₂} {s₁ : ℕ}
    (h₁ : M₁.toNTM.RunsInSpace input s₁) (p : (mulCTM M₁ M₂).toNTM.ComputationPath input) :
    ∑ i : Fin k₁,
      (MultiTapeNTM.RunPath.visitedByTapeHead p.toRunPath (Fin.castAdd k₂ i)).card ≤ s₁ := by
  classical
  let S_exit := Finset.univ.filter fun r : Fin (p.toRunPath.length + 1) =>
    ¬ mulIsFirst (p.toRunPath r).state
  let r₀ : Fin (p.toRunPath.length + 1) :=
    if hne : S_exit.Nonempty then S_exit.min' hne else ⟨p.toRunPath.length, Nat.lt_succ_self _⟩
  -- Before `r₀`, `p` stays in Phase 1; from `r₀` onward, lower tapes are frozen.
  have hbefore : ∀ r (hr : r < r₀.val), mulIsFirst (p.toRunPath ⟨r, by omega⟩).state := by
    intro r hr
    by_contra hnot
    have hmem : (⟨r, by omega⟩ : Fin (p.toRunPath.length + 1)) ∈ S_exit :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hnot⟩
    have hne : S_exit.Nonempty := ⟨_, hmem⟩
    have hr₀_eq : r₀ = S_exit.min' hne := dite_eq_left hne
    have hle := Finset.min'_le S_exit _ hmem
    rw [← hr₀_eq] at hle
    exact Nat.not_lt_of_ge hle hr
  have hafter : ∀ m (hm : m < p.toRunPath.length + 1), r₀.val ≤ m →
      ∀ i : Fin k₁, (p.toRunPath ⟨m, hm⟩).workTapePos (Fin.castAdd k₂ i) =
        (p.toRunPath r₀).workTapePos (Fin.castAdd k₂ i) := by
    intro m hm hge
    by_cases hne : S_exit.Nonempty
    · have hr₀_not : ¬ mulIsFirst (p.toRunPath r₀).state := by
        simpa only [r₀, dite_eq_left hne] using (Finset.mem_filter.1 (Finset.min'_mem S_exit hne)).2
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
      clear hge
      suffices h : ¬ mulIsFirst (p.toRunPath ⟨r₀.val + d, hm⟩).state ∧
          ∀ i : Fin k₁, (p.toRunPath ⟨r₀.val + d, hm⟩).workTapePos (Fin.castAdd k₂ i) =
            (p.toRunPath r₀).workTapePos (Fin.castAdd k₂ i) from h.2
      induction d with
      | zero => exact ⟨by simpa only [add_zero, Fin.eta] using hr₀_not, fun _ => by simp⟩
      | succ d ih =>
        obtain ⟨hnot, hpos⟩ := ih (by omega)
        have hstep := mulCTM_step_not_first (p.toRunPath.step ⟨r₀.val + d, by omega⟩) hnot
        exact ⟨hstep.1, fun i => (hstep.2 i).trans (hpos i)⟩
    · have hr₀_val : r₀.val = p.toRunPath.length := by simp [r₀, hne]
      have hm_eq : m = p.toRunPath.length :=
        le_antisymm (Nat.lt_succ_iff.mp hm) (hr₀_val ▸ hge)
      have hmeq : (⟨m, hm⟩ : Fin (p.toRunPath.length + 1)) = r₀ :=
        Fin.ext (hm_eq.trans hr₀_val.symm)
      rw [hmeq]
      exact fun _ => rfl
  -- Simulate the Phase-1 prefix on `M₁` and bound the visited cells by `q₁.space ≤ s₁`.
  obtain ⟨q₁, hqlen, hqeq⟩ := mulCTM_prefix_sim p r₀.val r₀.isLt hbefore
  refine (Finset.sum_le_sum fun i _ => Finset.card_le_card fun z hz => ?_).trans (h₁ q₁)
  simp only [MultiTapeNTM.RunPath.visitedByTapeHead, Finset.mem_image, Finset.mem_univ,
    true_and] at hz ⊢
  obtain ⟨idx, rfl⟩ := hz
  by_cases hlt : idx.val < r₀.val + 1
  · exact ⟨⟨idx.val, by omega⟩, congrFun (hqeq idx.val hlt).workTapePos_eq i⟩
  · exact ⟨⟨r₀.val, by omega⟩,
      (congrFun (hqeq r₀.val (Nat.lt_succ_self _)).workTapePos_eq i).trans
        (hafter idx.val idx.isLt (by omega) i).symm⟩

/-- Before the first `second` state `r₀`, upper tapes are blank at `0`, output is empty, and `r₀`
projects to `M₂.toNTM.initCfg input`. -/
private theorem mulCTM_before_second_init
    {M₁ : MultiTapeCTM k₁ Bool S₁} {M₂ : MultiTapeCTM k₂ Bool S₂}
    (p : (mulCTM M₁ M₂).toNTM.ComputationPath input) (r₀ : Fin (p.toRunPath.length + 1))
    (hr₀_sec : mulIsSecond (p.toRunPath r₀).state)
    (hr₀_min : ∀ r : Fin (p.toRunPath.length + 1), mulIsSecond (p.toRunPath r).state → r₀ ≤ r) :
    (∀ m (hm : m < r₀.val + 1) (j : Fin k₂),
      (p.toRunPath ⟨m, by omega⟩).workTapes (Fin.natAdd k₁ j) = (fun _ => none) ∧
      (p.toRunPath ⟨m, by omega⟩).workTapePos (Fin.natAdd k₁ j) = 0) ∧
    mulProj2 (p.toRunPath r₀) = M₂.toNTM.initCfg input := by
  have hr₀_pos : 0 < r₀.val := by
    by_contra hz
    have hr₀_eq : r₀ = 0 := Fin.ext (by
      simp only [Fin.val_zero]
      omega)
    have h0 : p.toRunPath r₀ = (mulCTM M₁ M₂).toNTM.initCfg input := by
      rw [hr₀_eq]
      exact runPath_zero p
    rw [h0] at hr₀_sec
    simp [mulIsSecond, MultiTapeNTM.initCfg, MultiTapeCTM.toNTM, Cfg.init, mulCTM] at hr₀_sec
  -- Induct up to `r₀` to establish blank upper tapes and empty output.
  have hbefore : ∀ m (hm : m < r₀.val + 1), MulBeforeSecond p r₀ m hm := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h0 : p.toRunPath ⟨0, by omega⟩ = (mulCTM M₁ M₂).toNTM.initCfg input := runPath_zero p
      refine ⟨fun _ => ?_, ?_, fun _ => ?_, fun _ => ?_⟩ <;> rw [h0]
      · simp [mulIsSecond, MultiTapeNTM.initCfg, MultiTapeCTM.toNTM, Cfg.init, mulCTM]
      · rfl
      · rfl
      · rfl
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      have hstep := mulCTM_step_not_second (p.toRunPath.step ⟨m, by omega⟩)
        (hprev.not_second (by omega))
      exact ⟨fun hlt h2 => Nat.not_lt_of_ge (hr₀_min ⟨m + 1, by omega⟩ h2) hlt,
        hstep.output_eq.trans hprev.output_eq,
        fun j => (hstep.upperTapes_eq j).trans (hprev.upperTapes_blank j),
        fun j => (hstep.upperPos_eq j).trans (hprev.upperPos_zero j)⟩
  refine ⟨fun m hm j => ⟨(hbefore m hm).upperTapes_blank j, (hbefore m hm).upperPos_zero j⟩, ?_⟩
  -- Analyze the transition from `r₀ - 1` (`rewindScan` at sentinel `0`) into `r₀`.
  have hst := p.toRunPath.step ⟨r₀.val - 1, by omega⟩
  have hsucc : (⟨r₀.val - 1, by omega⟩ : Fin p.toRunPath.length).succ = r₀ :=
    Fin.ext (by
      simp only [Fin.val_succ]
      omega)
  rw [Fin.castSucc_mk, hsucc] at hst
  have hstep_r₀ := mulCTM_step_not_second hst
    ((hbefore (r₀.val - 1) (by omega)).not_second (by omega))
  have henter := hstep_r₀.enterSecond hr₀_sec
  have hle_n := mulCTM_rewindScan_pos_le p ⟨r₀.val - 1, by omega⟩ henter.source_state_eq
  have hzero : (p.toRunPath ⟨r₀.val - 1, by omega⟩).inputPos.val = 0 := by
    have hsym_none := henter.inputSymbol_eq
    rw [Cfg.inputSymbol_eq_inputAt] at hsym_none
    by_contra hne0
    simp only [inputAt, hne0, ↓reduceIte] at hsym_none
    rw [List.getElem?_eq_getElem (by omega)] at hsym_none
    cases hsym_none
  have hin1 : (p.toRunPath r₀).inputPos.val = 1 := by
    rw [henter.inputPos_eq, val_moveInputPos_eq_moveInputPosNat, hzero]
    simp only [moveInputPosNat, SignType.coe_one]
    omega
  have hbr₀ := hbefore r₀.val (Nat.lt_succ_self _)
  apply Cfg.ext
  · simp [mulProj2, mulUnSecond, henter.target_state_eq, MultiTapeNTM.initCfg,
      MultiTapeCTM.toNTM, Cfg.init]
  · exact Fin.ext hin1
  · exact funext fun j => hbr₀.upperTapes_blank j
  · exact funext fun j => hbr₀.upperPos_zero j
  · change (p.toRunPath r₀).output = []
    simpa only [Fin.eta] using hbr₀.output_eq

/-- Upper `k₂` tapes of `mulCTM M₁ M₂` visit at most `s₂` cells. -/
private theorem mulCTM_upper_space_le
    {M₁ : MultiTapeCTM k₁ Bool S₁} {M₂ : MultiTapeCTM k₂ Bool S₂} {s₂ : ℕ}
    (h₂ : M₂.toNTM.RunsInSpace input s₂) (p : (mulCTM M₁ M₂).toNTM.ComputationPath input) :
    ∑ j : Fin k₂,
      (MultiTapeNTM.RunPath.visitedByTapeHead p.toRunPath (Fin.natAdd k₁ j)).card ≤ s₂ := by
  classical
  by_cases hex2 : ∃ r : Fin (p.toRunPath.length + 1), mulIsSecond (p.toRunPath r).state
  · -- Case 1: Phase 3 is entered at a minimal index `r₀`; project the suffix onto `M₂`.
    let S_enter := Finset.univ.filter fun r : Fin (p.toRunPath.length + 1) =>
      mulIsSecond (p.toRunPath r).state
    have hne : S_enter.Nonempty :=
      let ⟨r, hr⟩ := hex2
      ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩⟩
    let r₀ := S_enter.min' hne
    have hr₀_sec : mulIsSecond (p.toRunPath r₀).state :=
      (Finset.mem_filter.1 (Finset.min'_mem S_enter hne)).2
    obtain ⟨hblank, hr₀_init⟩ := mulCTM_before_second_init p r₀ hr₀_sec fun r hr =>
      Finset.min'_le S_enter r (Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩)
    have hstay2 : ∀ m (hm : r₀.val + m < p.toRunPath.length + 1),
        mulIsSecond (p.toRunPath ⟨r₀.val + m, hm⟩).state ∨
        (p.toRunPath ⟨r₀.val + m, hm⟩).state = none := by
      intro m
      induction m with
      | zero =>
        intro _
        exact Or.inl hr₀_sec
      | succ m ih =>
        intro hm
        exact (mulCTM_step_second (p.toRunPath.step ⟨r₀.val + m, by omega⟩) (ih (by omega))).1
    let q₂ : M₂.toNTM.ComputationPath input :=
      ⟨⟨p.toRunPath.length - r₀.val, fun j => mulProj2 (p.toRunPath ⟨r₀.val + j.val, by omega⟩),
          fun j => (mulCTM_step_second (p.toRunPath.step ⟨r₀.val + j.val, by omega⟩)
            (hstay2 j.val (by omega))).2⟩,
        by
          change mulProj2 (p.toRunPath ⟨r₀.val + 0, by omega⟩) = _
          simpa only [add_zero] using hr₀_init⟩
    refine (Finset.sum_le_sum fun j _ => Finset.card_le_card fun z hz => ?_).trans (h₂ q₂)
    simp only [MultiTapeNTM.RunPath.visitedByTapeHead, Finset.mem_image, Finset.mem_univ,
      true_and] at hz ⊢
    obtain ⟨idx, rfl⟩ := hz
    have hidx_lt : idx.val < p.toRunPath.length + 1 := idx.isLt
    have hr₀_lt : r₀.val < p.toRunPath.length + 1 := r₀.isLt
    by_cases hlt : idx.val < r₀.val
    · refine ⟨⟨0, by omega⟩, ?_⟩
      change (mulProj2 (p.toRunPath ⟨r₀.val + 0, by omega⟩)).workTapePos j = _
      have hr₀_eq : (⟨r₀.val + 0, by omega⟩ : Fin (p.toRunPath.length + 1)) = r₀ :=
        Fin.ext (add_zero _)
      rw [hr₀_eq, hr₀_init]
      exact (hblank idx.val (by omega) j).2.symm
    · have hsub_lt : idx.val - r₀.val < q₂.toRunPath.length + 1 := by
        change idx.val - r₀.val < p.toRunPath.length - r₀.val + 1
        omega
      refine ⟨⟨idx.val - r₀.val, hsub_lt⟩, ?_⟩
      have hidx_eq : (⟨r₀.val + (idx.val - r₀.val), by omega⟩ : Fin (p.toRunPath.length + 1)) =
          idx :=
        Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hlt))
      change (p.toRunPath ⟨r₀.val + (idx.val - r₀.val), by omega⟩).workTapePos (Fin.natAdd k₁ j) = _
      rw [hidx_eq]
  · -- Case 2: Phase 3 is never entered, so all upper tape heads stay at `0`.
    push Not at hex2
    have hpos0 : ∀ (m : Fin (p.toRunPath.length + 1)) (j : Fin k₂),
        (p.toRunPath m).workTapePos (Fin.natAdd k₁ j) = 0 := by
      intro m j
      induction m using Fin.induction with
      | zero =>
        rw [runPath_zero]
        rfl
      | succ m ih =>
        exact ((mulCTM_step_not_second (p.toRunPath.step m) (hex2 m.castSucc)).upperPos_eq j).trans
          ih
    calc ∑ j : Fin k₂,
            (MultiTapeNTM.RunPath.visitedByTapeHead p.toRunPath (Fin.natAdd k₁ j)).card
        ≤ ∑ _ : Fin k₂, 1 := Finset.sum_le_sum fun j _ =>
          visitedByTapeHead_card_le_one_of_eq_zero p.toRunPath (Fin.natAdd k₁ j)
            (fun m => hpos0 m j)
      _ = k₂ := by simp
      _ ≤ s₂ := h₂.numTapes_le

/-- `RunsInSpace` for `mulCTM M₁ M₂`: lower `k₁` tapes visit at most `s₁` cells (only active in
Phase 1) and upper `k₂` tapes visit at most `s₂` cells (only active in Phase 3 after rewind). -/
private theorem runsInSpace_mulCTM
    (M₁ : MultiTapeCTM k₁ Bool S₁) (M₂ : MultiTapeCTM k₂ Bool S₂) {s₁ s₂ : ℕ}
    (h₁ : M₁.toNTM.RunsInSpace input s₁) (h₂ : M₂.toNTM.RunsInSpace input s₂) :
    (mulCTM M₁ M₂).toNTM.RunsInSpace input (s₁ + s₂) := fun p => by
  change ∑ i : Fin (k₁ + k₂),
    (MultiTapeNTM.RunPath.visitedByTapeHead p.toRunPath i).card ≤ s₁ + s₂
  rw [Fin.sum_univ_add]
  exact Nat.add_le_add (mulCTM_lower_space_le h₁ p) (mulCTM_upper_space_le h₂ p)

end MulSpace

/-! ### Multiplicative closure and `SharpL.subsemiring` -/

/-- **`SharpL` is closed under multiplication**: monitor `M₁`'s `[true]` output in `Fin 3`, rewind
the input head in `0` extra work space, and run `M₂` on fresh blank work tapes. -/
theorem SharpL.mul_mem {enc : α ↪ List Bool} {f₁ f₂ : α → ℕ}
    (hf₁ : f₁ ∈ SharpL enc) (hf₂ : f₂ ∈ SharpL enc) : (f₁ * f₂) ∈ SharpL enc := by
  obtain ⟨k₁, S₁, hfin₁, M₁, c₁, hM₁⟩ := hf₁
  obtain ⟨k₂, S₂, hfin₂, M₂, c₂, hM₂⟩ := hf₂
  refine ⟨k₁ + k₂, MulState S₁ S₂, inferInstance, mulCTM M₁ M₂, c₁ + c₂, fun a => ?_⟩
  obtain ⟨hs₁, t₁, hhalt₁, hf₁a⟩ := hM₁ a
  obtain ⟨hs₂, t₂, hhalt₂, hf₂a⟩ := hM₂ a
  have hsp : (mulCTM M₁ M₂).toNTM.RunsInSpace (enc a)
      ((c₁ + c₂) * (Nat.log2 (enc a).length + 1)) := by
    have h := runsInSpace_mulCTM M₁ M₂ hs₁ hs₂
    exact h.mono (by rw [Nat.add_mul])
  have hp1 := mulCTM_phase1 M₁ M₂ hhalt₂ hhalt₁
  have hinit : Cfg.init (k := k₁ + k₂) (mulCTM M₁ M₂).initial (enc a) =
      mulPhase1Cfg (Cfg.init M₁.initial (enc a)) := by
    apply Cfg.ext <;> try rfl
    · funext i z
      induction i using Fin.addCases <;> simp [mulPhase1Cfg, mulCfg, Cfg.init]
    · funext i
      induction i using Fin.addCases <;> simp [mulPhase1Cfg, mulCfg, Cfg.init]
  refine ⟨hsp, t₁ + ((enc a).length + 2 + t₂), hinit ▸ hp1.1, ?_⟩
  change f₁ a * f₂ a = _
  rw [hinit, hp1.2, ← hf₁a, ← hf₂a]

/-- `#L` as a subsemiring of the functions to `ℕ`. -/
@[expose] def SharpL.subsemiring (enc : α ↪ List Bool) : Subsemiring (α → ℕ) where
  carrier := SharpL enc
  mul_mem' := SharpL.mul_mem
  one_mem' := SharpL.one_mem
  add_mem' := SharpL.add_mem
  zero_mem' := SharpL.zero_mem

@[simp]
theorem SharpL.coe_subsemiring {enc : α ↪ List Bool} :
    (SharpL.subsemiring enc : Set (α → ℕ)) = SharpL enc :=
  rfl

@[simp]
theorem SharpL.mem_subsemiring {enc : α ↪ List Bool} {f : α → ℕ} :
    f ∈ SharpL.subsemiring enc ↔ f ∈ SharpL enc :=
  Iff.rfl

end Cslib.Complexity
