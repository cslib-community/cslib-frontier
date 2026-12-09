/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.GapL
import CslibFrontier.Computability.Circuit.Boolean.UniformNC.IntegerMatrixPowering
import CslibFrontier.Computability.Circuit.Boolean.UniformNC.MatrixSquaring
import CslibFrontier.Computability.Circuit.Boolean.UniformNC.NondeterministicLogSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.RadixRounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Routines
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.HaltingTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Execution
import Mathlib.Data.Nat.Size

/-!
# Borodin–Cook–Pippenger simulation `PL ⊆ L`-uniform `NC²`

Proves the unconditional parallel complexity upper bound **`PL ⊆ L`-uniform `NC²`** and its
Borodin–Cook–Pippenger deterministic space corollary **`PL ⊆ DSPACE((log₂ n)²)`** on native
fair-coin logarithmic-space Turing machines (`Cslib.Complexity.PL`, characterized via
`Cslib.Complexity.GapL` / `SharpL` in
`CslibFrontier.Computability.Complexity.Classes.LogSpace.GapL`)
and fan-in-2 De Morgan circuits (`Cslib.Circuits.Boolean.LogspaceUniformNC 2`)
[BorodinCookPippenger1983, Section 5], [AllenderOgihara1996, Proposition 3],
[Vollmer1999, Chapter 4].

## Proof overview

Given `A ∈ PL encBits`, `Cslib.Complexity.mem_PL_iff_exists_SharpL` (Allender–Ogihara) provides
`f₁, f₂ ∈ #L` with `w ∈ A ↔ f₂ w < f₁ w`. Setting `f₂' := f₂ + 1 ∈ #L` gives
`w ∈ A ↔ f₂' w ≤ f₁ w`.

1. **Logspace binarization (`binarizeCTM`)**: Any counting machine `M` with branching bound `≤ 2^b`
   is compiled into a nonblocking `MultiTapeCTM` over `State × Fin (b + 1) × Fin (2^b)` that
   expands each step into `b` binary-branching steps (`2` transitions per step) followed by `1`
   deterministic execution step (padding leaves halt rejecting). This preserves `RunsInSpace`
   verbatim and `acceptCount` exactly, and `exists_runsInTime_polynomial_of_runsInSpace_log`
   supplies a uniform polynomial clock `polyClock d n`.
2. **Accepting-only compact transition matrix (`accAdj`)**: Over the compact configuration box of
   size `V = vertexBound (radix D n) = poly(n)`, halting vertices receive self-loop weight `1`
   when `bad = true` (accepting) and `0` when rejecting, while branching vertices sum the two
   deterministic edge indicators (`step0TM`, `step1TM`). Every row has sum `accRowSum ≤ 2`
   computable locally in linear workspace, and for `t ≥ T`, `∑ v, (accMat ^ (t + 1)) start v`
   equals `M'.acceptCount t (init w)` exactly.
3. **Complement-sink reduction to `IntMatPow.matPowCircuit`**: Combining the `V₁`-vertex matrix
   for `f₁` and the `V₂`-vertex matrix for `f₂'` into a single `(1 + V₁ + V₂ + 1)`-vertex matrix
   with root `0` branching `(1, 1)` to `(1 + start₁, 1 + V₁ + start₂)` and every `V₂`-row
   completed to exact row sum `2` into an absorbing weight-`2` sink `sink₂ = 1 + V₁ + V₂`, the
   filtered row sum at horizon `T + 2` satisfies
   `filteredSum + f₂'(w) = f₁(w) + 2 ^ (T + 1)`.
   Hence `IntMatPow.matPowCircuit` decides `2 ^ (T + 1) ≤ filteredSum ↔ f₂'(w) ≤ f₁(w) ↔ w ∈ A`
   in `L`-uniform `NC²`.

## Main results

* `Cslib.Circuits.Boolean.PL_subset_LUniformNC_two`: **`PL ⊆ L`-uniform `NC²`**.
* `Cslib.Circuits.Boolean.PL_subset_DSPACE_log2_sq`: **`PL ⊆ DSPACE((log₂ n)²)`** (via Borodin's
  simulation).

## References

* [A. Borodin, S. Cook, N. Pippenger, *Parallel Computation for Well-Endowed Rings and
  Space-Bounded Probabilistic Machines*, Inf. Control 58(1–3):113–136,
  1983][BorodinCookPippenger1983]
* [E. Allender, M. Ogihara, *Relationships among PL, #L, and the determinant*, RAIRO Theoretical
  Informatics and Applications 30(1):1–21, 1996][AllenderOgihara1996]
* [H. Vollmer, *Introduction to Circuit Complexity*, Chapter 4][Vollmer1999]
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.Circuits Cslib.Circuits.Boolean.IntMatPow Cslib.Circuits.Boolean.MatrixSquaring
  Cslib.Complexity Cslib.Complexity.CircuitValue
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace
  _root_.Turing.MultiTapeNTM.ConfigurationGraph
open scoped Matrix

/-! ### 1. Logspace binarization of a `MultiTapeCTM` -/

section Binarize

/-- Control state for binarizing a counting machine with branching factor at most `2 ^ b`:
phase `j < b` performs `b` binary choices to select `idx ∈ Fin (2 ^ b)`, and phase `j = b`
executes transition `idx` (or halts rejecting if `idx` is out of bounds). -/
private abbrev BinarizeState (State : Type) (b : ℕ) : Type :=
  State × Fin (b + 1) × Fin (2 ^ b)

/-- Deterministic branch-`0` / execution transition function of the binarized counting machine. -/
private def step0Action {k : ℕ} {State : Type} (M : MultiTapeCTM k Bool State) (b : ℕ)
    (st : BinarizeState State b) (sym : Option Bool) (work : Fin k → Option Bool) :
    Turing.Action k Bool (BinarizeState State b) :=
  let q := st.1
  let j := st.2.1
  let idx := st.2.2
  if h : j.val < b then
    { inputTape := 0
      workTapes := fun _ => (none, 0)
      output := none
      state := some (q, ⟨j.val + 1, by omega⟩,
        ⟨(2 * idx.val) % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩) }
  else
    match (M.tr q sym work Empty.elim)[idx.val]? with
    | some a0 =>
      let act := MultiTapeMachine.Action.emptyOracleEquiv a0
      { inputTape := act.inputTape
        workTapes := act.workTapes
        output := act.output
        state := act.state.map fun q' =>
          (q', ⟨0, Nat.succ_pos b⟩, ⟨0, Nat.two_pow_pos b⟩) }
    | none =>
      { inputTape := 0
        workTapes := fun _ => (none, 0)
        output := some false
        state := none }

/-- Deterministic branch-`1` transition function (used when `j < b`). -/
private def step1Action {k : ℕ} {State : Type} (M : MultiTapeCTM k Bool State) (b : ℕ)
    (st : BinarizeState State b) (sym : Option Bool) (work : Fin k → Option Bool) :
    Turing.Action k Bool (BinarizeState State b) :=
  let q := st.1
  let j := st.2.1
  let idx := st.2.2
  if h : j.val < b then
    { inputTape := 0
      workTapes := fun _ => (none, 0)
      output := none
      state := some (q, ⟨j.val + 1, by omega⟩,
        ⟨(2 * idx.val + 1) % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩) }
  else
    step0Action M b st sym work

/-- Deterministic branch-`0` / execution `MultiTapeTM`. -/
private def step0TM {k : ℕ} {State : Type} (M : MultiTapeCTM k Bool State) (b : ℕ) :
    MultiTapeTM k Bool (BinarizeState State b) :=
  MultiTapeTM.ofTr (M.initial, ⟨0, Nat.succ_pos b⟩, ⟨0, Nat.two_pow_pos b⟩) (step0Action M b)

/-- Deterministic branch-`1` `MultiTapeTM`. -/
private def step1TM {k : ℕ} {State : Type} (M : MultiTapeCTM k Bool State) (b : ℕ) :
    MultiTapeTM k Bool (BinarizeState State b) :=
  MultiTapeTM.ofTr (M.initial, ⟨0, Nat.succ_pos b⟩, ⟨0, Nat.two_pow_pos b⟩) (step1Action M b)

/-- Binarized `MultiTapeCTM`: degree `2` in phases `j < b` and degree `1` in phase `j = b`. -/
private def binarizeCTM {k : ℕ} {State : Type} (M : MultiTapeCTM k Bool State) (b : ℕ) :
    MultiTapeCTM k Bool (BinarizeState State b) where
  initial := (M.initial, ⟨0, Nat.succ_pos b⟩, ⟨0, Nat.two_pow_pos b⟩)
  tr st sym work _ :=
    if st.2.1.val < b then
      [MultiTapeMachine.Action.emptyOracleEquiv.symm (step0Action M b st sym work),
       MultiTapeMachine.Action.emptyOracleEquiv.symm (step1Action M b st sym work)]
    else
      [MultiTapeMachine.Action.emptyOracleEquiv.symm (step0Action M b st sym work)]

private theorem binarizeCTM_nonblocking {k : ℕ} {State : Type}
    (M : MultiTapeCTM k Bool State) (b : ℕ) : (binarizeCTM M b).Nonblocking := by
  intro st sym work
  dsimp only [binarizeCTM]
  split_ifs <;> simp

private theorem binarizeCTM_actions_branch {k : ℕ} {State : Type}
    (M : MultiTapeCTM k Bool State) (b : ℕ) {input : List Bool}
    {cfg : Cfg k Bool (BinarizeState State b) input}
    {q : State} {j : Fin (b + 1)} {idx : Fin (2 ^ b)}
    (hs : cfg.state = some (q, j, idx)) (hj : j.val < b) :
    (binarizeCTM M b).actions cfg =
      [step0Action M b (q, j, idx) cfg.inputSymbol cfg.workTapeSymbols,
       step1Action M b (q, j, idx) cfg.inputSymbol cfg.workTapeSymbols] := by
  simp only [MultiTapeCTM.actions, hs, binarizeCTM, hj, ↓reduceIte, List.map_cons, List.map_nil,
    Equiv.apply_symm_apply]

private theorem binarizeCTM_actions_exec {k : ℕ} {State : Type}
    (M : MultiTapeCTM k Bool State) (b : ℕ) {input : List Bool}
    {cfg : Cfg k Bool (BinarizeState State b) input}
    {q : State} {j : Fin (b + 1)} {idx : Fin (2 ^ b)}
    (hs : cfg.state = some (q, j, idx)) (hj : ¬ j.val < b) :
    (binarizeCTM M b).actions cfg =
      [step0Action M b (q, j, idx) cfg.inputSymbol cfg.workTapeSymbols] := by
  simp only [MultiTapeCTM.actions, hs, binarizeCTM, hj, ↓reduceIte, List.map_cons, List.map_nil,
    Equiv.apply_symm_apply]

private def binarizeCfg {k : ℕ} {State : Type} (b : ℕ) {input : List Bool}
    (c : Cfg k Bool State input) : Cfg k Bool (BinarizeState State b) input where
  state := c.state.map fun q => (q, ⟨0, Nat.succ_pos b⟩, ⟨0, Nat.two_pow_pos b⟩)
  inputPos := c.inputPos
  workTapes := c.workTapes
  workTapePos := c.workTapePos
  output := c.output

private theorem append_false_ne_true (w : List Bool) : w ++ [false] ≠ [true] := by
  cases w with
  | nil => decide
  | cons a rest =>
    cases rest <;> simp

private theorem haltsWithin_and_acceptCount_binarizeCTM {k : ℕ} {State : Type}
    (M : MultiTapeCTM k Bool State) (b : ℕ)
    (hbound : ∀ q sym work, (M.tr q sym work Empty.elim).length ≤ 2 ^ b)
    {input : List Bool} {t : ℕ} {c : Cfg k Bool State input} (h : M.HaltsWithin t c) :
    (binarizeCTM M b).HaltsWithin ((b + 1) * t) (binarizeCfg b c) ∧
      (binarizeCTM M b).acceptCount ((b + 1) * t) (binarizeCfg b c) = M.acceptCount t c := by
  induction h with
  | @halt fuel c hh =>
    have hst : (binarizeCfg b c).state = none := by simp only [binarizeCfg, hh, Option.map_none]
    refine ⟨MultiTapeCTM.HaltsWithin.halt hst, ?_⟩
    rw [MultiTapeCTM.acceptCount, MultiTapeCTM.acceptCount, ← MultiTapeCTM.countP_runList,
      ← MultiTapeCTM.countP_runList, MultiTapeCTM.runList_halted _ hst,
      MultiTapeCTM.runList_halted _ hh]
    simp [binarizeCfg, hh]
  | @step fuel c hne hnext ih =>
    cases hs : c.state with
    | none => exact absurd (M.actions_of_halted hs) hne
    | some q =>
      let mkCfg (j : Fin (b + 1)) (idx : Fin (2 ^ b)) :
          Cfg k Bool (BinarizeState State b) input :=
        { state := some (q, j, idx)
          inputPos := c.inputPos
          workTapes := c.workTapes
          workTapePos := c.workTapePos
          output := c.output }
      have htree : ∀ (d : ℕ) (hd : d ≤ b) (idx : ℕ) (hidx : idx < 2 ^ (b - d)),
          let j : Fin (b + 1) := ⟨b - d, by omega⟩
          let idxF : Fin (2 ^ b) :=
            ⟨idx, lt_of_lt_of_le hidx (Nat.pow_le_pow_right two_pos (by omega))⟩
          (binarizeCTM M b).HaltsWithin (d + 1 + (b + 1) * fuel) (mkCfg j idxF) ∧
            (binarizeCTM M b).acceptCount (d + 1 + (b + 1) * fuel) (mkCfg j idxF) =
              ∑ r ∈ Finset.range (2 ^ d),
                if hr : idx * 2 ^ d + r < (M.actions c).length then
                  M.acceptCount fuel (((M.actions c)[idx * 2 ^ d + r]'hr).apply c)
                else 0 := by
        intro d
        induction d with
        | zero =>
          intro _ idx hidx
          dsimp only
          have hidx_lt : idx < 2 ^ b := by simpa only [Nat.sub_zero] using hidx
          let j : Fin (b + 1) := ⟨b - 0, by omega⟩
          let idxF : Fin (2 ^ b) :=
            ⟨idx, lt_of_lt_of_le hidx (Nat.pow_le_pow_right two_pos (by omega))⟩
          have hsym_in : (mkCfg j idxF).inputSymbol = c.inputSymbol := by
            rw [Cfg.inputSymbol_eq_inputAt, Cfg.inputSymbol_eq_inputAt]
          have hsym_wk : (mkCfg j idxF).workTapeSymbols = c.workTapeSymbols := rfl
          have hact : (binarizeCTM M b).actions (mkCfg j idxF) =
              [step0Action M b (q, j, idxF) c.inputSymbol c.workTapeSymbols] := by
            rw [binarizeCTM_actions_exec M b rfl (by simp only [j]; omega), hsym_in, hsym_wk]
          have htr_len : (M.tr q c.inputSymbol c.workTapeSymbols Empty.elim).length =
              (M.actions c).length := by
            simp only [MultiTapeCTM.actions, hs, List.length_map]
          have htime : 0 + 1 + (b + 1) * fuel = (b + 1) * fuel + 1 := by omega
          rw [htime]
          change (binarizeCTM M b).HaltsWithin ((b + 1) * fuel + 1) (mkCfg j idxF) ∧
            (binarizeCTM M b).acceptCount ((b + 1) * fuel + 1) (mkCfg j idxF) = _
          by_cases hlt : idx < (M.actions c).length
          · have hlt' : idx < (M.tr q c.inputSymbol c.workTapeSymbols Empty.elim).length := by
              omega
            let a0 := (M.tr q c.inputSymbol c.workTapeSymbols Empty.elim)[idx]'hlt'
            have hget_tr : (M.tr q c.inputSymbol c.workTapeSymbols Empty.elim)[idx]? = some a0 :=
              List.getElem?_eq_getElem hlt'
            have hact_c : (M.actions c)[idx]'hlt =
                MultiTapeMachine.Action.emptyOracleEquiv a0 := by
              simp only [MultiTapeCTM.actions, hs, List.getElem_map, a0]
            have hstep_eq :
                (step0Action M b (q, j, idxF) c.inputSymbol c.workTapeSymbols).apply
                  (mkCfg j idxF) = binarizeCfg b (((M.actions c)[idx]'hlt).apply c) := by
              dsimp only [step0Action, j, idxF]
              rw [dite_eq_right (by omega), hget_tr, hact_c]
              apply Cfg.ext <;> rfl
            constructor
            · refine MultiTapeCTM.HaltsWithin.step (by rw [hact]; simp) fun i => ?_
              have hi0 : i.val = 0 := by
                have hi_lt : i.val < ((binarizeCTM M b).actions (mkCfg j idxF)).length := i.isLt
                simp only [hact, List.length_singleton] at hi_lt; omega
              change (binarizeCTM M b).HaltsWithin ((b + 1) * fuel)
                ((((binarizeCTM M b).actions (mkCfg j idxF))[i.val]).apply _)
              simp only [hact, hi0, List.getElem_cons_zero]
              rw [hstep_eq]
              exact (ih ⟨idx, hlt⟩).1
            · rw [MultiTapeCTM.acceptCount, ← MultiTapeCTM.countP_runList,
                MultiTapeCTM.runList_succ _ (mkCfg j idxF) _ (q, j, idxF) rfl, hact,
                List.flatMap_singleton, hstep_eq,
                MultiTapeCTM.countP_runList (binarizeCTM M b) (· == [true]),
                ← MultiTapeCTM.acceptCount]
              exact (ih ⟨idx, hlt⟩).2.trans (by
                simp only [pow_zero, Finset.range_one, Finset.sum_singleton, mul_one, add_zero, hlt,
                  ↓reduceDIte]
                rfl)
          · have hget_tr : (M.tr q c.inputSymbol c.workTapeSymbols Empty.elim)[idx]? = none :=
              List.getElem?_eq_none (by omega)
            have hnext_st :
                ((step0Action M b (q, j, idxF) c.inputSymbol c.workTapeSymbols).apply
                  (mkCfg j idxF)).state = none := by
              dsimp only [step0Action, j, idxF]
              rw [dite_eq_right (by omega), hget_tr]
              rfl
            have hnext_out :
                ((step0Action M b (q, j, idxF) c.inputSymbol c.workTapeSymbols).apply
                  (mkCfg j idxF)).output = c.output ++ [false] := by
              dsimp only [step0Action, j, idxF]
              rw [dite_eq_right (by omega), hget_tr]
              rfl
            constructor
            · refine MultiTapeCTM.HaltsWithin.step (by rw [hact]; simp) fun i => ?_
              have hi0 : i.val = 0 := by
                have hi_lt : i.val < ((binarizeCTM M b).actions (mkCfg j idxF)).length := i.isLt
                simp only [hact, List.length_singleton] at hi_lt; omega
              change (binarizeCTM M b).HaltsWithin ((b + 1) * fuel)
                ((((binarizeCTM M b).actions (mkCfg j idxF))[i.val]).apply _)
              simp only [hact, hi0, List.getElem_cons_zero]
              exact MultiTapeCTM.HaltsWithin.halt hnext_st
            · rw [MultiTapeCTM.acceptCount, ← MultiTapeCTM.countP_runList,
                MultiTapeCTM.runList_succ _ (mkCfg j idxF) _ (q, j, idxF) rfl, hact,
                List.flatMap_singleton, MultiTapeCTM.runList_halted _ hnext_st]
              simp only [pow_zero, Finset.range_one, Finset.sum_singleton, mul_one, add_zero, hlt,
                ↓reduceDIte, List.countP_singleton, hnext_st, Option.isNone_none, Bool.true_and,
                hnext_out, beq_iff_eq, append_false_ne_true, ↓reduceIte]
        | succ d ihd =>
          intro hd idx hidx
          dsimp only
          let j : Fin (b + 1) := ⟨b - (d + 1), by omega⟩
          let j' : Fin (b + 1) := ⟨b - d, by omega⟩
          have hidx_lt : idx < 2 ^ b :=
            lt_of_lt_of_le hidx (Nat.pow_le_pow_right two_pos (by omega))
          let idxF : Fin (2 ^ b) := ⟨idx, hidx_lt⟩
          have h2_0_lt : 2 * idx < 2 ^ (b - d) := by
            have hpow : 2 ^ (b - d) = 2 * 2 ^ (b - (d + 1)) := by
              conv_lhs => rw [show b - d = b - (d + 1) + 1 by omega, pow_succ']
            omega
          have h2_1_lt : 2 * idx + 1 < 2 ^ (b - d) := by
            have hpow : 2 ^ (b - d) = 2 * 2 ^ (b - (d + 1)) := by
              conv_lhs => rw [show b - d = b - (d + 1) + 1 by omega, pow_succ']
            omega
          have h2_0_b : 2 * idx < 2 ^ b :=
            lt_of_lt_of_le h2_0_lt (Nat.pow_le_pow_right two_pos (by omega))
          have h2_1_b : 2 * idx + 1 < 2 ^ b :=
            lt_of_lt_of_le h2_1_lt (Nat.pow_le_pow_right two_pos (by omega))
          have hsym_in : (mkCfg j idxF).inputSymbol = c.inputSymbol := by
            rw [Cfg.inputSymbol_eq_inputAt, Cfg.inputSymbol_eq_inputAt]
          have hsym_wk : (mkCfg j idxF).workTapeSymbols = c.workTapeSymbols := rfl
          have hact : (binarizeCTM M b).actions (mkCfg j idxF) =
              [step0Action M b (q, j, idxF) c.inputSymbol c.workTapeSymbols,
               step1Action M b (q, j, idxF) c.inputSymbol c.workTapeSymbols] := by
            rw [binarizeCTM_actions_branch M b rfl (by simp only [j]; omega), hsym_in, hsym_wk]
          have hnext0 :
              (step0Action M b (q, j, idxF) c.inputSymbol c.workTapeSymbols).apply
                (mkCfg j idxF) = mkCfg j' ⟨2 * idx, h2_0_b⟩ := by
            dsimp only [step0Action, j, idxF]
            rw [dite_eq_left (by omega)]
            apply Cfg.ext
            · simp only [Turing.Action.apply_state, mkCfg, Option.some.injEq, Prod.mk.injEq,
                true_and, j']
              exact ⟨Fin.ext (by simp only; omega),
                Fin.ext (Nat.mod_eq_of_lt h2_0_b)⟩
            · simp [Turing.Action.apply_inputPos, moveInputPos, mkCfg]
            · funext i z; simp [Turing.Action.apply_workTapes, mkCfg]
            · funext i; simp [Turing.Action.apply_workTapePos, mkCfg]
            · simp [Turing.Action.apply_output, mkCfg]
          have hnext1 :
              (step1Action M b (q, j, idxF) c.inputSymbol c.workTapeSymbols).apply
                (mkCfg j idxF) = mkCfg j' ⟨2 * idx + 1, h2_1_b⟩ := by
            dsimp only [step1Action, j, idxF]
            rw [dite_eq_left (by omega)]
            apply Cfg.ext
            · simp only [Turing.Action.apply_state, mkCfg, Option.some.injEq, Prod.mk.injEq,
                true_and, j']
              exact ⟨Fin.ext (by simp only; omega),
                Fin.ext (Nat.mod_eq_of_lt h2_1_b)⟩
            · simp [Turing.Action.apply_inputPos, moveInputPos, mkCfg]
            · funext i z; simp [Turing.Action.apply_workTapes, mkCfg]
            · funext i; simp [Turing.Action.apply_workTapePos, mkCfg]
            · simp [Turing.Action.apply_output, mkCfg]
          have hc0 := ihd (by omega) (2 * idx) h2_0_lt
          have hc1 := ihd (by omega) (2 * idx + 1) h2_1_lt
          dsimp only at hc0 hc1
          have htime : d + 1 + 1 + (b + 1) * fuel = (d + 1 + (b + 1) * fuel) + 1 := by omega
          rw [htime]
          change (binarizeCTM M b).HaltsWithin ((d + 1 + (b + 1) * fuel) + 1) (mkCfg j idxF) ∧
            (binarizeCTM M b).acceptCount ((d + 1 + (b + 1) * fuel) + 1) (mkCfg j idxF) = _
          constructor
          · refine MultiTapeCTM.HaltsWithin.step (by rw [hact]; simp) fun i => ?_
            have hi_lt : i.val < 2 := by
              have hlt : i.val < ((binarizeCTM M b).actions (mkCfg j idxF)).length := i.isLt
              simp only [hact, List.length_cons, List.length_nil] at hlt
              exact hlt
            have hcases : i.val = 0 ∨ i.val = 1 := by omega
            rcases hcases with h0 | h1
            · change (binarizeCTM M b).HaltsWithin (d + 1 + (b + 1) * fuel)
                ((((binarizeCTM M b).actions (mkCfg j idxF))[i.val]).apply _)
              simp only [hact, h0, List.getElem_cons_zero]
              rw [hnext0]
              exact hc0.1
            · change (binarizeCTM M b).HaltsWithin (d + 1 + (b + 1) * fuel)
                ((((binarizeCTM M b).actions (mkCfg j idxF))[i.val]).apply _)
              simp only [hact, h1, List.getElem_cons_succ, List.getElem_cons_zero]
              rw [hnext1]
              exact hc1.1
          · rw [MultiTapeCTM.acceptCount, ← MultiTapeCTM.countP_runList,
              MultiTapeCTM.runList_succ _ (mkCfg j idxF) _ (q, j, idxF) rfl, hact,
              List.flatMap_cons, List.flatMap_singleton, List.countP_append,
              hnext0, hnext1,
              MultiTapeCTM.countP_runList (binarizeCTM M b) (· == [true]),
              MultiTapeCTM.countP_runList (binarizeCTM M b) (· == [true]),
              ← MultiTapeCTM.acceptCount, ← MultiTapeCTM.acceptCount]
            rw [hc0.2, hc1.2, pow_succ', show 2 * 2 ^ d = 2 ^ d + 2 ^ d by ring,
              Finset.sum_range_add]
            congr 1
            · refine Finset.sum_congr rfl fun r _ => ?_
              have heq : 2 * idx * 2 ^ d + r = idx * (2 ^ d + 2 ^ d) + r := by ring
              simp only [heq]
            · refine Finset.sum_congr rfl fun r _ => ?_
              have heq : (2 * idx + 1) * 2 ^ d + r = idx * (2 ^ d + 2 ^ d) + (2 ^ d + r) := by ring
              simp only [heq]
      have hroot := htree b le_rfl 0 (by simp)
      dsimp only at hroot
      have hcfg_eq : mkCfg ⟨b - b, by omega⟩
          ⟨0, lt_of_lt_of_le (by simp : 0 < 2 ^ (b - b))
            (Nat.pow_le_pow_right two_pos (by omega))⟩ = binarizeCfg b c := by
        apply Cfg.ext
        · simp only [mkCfg, binarizeCfg, hs, Option.map_some, Nat.sub_self]
        · rfl
        · rfl
        · rfl
        · rfl
      have htime : (b + 1) * (fuel + 1) = b + 1 + (b + 1) * fuel := by ring
      rw [htime, ← hcfg_eq]
      refine ⟨hroot.1, hroot.2.trans ?_⟩
      simp only [zero_mul, zero_add]
      have hlen_le : (M.actions c).length ≤ 2 ^ b := by
        simp only [MultiTapeCTM.actions, hs, List.length_map]
        exact hbound q c.inputSymbol c.workTapeSymbols
      rw [show 2 ^ b = (M.actions c).length + (2 ^ b - (M.actions c).length) by omega,
        Finset.sum_range_add]
      have htail : ∑ x ∈ Finset.range (2 ^ b - (M.actions c).length),
          (if hr : (M.actions c).length + x < (M.actions c).length then
            M.acceptCount fuel (((M.actions c)[(M.actions c).length + x]'hr).apply c)
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [dite_eq_right (by omega)]
      rw [htail, Nat.add_zero]
      rw [MultiTapeCTM.acceptCount, MultiTapeCTM.branchCount_succ _ _ c fuel q hs,
        ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dite_eq_left i.isLt]
      rfl

private theorem runsInSpace_binarizeCTM {k : ℕ} {State : Type}
    (M : MultiTapeCTM k Bool State) (b : ℕ) {input : List Bool} {s : ℕ}
    (hs : M.toNTM.RunsInSpace input s) :
    (binarizeCTM M b).toNTM.RunsInSpace input s := by
  have hlift : ∀ (p : (binarizeCTM M b).toNTM.RunPath input),
      p.head = (binarizeCTM M b).toNTM.initCfg input →
      ∃ q : M.toNTM.ComputationPath input,
        (∀ i : Fin k, MultiTapeNTM.RunPath.visitedByTapeHead p i ⊆
          MultiTapeNTM.RunPath.visitedByTapeHead q.toRunPath i) ∧
        (p.last.state = none ∨
          (q.toRunPath.last.state = p.last.state.map Prod.fst ∧
            q.toRunPath.last.inputPos = p.last.inputPos ∧
            q.toRunPath.last.workTapes = p.last.workTapes ∧
            q.toRunPath.last.workTapePos = p.last.workTapePos)) := by
    intro p
    induction p using RelSeries.inductionOn' with
    | singleton c =>
      intro hc
      simp only [RelSeries.head_singleton] at hc
      subst hc
      refine ⟨⟨RelSeries.singleton _ (M.toNTM.initCfg input), rfl⟩, fun _ _ hz => hz,
        Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
    | snoc p c hst ih =>
      intro hp
      obtain ⟨q, hvis, hinv⟩ := ih (by simpa using hp)
      have hvis_same (hc_wp : c.workTapePos = p.last.workTapePos) :
          ∀ i : Fin k, MultiTapeNTM.RunPath.visitedByTapeHead (p.snoc c hst) i ⊆
            MultiTapeNTM.RunPath.visitedByTapeHead q.toRunPath i := by
        intro i z hz
        simp only [MultiTapeNTM.RunPath.visitedByTapeHead, Finset.mem_image, Finset.mem_univ,
          true_and] at hz
        obtain ⟨idx, rfl⟩ := hz
        by_cases hlt : idx.val < p.length + 1
        · have heq : (p.snoc c hst) idx = p ⟨idx.val, hlt⟩ := by
            rw [← RelSeries.snoc_cast_castSucc p c hst ⟨idx.val, hlt⟩]
            exact congrArg (p.snoc c hst) (Fin.ext rfl)
          rw [heq]
          exact hvis i (Finset.mem_image.2 ⟨⟨idx.val, hlt⟩, Finset.mem_univ _, rfl⟩)
        · have heq : (p.snoc c hst) idx = c := by
            have hlen : (p.snoc c hst).length = p.length + 1 := rfl
            have h1 : idx = Fin.last (p.snoc c hst).length := Fin.ext (by
              have := idx.isLt; simp only [Fin.val_last, hlen] at *; omega)
            rw [h1]
            exact RelSeries.last_snoc p c hst
          rw [heq, hc_wp]
          exact hvis i (Finset.mem_image.2 ⟨Fin.last p.length, Finset.mem_univ _, rfl⟩)
      cases hst_last : p.last.state with
      | none =>
        have heq := (MultiTapeNTM.step_of_halt hst_last).mp hst
        refine ⟨q, hvis_same (congrArg Cfg.workTapePos heq), Or.inl ?_⟩
        rw [RelSeries.last_snoc, heq, hst_last]
      | some st =>
        rcases hinv with hnone | ⟨hq_st, hq_in, hq_wt, hq_wp⟩
        · rw [hst_last] at hnone; cases hnone
        · change (binarizeCTM M b).toNTM.Step p.last c at hst
          simp only [MultiTapeNTM.Step, hst_last] at hst
          obtain ⟨act, htr, hnext⟩ := hst
          simp only [MultiTapeCTM.toNTM, binarizeCTM] at htr
          by_cases hj : st.2.1.val < b
          · simp only [hj, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at htr
            have hstay : act.inputTape = 0 ∧ act.workTapes = (fun _ => (none, 0)) ∧
                act.state.map Prod.fst = some st.1 := by
              rcases htr with h0 | h1
              · have ha := (MultiTapeMachine.Action.emptyOracleEquiv.symm.injective h0).symm
                subst ha; simp [step0Action, hj]
              · have ha := (MultiTapeMachine.Action.emptyOracleEquiv.symm.injective h1).symm
                subst ha; simp [step1Action, hj]
            have hc_wp : c.workTapePos = p.last.workTapePos := by
              rw [hnext]; funext i
              simp only [Turing.Action.apply_workTapePos, hstay.2.1, SignType.coe_zero, add_zero]
            have hc_wt : c.workTapes = p.last.workTapes := by
              rw [hnext]; funext i z
              simp only [Turing.Action.apply_workTapes, hstay.2.1]
            have hc_in : c.inputPos = p.last.inputPos := by
              rw [hnext, Turing.Action.apply_inputPos, hstay.1]; simp [moveInputPos]
            refine ⟨q, hvis_same hc_wp, Or.inr ⟨?_, ?_, ?_, ?_⟩⟩
            · rw [RelSeries.last_snoc, hnext, Turing.Action.apply_state, hstay.2.2, hq_st,
                hst_last]; rfl
            · rw [RelSeries.last_snoc, hc_in, hq_in]
            · rw [RelSeries.last_snoc, hc_wt, hq_wt]
            · rw [RelSeries.last_snoc, hc_wp, hq_wp]
          · simp only [hj, ↓reduceIte, List.mem_singleton] at htr
            have ha := (MultiTapeMachine.Action.emptyOracleEquiv.symm.injective htr).symm
            subst ha
            dsimp only [step0Action] at hnext
            rw [dite_eq_right hj] at hnext
            split at hnext
            · next a0 hget =>
              let actM := MultiTapeMachine.Action.emptyOracleEquiv a0
              have hmem : a0 ∈ M.tr st.1 p.last.inputSymbol p.last.workTapeSymbols Empty.elim :=
                List.mem_of_getElem? hget
              have hin_sym : q.toRunPath.last.inputSymbol = p.last.inputSymbol := by
                rw [Cfg.inputSymbol_eq_inputAt, Cfg.inputSymbol_eq_inputAt, hq_in]
              have hwk_sym : q.toRunPath.last.workTapeSymbols = p.last.workTapeSymbols := by
                funext i; simp only [Cfg.workTapeSymbols, hq_wt, hq_wp]
              have hstepM : M.toNTM.Step q.toRunPath.last (actM.apply q.toRunPath.last) := by
                simp only [MultiTapeNTM.Step, hq_st, hst_last, Option.map_some]
                refine ⟨actM, ?_, rfl⟩
                simp only [MultiTapeCTM.toNTM, actM, Equiv.symm_apply_apply]
                change a0 ∈ M.tr st.1 q.toRunPath.last.inputSymbol
                  q.toRunPath.last.workTapeSymbols Empty.elim
                rw [hin_sym, hwk_sym]
                exact hmem
              let q' : M.toNTM.ComputationPath input :=
                ⟨q.toRunPath.snoc _ hstepM, by simpa using q.head_eq⟩
              refine ⟨q', fun i z hz => ?_, Or.inr ⟨?_, ?_, ?_, ?_⟩⟩
              · simp only [MultiTapeNTM.RunPath.visitedByTapeHead, Finset.mem_image,
                  Finset.mem_univ, true_and] at hz
                obtain ⟨idx, rfl⟩ := hz
                by_cases hlt : idx.val < p.length + 1
                · have heq : (p.snoc c hst) idx = p ⟨idx.val, hlt⟩ := by
                    rw [← RelSeries.snoc_cast_castSucc p c hst ⟨idx.val, hlt⟩]
                    exact congrArg (p.snoc c hst) (Fin.ext rfl)
                  rw [heq]
                  have hmemq := hvis i (Finset.mem_image.2 ⟨⟨idx.val, hlt⟩, Finset.mem_univ _, rfl⟩)
                  simp only [MultiTapeNTM.RunPath.visitedByTapeHead, Finset.mem_image,
                    Finset.mem_univ, true_and] at hmemq ⊢
                  obtain ⟨jdx, hjdx⟩ := hmemq
                  refine ⟨jdx.castSucc, ?_⟩
                  have hj_eq : (q.toRunPath.snoc _ hstepM) jdx.castSucc = q.toRunPath jdx := by
                    rw [← RelSeries.snoc_cast_castSucc q.toRunPath _ hstepM jdx]; rfl
                  change ((q.toRunPath.snoc _ hstepM) jdx.castSucc).workTapePos i = _
                  rw [hj_eq, hjdx]
                · have heq : (p.snoc c hst) idx = c := by
                    have hlen : (p.snoc c hst).length = p.length + 1 := rfl
                    have h1 : idx = Fin.last (p.snoc c hst).length := Fin.ext (by
                      have := idx.isLt; simp only [Fin.val_last, hlen] at *; omega)
                    rw [h1]
                    exact RelSeries.last_snoc p c hst
                  rw [heq, hnext]
                  simp only [MultiTapeNTM.RunPath.visitedByTapeHead, Finset.mem_image,
                    Finset.mem_univ, true_and]
                  refine ⟨Fin.last q'.toRunPath.length, ?_⟩
                  change (q.toRunPath.snoc _ hstepM).last.workTapePos i = _
                  rw [RelSeries.last_snoc]
                  simp only [Turing.Action.apply_workTapePos, hq_wp, actM]
              · change (q.toRunPath.snoc _ hstepM).last.state = _
                rw [RelSeries.last_snoc, RelSeries.last_snoc, hnext]
                simp only [Turing.Action.apply_state, Option.map_map, actM]
                cases actM.state <;> rfl
              · change (q.toRunPath.snoc _ hstepM).last.inputPos = _
                rw [RelSeries.last_snoc, RelSeries.last_snoc, hnext]
                simp only [Turing.Action.apply_inputPos, hq_in, actM]
              · change (q.toRunPath.snoc _ hstepM).last.workTapes = _
                rw [RelSeries.last_snoc, RelSeries.last_snoc, hnext]
                funext i z
                simp only [Turing.Action.apply_workTapes, hq_wt, hq_wp, actM]
              · change (q.toRunPath.snoc _ hstepM).last.workTapePos = _
                rw [RelSeries.last_snoc, RelSeries.last_snoc, hnext]
                funext i
                simp only [Turing.Action.apply_workTapePos, hq_wp, actM]
            · have hc_wp : c.workTapePos = p.last.workTapePos := by
                rw [hnext]; funext i; simp [Turing.Action.apply_workTapePos]
              refine ⟨q, hvis_same hc_wp, Or.inl ?_⟩
              rw [RelSeries.last_snoc, hnext]; rfl
  intro p
  obtain ⟨q, hvis, -⟩ := hlift p.toRunPath p.head_eq
  calc p.space = ∑ i : Fin k, (MultiTapeNTM.RunPath.visitedByTapeHead p.toRunPath i).card := rfl
    _ ≤ ∑ i : Fin k, (MultiTapeNTM.RunPath.visitedByTapeHead q.toRunPath i).card :=
        Finset.sum_le_sum fun i _ => Finset.card_le_card (hvis i)
    _ = q.space := rfl
    _ ≤ s := hs q

/-- Extract a binarized counting machine with a uniform polynomial clock `polyClock d n` for any
`f ∈ SharpL encBits`. -/
private theorem exists_binarized_polyClock_of_mem_SharpL {f : List Bool → ℕ}
    (hf : f ∈ SharpL encBits) :
    ∃ (k : ℕ) (State : Type) (_ : Fintype State) (M : MultiTapeCTM k Bool State) (b c d : ℕ),
      ∀ w : List Bool,
        (binarizeCTM M b).toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1)) ∧
        (binarizeCTM M b).HaltsWithin (polyClock d w.length)
          (Cfg.init (binarizeCTM M b).initial w) ∧
        (binarizeCTM M b).acceptCount (polyClock d w.length)
          (Cfg.init (binarizeCTM M b).initial w) = f w := by
  classical
  obtain ⟨k, State, hfin, M, c, hM⟩ := hf
  let := Fintype.ofFinite State
  obtain ⟨bound, hbound⟩ := M.exists_branchBound
  let b := bound
  have hpow : ∀ q sym work, (M.tr q sym work Empty.elim).length ≤ 2 ^ b := by
    intro q sym work
    let cfg : Cfg k Bool State [] :=
      { state := some q
        inputPos := ⟨0, by omega⟩
        workTapes := fun i z => if z = 0 then work i else none
        workTapePos := fun _ => 0
        output := [] }
    -- Use `hbound` via an input word exposing `sym`.
    rcases sym with _ | bit
    · have h1 := hbound [] cfg
      have hin : cfg.inputSymbol = none := by
        rw [Cfg.inputSymbol_eq_inputAt]; rfl
      have hwk : cfg.workTapeSymbols = work := by
        funext i; simp [Cfg.workTapeSymbols, cfg]
      simp only [MultiTapeCTM.actions, cfg, hin, hwk, List.length_map] at h1
      exact h1.trans (Nat.le_of_lt Nat.lt_two_pow_self)
    · let cfg1 : Cfg k Bool State [bit] :=
        { state := some q
          inputPos := ⟨1, by omega⟩
          workTapes := fun i z => if z = 0 then work i else none
          workTapePos := fun _ => 0
          output := [] }
      have h1 := hbound [bit] cfg1
      have hin : cfg1.inputSymbol = some bit := by
        rw [Cfg.inputSymbol_eq_inputAt]; rfl
      have hwk : cfg1.workTapeSymbols = work := by
        funext i; simp [Cfg.workTapeSymbols, cfg1]
      simp only [MultiTapeCTM.actions, cfg1, hin, hwk, List.length_map] at h1
      exact h1.trans (Nat.le_of_lt Nat.lt_two_pow_self)
  obtain ⟨d, hd⟩ := MultiTapeNTM.exists_runsInTime_polynomial_of_runsInSpace_log
    (binarizeCTM M b).toNTM c
  refine ⟨k, State, inferInstance, M, b, c, d, fun w => ?_⟩
  obtain ⟨hs, t, hhalt, hcnt⟩ := hM w
  simp only [encBits_apply] at hs hhalt hcnt
  have hs' : (binarizeCTM M b).toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1)) :=
    runsInSpace_binarizeCTM M b hs
  have hbin := haltsWithin_and_acceptCount_binarizeCTM M b hpow hhalt
  have hinit : binarizeCfg (k := k) b (Cfg.init M.initial w) =
      Cfg.init (binarizeCTM M b).initial w := rfl
  rw [hinit] at hbin
  have htime : (binarizeCTM M b).toNTM.RunsInTime w ((b + 1) * t) := fun p hp =>
    hbin.1.paths_halted p.toRunPath p.head_eq hp
  have hpoly_time : (binarizeCTM M b).toNTM.RunsInTime w (polyClock d w.length) :=
    hd hs' htime
  have hpoly_halt : (binarizeCTM M b).HaltsWithin (polyClock d w.length)
      (Cfg.init (binarizeCTM M b).initial w) :=
    MultiTapeCTM.haltsWithin_of_paths (binarizeCTM_nonblocking M b) fun p hp hlen =>
      hpoly_time ⟨p, hp⟩ hlen
  have hcnt_eq : (binarizeCTM M b).acceptCount (polyClock d w.length)
      (Cfg.init (binarizeCTM M b).initial w) = f w := by
    let Tmax := max ((b + 1) * t) (polyClock d w.length)
    have h1 := hpoly_halt.branchCount_eq (le_max_right ((b + 1) * t) (polyClock d w.length))
      (· == [true])
    have h2 := hbin.1.branchCount_eq (le_max_left ((b + 1) * t) (polyClock d w.length))
      (· == [true])
    change (binarizeCTM M b).branchCount (· == [true]) (polyClock d w.length) _ = _
    rw [← h1, h2]
    exact hbin.2.trans hcnt.symm
  exact ⟨hs', hpoly_halt, hcnt_eq⟩

end Binarize

/-! ### 2. Accepting-only compact transition matrix and exact row sums -/

section AcceptingMatrix

variable {k : ℕ} {State : Type} [Fintype State]

/-- Decide whether a control code `c` corresponds to a branching phase `j < b` of
`BinarizeState State b`. -/
private noncomputable def isBranchCode (State : Type) [Fintype State] (b c : ℕ) : Bool :=
  (Finset.univ.toList : List (BinarizeState State b)).any fun st =>
    decide (st.2.1.val < b) && decide (c = stateCode (some st))

private theorem isBranchCode_stateCode_some (b : ℕ) (st : BinarizeState State b) :
    isBranchCode State b (stateCode (some st)) = decide (st.2.1.val < b) := by
  unfold isBranchCode
  cases hj : decide (st.2.1.val < b)
  · rw [Bool.eq_false_iff]
    intro h
    rw [List.any_eq_true] at h
    obtain ⟨st', -, hst'⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hst'
    have heq : st = st' := Option.some.inj (stateCode_injective hst'.2)
    subst heq
    have : decide (st.2.1.val < b) = true := decide_eq_true hst'.1
    rw [hj] at this; cases this
  · rw [List.any_eq_true]
    exact ⟨st, Finset.mem_toList.2 (Finset.mem_univ st), by simp [hj]⟩

/-- Accepting-only compact transition count for `binarizeCTM M b`:
- halted vertices have self-loop weight `1` iff `bad = true` (accepting), and `0` otherwise;
- branching states (`j < b`) sum the two deterministic edge indicators (`step0TM`, `step1TM`);
- execution states (`j = b`) use `step0TM`. -/
private noncomputable def accAdj (M : MultiTapeCTM k Bool State) (b B n u v : ℕ)
    (sym : Option Bool) : ℕ :=
  let c := readRegisters (k := k) B u .control
  if c = stateCode (none : Option (BinarizeState State b)) then
    if bad (k := k) (State := BinarizeState State b) B n u && decide (v = u) then 1 else 0
  else if isBranchCode State b c then
    (edgeWithSymbol (step0TM M b).toMultiTapeNTM B n u v sym).toNat +
      (edgeWithSymbol (step1TM M b).toMultiTapeNTM B n u v sym).toNat
  else
    (edgeWithSymbol (step0TM M b).toMultiTapeNTM B n u v sym).toNat

/-- Local predicate testing whether a deterministic machine has a fitting valid outgoing edge
from compact ID `u` under supplied symbol `sym`. -/
private noncomputable def hasOutEdge {Q : Type} [Fintype Q] (tm : MultiTapeTM k Bool Q)
    (B n u : ℕ) (sym : Option Bool) : Bool :=
  let r := readRegisters (k := k) B u
  valid (k := k) (State := Q) B n u &&
    (instructions tm.toMultiTapeNTM).any fun t =>
      matchesEntry n r sym t && fitsB B (nextRegisters n r t.action) &&
        valid (k := k) (State := Q) B n (Cslib.Radix.pack B (nextRegisters n r t.action))

/-- Exact local row sum of `accAdj M b B n u · sym` over all `v < vertexBound B`, computable
without iterating over `vertexBound B`. -/
private noncomputable def accRowSum (M : MultiTapeCTM k Bool State) (b B n u : ℕ)
    (sym : Option Bool) : ℕ :=
  let c := readRegisters (k := k) B u .control
  if c = stateCode (none : Option (BinarizeState State b)) then
    if bad (k := k) (State := BinarizeState State b) B n u then 1 else 0
  else if isBranchCode State b c then
    (hasOutEdge (step0TM M b) B n u sym).toNat + (hasOutEdge (step1TM M b) B n u sym).toNat
  else
    (hasOutEdge (step0TM M b) B n u sym).toNat

private theorem accRowSum_le_two (M : MultiTapeCTM k Bool State) (b B n u : ℕ)
    (sym : Option Bool) : accRowSum M b B n u sym ≤ 2 := by
  dsimp only [accRowSum]
  split_ifs
  · omega
  · omega
  · cases hasOutEdge (step0TM M b) B n u sym <;>
      cases hasOutEdge (step1TM M b) B n u sym <;> decide
  · cases hasOutEdge (step0TM M b) B n u sym <;> decide

private theorem sum_edgeWithSymbol_eq_hasOutEdge {Q : Type} [Fintype Q]
    (tm : MultiTapeTM k Bool Q) {B n u : ℕ} (sym : Option Bool)
    (hrun : readRegisters (k := k) B u .control ≠ stateCode (none : Option Q)) :
    (∑ v : Fin (vertexBound (k := k) B),
      (edgeWithSymbol tm.toMultiTapeNTM B n u v.val sym).toNat) =
      (hasOutEdge tm B n u sym).toNat := by
  classical
  have hex_iff : (∃ v : Fin (vertexBound (k := k) B),
      edgeWithSymbol tm.toMultiTapeNTM B n u v.val sym = true) ↔
      hasOutEdge tm B n u sym = true := by
    constructor
    · rintro ⟨v, hv⟩
      simp only [edgeWithSymbol, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        List.any_eq_true] at hv
      rcases hv.2 with ⟨hc, -⟩ | ⟨t, ht, ⟨⟨hm, hfit⟩, hv_eq⟩⟩
      · exact absurd hc hrun
      · simp only [hasOutEdge, Bool.and_eq_true, List.any_eq_true]
        exact ⟨hv.1.1, t, ht, ⟨hm, hfit⟩, hv_eq ▸ hv.1.2⟩
    · intro h
      simp only [hasOutEdge, Bool.and_eq_true, List.any_eq_true] at h
      obtain ⟨hvu, t, ht, ⟨hm, hfit⟩, hvv⟩ := h
      refine ⟨⟨Cslib.Radix.pack B (nextRegisters n (readRegisters (k := k) B u) t.action),
        lt_vertexBound_of_valid hvv⟩, ?_⟩
      simp only [edgeWithSymbol, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        List.any_eq_true]
      exact ⟨⟨hvu, hvv⟩, Or.inr ⟨t, ht, ⟨hm, hfit⟩, rfl⟩⟩
  cases h : hasOutEdge tm B n u sym
  · have hno : ∀ v : Fin (vertexBound (k := k) B),
        edgeWithSymbol tm.toMultiTapeNTM B n u v.val sym = false := fun v =>
      Bool.eq_false_iff.2 fun hv => by
        have := hex_iff.1 ⟨v, hv⟩; rw [h] at this; cases this
    simp [hno]
  · obtain ⟨v, hv⟩ := hex_iff.2 h
    rw [Finset.sum_eq_single v]
    · simp [hv]
    · intro z _ hzv
      have hz : edgeWithSymbol tm.toMultiTapeNTM B n u z.val sym = false :=
        Bool.eq_false_iff.2 fun hze => hzv (Fin.ext (edgeWithSymbol_target_unique tm hze hv))
      simp [hz]
    · simp

private theorem sum_accAdj_eq_accRowSum (M : MultiTapeCTM k Bool State) (b B n u : ℕ)
    (sym : Option Bool) :
    (∑ v : Fin (vertexBound (k := k) B), accAdj M b B n u v.val sym) =
      accRowSum M b B n u sym := by
  unfold accAdj accRowSum
  by_cases hc :
      readRegisters (k := k) B u .control = stateCode (none : Option (BinarizeState State b))
  · simp only [hc, ↓reduceIte]
    cases hb : bad (k := k) (State := BinarizeState State b) B n u
    · simp
    · have hu_lt : u < vertexBound (k := k) B := by
        simp only [bad, Bool.and_eq_true] at hb
        exact lt_vertexBound_of_valid hb.1.1
      rw [Finset.sum_eq_single ⟨u, hu_lt⟩]
      · simp
      · intro v _ hvu
        have hne : v.val ≠ u := fun h => hvu (Fin.ext h)
        simp [hne]
      · simp
  · simp only [hc, ↓reduceIte]
    split_ifs
    · rw [Finset.sum_add_distrib, sum_edgeWithSymbol_eq_hasOutEdge (step0TM M b) sym hc,
        sum_edgeWithSymbol_eq_hasOutEdge (step1TM M b) sym hc]
    · exact sum_edgeWithSymbol_eq_hasOutEdge (step0TM M b) sym hc

private theorem accAdj_le_two (M : MultiTapeCTM k Bool State) (b B n u v : ℕ)
    (sym : Option Bool) : accAdj M b B n u v sym ≤ 2 := by
  dsimp only [accAdj]
  split_ifs
  · omega
  · omega
  · cases edgeWithSymbol (step0TM M b).toMultiTapeNTM B n u v sym <;>
      cases edgeWithSymbol (step1TM M b).toMultiTapeNTM B n u v sym <;> decide
  · cases edgeWithSymbol (step0TM M b).toMultiTapeNTM B n u v sym <;> decide

/-- Unique compact-graph target for a deterministic machine on a represented running view. -/
private theorem edgeWithSymbol_ofTr_vertexID {Q : Type} [Fintype Q]
    (tm : MultiTapeTM k Bool Q) {B : ℕ} {w : List Bool} {v : FiniteCfg k Bool Q}
    (hw : v.input = w) (hfv : Fits B (registers v)) {q : Q} (hstate : v.state = some q)
    (hfv' : Fits B (registers (v.step (tm.tr q v.inputSymbol v.workTapeSymbols)).summarizeOutput))
    (z : Fin (vertexBound (k := k) B)) :
    edgeWithSymbol tm.toMultiTapeNTM B w.length (vertexID B v) z.val
        w[queryIndex (k := k) B (vertexID B v)]? = true ↔
      z = ⟨vertexID B (v.step (tm.tr q v.inputSymbol v.workTapeSymbols)).summarizeOutput,
        vertexID_lt hfv'⟩ := by
  let v' := (v.step (tm.tr q v.inputSymbol v.workTapeSymbols)).summarizeOutput
  have hstep : tm.toMultiTapeNTM.ViewStep v v' := by
    simp only [MultiTapeNTM.ViewStep, hstate]
    exact ⟨tm.tr q v.inputSymbol v.workTapeSymbols, MultiTapeTM.tr_iff.2 rfl, rfl⟩
  have hedge : edgeWithSymbol tm.toMultiTapeNTM B w.length (vertexID B v) (vertexID B v')
      w[queryIndex (k := k) B (vertexID B v)]? = true := by
    have h := edge_complete hfv hfv' hstep
    simpa only [Edge, hw] using h
  constructor
  · intro hz
    exact Fin.ext (edgeWithSymbol_target_unique tm hz hedge)
  · rintro rfl
    exact hedge

/-- Matrix-vector powering of `accAdj` recovers `acceptCount` for any terminal vector `g` agreeing
with `bad` on reachable halted views. -/
private theorem accMat_pow_mulVec_eq_acceptCount (M : MultiTapeCTM k Bool State) (b c : ℕ)
    {w : List Bool}
    (hs : (binarizeCTM M b).toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1)))
    (g : Fin (vertexBound (k := k) (radix (radixExponent (BinarizeState State b) c) w.length)) → ℕ)
    (hg : ∀ (v : FiniteCfg k Bool (BinarizeState State b))
      (hv : Relation.ReflTransGen (binarizeCTM M b).toNTM.ViewStep
        ((binarizeCTM M b).toNTM.initView w) v),
      v.state = none →
      g ⟨vertexID (radix (radixExponent (BinarizeState State b) c) w.length) v,
        vertexID_lt (fits_of_runsInSpace c hs hv)⟩ =
        if v.output = [true] then 1 else 0) :
    let B := radix (radixExponent (BinarizeState State b) c) w.length
    let A : Matrix (Fin (vertexBound (k := k) B)) (Fin (vertexBound (k := k) B)) ℕ :=
      fun u z => accAdj M b B w.length u.val z.val w[queryIndex (k := k) B u.val]?
    ∀ (t : ℕ) (v : FiniteCfg k Bool (BinarizeState State b))
      (hv : Relation.ReflTransGen (binarizeCTM M b).toNTM.ViewStep
        ((binarizeCTM M b).toNTM.initView w) v)
      (cfg : Cfg k Bool (BinarizeState State b) w),
      MultiTapeNTM.ViewRep v cfg →
      (binarizeCTM M b).HaltsWithin t cfg →
      ((A ^ t) *ᵥ g) ⟨vertexID B v, vertexID_lt (fits_of_runsInSpace c hs hv)⟩ =
        (binarizeCTM M b).acceptCount t cfg := by
  intro B A t
  induction t with
  | zero =>
    intro v hv cfg hrep hhalt
    have hcfg_halt : cfg.Halted := by cases hhalt with | halt hh => exact hh
    have hv_halt : v.state = none := hrep.state.trans hcfg_halt
    simp only [pow_zero, Matrix.one_mulVec]
    rw [hg v hv hv_halt, MultiTapeCTM.acceptCount, ← MultiTapeCTM.countP_runList,
      MultiTapeCTM.runList_zero]
    have hout : v.output = [true] ↔ cfg.output = [true] := by
      rw [hrep.output, MultiTapeNTM.outputClass_eq_true_iff]
    simp only [List.countP_singleton, hcfg_halt, Option.isNone_none, Bool.true_and, beq_iff_eq,
      hout]
  | succ t ih =>
    intro v hv cfg hrep hhalt
    have hfv : Fits B (registers v) := fits_of_runsInSpace c hs hv
    have hw : v.input = w := hrep.input
    let u : Fin (vertexBound (k := k) B) := ⟨vertexID B v, vertexID_lt hfv⟩
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    set vec : Fin (vertexBound (k := k) B) → ℕ := (A ^ t) *ᵥ g
    change ∑ z : Fin (vertexBound (k := k) B), A u z * vec z = _
    cases hvs : v.state with
    | none =>
      have hcfg_halt : cfg.Halted := hrep.state.symm.trans hvs
      have hc : readRegisters (k := k) B u.val .control =
          stateCode (none : Option (BinarizeState State b)) := by
        simp only [u, readRegisters_vertexID hfv, registers, hvs]
      have hbad : bad (k := k) (State := BinarizeState State b) B w.length u.val = true ↔
          v.output = [true] := by
        have h := bad_vertexID hfv
        rw [hw, hvs] at h
        simpa only [true_and] using h
      have hout : v.output = [true] ↔ cfg.output = [true] := by
        rw [hrep.output, MultiTapeNTM.outputClass_eq_true_iff]
      by_cases hvo : v.output = [true]
      · have hbt : bad (k := k) (State := BinarizeState State b) B w.length u.val = true :=
          hbad.2 hvo
        have hrow : ∀ z : Fin (vertexBound (k := k) B),
            A u z = if z = u then 1 else 0 := fun z => by
          simp only [A, accAdj, hc, ↓reduceIte, hbt, Bool.true_and]
          by_cases hzu : z = u
          · subst hzu; simp
          · have hne : z.val ≠ u.val := fun h => hzu (Fin.ext h)
            simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte, hzu]
        rw [Finset.sum_eq_single u]
        · rw [hrow u, ite_eq_left rfl, one_mul,
            ih v hv cfg hrep (MultiTapeCTM.HaltsWithin.halt hcfg_halt)]
          rw [MultiTapeCTM.acceptCount, MultiTapeCTM.acceptCount,
            ← MultiTapeCTM.countP_runList, ← MultiTapeCTM.countP_runList,
            MultiTapeCTM.runList_halted _ hcfg_halt, MultiTapeCTM.runList_halted _ hcfg_halt]
        · intro z _ hzu; rw [hrow z, ite_eq_right hzu, zero_mul]
        · simp
      · have hbf : bad (k := k) (State := BinarizeState State b) B w.length u.val = false :=
          Bool.eq_false_iff.2 (mt hbad.1 hvo)
        have hzero : ∀ z : Fin (vertexBound (k := k) B), A u z = 0 := fun z => by
          simp only [A, accAdj, hc, ↓reduceIte, hbf, Bool.false_and, Bool.false_eq_true]
        rw [Finset.sum_eq_zero fun z _ => by rw [hzero z, zero_mul]]
        rw [MultiTapeCTM.acceptCount, ← MultiTapeCTM.countP_runList,
          MultiTapeCTM.runList_halted _ hcfg_halt]
        have hco : cfg.output ≠ [true] := mt hout.2 hvo
        simp [hcfg_halt, hco]
    | some st =>
      have hcfg_st : cfg.state = some st := hrep.state.symm.trans hvs
      have hc : readRegisters (k := k) B u.val .control = stateCode (some st) := by
        simp only [u, readRegisters_vertexID hfv, registers, hvs]
      have hne_none : readRegisters (k := k) B u.val .control ≠
          stateCode (none : Option (BinarizeState State b)) := by
        rw [hc]; intro h; cases stateCode_injective h
      have hbr : isBranchCode State b (readRegisters (k := k) B u.val .control) =
          decide (st.2.1.val < b) := by
        rw [hc, isBranchCode_stateCode_some]
      obtain ⟨hsin, hswk⟩ := hrep.symbols
      have hnext_halt : ∀ idx : Fin ((binarizeCTM M b).actions cfg).length,
          (binarizeCTM M b).HaltsWithin t (((binarizeCTM M b).actions cfg)[idx].apply cfg) := by
        cases hhalt with
        | halt hh => rw [Cfg.Halted, hcfg_st] at hh; cases hh
        | step _ hnx => exact hnx
      let a0 := step0Action M b st v.inputSymbol v.workTapeSymbols
      let v0 := (v.step a0).summarizeOutput
      have htr0 : (binarizeCTM M b).toNTM.Tr st v.inputSymbol v.workTapeSymbols a0 := by
        simp only [MultiTapeCTM.toNTM, binarizeCTM]
        split_ifs <;> simp [a0]
      have hv0 : Relation.ReflTransGen (binarizeCTM M b).toNTM.ViewStep
          ((binarizeCTM M b).toNTM.initView w) v0 :=
        hv.tail (by simp only [MultiTapeNTM.ViewStep, hvs]; exact ⟨a0, htr0, rfl⟩)
      have hfv0 : Fits B (registers v0) := fits_of_runsInSpace c hs hv0
      have h0_tr : (step0TM M b).tr st v.inputSymbol v.workTapeSymbols = a0 :=
        MultiTapeTM.tr_ofTr _ _ _ _ _
      have hedge0 : ∀ z : Fin (vertexBound (k := k) B),
          edgeWithSymbol (step0TM M b).toMultiTapeNTM B w.length u.val z.val
            w[queryIndex (k := k) B u.val]? = true ↔ z = ⟨vertexID B v0, vertexID_lt hfv0⟩ := by
        intro z
        have h := edgeWithSymbol_ofTr_vertexID (step0TM M b) hw hfv hvs (by rwa [h0_tr]) z
        simpa only [u, h0_tr] using h
      by_cases hj : st.2.1.val < b
      · let a1 := step1Action M b st v.inputSymbol v.workTapeSymbols
        let v1 := (v.step a1).summarizeOutput
        have htr1 : (binarizeCTM M b).toNTM.Tr st v.inputSymbol v.workTapeSymbols a1 := by
          simp only [MultiTapeCTM.toNTM, binarizeCTM, hj, ↓reduceIte]
          simp [a1]
        have hv1 : Relation.ReflTransGen (binarizeCTM M b).toNTM.ViewStep
            ((binarizeCTM M b).toNTM.initView w) v1 :=
          hv.tail (by simp only [MultiTapeNTM.ViewStep, hvs]; exact ⟨a1, htr1, rfl⟩)
        have hfv1 : Fits B (registers v1) := fits_of_runsInSpace c hs hv1
        have h1_tr : (step1TM M b).tr st v.inputSymbol v.workTapeSymbols = a1 :=
          MultiTapeTM.tr_ofTr _ _ _ _ _
        have hedge1 : ∀ z : Fin (vertexBound (k := k) B),
            edgeWithSymbol (step1TM M b).toMultiTapeNTM B w.length u.val z.val
              w[queryIndex (k := k) B u.val]? = true ↔
              z = ⟨vertexID B v1, vertexID_lt hfv1⟩ := by
          intro z
          have h := edgeWithSymbol_ofTr_vertexID (step1TM M b) hw hfv hvs (by rwa [h1_tr]) z
          simpa only [u, h1_tr] using h
        have hrow : ∀ z : Fin (vertexBound (k := k) B),
            A u z = (edgeWithSymbol (step0TM M b).toMultiTapeNTM B w.length u.val z.val
                w[queryIndex (k := k) B u.val]?).toNat +
              (edgeWithSymbol (step1TM M b).toMultiTapeNTM B w.length u.val z.val
                w[queryIndex (k := k) B u.val]?).toNat := fun z => by
          simp only [A, accAdj, hne_none, ↓reduceIte, hbr, decide_eq_true hj]
        have hsum_split : ∑ z : Fin (vertexBound (k := k) B), A u z * vec z =
            vec ⟨vertexID B v0, vertexID_lt hfv0⟩ +
              vec ⟨vertexID B v1, vertexID_lt hfv1⟩ := by
          have hadd : ∑ z : Fin (vertexBound (k := k) B), A u z * vec z =
              (∑ z : Fin (vertexBound (k := k) B),
                (edgeWithSymbol (step0TM M b).toMultiTapeNTM B w.length u.val z.val
                  w[queryIndex (k := k) B u.val]?).toNat * vec z) +
              (∑ z : Fin (vertexBound (k := k) B),
                (edgeWithSymbol (step1TM M b).toMultiTapeNTM B w.length u.val z.val
                  w[queryIndex (k := k) B u.val]?).toNat * vec z) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun z _ => by rw [hrow z, add_mul]
          rw [hadd]
          refine congrArg₂ (· + ·) ?_ ?_
          · rw [Finset.sum_eq_single ⟨vertexID B v0, vertexID_lt hfv0⟩]
            · rw [(hedge0 _).2 rfl]; simp only [Bool.toNat_true, one_mul]
            · intro z _ hz
              have hf : edgeWithSymbol (step0TM M b).toMultiTapeNTM B w.length u.val z.val
                  w[queryIndex (k := k) B u.val]? = false :=
                Bool.eq_false_iff.2 (mt (hedge0 z).1 hz)
              rw [hf]; simp only [Bool.toNat_false, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Finset.sum_eq_single ⟨vertexID B v1, vertexID_lt hfv1⟩]
            · rw [(hedge1 _).2 rfl]; simp only [Bool.toNat_true, one_mul]
            · intro z _ hz
              have hf : edgeWithSymbol (step1TM M b).toMultiTapeNTM B w.length u.val z.val
                  w[queryIndex (k := k) B u.val]? = false :=
                Bool.eq_false_iff.2 (mt (hedge1 z).1 hz)
              rw [hf]; simp only [Bool.toNat_false, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
        have hact : (binarizeCTM M b).actions cfg = [a0, a1] := by
          rcases st with ⟨q, j, idx⟩
          rw [binarizeCTM_actions_branch M b hcfg_st hj, ← hsin, ← hswk]
        have hh0 : (binarizeCTM M b).HaltsWithin t (a0.apply cfg) := by
          have h0 : 0 < ((binarizeCTM M b).actions cfg).length := by rw [hact]; simp
          have h := hnext_halt ⟨0, h0⟩
          change (binarizeCTM M b).HaltsWithin t
            ((((binarizeCTM M b).actions cfg)[0]'h0).apply cfg) at h
          simpa only [hact, List.getElem_cons_zero] using h
        have hh1 : (binarizeCTM M b).HaltsWithin t (a1.apply cfg) := by
          have h1 : 1 < ((binarizeCTM M b).actions cfg).length := by rw [hact]; simp
          have h := hnext_halt ⟨1, h1⟩
          change (binarizeCTM M b).HaltsWithin t
            ((((binarizeCTM M b).actions cfg)[1]'h1).apply cfg) at h
          simpa only [hact, List.getElem_cons_succ, List.getElem_cons_zero] using h
        rw [hsum_split, ih v0 hv0 (a0.apply cfg) (hrep.step a0) hh0,
          ih v1 hv1 (a1.apply cfg) (hrep.step a1) hh1]
        rw [MultiTapeCTM.acceptCount, MultiTapeCTM.acceptCount, MultiTapeCTM.acceptCount,
          ← MultiTapeCTM.countP_runList, ← MultiTapeCTM.countP_runList,
          ← MultiTapeCTM.countP_runList,
          MultiTapeCTM.runList_succ _ cfg t st hcfg_st, hact,
          List.flatMap_cons, List.flatMap_singleton, List.countP_append]
      · have hrow : ∀ z : Fin (vertexBound (k := k) B),
            A u z = (edgeWithSymbol (step0TM M b).toMultiTapeNTM B w.length u.val z.val
                w[queryIndex (k := k) B u.val]?).toNat := fun z => by
          simp only [A, accAdj, hne_none, ↓reduceIte, hbr, decide_eq_false hj, Bool.false_eq_true]
        have hsum_single : ∑ z : Fin (vertexBound (k := k) B), A u z * vec z =
            vec ⟨vertexID B v0, vertexID_lt hfv0⟩ := by
          rw [Finset.sum_eq_single ⟨vertexID B v0, vertexID_lt hfv0⟩]
          · rw [hrow, (hedge0 _).2 rfl]; simp
          · intro z _ hz
            have hf : edgeWithSymbol (step0TM M b).toMultiTapeNTM B w.length u.val z.val
                w[queryIndex (k := k) B u.val]? = false :=
              Bool.eq_false_iff.2 (mt (hedge0 z).1 hz)
            rw [hrow, hf]; simp
          · simp
        have hact : (binarizeCTM M b).actions cfg = [a0] := by
          rcases st with ⟨q, j, idx⟩
          rw [binarizeCTM_actions_exec M b hcfg_st hj, ← hsin, ← hswk]
        have hh0 : (binarizeCTM M b).HaltsWithin t (a0.apply cfg) := by
          have h0 : 0 < ((binarizeCTM M b).actions cfg).length := by rw [hact]; simp
          have h := hnext_halt ⟨0, h0⟩
          change (binarizeCTM M b).HaltsWithin t
            ((((binarizeCTM M b).actions cfg)[0]'h0).apply cfg) at h
          simpa only [hact, List.getElem_cons_zero] using h
        rw [hsum_single, ih v0 hv0 (a0.apply cfg) (hrep.step a0) hh0]
        rw [MultiTapeCTM.acceptCount, MultiTapeCTM.acceptCount,
          ← MultiTapeCTM.countP_runList, ← MultiTapeCTM.countP_runList,
          MultiTapeCTM.runList_succ _ cfg t st hcfg_st, hact, List.flatMap_singleton]

/-- One extra step kills every rejecting halted vertex to `0`, so the full (unfiltered) row sum
of `accMat ^ (t + 1)` from `startID` equals `acceptCount t (init w)`. -/
private theorem sum_accMat_pow_succ_eq_acceptCount (M : MultiTapeCTM k Bool State) (b c : ℕ)
    {w : List Bool} {t : ℕ}
    (hs : (binarizeCTM M b).toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1)))
    (hhalt : (binarizeCTM M b).HaltsWithin t (Cfg.init (binarizeCTM M b).initial w)) :
    let B := radix (radixExponent (BinarizeState State b) c) w.length
    let A : Matrix (Fin (vertexBound (k := k) B)) (Fin (vertexBound (k := k) B)) ℕ :=
      fun u z => accAdj M b B w.length u.val z.val w[queryIndex (k := k) B u.val]?
    (∑ z : Fin (vertexBound (k := k) B),
      (A ^ (t + 1)) ⟨startID (binarizeCTM M b).toNTM B, startID_lt (card_succ_lt_radix c w.length)⟩
        z) = (binarizeCTM M b).acceptCount t (Cfg.init (binarizeCTM M b).initial w) := by
  intro B A
  have hg : ∀ (v : FiniteCfg k Bool (BinarizeState State b))
      (hv : Relation.ReflTransGen (binarizeCTM M b).toNTM.ViewStep
        ((binarizeCTM M b).toNTM.initView w) v),
      v.state = none →
      (A *ᵥ (1 : Fin (vertexBound (k := k) B) → ℕ))
        ⟨vertexID B v, vertexID_lt (fits_of_runsInSpace c hs hv)⟩ =
        if v.output = [true] then 1 else 0 := by
    intro v hv hvs
    have hfv := fits_of_runsInSpace c hs hv
    have hw : v.input = w := input_of_reachable hv
    have hc : readRegisters (k := k) B (vertexID B v) .control =
        stateCode (none : Option (BinarizeState State b)) :=
      (congrFun (readRegisters_vertexID hfv) .control).trans (by simp only [registers, hvs])
    have hbad : bad (k := k) (State := BinarizeState State b) B w.length (vertexID B v) = true ↔
        v.output = [true] := by
      have h := bad_vertexID hfv
      rw [hw, hvs] at h
      simpa only [true_and] using h
    change ∑ z : Fin (vertexBound (k := k) B), A ⟨vertexID B v, vertexID_lt hfv⟩ z * 1 = _
    dsimp only [A]
    simp only [mul_one, sum_accAdj_eq_accRowSum, accRowSum, hc, ↓reduceIte]
    cases hb : bad (k := k) (State := BinarizeState State b) B w.length (vertexID B v)
    · have hno : v.output ≠ [true] := fun h => by have := hbad.2 h; rw [hb] at this; cases this
      rw [ite_eq_right Bool.false_ne_true, ite_eq_right hno]
    · rw [ite_eq_left rfl, ite_eq_left (hbad.1 hb)]
  have hmain := accMat_pow_mulVec_eq_acceptCount M b c hs (A *ᵥ 1) hg t
    ((binarizeCTM M b).toNTM.initView w) .refl (Cfg.init (binarizeCTM M b).initial w)
    (MultiTapeNTM.viewRep_init w) hhalt
  have hstart : (⟨vertexID B ((binarizeCTM M b).toNTM.initView w),
      vertexID_lt (fits_of_runsInSpace c hs .refl)⟩ : Fin (vertexBound (k := k) B)) =
      ⟨startID (binarizeCTM M b).toNTM B, startID_lt (card_succ_lt_radix c w.length)⟩ :=
    Fin.ext (vertexID_init _ _ _)
  change ((A ^ t) *ᵥ (A *ᵥ 1)) _ = _ at hmain
  rw [Matrix.mulVec_mulVec, ← pow_succ, hstart] at hmain
  simpa only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one] using hmain

/-! ### 3. Linear-workspace certificates for `accAdj` and `accRowSum` -/

private theorem any_inSpace' {α ι : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    (l : List ι) {f : ι → α → Bool}
    (hf : ∀ i, ComputableInSpace (f i) enc encBool S) :
    ComputableInSpace (fun a => l.any fun i => f i a) enc encBool S := by
  induction l with
  | nil => exact budget_const false
  | cons i l ih => exact budget_boolOr (hf i) ih

private theorem isBranchCode_budget {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    (b : ℕ) {c : α → ℕ} (hc : ComputableInSpace c enc encNat S) :
    ComputableInSpace (fun a => isBranchCode State b (c a)) enc encBool S := by
  refine any_inSpace' (Finset.univ.toList : List (BinarizeState State b)) fun st => ?_
  exact budget_boolAnd (budget_const (decide (st.2.1.val < b)))
    (budget_natEq hc (budget_const (stateCode (some st))))

private theorem hasOutEdge_budget {α Q : Type} [Fintype Q] {enc : α ↪ List Bool} {S : α → ℕ}
    (tm : MultiTapeTM k Bool Q) {B n u : α → ℕ} {sym : α → Option Bool}
    (hB : ComputableInSpace B enc encNat S) (hn : ComputableInSpace n enc encNat S)
    (hu : ComputableInSpace u enc encNat S)
    (hs : ComputableInSpace sym enc (encOption encBool) S) :
    ComputableInSpace (fun a => hasOutEdge tm (B a) (n a) (u a) (sym a)) enc encBool S := by
  have hr := readRegisters_budget (k := k) hB hu
  have hentry (t : Instruction k Q) :=
    let hnxt := nextRegisters_budget hn hr t.2.2.2
    budget_boolAnd (budget_boolAnd (matchesEntry_budget hn hr hs t) (fitsB_budget hB hnxt))
      (valid_budget (k := k) (State := Q) hB hn (pack_inSpace hB hnxt))
  exact budget_boolAnd (valid_budget (k := k) (State := Q) hB hn hu)
    (any_inSpace' (instructions tm.toMultiTapeNTM) hentry)

private theorem accAdj_budget {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    (M : MultiTapeCTM k Bool State) (b : ℕ) {B n u v : α → ℕ} {sym : α → Option Bool}
    (hB : ComputableInSpace B enc encNat S) (hn : ComputableInSpace n enc encNat S)
    (hu : ComputableInSpace u enc encNat S) (hv : ComputableInSpace v enc encNat S)
    (hs : ComputableInSpace sym enc (encOption encBool) S) :
    ComputableInSpace (fun a => accAdj M b (B a) (n a) (u a) (v a) (sym a)) enc encNat S := by
  have hc := readRegisters_budget (k := k) hB hu .control
  have hbad := bad_budget (k := k) (State := BinarizeState State b) hB hn hu
  have h0 := budget_finite (encC := encNat) Bool.toNat
    (edgeWithSymbol_budget (step0TM M b).toMultiTapeNTM hB hn hu hv hs)
  have h1 := budget_finite (encC := encNat) Bool.toNat
    (edgeWithSymbol_budget (step1TM M b).toMultiTapeNTM hB hn hu hv hs)
  have hhalt := budget_ite (budget_boolAnd hbad (budget_natEq hv hu))
    (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0)
  have hrun := budget_ite (isBranchCode_budget (State := State) b hc) (budget_natAdd h0 h1) h0
  simpa only [accAdj, decide_eq_true_eq] using
    budget_ite (budget_natEq hc (budget_const (stateCode (none : Option (BinarizeState State b)))))
      hhalt hrun

private theorem accRowSum_budget {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    (M : MultiTapeCTM k Bool State) (b : ℕ) {B n u : α → ℕ} {sym : α → Option Bool}
    (hB : ComputableInSpace B enc encNat S) (hn : ComputableInSpace n enc encNat S)
    (hu : ComputableInSpace u enc encNat S)
    (hs : ComputableInSpace sym enc (encOption encBool) S) :
    ComputableInSpace (fun a => accRowSum M b (B a) (n a) (u a) (sym a)) enc encNat S := by
  have hc := readRegisters_budget (k := k) hB hu .control
  have hbad := bad_budget (k := k) (State := BinarizeState State b) hB hn hu
  have h0 := budget_finite (encC := encNat) Bool.toNat (hasOutEdge_budget (step0TM M b) hB hn hu hs)
  have h1 := budget_finite (encC := encNat) Bool.toNat (hasOutEdge_budget (step1TM M b) hB hn hu hs)
  have hhalt := budget_ite hbad (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0)
  have hrun := budget_ite (isBranchCode_budget (State := State) b hc) (budget_natAdd h0 h1) h0
  simpa only [accRowSum, decide_eq_true_eq] using
    budget_ite (budget_natEq hc (budget_const (stateCode (none : Option (BinarizeState State b)))))
      hhalt hrun

end AcceptingMatrix

/-! ### 4. Complement-sink combined matrix algebra -/

section CombinedMatrix

/-- Combine two nonnegative matrices `A₁` (`V₁ × V₁`) and `A₂` (`V₂ × V₂`) of row sum at most `2`
into a `(1 + V₁ + V₂ + 1) × (1 + V₁ + V₂ + 1)` matrix with:
- root `0` stepping with weight `1` to `1 + s₁` and `1 + V₁ + s₂`;
- block 1 (`1 .. V₁`) running `A₁`;
- block 2 (`1 + V₁ .. V₁ + V₂`) running `A₂` with slack `2 - rowSum(A₂)` sent to `sink₂`;
- `sink₂ = 1 + V₁ + V₂` self-looping with weight `2`. -/
private def combMat {V₁ V₂ : ℕ} (A₁ : Matrix (Fin V₁) (Fin V₁) ℕ)
    (A₂ : Matrix (Fin V₂) (Fin V₂) ℕ) (s₁ : Fin V₁) (s₂ : Fin V₂) :
    Matrix (Fin (1 + V₁ + V₂ + 1)) (Fin (1 + V₁ + V₂ + 1)) ℕ :=
  fun u v =>
    if u.val = 0 then
      if v.val = 1 + s₁.val ∨ v.val = 1 + V₁ + s₂.val then 1 else 0
    else if hu1 : u.val < 1 + V₁ then
      if hv1 : 1 ≤ v.val ∧ v.val < 1 + V₁ then
        A₁ ⟨u.val - 1, by omega⟩ ⟨v.val - 1, by omega⟩
      else 0
    else if hu2 : u.val < 1 + V₁ + V₂ then
      if hv2 : 1 + V₁ ≤ v.val ∧ v.val < 1 + V₁ + V₂ then
        A₂ ⟨u.val - (1 + V₁), by omega⟩ ⟨v.val - (1 + V₁), by omega⟩
      else if v.val = 1 + V₁ + V₂ then
        2 - ∑ z : Fin V₂, A₂ ⟨u.val - (1 + V₁), by omega⟩ z
      else 0
    else
      if v.val = 1 + V₁ + V₂ then 2 else 0

private def emb1 {V₁ V₂ : ℕ} (u : Fin V₁) : Fin (1 + V₁ + V₂ + 1) :=
  ⟨1 + u.val, by omega⟩

private def emb2 {V₁ V₂ : ℕ} (u : Fin V₂) : Fin (1 + V₁ + V₂ + 1) :=
  ⟨1 + V₁ + u.val, by omega⟩

private def sinkIdx (V₁ V₂ : ℕ) : Fin (1 + V₁ + V₂ + 1) :=
  ⟨1 + V₁ + V₂, by omega⟩

private theorem sum_fin_comb {V₁ V₂ : ℕ} (f : Fin (1 + V₁ + V₂ + 1) → ℕ) :
    (∑ v : Fin (1 + V₁ + V₂ + 1), f v) =
      f ⟨0, by omega⟩ + (∑ v : Fin V₁, f (emb1 v)) +
        (∑ v : Fin V₂, f (emb2 v)) + f (sinkIdx V₁ V₂) := by
  let g (i : ℕ) : ℕ := if hi : i < 1 + V₁ + V₂ + 1 then f ⟨i, hi⟩ else 0
  have hfg : (∑ v : Fin (1 + V₁ + V₂ + 1), f v) = ∑ v : Fin (1 + V₁ + V₂ + 1), g v.val :=
    Finset.sum_congr rfl fun v _ => by dsimp only [g]; rw [dite_eq_left v.isLt]
  rw [hfg, Fin.sum_univ_eq_sum_range g, Finset.sum_range_succ, Finset.sum_range_add,
    Finset.sum_range_add, Finset.sum_range_one]
  have h0 : g 0 = f ⟨0, by omega⟩ := dite_eq_left (by omega)
  have hs : g (1 + V₁ + V₂) = f (sinkIdx V₁ V₂) := dite_eq_left (by omega)
  have h1 : (∑ x ∈ Finset.range V₁, g (1 + x)) = ∑ v : Fin V₁, f (emb1 v) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun v _ => dite_eq_left (by omega)
  have h2 : (∑ x ∈ Finset.range V₂, g (1 + V₁ + x)) = ∑ v : Fin V₂, f (emb2 v) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun v _ => dite_eq_left (by omega)
  rw [h0, hs, h1, h2]

private theorem combMat_zero_zero {V₁ V₂ : ℕ} (A₁ : Matrix (Fin V₁) (Fin V₁) ℕ)
    (A₂ : Matrix (Fin V₂) (Fin V₂) ℕ) (s₁ : Fin V₁) (s₂ : Fin V₂) :
    combMat A₁ A₂ s₁ s₂ ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by
  dsimp only [combMat]; rw [ite_eq_left rfl, ite_eq_right (by omega)]

private theorem combMat_zero_emb1 {V₁ V₂ : ℕ} (A₁ : Matrix (Fin V₁) (Fin V₁) ℕ)
    (A₂ : Matrix (Fin V₂) (Fin V₂) ℕ) (s₁ : Fin V₁) (s₂ : Fin V₂) (v : Fin V₁) :
    combMat A₁ A₂ s₁ s₂ ⟨0, by omega⟩ (emb1 v) = if v = s₁ then 1 else 0 := by
  dsimp only [combMat, emb1]
  rw [ite_eq_left rfl]
  have hv := v.isLt; have hs₁ := s₁.isLt; have hs₂ := s₂.isLt
  by_cases h : v = s₁
  · subst h; rw [ite_eq_left (Or.inl rfl), ite_eq_left rfl]
  · have hne : v.val ≠ s₁.val := fun he => h (Fin.ext he)
    rw [ite_eq_right (by omega), ite_eq_right h]

private theorem combMat_zero_emb2 {V₁ V₂ : ℕ} (A₁ : Matrix (Fin V₁) (Fin V₁) ℕ)
    (A₂ : Matrix (Fin V₂) (Fin V₂) ℕ) (s₁ : Fin V₁) (s₂ : Fin V₂) (v : Fin V₂) :
    combMat A₁ A₂ s₁ s₂ ⟨0, by omega⟩ (emb2 v) = if v = s₂ then 1 else 0 := by
  dsimp only [combMat, emb2]
  rw [ite_eq_left rfl]
  have hv := v.isLt; have hs₁ := s₁.isLt; have hs₂ := s₂.isLt
  by_cases h : v = s₂
  · subst h; rw [ite_eq_left (Or.inr rfl), ite_eq_left rfl]
  · have hne : v.val ≠ s₂.val := fun he => h (Fin.ext he)
    rw [ite_eq_right (by omega), ite_eq_right h]

private theorem combMat_zero_sink {V₁ V₂ : ℕ} (A₁ : Matrix (Fin V₁) (Fin V₁) ℕ)
    (A₂ : Matrix (Fin V₂) (Fin V₂) ℕ) (s₁ : Fin V₁) (s₂ : Fin V₂) :
    combMat A₁ A₂ s₁ s₂ ⟨0, by omega⟩ (sinkIdx V₁ V₂) = 0 := by
  dsimp only [combMat, sinkIdx]
  have hs₁ := s₁.isLt; have hs₂ := s₂.isLt
  rw [ite_eq_left rfl, ite_eq_right (by omega)]

private theorem combMat_emb1_zero {V₁ V₂ : ℕ} (A₁ : Matrix (Fin V₁) (Fin V₁) ℕ)
    (A₂ : Matrix (Fin V₂) (Fin V₂) ℕ) (s₁ : Fin V₁) (s₂ : Fin V₂) (u : Fin V₁) :
    combMat A₁ A₂ s₁ s₂ (emb1 u) ⟨0, by omega⟩ = 0 := by
  dsimp only [combMat, emb1]; have hu := u.isLt
  rw [ite_eq_right (by omega), dite_eq_left (by omega), dite_eq_right (by omega)]

private theorem combMat_emb1_emb1 {V₁ V₂ : ℕ} (A₁ : Matrix (Fin V₁) (Fin V₁) ℕ)
    (A₂ : Matrix (Fin V₂) (Fin V₂) ℕ) (s₁ : Fin V₁) (s₂ : Fin V₂) (u v : Fin V₁) :
    combMat A₁ A₂ s₁ s₂ (emb1 u) (emb1 v) = A₁ u v := by
  dsimp only [combMat, emb1]; have hu := u.isLt; have hv := v.isLt
  rw [ite_eq_right (by omega), dite_eq_left (by omega), dite_eq_left (by omega)]
  congr 1 <;> exact Fin.ext (by simp only; omega)

private theorem combMat_emb1_emb2 {V₁ V₂ : ℕ} (A₁ : Matrix (Fin V₁) (Fin V₁) ℕ)
    (A₂ : Matrix (Fin V₂) (Fin V₂) ℕ) (s₁ : Fin V₁) (s₂ : Fin V₂) (u : Fin V₁) (v : Fin V₂) :
    combMat A₁ A₂ s₁ s₂ (emb1 u) (emb2 v) = 0 := by
  dsimp only [combMat, emb1, emb2]; have hu := u.isLt; have hv := v.isLt
  rw [ite_eq_right (by omega), dite_eq_left (by omega), dite_eq_right (by omega)]

private theorem combMat_emb1_sink {V₁ V₂ : ℕ} (A₁ : Matrix (Fin V₁) (Fin V₁) ℕ)
    (A₂ : Matrix (Fin V₂) (Fin V₂) ℕ) (s₁ : Fin V₁) (s₂ : Fin V₂) (u : Fin V₁) :
    combMat A₁ A₂ s₁ s₂ (emb1 u) (sinkIdx V₁ V₂) = 0 := by
  dsimp only [combMat, emb1, sinkIdx]; have hu := u.isLt
  rw [ite_eq_right (by omega), dite_eq_left (by omega), dite_eq_right (by omega)]

private theorem combMat_emb2_zero {V₁ V₂ : ℕ} (A₁ : Matrix (Fin V₁) (Fin V₁) ℕ)
    (A₂ : Matrix (Fin V₂) (Fin V₂) ℕ) (s₁ : Fin V₁) (s₂ : Fin V₂) (u : Fin V₂) :
    combMat A₁ A₂ s₁ s₂ (emb2 u) ⟨0, by omega⟩ = 0 := by
  dsimp only [combMat, emb2]; have hu := u.isLt
  rw [ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega),
    dite_eq_right (by omega), ite_eq_right (by omega)]

private theorem combMat_emb2_emb1 {V₁ V₂ : ℕ} (A₁ : Matrix (Fin V₁) (Fin V₁) ℕ)
    (A₂ : Matrix (Fin V₂) (Fin V₂) ℕ) (s₁ : Fin V₁) (s₂ : Fin V₂) (u : Fin V₂) (v : Fin V₁) :
    combMat A₁ A₂ s₁ s₂ (emb2 u) (emb1 v) = 0 := by
  dsimp only [combMat, emb2, emb1]; have hu := u.isLt; have hv := v.isLt
  rw [ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega),
    dite_eq_right (by omega), ite_eq_right (by omega)]

private theorem combMat_emb2_emb2 {V₁ V₂ : ℕ} (A₁ : Matrix (Fin V₁) (Fin V₁) ℕ)
    (A₂ : Matrix (Fin V₂) (Fin V₂) ℕ) (s₁ : Fin V₁) (s₂ : Fin V₂) (u v : Fin V₂) :
    combMat A₁ A₂ s₁ s₂ (emb2 u) (emb2 v) = A₂ u v := by
  dsimp only [combMat, emb2]; have hu := u.isLt; have hv := v.isLt
  rw [ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega),
    dite_eq_left (by omega)]
  congr 1 <;> exact Fin.ext (by simp only; omega)

private theorem combMat_emb2_sink {V₁ V₂ : ℕ} (A₁ : Matrix (Fin V₁) (Fin V₁) ℕ)
    (A₂ : Matrix (Fin V₂) (Fin V₂) ℕ) (s₁ : Fin V₁) (s₂ : Fin V₂) (u : Fin V₂) :
    combMat A₁ A₂ s₁ s₂ (emb2 u) (sinkIdx V₁ V₂) = 2 - ∑ z : Fin V₂, A₂ u z := by
  dsimp only [combMat, emb2, sinkIdx]; have hu := u.isLt
  rw [ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega),
    dite_eq_right (by omega), ite_eq_left rfl]
  congr 2; funext z; congr 1; exact Fin.ext (by simp only; omega)

private theorem combMat_sink_zero {V₁ V₂ : ℕ} (A₁ : Matrix (Fin V₁) (Fin V₁) ℕ)
    (A₂ : Matrix (Fin V₂) (Fin V₂) ℕ) (s₁ : Fin V₁) (s₂ : Fin V₂) :
    combMat A₁ A₂ s₁ s₂ (sinkIdx V₁ V₂) ⟨0, by omega⟩ = 0 := by
  dsimp only [combMat, sinkIdx]
  rw [ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    ite_eq_right (by omega)]

private theorem combMat_sink_emb1 {V₁ V₂ : ℕ} (A₁ : Matrix (Fin V₁) (Fin V₁) ℕ)
    (A₂ : Matrix (Fin V₂) (Fin V₂) ℕ) (s₁ : Fin V₁) (s₂ : Fin V₂) (v : Fin V₁) :
    combMat A₁ A₂ s₁ s₂ (sinkIdx V₁ V₂) (emb1 v) = 0 := by
  dsimp only [combMat, sinkIdx, emb1]; have hv := v.isLt
  rw [ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    ite_eq_right (by omega)]

private theorem combMat_sink_emb2 {V₁ V₂ : ℕ} (A₁ : Matrix (Fin V₁) (Fin V₁) ℕ)
    (A₂ : Matrix (Fin V₂) (Fin V₂) ℕ) (s₁ : Fin V₁) (s₂ : Fin V₂) (v : Fin V₂) :
    combMat A₁ A₂ s₁ s₂ (sinkIdx V₁ V₂) (emb2 v) = 0 := by
  dsimp only [combMat, sinkIdx, emb2]; have hv := v.isLt
  rw [ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    ite_eq_right (by omega)]

private theorem combMat_sink_sink {V₁ V₂ : ℕ} (A₁ : Matrix (Fin V₁) (Fin V₁) ℕ)
    (A₂ : Matrix (Fin V₂) (Fin V₂) ℕ) (s₁ : Fin V₁) (s₂ : Fin V₂) :
    combMat A₁ A₂ s₁ s₂ (sinkIdx V₁ V₂) (sinkIdx V₁ V₂) = 2 := by
  dsimp only [combMat, sinkIdx]
  rw [ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_left rfl]

private theorem combMat_row_sum_le {V₁ V₂ : ℕ}
    {A₁ : Matrix (Fin V₁) (Fin V₁) ℕ} {A₂ : Matrix (Fin V₂) (Fin V₂) ℕ}
    (hrow₁ : ∀ u, ∑ v, A₁ u v ≤ 2) (hrow₂ : ∀ u, ∑ v, A₂ u v ≤ 2)
    (s₁ : Fin V₁) (s₂ : Fin V₂) (u : Fin (1 + V₁ + V₂ + 1)) :
    ∑ v : Fin (1 + V₁ + V₂ + 1), combMat A₁ A₂ s₁ s₂ u v ≤ 2 := by
  rw [sum_fin_comb]
  have hu_lt := u.isLt
  by_cases hu0 : u.val = 0
  · have hu : u = ⟨0, by omega⟩ := Fin.ext hu0
    rw [hu]
    simp only [combMat_zero_zero, combMat_zero_emb1, combMat_zero_emb2, combMat_zero_sink,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, zero_add, add_zero, le_rfl]
  · by_cases hu1 : u.val < 1 + V₁
    · have hu : u = emb1 ⟨u.val - 1, by omega⟩ := Fin.ext (by simp only [emb1]; omega)
      rw [hu]
      simp only [combMat_emb1_zero, combMat_emb1_emb1, combMat_emb1_emb2, combMat_emb1_sink,
        Finset.sum_const_zero, zero_add, add_zero]
      exact hrow₁ ⟨u.val - 1, by omega⟩
    · by_cases hu2 : u.val < 1 + V₁ + V₂
      · have hu : u = emb2 ⟨u.val - (1 + V₁), by omega⟩ := Fin.ext (by simp only [emb2]; omega)
        rw [hu]
        simp only [combMat_emb2_zero, combMat_emb2_emb1, combMat_emb2_emb2, combMat_emb2_sink,
          Finset.sum_const_zero, zero_add, add_zero]
        have hr2 := hrow₂ ⟨u.val - (1 + V₁), by omega⟩
        omega
      · have hu : u = sinkIdx V₁ V₂ := Fin.ext (by simp only [sinkIdx]; omega)
        rw [hu]
        simp only [combMat_sink_zero, combMat_sink_emb1, combMat_sink_emb2, combMat_sink_sink,
          Finset.sum_const_zero, zero_add, le_rfl]

/-- Key additive identity for `combMat`: the filtered row sum at horizon `t + 1` satisfies
`filteredSum + ∑ v, (A₂ ^ t) s₂ v = (∑ v, (A₁ ^ t) s₁ v) + 2 ^ t`. -/
private theorem combMat_filtered_pow_eq {V₁ V₂ : ℕ}
    {A₁ : Matrix (Fin V₁) (Fin V₁) ℕ} {A₂ : Matrix (Fin V₂) (Fin V₂) ℕ}
    (hrow₂ : ∀ u, ∑ v, A₂ u v ≤ 2) (s₁ : Fin V₁) (s₂ : Fin V₂) (t : ℕ) :
    let C := combMat A₁ A₂ s₁ s₂
    (∑ v : Fin (1 + V₁ + V₂ + 1),
      if (1 ≤ v.val ∧ v.val < 1 + V₁) ∨ v.val = 1 + V₁ + V₂ then
        (C ^ (t + 1)) ⟨0, by omega⟩ v
      else 0) + (∑ v : Fin V₂, (A₂ ^ t) s₂ v) =
      (∑ v : Fin V₁, (A₁ ^ t) s₁ v) + 2 ^ t := by
  intro C
  have hblock1 : ∀ m (u : Fin V₁),
      (∀ v : Fin V₁, (C ^ m) (emb1 u) (emb1 v) = (A₁ ^ m) u v) ∧
      (C ^ m) (emb1 u) ⟨0, by omega⟩ = 0 ∧
      (∀ v : Fin V₂, (C ^ m) (emb1 u) (emb2 v) = 0) ∧
      (C ^ m) (emb1 u) (sinkIdx V₁ V₂) = 0 := by
    intro m
    induction m with
    | zero =>
      intro u
      have hu := u.isLt
      refine ⟨fun v => ?_, ?_, fun v => ?_, ?_⟩
      · simp only [pow_zero, Matrix.one_apply]
        by_cases h : u = v
        · subst h; simp
        · have hne : emb1 (V₂ := V₂) u ≠ emb1 v := fun he =>
            h (Fin.ext (by have := congrArg Fin.val he; simp only [emb1] at this; omega))
          simp [h, hne]
      · simp only [pow_zero, Matrix.one_apply]
        rw [ite_eq_right fun h => by have := congrArg Fin.val h; simp only [emb1] at this; omega]
      · simp only [pow_zero, Matrix.one_apply]
        rw [ite_eq_right fun h => by
          have := congrArg Fin.val h; simp only [emb1, emb2] at this; omega]
      · simp only [pow_zero, Matrix.one_apply]
        rw [ite_eq_right fun h => by
          have := congrArg Fin.val h; simp only [emb1, sinkIdx] at this; omega]
    | succ m ih =>
      intro u
      have hstep (w : Fin (1 + V₁ + V₂ + 1)) :
          (C ^ (m + 1)) (emb1 u) w = ∑ x : Fin V₁, A₁ u x * (C ^ m) (emb1 x) w := by
        rw [pow_succ', Matrix.mul_apply, sum_fin_comb]
        simp only [C, combMat_emb1_zero, combMat_emb1_emb1, combMat_emb1_emb2, combMat_emb1_sink,
          zero_mul, Finset.sum_const_zero, zero_add, add_zero]
      refine ⟨fun v => ?_, ?_, fun v => ?_, ?_⟩
      · rw [hstep, pow_succ', Matrix.mul_apply]
        exact Finset.sum_congr rfl fun x _ => by rw [(ih x).1 v]
      · rw [hstep]; exact Finset.sum_eq_zero fun x _ => by rw [(ih x).2.1, mul_zero]
      · rw [hstep]; exact Finset.sum_eq_zero fun x _ => by rw [(ih x).2.2.1 v, mul_zero]
      · rw [hstep]; exact Finset.sum_eq_zero fun x _ => by rw [(ih x).2.2.2, mul_zero]
  have hsink : ∀ m,
      (C ^ m) (sinkIdx V₁ V₂) (sinkIdx V₁ V₂) = 2 ^ m ∧
      (∀ v : Fin V₁, (C ^ m) (sinkIdx V₁ V₂) (emb1 v) = 0) ∧
      (∀ v : Fin V₂, (C ^ m) (sinkIdx V₁ V₂) (emb2 v) = 0) := by
    intro m
    induction m with
    | zero =>
      refine ⟨by simp, fun v => ?_, fun v => ?_⟩
      · have hv := v.isLt
        simp only [pow_zero, Matrix.one_apply]
        rw [ite_eq_right fun h => by
          have := congrArg Fin.val h; simp only [sinkIdx, emb1] at this; omega]
      · have hv := v.isLt
        simp only [pow_zero, Matrix.one_apply]
        rw [ite_eq_right fun h => by
          have := congrArg Fin.val h; simp only [sinkIdx, emb2] at this; omega]
    | succ m ih =>
      have hstep (w : Fin (1 + V₁ + V₂ + 1)) :
          (C ^ (m + 1)) (sinkIdx V₁ V₂) w = 2 * (C ^ m) (sinkIdx V₁ V₂) w := by
        rw [pow_succ', Matrix.mul_apply, sum_fin_comb]
        simp only [C, combMat_sink_zero, combMat_sink_emb1, combMat_sink_emb2, combMat_sink_sink,
          zero_mul, Finset.sum_const_zero, zero_add]
      refine ⟨by rw [hstep, ih.1, pow_succ'], fun v => by rw [hstep, ih.2.1 v, mul_zero],
        fun v => by rw [hstep, ih.2.2 v, mul_zero]⟩
  have hblock2 : ∀ m (u : Fin V₂),
      (∀ v : Fin V₁, (C ^ m) (emb2 u) (emb1 v) = 0) ∧
      (∀ v : Fin V₂, (C ^ m) (emb2 u) (emb2 v) = (A₂ ^ m) u v) ∧
      (∑ v : Fin V₂, (A₂ ^ m) u v) + (C ^ m) (emb2 u) (sinkIdx V₁ V₂) = 2 ^ m := by
    intro m
    induction m with
    | zero =>
      intro u
      have hu := u.isLt
      refine ⟨fun v => ?_, fun v => ?_, ?_⟩
      · have hv := v.isLt
        simp only [pow_zero, Matrix.one_apply]
        rw [ite_eq_right fun h => by
          have := congrArg Fin.val h; simp only [emb2, emb1] at this; omega]
      · simp only [pow_zero, Matrix.one_apply]
        by_cases h : u = v
        · subst h; simp
        · have hne : emb2 (V₁ := V₁) u ≠ emb2 v := fun he =>
            h (Fin.ext (by have := congrArg Fin.val he; simp only [emb2] at this; omega))
          simp [h, hne]
      · have hzs : (C ^ 0) (emb2 u) (sinkIdx V₁ V₂) = 0 := by
          simp only [pow_zero, Matrix.one_apply]
          rw [ite_eq_right fun h => by
            have := congrArg Fin.val h; simp only [emb2, sinkIdx] at this; omega]
        rw [hzs, add_zero, pow_zero]
        rw [Finset.sum_eq_single u]
        · simp
        · intro v _ hvu; simp [Matrix.one_apply_ne (Ne.symm hvu)]
        · simp
    | succ m ih =>
      intro u
      have hstep (w : Fin (1 + V₁ + V₂ + 1)) :
          (C ^ (m + 1)) (emb2 u) w =
            (∑ x : Fin V₂, A₂ u x * (C ^ m) (emb2 x) w) +
              (2 - ∑ z : Fin V₂, A₂ u z) * (C ^ m) (sinkIdx V₁ V₂) w := by
        rw [pow_succ', Matrix.mul_apply, sum_fin_comb]
        simp only [C, combMat_emb2_zero, combMat_emb2_emb1, combMat_emb2_emb2, combMat_emb2_sink,
          zero_mul, Finset.sum_const_zero, zero_add]
      refine ⟨fun v => ?_, fun v => ?_, ?_⟩
      · rw [hstep, (hsink m).2.1 v, mul_zero, add_zero]
        exact Finset.sum_eq_zero fun x _ => by rw [(ih x).1 v, mul_zero]
      · rw [hstep, (hsink m).2.2 v, mul_zero, add_zero, pow_succ', Matrix.mul_apply]
        exact Finset.sum_congr rfl fun x _ => by rw [(ih x).2.1 v]
      · have hsumA : ∑ v : Fin V₂, (A₂ ^ (m + 1)) u v =
            ∑ x : Fin V₂, A₂ u x * ∑ v : Fin V₂, (A₂ ^ m) x v := by
          simp_rw [pow_succ', Matrix.mul_apply]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum ..).symm
        rw [hsumA, hstep, (hsink m).1]
        have hcomb : (∑ x : Fin V₂, A₂ u x * ∑ v : Fin V₂, (A₂ ^ m) x v) +
            (∑ x : Fin V₂, A₂ u x * (C ^ m) (emb2 x) (sinkIdx V₁ V₂)) =
            (∑ x : Fin V₂, A₂ u x) * 2 ^ m := by
          rw [← Finset.sum_add_distrib, Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ => by rw [← mul_add, (ih x).2.2]
        have hr2 := hrow₂ u
        rw [← add_assoc, hcomb, ← add_mul, Nat.add_sub_cancel' hr2, pow_succ']
  have hroot (w : Fin (1 + V₁ + V₂ + 1)) :
      (C ^ (t + 1)) ⟨0, by omega⟩ w = (C ^ t) (emb1 s₁) w + (C ^ t) (emb2 s₂) w := by
    rw [pow_succ', Matrix.mul_apply, sum_fin_comb]
    simp only [C, combMat_zero_zero, combMat_zero_emb1, combMat_zero_emb2, combMat_zero_sink,
      zero_mul, zero_add, add_zero, ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  rw [sum_fin_comb]
  have hf0 : (if (1 ≤ (0 : ℕ) ∧ 0 < 1 + V₁) ∨ (0 : ℕ) = 1 + V₁ + V₂ then
      (C ^ (t + 1)) ⟨0, by omega⟩ ⟨0, by omega⟩ else 0) = 0 := by
    rw [ite_eq_right (by omega)]
  have hf2 : ∑ v : Fin V₂, (if (1 ≤ (emb2 (V₁ := V₁) v).val ∧ (emb2 (V₁ := V₁) v).val < 1 + V₁) ∨
      (emb2 (V₁ := V₁) v).val = 1 + V₁ + V₂ then (C ^ (t + 1)) ⟨0, by omega⟩ (emb2 v) else 0) =
      0 := by
    refine Finset.sum_eq_zero fun v _ => ?_
    have hv := v.isLt
    rw [ite_eq_right (by dsimp only [emb2]; omega)]
  have hf1 : ∑ v : Fin V₁, (if (1 ≤ (emb1 (V₂ := V₂) v).val ∧ (emb1 (V₂ := V₂) v).val < 1 + V₁) ∨
      (emb1 (V₂ := V₂) v).val = 1 + V₁ + V₂ then (C ^ (t + 1)) ⟨0, by omega⟩ (emb1 v) else 0) =
      ∑ v : Fin V₁, (A₁ ^ t) s₁ v := by
    refine Finset.sum_congr rfl fun v _ => ?_
    have hv := v.isLt
    rw [ite_eq_left (by dsimp only [emb1]; omega), hroot, (hblock1 t s₁).1 v,
      (hblock2 t s₂).1 v, add_zero]
  have hfs : (if (1 ≤ (sinkIdx V₁ V₂).val ∧ (sinkIdx V₁ V₂).val < 1 + V₁) ∨
      (sinkIdx V₁ V₂).val = 1 + V₁ + V₂ then
      (C ^ (t + 1)) ⟨0, by omega⟩ (sinkIdx V₁ V₂) else 0) =
      (C ^ t) (emb2 s₂) (sinkIdx V₁ V₂) := by
    have hs : (1 ≤ (sinkIdx V₁ V₂).val ∧ (sinkIdx V₁ V₂).val < 1 + V₁) ∨
        (sinkIdx V₁ V₂).val = 1 + V₁ + V₂ := Or.inr rfl
    rw [ite_eq_left hs, hroot, (hblock1 t s₁).2.2.2, zero_add]
  rw [hf0, hf1, hf2, hfs, zero_add, add_zero, add_assoc, add_comm ((C ^ t) (emb2 s₂) _),
    (hblock2 t s₂).2.2]

end CombinedMatrix

/-! ### 5. `PL` uniform `NC²` circuit family -/

section GapLCircuit

variable {k₁ k₂ : ℕ} {S₁ S₂ : Type} [Fintype S₁] [Fintype S₂]
  (M₁ : MultiTapeCTM k₁ Bool S₁) (M₂ : MultiTapeCTM k₂ Bool S₂)
  (b₁ b₂ c₁ c₂ d : ℕ)

private noncomputable abbrev gapRadix1 (n : ℕ) : ℕ :=
  radix (radixExponent (BinarizeState S₁ b₁) c₁) n

private noncomputable abbrev gapRadix2 (n : ℕ) : ℕ :=
  radix (radixExponent (BinarizeState S₂ b₂) c₂) n

private noncomputable abbrev gapV1 (n : ℕ) : ℕ :=
  vertexBound (k := k₁) (gapRadix1 (S₁ := S₁) b₁ c₁ n)

private noncomputable abbrev gapV2 (n : ℕ) : ℕ :=
  vertexBound (k := k₂) (gapRadix2 (S₂ := S₂) b₂ c₂ n)

private noncomputable abbrev gapVerts (n : ℕ) : ℕ :=
  1 + gapV1 (k₁ := k₁) (S₁ := S₁) b₁ c₁ n + gapV2 (k₂ := k₂) (S₂ := S₂) b₂ c₂ n + 1

private noncomputable abbrev gapStart1 (n : ℕ) : ℕ :=
  startID (binarizeCTM M₁ b₁).toNTM (gapRadix1 (S₁ := S₁) b₁ c₁ n)

private noncomputable abbrev gapStart2 (n : ℕ) : ℕ :=
  startID (binarizeCTM M₂ b₂).toNTM (gapRadix2 (S₂ := S₂) b₂ c₂ n)

private abbrev gapHorizon (d n : ℕ) : ℕ :=
  polyClock d n + 2

private theorem gapVerts_pos (n : ℕ) :
    1 ≤ gapVerts (k₁ := k₁) (k₂ := k₂) (S₁ := S₁) (S₂ := S₂) b₁ b₂ c₁ c₂ n := by
  dsimp only [gapVerts]; omega

private theorem gapStart_lt (n : ℕ) :
    0 < gapVerts (k₁ := k₁) (k₂ := k₂) (S₁ := S₁) (S₂ := S₂) b₁ b₂ c₁ c₂ n := by
  dsimp only [gapVerts]; omega

private theorem gapHorizon_pos (d n : ℕ) : 1 ≤ gapHorizon d n := by
  dsimp only [gapHorizon]; omega

/-- Bit `bit ∈ {0, 1}` of an integer entry `cnt ∈ {0, 1, 2}`. -/
private def entryBit (cnt bit : ℕ) : Bool :=
  if bit = 0 then decide (cnt % 2 = 1) else decide (cnt / 2 = 1)

private theorem entryBit_val {cnt : ℕ} (h : cnt ≤ 2) :
    (entryBit cnt 0).toNat + 2 * (entryBit cnt 1).toNat = cnt := by
  have hcases : cnt = 0 ∨ cnt = 1 ∨ cnt = 2 := by omega
  rcases hcases with rfl | rfl | rfl <;> decide

/-- Single-bit depth-1 De Morgan multiplexer reading at most input wire `q`. -/
private def singleBitMux (n q : ℕ) (e0 e1 eNone : Bool) : Op × List ℕ :=
  if q < n then
    if e0 then
      if e1 then (Op.const true, []) else (Op.not, [q])
    else
      if e1 then (Op.or, [q, q]) else (Op.const false, [])
  else
    (Op.const eNone, [])

private theorem singleBitMux_wf (n q : ℕ) (e0 e1 eNone : Bool) :
    (singleBitMux n q e0 e1 eNone).2.length = signature.Arity (singleBitMux n q e0 e1 eNone).1 ∧
      ∀ w ∈ (singleBitMux n q e0 e1 eNone).2, w < n := by
  dsimp only [singleBitMux]
  by_cases hq : q < n
  · rw [ite_eq_left hq]
    cases e0 <;> cases e1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨rfl, fun _ h => by cases h⟩
    · exact ⟨rfl, fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> exact hq⟩
    · exact ⟨rfl, fun w hw => by simp only [List.mem_singleton] at hw; exact hw ▸ hq⟩
    · exact ⟨rfl, fun _ h => by cases h⟩
  · rw [ite_eq_right hq]
    exact ⟨rfl, fun _ h => by cases h⟩

private theorem eval_singleBitMux {n : ℕ} (x : BitString n) (q : ℕ) (f : Option Bool → Bool) :
    baseGateEval x (singleBitMux n q (f (some false)) (f (some true)) (f none)) =
      f (List.ofFn x)[q]? := by
  dsimp only [singleBitMux]
  by_cases hq : q < n
  · rw [ite_eq_left hq]
    have hget : (List.ofFn x)[q]? = some (x ⟨q, hq⟩) := by
      simp only [List.getElem?_ofFn, hq, ↓reduceDIte]
    have hgetD : (List.ofFn x).getD q false = x ⟨q, hq⟩ := by
      rw [List.getD_eq_getElem?_getD, hget, Option.getD_some]
    have hnot : baseGateEval x (Op.not, [q]) = !(x ⟨q, hq⟩) := by
      change (!((List.ofFn x).getD q false)) = !(x ⟨q, hq⟩); rw [hgetD]
    have hor : baseGateEval x (Op.or, [q, q]) = x ⟨q, hq⟩ := by
      change ((List.ofFn x).getD q false || (List.ofFn x).getD q false) = x ⟨q, hq⟩
      rw [hgetD, Bool.or_self]
    rw [hget]
    cases he0 : f (some false) <;> cases he1 : f (some true)
    · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
      cases x ⟨q, hq⟩ <;> [exact he0.symm; exact he1.symm]
    · rw [ite_eq_right Bool.false_ne_true, ite_eq_left rfl, hor]
      cases x ⟨q, hq⟩ <;> [exact he0.symm; exact he1.symm]
    · rw [ite_eq_left rfl, ite_eq_right Bool.false_ne_true, hnot]
      cases x ⟨q, hq⟩ <;> [exact he0.symm; exact he1.symm]
    · rw [ite_eq_left rfl, ite_eq_left rfl]
      cases x ⟨q, hq⟩ <;> [exact he0.symm; exact he1.symm]
  · rw [ite_eq_right hq]
    have hget : (List.ofFn x)[q]? = none :=
      List.getElem?_eq_none (by rw [List.length_ofFn]; omega)
    rw [hget]; rfl

/-- Depth-1 De Morgan gate computing bit `bit ∈ {0, 1}` of entry `(u, v)` of the combined
`(1 + V₁ + V₂ + 1)`-vertex transition matrix, querying at most one input wire. -/
private noncomputable def gapLBaseBitGate (n u v bit : ℕ) : Op × List ℕ :=
  let B₁ := gapRadix1 (S₁ := S₁) b₁ c₁ n
  let B₂ := gapRadix2 (S₂ := S₂) b₂ c₂ n
  let V₁ := gapV1 (k₁ := k₁) (S₁ := S₁) b₁ c₁ n
  let V₂ := gapV2 (k₂ := k₂) (S₂ := S₂) b₂ c₂ n
  let s₁ := gapStart1 M₁ b₁ c₁ n
  let s₂ := gapStart2 M₂ b₂ c₂ n
  if u = 0 then
    let cnt := if v = 1 + s₁ ∨ v = 1 + V₁ + s₂ then 1 else 0
    (Op.const (entryBit cnt bit), [])
  else if u < 1 + V₁ then
    if 1 ≤ v ∧ v < 1 + V₁ then
      singleBitMux n (queryIndex (k := k₁) B₁ (u - 1))
        (entryBit (accAdj M₁ b₁ B₁ n (u - 1) (v - 1) (some false)) bit)
        (entryBit (accAdj M₁ b₁ B₁ n (u - 1) (v - 1) (some true)) bit)
        (entryBit (accAdj M₁ b₁ B₁ n (u - 1) (v - 1) none) bit)
    else
      (Op.const false, [])
  else if u < 1 + V₁ + V₂ then
    let u₂ := u - (1 + V₁)
    let q := queryIndex (k := k₂) B₂ u₂
    if 1 + V₁ ≤ v ∧ v < 1 + V₁ + V₂ then
      let v₂ := v - (1 + V₁)
      singleBitMux n q
        (entryBit (accAdj M₂ b₂ B₂ n u₂ v₂ (some false)) bit)
        (entryBit (accAdj M₂ b₂ B₂ n u₂ v₂ (some true)) bit)
        (entryBit (accAdj M₂ b₂ B₂ n u₂ v₂ none) bit)
    else if v = 1 + V₁ + V₂ then
      singleBitMux n q
        (entryBit (2 - accRowSum M₂ b₂ B₂ n u₂ (some false)) bit)
        (entryBit (2 - accRowSum M₂ b₂ B₂ n u₂ (some true)) bit)
        (entryBit (2 - accRowSum M₂ b₂ B₂ n u₂ none) bit)
    else
      (Op.const false, [])
  else
    let cnt := if v = 1 + V₁ + V₂ then 2 else 0
    (Op.const (entryBit cnt bit), [])

private theorem baseBitGateWf_gapLBaseBitGate (n : ℕ) :
    BaseBitGateWf n
      (gapVerts (k₁ := k₁) (k₂ := k₂) (S₁ := S₁) (S₂ := S₂) b₁ b₂ c₁ c₂ n)
      (gapLBaseBitGate M₁ M₂ b₁ b₂ c₁ c₂ n) := by
  intro u _ v _ bit _
  dsimp only [gapLBaseBitGate]
  by_cases h0 : u = 0
  · rw [ite_eq_left h0]; exact ⟨rfl, fun _ h => by cases h⟩
  · rw [ite_eq_right h0]
    by_cases h1 : u < 1 + gapV1 (k₁ := k₁) (S₁ := S₁) b₁ c₁ n
    · rw [ite_eq_left h1]
      by_cases hv1 : 1 ≤ v ∧ v < 1 + gapV1 (k₁ := k₁) (S₁ := S₁) b₁ c₁ n
      · rw [ite_eq_left hv1]; exact singleBitMux_wf ..
      · rw [ite_eq_right hv1]; exact ⟨rfl, fun _ h => by cases h⟩
    · rw [ite_eq_right h1]
      by_cases h2 :
          u < 1 + gapV1 (k₁ := k₁) (S₁ := S₁) b₁ c₁ n + gapV2 (k₂ := k₂) (S₂ := S₂) b₂ c₂ n
      · rw [ite_eq_left h2]
        by_cases hv2 : 1 + gapV1 (k₁ := k₁) (S₁ := S₁) b₁ c₁ n ≤ v ∧
            v < 1 + gapV1 (k₁ := k₁) (S₁ := S₁) b₁ c₁ n + gapV2 (k₂ := k₂) (S₂ := S₂) b₂ c₂ n
        · rw [ite_eq_left hv2]; exact singleBitMux_wf ..
        · rw [ite_eq_right hv2]
          by_cases hvs :
              v = 1 + gapV1 (k₁ := k₁) (S₁ := S₁) b₁ c₁ n + gapV2 (k₂ := k₂) (S₂ := S₂) b₂ c₂ n
          · rw [ite_eq_left hvs]; exact singleBitMux_wf ..
          · rw [ite_eq_right hvs]; exact ⟨rfl, fun _ h => by cases h⟩
      · rw [ite_eq_right h2]; exact ⟨rfl, fun _ h => by cases h⟩

/-- Target row filter for `IntMatPow.matPowCircuit`: accept block 1 and `sink₂`. -/
private noncomputable def gapLAcceptRow (n v : ℕ) : Bool :=
  let V₁ := gapV1 (k₁ := k₁) (S₁ := S₁) b₁ c₁ n
  let V₂ := gapV2 (k₂ := k₂) (S₂ := S₂) b₂ c₂ n
  decide (1 ≤ v ∧ v < 1 + V₁) || decide (v = 1 + V₁ + V₂)

/-- The `PL` integer matrix-powering De Morgan circuit family on inputs of length `n`. -/
private noncomputable def gapLCircuit (n : ℕ) : Circuit signature n 1 :=
  matPowCircuit n
    (gapVerts (k₁ := k₁) (k₂ := k₂) (S₁ := S₁) (S₂ := S₂) b₁ b₂ c₁ c₂ n)
    (gapHorizon d n)
    (gapLBaseBitGate M₁ M₂ b₁ b₂ c₁ c₂ n)
    (gapLAcceptRow (k₁ := k₁) (k₂ := k₂) (S₁ := S₁) (S₂ := S₂) b₁ b₂ c₁ c₂ n)
    0
    (gapStart_lt (k₁ := k₁) (k₂ := k₂) (S₁ := S₁) (S₂ := S₂) b₁ b₂ c₁ c₂ n)
    (baseBitGateWf_gapLBaseBitGate M₁ M₂ b₁ b₂ c₁ c₂ n)

private theorem eval_gapLCircuit_eq_true_iff {n : ℕ} (x : BitString n)
    (hs₁ : (binarizeCTM M₁ b₁).toNTM.RunsInSpace (List.ofFn x)
      (c₁ * (Nat.log2 (List.ofFn x).length + 1)))
    (hs₂ : (binarizeCTM M₂ b₂).toNTM.RunsInSpace (List.ofFn x)
      (c₂ * (Nat.log2 (List.ofFn x).length + 1)))
    (hh₁ : (binarizeCTM M₁ b₁).HaltsWithin (polyClock d n)
      (Cfg.init (binarizeCTM M₁ b₁).initial (List.ofFn x)))
    (hh₂ : (binarizeCTM M₂ b₂).HaltsWithin (polyClock d n)
      (Cfg.init (binarizeCTM M₂ b₂).initial (List.ofFn x))) :
    (gapLCircuit M₁ M₂ b₁ b₂ c₁ c₂ d n).eval interpretation x 0 = true ↔
      (binarizeCTM M₂ b₂).acceptCount (polyClock d n)
        (Cfg.init (binarizeCTM M₂ b₂).initial (List.ofFn x)) ≤
      (binarizeCTM M₁ b₁).acceptCount (polyClock d n)
        (Cfg.init (binarizeCTM M₁ b₁).initial (List.ofFn x)) := by
  set B₁ := gapRadix1 (S₁ := S₁) b₁ c₁ n
  set B₂ := gapRadix2 (S₂ := S₂) b₂ c₂ n
  set V₁ := gapV1 (k₁ := k₁) (S₁ := S₁) b₁ c₁ n
  set V₂ := gapV2 (k₂ := k₂) (S₂ := S₂) b₂ c₂ n
  set s₁ : Fin V₁ := ⟨gapStart1 M₁ b₁ c₁ n, startID_lt (card_succ_lt_radix c₁ n)⟩
  set s₂ : Fin V₂ := ⟨gapStart2 M₂ b₂ c₂ n, startID_lt (card_succ_lt_radix c₂ n)⟩
  set A₁ : Matrix (Fin V₁) (Fin V₁) ℕ := fun u v =>
    accAdj M₁ b₁ B₁ n u.val v.val (List.ofFn x)[queryIndex (k := k₁) B₁ u.val]?
  set A₂ : Matrix (Fin V₂) (Fin V₂) ℕ := fun u v =>
    accAdj M₂ b₂ B₂ n u.val v.val (List.ofFn x)[queryIndex (k := k₂) B₂ u.val]?
  have hrow₁ : ∀ u : Fin V₁, ∑ v : Fin V₁, A₁ u v ≤ 2 := fun u => by
    change ∑ v : Fin (vertexBound (k := k₁) B₁), _ ≤ 2
    rw [sum_accAdj_eq_accRowSum]; exact accRowSum_le_two ..
  have hrow₂ : ∀ u : Fin V₂, ∑ v : Fin V₂, A₂ u v ≤ 2 := fun u => by
    change ∑ v : Fin (vertexBound (k := k₂) B₂), _ ≤ 2
    rw [sum_accAdj_eq_accRowSum]; exact accRowSum_le_two ..
  have hmat_entry : ∀ u v : Fin (1 + V₁ + V₂ + 1),
      (baseGateEval x (gapLBaseBitGate M₁ M₂ b₁ b₂ c₁ c₂ n u.val v.val 0)).toNat +
        2 * (baseGateEval x (gapLBaseBitGate M₁ M₂ b₁ b₂ c₁ c₂ n u.val v.val 1)).toNat =
      combMat A₁ A₂ s₁ s₂ u v := by
    intro u v
    dsimp only [gapLBaseBitGate, combMat]
    by_cases hu0 : u.val = 0
    · rw [ite_eq_left hu0, ite_eq_left hu0, ite_eq_left hu0]
      have hle : (if v.val = 1 + s₁.val ∨ v.val = 1 + V₁ + s₂.val then 1 else 0) ≤ 2 := by
        split_ifs <;> omega
      exact entryBit_val hle
    · rw [ite_eq_right hu0, ite_eq_right hu0, ite_eq_right hu0]
      by_cases hu1 : u.val < 1 + V₁
      · rw [ite_eq_left hu1, ite_eq_left hu1, dite_eq_left hu1]
        by_cases hv1 : 1 ≤ v.val ∧ v.val < 1 + V₁
        · rw [ite_eq_left hv1, ite_eq_left hv1, dite_eq_left hv1]
          rw [eval_singleBitMux x _ (fun s =>
                entryBit (accAdj M₁ b₁ B₁ n (u.val - 1) (v.val - 1) s) 0),
            eval_singleBitMux x _ (fun s =>
                entryBit (accAdj M₁ b₁ B₁ n (u.val - 1) (v.val - 1) s) 1)]
          exact entryBit_val (accAdj_le_two ..)
        · rw [ite_eq_right hv1, ite_eq_right hv1, dite_eq_right hv1]; rfl
      · rw [ite_eq_right hu1, ite_eq_right hu1, dite_eq_right hu1]
        by_cases hu2 : u.val < 1 + V₁ + V₂
        · rw [ite_eq_left hu2, ite_eq_left hu2, dite_eq_left hu2]
          by_cases hv2 : 1 + V₁ ≤ v.val ∧ v.val < 1 + V₁ + V₂
          · rw [ite_eq_left hv2, ite_eq_left hv2, dite_eq_left hv2]
            rw [eval_singleBitMux x _ (fun s =>
                entryBit (accAdj M₂ b₂ B₂ n (u.val - (1 + V₁)) (v.val - (1 + V₁)) s) 0),
              eval_singleBitMux x _ (fun s =>
                entryBit (accAdj M₂ b₂ B₂ n (u.val - (1 + V₁)) (v.val - (1 + V₁)) s) 1)]
            exact entryBit_val (accAdj_le_two ..)
          · rw [ite_eq_right hv2, ite_eq_right hv2, dite_eq_right hv2]
            by_cases hvs : v.val = 1 + V₁ + V₂
            · rw [ite_eq_left hvs, ite_eq_left hvs, ite_eq_left hvs]
              rw [eval_singleBitMux x _ (fun s =>
                  entryBit (2 - accRowSum M₂ b₂ B₂ n (u.val - (1 + V₁)) s) 0),
                eval_singleBitMux x _ (fun s =>
                  entryBit (2 - accRowSum M₂ b₂ B₂ n (u.val - (1 + V₁)) s) 1),
                entryBit_val (by omega)]
              congr 1
              exact (sum_accAdj_eq_accRowSum M₂ b₂ B₂ n (u.val - (1 + V₁)) _).symm
            · rw [ite_eq_right hvs, ite_eq_right hvs, ite_eq_right hvs]; rfl
        · rw [ite_eq_right hu2, ite_eq_right hu2, dite_eq_right hu2]
          have hle : (if v.val = 1 + V₁ + V₂ then 2 else 0) ≤ 2 := by split_ifs <;> omega
          exact entryBit_val hle
  have hrowC : ∀ u : Fin (1 + V₁ + V₂ + 1),
      ∑ v : Fin (1 + V₁ + V₂ + 1),
        ((baseGateEval x (gapLBaseBitGate M₁ M₂ b₁ b₂ c₁ c₂ n u.val v.val 0)).toNat +
          2 * (baseGateEval x (gapLBaseBitGate M₁ M₂ b₁ b₂ c₁ c₂ n u.val v.val 1)).toNat) ≤ 2 := by
    intro u
    rw [Finset.sum_congr rfl fun v _ => hmat_entry u v]
    exact combMat_row_sum_le hrow₁ hrow₂ s₁ s₂ u
  have hev := eval_matPowCircuit_eq_true_iff n
    (gapVerts (k₁ := k₁) (k₂ := k₂) (S₁ := S₁) (S₂ := S₂) b₁ b₂ c₁ c₂ n)
    (gapHorizon d n) (gapLBaseBitGate M₁ M₂ b₁ b₂ c₁ c₂ n)
    (gapLAcceptRow (k₁ := k₁) (k₂ := k₂) (S₁ := S₁) (S₂ := S₂) b₁ b₂ c₁ c₂ n) 0
    (gapHorizon_pos d n)
    (gapStart_lt (k₁ := k₁) (k₂ := k₂) (S₁ := S₁) (S₂ := S₂) b₁ b₂ c₁ c₂ n)
    (baseBitGateWf_gapLBaseBitGate M₁ M₂ b₁ b₂ c₁ c₂ n) x hrowC
  refine hev.trans ?_
  have hmat_eq : (Matrix.of fun u w : Fin (1 + V₁ + V₂ + 1) =>
      (baseGateEval x (gapLBaseBitGate M₁ M₂ b₁ b₂ c₁ c₂ n u.val w.val 0)).toNat +
        2 * (baseGateEval x (gapLBaseBitGate M₁ M₂ b₁ b₂ c₁ c₂ n u.val w.val 1)).toNat) =
      combMat A₁ A₂ s₁ s₂ := by
    ext u w; exact hmat_entry u w
  have hT_sub : gapHorizon d n - 1 = polyClock d n + 1 := by dsimp only [gapHorizon]; omega
  rw [hmat_eq, hT_sub]
  have hacc_eq : ∀ v : Fin (1 + V₁ + V₂ + 1),
      (gapLAcceptRow (k₁ := k₁) (k₂ := k₂) (S₁ := S₁) (S₂ := S₂) b₁ b₂ c₁ c₂ n v.val = true) ↔
        ((1 ≤ v.val ∧ v.val < 1 + V₁) ∨ v.val = 1 + V₁ + V₂) := fun v => by
    simp only [gapLAcceptRow, Bool.or_eq_true, decide_eq_true_eq]
    rfl
  have hfilt_eq :
      (∑ v : Fin (1 + V₁ + V₂ + 1),
        if gapLAcceptRow (k₁ := k₁) (k₂ := k₂) (S₁ := S₁) (S₂ := S₂) b₁ b₂ c₁ c₂ n v.val then
          (combMat A₁ A₂ s₁ s₂ ^ (polyClock d n + 2)) ⟨0, by omega⟩ v else 0) =
      (∑ v : Fin (1 + V₁ + V₂ + 1),
        if (1 ≤ v.val ∧ v.val < 1 + V₁) ∨ v.val = 1 + V₁ + V₂ then
          (combMat A₁ A₂ s₁ s₂ ^ ((polyClock d n + 1) + 1)) ⟨0, by omega⟩ v else 0) :=
    Finset.sum_congr rfl fun v _ => by simp only [hacc_eq v]
  rw [hfilt_eq]
  have hcomb_id := combMat_filtered_pow_eq (A₁ := A₁) hrow₂ s₁ s₂ (polyClock d n + 1)
  dsimp only at hcomb_id
  have hlen : n = (List.ofFn x).length := (List.length_ofFn (f := x)).symm
  have hsum1 : (∑ v : Fin V₁, (A₁ ^ (polyClock d n + 1)) s₁ v) =
      (binarizeCTM M₁ b₁).acceptCount (polyClock d n)
        (Cfg.init (binarizeCTM M₁ b₁).initial (List.ofFn x)) := by
    have hgen : ∀ (w : List Bool) (m : ℕ) (hm : m = w.length)
        (hsw : (binarizeCTM M₁ b₁).toNTM.RunsInSpace w (c₁ * (Nat.log2 w.length + 1)))
        (hhw : (binarizeCTM M₁ b₁).HaltsWithin (polyClock d m)
          (Cfg.init (binarizeCTM M₁ b₁).initial w)),
        let Bm := gapRadix1 (S₁ := S₁) b₁ c₁ m
        (∑ v : Fin (vertexBound (k := k₁) Bm),
          ((Matrix.of fun u z : Fin (vertexBound (k := k₁) Bm) =>
              accAdj M₁ b₁ Bm m u.val z.val w[queryIndex (k := k₁) Bm u.val]?) ^
            (polyClock d m + 1))
            ⟨startID (binarizeCTM M₁ b₁).toNTM Bm, startID_lt (card_succ_lt_radix c₁ m)⟩ v) =
          (binarizeCTM M₁ b₁).acceptCount (polyClock d m)
            (Cfg.init (binarizeCTM M₁ b₁).initial w) := by
      intro w m hm hsw hhw; subst hm
      exact sum_accMat_pow_succ_eq_acceptCount M₁ b₁ c₁ hsw hhw
    exact hgen (List.ofFn x) n hlen hs₁ hh₁
  have hsum2 : (∑ v : Fin V₂, (A₂ ^ (polyClock d n + 1)) s₂ v) =
      (binarizeCTM M₂ b₂).acceptCount (polyClock d n)
        (Cfg.init (binarizeCTM M₂ b₂).initial (List.ofFn x)) := by
    have hgen : ∀ (w : List Bool) (m : ℕ) (hm : m = w.length)
        (hsw : (binarizeCTM M₂ b₂).toNTM.RunsInSpace w (c₂ * (Nat.log2 w.length + 1)))
        (hhw : (binarizeCTM M₂ b₂).HaltsWithin (polyClock d m)
          (Cfg.init (binarizeCTM M₂ b₂).initial w)),
        let Bm := gapRadix2 (S₂ := S₂) b₂ c₂ m
        (∑ v : Fin (vertexBound (k := k₂) Bm),
          ((Matrix.of fun u z : Fin (vertexBound (k := k₂) Bm) =>
              accAdj M₂ b₂ Bm m u.val z.val w[queryIndex (k := k₂) Bm u.val]?) ^
            (polyClock d m + 1))
            ⟨startID (binarizeCTM M₂ b₂).toNTM Bm, startID_lt (card_succ_lt_radix c₂ m)⟩ v) =
          (binarizeCTM M₂ b₂).acceptCount (polyClock d m)
            (Cfg.init (binarizeCTM M₂ b₂).initial w) := by
      intro w m hm hsw hhw; subst hm
      exact sum_accMat_pow_succ_eq_acceptCount M₂ b₂ c₂ hsw hhw
    exact hgen (List.ofFn x) n hlen hs₂ hh₂
  rw [hsum1, hsum2] at hcomb_id
  omega

private theorem depth_gapLCircuit_le :
    ∃ K : ℕ, ∀ n : ℕ, (gapLCircuit M₁ M₂ b₁ b₂ c₁ c₂ d n).depth ≤ K * (Nat.log 2 n + 1) ^ 2 := by
  set E₁ := radixExponent (BinarizeState S₁ b₁) c₁ * Fintype.card (Register k₁)
  set E₂ := radixExponent (BinarizeState S₂ b₂) c₂ * Fintype.card (Register k₂)
  set E := max E₁ E₂
  set P := max (2 * E + 4) (2 * d + 6)
  refine ⟨(2 * P + 1) * (14 * (2 * P) + 8) + 2, fun n => ?_⟩
  have hd : (gapLCircuit M₁ M₂ b₁ b₂ c₁ c₂ d n).depth ≤
      (Nat.size (gapHorizon d n) + 1) *
        (12 * Nat.size
            (gapVerts (k₁ := k₁) (k₂ := k₂) (S₁ := S₁) (S₂ := S₂) b₁ b₂ c₁ c₂ n *
              (gapHorizon d n + 1)) +
          2 * Nat.size (gapHorizon d n + 1) + 8) + 2 :=
    depth_matPowCircuit_le n
      (gapVerts (k₁ := k₁) (k₂ := k₂) (S₁ := S₁) (S₂ := S₂) b₁ b₂ c₁ c₂ n)
      (gapHorizon d n) (gapLBaseBitGate M₁ M₂ b₁ b₂ c₁ c₂ n)
      (gapLAcceptRow (k₁ := k₁) (k₂ := k₂) (S₁ := S₁) (S₂ := S₂) b₁ b₂ c₁ c₂ n) 0
      (gapStart_lt (k₁ := k₁) (k₂ := k₂) (S₁ := S₁) (S₂ := S₂) b₁ b₂ c₁ c₂ n)
      (baseBitGateWf_gapLBaseBitGate M₁ M₂ b₁ b₂ c₁ c₂ n)
  set L := Nat.log 2 n + 1
  have hL : 1 ≤ L := Nat.succ_pos _
  have hn2 : n + 2 ≤ 2 ^ (L + 1) := by
    have hlt : n < 2 ^ L := Nat.lt_pow_succ_log_self one_lt_two n
    rw [pow_succ']
    have hpos : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    omega
  have hV1_le : gapV1 (k₁ := k₁) (S₁ := S₁) b₁ c₁ n ≤ 2 ^ (E * (L + 1)) := by
    have hEq : gapV1 (k₁ := k₁) (S₁ := S₁) b₁ c₁ n = (n + 2) ^ E₁ := by
      simp only [gapV1, gapRadix1, vertexBound, radix, ← pow_mul, E₁]
    rw [hEq]
    calc (n + 2) ^ E₁ ≤ (n + 2) ^ E := Nat.pow_le_pow_right (by omega) (le_max_left E₁ E₂)
      _ ≤ (2 ^ (L + 1)) ^ E := Nat.pow_le_pow_left hn2 E
      _ = 2 ^ ((L + 1) * E) := (pow_mul 2 (L + 1) E).symm
      _ = 2 ^ (E * (L + 1)) := by rw [Nat.mul_comm]
  have hV2_le : gapV2 (k₂ := k₂) (S₂ := S₂) b₂ c₂ n ≤ 2 ^ (E * (L + 1)) := by
    have hEq : gapV2 (k₂ := k₂) (S₂ := S₂) b₂ c₂ n = (n + 2) ^ E₂ := by
      simp only [gapV2, gapRadix2, vertexBound, radix, ← pow_mul, E₂]
    rw [hEq]
    calc (n + 2) ^ E₂ ≤ (n + 2) ^ E := Nat.pow_le_pow_right (by omega) (le_max_right E₁ E₂)
      _ ≤ (2 ^ (L + 1)) ^ E := Nat.pow_le_pow_left hn2 E
      _ = 2 ^ ((L + 1) * E) := (pow_mul 2 (L + 1) E).symm
      _ = 2 ^ (E * (L + 1)) := by rw [Nat.mul_comm]
  have hV_le : gapVerts (k₁ := k₁) (k₂ := k₂) (S₁ := S₁) (S₂ := S₂) b₁ b₂ c₁ c₂ n ≤
      2 ^ (E * (L + 1) + 2) := by
    have hpos : 1 ≤ 2 ^ (E * (L + 1)) := Nat.one_le_two_pow
    have h4 : 2 ^ (E * (L + 1) + 2) = 4 * 2 ^ (E * (L + 1)) := by ring
    dsimp only [gapVerts]; rw [h4]; omega
  have hT_le : gapHorizon d n + 1 < 2 ^ (d * (L + 1) + 4) := by
    have h2n1 : 2 * (n + 1) ≤ 2 ^ (L + 1) := by
      have hlt : n < 2 ^ L := Nat.lt_pow_succ_log_self one_lt_two n
      rw [pow_succ']; omega
    have hpow : (2 * (n + 1)) ^ d ≤ 2 ^ (d * (L + 1)) := by
      calc (2 * (n + 1)) ^ d ≤ (2 ^ (L + 1)) ^ d := Nat.pow_le_pow_left h2n1 d
        _ = 2 ^ ((L + 1) * d) := (pow_mul 2 (L + 1) d).symm
        _ = 2 ^ (d * (L + 1)) := by rw [Nat.mul_comm]
    have hpos : 1 ≤ 2 ^ (d * (L + 1)) := Nat.one_le_two_pow
    have h16 : 2 ^ (d * (L + 1) + 4) = 16 * 2 ^ (d * (L + 1)) := by ring
    dsimp only [gapHorizon, polyClock]
    rw [h16]; omega
  have hVW_lt :
      gapVerts (k₁ := k₁) (k₂ := k₂) (S₁ := S₁) (S₂ := S₂) b₁ b₂ c₁ c₂ n * (gapHorizon d n + 1) <
        2 ^ (E * (L + 1) + 2 + d * (L + 1) + 4) := by
    calc gapVerts (k₁ := k₁) (k₂ := k₂) (S₁ := S₁) (S₂ := S₂) b₁ b₂ c₁ c₂ n * (gapHorizon d n + 1)
        ≤ 2 ^ (E * (L + 1) + 2) * (gapHorizon d n + 1) := Nat.mul_le_mul_right _ hV_le
      _ < 2 ^ (E * (L + 1) + 2) * 2 ^ (d * (L + 1) + 4) :=
          Nat.mul_lt_mul_of_pos_left hT_le (Nat.two_pow_pos _)
      _ = 2 ^ (E * (L + 1) + 2 + d * (L + 1) + 4) :=
          (pow_add 2 _ _).symm.trans (congrArg (2 ^ ·) (by ring))
  have hszT : Nat.size (gapHorizon d n) ≤ P * L := by
    have h1 : Nat.size (gapHorizon d n) ≤ d * (L + 1) + 4 :=
      Nat.size_le.mpr (lt_trans (Nat.lt_succ_self _) hT_le)
    have hP : 2 * d + 6 ≤ P := le_max_right _ _
    nlinarith
  have hszW : Nat.size (gapHorizon d n + 1) ≤ P * L := by
    have h1 : Nat.size (gapHorizon d n + 1) ≤ d * (L + 1) + 4 := Nat.size_le.mpr hT_le
    have hP : 2 * d + 6 ≤ P := le_max_right _ _
    nlinarith
  have hszVW :
      Nat.size (gapVerts (k₁ := k₁) (k₂ := k₂) (S₁ := S₁) (S₂ := S₂) b₁ b₂ c₁ c₂ n *
        (gapHorizon d n + 1)) ≤ 2 * P * L := by
    have h1 := Nat.size_le.mpr hVW_lt
    have hPE : 2 * E + 4 ≤ P := le_max_left _ _
    have hPd : 2 * d + 6 ≤ P := le_max_right _ _
    nlinarith
  have hL_le_sq : L ≤ L ^ 2 := Nat.le_self_pow (by decide) L
  have h1_le_sq : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L hL
  have hfac1 : Nat.size (gapHorizon d n) + 1 ≤ (2 * P + 1) * L := by nlinarith
  have hfac2 :
      12 * Nat.size (gapVerts (k₁ := k₁) (k₂ := k₂) (S₁ := S₁) (S₂ := S₂) b₁ b₂ c₁ c₂ n *
          (gapHorizon d n + 1)) +
        2 * Nat.size (gapHorizon d n + 1) + 8 ≤ (14 * (2 * P) + 8) * L := by nlinarith
  have hmul := Nat.mul_le_mul hfac1 hfac2
  have hmul_eq : (2 * P + 1) * L * ((14 * (2 * P) + 8) * L) =
      (2 * P + 1) * (14 * (2 * P) + 8) * L ^ 2 := by ring
  rw [hmul_eq] at hmul
  nlinarith

private theorem polynomiallyBounded_gapLTotalGates :
    PolynomiallyBounded fun n =>
      totalGates (gapVerts (k₁ := k₁) (k₂ := k₂) (S₁ := S₁) (S₂ := S₂) b₁ b₂ c₁ c₂ n)
        (gapHorizon d n) := by
  let V : ℕ → ℕ := gapVerts (k₁ := k₁) (k₂ := k₂) (S₁ := S₁) (S₂ := S₂) b₁ b₂ c₁ c₂
  let T : ℕ → ℕ := gapHorizon d
  have hV_poly : PolynomiallyBounded V := by
    have hV_eq : V = fun n =>
        1 + ((n + 2) ^ radixExponent (BinarizeState S₁ b₁) c₁) ^ Fintype.card (Register k₁) +
          ((n + 2) ^ radixExponent (BinarizeState S₂ b₂) c₂) ^ Fintype.card (Register k₂) + 1 := rfl
    rw [hV_eq]; fun_prop
  have hT_poly : PolynomiallyBounded T := by
    have hT_eq : T = fun n => 2 * (2 * (n + 1)) ^ d + 2 := rfl
    rw [hT_eq]; fun_prop
  have hdom : PolynomiallyBounded fun n => 200 * (V n) ^ 3 * (T n + 1) ^ 3 := by fun_prop
  exact hdom.mono_of_le fun n =>
    totalGates_le (gapVerts_pos (k₁ := k₁) (k₂ := k₂) (S₁ := S₁) (S₂ := S₂) b₁ b₂ c₁ c₂ n)

private theorem entryBit_inSpace {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {cnt bit : α → ℕ}
    (hcnt : ComputableInSpace cnt encIn encNat Bs)
    (hbit : ComputableInSpace bit encIn encNat Bs) :
    ComputableInSpace (fun x => entryBit (cnt x) (bit x)) encIn encBool Bs := by
  have h0 := budget_natEq (budget_natMod hcnt (budget_const 2)) (budget_const 1)
  have h1 := budget_natEq (budget_natDiv hcnt (budget_const 2)) (budget_const 1)
  simpa only [entryBit, decide_eq_true_eq] using
    budget_ite (budget_natEq hbit (budget_const 0)) h0 h1

private theorem singleBitMux_inSpace {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {n q : α → ℕ} {e0 e1 eNone : α → Bool}
    (hn : ComputableInSpace n encIn encNat Bs)
    (hq : ComputableInSpace q encIn encNat Bs)
    (he0 : ComputableInSpace e0 encIn encBool Bs)
    (he1 : ComputableInSpace e1 encIn encBool Bs)
    (heNone : ComputableInSpace eNone encIn encBool Bs) :
    ComputableInSpace (fun x => singleBitMux (n x) (q x) (e0 x) (e1 x) (eNone x))
      encIn encGate Bs := by
  have hconst_of (hf : α → Bool) (hhf : ComputableInSpace hf encIn encBool Bs) :
      ComputableInSpace (fun x => (Op.const (hf x), ([] : List ℕ))) encIn encGate Bs :=
    budget_prod (budget_finite (encC := encOp) Op.const hhf)
      (budget_const (encB := encList encNat) [])
  have hq_single : ComputableInSpace (fun x => [q x]) encIn (encList encNat) Bs :=
    (budget_comp_linear (ComputableInSpace.delimit encNat) hq).of_enc_eq fun _ => by
      simp only [encList_cons, encList_nil, List.append_nil, encBits_apply]
  have hnot_q : ComputableInSpace (fun x => (Op.not, [q x])) encIn encGate Bs :=
    budget_prod (budget_const (encB := encOp) Op.not) hq_single
  have hor_q := binaryGate_inSpace .or hq hq
  have hinner := budget_ite he0
    (budget_ite he1 (budget_const (encB := encGate) (Op.const true, [])) hnot_q)
    (budget_ite he1 hor_q (budget_const (encB := encGate) (Op.const false, [])))
  simpa only [singleBitMux, decide_eq_true_eq] using
    budget_ite (budget_natLt hq hn) hinner (hconst_of _ heNone)

private theorem gapLBaseBitGate_inSpace {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {n u v bit : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) (hu : ComputableInSpace u encIn encNat Bs)
    (hv : ComputableInSpace v encIn encNat Bs) (hbit : ComputableInSpace bit encIn encNat Bs) :
    ComputableInSpace (fun x => gapLBaseBitGate M₁ M₂ b₁ b₂ c₁ c₂ (n x) (u x) (v x) (bit x))
      encIn encGate Bs := by
  have hB1 := radix_budget (radixExponent (BinarizeState S₁ b₁) c₁) hn
  have hB2 := radix_budget (radixExponent (BinarizeState S₂ b₂) c₂) hn
  have hV1 := vertexBound_budget (k := k₁) hB1
  have hV2 := vertexBound_budget (k := k₂) hB2
  have hs1 := startID_budget (binarizeCTM M₁ b₁).toNTM hB1
  have hs2 := startID_budget (binarizeCTM M₂ b₂).toNTM hB2
  have h1V1 := budget_natAdd (budget_const 1) hV1
  have h1V1V2 := budget_natAdd h1V1 hV2
  have hconst_of (hf : α → Bool) (hhf : ComputableInSpace hf encIn encBool Bs) :
      ComputableInSpace (fun x => (Op.const (hf x), ([] : List ℕ))) encIn encGate Bs :=
    budget_prod (budget_finite (encC := encOp) Op.const hhf)
      (budget_const (encB := encList encNat) [])
  -- Root row (`u = 0`)
  have hroot_cond := budget_boolOr
    (budget_natEq hv (budget_natAdd (budget_const 1) hs1))
    (budget_natEq hv (budget_natAdd h1V1 hs2))
  have hroot_cnt := budget_ite hroot_cond
    (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0)
  have hroot := hconst_of _ (entryBit_inSpace hroot_cnt hbit)
  -- Block 1 (`1 ≤ u < 1 + V₁`)
  have hu1 := budget_natSub hu (budget_const 1)
  have hv1 := budget_natSub hv (budget_const 1)
  have hq1 := queryIndex_budget (k := k₁) hB1 hu1
  have hblk1_in := singleBitMux_inSpace hn hq1
    (entryBit_inSpace (accAdj_budget M₁ b₁ hB1 hn hu1 hv1
      (budget_const (encB := encOption encBool) (some false))) hbit)
    (entryBit_inSpace (accAdj_budget M₁ b₁ hB1 hn hu1 hv1
      (budget_const (encB := encOption encBool) (some true))) hbit)
    (entryBit_inSpace (accAdj_budget M₁ b₁ hB1 hn hu1 hv1
      (budget_const (encB := encOption encBool) none)) hbit)
  have hblk1 := budget_ite
    (budget_boolAnd (budget_natLe (budget_const 1) hv) (budget_natLt hv h1V1))
    hblk1_in (budget_const (encB := encGate) (Op.const false, []))
  -- Block 2 (`1 + V₁ ≤ u < 1 + V₁ + V₂`)
  have hu2 := budget_natSub hu h1V1
  have hv2 := budget_natSub hv h1V1
  have hq2 := queryIndex_budget (k := k₂) hB2 hu2
  have hblk2_in := singleBitMux_inSpace hn hq2
    (entryBit_inSpace (accAdj_budget M₂ b₂ hB2 hn hu2 hv2
      (budget_const (encB := encOption encBool) (some false))) hbit)
    (entryBit_inSpace (accAdj_budget M₂ b₂ hB2 hn hu2 hv2
      (budget_const (encB := encOption encBool) (some true))) hbit)
    (entryBit_inSpace (accAdj_budget M₂ b₂ hB2 hn hu2 hv2
      (budget_const (encB := encOption encBool) none)) hbit)
  have hblk2_sink := singleBitMux_inSpace hn hq2
    (entryBit_inSpace (budget_natSub (budget_const 2) (accRowSum_budget M₂ b₂ hB2 hn hu2
      (budget_const (encB := encOption encBool) (some false)))) hbit)
    (entryBit_inSpace (budget_natSub (budget_const 2) (accRowSum_budget M₂ b₂ hB2 hn hu2
      (budget_const (encB := encOption encBool) (some true)))) hbit)
    (entryBit_inSpace (budget_natSub (budget_const 2) (accRowSum_budget M₂ b₂ hB2 hn hu2
      (budget_const (encB := encOption encBool) none))) hbit)
  have hblk2 := budget_ite
    (budget_boolAnd (budget_natLe h1V1 hv) (budget_natLt hv h1V1V2))
    hblk2_in
    (budget_ite (budget_natEq hv h1V1V2) hblk2_sink
      (budget_const (encB := encGate) (Op.const false, [])))
  -- Sink row (`u = 1 + V₁ + V₂`)
  have hsink_cnt := budget_ite (budget_natEq hv h1V1V2)
    (budget_const (encB := encNat) 2) (budget_const (encB := encNat) 0)
  have hsink := hconst_of _ (entryBit_inSpace hsink_cnt hbit)
  simpa only [gapLBaseBitGate, gapV1, gapV2, gapRadix1, gapRadix2, gapStart1, gapStart2,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using
    budget_ite (budget_natEq hu (budget_const 0)) hroot
      (budget_ite (budget_natLt hu h1V1) hblk1
        (budget_ite (budget_natLt hu h1V1V2) hblk2 hsink))

private theorem gapLGateCode_inSpace :
    ComputableInSpace
      (fun p : (ℕ × ℕ × ℕ) × Bool =>
        gateCode p.1.2.1
          (gapVerts (k₁ := k₁) (k₂ := k₂) (S₁ := S₁) (S₂ := S₂) b₁ b₂ c₁ c₂ p.1.2.1)
          (gapHorizon d p.1.2.1)
          (gapLBaseBitGate M₁ M₂ b₁ b₂ c₁ c₂ p.1.2.1)
          (gapLAcceptRow (k₁ := k₁) (k₂ := k₂) (S₁ := S₁) (S₂ := S₂) b₁ b₂ c₁ c₂ p.1.2.1)
          0 p.1.2.2)
      WriterSpec.encStepIn encGate (fun p => wBudget p.1) := by
  have hn := fst' encStepIn_pair_inSpace
  have hi := snd' encStepIn_pair_inSpace
  have hB1 := radix_budget (radixExponent (BinarizeState S₁ b₁) c₁) hn
  have hB2 := radix_budget (radixExponent (BinarizeState S₂ b₂) c₂) hn
  have hV1 := vertexBound_budget (k := k₁) hB1
  have hV2 := vertexBound_budget (k := k₂) hB2
  have h1V1 := budget_natAdd (budget_const 1) hV1
  have h1V1V2 := budget_natAdd h1V1 hV2
  have hV := budget_natAdd h1V1V2 (budget_const 1)
  have hT : ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => gapHorizon d p.1.2.1)
      WriterSpec.encStepIn encNat (fun p => wBudget p.1) :=
    budget_natAdd
      (budget_natMul (budget_const 2)
        (budget_natPow (budget_natMul (budget_const 2) (budget_natAdd hn (budget_const 1))) d))
      (budget_const 2)
  have hrem := budget_natSub hi (budget_const 2)
  have hpair := budget_natDiv hrem (budget_const 2)
  have hbase := gapLBaseBitGate_inSpace M₁ M₂ b₁ b₂ c₁ c₂ hn
    (budget_natDiv hpair hV) (budget_natMod hpair hV) (budget_natMod hrem (budget_const 2))
  have hacc : ∀ {j : (ℕ × ℕ × ℕ) × Bool → ℕ},
      ComputableInSpace j WriterSpec.encStepIn encNat (fun p => wBudget p.1) →
      ComputableInSpace
        (fun p => gapLAcceptRow (k₁ := k₁) (k₂ := k₂) (S₁ := S₁) (S₂ := S₂) b₁ b₂ c₁ c₂
          p.1.2.1 (j p))
        WriterSpec.encStepIn encBool (fun p => wBudget p.1) := fun hj =>
    (budget_boolOr (budget_boolAnd (budget_natLe (budget_const 1) hj) (budget_natLt hj h1V1))
      (budget_natEq hj h1V1V2)).of_enc_eq fun _ => rfl
  exact IntMatPow.gateCode_inSpace
    (baseBitGate := gapLBaseBitGate M₁ M₂ b₁ b₂ c₁ c₂)
    (acceptRow := gapLAcceptRow (k₁ := k₁) (k₂ := k₂) (S₁ := S₁) (S₂ := S₂) b₁ b₂ c₁ c₂)
    hn hV hT (budget_const 0) hi hbase hacc

private theorem computableInLogSpace_gapLCircuit :
    ComputableInLogSpace
      (fun n => (⟨n, gapLCircuit M₁ M₂ b₁ b₂ c₁ c₂ d n⟩ : Σ n, Circuit signature n 1))
      encUnary (encCircuit 1) := by
  have hn := fst' encStepIn_pair_inSpace
  have hB1 := radix_budget (radixExponent (BinarizeState S₁ b₁) c₁) hn
  have hB2 := radix_budget (radixExponent (BinarizeState S₂ b₂) c₂) hn
  have hV := budget_natAdd
    (budget_natAdd (budget_natAdd (budget_const 1) (vertexBound_budget (k := k₁) hB1))
      (vertexBound_budget (k := k₂) hB2))
    (budget_const 1)
  have hT : ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => gapHorizon d p.1.2.1)
      WriterSpec.encStepIn encNat (fun p => wBudget p.1) :=
    budget_natAdd
      (budget_natMul (budget_const 2)
        (budget_natPow (budget_natMul (budget_const 2) (budget_natAdd hn (budget_const 1))) d))
      (budget_const 2)
  have hnumG := totalGates_inSpace hV hT
  have houtW := outWire_inSpace hn hV hT
  have hcode : ∀ n, (gapLCircuit M₁ M₂ b₁ b₂ c₁ c₂ d n).code =
      ((List.range (totalGates
          (gapVerts (k₁ := k₁) (k₂ := k₂) (S₁ := S₁) (S₂ := S₂) b₁ b₂ c₁ c₂ n)
          (gapHorizon d n))).map
        (gateCode n
          (gapVerts (k₁ := k₁) (k₂ := k₂) (S₁ := S₁) (S₂ := S₂) b₁ b₂ c₁ c₂ n)
          (gapHorizon d n)
          (gapLBaseBitGate M₁ M₂ b₁ b₂ c₁ c₂ n)
          (gapLAcceptRow (k₁ := k₁) (k₂ := k₂) (S₁ := S₁) (S₂ := S₂) b₁ b₂ c₁ c₂ n) 0),
       [outWire n
          (gapVerts (k₁ := k₁) (k₂ := k₂) (S₁ := S₁) (S₂ := S₂) b₁ b₂ c₁ c₂ n)
          (gapHorizon d n)]) :=
    fun n => code_matPowCircuit n
      (gapVerts (k₁ := k₁) (k₂ := k₂) (S₁ := S₁) (S₂ := S₂) b₁ b₂ c₁ c₂ n)
      (gapHorizon d n)
      (gapLBaseBitGate M₁ M₂ b₁ b₂ c₁ c₂ n)
      (gapLAcceptRow (k₁ := k₁) (k₂ := k₂) (S₁ := S₁) (S₂ := S₂) b₁ b₂ c₁ c₂ n) 0
      (gapStart_lt (k₁ := k₁) (k₂ := k₂) (S₁ := S₁) (S₂ := S₂) b₁ b₂ c₁ c₂ n)
      (baseBitGateWf_gapLBaseBitGate M₁ M₂ b₁ b₂ c₁ c₂ n)
  exact computableInLogSpace_encCircuit (gapLCircuit M₁ M₂ b₁ b₂ c₁ c₂ d)
    (fun n => totalGates
      (gapVerts (k₁ := k₁) (k₂ := k₂) (S₁ := S₁) (S₂ := S₂) b₁ b₂ c₁ c₂ n) (gapHorizon d n))
    (fun n i => gateCode n
      (gapVerts (k₁ := k₁) (k₂ := k₂) (S₁ := S₁) (S₂ := S₂) b₁ b₂ c₁ c₂ n) (gapHorizon d n)
      (gapLBaseBitGate M₁ M₂ b₁ b₂ c₁ c₂ n)
      (gapLAcceptRow (k₁ := k₁) (k₂ := k₂) (S₁ := S₁) (S₂ := S₂) b₁ b₂ c₁ c₂ n) 0 i)
    (fun n => outWire n
      (gapVerts (k₁ := k₁) (k₂ := k₂) (S₁ := S₁) (S₂ := S₂) b₁ b₂ c₁ c₂ n) (gapHorizon d n))
    hcode
    (polynomiallyBounded_gapLTotalGates (k₁ := k₁) (k₂ := k₂) (S₁ := S₁) (S₂ := S₂)
      b₁ b₂ c₁ c₂ d)
    hnumG (gapLGateCode_inSpace M₁ M₂ b₁ b₂ c₁ c₂ d) houtW

end GapLCircuit

/-! ### 6. Main theorems: `PL ⊆ L`-uniform `NC²` and `PL ⊆ DSPACE((log₂ n)²)` -/

private theorem polyClock_mono_exp {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (n : ℕ) :
    polyClock d₁ n ≤ polyClock d₂ n := by
  dsimp only [polyClock]
  exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) hd)

/-- **Unbounded-error probabilistic logspace lies in `L`-uniform `NC²`: `PL ⊆ L`-uniform `NC²`**
[BorodinCookPippenger1983, Section 5], [AllenderOgihara1996, Proposition 3],
[Vollmer1999, Chapter 4]. -/
theorem PL_subset_LUniformNC_two : PL encBits ⊆ LogspaceUniformNC 2 := by
  intro A hA
  classical
  let L : Language Bool := A
  obtain ⟨f₁, hf₁, f₂, hf₂, hiff⟩ := mem_PL_iff_exists_SharpL.1 hA
  have hf₂' : (f₂ + 1) ∈ SharpL encBits := SharpL.add_mem hf₂ SharpL.one_mem
  obtain ⟨k₁, S₁, _, M₁, b₁, c₁, d₁, hM₁⟩ := exists_binarized_polyClock_of_mem_SharpL hf₁
  obtain ⟨k₂, S₂, _, M₂, b₂, c₂, d₂, hM₂⟩ := exists_binarized_polyClock_of_mem_SharpL hf₂'
  let d := max d₁ d₂
  obtain ⟨K, hK⟩ := depth_gapLCircuit_le M₁ M₂ b₁ b₂ c₁ c₂ d
  refine ⟨gapLCircuit M₁ M₂ b₁ b₂ c₁ c₂ d,
    computableInLogSpace_gapLCircuit M₁ M₂ b₁ b₂ c₁ c₂ d, K, fun n => ⟨fun x => ?_, hK n⟩⟩
  funext j
  fin_cases j
  change (gapLCircuit M₁ M₂ b₁ b₂ c₁ c₂ d n).eval interpretation x 0 = L.slice n x
  have hw_len : (List.ofFn x).length = n := List.length_ofFn (f := x)
  obtain ⟨hs₁, hh₁_d1, hc₁_d1⟩ := hM₁ (List.ofFn x)
  obtain ⟨hs₂, hh₂_d2, hc₂_d2⟩ := hM₂ (List.ofFn x)
  rw [hw_len] at hh₁_d1 hc₁_d1 hh₂_d2 hc₂_d2
  have hd1 : polyClock d₁ n ≤ polyClock d n := polyClock_mono_exp (le_max_left d₁ d₂) n
  have hd2 : polyClock d₂ n ≤ polyClock d n := polyClock_mono_exp (le_max_right d₁ d₂) n
  have hh₁ : (binarizeCTM M₁ b₁).HaltsWithin (polyClock d n)
      (Cfg.init (binarizeCTM M₁ b₁).initial (List.ofFn x)) := hh₁_d1.mono hd1
  have hh₂ : (binarizeCTM M₂ b₂).HaltsWithin (polyClock d n)
      (Cfg.init (binarizeCTM M₂ b₂).initial (List.ofFn x)) := hh₂_d2.mono hd2
  have hc₁ : (binarizeCTM M₁ b₁).acceptCount (polyClock d n)
      (Cfg.init (binarizeCTM M₁ b₁).initial (List.ofFn x)) = f₁ (List.ofFn x) :=
    (hh₁_d1.branchCount_eq hd1 _).trans hc₁_d1
  have hc₂ : (binarizeCTM M₂ b₂).acceptCount (polyClock d n)
      (Cfg.init (binarizeCTM M₂ b₂).initial (List.ofFn x)) = f₂ (List.ofFn x) + 1 :=
    (hh₂_d2.branchCount_eq hd2 _).trans hc₂_d2
  rw [Bool.eq_iff_iff, eval_gapLCircuit_eq_true_iff M₁ M₂ b₁ b₂ c₁ c₂ d x hs₁ hs₂ hh₁ hh₂,
    hc₁, hc₂, Language.slice_eq_true_iff]
  have h := hiff (List.ofFn x)
  change (f₂ (List.ofFn x) + 1 ≤ f₁ (List.ofFn x)) ↔ List.ofFn x ∈ A
  rw [h]
  omega

/-- **`PL ⊆ DSPACE((log₂ n)²)`** (Borodin–Cook–Pippenger deterministic space simulation
[BorodinCookPippenger1983, Section 5]). -/
theorem PL_subset_DSPACE_log2_sq : PL encBits ⊆ DSPACE encBits fun n => Nat.log2 n ^ 2 :=
  PL_subset_LUniformNC_two.trans (LogspaceUniformNC_subset_DSPACE_log2_pow (by omega))

end Cslib.Circuits.Boolean
