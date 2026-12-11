/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Reversible
import CslibFrontier.Computability.Machines.Turing.MultiTape.InputAt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
# Lange–McKenzie–Tapp (2000): `RevSPACE(s) = DSPACE(s)`, `RevL = L`, `RevPSPACE = PSPACE`

Formalizes the space-optimal reversible simulation of [LangeMcKenzieTapp2000] directly on the
library's canonical `Turing.MultiTapeTM` and `Cslib.Complexity.DSPACE` / `L` / `PSPACE` models:

* `Cslib.Complexity.RevSPACE_eq_DSPACE`: `RevSPACE enc s = DSPACE enc s` for every `s : ℕ → ℕ`
  (no space-constructibility or `log₂ ≤ s` hypothesis is needed because the machine uses
  reversible iterative deepening on the fence radius `S = 0, 1, 2, …`).
* `Cslib.Complexity.RevL_eq_L`: `RevL enc = L enc`.
* `Cslib.Complexity.RevPSPACE_eq_PSPACE`: `RevPSPACE enc = PSPACE enc`.

## Proof architecture

1. **Boundary-safe halting normal form (`PaddedBdState`, `paddedBoundaryTr`)**: pads any `k`-tape
   decider to `K = k + 1` work tapes and builds the padded boundary-aware transition
   `paddedBoundaryTr`, which tracks the read-only
   input-head boundary zone `bd : Fin 3`, has a fresh zero-in-degree initial state `.init`, and
   enters `.halt ans bd` with zero head movement.
   Its weak boundary invariant `BdWeakQ` is preserved both **forward** and **backward** across
   every locally consistent transition, guaranteeing unconditional `NoInputClamp` on all inputs
   (even inputs on which the original machine diverges).
2. **In-place `2 * K`-work-tape fence layout (`fenceTape S`)**: tapes `0 .. K - 1` store the
   simulated machine's work tapes verbatim at 1 cell per cell; companion marker tapes
   `K .. 2 * K - 1` move in lockstep and mark cell `0` with `some true`, `[-S, S] \ {0}` with
   `some false`, and `z ∉ [-S, S]` with `none`.
3. **Zero-error-state reversible Euler tour (`lmtTM`)**: traverses the finite rooted configuration
   tree `T_S` inside fence `[-S, S]` via a locally bijective single-edge Euler tour controlled by
   two Fredkin swaps (`fromProbe`/`fromUp` and `atChild`/`afterMoveFwd`), paired with a reversible
   `checkInit` / `checkInit⁻¹` subroutine and reversible fence extension `S ↦ S + 1`. Every
   transition satisfies `Turing.MultiTapeTM.IsReversible.of_local` with zero error states.

## Main definitions

* `Cslib.Complexity.RevSPACE`: reversible deterministic space classes.
* `Cslib.Complexity.RevL`: reversible logarithmic space (`RevSPACE Nat.log2`).
* `Cslib.Complexity.RevPSPACE`: reversible polynomial space (`⋃ k, RevSPACE (· ^ k)`).

## Main results

* `Cslib.Complexity.RevSPACE_eq_DSPACE`
* `Cslib.Complexity.RevL_eq_L`
* `Cslib.Complexity.RevPSPACE_eq_PSPACE`

## References

* [K.-J. Lange, P. McKenzie, A. Tapp, *Reversible Space Equals Deterministic Space*, JCSS
  60(2):354–367, 2000][LangeMcKenzieTapp2000]
-/

public section

namespace Cslib.Complexity.LangeMcKenzieTapp

open _root_.Turing _root_.Turing.MultiTapeTM

/-! ### 1. Padding to `k + 1` work tapes and boundary-safe halting normal form -/

section BaseNormalForm

/-- Pad a `k`-tape `MultiTapeTM` to `k + 1` work tapes by appending one untouched blank tape. -/
private noncomputable def padOneTape {k : ℕ} {State : Type*} (M : MultiTapeTM k Bool State) :
    MultiTapeTM (k + 1) Bool State :=
  ofTr M.q₀ fun q inp w =>
    let act := M.tr q inp (fun i => w i.castSucc)
    { inputTape := act.inputTape
      workTapes := Fin.lastCases (none, (0 : SignType)) act.workTapes
      output := act.output
      state := act.state }

private theorem padOneTape_runFrom {k : ℕ} {State : Type*} (M : MultiTapeTM k Bool State)
    (input : List Bool) (n : ℕ) :
    (padOneTape M).runFrom ((padOneTape M).initCfg input) n =
      Cfg.mk (M.runFrom (M.initCfg input) n).state
        (M.runFrom (M.initCfg input) n).inputPos
        (Fin.lastCases (fun _ => none) (M.runFrom (M.initCfg input) n).workTapes)
        (Fin.lastCases 0 (M.runFrom (M.initCfg input) n).workTapePos)
        (M.runFrom (M.initCfg input) n).output := by
  let P := padOneTape M
  induction n with
  | zero =>
    apply Cfg.ext
    · rfl
    · rfl
    · funext i z
      simp only [runFrom, Function.iterate_zero_apply]
      induction i using Fin.lastCases <;> simp [Cfg.init]
    · funext i
      simp only [runFrom, Function.iterate_zero_apply]
      induction i using Fin.lastCases <;> simp [Cfg.init]
    · rfl
  | succ n ih =>
    rw [runFrom, Function.iterate_succ_apply', ← runFrom, ih]
    rw [show M.runFrom (M.initCfg input) (n + 1) = M.step (M.runFrom (M.initCfg input) n) by
      rw [runFrom, Function.iterate_succ_apply', ← runFrom]]
    cases hst : (M.runFrom (M.initCfg input) n).state with
    | none =>
      have hP : P.step (Cfg.mk none (M.runFrom (M.initCfg input) n).inputPos
          (Fin.lastCases (fun _ => none) (M.runFrom (M.initCfg input) n).workTapes)
          (Fin.lastCases 0 (M.runFrom (M.initCfg input) n).workTapePos)
          (M.runFrom (M.initCfg input) n).output) =
          Cfg.mk none (M.runFrom (M.initCfg input) n).inputPos
            (Fin.lastCases (fun _ => none) (M.runFrom (M.initCfg input) n).workTapes)
            (Fin.lastCases 0 (M.runFrom (M.initCfg input) n).workTapePos)
            (M.runFrom (M.initCfg input) n).output := step_of_halt rfl
      have hM : M.step (M.runFrom (M.initCfg input) n) = M.runFrom (M.initCfg input) n := by
        simpa [runFrom] using runFrom_eq_of_halt M _ (Nat.zero_le 1) hst
      rw [hM, hst, hP]
    | some q =>
      rw [step_of_state (q := q) rfl, step_of_state hst]
      have hPtr : ∀ q' inp w, P.tr q' inp w =
          { inputTape := (M.tr q' inp (fun i => w i.castSucc)).inputTape
            workTapes := Fin.lastCases (none, (0 : SignType))
              (M.tr q' inp (fun i => w i.castSucc)).workTapes
            output := (M.tr q' inp (fun i => w i.castSucc)).output
            state := (M.tr q' inp (fun i => w i.castSucc)).state } :=
        fun _ _ _ => tr_ofTr _ _ _ _ _
      rw [hPtr]
      have hin : (Cfg.mk (some q) (M.runFrom (M.initCfg input) n).inputPos
          (Fin.lastCases (fun _ => none) (M.runFrom (M.initCfg input) n).workTapes)
          (Fin.lastCases 0 (M.runFrom (M.initCfg input) n).workTapePos)
          (M.runFrom (M.initCfg input) n).output).inputSymbol =
          (M.runFrom (M.initCfg input) n).inputSymbol := by
        simp only [Cfg.inputSymbol_eq_inputAt]
      have hw : (fun i : Fin k => (Cfg.mk (some q) (M.runFrom (M.initCfg input) n).inputPos
          (Fin.lastCases (fun _ => none) (M.runFrom (M.initCfg input) n).workTapes)
          (Fin.lastCases 0 (M.runFrom (M.initCfg input) n).workTapePos)
          (M.runFrom (M.initCfg input) n).output).workTapeSymbols i.castSucc) =
          (M.runFrom (M.initCfg input) n).workTapeSymbols :=
        funext fun i => by simp only [Cfg.workTapeSymbols, Fin.lastCases_castSucc]
      rw [hin, hw]
      apply Cfg.ext
      · rfl
      · rfl
      · funext i z
        rw [Action.apply_workTapes_eq_ite]
        induction i using Fin.lastCases with
        | last => simp only [Fin.lastCases_last, Option.getD_none, ite_self]
        | cast j =>
          simp only [Fin.lastCases_castSucc]
          rw [Action.apply_workTapes_eq_ite]
      · funext i
        induction i using Fin.lastCases with
        | last => simp [Action.apply_workTapePos]
        | cast j => simp [Action.apply_workTapePos]
      · rfl

private theorem padOneTape_spec {k : ℕ} {State : Type*} (M : MultiTapeTM k Bool State)
    {input out : List Bool} {t s : ℕ} (h : M.ComputesInTimeAndSpace input out t s) :
    (padOneTape M).ComputesInTimeAndSpace input out t (s + 1) := by
  let P := padOneTape M
  have hrun := padOneTape_runFrom M input
  rw [computesInTimeAndSpace_iff_exists_runPath]
  obtain ⟨hM_halt, hM_out⟩ := runFrom_output_eq_of_halted M h
  let p := MultiTapeNTM.RunPath.ofDeterministic P (P.initCfg input) t
  refine ⟨p, rfl, by change (P.runFrom (P.initCfg input) t).state = none; rw [hrun]; exact hM_halt,
    by change (P.runFrom (P.initCfg input) t).output = out; rw [hrun]; exact hM_out, le_rfl, ?_⟩
  let q := MultiTapeNTM.ComputationPath.ofDeterministic M input t
  let S : Fin (k + 1) → Finset ℤ :=
    Fin.lastCases {0} (fun i => MultiTapeNTM.RunPath.visitedByTapeHead q.toRunPath i)
  have hmem : ∀ c ∈ p, ∀ i : Fin (k + 1), c.workTapePos i ∈ S i := by
    rintro _ ⟨idx, rfl⟩ i
    have hidx : p idx = P.runFrom (P.initCfg input) idx.val := rfl
    rw [hidx, hrun]
    induction i using Fin.lastCases with
    | last => simp [S]
    | cast j =>
      simp only [S, Fin.lastCases_castSucc]
      rw [MultiTapeNTM.RunPath.mem_visitedByTapeHead]
      exact ⟨q.toRunPath idx, ⟨idx, rfl⟩, rfl⟩
  have hsp : p.space ≤ ∑ i : Fin (k + 1), (S i).card :=
    MultiTapeNTM.RunPath.space_le_sum_card p hmem
  rw [Fin.sum_univ_castSucc] at hsp
  have hsum : (∑ i : Fin k, (S i.castSucc).card) = q.space := by
    simp only [S, Fin.lastCases_castSucc, MultiTapeNTM.ComputationPath.space,
      MultiTapeNTM.RunPath.space, MultiTapeNTM.RunPath.spaceUsedByTape]
  have hq_le : q.space ≤ s := h.2.2 q
  rw [hsum] at hsp
  simp only [S, Fin.lastCases_last, Finset.card_singleton] at hsp
  omega

/-- Cyclic permutation of `Option Bool` (`none ↦ some true ↦ some false ↦ none`). -/
private def cycleOptBool : Option Bool → Option Bool
  | none => some true
  | some true => some false
  | some false => none

/-- Inverse cyclic permutation (`some true ↦ none ↦ some false ↦ some true`). -/
private def cycleOptBoolInv : Option Bool → Option Bool
  | some true => none
  | none => some false
  | some false => some true

private theorem cycleOptBool_none : cycleOptBool none = some true := rfl

private theorem cycleOptBoolInv_none : cycleOptBoolInv none = some false := rfl

private theorem cycleOptBoolInv_cycleOptBool (x : Option Bool) :
    cycleOptBoolInv (cycleOptBool x) = x := by
  cases x with | none => rfl | some b => cases b <;> rfl

private theorem cycleOptBool_cycleOptBoolInv (x : Option Bool) :
    cycleOptBool (cycleOptBoolInv x) = x := by
  cases x with | none => rfl | some b => cases b <;> rfl

/-- Control state of the boundary-aware padded normal form `paddedBoundaryTM`: tracks the input
boundary zone `bd : Fin 3`, has a fresh zero-in-degree initial state `.init`, and absorbs halting
into `.halt ans bd` with zero head movement. -/
private inductive PaddedBdState (State : Type*) where
  | init
  | run (q : State) (bd : Fin 3) (outTag : Fin 3)
  | checkBd (q : State) (dir : Bool) (outTag : Fin 3)
  | halt (ans : Bool) (bd : Fin 3)
  deriving DecidableEq

private noncomputable instance instFintypePaddedBdState {State : Type*} [Fintype State] :
    Fintype (PaddedBdState State) :=
  Fintype.ofEquiv
    (Unit ⊕ ((State × Fin 3 × Fin 3) ⊕ ((State × Bool × Fin 3) ⊕ (Bool × Fin 3))))
    { toFun := fun
        | .inl () => .init
        | .inr (.inl (q, b, o)) => .run q b o
        | .inr (.inr (.inl (q, d, o))) => .checkBd q d o
        | .inr (.inr (.inr (a, b))) => .halt a b
      invFun := fun
        | .init => .inl ()
        | .run q b o => .inr (.inl (q, b, o))
        | .checkBd q d o => .inr (.inr (.inl (q, d, o)))
        | .halt a b => .inr (.inr (.inr (a, b)))
      left_inv := fun x => by rcases x with ⟨⟩ | ⟨q, b, o⟩ | ⟨q, d, o⟩ | ⟨a, b⟩ <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- Boundary-aware padded transition function simulating `M` on non-empty inputs with zero head
movement on halting and self-looping `.halt ans bd` states. -/
private noncomputable def paddedBoundaryTr {K : ℕ} {State : Type*}
    (M : MultiTapeTM K Bool State) :
    PaddedBdState State → Option Bool → (Fin K → Option Bool) →
      Action K Bool (PaddedBdState State)
  | .init, _, _ =>
    { inputTape := 0, workTapes := fun _ => (none, 0), output := none,
      state := some (.run M.q₀ 1 0) }
  | .run q bd outTag, inp, w =>
    let act := M.tr q inp w
    let out' := stepDecOutTag outTag act.output
    match act.state with
    | none =>
      { inputTape := 0, workTapes := fun _ => (none, 0), output := none,
        state := some (.halt (decide (out' = 1)) bd) }
    | some q' =>
      let d := clampInputMove bd act.inputTape
      let nextSt : PaddedBdState State :=
        if bd = 0 then
          if d = .pos then .run q' 1 out' else .run q' 0 out'
        else if bd = 2 then
          if d = .neg then .run q' 1 out' else .run q' 2 out'
        else
          match d with
          | .zero => .run q' 1 out'
          | .neg => .checkBd q' false out'
          | .pos => .checkBd q' true out'
      { inputTape := d, workTapes := act.workTapes, output := none, state := some nextSt }
  | .checkBd q dir outTag, inp, _ =>
    let bd' : Fin 3 :=
      match inp with
      | some _ => 1
      | none => if dir then 2 else 0
    { inputTape := 0, workTapes := fun _ => (none, 0), output := none,
      state := some (.run q bd' outTag) }
  | .halt ans bd, _, _ =>
    { inputTape := 0, workTapes := fun _ => (none, 0), output := none,
      state := some (.halt ans bd) }

private noncomputable def paddedBoundaryNext {K : ℕ} {State : Type*}
    (M : MultiTapeTM K Bool State) (q : PaddedBdState State) (inp : Option Bool)
    (w : Fin K → Option Bool) : PaddedBdState State :=
  (paddedBoundaryTr M q inp w).state.getD .init

private theorem paddedBoundaryTr_state_eq_some {K : ℕ} {State : Type*}
    (M : MultiTapeTM K Bool State) (q : PaddedBdState State) (inp : Option Bool)
    (w : Fin K → Option Bool) :
    (paddedBoundaryTr M q inp w).state = some (paddedBoundaryNext M q inp w) := by
  cases q with
  | init | checkBd _ _ _ | halt _ _ => rfl
  | run q bd outTag =>
    dsimp only [paddedBoundaryTr, paddedBoundaryNext]
    cases (M.tr q inp w).state <;> rfl

private theorem paddedBoundaryNext_ne_init {K : ℕ} {State : Type*}
    (M : MultiTapeTM K Bool State) (q : PaddedBdState State) (inp : Option Bool)
    (w : Fin K → Option Bool) :
    paddedBoundaryNext M q inp w ≠ .init := by
  cases q with
  | init | checkBd _ _ _ | halt _ _ => simp [paddedBoundaryNext, paddedBoundaryTr]
  | run q bd outTag =>
    dsimp only [paddedBoundaryNext, paddedBoundaryTr]
    cases (M.tr q inp w).state with
    | none => simp
    | some q' =>
      simp only [Option.getD_some]
      by_cases h0 : bd = 0
      · simp only [h0, ↓reduceIte]; split_ifs <;> simp
      · by_cases h2 : bd = 2
        · simp only [h2, ↓reduceIte]; split_ifs <;> simp
        · simp only [h0, h2, ↓reduceIte]
          cases clampInputMove bd (M.tr q inp w).inputTape <;> simp

private noncomputable def paddedBoundaryTM {K : ℕ} {State : Type*}
    (M : MultiTapeTM K Bool State) : MultiTapeTM K Bool (PaddedBdState State) :=
  ofTr .init (paddedBoundaryTr M)

private def PaddedBdInv {State : Type*} {n : ℕ} (q : PaddedBdState State)
    (pos : Fin (n + 2)) : Prop :=
  match q with
  | .init => pos.val = 1
  | .run _ bd _ =>
    (bd = 0 ↔ pos.val = 0) ∧
      (bd = 2 ↔ pos.val = n + 1) ∧
      (bd = 1 ↔ 1 ≤ pos.val ∧ pos.val ≤ n)
  | .checkBd _ _ _ => True
  | .halt _ _ => True

private theorem paddedBdInv_run_posBd {State : Type*} {n : ℕ} (hne : 1 ≤ n)
    (q : State) (pos : Fin (n + 2)) (outTag : Fin 3) :
    PaddedBdInv (PaddedBdState.run q (posBd pos) outTag) pos := by
  have hlt := pos.isLt
  simp only [PaddedBdInv, posBd]
  split_ifs with h0 h2
  · exact ⟨by simp [h0], by omega, by omega⟩
  · exact ⟨by omega, by simp [h2], by omega⟩
  · exact ⟨by omega, by omega, by omega⟩

private theorem paddedBoundaryTM_halt_runFrom {K : ℕ} {State : Type*}
    (M : MultiTapeTM K Bool State) {input : List Bool}
    {c : Cfg K Bool (PaddedBdState State) input} {ans : Bool} {bd : Fin 3}
    (hst : c.state = some (.halt ans bd)) (m : ℕ) :
    (paddedBoundaryTM M).runFrom c m = c := by
  have hstep : (paddedBoundaryTM M).step c = c := by
    rw [step_of_state hst, show (paddedBoundaryTM M).tr _ _ _ = paddedBoundaryTr M _ _ _ from
      tr_ofTr _ _ _ _ _]
    apply Cfg.ext
    · exact hst.symm
    · simp [Action.apply_inputPos, paddedBoundaryTr]
    · funext i z; rw [Action.apply_workTapes_eq_ite]; simp [paddedBoundaryTr]
    · funext i; simp [Action.apply_workTapePos, paddedBoundaryTr]
    · simp [Action.apply_output, paddedBoundaryTr]
  induction m with
  | zero => rfl
  | succ m ih => rw [runFrom, Function.iterate_succ_apply', ← runFrom, ih, hstep]

private theorem paddedBoundaryTM_halt_stay {K : ℕ} {State : Type*}
    (M : MultiTapeTM K Bool State) {input : List Bool}
    {c : Cfg K Bool (PaddedBdState State) input} {ans : Bool} {bd : Fin 3}
    (hst : c.state = some (.halt ans bd)) (m : ℕ) :
    ((paddedBoundaryTM M).runFrom c m).state = c.state :=
  congrArg Cfg.state (paddedBoundaryTM_halt_runFrom M hst m)

private theorem paddedBoundaryTM_step0 {K : ℕ} {State : Type*}
    (M : MultiTapeTM K Bool State) {input : List Bool} (hne : 1 ≤ input.length) :
    let P := paddedBoundaryTM M
    P.step (P.initCfg input) =
      Cfg.mk (some (.run M.q₀ (posBd (⟨1, by omega⟩ : Fin (input.length + 2))) 0))
        ⟨1, by omega⟩ (fun _ _ => none) (fun _ => 0) [] := by
  dsimp only
  let P := paddedBoundaryTM M
  rw [step_of_state (q := .init) rfl, show P.tr .init _ _ = paddedBoundaryTr M .init _ _ from
    tr_ofTr _ _ _ _ _]
  have hbd1 : posBd (⟨1, by omega⟩ : Fin (input.length + 2)) = 1 := by
    unfold posBd
    simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, show (1 : ℕ) ≠ input.length + 1 by omega]
  rw [hbd1]
  apply Cfg.ext <;> rfl

private theorem paddedBoundaryTM_sim_checkBd {K : ℕ} {State : Type*}
    (M : MultiTapeTM K Bool State) {input : List Bool} {cm : Cfg K Bool State input}
    {cb : Cfg K Bool (PaddedBdState State) input} {q q' : State}
    (hcm_st : cm.state = some q)
    (hact_st : (M.tr q cm.inputSymbol cm.workTapeSymbols).state = some q')
    (hbd1 : posBd cm.inputPos = 1)
    (hdir : clampInputMove (posBd cm.inputPos)
        (M.tr q cm.inputSymbol cm.workTapeSymbols).inputTape = .neg ∨
      clampInputMove (posBd cm.inputPos)
        (M.tr q cm.inputSymbol cm.workTapeSymbols).inputTape = .pos)
    (hcb1 : (paddedBoundaryTM M).step cb =
      (paddedBoundaryTr M (.run q (posBd cm.inputPos) (decOutTag cm.output))
        cm.inputSymbol cm.workTapeSymbols).apply cb)
    (hcb1_ip : ((paddedBoundaryTM M).step cb).inputPos = (M.step cm).inputPos)
    (hcb1_wt : ((paddedBoundaryTM M).step cb).workTapes = (M.step cm).workTapes)
    (hcb1_wp : ((paddedBoundaryTM M).step cb).workTapePos = (M.step cm).workTapePos) :
    let P := paddedBoundaryTM M
    let act := M.tr q cm.inputSymbol cm.workTapeSymbols
    let d := clampInputMove (posBd cm.inputPos) act.inputTape
    let out' := stepDecOutTag (decOutTag cm.output) act.output
    (P.step cb).state = some (.checkBd q' (decide (d = .pos)) out') ∧
      (P.step (P.step cb)).inputPos = (M.step cm).inputPos ∧
      (P.step (P.step cb)).workTapes = (M.step cm).workTapes ∧
      (P.step (P.step cb)).workTapePos = (M.step cm).workTapePos ∧
      (P.step (P.step cb)).state =
        some (.run q' (posBd (M.step cm).inputPos) (decOutTag (M.step cm).output)) := by
  let P := paddedBoundaryTM M
  have hcm_step : M.step cm = (M.tr q cm.inputSymbol cm.workTapeSymbols).apply cm :=
    step_of_state hcm_st
  set act := M.tr q cm.inputSymbol cm.workTapeSymbols
  set d := clampInputMove (posBd cm.inputPos) act.inputTape
  have hd_eq_act : d = act.inputTape := by
    simp only [d, clampInputMove, hbd1, show (1 : Fin 3) ≠ 0 by decide,
      show (1 : Fin 3) ≠ 2 by decide, false_and, ↓reduceIte]
  set out' := stepDecOutTag (decOutTag cm.output) act.output
  have hcb1_st : (P.step cb).state = some (.checkBd q' (decide (d = .pos)) out') := by
    have htr_act : paddedBoundaryTr M (.run q (posBd cm.inputPos) (decOutTag cm.output))
        cm.inputSymbol cm.workTapeSymbols =
        { inputTape := d, workTapes := act.workTapes, output := none,
          state := some (.checkBd q' (decide (d = .pos)) out') } := by
      dsimp only [paddedBoundaryTr]
      rw [show M.tr q cm.inputSymbol cm.workTapeSymbols = act from rfl, hact_st]
      have hd_eq : clampInputMove 1 act.inputTape = d := by rw [← hbd1]
      rcases hdir with hd | hd <;> simp [hbd1, hd_eq, hd, out']
    rw [hcb1, htr_act, Action.apply_state]
  have hcb2 : P.step (P.step cb) =
      (paddedBoundaryTr M (.checkBd q' (decide (d = .pos)) out')
        (P.step cb).inputSymbol (P.step cb).workTapeSymbols).apply (P.step cb) := by
    rw [step_of_state hcb1_st]
    exact congrArg (fun a => a.apply (P.step cb)) (tr_ofTr _ _ _ _ _)
  have hout'_eq : out' = decOutTag (M.step cm).output := by
    rw [hcm_step, Action.apply_output, decOutTag_append]
  refine ⟨hcb1_st,
    by rw [hcb2]; simp [paddedBoundaryTr, Action.apply_inputPos, hcb1_ip],
    by rw [hcb2]; exact funext fun i => funext fun z => by
         rw [Action.apply_workTapes_eq_ite]; simp [paddedBoundaryTr, hcb1_wt],
    by rw [hcb2]; exact funext fun i => by
         simp [paddedBoundaryTr, Action.apply_workTapePos, hcb1_wp],
    ?_⟩
  rw [hcb2, ← hout'_eq]
  simp only [paddedBoundaryTr, Action.apply_state, Option.some.injEq]
  rw [Cfg.inputSymbol_eq_inputAt, hcb1_ip, hcm_step, Action.apply_inputPos, hd_eq_act]
  exact congrArg (fun b => PaddedBdState.run q' b out')
    (posBd_after_checkBd cm.inputPos act.inputTape hbd1 (hd_eq_act ▸ hdir))

private theorem paddedBoundaryTM_sim_step {K : ℕ} {State : Type*}
    (M : MultiTapeTM K Bool State) {input : List Bool} (hne : 1 ≤ input.length)
    {cm : Cfg K Bool State input} {q : State} (hcm_st : cm.state = some q)
    {cb : Cfg K Bool (PaddedBdState State) input}
    (hcb_st : cb.state = some (.run q (posBd cm.inputPos) (decOutTag cm.output)))
    (hin_pos : cb.inputPos = cm.inputPos) (hwt : cb.workTapes = cm.workTapes)
    (hwp : cb.workTapePos = cm.workTapePos) :
    let P := paddedBoundaryTM M
    ∃ δ : ℕ, 1 ≤ δ ∧ δ ≤ 2 ∧
      (∀ r, 1 ≤ r → r ≤ δ → ∃ q', (P.runFrom cb r).state = some q' ∧
        PaddedBdInv q' (P.runFrom cb r).inputPos) ∧
      (∀ r, 1 ≤ r → r ≤ δ → ∀ i : Fin K,
        (P.runFrom cb r).workTapePos i = cm.workTapePos i ∨
        (P.runFrom cb r).workTapePos i = (M.step cm).workTapePos i) ∧
      (match (M.step cm).state with
        | some q' =>
          (P.runFrom cb δ).state =
            some (.run q' (posBd (M.step cm).inputPos) (decOutTag (M.step cm).output)) ∧
          (P.runFrom cb δ).inputPos = (M.step cm).inputPos ∧
          (P.runFrom cb δ).workTapes = (M.step cm).workTapes ∧
          (P.runFrom cb δ).workTapePos = (M.step cm).workTapePos
        | none => ∃ bd, (P.runFrom cb δ).state =
            some (.halt (decide (decOutTag (M.step cm).output = 1)) bd)) := by
  let P := paddedBoundaryTM M
  set act := M.tr q cm.inputSymbol cm.workTapeSymbols
  have hcm_step : M.step cm = act.apply cm := step_of_state hcm_st
  have hsym_in : cb.inputSymbol = cm.inputSymbol := by
    rw [Cfg.inputSymbol_eq_inputAt, Cfg.inputSymbol_eq_inputAt, hin_pos]
  have hsym_wk : cb.workTapeSymbols = cm.workTapeSymbols :=
    funext fun i => by simp only [Cfg.workTapeSymbols, hwt, hwp]
  have hcb1 : P.step cb =
      (paddedBoundaryTr M (.run q (posBd cm.inputPos) (decOutTag cm.output))
        cm.inputSymbol cm.workTapeSymbols).apply cb := by
    rw [step_of_state hcb_st, show P.tr _ _ _ = paddedBoundaryTr M _ _ _ from tr_ofTr _ _ _ _ _,
      hsym_in, hsym_wk]
  have hrun1 : P.runFrom cb 1 = P.step cb := by rw [runFrom, Function.iterate_one]
  have hrun2 : P.runFrom cb 2 = P.step (P.step cb) := by
    rw [runFrom, Function.iterate_succ_apply', Function.iterate_one]
  cases hact_st : act.state with
  | none =>
    have hcb1_st : (P.step cb).state =
        some (.halt (decide (decOutTag (M.step cm).output = 1)) (posBd cm.inputPos)) := by
      rw [hcb1, hcm_step, Action.apply_output, decOutTag_append]
      dsimp only [paddedBoundaryTr]
      rw [show M.tr q cm.inputSymbol cm.workTapeSymbols = act from rfl, hact_st]
      rfl
    have hcb1_wp : (P.step cb).workTapePos = cm.workTapePos := by
      rw [hcb1]
      dsimp only [paddedBoundaryTr]
      rw [show M.tr q cm.inputSymbol cm.workTapeSymbols = act from rfl, hact_st]
      exact funext fun i => by simp [Action.apply_workTapePos, hwp]
    refine ⟨1, le_rfl, by omega, fun r h1 h2 => ?_, fun r h1 h2 i => ?_, ?_⟩
    · obtain rfl : r = 1 := by omega
      exact ⟨.halt _ _, hrun1 ▸ hcb1_st, trivial⟩
    · obtain rfl : r = 1 := by omega
      exact Or.inl (hrun1 ▸ congrFun hcb1_wp i)
    · rw [hcm_step, Action.apply_state, hact_st, hrun1]
      exact ⟨posBd cm.inputPos, hcm_step ▸ hcb1_st⟩
  | some q' =>
    set d := clampInputMove (posBd cm.inputPos) act.inputTape
    set out' := stepDecOutTag (decOutTag cm.output) act.output
    have hcb1_ip : (P.step cb).inputPos = (M.step cm).inputPos := by
      rw [hcb1, hcm_step]
      dsimp only [paddedBoundaryTr]
      rw [show M.tr q cm.inputSymbol cm.workTapeSymbols = act from rfl, hact_st]
      simpa only [Action.apply_inputPos, hin_pos] using
        moveInputPos_clampInputMove cm.inputPos act.inputTape hne
    have hcb1_wt : (P.step cb).workTapes = (M.step cm).workTapes := by
      rw [hcb1, hcm_step]
      dsimp only [paddedBoundaryTr]
      rw [show M.tr q cm.inputSymbol cm.workTapeSymbols = act from rfl, hact_st]
      exact funext fun i => funext fun z => by
        rw [Action.apply_workTapes_eq_ite, Action.apply_workTapes_eq_ite, hwt, hwp]
    have hcb1_wp : (P.step cb).workTapePos = (M.step cm).workTapePos := by
      rw [hcb1, hcm_step]
      dsimp only [paddedBoundaryTr]
      rw [show M.tr q cm.inputSymbol cm.workTapeSymbols = act from rfl, hact_st]
      exact funext fun i => by simp only [Action.apply_workTapePos, hwp]
    have hcm1_st : (M.step cm).state = some q' := by rw [hcm_step, Action.apply_state, hact_st]
    have hout'_eq : out' = decOutTag (M.step cm).output := by
      rw [hcm_step, Action.apply_output, decOutTag_append]
    by_cases hneed : posBd cm.inputPos = 1 ∧ (d = .neg ∨ d = .pos)
    · obtain ⟨hcb1_st, hcb2_ip, hcb2_wt, hcb2_wp, hcb2_st⟩ :=
        paddedBoundaryTM_sim_checkBd M hcm_st hact_st hneed.1 hneed.2 hcb1 hcb1_ip hcb1_wt hcb1_wp
      refine ⟨2, by omega, le_rfl, fun r h1 h2 => ?_, fun r h1 h2 i => ?_, ?_⟩
      · rcases show r = 1 ∨ r = 2 by omega with rfl | rfl
        · exact ⟨.checkBd _ _ _, hrun1 ▸ hcb1_st, trivial⟩
        · exact ⟨_, hrun2 ▸ hcb2_st, by rw [hrun2, hcb2_ip]; exact paddedBdInv_run_posBd hne _ _ _⟩
      · rcases show r = 1 ∨ r = 2 by omega with rfl | rfl
        · exact Or.inr (hrun1 ▸ congrFun hcb1_wp i)
        · exact Or.inr (hrun2 ▸ congrFun hcb2_wp i)
      · rw [hcm1_st, hrun2]
        exact ⟨hcb2_st, hcb2_ip, hcb2_wt, hcb2_wp⟩
    · have hcb1_st : (P.step cb).state =
          some (.run q' (posBd (M.step cm).inputPos) (decOutTag (M.step cm).output)) := by
        rw [hcb1, ← hout'_eq]
        dsimp only [paddedBoundaryTr]
        rw [show M.tr q cm.inputSymbol cm.workTapeSymbols = act from rfl, hact_st,
          Action.apply_state, hcm_step, Action.apply_inputPos]
        exact congrArg some (bdNext_direct hne cm.inputPos act.inputTape
          (fun bd => PaddedBdState.run q' bd out') (fun dir => .checkBd q' dir out') hneed)
      refine ⟨1, le_rfl, by omega, fun r h1 h2 => ?_, fun r h1 h2 i => ?_, ?_⟩
      · obtain rfl : r = 1 := by omega
        exact ⟨_, hrun1 ▸ hcb1_st, by rw [hrun1, hcb1_ip]; exact paddedBdInv_run_posBd hne _ _ _⟩
      · obtain rfl : r = 1 := by omega
        exact Or.inr (hrun1 ▸ congrFun hcb1_wp i)
      · rw [hcm1_st, hrun1]
        exact ⟨hcb1_st, hcb1_ip, hcb1_wt, hcb1_wp⟩

private theorem paddedBoundaryTM_sim_nonempty {K : ℕ} {State : Type*}
    (M : MultiTapeTM K Bool State) {input : List Bool} (hne : 1 ≤ input.length) :
    ∀ u : ℕ, ∃ τ : ℕ, τ ≤ 2 * u ∧
      let cm := M.runFrom (M.initCfg input) u
      let P := paddedBoundaryTM M
      let cb := P.runFrom (P.step (P.initCfg input)) τ
      (∀ r ≤ τ, ∃ q, (P.runFrom (P.step (P.initCfg input)) r).state = some q ∧
        PaddedBdInv q (P.runFrom (P.step (P.initCfg input)) r).inputPos) ∧
      (∀ r ≤ τ, ∀ i : Fin K, ∃ j ≤ u,
        (P.runFrom (P.step (P.initCfg input)) r).workTapePos i =
          (M.runFrom (M.initCfg input) j).workTapePos i) ∧
      (match cm.state with
        | some q =>
          cb.state = some (.run q (posBd cm.inputPos) (decOutTag cm.output)) ∧
          cb.inputPos = cm.inputPos ∧ cb.workTapes = cm.workTapes ∧
          cb.workTapePos = cm.workTapePos
        | none => ∃ bd, cb.state = some (.halt (decide (decOutTag cm.output = 1)) bd)) := by
  let P := paddedBoundaryTM M
  have hstep0 := paddedBoundaryTM_step0 M hne
  intro u
  induction u with
  | zero =>
    refine ⟨0, Nat.zero_le _, fun r hr => ?_, fun r hr i => ?_, ?_⟩
    · obtain rfl : r = 0 := Nat.le_zero.mp hr
      simp only [runFrom, Function.iterate_zero_apply, hstep0]
      exact ⟨_, rfl, paddedBdInv_run_posBd hne M.q₀ ⟨1, by omega⟩ 0⟩
    · obtain rfl : r = 0 := Nat.le_zero.mp hr
      simp only [runFrom, Function.iterate_zero_apply, hstep0]
      exact ⟨0, le_rfl, rfl⟩
    · simp only [runFrom, Function.iterate_zero_apply, hstep0]
      exact ⟨rfl, rfl, rfl, rfl⟩
  | succ u ih =>
    obtain ⟨τ, hτ_le, hlive, hvis, hmatch⟩ := ih
    set cm := M.runFrom (M.initCfg input) u
    set cb := P.runFrom (P.step (P.initCfg input)) τ
    have hcm_succ : M.runFrom (M.initCfg input) (u + 1) = M.step cm := by
      rw [runFrom, Function.iterate_succ_apply']
      rfl
    cases hcm_st : cm.state with
    | none =>
      rw [hcm_st] at hmatch
      refine ⟨τ, by omega, hlive,
        fun r hr i => let ⟨j, hj, hp⟩ := hvis r hr i; ⟨j, by omega, hp⟩, ?_⟩
      rw [hcm_succ, step_of_halt hcm_st, hcm_st]
      exact hmatch
    | some q =>
      rw [hcm_st] at hmatch
      obtain ⟨hcb_st, hin_pos, hwt, hwp⟩ := hmatch
      obtain ⟨δ, hδ1, hδ2, hlive_δ, hvis_δ, hmatch_δ⟩ :=
        paddedBoundaryTM_sim_step M hne hcm_st hcb_st hin_pos hwt hwp
      refine ⟨τ + δ, by omega, fun r hr => ?_, fun r hr i => ?_, ?_⟩
      · by_cases hrτ : r ≤ τ
        · exact hlive r hrτ
        · rw [show r = τ + (r - τ) by omega, runFrom_add]
          exact hlive_δ (r - τ) (by omega) (by omega)
      · by_cases hrτ : r ≤ τ
        · obtain ⟨j, hj, hp⟩ := hvis r hrτ i
          exact ⟨j, by omega, hp⟩
        · rw [show r = τ + (r - τ) by omega, runFrom_add]
          rcases hvis_δ (r - τ) (by omega) (by omega) i with hp | hp
          · exact ⟨u, by omega, hp⟩
          · exact ⟨u + 1, le_rfl, by rw [hcm_succ]; exact hp⟩
      · rw [hcm_succ, runFrom_add]
        exact hmatch_δ

private theorem paddedBoundaryTM_sim_M {K : ℕ} {State : Type*}
    (M : MultiTapeTM K Bool State) {input : List Bool} {b : Bool} {t s : ℕ}
    (hne : 1 ≤ input.length) (hM : M.ComputesInTimeAndSpace input [b] t s) :
    let P := paddedBoundaryTM M
    (∀ T, ∃ q, (P.runFrom (P.initCfg input) T).state = some q ∧
      PaddedBdInv q (P.runFrom (P.initCfg input) T).inputPos) ∧
    (∀ T (i : Fin K), ∃ j ≤ t,
      (P.runFrom (P.initCfg input) T).workTapePos i =
        (M.runFrom (M.initCfg input) j).workTapePos i) ∧
    (∀ T, 2 * t + 2 ≤ T → ∃ bd, (P.runFrom (P.initCfg input) T).state = some (.halt b bd)) := by
  let P := paddedBoundaryTM M
  obtain ⟨τ, hτ_le, hlive, hvis, hmatch⟩ := paddedBoundaryTM_sim_nonempty M hne t
  obtain ⟨hcm_halt, hcm_out⟩ := runFrom_output_eq_of_halted M hM
  have htag : decide (decOutTag (M.runFrom (M.initCfg input) t).output = 1) = b := by
    rw [hcm_out]; cases b <;> decide
  simp only [Cfg.Halted] at hcm_halt
  rw [hcm_halt, htag] at hmatch
  obtain ⟨bdH, hbdH⟩ := hmatch
  have hrun_shift (r : ℕ) : P.runFrom (P.initCfg input) (r + 1) =
      P.runFrom (P.step (P.initCfg input)) r := by
    rw [runFrom, Function.iterate_succ_apply]; rfl
  have hhalt_at : (P.runFrom (P.initCfg input) (τ + 1)).state = some (.halt b bdH) := by
    rw [hrun_shift]; exact hbdH
  have hafter : ∀ T, τ + 1 ≤ T →
      P.runFrom (P.initCfg input) T = P.runFrom (P.initCfg input) (τ + 1) := by
    intro T hT
    rw [show T = (τ + 1) + (T - (τ + 1)) by omega, runFrom_add]
    exact paddedBoundaryTM_halt_runFrom M hhalt_at (T - (τ + 1))
  refine ⟨fun T => ?_, fun T i => ?_, fun T hT => ?_⟩
  · rcases T with _ | r
    · exact ⟨.init, rfl, rfl⟩
    · by_cases hr : r ≤ τ
      · rw [hrun_shift]; exact hlive r hr
      · rw [hafter (r + 1) (by omega)]
        exact ⟨.halt b bdH, hhalt_at, trivial⟩
  · rcases T with _ | r
    · exact ⟨0, Nat.zero_le t, rfl⟩
    · by_cases hr : r ≤ τ
      · rw [hrun_shift]; exact hvis r hr i
      · rw [hafter (r + 1) (by omega), hrun_shift]
        exact hvis τ le_rfl i
  · exact ⟨bdH, by rw [hafter T (by omega)]; exact hhalt_at⟩

/-- Local input-symbol consistency predicate for transitions of `PaddedBdState` on non-empty inputs
(`1 ≤ input.length`). `.halt` has no outgoing transitions (`False`). -/
private def lmtInpOk {State : Type} : PaddedBdState State → Option Bool → Bool
  | .init, inp => inp.isSome
  | .run _ bd _, inp => if bd = 1 then inp.isSome else inp.isNone
  | .checkBd _ _ _, _ => true
  | .halt _ _, _ => false

/-- Weak boundary invariant on `inputPos` for `1 ≤ input.length`, preserved both forward and
backward across every locally consistent transition. -/
private def BdWeakQ {State : Type} {n : ℕ} (q : PaddedBdState State) (pos : Fin (n + 2)) : Prop :=
  match q with
  | .init => 1 ≤ pos.val ∧ pos.val ≤ n
  | .run _ bd _ =>
    if bd = 0 then pos.val = 0
    else if bd = 2 then pos.val = n + 1
    else 1 ≤ pos.val ∧ pos.val ≤ n
  | .checkBd _ dir _ => if dir then 1 ≤ pos.val else pos.val ≤ n
  | .halt _ bd =>
    if bd = 0 then pos.val = 0
    else if bd = 2 then pos.val = n + 1
    else 1 ≤ pos.val ∧ pos.val ≤ n

/-- Valid local transition record `(q, inp, w)` with `lmtInpOk q inp = true`. -/
private abbrev LmtStep (K : ℕ) (State : Type) :=
  { r : PaddedBdState State × Option Bool × (Fin K → Option Bool) // lmtInpOk r.1 r.2.1 = true }

private noncomputable def lmtPostWork {K : ℕ} {State : Type} (M : MultiTapeTM K Bool State)
    (r : LmtStep K State) (i : Fin K) : Option Bool :=
  ((paddedBoundaryTr M r.val.1 r.val.2.1 r.val.2.2).workTapes i).1.getD (r.val.2.2 i)

private noncomputable def lmtStepNext {K : ℕ} {State : Type} (M : MultiTapeTM K Bool State)
    (r : LmtStep K State) : PaddedBdState State :=
  paddedBoundaryNext M r.val.1 r.val.2.1 r.val.2.2

private theorem bdWeakQ_forward_wall {State : Type} {n : ℕ} (hne : 1 ≤ n)
    {q' : State} {bd out' : Fin 3} {dAct : SignType} {pos : Fin (n + 2)}
    (hwk : if bd = 0 then pos.val = 0 else if bd = 2 then pos.val = n + 1
      else 1 ≤ pos.val ∧ pos.val ≤ n)
    (isRight : Bool) (hbd : bd = if isRight then 2 else 0) :
    let d := clampInputMove bd dAct
    ((pos.val = 0 → d ≠ .neg) ∧ (pos.val = n + 1 → d ≠ .pos)) ∧
    BdWeakQ (if bd = 0 then
        if d = .pos then PaddedBdState.run q' 1 out' else .run q' 0 out'
      else if bd = 2 then
        if d = .neg then .run q' 1 out' else .run q' 2 out'
      else match d with
        | .zero => .run q' 1 out'
        | .neg => .checkBd q' false out'
        | .pos => .checkBd q' true out')
      (moveInputPos pos d) := by
  have hlt := pos.isLt
  have hval := val_moveInputPos_eq pos (clampInputMove bd dAct)
  let dLeave : SignType := if isRight then .neg else .pos
  by_cases hlv : dAct = dLeave
  · have hd : clampInputMove bd dAct = dLeave := by
      rw [hbd, hlv, clampInputMove]; cases isRight <;> decide
    rw [hd] at hval ⊢
    cases isRight
    · simp only [Bool.false_eq_true, ↓reduceIte] at hbd
      simp only [hbd, dLeave, Bool.false_eq_true, ↓reduceIte, SignType.cast] at hwk hval ⊢
      refine ⟨⟨fun _ => by decide, fun hp => by omega⟩, ?_⟩
      simp only [BdWeakQ, show (1 : Fin 3) ≠ 0 by decide,
        show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte]
      omega
    · simp only [↓reduceIte] at hbd
      simp only [hbd, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte,
        dLeave, SignType.cast] at hwk hval ⊢
      refine ⟨⟨fun hp => by omega, fun _ => by decide⟩, ?_⟩
      simp only [BdWeakQ, show (1 : Fin 3) ≠ 0 by decide,
        show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte]
      omega
  · have hd : clampInputMove bd dAct = 0 := by
      rw [hbd, clampInputMove]
      cases isRight <;> cases dAct <;> first | exact absurd rfl hlv | rfl
    rw [hd]
    refine ⟨⟨fun _ => by decide, fun _ => by decide⟩, ?_⟩
    rw [moveInputPos_zero]
    cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte] at hbd <;>
      simpa only [hbd, show (2 : Fin 3) ≠ 0 by decide, show (0 : SignType) ≠ .pos by decide,
        show (0 : SignType) ≠ .neg by decide, ↓reduceIte, BdWeakQ] using hwk

/-- Forward boundary safety: `BdWeakQ` implies no input clamping and is preserved by
`paddedBoundaryTr`. -/
private theorem bdWeakQ_forward {K : ℕ} {State : Type} (M : MultiTapeTM K Bool State)
    {input : List Bool} (hne : 1 ≤ input.length)
    {q : PaddedBdState State} {pos : Fin (input.length + 2)} {w : Fin K → Option Bool}
    (hwk : BdWeakQ q pos) (hok : lmtInpOk q (inputAt input pos.val) = true) :
    let d := (paddedBoundaryTr M q (inputAt input pos.val) w).inputTape
    ((pos.val = 0 → d ≠ .neg) ∧ (pos.val = input.length + 1 → d ≠ .pos)) ∧
      BdWeakQ (paddedBoundaryNext M q (inputAt input pos.val) w) (moveInputPos pos d) := by
  have hlt := pos.isLt
  cases q with
  | halt _ _ => simp [lmtInpOk] at hok
  | init =>
    simp only [BdWeakQ] at hwk
    simp only [paddedBoundaryTr, paddedBoundaryNext, Option.getD_some, moveInputPos_zero, BdWeakQ,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte]
    exact ⟨⟨fun _ => by decide, fun _ => by decide⟩, hwk⟩
  | checkBd q dir outTag =>
    simp only [BdWeakQ] at hwk
    dsimp only [paddedBoundaryTr, paddedBoundaryNext]
    simp only [Option.getD_some, moveInputPos_zero]
    refine ⟨⟨fun _ => by decide, fun _ => by decide⟩, ?_⟩
    cases hsym : inputAt input pos.val with
    | some b =>
      have hne_none : inputAt input pos.val ≠ none := by rw [hsym]; exact Option.some_ne_none b
      have hbounds : ¬ (pos.val = 0 ∨ input.length < pos.val) :=
        mt (inputAt_eq_none_iff input pos.val).mpr hne_none
      simp only [BdWeakQ, show (1 : Fin 3) ≠ 0 by decide,
        show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte]
      omega
    | none =>
      have hbd_or : pos.val = 0 ∨ input.length < pos.val :=
        (inputAt_eq_none_iff input pos.val).mp hsym
      cases dir with
      | true =>
        simp only [↓reduceIte] at hwk ⊢
        simp only [BdWeakQ, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte]
        omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hwk ⊢
        simp only [BdWeakQ, ↓reduceIte]
        omega
  | run q bd outTag =>
    simp only [BdWeakQ] at hwk
    dsimp only [paddedBoundaryTr, paddedBoundaryNext]
    set act := M.tr q (inputAt input pos.val) w
    cases hact : act.state with
    | none =>
      simp only [Option.getD_some, moveInputPos_zero, BdWeakQ]
      exact ⟨⟨fun _ => by decide, fun _ => by decide⟩, hwk⟩
    | some q' =>
      simp only [Option.getD_some]
      by_cases h0 : bd = 0
      · exact bdWeakQ_forward_wall hne hwk false h0
      · by_cases h2 : bd = 2
        · exact bdWeakQ_forward_wall hne hwk true h2
        · have hval := val_moveInputPos_eq pos (clampInputMove bd act.inputTape)
          simp only [h0, h2, ↓reduceIte] at hwk ⊢
          have hd : clampInputMove bd act.inputTape = act.inputTape := by
            rw [clampInputMove]; simp only [h0, h2, false_and, ↓reduceIte]
          rw [hd] at hval ⊢
          cases ha : act.inputTape with
          | neg =>
            rw [ha] at hval
            have hv : (moveInputPos pos .neg).val = pos.val - 1 := by
              simp only [SignType.cast] at hval; omega
            refine ⟨⟨fun hp => by omega, fun _ => by decide⟩, ?_⟩
            simp only [BdWeakQ, Bool.false_eq_true, ↓reduceIte, hv]; omega
          | pos =>
            rw [ha] at hval
            have hv : (moveInputPos pos .pos).val = pos.val + 1 := by
              simp only [SignType.cast] at hval; omega
            refine ⟨⟨fun _ => by decide, fun hp => by omega⟩, ?_⟩
            simp only [BdWeakQ, ↓reduceIte, hv]; omega
          | zero =>
            have hmv0 : moveInputPos pos .zero = pos := moveInputPos_zero pos
            refine ⟨⟨fun _ => by decide, fun _ => by decide⟩, ?_⟩
            simp only [BdWeakQ, show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
              ↓reduceIte, hmv0]
            exact hwk

private theorem moveInputPos_neg_cancel {m : ℕ} (pos : Fin (m + 2)) (d : SignType)
    (hnc : (pos.val = 0 → d ≠ .neg) ∧ (pos.val = m + 1 → d ≠ .pos)) :
    ((moveInputPos pos d).val = 0 → -d ≠ .neg) ∧
    ((moveInputPos pos d).val = m + 1 → -d ≠ .pos) ∧
    moveInputPos (moveInputPos pos d) (-d) = pos := by
  have hv1 := val_moveInputPos_eq pos d
  have hv2 := val_moveInputPos_eq (moveInputPos pos d) (-d)
  have hlt := pos.isLt
  cases d with
  | zero =>
    exact ⟨fun _ => by decide, fun _ => by decide, by
      change moveInputPos (moveInputPos pos 0) 0 = pos; simp only [moveInputPos_zero]⟩
  | neg =>
    have hne0 : pos.val ≠ 0 := fun h0 => hnc.1 h0 rfl
    have hp : (-SignType.neg : SignType) = .pos := rfl
    rw [hp] at hv2 ⊢; simp only [SignType.cast] at hv1 hv2
    exact ⟨fun _ => by decide, fun h1 => by omega, Fin.ext (by omega)⟩
  | pos =>
    have hne1 : pos.val ≠ m + 1 := fun h1 => hnc.2 h1 rfl
    have hn : (-SignType.pos : SignType) = .neg := rfl
    rw [hn] at hv2 ⊢; simp only [SignType.cast] at hv1 hv2
    exact ⟨fun h0 => by omega, fun _ => by decide, Fin.ext (by omega)⟩

private theorem bdWeakQ_backward_wall {State : Type} {input : List Bool}
    {q q' : State} {bd outTag out' : Fin 3} {inp : Option Bool} {dAct : SignType}
    {pos : Fin (input.length + 2)}
    (hok : lmtInpOk (PaddedBdState.run q bd outTag) inp = true)
    (hwk : BdWeakQ (if bd = 0 then
        if clampInputMove bd dAct = .pos then PaddedBdState.run q' 1 out' else .run q' 0 out'
      else if bd = 2 then
        if clampInputMove bd dAct = .neg then .run q' 1 out' else .run q' 2 out'
      else match clampInputMove bd dAct with
        | .zero => .run q' 1 out'
        | .neg => .checkBd q' false out'
        | .pos => .checkBd q' true out') pos)
    (isRight : Bool) (hbd : bd = if isRight then 2 else 0) :
    let d := clampInputMove bd dAct
    ((pos.val = 0 → -d ≠ .neg) ∧ (pos.val = input.length + 1 → -d ≠ .pos)) ∧
    let pos' := moveInputPos pos (-d)
    ((pos'.val = 0 → d ≠ .neg) ∧ (pos'.val = input.length + 1 → d ≠ .pos)) ∧
    moveInputPos pos' d = pos ∧
    (inputAt input pos'.val = inp → BdWeakQ (.run q bd outTag) pos') := by
  let dLeave : SignType := if isRight then .neg else .pos
  have hinp_none : inp = none := by
    have hne1 : bd ≠ 1 := by rw [hbd]; cases isRight <;> decide
    simpa only [lmtInpOk, hne1, ↓reduceIte, Option.isNone_iff_eq_none] using hok
  by_cases hlv : dAct = dLeave
  · have hd : clampInputMove bd dAct = dLeave := by
      rw [hbd, hlv, clampInputMove]; cases isRight <;> decide
    rw [hd] at hwk ⊢
    have hwk1 : 1 ≤ pos.val ∧ pos.val ≤ input.length := by
      cases isRight
      · simp only [Bool.false_eq_true, ↓reduceIte] at hbd
        simpa only [hbd, dLeave, Bool.false_eq_true, ↓reduceIte, BdWeakQ,
          show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide] using hwk
      · simp only [↓reduceIte] at hbd
        simpa only [hbd, dLeave, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, BdWeakQ,
          show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide] using hwk
    have hnc : (pos.val = 0 → -dLeave ≠ .neg) ∧ (pos.val = input.length + 1 → -dLeave ≠ .pos) :=
      ⟨fun hp => by omega, fun hp => by omega⟩
    obtain ⟨h1, h2, h3⟩ := moveInputPos_neg_cancel pos (-dLeave) hnc
    rw [neg_neg] at h1 h2 h3
    refine ⟨hnc, ⟨h1, h2⟩, h3, fun hmat => ?_⟩
    rw [hinp_none] at hmat
    have hor := (inputAt_eq_none_iff input _).mp hmat
    have hlt := (moveInputPos pos (-dLeave)).isLt
    have hv := val_moveInputPos_eq pos (-dLeave)
    cases isRight
    · simp only [Bool.false_eq_true, ↓reduceIte] at hbd
      have hn : (-dLeave : SignType) = .neg := rfl
      rw [hn] at hv hor hlt ⊢
      simp only [SignType.cast] at hv
      simp only [hbd, BdWeakQ, ↓reduceIte]
      omega
    · simp only [↓reduceIte] at hbd
      have hp : (-dLeave : SignType) = .pos := rfl
      rw [hp] at hv hor hlt ⊢
      simp only [SignType.cast] at hv
      simp only [hbd, BdWeakQ, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte]
      omega
  · have hd : clampInputMove bd dAct = 0 := by
      rw [hbd, clampInputMove]
      cases isRight <;> cases dAct <;> first | exact absurd rfl hlv | rfl
    rw [hd] at hwk ⊢
    have hnc0 : (pos.val = 0 → -(0 : SignType) ≠ .neg) ∧
        (pos.val = input.length + 1 → -(0 : SignType) ≠ .pos) :=
      ⟨fun _ => by decide, fun _ => by decide⟩
    obtain ⟨h1, h2, h3⟩ := moveInputPos_neg_cancel pos (-(0 : SignType)) hnc0
    rw [neg_neg] at h1 h2 h3
    refine ⟨hnc0, ⟨h1, h2⟩, h3, fun _ => ?_⟩
    rw [show moveInputPos pos (-(0 : SignType)) = pos from moveInputPos_zero pos]
    cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte] at hbd <;>
      simpa only [hbd, show (2 : Fin 3) ≠ 0 by decide, show (0 : SignType) ≠ .pos by decide,
        show (0 : SignType) ≠ .neg by decide, ↓reduceIte, BdWeakQ] using hwk

/-- Backward boundary safety: from any configuration satisfying `BdWeakQ (lmtStepNext M r) pos`,
probing `-d` never clamps, moving `+d` back never clamps, and if the landed input symbol matches
`r.1.2.1` then the landed position automatically satisfies `BdWeakQ r.1.1`. -/
private theorem bdWeakQ_backward {K : ℕ} {State : Type} (M : MultiTapeTM K Bool State)
    {input : List Bool} (hne : 1 ≤ input.length)
    (r : LmtStep K State) {pos : Fin (input.length + 2)}
    (hwk : BdWeakQ (lmtStepNext M r) pos) :
    let d := (paddedBoundaryTr M r.val.1 r.val.2.1 r.val.2.2).inputTape
    ((pos.val = 0 → -d ≠ .neg) ∧ (pos.val = input.length + 1 → -d ≠ .pos)) ∧
    let pos' := moveInputPos pos (-d)
    ((pos'.val = 0 → d ≠ .neg) ∧ (pos'.val = input.length + 1 → d ≠ .pos)) ∧
    moveInputPos pos' d = pos ∧
    (inputAt input pos'.val = r.val.2.1 → BdWeakQ r.val.1 pos') := by
  have hlt := pos.isLt
  have hsym_bounds : ∀ (p : Fin (input.length + 2)) (b : Bool),
      inputAt input p.val = some b → 1 ≤ p.val ∧ p.val ≤ input.length := fun p b hb => by
    have hnot := mt (inputAt_eq_none_iff input p.val).mpr (hb ▸ Option.some_ne_none b)
    omega
  have hneg_rev : ∀ (d : SignType),
      ((pos.val = 0 → -d ≠ .neg) ∧ (pos.val = input.length + 1 → -d ≠ .pos)) →
      let pos' := moveInputPos pos (-d)
      ((pos'.val = 0 → d ≠ .neg) ∧ (pos'.val = input.length + 1 → d ≠ .pos)) ∧
        moveInputPos pos' d = pos := fun d hnc => by
    obtain ⟨h1, h2, h3⟩ := moveInputPos_neg_cancel pos (-d) hnc
    rw [neg_neg] at h1 h2 h3
    exact ⟨⟨h1, h2⟩, h3⟩
  rcases r with ⟨⟨q, inp, w⟩, hok⟩
  dsimp only [lmtStepNext] at hwk
  have hmv_neg0 : moveInputPos pos (-(0 : SignType)) = pos := moveInputPos_zero pos
  have hnc0 : (pos.val = 0 → -(0 : SignType) ≠ .neg) ∧
      (pos.val = input.length + 1 → -(0 : SignType) ≠ .pos) :=
    ⟨fun _ => by decide, fun _ => by decide⟩
  have hrev0 := hneg_rev 0 hnc0
  cases q with
  | halt _ _ => simp [lmtInpOk] at hok
  | init =>
    refine ⟨hnc0, hrev0.1, hrev0.2, fun hmat => ?_⟩
    simp only [paddedBoundaryTr, hmv_neg0] at hmat ⊢
    cases h_inp : inp with
    | none => simp [lmtInpOk, h_inp] at hok
    | some b =>
      rw [h_inp] at hmat
      exact hsym_bounds pos b hmat
  | checkBd q dir outTag =>
    refine ⟨hnc0, hrev0.1, hrev0.2, fun hmat => ?_⟩
    simp only [paddedBoundaryTr, hmv_neg0] at hmat ⊢
    dsimp only [paddedBoundaryNext, paddedBoundaryTr] at hwk
    simp only [Option.getD_some] at hwk
    cases h_inp : inp with
    | some b =>
      rw [h_inp] at hmat
      have hb := hsym_bounds pos b hmat
      simp only [BdWeakQ]; split_ifs <;> omega
    | none =>
      rw [h_inp] at hwk
      cases dir with
      | true =>
        simp only [↓reduceIte, BdWeakQ, show (2 : Fin 3) ≠ 0 by decide] at hwk ⊢
        omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, BdWeakQ] at hwk ⊢
        omega
  | run q bd outTag =>
    dsimp only [paddedBoundaryTr, paddedBoundaryNext] at hwk ⊢
    set act := M.tr q inp w
    cases hact : act.state with
    | none =>
      rw [hact] at hwk
      simp only [Option.getD_some, BdWeakQ] at hwk
      refine ⟨hnc0, hrev0.1, hrev0.2, fun _ => ?_⟩
      simp only [hmv_neg0, BdWeakQ]
      exact hwk
    | some q' =>
      rw [hact] at hwk
      simp only [Option.getD_some] at hwk
      by_cases h0 : bd = 0
      · exact bdWeakQ_backward_wall hok hwk false h0
      · by_cases h2 : bd = 2
        · exact bdWeakQ_backward_wall hok hwk true h2
        · have hbd1 : bd = 1 := by omega
          simp only [h0, h2, ↓reduceIte] at hwk ⊢
          have hinp_some : ∃ b, inp = some b := by
            simp only [lmtInpOk, hbd1, ↓reduceIte, Option.isSome_iff_exists] at hok
            exact hok
          have hd : clampInputMove bd act.inputTape = act.inputTape := by
            rw [clampInputMove]; simp only [h0, h2, false_and, ↓reduceIte]
          rw [hd] at hwk ⊢
          have hnc : (pos.val = 0 → -act.inputTape ≠ .neg) ∧
              (pos.val = input.length + 1 → -act.inputTape ≠ .pos) := by
            cases ha : act.inputTape with
            | neg =>
              rw [ha] at hwk
              simp only [BdWeakQ, Bool.false_eq_true, ↓reduceIte] at hwk
              exact ⟨fun _ => by decide, fun hp => by omega⟩
            | pos =>
              rw [ha] at hwk
              simp only [BdWeakQ, ↓reduceIte] at hwk
              exact ⟨fun hp => by omega, fun _ => by decide⟩
            | zero => exact ⟨fun _ => by decide, fun _ => by decide⟩
          have hrev := hneg_rev act.inputTape hnc
          refine ⟨hnc, hrev.1, hrev.2, fun hmat => ?_⟩
          obtain ⟨b, rfl⟩ := hinp_some
          simp only [BdWeakQ, h0, h2, ↓reduceIte]
          exact hsym_bounds _ b hmat

open scoped Classical in
/-- Canonical duplicate-free list of all incoming `LmtStep`s targeting `q`. -/
private noncomputable def inSteps {K : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM K Bool State) (q : PaddedBdState State) : List (LmtStep K State) :=
  (Finset.univ.filter fun r : LmtStep K State => lmtStepNext M r = q).toList

private theorem inSteps_nodup {K : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM K Bool State) (q : PaddedBdState State) : (inSteps M q).Nodup :=
  Finset.nodup_toList _

private theorem mem_inSteps {K : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM K Bool State) (q : PaddedBdState State) (r : LmtStep K State) :
    r ∈ inSteps M q ↔ lmtStepNext M r = q := by
  classical
  simp [inSteps]

private theorem inSteps_init {K : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM K Bool State) : inSteps M .init = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro r hr
  exact paddedBoundaryNext_ne_init M _ _ _ ((mem_inSteps M .init r).mp hr)

open scoped Classical in
/-- Index of `r` inside `inSteps M (lmtStepNext M r)`. -/
private noncomputable def stepIdx {K : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM K Bool State) (r : LmtStep K State) :
    Fin (inSteps M (lmtStepNext M r)).length :=
  ⟨(inSteps M (lmtStepNext M r)).idxOf r,
    List.idxOf_lt_length_of_mem ((mem_inSteps M _ r).mpr rfl)⟩

private theorem getElem_stepIdx {K : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM K Bool State) (r : LmtStep K State) :
    (inSteps M (lmtStepNext M r))[(stepIdx M r).val]'(stepIdx M r).isLt = r := by
  classical
  exact List.getElem_idxOf (List.idxOf_lt_length_of_mem ((mem_inSteps M _ r).mpr rfl))

private theorem stepIdx_getElem {K : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM K Bool State) (q : PaddedBdState State) (j : Fin (inSteps M q).length) :
    (stepIdx M ((inSteps M q)[j.val]'j.isLt)).val = j.val := by
  classical
  set r := (inSteps M q)[j.val]'j.isLt
  have hq : lmtStepNext M r = q := (mem_inSteps M q r).mp (List.getElem_mem j.isLt)
  dsimp only [stepIdx]
  rw [hq]
  have hlt : (inSteps M q).idxOf r < (inSteps M q).length :=
    List.idxOf_lt_length_of_mem (List.getElem_mem j.isLt)
  have hget : (inSteps M q)[(inSteps M q).idxOf r]'hlt = (inSteps M q)[j.val]'j.isLt :=
    List.getElem_idxOf hlt
  exact ((inSteps_nodup M q).getElem_inj_iff (i := (inSteps M q).idxOf r) (j := j.val)
    (hi := hlt) (hj := j.isLt)).mp hget

/-! ### 2. `2 * K`-tape fence layout and zero-error-state reversible Euler-tour machine -/

/-- Marker tape contents for fence radius `S : ℕ`: `some true` at origin `0`, `some false` on
`[-S, S] \ {0}`, and `none` outside `[-S, S]`. -/
private def fenceTape (S : ℕ) (z : ℤ) : Option Bool :=
  if z = 0 then some true
  else if -(S : ℤ) ≤ z ∧ z ≤ (S : ℤ) then some false
  else none

/-- Toggle an optional answer register `Option Bool` by `ans : Bool` (an involution:
`none ↔ some ans`, fixing `some (!ans)`). -/
private def toggleAns (ans : Bool) : Option Bool → Option Bool
  | none => some ans
  | some b => if b = ans then none else some b

private theorem toggleAns_invol (ans : Bool) (x : Option Bool) :
    toggleAns ans (toggleAns ans x) = x := by
  cases x with
  | none => simp [toggleAns]
  | some b => cases b <;> cases ans <;> decide

/-- Local tape-symbol predicates on `2 * K` tapes (`0 .. K - 1` data, `K .. 2 * K - 1` marker). -/
private def wData {K : ℕ} (w : Fin (K + K) → Option Bool) (i : Fin K) : Option Bool :=
  w (Fin.castAdd K i)

private def wMark {K : ℕ} (w : Fin (K + K) → Option Bool) (i : Fin K) : Option Bool :=
  w (Fin.natAdd K i)

private def inFenceBool {K : ℕ} (w : Fin (K + K) → Option Bool) : Bool :=
  decide (∀ i : Fin K, (wMark w i).isSome = true)

private def atOriginBool {K : ℕ} (w : Fin (K + K) → Option Bool) : Bool :=
  decide (∀ i : Fin K, wMark w i = some true)

private def keepFalse (m _d : Option Bool) : Bool := m == some false

private def keepInBlank (m d : Option Bool) : Bool := m.isSome && d.isNone

private theorem fin_castAdd_or_natAdd {K : ℕ} (j : Fin (K + K)) :
    (∃ m : Fin K, j = Fin.castAdd K m) ∨ (∃ m : Fin K, j = Fin.natAdd K m) := by
  by_cases h : j.val < K
  · exact .inl ⟨⟨j.val, h⟩, Fin.ext rfl⟩
  · exact .inr ⟨⟨j.val - K, by have := j.isLt; omega⟩, Fin.ext (by simp; omega)⟩

/-- Combine data-tape actions and marker-tape actions into `Fin (K + K)`. -/
private def pairWorkAction {K : ℕ}
    (dAct mAct : Fin K → Option (Option Bool) × SignType) :
    Fin (K + K) → Option (Option Bool) × SignType :=
  Fin.addCases dAct mAct

private theorem pairWorkAction_castAdd {K : ℕ}
    (dAct mAct : Fin K → Option (Option Bool) × SignType) (i : Fin K) :
    pairWorkAction dAct mAct (Fin.castAdd K i) = dAct i :=
  Fin.addCases_left i

private theorem pairWorkAction_natAdd {K : ℕ}
    (dAct mAct : Fin K → Option (Option Bool) × SignType) (i : Fin K) :
    pairWorkAction dAct mAct (Fin.natAdd K i) = mAct i :=
  Fin.addCases_right i

private theorem pairWorkAction_addNat {K : ℕ}
    (dAct mAct : Fin K → Option (Option Bool) × SignType) (i : Fin K) :
    pairWorkAction dAct mAct (i.addNat K) = mAct i := by
  have h : i.addNat K = Fin.natAdd K i := Fin.ext (by simp [Nat.add_comm])
  rw [h, pairWorkAction_natAdd]

private theorem fin_addCases_addNat {K : ℕ} {α : Sort*} (f g : Fin K → α) (i : Fin K) :
    Fin.addCases (motive := fun _ => α) f g (i.addNat K) = g i := by
  have h : i.addNat K = Fin.natAdd K i := Fin.ext (by simp [Nat.add_comm])
  rw [h]; exact Fin.addCases_right i

/-- Single-tape lockstep move on `(data i, marker i)` with zero writes and zero input movement. -/
private def singleMoveAct {K : ℕ} {Q : Type*} (i : Fin K) (d : SignType) (st' : Option Q) :
    Action (K + K) Bool Q :=
  let mv : Fin K → Option (Option Bool) × SignType := fun j => (none, if j = i then d else 0)
  { inputTape := 0, workTapes := pairWorkAction mv mv, output := none, state := st' }

/-- Zero-move, zero-write state transition. -/
private def noopAct {K : ℕ} {Q : Type*} (st' : Option Q) : Action (K + K) Bool Q :=
  { inputTape := 0, workTapes := fun _ => (none, 0), output := none, state := st' }

/-- Single-tape marker write (`cycleOptBoolInv` or arbitrary write) with zero movement. -/
private def markWriteAct {K : ℕ} {Q : Type*} (i : Fin K) (val : Option Bool) (st' : Option Q) :
    Action (K + K) Bool Q :=
  { inputTape := 0
    workTapes := pairWorkAction (fun _ => (none, 0))
      (fun j => (if j = i then some val else none, 0))
    output := none
    state := st' }

/-- All-marker write (`cycleOptBool`) at boot with zero movement. -/
private def allMarkWriteAct {K : ℕ} {Q : Type*} (vals : Fin K → Option Bool) (st' : Option Q) :
    Action (K + K) Bool Q :=
  { inputTape := 0
    workTapes := pairWorkAction (fun _ => (none, 0)) (fun j => (some (vals j), 0))
    output := none
    state := st' }

/-- Lockstep move across input tape and all `K` data+marker pairs with zero writes. -/
private def lockstepMoveAct {K : ℕ} {Q : Type*} (dIn : SignType) (dW : Fin K → SignType)
    (st' : Option Q) : Action (K + K) Bool Q :=
  let mv : Fin K → Option (Option Bool) × SignType := fun j => (none, dW j)
  { inputTape := dIn, workTapes := pairWorkAction mv mv, output := none, state := st' }

/-- Data-only write across all `K` data tapes with zero movement. -/
private def dataWriteAct {K : ℕ} {Q : Type*} (wr : Fin K → Option (Option Bool))
    (st' : Option Q) : Action (K + K) Bool Q :=
  { inputTape := 0
    workTapes := pairWorkAction (fun j => (wr j, 0)) (fun _ => (none, 0))
    output := none
    state := st' }

/-- Identifier for every 1-tape reversible scan loop inside `lmtTM`. -/
private inductive ScanId (K : ℕ) where
  -- Fence extension on tape `i` (4 scans per tape)
  | extGoR (i : Fin K)
  | extRetL (i : Fin K)
  | extGoL (i : Fin K)
  | extRetR (i : Fin K)
  -- Forward `checkBlank` on tape `i` with answer register `found` (5 scans)
  | cbGoL (i : Fin K) (found : Option Bool)
  | cbScanR (i : Fin K) (found : Option Bool)
  | cbRetTrue (i : Fin K) (found : Option Bool)
  | cbRetFalseL (i : Fin K) (found : Option Bool)
  | cbRetFalseR (i : Fin K) (found : Option Bool)
  -- Reverse `checkBlank⁻¹` on tape `i` with answer register `found` (5 scans)
  | invRetTrue (i : Fin K) (found : Option Bool)
  | invRetFalseR (i : Fin K) (found : Option Bool)
  | invRetFalseL (i : Fin K) (found : Option Bool)
  | invScanL (i : Fin K) (found : Option Bool)
  | invGoR (i : Fin K) (found : Option Bool)

private noncomputable instance instFintypeScanId {K : ℕ} : Fintype (ScanId K) :=
  Fintype.ofEquiv
    ((Fin K ⊕ Fin K ⊕ Fin K ⊕ Fin K) ⊕
      ((Fin K × Option Bool) ⊕ (Fin K × Option Bool) ⊕ (Fin K × Option Bool) ⊕
        (Fin K × Option Bool) ⊕ (Fin K × Option Bool) ⊕ (Fin K × Option Bool) ⊕
        (Fin K × Option Bool) ⊕ (Fin K × Option Bool) ⊕ (Fin K × Option Bool) ⊕
        (Fin K × Option Bool)))
    { toFun := fun
        | .inl (.inl i) => .extGoR i
        | .inl (.inr (.inl i)) => .extRetL i
        | .inl (.inr (.inr (.inl i))) => .extGoL i
        | .inl (.inr (.inr (.inr i))) => .extRetR i
        | .inr (.inl (i, f)) => .cbGoL i f
        | .inr (.inr (.inl (i, f))) => .cbScanR i f
        | .inr (.inr (.inr (.inl (i, f)))) => .cbRetTrue i f
        | .inr (.inr (.inr (.inr (.inl (i, f))))) => .cbRetFalseL i f
        | .inr (.inr (.inr (.inr (.inr (.inl (i, f)))))) => .cbRetFalseR i f
        | .inr (.inr (.inr (.inr (.inr (.inr (.inl (i, f))))))) => .invRetTrue i f
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i, f)))))))) => .invRetFalseR i f
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i, f))))))))) => .invRetFalseL i f
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i, f)))))))))) =>
            .invScanL i f
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (i, f)))))))))) => .invGoR i f
      invFun := fun
        | .extGoR i => .inl (.inl i)
        | .extRetL i => .inl (.inr (.inl i))
        | .extGoL i => .inl (.inr (.inr (.inl i)))
        | .extRetR i => .inl (.inr (.inr (.inr i)))
        | .cbGoL i f => .inr (.inl (i, f))
        | .cbScanR i f => .inr (.inr (.inl (i, f)))
        | .cbRetTrue i f => .inr (.inr (.inr (.inl (i, f))))
        | .cbRetFalseL i f => .inr (.inr (.inr (.inr (.inl (i, f)))))
        | .cbRetFalseR i f => .inr (.inr (.inr (.inr (.inr (.inl (i, f))))))
        | .invRetTrue i f => .inr (.inr (.inr (.inr (.inr (.inr (.inl (i, f)))))))
        | .invRetFalseR i f => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i, f))))))))
        | .invRetFalseL i f => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i, f)))))))))
        | .invScanL i f =>
            .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i, f))))))))))
        | .invGoR i f =>
            .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (i, f))))))))))
      left_inv := fun x => by
        rcases x with (i | i | i | i) |
          (⟨i, f⟩ | ⟨i, f⟩ | ⟨i, f⟩ | ⟨i, f⟩ | ⟨i, f⟩ | ⟨i, f⟩ | ⟨i, f⟩ | ⟨i, f⟩ | ⟨i, f⟩ | ⟨i, f⟩)
          <;> rfl
      right_inv := fun x => by cases x <;> rfl }

private def scanTape {K : ℕ} : ScanId K → Fin K
  | .extGoR i | .extRetL i | .extGoL i | .extRetR i
  | .cbGoL i _ | .cbScanR i _ | .cbRetTrue i _ | .cbRetFalseL i _ | .cbRetFalseR i _
  | .invRetTrue i _ | .invRetFalseR i _ | .invRetFalseL i _ | .invScanL i _ | .invGoR i _ => i

private def scanDir {K : ℕ} : ScanId K → SignType
  | .extGoR _ | .extRetR _ | .cbScanR _ _ | .cbRetFalseR _ _ | .invRetTrue _ _
  | .invRetFalseL _ _ | .invGoR _ _ => .pos
  | .extRetL _ | .extGoL _ | .cbGoL _ _ | .cbRetTrue _ _ | .cbRetFalseL _ _
  | .invRetFalseR _ _ | .invScanL _ _ => .neg

private def scanKeep {K : ℕ} : ScanId K → Option Bool → Option Bool → Bool
  | .cbScanR _ _ | .cbRetFalseL _ _ | .invRetFalseL _ _ | .invScanL _ _ => keepInBlank
  | _ => keepFalse

/-- Control states of `lmtTM M emptyAns` (operating on `K = k + 1` data + `K` marker tapes). -/
private inductive LmtState (K : ℕ) (State : Type) [Fintype State]
    (M : MultiTapeTM K Bool State) where
  -- Boot, empty-input shortcut, and unique halt state
  | boot
  | bootMark
  | tourDone (ans : Bool)
  | haltFinal (ans : Bool)
  -- Tour entry merge: peek cell `+1` of marker tape `0` to distinguish `S = 0` vs `S + 1 ≥ 1`
  | peekStartR (fromExt : Bool)
  | peekTest (fromExt : Bool)
  | peekBackL
  -- Single-step fence-extension writes and wall steps
  | extMarkR (i : Fin K)
  | extStepR (i : Fin K)
  | extMarkL (i : Fin K)
  | extStepL (i : Fin K)
  -- Generic 3-state Fredkin scan loops (`enter`, `move`, `test`)
  | scanEnter (id : ScanId K)
  | scanMove (id : ScanId K)
  | scanTest (id : ScanId K)
  -- 3×2 split/merge gate between `cbScanR`/`invRetTrue`/`invRetFalseL`
  | cbSplitIn (i : Fin K) (found : Option Bool)
  | invMergeT (i : Fin K) (found : Option Bool)
  | invMergeF (i : Fin K) (found : Option Bool)
  -- `checkInit` / `checkInit⁻¹` origin & `inputPos = 1` gates
  | chk0 (found : Option Bool)
  | inv0 (found : Option Bool)
  | chk1StepL (found : Option Bool)
  | inv1StepL (found : Option Bool)
  | chk1Test (found : Option Bool)
  | inv1Test (found : Option Bool)
  | chk1BackTrue (found : Option Bool)
  | chk1BackUp (found : Option Bool)
  | atCInit (found : Option Bool)
  -- Core Euler tour states (unified `atChild` + Fredkin swaps)
  | atChild (q : PaddedBdState State) (idx : Fin ((inSteps M q).length + 1)) (found : Option Bool)
  | fromUp (r : LmtStep K State) (found : Option Bool)
  | moveFwd (r : LmtStep K State) (found : Option Bool)
  | afterMoveFwd (r : LmtStep K State) (found : Option Bool)
  | moveBack (r : LmtStep K State) (found : Option Bool)
  | fromProbe (r : LmtStep K State) (found : Option Bool)
  | enterChild (r : LmtStep K State) (found : Option Bool)

private abbrev LmtStateEnc (K : ℕ) (State : Type) [Fintype State]
    (M : MultiTapeTM K Bool State) : Type :=
  (Unit ⊕ Unit ⊕ Bool ⊕ Bool ⊕ Bool ⊕ Bool ⊕ Unit) ⊕
  (Fin K ⊕ Fin K ⊕ Fin K ⊕ Fin K ⊕ ScanId K ⊕ ScanId K ⊕ ScanId K) ⊕
  ((Fin K × Option Bool) ⊕ (Fin K × Option Bool) ⊕ (Fin K × Option Bool)) ⊕
  (Option Bool ⊕ Option Bool ⊕ Option Bool ⊕ Option Bool ⊕ Option Bool ⊕ Option Bool ⊕
    Option Bool ⊕ Option Bool ⊕ Option Bool) ⊕
  ((Σ q : PaddedBdState State, Fin ((inSteps M q).length + 1) × Option Bool) ⊕
    (LmtStep K State × Option Bool) ⊕ (LmtStep K State × Option Bool) ⊕
    (LmtStep K State × Option Bool) ⊕ (LmtStep K State × Option Bool) ⊕
    (LmtStep K State × Option Bool) ⊕ (LmtStep K State × Option Bool))

private def lmtStateEnc {K : ℕ} {State : Type} [Fintype State] (M : MultiTapeTM K Bool State) :
    LmtState K State M → LmtStateEnc K State M
  | .boot => .inl (.inl ())
  | .bootMark => .inl (.inr (.inl ()))
  | .tourDone a => .inl (.inr (.inr (.inl a)))
  | .haltFinal a => .inl (.inr (.inr (.inr (.inl a))))
  | .peekStartR b => .inl (.inr (.inr (.inr (.inr (.inl b)))))
  | .peekTest b => .inl (.inr (.inr (.inr (.inr (.inr (.inl b))))))
  | .peekBackL => .inl (.inr (.inr (.inr (.inr (.inr (.inr ()))))))
  | .extMarkR i => .inr (.inl (.inl i))
  | .extStepR i => .inr (.inl (.inr (.inl i)))
  | .extMarkL i => .inr (.inl (.inr (.inr (.inl i))))
  | .extStepL i => .inr (.inl (.inr (.inr (.inr (.inl i)))))
  | .scanEnter id => .inr (.inl (.inr (.inr (.inr (.inr (.inl id))))))
  | .scanMove id => .inr (.inl (.inr (.inr (.inr (.inr (.inr (.inl id)))))))
  | .scanTest id => .inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr id)))))))
  | .cbSplitIn i fl => .inr (.inr (.inl (.inl (i, fl))))
  | .invMergeT i fl => .inr (.inr (.inl (.inr (.inl (i, fl)))))
  | .invMergeF i fl => .inr (.inr (.inl (.inr (.inr (i, fl)))))
  | .chk0 fl => .inr (.inr (.inr (.inl (.inl fl))))
  | .inv0 fl => .inr (.inr (.inr (.inl (.inr (.inl fl)))))
  | .chk1StepL fl => .inr (.inr (.inr (.inl (.inr (.inr (.inl fl))))))
  | .inv1StepL fl => .inr (.inr (.inr (.inl (.inr (.inr (.inr (.inl fl)))))))
  | .chk1Test fl => .inr (.inr (.inr (.inl (.inr (.inr (.inr (.inr (.inl fl))))))))
  | .inv1Test fl => .inr (.inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inl fl)))))))))
  | .chk1BackTrue fl =>
      .inr (.inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl fl))))))))))
  | .chk1BackUp fl =>
      .inr (.inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl fl)))))))))))
  | .atCInit fl =>
      .inr (.inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr fl)))))))))))
  | .atChild q j fl => .inr (.inr (.inr (.inr (.inl ⟨q, j, fl⟩))))
  | .fromUp r fl => .inr (.inr (.inr (.inr (.inr (.inl (r, fl))))))
  | .moveFwd r fl => .inr (.inr (.inr (.inr (.inr (.inr (.inl (r, fl)))))))
  | .afterMoveFwd r fl => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, fl))))))))
  | .moveBack r fl => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, fl)))))))))
  | .fromProbe r fl =>
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, fl))))))))))
  | .enterChild r fl =>
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (r, fl))))))))))

private def lmtStateDec {K : ℕ} {State : Type} [Fintype State] (M : MultiTapeTM K Bool State) :
    LmtStateEnc K State M → LmtState K State M
  | .inl (.inl ()) => .boot
  | .inl (.inr (.inl ())) => .bootMark
  | .inl (.inr (.inr (.inl a))) => .tourDone a
  | .inl (.inr (.inr (.inr (.inl a)))) => .haltFinal a
  | .inl (.inr (.inr (.inr (.inr (.inl b))))) => .peekStartR b
  | .inl (.inr (.inr (.inr (.inr (.inr (.inl b)))))) => .peekTest b
  | .inl (.inr (.inr (.inr (.inr (.inr (.inr ())))))) => .peekBackL
  | .inr (.inl (.inl i)) => .extMarkR i
  | .inr (.inl (.inr (.inl i))) => .extStepR i
  | .inr (.inl (.inr (.inr (.inl i)))) => .extMarkL i
  | .inr (.inl (.inr (.inr (.inr (.inl i))))) => .extStepL i
  | .inr (.inl (.inr (.inr (.inr (.inr (.inl id)))))) => .scanEnter id
  | .inr (.inl (.inr (.inr (.inr (.inr (.inr (.inl id))))))) => .scanMove id
  | .inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr id))))))) => .scanTest id
  | .inr (.inr (.inl (.inl (i, fl)))) => .cbSplitIn i fl
  | .inr (.inr (.inl (.inr (.inl (i, fl))))) => .invMergeT i fl
  | .inr (.inr (.inl (.inr (.inr (i, fl))))) => .invMergeF i fl
  | .inr (.inr (.inr (.inl (.inl fl)))) => .chk0 fl
  | .inr (.inr (.inr (.inl (.inr (.inl fl))))) => .inv0 fl
  | .inr (.inr (.inr (.inl (.inr (.inr (.inl fl)))))) => .chk1StepL fl
  | .inr (.inr (.inr (.inl (.inr (.inr (.inr (.inl fl))))))) => .inv1StepL fl
  | .inr (.inr (.inr (.inl (.inr (.inr (.inr (.inr (.inl fl)))))))) => .chk1Test fl
  | .inr (.inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inl fl))))))))) => .inv1Test fl
  | .inr (.inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl fl)))))))))) =>
      .chk1BackTrue fl
  | .inr (.inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl fl))))))))))) =>
      .chk1BackUp fl
  | .inr (.inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr fl))))))))))) =>
      .atCInit fl
  | .inr (.inr (.inr (.inr (.inl ⟨q, j, fl⟩)))) => .atChild q j fl
  | .inr (.inr (.inr (.inr (.inr (.inl (r, fl)))))) => .fromUp r fl
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (r, fl))))))) => .moveFwd r fl
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, fl)))))))) => .afterMoveFwd r fl
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, fl))))))))) => .moveBack r fl
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, fl)))))))))) => .fromProbe r fl
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (r, fl)))))))))) =>
      .enterChild r fl

private theorem finite_lmtState {K : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM K Bool State) : Finite (LmtState K State M) := by
  classical
  have : Finite (Unit ⊕ Unit ⊕ Bool ⊕ Bool ⊕ Bool ⊕ Bool ⊕ Unit) := inferInstance
  have : Finite (Fin K ⊕ Fin K ⊕ Fin K ⊕ Fin K ⊕ ScanId K ⊕ ScanId K ⊕ ScanId K) := inferInstance
  have : Finite ((Fin K × Option Bool) ⊕ (Fin K × Option Bool) ⊕ (Fin K × Option Bool)) :=
    inferInstance
  have : Finite (Option Bool ⊕ Option Bool ⊕ Option Bool ⊕ Option Bool ⊕ Option Bool ⊕
      Option Bool ⊕ Option Bool ⊕ Option Bool ⊕ Option Bool) := inferInstance
  have : Finite (Σ q : PaddedBdState State, Fin ((inSteps M q).length + 1) × Option Bool) :=
    Finite.of_fintype _
  have : Finite (LmtStep K State × Option Bool) := Finite.of_fintype _
  have : Finite
      ((Σ q : PaddedBdState State, Fin ((inSteps M q).length + 1) × Option Bool) ⊕
        (LmtStep K State × Option Bool) ⊕ (LmtStep K State × Option Bool) ⊕
        (LmtStep K State × Option Bool) ⊕ (LmtStep K State × Option Bool) ⊕
        (LmtStep K State × Option Bool) ⊕ (LmtStep K State × Option Bool)) := inferInstance
  have : Finite (LmtStateEnc K State M) := inferInstance
  exact Finite.of_injective (lmtStateEnc M)
    (Function.LeftInverse.injective (g := lmtStateDec M) fun x => by cases x <;> rfl)

private noncomputable instance instFiniteLmtState {K : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM K Bool State) : Finite (LmtState K State M) :=
  finite_lmtState M

/-- Target state when a scan loop `id` exits (`K = k + 1` ensures `0 : Fin K` and `Fin.last k`
exist). -/
private def scanExit {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) : ScanId (k + 1) → LmtState (k + 1) State M
  | .extGoR i => .extMarkR i
  | .extRetL i => .scanEnter (.extGoL i)
  | .extGoL i => .extMarkL i
  | .extRetR i =>
    if h : i.val + 1 < k + 1 then .scanEnter (.extGoR ⟨i.val + 1, h⟩)
    else .peekStartR true
  | .cbGoL i f => .scanEnter (.cbScanR i f)
  | .cbScanR i f => .cbSplitIn i f
  | .cbRetTrue i f =>
    if h : i.val + 1 < k + 1 then .scanEnter (.cbGoL ⟨i.val + 1, h⟩ f)
    else .atCInit f
  | .cbRetFalseL i f => .scanEnter (.cbRetFalseR i f)
  | .cbRetFalseR i f => .scanEnter (.invRetFalseR i f)
  | .invRetTrue i f => .invMergeT i f
  | .invRetFalseR i f => .scanEnter (.invRetFalseL i f)
  | .invRetFalseL i f => .invMergeF i f
  | .invScanL i f => .scanEnter (.invGoR i f)
  | .invGoR i f =>
    if h : 0 < i.val then .scanEnter (.invRetTrue ⟨i.val - 1, by omega⟩ f)
    else .inv1StepL f

/-- Index `0 : Fin ((inSteps M .init).length + 1)`. -/
private def initZeroIdx {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) : Fin ((inSteps M .init).length + 1) :=
  ⟨0, Nat.succ_pos _⟩

/-- Match predicate tested at `fromProbe r` / `fromUp r`: inside fence, matching input symbol,
and matching post-write data symbols. -/
private noncomputable def probeMatchBool {k : ℕ} {State : Type} (M : MultiTapeTM (k + 1) Bool State)
    (r : LmtStep (k + 1) State) (inp : Option Bool) (w : Fin ((k + 1) + (k + 1)) → Option Bool) :
    Bool :=
  inFenceBool w && decide (inp = r.val.2.1 ∧ ∀ i : Fin (k + 1), wData w i = lmtPostWork M r i)

/-- Complete transition function of `lmtTM M emptyAns`: zero error states, every live transition
locally bijective! -/
private noncomputable def lmtTr {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) :
    LmtState (k + 1) State M → Option Bool → (Fin ((k + 1) + (k + 1)) → Option Bool) →
      Action ((k + 1) + (k + 1)) Bool (LmtState (k + 1) State M) := fun st inp w =>
  match st with
  | .boot =>
    match inp with
    | none => noopAct (some (.haltFinal emptyAns))
    | some _ => noopAct (some .bootMark)
  | .bootMark =>
    allMarkWriteAct (fun i => cycleOptBool (wMark w i)) (some (.peekStartR false))
  | .tourDone ans =>
    match inp with
    | none =>
      if ans = emptyAns then noopAct (some .bootMark)
      else noopAct (some (.haltFinal ans))
    | some _ => noopAct (some (.haltFinal ans))
  | .haltFinal ans =>
    { inputTape := 0, workTapes := fun _ => (none, 0), output := some ans, state := none }
  | .peekStartR fromExt =>
    singleMoveAct 0 .pos (some (.peekTest fromExt))
  | .peekTest fromExt =>
    let isExt : Bool := decide (wMark w 0 = some false)
    if fromExt == isExt then noopAct (some .peekBackL)
    else noopAct (some .boot)
  | .peekBackL =>
    singleMoveAct 0 .neg (some (.scanEnter (.invRetTrue (Fin.last k) none)))
  | .extMarkR i =>
    markWriteAct i (cycleOptBoolInv (wMark w i)) (some (.extStepR i))
  | .extStepR i =>
    singleMoveAct i .pos (some (.scanEnter (.extRetL i)))
  | .extMarkL i =>
    markWriteAct i (cycleOptBoolInv (wMark w i)) (some (.extStepL i))
  | .extStepL i =>
    singleMoveAct i .neg (some (.scanEnter (.extRetR i)))
  | .scanEnter id =>
    let i := scanTape id
    if scanKeep id (wMark w i) (wData w i) then noopAct (some (scanExit M id))
    else noopAct (some (.scanMove id))
  | .scanMove id =>
    singleMoveAct (scanTape id) (scanDir id) (some (.scanTest id))
  | .scanTest id =>
    let i := scanTape id
    if scanKeep id (wMark w i) (wData w i) then noopAct (some (.scanMove id))
    else noopAct (some (scanExit M id))
  | .cbSplitIn i f =>
    if (wMark w i).isNone then noopAct (some (.scanEnter (.cbRetTrue i f)))
    else noopAct (some (.scanEnter (.cbRetFalseL i f)))
  | .invMergeT i f =>
    if (wMark w i).isNone then noopAct (some (.scanEnter (.invScanL i f)))
    else noopAct (some (.scanEnter (.cbRetTrue i f)))
  | .invMergeF i f =>
    if (wMark w i).isNone then noopAct (some (.scanEnter (.cbRetFalseL i f)))
    else noopAct (some (.scanEnter (.invScanL i f)))
  | .chk0 f =>
    if atOriginBool w then noopAct (some (.chk1StepL f))
    else noopAct (some (.atChild .init (initZeroIdx M) f))
  | .inv0 f =>
    if atOriginBool w then noopAct (some (.atChild .init (initZeroIdx M) f))
    else noopAct (some (.chk1StepL f))
  | .chk1StepL f =>
    lockstepMoveAct (-1) (fun _ => 0) (some (.chk1Test f))
  | .inv1StepL f =>
    lockstepMoveAct (-1) (fun _ => 0) (some (.inv1Test f))
  | .chk1Test f =>
    if inp.isNone then noopAct (some (.chk1BackTrue f))
    else noopAct (some (.chk1BackUp f))
  | .inv1Test f =>
    if inp.isNone then noopAct (some (.chk1BackUp f))
    else noopAct (some (.chk1BackTrue f))
  | .chk1BackTrue f =>
    lockstepMoveAct 1 (fun _ => 0) (some (.scanEnter (.cbGoL 0 f)))
  | .chk1BackUp f =>
    lockstepMoveAct 1 (fun _ => 0) (some (.inv0 f))
  | .atCInit f =>
    match f with
    | some ans => noopAct (some (.tourDone ans))
    | none => noopAct (some (.scanEnter (.extGoR 0)))
  | .atChild q idx f =>
    if hlt : idx.val < (inSteps M q).length then
      let r := (inSteps M q)[idx.val]'hlt
      if inFenceBool w then noopAct (some (.moveBack r f))
      else noopAct (some (.atChild q ⟨idx.val + 1, by omega⟩ f))
    else
      if hok : lmtInpOk q inp = true then
        let r : LmtStep (k + 1) State := ⟨(q, inp, wData w), hok⟩
        let act := paddedBoundaryTr M q inp (wData w)
        dataWriteAct (fun i => (act.workTapes i).1) (some (.fromUp r f))
      else
        match q with
        | .init => noopAct (some (.chk0 f))
        | .halt ans _ => noopAct (some (.atChild q ⟨0, Nat.succ_pos _⟩ (toggleAns ans f)))
        | _ => noopAct (some (.atChild q ⟨0, Nat.succ_pos _⟩ f))
  | .fromUp r f =>
    if probeMatchBool M r inp w then noopAct (some (.moveFwd r f))
    else noopAct (some (.enterChild r f))
  | .moveFwd r f =>
    let act := paddedBoundaryTr M r.val.1 r.val.2.1 r.val.2.2
    lockstepMoveAct act.inputTape (fun i => (act.workTapes i).2) (some (.afterMoveFwd r f))
  | .afterMoveFwd r f =>
    let q' := lmtStepNext M r
    let j := stepIdx M r
    if inFenceBool w then
      noopAct (some (.atChild q' ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ f))
    else noopAct (some (.moveBack r f))
  | .moveBack r f =>
    let act := paddedBoundaryTr M r.val.1 r.val.2.1 r.val.2.2
    lockstepMoveAct (-act.inputTape) (fun i => -(act.workTapes i).2) (some (.fromProbe r f))
  | .fromProbe r f =>
    if probeMatchBool M r inp w then noopAct (some (.enterChild r f))
    else noopAct (some (.moveFwd r f))
  | .enterChild r f =>
    if inp = r.val.2.1 ∧ ∀ i : Fin (k + 1), wData w i = lmtPostWork M r i then
      let nextSt : LmtState (k + 1) State M :=
        match r.val.1 with
        | .init => .chk0 f
        | q => .atChild q ⟨0, Nat.succ_pos _⟩ f
      dataWriteAct (fun i => some (r.val.2.2 i)) (some nextSt)
    else
      noopAct (some (.fromUp r f))

/-- The Lange–McKenzie–Tapp (2000) iterative-deepening reversible Euler-tour machine on
`2 * (k + 1)` work tapes. -/
private noncomputable def lmtTM {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) :
    MultiTapeTM ((k + 1) + (k + 1)) Bool (LmtState (k + 1) State M) :=
  ofTr .boot (lmtTr M emptyAns)

/-! ### 3. Unconditional global reversibility (`lmtTM_isReversible`) -/

private def singleMoveVec {K : ℕ} (i : Fin K) (d : SignType) : Fin (K + K) → SignType :=
  let mv : Fin K → SignType := fun j => if j = i then d else 0
  Fin.addCases mv mv

private def lockstepMoveVec {K : ℕ} (dW : Fin K → SignType) : Fin (K + K) → SignType :=
  Fin.addCases dW dW

private noncomputable def lmtTargetMoves {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) :
    Option (LmtState (k + 1) State M) → SignType × (Fin ((k + 1) + (k + 1)) → SignType)
  | some (.peekTest _) => (0, singleMoveVec 0 .pos)
  | some (.scanEnter (.invRetTrue i none)) =>
    if i = Fin.last k then (0, singleMoveVec 0 .neg) else (0, fun _ => 0)
  | some (.scanEnter (.extRetL i)) => (0, singleMoveVec i .pos)
  | some (.scanEnter (.extRetR i)) => (0, singleMoveVec i .neg)
  | some (.scanEnter (.cbGoL i _)) =>
    if i = 0 then (1, fun _ => 0) else (0, fun _ => 0)
  | some (.scanTest id) => (0, singleMoveVec (scanTape id) (scanDir id))
  | some (.chk1Test _) | some (.inv1Test _) => (-1, fun _ => 0)
  | some (.inv0 _) => (1, fun _ => 0)
  | some (.afterMoveFwd r _) =>
    let act := paddedBoundaryTr M r.val.1 r.val.2.1 r.val.2.2
    (act.inputTape, lockstepMoveVec (fun i => (act.workTapes i).2))
  | some (.fromProbe r _) =>
    let act := paddedBoundaryTr M r.val.1 r.val.2.1 r.val.2.2
    (-act.inputTape, lockstepMoveVec (fun i => -(act.workTapes i).2))
  | _ => (0, fun _ => 0)

private theorem lmtTargetMoves_scanExit {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (id : ScanId (k + 1)) :
    lmtTargetMoves M (some (scanExit M id)) = (0, fun _ => 0) := by
  cases id with
  | extGoR _ | extRetL _ | extGoL _ | cbGoL _ _ | cbScanR _ _ | cbRetFalseL _ _
  | cbRetFalseR _ _ | invRetTrue _ _ | invRetFalseR _ _ | invRetFalseL _ _ | invScanL _ _ =>
    simp only [scanExit, lmtTargetMoves]
  | extRetR i =>
    dsimp only [scanExit]
    split_ifs <;> simp only [lmtTargetMoves]
  | cbRetTrue i f =>
    dsimp only [scanExit]
    split_ifs with h
    · simp only [lmtTargetMoves, show (⟨i.val + 1, h⟩ : Fin (k + 1)) ≠ 0 by
        intro heq
        have := congrArg Fin.val heq
        simp at this, ↓reduceIte]
    · rfl
  | invGoR i f =>
    dsimp only [scanExit]
    split_ifs with h
    · cases f with
      | some _ => simp only [lmtTargetMoves]
      | none =>
        simp only [lmtTargetMoves, show (⟨i.val - 1, by omega⟩ : Fin (k + 1)) ≠ Fin.last k by
          intro heq
          have := congrArg Fin.val heq
          simp only [Fin.val_last] at this
          have := i.isLt
          omega, ↓reduceIte]
    · rfl

private theorem lmtTM_moves_eq {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool)
    (q : LmtState (k + 1) State M) (inp : Option Bool)
    (w : Fin ((k + 1) + (k + 1)) → Option Bool) :
    let a := (lmtTM M emptyAns).tr q inp w
    (a.inputTape, fun i => (a.workTapes i).2) = lmtTargetMoves M a.state := by
  have htr : (lmtTM M emptyAns).tr q inp w = lmtTr M emptyAns q inp w := tr_ofTr _ _ _ _ _
  simp only [htr]
  have hpair2 : ∀ (dA mA : Fin (k + 1) → Option (Option Bool) × SignType),
      (fun j => (pairWorkAction dA mA j).2) =
        Fin.addCases (fun i => (dA i).2) (fun i => (mA i).2) := fun dA mA => funext fun j => by
    rcases fin_castAdd_or_natAdd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · simp only [pairWorkAction_castAdd, Fin.addCases_left]
    · simp only [pairWorkAction_natAdd, Fin.addCases_right]
  have hzero_add : Fin.addCases (fun _ : Fin (k + 1) => (0 : SignType)) (fun _ => 0) =
      fun _ => 0 := funext fun j => by
    rcases fin_castAdd_or_natAdd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · simp only [Fin.addCases_left]
    · simp only [Fin.addCases_right]
  have hsingle (i : Fin (k + 1)) (d : SignType) (st : Option (LmtState (k + 1) State M)) :
      ((singleMoveAct i d st).inputTape, fun j => ((singleMoveAct i d st).workTapes j).2) =
        (0, singleMoveVec i d) := Prod.ext rfl (hpair2 _ _)
  have hlock (dIn : SignType) (dW : Fin (k + 1) → SignType)
      (st : Option (LmtState (k + 1) State M)) :
      ((lockstepMoveAct dIn dW st).inputTape,
        fun j => ((lockstepMoveAct dIn dW st).workTapes j).2) =
        (dIn, lockstepMoveVec dW) := Prod.ext rfl (hpair2 _ _)
  have hlock0 (dIn : SignType) (st : Option (LmtState (k + 1) State M)) :
      ((lockstepMoveAct dIn (fun _ : Fin (k + 1) => (0 : SignType)) st).inputTape,
        fun j => ((lockstepMoveAct dIn (fun _ : Fin (k + 1) => (0 : SignType)) st).workTapes j).2) =
        (dIn, fun _ => 0) := Prod.ext rfl ((hpair2 _ _).trans hzero_add)
  have hmark (i : Fin (k + 1)) (v : Option Bool) (st : Option (LmtState (k + 1) State M)) :
      ((markWriteAct i v st).inputTape, fun j => ((markWriteAct i v st).workTapes j).2) =
        (0, fun _ => 0) := Prod.ext rfl ((hpair2 _ _).trans hzero_add)
  have hall (v : Fin (k + 1) → Option Bool) (st : Option (LmtState (k + 1) State M)) :
      ((allMarkWriteAct v st).inputTape, fun j => ((allMarkWriteAct v st).workTapes j).2) =
        (0, fun _ => 0) := Prod.ext rfl ((hpair2 _ _).trans hzero_add)
  have hdata (v : Fin (k + 1) → Option (Option Bool)) (st : Option (LmtState (k + 1) State M)) :
      ((dataWriteAct v st).inputTape, fun j => ((dataWriteAct v st).workTapes j).2) =
        (0, fun _ => 0) := Prod.ext rfl ((hpair2 _ _).trans hzero_add)
  cases q with
  | boot => cases inp <;> simp only [lmtTr, noopAct, lmtTargetMoves]
  | bootMark =>
    dsimp only [lmtTr]
    rw [hall]
    simp only [allMarkWriteAct, lmtTargetMoves]
  | tourDone ans =>
    cases inp with
    | none =>
      dsimp only [lmtTr]
      split_ifs <;> simp only [noopAct, lmtTargetMoves]
    | some _ => simp only [lmtTr, noopAct, lmtTargetMoves]
  | haltFinal ans => rfl
  | peekStartR b => exact hsingle 0 .pos _
  | peekTest b | cbSplitIn _ _ | invMergeT _ _ | invMergeF _ _ | chk0 _ | inv0 _
  | chk1Test _ | inv1Test _ | fromUp _ _ | fromProbe _ _ | afterMoveFwd _ _ =>
    dsimp only [lmtTr]
    split_ifs <;> simp only [noopAct, lmtTargetMoves]
  | peekBackL =>
    dsimp only [lmtTr]
    rw [hsingle 0 .neg]
    simp only [singleMoveAct, lmtTargetMoves, ↓reduceIte]
  | extMarkR i | extMarkL i =>
    dsimp only [lmtTr]
    rw [hmark]
    simp only [markWriteAct, lmtTargetMoves]
  | extStepR i => exact hsingle i .pos _
  | extStepL i => exact hsingle i .neg _
  | scanEnter id =>
    dsimp only [lmtTr]
    split_ifs
    · exact (lmtTargetMoves_scanExit M id).symm
    · simp only [noopAct, lmtTargetMoves]
  | scanMove id => exact hsingle (scanTape id) (scanDir id) _
  | scanTest id =>
    dsimp only [lmtTr]
    split_ifs
    · simp only [noopAct, lmtTargetMoves]
    · exact (lmtTargetMoves_scanExit M id).symm
  | chk1StepL f | inv1StepL f => exact hlock0 (-1) _
  | chk1BackTrue f =>
    dsimp only [lmtTr]
    rw [hlock0 1]
    simp only [lockstepMoveAct, lmtTargetMoves, ↓reduceIte]
  | chk1BackUp f => exact hlock0 1 _
  | atCInit f => cases f <;> simp only [lmtTr, noopAct, lmtTargetMoves]
  | atChild q idx f =>
    dsimp only [lmtTr]
    split_ifs
    · simp only [noopAct, lmtTargetMoves]
    · simp only [noopAct, lmtTargetMoves]
    · rw [hdata]
      simp only [dataWriteAct, lmtTargetMoves]
    · cases q <;> simp only [noopAct, lmtTargetMoves]
  | moveFwd r f | moveBack r f => exact hlock _ _ _
  | enterChild r f =>
    dsimp only [lmtTr]
    split_ifs
    · rw [hdata]
      cases r.val.1 <;> simp only [dataWriteAct, lmtTargetMoves]
    · simp only [noopAct, lmtTargetMoves]

private def toggleIfHalt {State : Type} : PaddedBdState State → Option Bool → Option Bool
  | .halt ans _, f => toggleAns ans f
  | _, f => f

open scoped Classical in
/-- Exact inverse of `lmtTr`: given `(nextState, output, inp, postW)`, recovers `(q, w)`. -/
private noncomputable def lmtTargetPre {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool)
    (st' : Option (LmtState (k + 1) State M)) (out : Option Bool) (inp : Option Bool)
    (postW : Fin ((k + 1) + (k + 1)) → Option Bool) :
    LmtState (k + 1) State M × (Fin ((k + 1) + (k + 1)) → Option Bool) :=
  let exitPre (id : ScanId (k + 1)) : LmtState (k + 1) State M :=
    let i := scanTape id
    if scanKeep id (wMark postW i) (wData postW i) then .scanEnter id else .scanTest id
  match st' with
  | none => (.haltFinal (out.getD false), postW)
  | some .boot =>
    let isExt : Bool := decide (wMark postW 0 = some false)
    (.peekTest (!isExt), postW)
  | some .bootMark =>
    match inp with
    | some _ => (.boot, postW)
    | none => (.tourDone emptyAns, postW)
  | some (.tourDone ans) => (.atCInit (some ans), postW)
  | some (.haltFinal ans) =>
    match inp with
    | none => if ans = emptyAns then (.boot, postW) else (.tourDone ans, postW)
    | some _ => (.tourDone ans, postW)
  | some (.peekStartR false) =>
    (.bootMark, Fin.addCases (wData postW) (fun i => cycleOptBoolInv (wMark postW i)))
  | some (.peekStartR true) => (exitPre (.extRetR (Fin.last k)), postW)
  | some (.peekTest b) => (.peekStartR b, postW)
  | some .peekBackL =>
    let isExt : Bool := decide (wMark postW 0 = some false)
    (.peekTest isExt, postW)
  | some (.extMarkR i) => (exitPre (.extGoR i), postW)
  | some (.extStepR i) =>
    (.extMarkR i,
      Fin.addCases (wData postW) (fun j => if j = i then cycleOptBool (wMark postW j)
        else wMark postW j))
  | some (.extMarkL i) => (exitPre (.extGoL i), postW)
  | some (.extStepL i) =>
    (.extMarkL i,
      Fin.addCases (wData postW) (fun j => if j = i then cycleOptBool (wMark postW j)
        else wMark postW j))
  | some (.scanMove id) =>
    let i := scanTape id
    (if scanKeep id (wMark postW i) (wData postW i) then .scanTest id else .scanEnter id, postW)
  | some (.scanTest id) => (.scanMove id, postW)
  | some (.scanEnter id) =>
    match id with
    | .extGoR i =>
      if h : i.val = 0 then (.atCInit none, postW)
      else (exitPre (.extRetR ⟨i.val - 1, by omega⟩), postW)
    | .extRetL i => (.extStepR i, postW)
    | .extGoL i => (exitPre (.extRetL i), postW)
    | .extRetR i => (.extStepL i, postW)
    | .cbGoL i f =>
      if h : i.val = 0 then (.chk1BackTrue f, postW)
      else (exitPre (.cbRetTrue ⟨i.val - 1, by omega⟩ f), postW)
    | .cbScanR i f => (exitPre (.cbGoL i f), postW)
    | .cbRetTrue i f =>
      (if (wMark postW i).isNone then .cbSplitIn i f else .invMergeT i f, postW)
    | .cbRetFalseL i f =>
      (if (wMark postW i).isNone then .invMergeF i f else .cbSplitIn i f, postW)
    | .cbRetFalseR i f => (exitPre (.cbRetFalseL i f), postW)
    | .invRetTrue i f =>
      if h : i.val + 1 < k + 1 then (exitPre (.invGoR ⟨i.val + 1, h⟩ f), postW)
      else (.peekBackL, postW)
    | .invRetFalseR i f => (exitPre (.cbRetFalseR i f), postW)
    | .invRetFalseL i f => (exitPre (.invRetFalseR i f), postW)
    | .invScanL i f =>
      (if (wMark postW i).isNone then .invMergeT i f else .invMergeF i f, postW)
    | .invGoR i f => (exitPre (.invScanL i f), postW)
  | some (.cbSplitIn i f) => (exitPre (.cbScanR i f), postW)
  | some (.invMergeT i f) => (exitPre (.invRetTrue i f), postW)
  | some (.invMergeF i f) => (exitPre (.invRetFalseL i f), postW)
  | some (.chk0 f) =>
    if hok : lmtInpOk (.init : PaddedBdState State) inp = true then
      let r : LmtStep (k + 1) State := ⟨(.init, inp, wData postW), hok⟩
      (.enterChild r f, Fin.addCases (lmtPostWork M r) (wMark postW))
    else (.atChild .init (initZeroIdx M) f, postW)
  | some (.inv0 f) => (.chk1BackUp f, postW)
  | some (.chk1StepL f) => (if atOriginBool postW then .chk0 f else .inv0 f, postW)
  | some (.inv1StepL f) => (exitPre (.invGoR 0 f), postW)
  | some (.chk1Test f) => (.chk1StepL f, postW)
  | some (.inv1Test f) => (.inv1StepL f, postW)
  | some (.chk1BackTrue f) => (if inp.isNone then .chk1Test f else .inv1Test f, postW)
  | some (.chk1BackUp f) => (if inp.isNone then .inv1Test f else .chk1Test f, postW)
  | some (.atCInit f) => (exitPre (.cbRetTrue (Fin.last k) f), postW)
  | some (.atChild q idx f) =>
    if hinit : q = .init then (if atOriginBool postW then .inv0 f else .chk0 f, postW)
    else if h0 : idx.val = 0 then
      if hok : lmtInpOk q inp = true then
        let r : LmtStep (k + 1) State := ⟨(q, inp, wData postW), hok⟩
        (.enterChild r f, Fin.addCases (lmtPostWork M r) (wMark postW))
      else
        (.atChild q ⟨(inSteps M q).length, Nat.lt_succ_self _⟩ (toggleIfHalt q f), postW)
    else
      let r := (inSteps M q)[idx.val - 1]'(by have := idx.isLt; omega)
      if inFenceBool postW then (.afterMoveFwd r f, postW)
      else (.atChild q ⟨idx.val - 1, by have := idx.isLt; omega⟩ f, postW)
  | some (.fromUp r f) =>
    if inp = r.val.2.1 ∧ ∀ i : Fin (k + 1), wData postW i = lmtPostWork M r i then
      (.atChild r.val.1 ⟨(inSteps M r.val.1).length, Nat.lt_succ_self _⟩ f,
        Fin.addCases r.val.2.2 (wMark postW))
    else (.enterChild r f, postW)
  | some (.moveFwd r f) =>
    (if probeMatchBool M r inp postW then .fromUp r f else .fromProbe r f, postW)
  | some (.afterMoveFwd r f) => (.moveFwd r f, postW)
  | some (.moveBack r f) =>
    if inFenceBool postW then
      let q' := lmtStepNext M r
      let j := stepIdx M r
      (.atChild q' ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ f, postW)
    else (.afterMoveFwd r f, postW)
  | some (.fromProbe r f) => (.moveBack r f, postW)
  | some (.enterChild r f) =>
    (if probeMatchBool M r inp postW then .fromProbe r f else .fromUp r f, postW)

private theorem atChild_congr {K : ℕ} {State : Type} [Fintype State]
    {M : MultiTapeTM K Bool State} {q₁ q₂ : PaddedBdState State}
    {j₁ : Fin ((inSteps M q₁).length + 1)} {j₂ : Fin ((inSteps M q₂).length + 1)}
    {f : Option Bool} (hq : q₁ = q₂) (hj : j₁.val = j₂.val) :
    LmtState.atChild (M := M) q₁ j₁ f = LmtState.atChild q₂ j₂ f := by
  subst hq; congr 1; exact Fin.ext hj

private theorem lmtTargetPre_scanExit {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) (inp : Option Bool)
    (w : Fin ((k + 1) + (k + 1)) → Option Bool) (id : ScanId (k + 1)) (isTest : Bool)
    (hk : scanKeep id (wMark w (scanTape id)) (wData w (scanTape id)) = !isTest) :
    lmtTargetPre M emptyAns (some (scanExit M id)) none inp w =
      (if isTest then .scanTest id else .scanEnter id, w) := by
  cases id with
  | extGoR i | extRetL i | extGoL i | cbGoL i _ | cbScanR i _ | cbRetFalseL i _
  | cbRetFalseR i _ | invRetTrue i _ | invRetFalseR i _ | invRetFalseL i _ | invScanL i _ =>
    cases isTest <;>
      simp only [scanExit, lmtTargetPre, hk, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
  | extRetR i | cbRetTrue i _ =>
    dsimp only [scanExit]
    by_cases h : i.val + 1 < k + 1
    · rw [dite_eq_left h]
      have hne0 : (⟨i.val + 1, h⟩ : Fin (k + 1)).val ≠ 0 := by simp
      have hsub : (⟨(⟨i.val + 1, h⟩ : Fin (k + 1)).val - 1, by simp; omega⟩ : Fin (k + 1)) = i :=
        Fin.ext (by simp)
      dsimp only [lmtTargetPre]
      rw [dite_eq_right hne0, hsub]
      cases isTest <;> simp [hk]
    · rw [dite_eq_right h]
      have hlast : i = Fin.last k := Fin.ext (by have := i.isLt; simp; omega)
      subst hlast
      cases isTest <;> simp [lmtTargetPre, hk]
  | invGoR i f =>
    dsimp only [scanExit]
    by_cases h : 0 < i.val
    · rw [dite_eq_left h]
      have hlt : (⟨i.val - 1, by omega⟩ : Fin (k + 1)).val + 1 < k + 1 := by
        have := i.isLt
        simp
        omega
      have hadd : (⟨(⟨i.val - 1, by omega⟩ : Fin (k + 1)).val + 1, hlt⟩ : Fin (k + 1)) = i :=
        Fin.ext (by simp; omega)
      dsimp only [lmtTargetPre]
      rw [dite_eq_left hlt, hadd]
      cases isTest <;> simp [hk]
    · rw [dite_eq_right h]
      have h0 : i = 0 := Fin.ext (by dsimp only [Fin.val_zero]; omega)
      subst h0
      cases isTest <;> simp [lmtTargetPre, hk]

private theorem lmtTM_pre_eq_atChild {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool)
    (q : PaddedBdState State) (idx : Fin ((inSteps M q).length + 1)) (f : Option Bool)
    (inp : Option Bool) (w : Fin ((k + 1) + (k + 1)) → Option Bool) :
    let a := lmtTr M emptyAns (.atChild q idx f) inp w
    lmtTargetPre M emptyAns a.state a.output inp (fun i => (a.workTapes i).1.getD (w i)) =
      (.atChild q idx f, w) := by
  dsimp only [lmtTr]
  by_cases hlt : idx.val < (inSteps M q).length
  · rw [dite_eq_left hlt]
    set r := (inSteps M q)[idx.val]'hlt
    have hq_eq : lmtStepNext M r = q := (mem_inSteps M q r).mp (List.getElem_mem hlt)
    have hj_eq : (stepIdx M r).val = idx.val := stepIdx_getElem M q ⟨idx.val, hlt⟩
    cases hf : inFenceBool w with
    | true =>
      simp only [↓reduceIte, noopAct, Option.getD_none, lmtTargetPre, hf]
      exact Prod.ext (atChild_congr hq_eq hj_eq) rfl
    | false =>
      have hne_init : q ≠ .init := by
        intro hi
        subst hi
        simp [inSteps_init] at hlt
      simp only [Bool.false_eq_true, ↓reduceIte, noopAct, Option.getD_none, lmtTargetPre,
        hne_init, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, hf,
        Nat.add_sub_cancel, Fin.eta]
  · rw [dite_eq_right hlt]
    have hidx_eq : idx = ⟨(inSteps M q).length, Nat.lt_succ_self _⟩ :=
      Fin.ext (by have := idx.isLt; dsimp only; omega)
    by_cases hok : lmtInpOk q inp = true
    · rw [dite_eq_left hok]
      let r : LmtStep (k + 1) State := ⟨(q, inp, wData w), hok⟩
      have hmat : inp = inp ∧ ∀ i : Fin (k + 1),
          wData (fun j => (pairWorkAction
            (fun m => (((paddedBoundaryTr M q inp (wData w)).workTapes m).1, (0 : SignType)))
            (fun _ => (none, (0 : SignType))) j).1.getD (w j)) i =
          lmtPostWork M r i :=
        ⟨rfl, fun i => by simp [wData, pairWorkAction_castAdd, lmtPostWork, r]⟩
      dsimp only [dataWriteAct, lmtTargetPre]
      rw [ite_eq_left hmat]
      refine Prod.ext (by rw [hidx_eq]) ?_
      funext j
      rcases fin_castAdd_or_natAdd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · simp [wData]
      · simp [pairWorkAction_addNat, fin_addCases_addNat, wMark]
    · rw [dite_eq_right hok]
      cases q with
      | init =>
        simp only [noopAct, Option.getD_none, lmtTargetPre]
        rw [dite_eq_right hok]
        have hi0 : idx = initZeroIdx M := Fin.ext (by
          have := idx.isLt
          simp [inSteps_init, initZeroIdx] at this ⊢
          omega)
        exact Prod.ext (congrArg (fun x => LmtState.atChild _ x f) hi0.symm) rfl
      | halt ans bd =>
        simp only [noopAct, Option.getD_none, lmtTargetPre, reduceCtorEq, ↓reduceDIte, hok,
          toggleIfHalt, toggleAns_invol, hidx_eq]
      | run _ _ _ | checkBd _ _ _ =>
        simp only [noopAct, Option.getD_none, lmtTargetPre, reduceCtorEq, ↓reduceDIte, hok,
          toggleIfHalt, hidx_eq]

private theorem lmtTM_pre_eq_enterChild {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool)
    (r : LmtStep (k + 1) State) (f : Option Bool) (inp : Option Bool)
    (w : Fin ((k + 1) + (k + 1)) → Option Bool) :
    let a := lmtTr M emptyAns (.enterChild r f) inp w
    lmtTargetPre M emptyAns a.state a.output inp (fun i => (a.workTapes i).1.getD (w i)) =
      (.enterChild r f, w) := by
  dsimp only [lmtTr]
  by_cases hmat : inp = r.val.2.1 ∧ ∀ i : Fin (k + 1), wData w i = lmtPostWork M r i
  · rw [ite_eq_left hmat]
    obtain ⟨hinp, hpw⟩ := hmat
    have hadd : Fin.addCases (lmtPostWork M r) (wMark w) = w := by
      funext j
      rcases fin_castAdd_or_natAdd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [Fin.addCases_left]
        exact (hpw m).symm
      · rw [Fin.addCases_right]
        rfl
    rcases r with ⟨⟨rq, rinp, rwM⟩, hok⟩
    dsimp only at hinp hadd hpw ⊢
    subst hinp
    have h1 : wData (fun j => (pairWorkAction (fun i => (some (rwM i), (0 : SignType)))
        (fun _ => (none, (0 : SignType))) j).1.getD (w j)) = rwM :=
      funext fun i => by simp [wData, pairWorkAction_castAdd]
    have h2 : wMark (fun j => (pairWorkAction (fun i => (some (rwM i), (0 : SignType)))
        (fun _ => (none, (0 : SignType))) j).1.getD (w j)) = wMark w :=
      funext fun i => by simp [wMark, pairWorkAction_addNat]
    cases rq with
    | init =>
      dsimp only [dataWriteAct, lmtTargetPre]
      rw [dite_eq_left hok, h1, h2]
      exact Prod.ext rfl hadd
    | run _ _ _ | checkBd _ _ _ | halt _ _ =>
      dsimp only [dataWriteAct, lmtTargetPre]
      rw [dite_eq_right (by intro h; cases h), dite_eq_left rfl, dite_eq_left hok, h1, h2]
      exact Prod.ext rfl hadd
  · rw [ite_eq_right hmat]
    simp only [noopAct, Option.getD_none, lmtTargetPre, hmat, ↓reduceIte]

private theorem lmtTM_pre_eq {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool)
    (q : LmtState (k + 1) State M) (inp : Option Bool)
    (w : Fin ((k + 1) + (k + 1)) → Option Bool) :
    let a := (lmtTM M emptyAns).tr q inp w
    lmtTargetPre M emptyAns a.state a.output inp (fun i => (a.workTapes i).1.getD (w i)) =
      (q, w) := by
  have htr : (lmtTM M emptyAns).tr q inp w = lmtTr M emptyAns q inp w := tr_ofTr _ _ _ _ _
  simp only [htr]
  have hsingle_w : ∀ (i : Fin (k + 1)) (d : SignType) (st : Option (LmtState (k + 1) State M)),
      (fun j => ((singleMoveAct i d st).workTapes j).1.getD (w j)) = w := fun i d st =>
    funext fun j => by
      rcases fin_castAdd_or_natAdd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · simp [singleMoveAct, pairWorkAction_castAdd]
      · simp [singleMoveAct, pairWorkAction_addNat]
  have hlock_w : ∀ (dIn : SignType) (dW : Fin (k + 1) → SignType)
      (st : Option (LmtState (k + 1) State M)),
      (fun j => ((lockstepMoveAct dIn dW st).workTapes j).1.getD (w j)) = w := fun dIn dW st =>
    funext fun j => by
      rcases fin_castAdd_or_natAdd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · simp [lockstepMoveAct, pairWorkAction_castAdd]
      · simp [lockstepMoveAct, pairWorkAction_addNat]
  cases q with
  | boot => cases inp <;> simp [lmtTr, noopAct, lmtTargetPre]
  | bootMark =>
    dsimp only [lmtTr, lmtTargetPre]
    refine Prod.ext rfl (funext fun j => ?_)
    rcases fin_castAdd_or_natAdd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · simp [allMarkWriteAct, pairWorkAction_castAdd, wData]
    · simp [allMarkWriteAct, pairWorkAction_addNat, fin_addCases_addNat, wMark,
        cycleOptBoolInv_cycleOptBool]
  | tourDone ans =>
    cases inp with
    | none =>
      dsimp only [lmtTr]
      by_cases ha : ans = emptyAns
      · subst ha
        simp [noopAct, lmtTargetPre]
      · simp [noopAct, lmtTargetPre, ha]
    | some _ => simp [lmtTr, noopAct, lmtTargetPre]
  | haltFinal ans => simp [lmtTr, lmtTargetPre]
  | peekStartR _ | peekBackL | extStepR _ | extStepL _ | scanMove _ =>
    dsimp only [lmtTr]
    rw [hsingle_w]
    simp [singleMoveAct, lmtTargetPre]
  | peekTest b =>
    dsimp only [lmtTr]
    cases b <;> cases he : decide (wMark w 0 = some false) <;> simp [noopAct, lmtTargetPre, he]
  | extMarkR i | extMarkL i =>
    dsimp only [lmtTr, lmtTargetPre]
    refine Prod.ext rfl (funext fun j => ?_)
    rcases fin_castAdd_or_natAdd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · simp [markWriteAct, pairWorkAction_castAdd, wData]
    · by_cases hm : m = i
      · subst hm
        simp [markWriteAct, pairWorkAction_addNat, fin_addCases_addNat, wMark,
          cycleOptBool_cycleOptBoolInv]
      · simp [markWriteAct, pairWorkAction_addNat, fin_addCases_addNat, wMark, hm]
  | scanEnter id =>
    dsimp only [lmtTr]
    cases hk : scanKeep id (wMark w (scanTape id)) (wData w (scanTape id)) with
    | true =>
      simp only [↓reduceIte, noopAct, Option.getD_none]
      exact lmtTargetPre_scanExit M emptyAns inp w id false hk
    | false => simp [noopAct, lmtTargetPre, hk]
  | scanTest id =>
    dsimp only [lmtTr]
    cases hk : scanKeep id (wMark w (scanTape id)) (wData w (scanTape id)) with
    | true => simp [noopAct, lmtTargetPre, hk]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, noopAct, Option.getD_none]
      exact lmtTargetPre_scanExit M emptyAns inp w id true hk
  | cbSplitIn i _ | invMergeT i _ | invMergeF i _ =>
    dsimp only [lmtTr]
    cases hm : (wMark w i).isNone <;> simp [noopAct, lmtTargetPre, hm]
  | chk0 _ | inv0 _ =>
    dsimp only [lmtTr]
    cases ho : atOriginBool w <;> simp [noopAct, lmtTargetPre, ho]
  | chk1StepL _ | inv1StepL _ | chk1BackUp _ | chk1BackTrue _ | moveFwd _ _ | moveBack _ _ =>
    dsimp only [lmtTr]
    rw [hlock_w]
    simp [lockstepMoveAct, lmtTargetPre]
  | chk1Test _ | inv1Test _ =>
    dsimp only [lmtTr]
    cases hi : inp.isNone <;> simp [noopAct, lmtTargetPre, hi]
  | atCInit f => cases f <;> simp [lmtTr, noopAct, lmtTargetPre]
  | atChild q idx f => exact lmtTM_pre_eq_atChild M emptyAns q idx f inp w
  | fromUp r _ | fromProbe r _ =>
    dsimp only [lmtTr]
    cases hm : probeMatchBool M r inp w <;> simp [noopAct, lmtTargetPre, hm]
  | afterMoveFwd r f =>
    dsimp only [lmtTr]
    have hne_init : lmtStepNext M r ≠ .init := paddedBoundaryNext_ne_init M _ _ _
    cases hf : inFenceBool w with
    | true =>
      simp only [↓reduceIte, noopAct, Option.getD_none, lmtTargetPre, hne_init,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, hf, Nat.add_sub_cancel,
        Prod.mk.injEq, and_true]
      congr 1
      exact getElem_stepIdx M r
    | false => simp [noopAct, lmtTargetPre, hf]
  | enterChild r f => exact lmtTM_pre_eq_enterChild M emptyAns r f inp w

/-- Boundary-safety invariant on configurations of `lmtTM` for non-empty inputs
(`1 ≤ input.length`), preserved inductively by every step and implying `NoInputClamp`. -/
private def LmtInv {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) {input : List Bool}
    (c : Cfg ((k + 1) + (k + 1)) Bool (LmtState (k + 1) State M) input) : Prop :=
  match c.state with
  | none => True
  | some (.atChild q _ _) => BdWeakQ q c.inputPos
  | some (.fromUp r _) | some (.enterChild r _) => BdWeakQ r.val.1 c.inputPos
  | some (.afterMoveFwd r _) | some (.moveBack r _) => BdWeakQ (lmtStepNext M r) c.inputPos
  | some (.moveFwd r _) | some (.fromProbe r _) =>
    let d := (paddedBoundaryTr M r.val.1 r.val.2.1 r.val.2.2).inputTape
    ((c.inputPos.val = 0 → d ≠ .neg) ∧ (c.inputPos.val = input.length + 1 → d ≠ .pos)) ∧
      BdWeakQ (lmtStepNext M r) (moveInputPos c.inputPos d)
  | some (.chk1Test _) | some (.inv1Test _) | some (.chk1BackTrue _) | some (.chk1BackUp _) =>
    c.inputPos.val ≤ input.length - 1
  | some _ => 1 ≤ c.inputPos.val ∧ c.inputPos.val ≤ input.length

private theorem lmtInv_noInputClamp {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool)
    {input : List Bool} (hne : 1 ≤ input.length)
    {c : Cfg ((k + 1) + (k + 1)) Bool (LmtState (k + 1) State M) input}
    (hinv : LmtInv M c) : (lmtTM M emptyAns).NoInputClamp c := by
  cases hst : c.state with
  | none => simp only [NoInputClamp, hst]
  | some q =>
    simp only [NoInputClamp, hst, lmtTM, tr_ofTr]
    simp only [LmtInv, hst] at hinv
    have h0 : (c.inputPos.val = 0 → (0 : SignType) ≠ .neg) ∧
        (c.inputPos.val = input.length + 1 → (0 : SignType) ≠ .pos) :=
      ⟨fun _ => by decide, fun _ => by decide⟩
    cases q with
    | boot => cases c.inputSymbol <;> exact h0
    | tourDone _ => cases c.inputSymbol <;> (dsimp only [lmtTr]; try split_ifs) <;> exact h0
    | bootMark | haltFinal _ | peekStartR _ | peekBackL | extMarkR _ | extStepR _
    | extMarkL _ | extStepL _ | scanMove _ => exact h0
    | peekTest _ | scanEnter _ | scanTest _ | cbSplitIn _ _ | invMergeT _ _ | invMergeF _ _
    | chk0 _ | inv0 _ | chk1Test _ | inv1Test _ | fromUp _ _ | afterMoveFwd _ _ | fromProbe _ _ =>
      dsimp only [lmtTr]; split_ifs <;> exact h0
    | atCInit f => cases f <;> exact h0
    | atChild q' idx f =>
      dsimp only [lmtTr]; split_ifs
      · exact h0
      · exact h0
      · exact h0
      · cases q' <;> exact h0
    | enterChild r f => dsimp only [lmtTr]; split_ifs <;> exact h0
    | chk1StepL _ | inv1StepL _ =>
      dsimp only [lmtTr, lockstepMoveAct]
      exact ⟨fun hp => by omega, fun _ => by decide⟩
    | chk1BackTrue _ | chk1BackUp _ =>
      dsimp only [lmtTr, lockstepMoveAct]
      exact ⟨fun _ => by decide, fun hp => by omega⟩
    | moveFwd r _ => exact hinv.1
    | moveBack r _ => exact (bdWeakQ_backward M hne r hinv).1

private theorem lmtInv_step_scanExit {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) {input : List Bool}
    {c : Cfg ((k + 1) + (k + 1)) Bool (LmtState (k + 1) State M) input}
    (hinv : 1 ≤ c.inputPos.val ∧ c.inputPos.val ≤ input.length) (id' : ScanId (k + 1)) :
    LmtInv M ((noopAct (K := k + 1) (some (scanExit M id'))).apply c) := by
  cases id' with
  | extRetR _ | cbRetTrue _ _ | invGoR _ _ =>
    dsimp only [scanExit]
    split_ifs <;> simp [LmtInv, noopAct, Action.apply_state, Action.apply_inputPos, hinv]
  | extGoR _ | extRetL _ | extGoL _ | cbGoL _ _ | cbScanR _ _ | cbRetFalseL _ _
  | cbRetFalseR _ _ | invRetTrue _ _ | invRetFalseR _ _ | invRetFalseL _ _ | invScanL _ _ =>
    simp [scanExit, LmtInv, noopAct, Action.apply_state, Action.apply_inputPos, hinv]

private theorem lmtInv_step_fromUp {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool)
    {input : List Bool} (hne : 1 ≤ input.length)
    {c : Cfg ((k + 1) + (k + 1)) Bool (LmtState (k + 1) State M) input}
    {r : LmtStep (k + 1) State} {f : Option Bool} (hinv : BdWeakQ r.val.1 c.inputPos) :
    LmtInv M ((lmtTr M emptyAns (.fromUp r f) c.inputSymbol c.workTapeSymbols).apply c) := by
  dsimp only [lmtTr]
  by_cases hm : probeMatchBool M r c.inputSymbol c.workTapeSymbols = true
  · rw [ite_eq_left hm]
    simp only [LmtInv, noopAct, Action.apply_state, Action.apply_inputPos, moveInputPos_zero]
    have hinp : c.inputSymbol = r.val.2.1 := by
      simp only [probeMatchBool, Bool.and_eq_true, decide_eq_true_eq] at hm
      exact hm.2.1
    rw [Cfg.inputSymbol_eq_inputAt] at hinp
    have hok := r.property
    dsimp only [lmtStepNext]
    rw [← hinp] at hok ⊢
    exact bdWeakQ_forward M hne (w := r.val.2.2) hinv hok
  · rw [ite_eq_right hm]
    simp only [LmtInv, noopAct, Action.apply_state, Action.apply_inputPos, moveInputPos_zero]
    exact hinv

private theorem lmtInv_step_fromProbe {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool)
    {input : List Bool} (hne : 1 ≤ input.length)
    {c : Cfg ((k + 1) + (k + 1)) Bool (LmtState (k + 1) State M) input}
    {r : LmtStep (k + 1) State} {f : Option Bool}
    (hinv : let d := (paddedBoundaryTr M r.val.1 r.val.2.1 r.val.2.2).inputTape
      ((c.inputPos.val = 0 → d ≠ .neg) ∧ (c.inputPos.val = input.length + 1 → d ≠ .pos)) ∧
        BdWeakQ (lmtStepNext M r) (moveInputPos c.inputPos d)) :
    LmtInv M ((lmtTr M emptyAns (.fromProbe r f) c.inputSymbol c.workTapeSymbols).apply c) := by
  dsimp only [lmtTr]
  by_cases hm : probeMatchBool M r c.inputSymbol c.workTapeSymbols = true
  · rw [ite_eq_left hm]
    simp only [LmtInv, noopAct, Action.apply_state, Action.apply_inputPos, moveInputPos_zero]
    have hinp : c.inputSymbol = r.val.2.1 := by
      simp only [probeMatchBool, Bool.and_eq_true, decide_eq_true_eq] at hm
      exact hm.2.1
    rw [Cfg.inputSymbol_eq_inputAt] at hinp
    have hbw := bdWeakQ_backward M hne r hinv.2
    have hpos_eq := (moveInputPos_neg_cancel c.inputPos
      (paddedBoundaryTr M r.val.1 r.val.2.1 r.val.2.2).inputTape hinv.1).2.2
    have hmat' := hbw.2.2.2
    rw [hpos_eq] at hmat'
    exact hmat' hinp
  · rw [ite_eq_right hm]
    simp only [LmtInv, noopAct, Action.apply_state, Action.apply_inputPos, moveInputPos_zero]
    exact hinv

private theorem lmtInv_step {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool)
    {input : List Bool} (hne : 1 ≤ input.length)
    {c : Cfg ((k + 1) + (k + 1)) Bool (LmtState (k + 1) State M) input}
    (hinv : LmtInv M c) : LmtInv M ((lmtTM M emptyAns).step c) := by
  cases hst : c.state with
  | none =>
    have hself : (lmtTM M emptyAns).step c = c := by
      simpa [runFrom] using runFrom_eq_of_halt (lmtTM M emptyAns) c (Nat.zero_le 1) hst
    rw [hself]
    exact hinv
  | some q =>
    rw [step_of_state hst, show (lmtTM M emptyAns).tr q _ _ = lmtTr M emptyAns q _ _ from
      tr_ofTr _ _ _ _ _]
    simp only [LmtInv, hst] at hinv
    cases q with
    | boot =>
      cases c.inputSymbol <;>
        simp [lmtTr, LmtInv, noopAct, Action.apply_state, Action.apply_inputPos, hinv]
    | bootMark =>
      simp [lmtTr, LmtInv, allMarkWriteAct, Action.apply_state, Action.apply_inputPos, hinv]
    | tourDone ans =>
      cases c.inputSymbol with
      | none =>
        dsimp only [lmtTr]
        split_ifs <;> simp [LmtInv, noopAct, Action.apply_state, Action.apply_inputPos, hinv]
      | some _ => simp [lmtTr, LmtInv, noopAct, Action.apply_state, Action.apply_inputPos, hinv]
    | haltFinal _ => simp [lmtTr, LmtInv, Action.apply_state]
    | peekStartR _ | peekBackL | extStepR _ | extStepL _ | scanMove _ =>
      simp [lmtTr, LmtInv, singleMoveAct, Action.apply_state, Action.apply_inputPos, hinv]
    | extMarkR _ | extMarkL _ =>
      simp [lmtTr, LmtInv, markWriteAct, Action.apply_state, Action.apply_inputPos, hinv]
    | peekTest _ | cbSplitIn _ _ | invMergeT _ _ | invMergeF _ _ | chk1Test _ | inv1Test _
    | afterMoveFwd _ _ =>
      dsimp only [lmtTr]
      split_ifs <;> simp [LmtInv, noopAct, Action.apply_state, Action.apply_inputPos, hinv]
    | scanEnter id | scanTest id =>
      dsimp only [lmtTr]
      split_ifs
      · first | exact lmtInv_step_scanExit M hinv id |
          simp [LmtInv, noopAct, Action.apply_state, Action.apply_inputPos, hinv]
      · first | exact lmtInv_step_scanExit M hinv id |
          simp [LmtInv, noopAct, Action.apply_state, Action.apply_inputPos, hinv]
    | chk0 _ | inv0 _ =>
      dsimp only [lmtTr]
      split_ifs <;> simp [LmtInv, noopAct, Action.apply_state, Action.apply_inputPos, BdWeakQ, hinv]
    | chk1StepL _ | inv1StepL _ =>
      simp only [lmtTr, LmtInv, lockstepMoveAct, Action.apply_state, Action.apply_inputPos]
      have hv := val_moveInputPos_eq c.inputPos (-1 : SignType)
      have hneg : (-1 : SignType) = .neg := by decide
      rw [hneg] at hv ⊢
      simp only [SignType.cast] at hv
      omega
    | chk1BackTrue _ | chk1BackUp _ =>
      simp only [lmtTr, LmtInv, lockstepMoveAct, Action.apply_state, Action.apply_inputPos]
      have hv := val_moveInputPos_eq c.inputPos (1 : SignType)
      have hpos : (1 : SignType) = .pos := by decide
      rw [hpos] at hv ⊢
      simp only [SignType.cast] at hv
      omega
    | atCInit f =>
      cases f <;> simp [lmtTr, LmtInv, noopAct, Action.apply_state, Action.apply_inputPos, hinv]
    | atChild q' idx f =>
      dsimp only [lmtTr]
      split_ifs with hlt hf hok
      · simp only [LmtInv, noopAct, Action.apply_state, Action.apply_inputPos, moveInputPos_zero]
        rw [(mem_inSteps M q' _).mp (List.getElem_mem hlt)]
        exact hinv
      · simpa only [LmtInv, noopAct, Action.apply_state, Action.apply_inputPos,
          moveInputPos_zero] using hinv
      · simpa only [LmtInv, dataWriteAct, Action.apply_state, Action.apply_inputPos,
          moveInputPos_zero] using hinv
      · cases q' with
        | init =>
          simpa only [LmtInv, BdWeakQ, noopAct, Action.apply_state, Action.apply_inputPos,
            moveInputPos_zero] using hinv
        | run _ _ _ | checkBd _ _ _ | halt _ _ =>
          simpa only [LmtInv, noopAct, Action.apply_state, Action.apply_inputPos,
            moveInputPos_zero] using hinv
    | fromUp _ _ => exact lmtInv_step_fromUp M emptyAns hne hinv
    | moveFwd _ _ =>
      simp only [LmtInv, Action.apply_state, Action.apply_inputPos]
      exact hinv.2
    | moveBack r _ =>
      simp only [lmtTr, LmtInv, Action.apply_state, Action.apply_inputPos]
      have hbw := bdWeakQ_backward M hne r hinv
      exact ⟨hbw.2.1, by dsimp only [lockstepMoveAct]; rw [hbw.2.2.1]; exact hinv⟩
    | fromProbe _ _ => exact lmtInv_step_fromProbe M emptyAns hne hinv
    | enterChild r _ =>
      dsimp only [lmtTr]
      split_ifs
      · cases hr : r.val.1 <;>
          simpa only [LmtInv, dataWriteAct, Action.apply_state, Action.apply_inputPos,
            moveInputPos_zero, hr, BdWeakQ] using hinv
      · simpa only [LmtInv, noopAct, Action.apply_state, Action.apply_inputPos,
          moveInputPos_zero] using hinv

private theorem lmtTM_runFrom_nil {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) :
    (lmtTM M emptyAns).runFrom ((lmtTM M emptyAns).initCfg []) 1 =
      Cfg.mk (some (.haltFinal emptyAns)) ⟨1, by decide⟩ (fun _ _ => none) (fun _ => 0) [] ∧
    (lmtTM M emptyAns).runFrom ((lmtTM M emptyAns).initCfg []) 2 =
      Cfg.mk none ⟨1, by decide⟩ (fun _ _ => none) (fun _ => 0) [emptyAns] := by
  let L := lmtTM M emptyAns
  have h1 : L.runFrom (L.initCfg []) 1 =
      Cfg.mk (some (.haltFinal emptyAns)) ⟨1, by decide⟩ (fun _ _ => none) (fun _ => 0) [] := by
    rw [runFrom, Function.iterate_one, step_of_state (q := .boot) rfl,
      show L.tr .boot _ _ = lmtTr M emptyAns .boot _ _ from tr_ofTr _ _ _ _ _,
      inputSymbol_eq_none_of_boundary (Or.inr rfl)]
    apply Cfg.ext <;> rfl
  refine ⟨h1, ?_⟩
  rw [runFrom, Function.iterate_succ_apply', ← runFrom, h1,
    step_of_state (q := .haltFinal emptyAns) rfl,
    show L.tr (.haltFinal emptyAns) _ _ = lmtTr M emptyAns (.haltFinal emptyAns) _ _ from
      tr_ofTr _ _ _ _ _]
  apply Cfg.ext <;> rfl

private theorem lmtTM_noInputClamp {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) (input : List Bool) (t : ℕ) :
    (lmtTM M emptyAns).NoInputClamp
      ((lmtTM M emptyAns).runFrom ((lmtTM M emptyAns).initCfg input) t) := by
  let L := lmtTM M emptyAns
  rcases Nat.eq_zero_or_pos input.length with hlen0 | hne
  · obtain rfl : input = [] := List.eq_nil_of_length_eq_zero hlen0
    obtain ⟨h1, h2⟩ := lmtTM_runFrom_nil M emptyAns
    rcases t with _ | _ | m
    · simp only [runFrom, Function.iterate_zero_apply, NoInputClamp, lmtTM, tr_ofTr]
      have hst0 : ((ofTr (LmtState.boot : LmtState (k + 1) State M) (lmtTr M emptyAns)).initCfg
          []).state = some .boot := rfl
      have hboot0 : ∀ inp' w', (lmtTr M emptyAns .boot inp' w').inputTape = 0 := by
        intro inp' w'; cases inp' <;> rfl
      rw [hst0]; dsimp only; rw [hboot0]
      exact ⟨fun _ => by decide, fun _ => by decide⟩
    · rw [h1]; simp only [NoInputClamp, lmtTM, tr_ofTr, lmtTr]
      exact ⟨fun _ => by decide, fun _ => by decide⟩
    · rw [runFrom_eq_of_halt L _ (by omega : 2 ≤ m + 2)
        (by change (L.runFrom (L.initCfg []) 2).state = none; rw [h2]), h2]
      trivial
  · have hinv : ∀ m, LmtInv M (L.runFrom (L.initCfg input) m) := by
      intro m
      induction m with
      | zero => simp [LmtInv, runFrom, Cfg.init, L, lmtTM]; omega
      | succ m ih =>
        rw [runFrom, Function.iterate_succ_apply', ← runFrom]
        exact lmtInv_step M emptyAns hne ih
    exact lmtInv_noInputClamp M emptyAns hne (hinv t)

/-- `lmtTM M emptyAns` is unconditionally globally reversible for every `(k + 1)`-tape binary
`MultiTapeTM` `M` and empty-input answer `emptyAns` [LangeMcKenzieTapp2000]. -/
private theorem lmtTM_isReversible {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) :
    (lmtTM M emptyAns).IsReversible :=
  IsReversible.of_local_witness (lmtTM_noInputClamp M emptyAns)
    (fun q₁ q₂ inp₁ inp₂ w₁ w₂ hst => by
      have hhalt : ∀ q inp w,
          (((lmtTM M emptyAns).tr q inp w).state = none ↔ ∃ ans, q = .haltFinal ans) ∧
          (((lmtTM M emptyAns).tr q inp w).output.isSome = true ↔ ∃ ans, q = .haltFinal ans) := by
        intro q inp w
        rw [lmtTM, tr_ofTr]
        cases q with
        | haltFinal ans => dsimp only [lmtTr]; simp
        | boot => cases inp <;> simp [lmtTr, noopAct]
        | tourDone _ => cases inp <;> (dsimp only [lmtTr]; try split_ifs) <;> simp [noopAct]
        | bootMark | peekStartR _ | peekBackL | extMarkR _ | extStepR _ | extMarkL _ | extStepL _
        | scanMove _ | chk1StepL _ | inv1StepL _ | chk1BackTrue _ | chk1BackUp _
        | moveFwd _ _ | moveBack _ _ =>
          dsimp only [lmtTr]; simp [allMarkWriteAct, singleMoveAct, markWriteAct, lockstepMoveAct]
        | peekTest _ | scanEnter _ | scanTest _ | cbSplitIn _ _ | invMergeT _ _ | invMergeF _ _
        | chk0 _ | inv0 _ | chk1Test _ | inv1Test _ | fromUp _ _ | afterMoveFwd _ _
        | fromProbe _ _ | enterChild _ _ =>
          dsimp only [lmtTr]; split_ifs <;> simp [noopAct, dataWriteAct]
        | atCInit f => cases f <;> simp [lmtTr, noopAct]
        | atChild q' _ _ =>
          dsimp only [lmtTr]; split_ifs
          · simp [noopAct]
          · simp [noopAct]
          · simp [dataWriteAct]
          · cases q' <;> simp [noopAct]
      rw [Bool.eq_iff_iff, (hhalt q₁ inp₁ w₁).2, (hhalt q₂ inp₂ w₂).2,
        ← (hhalt q₁ inp₁ w₁).1, ← (hhalt q₂ inp₂ w₂).1, hst])
    (lmtTargetMoves M) (lmtTM_moves_eq M emptyAns)
    (lmtTargetPre M emptyAns) (lmtTM_pre_eq M emptyAns)

/-! ### 4. Simulation of scans, fence extension, `checkInit`, and Euler tree tour -/

private def lmtCfg {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) {input : List Bool}
    (st : Option (LmtState (k + 1) State M))
    (inPos : Fin (input.length + 2))
    (dTapes mTapes : Fin (k + 1) → ℤ → Option Bool)
    (heads : Fin (k + 1) → ℤ)
    (out : List Bool) :
    Cfg ((k + 1) + (k + 1)) Bool (LmtState (k + 1) State M) input where
  state := st
  inputPos := inPos
  workTapes := Fin.addCases dTapes mTapes
  workTapePos := Fin.addCases heads heads
  output := out

private def InRange {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapeTM (k + 1) Bool State} {input : List Bool} (B : ℕ)
    (c : Cfg ((k + 1) + (k + 1)) Bool (LmtState (k + 1) State M) input) : Prop :=
  ∀ j : Fin ((k + 1) + (k + 1)), -(B : ℤ) ≤ c.workTapePos j ∧ c.workTapePos j ≤ (B : ℤ)

private theorem inRange_lmtCfg {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapeTM (k + 1) Bool State} {input : List Bool} {B : ℕ}
    {st : Option (LmtState (k + 1) State M)} {inPos : Fin (input.length + 2)}
    {dTapes mTapes : Fin (k + 1) → ℤ → Option Bool} {heads : Fin (k + 1) → ℤ} {out : List Bool}
    (h : ∀ i : Fin (k + 1), -(B : ℤ) ≤ heads i ∧ heads i ≤ (B : ℤ)) :
    InRange B (lmtCfg M st inPos dTapes mTapes heads out) := by
  intro j
  rcases fin_castAdd_or_natAdd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · simpa only [lmtCfg, Fin.addCases_left] using h m
  · simpa only [lmtCfg, fin_addCases_addNat, Fin.addCases_right] using h m

/-- Reachability of `c₂` from `c₁` under `lmtTM M emptyAns` keeping all work-tape heads in
`[-B, B]` at every intermediate step. -/
private def ReachesWithin {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool} (B : ℕ)
    (c₁ c₂ : Cfg ((k + 1) + (k + 1)) Bool (LmtState (k + 1) State M) input) : Prop :=
  ∃ τ : ℕ, (lmtTM M emptyAns).runFrom c₁ τ = c₂ ∧
    ∀ s ≤ τ, InRange B ((lmtTM M emptyAns).runFrom c₁ s)

private theorem ReachesWithin.refl {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapeTM (k + 1) Bool State} {emptyAns : Bool} {input : List Bool} {B : ℕ}
    {c : Cfg ((k + 1) + (k + 1)) Bool (LmtState (k + 1) State M) input}
    (h : InRange B c) : ReachesWithin M emptyAns B c c :=
  ⟨0, rfl, fun s hs => by obtain rfl : s = 0 := Nat.le_zero.mp hs; exact h⟩

private theorem ReachesWithin.step {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapeTM (k + 1) Bool State} {emptyAns : Bool} {input : List Bool} {B : ℕ}
    {c₁ c₂ : Cfg ((k + 1) + (k + 1)) Bool (LmtState (k + 1) State M) input}
    (hs : (lmtTM M emptyAns).step c₁ = c₂) (h1 : InRange B c₁) (h2 : InRange B c₂) :
    ReachesWithin M emptyAns B c₁ c₂ :=
  ⟨1, by rw [runFrom, Function.iterate_one, hs], fun s hle => by
    rcases s with _ | s
    · exact h1
    · obtain rfl : s = 0 := by omega
      rw [runFrom, Function.iterate_one, hs]; exact h2⟩

private theorem ReachesWithin.trans {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapeTM (k + 1) Bool State} {emptyAns : Bool} {input : List Bool} {B : ℕ}
    {c₁ c₂ c₃ : Cfg ((k + 1) + (k + 1)) Bool (LmtState (k + 1) State M) input}
    (h12 : ReachesWithin M emptyAns B c₁ c₂) (h23 : ReachesWithin M emptyAns B c₂ c₃) :
    ReachesWithin M emptyAns B c₁ c₃ := by
  obtain ⟨τ₁, heq₁, hr₁⟩ := h12
  obtain ⟨τ₂, heq₂, hr₂⟩ := h23
  refine ⟨τ₁ + τ₂, by rw [runFrom_add, heq₁, heq₂], fun s hs => ?_⟩
  by_cases hle : s ≤ τ₁
  · exact hr₁ s hle
  · rw [show s = τ₁ + (s - τ₁) by omega, runFrom_add, heq₁]
    exact hr₂ (s - τ₁) (by omega)

private theorem ReachesWithin.mono {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapeTM (k + 1) Bool State} {emptyAns : Bool} {input : List Bool} {B₁ B₂ : ℕ}
    {c₁ c₂ : Cfg ((k + 1) + (k + 1)) Bool (LmtState (k + 1) State M) input}
    (hle : B₁ ≤ B₂) (h : ReachesWithin M emptyAns B₁ c₁ c₂) :
    ReachesWithin M emptyAns B₂ c₁ c₂ := by
  obtain ⟨τ, heq, hr⟩ := h
  exact ⟨τ, heq, fun s hs j => by obtain ⟨hlo, hhi⟩ := hr s hs j; omega⟩

private theorem lmtCfg_wData {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) {input : List Bool}
    (st : Option (LmtState (k + 1) State M)) (inPos : Fin (input.length + 2))
    (dTapes mTapes : Fin (k + 1) → ℤ → Option Bool) (heads : Fin (k + 1) → ℤ)
    (out : List Bool) (i : Fin (k + 1)) :
    wData (lmtCfg M st inPos dTapes mTapes heads out).workTapeSymbols i = dTapes i (heads i) := by
  simp [wData, Cfg.workTapeSymbols, lmtCfg]

private theorem signType_coe_pos : ((SignType.pos : SignType) : ℤ) = 1 := rfl
private theorem signType_coe_neg : ((SignType.neg : SignType) : ℤ) = -1 := rfl

private theorem lmtCfg_wMark {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) {input : List Bool}
    (st : Option (LmtState (k + 1) State M)) (inPos : Fin (input.length + 2))
    (dTapes mTapes : Fin (k + 1) → ℤ → Option Bool) (heads : Fin (k + 1) → ℤ)
    (out : List Bool) (i : Fin (k + 1)) :
    wMark (lmtCfg M st inPos dTapes mTapes heads out).workTapeSymbols i = mTapes i (heads i) := by
  simp [wMark, Cfg.workTapeSymbols, lmtCfg, fin_addCases_addNat]

private theorem apply_noopAct_lmtCfg {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) {input : List Bool}
    (st st' : Option (LmtState (k + 1) State M)) (inPos : Fin (input.length + 2))
    (dTapes mTapes : Fin (k + 1) → ℤ → Option Bool) (heads : Fin (k + 1) → ℤ) (out : List Bool) :
    (noopAct (K := k + 1) st').apply (lmtCfg M st inPos dTapes mTapes heads out) =
      lmtCfg M st' inPos dTapes mTapes heads out := by
  apply Cfg.ext
  · rfl
  · simp [Action.apply_inputPos, noopAct, lmtCfg]
  · funext j z; rw [Action.apply_workTapes_eq_ite]
    dsimp only [noopAct]; simp only [Option.getD_none, ite_self]; rfl
  · funext j; simp only [Action.apply_workTapePos, noopAct, SignType.coe_zero, add_zero, lmtCfg]
  · simp only [Action.apply_output, noopAct, Option.toList_none, List.append_nil, lmtCfg]

private theorem apply_singleMoveAct_lmtCfg {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) {input : List Bool}
    (st st' : Option (LmtState (k + 1) State M)) (inPos : Fin (input.length + 2))
    (dTapes mTapes : Fin (k + 1) → ℤ → Option Bool) (heads : Fin (k + 1) → ℤ) (out : List Bool)
    (i : Fin (k + 1)) (d : SignType) :
    (singleMoveAct i d st').apply (lmtCfg M st inPos dTapes mTapes heads out) =
      lmtCfg M st' inPos dTapes mTapes (Function.update heads i (heads i + (d : ℤ))) out := by
  apply Cfg.ext
  · rfl
  · simp [Action.apply_inputPos, singleMoveAct, lmtCfg]
  · funext j z; rw [Action.apply_workTapes_eq_ite]
    rcases fin_castAdd_or_natAdd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · dsimp only [singleMoveAct]; rw [pairWorkAction_castAdd]
      simp only [Option.getD_none, ite_self]; rfl
    · dsimp only [singleMoveAct]; rw [pairWorkAction_natAdd]
      simp only [Option.getD_none, ite_self]; rfl
  · funext j
    rcases fin_castAdd_or_natAdd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · by_cases hm : m = i
      · subst hm; simp [Action.apply_workTapePos, singleMoveAct, pairWorkAction_castAdd, lmtCfg]
      · simp [Action.apply_workTapePos, singleMoveAct, pairWorkAction_castAdd, lmtCfg, hm]
    · by_cases hm : m = i
      · subst hm
        simp [Action.apply_workTapePos, singleMoveAct, pairWorkAction_addNat, fin_addCases_addNat,
          lmtCfg]
      · simp [Action.apply_workTapePos, singleMoveAct, pairWorkAction_addNat, fin_addCases_addNat,
          lmtCfg, hm]
  · simp only [Action.apply_output, singleMoveAct, Option.toList_none, List.append_nil, lmtCfg]

private theorem apply_markWriteAct_lmtCfg {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) {input : List Bool}
    (st st' : Option (LmtState (k + 1) State M)) (inPos : Fin (input.length + 2))
    (dTapes mTapes : Fin (k + 1) → ℤ → Option Bool) (heads : Fin (k + 1) → ℤ) (out : List Bool)
    (i : Fin (k + 1)) (val : Option Bool) :
    (markWriteAct i val st').apply (lmtCfg M st inPos dTapes mTapes heads out) =
      lmtCfg M st' inPos dTapes
        (Function.update mTapes i (Function.update (mTapes i) (heads i) val)) heads out := by
  apply Cfg.ext
  · rfl
  · simp [Action.apply_inputPos, markWriteAct, lmtCfg]
  · funext j z; rw [Action.apply_workTapes_eq_ite]
    rcases fin_castAdd_or_natAdd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · simp only [markWriteAct, pairWorkAction_castAdd, Option.getD_none, ite_self, lmtCfg,
        Fin.addCases_left]
    · by_cases hm : m = i
      · subst hm
        simp only [markWriteAct, pairWorkAction_natAdd, ↓reduceIte, lmtCfg, Fin.addCases_right,
          Option.getD_some, Function.update_self]
        by_cases hz : z = heads m <;> simp [hz]
      · simp only [markWriteAct, pairWorkAction_natAdd, hm, ↓reduceIte, Option.getD_none, ite_self,
          lmtCfg, Fin.addCases_right, Function.update_of_ne hm]
  · funext j
    rcases fin_castAdd_or_natAdd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · simp [Action.apply_workTapePos, markWriteAct, pairWorkAction_castAdd, lmtCfg]
    · simp [Action.apply_workTapePos, markWriteAct, pairWorkAction_addNat, fin_addCases_addNat,
        lmtCfg]
  · simp only [Action.apply_output, markWriteAct, Option.toList_none, List.append_nil, lmtCfg]

private theorem apply_lockstepMoveAct_lmtCfg {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) {input : List Bool}
    (st st' : Option (LmtState (k + 1) State M)) (inPos : Fin (input.length + 2))
    (dTapes mTapes : Fin (k + 1) → ℤ → Option Bool) (heads : Fin (k + 1) → ℤ) (out : List Bool)
    (dIn : SignType) (dW : Fin (k + 1) → SignType) :
    (lockstepMoveAct dIn dW st').apply (lmtCfg M st inPos dTapes mTapes heads out) =
      lmtCfg M st' (moveInputPos inPos dIn) dTapes mTapes (fun i => heads i + (dW i : ℤ)) out := by
  apply Cfg.ext
  · rfl
  · simp [Action.apply_inputPos, lockstepMoveAct, lmtCfg]
  · funext j z
    rw [Action.apply_workTapes_eq_ite]
    rcases fin_castAdd_or_natAdd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · dsimp only [lockstepMoveAct]
      rw [pairWorkAction_castAdd]
      simp only [Option.getD_none, ite_self]
      rfl
    · dsimp only [lockstepMoveAct]
      rw [pairWorkAction_natAdd]
      simp only [Option.getD_none, ite_self]
      rfl
  · funext j
    rcases fin_castAdd_or_natAdd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · simp [Action.apply_workTapePos, lockstepMoveAct, pairWorkAction_castAdd, lmtCfg]
    · simp [Action.apply_workTapePos, lockstepMoveAct, pairWorkAction_addNat, fin_addCases_addNat,
        lmtCfg]
  · simp only [Action.apply_output, lockstepMoveAct, Option.toList_none, List.append_nil, lmtCfg]

private theorem apply_dataWriteAct_lmtCfg {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) {input : List Bool}
    (st st' : Option (LmtState (k + 1) State M)) (inPos : Fin (input.length + 2))
    (dTapes mTapes : Fin (k + 1) → ℤ → Option Bool) (heads : Fin (k + 1) → ℤ) (out : List Bool)
    (wr : Fin (k + 1) → Option (Option Bool)) :
    (dataWriteAct wr st').apply (lmtCfg M st inPos dTapes mTapes heads out) =
      lmtCfg M st' inPos
        (fun i z => if z = heads i then (wr i).getD (dTapes i z) else dTapes i z)
        mTapes heads out := by
  apply Cfg.ext
  · rfl
  · simp [Action.apply_inputPos, dataWriteAct, lmtCfg]
  · funext j z
    rw [Action.apply_workTapes_eq_ite]
    rcases fin_castAdd_or_natAdd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · simp only [dataWriteAct, pairWorkAction_castAdd, lmtCfg, Fin.addCases_left]
    · simp only [dataWriteAct, pairWorkAction_natAdd, Option.getD_none, ite_self, lmtCfg,
        Fin.addCases_right]
  · funext j
    rcases fin_castAdd_or_natAdd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · simp [Action.apply_workTapePos, dataWriteAct, pairWorkAction_castAdd, lmtCfg]
    · simp [Action.apply_workTapePos, dataWriteAct, pairWorkAction_addNat, fin_addCases_addNat,
        lmtCfg]
  · simp only [Action.apply_output, dataWriteAct, Option.toList_none, List.append_nil, lmtCfg]

private theorem lmt_reaches_noop {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool} {B : ℕ}
    {q q' : LmtState (k + 1) State M} {inPos : Fin (input.length + 2)}
    {dTapes mTapes : Fin (k + 1) → ℤ → Option Bool} {heads : Fin (k + 1) → ℤ} {out : List Bool}
    (hir : InRange B (lmtCfg M (some q) inPos dTapes mTapes heads out))
    (htr : lmtTr M emptyAns q (lmtCfg M (some q) inPos dTapes mTapes heads out).inputSymbol
      (lmtCfg M (some q) inPos dTapes mTapes heads out).workTapeSymbols = noopAct (some q')) :
    ReachesWithin M emptyAns B
      (lmtCfg M (some q) inPos dTapes mTapes heads out)
      (lmtCfg M (some q') inPos dTapes mTapes heads out) := by
  refine ReachesWithin.step ?_ hir hir
  rw [step_of_state (q := q) rfl,
    show (lmtTM M emptyAns).tr _ _ _ = lmtTr M emptyAns _ _ _ from tr_ofTr _ _ _ _ _, htr]
  exact apply_noopAct_lmtCfg M _ _ _ _ _ _ _

private theorem lmt_reaches_singleMove {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool} {B : ℕ}
    {q q' : LmtState (k + 1) State M} {inPos : Fin (input.length + 2)}
    {dTapes mTapes : Fin (k + 1) → ℤ → Option Bool} {heads heads' : Fin (k + 1) → ℤ}
    {out : List Bool} {i : Fin (k + 1)} {d : SignType}
    (hir1 : InRange B (lmtCfg M (some q) inPos dTapes mTapes heads out))
    (hir2 : InRange B (lmtCfg M (some q') inPos dTapes mTapes heads' out))
    (htr : lmtTr M emptyAns q (lmtCfg M (some q) inPos dTapes mTapes heads out).inputSymbol
      (lmtCfg M (some q) inPos dTapes mTapes heads out).workTapeSymbols =
      singleMoveAct i d (some q'))
    (hupd : Function.update heads i (heads i + (d : ℤ)) = heads') :
    ReachesWithin M emptyAns B
      (lmtCfg M (some q) inPos dTapes mTapes heads out)
      (lmtCfg M (some q') inPos dTapes mTapes heads' out) := by
  refine ReachesWithin.step ?_ hir1 hir2
  rw [step_of_state (q := q) rfl,
    show (lmtTM M emptyAns).tr _ _ _ = lmtTr M emptyAns _ _ _ from tr_ofTr _ _ _ _ _, htr,
    apply_singleMoveAct_lmtCfg, hupd]

private theorem lmt_reaches_lockstep {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool} {B : ℕ}
    {q q' : LmtState (k + 1) State M} {inPos inPos' : Fin (input.length + 2)}
    {dTapes mTapes : Fin (k + 1) → ℤ → Option Bool} {heads heads' : Fin (k + 1) → ℤ}
    {out : List Bool} {dIn : SignType} {dW : Fin (k + 1) → SignType}
    (hir1 : InRange B (lmtCfg M (some q) inPos dTapes mTapes heads out))
    (hir2 : InRange B (lmtCfg M (some q') inPos' dTapes mTapes heads' out))
    (htr : lmtTr M emptyAns q (lmtCfg M (some q) inPos dTapes mTapes heads out).inputSymbol
      (lmtCfg M (some q) inPos dTapes mTapes heads out).workTapeSymbols =
      lockstepMoveAct dIn dW (some q'))
    (hin : moveInputPos inPos dIn = inPos')
    (hhd : (fun i => heads i + (dW i : ℤ)) = heads') :
    ReachesWithin M emptyAns B
      (lmtCfg M (some q) inPos dTapes mTapes heads out)
      (lmtCfg M (some q') inPos' dTapes mTapes heads' out) := by
  refine ReachesWithin.step ?_ hir1 hir2
  rw [step_of_state (q := q) rfl,
    show (lmtTM M emptyAns).tr _ _ _ = lmtTr M emptyAns _ _ _ from tr_ofTr _ _ _ _ _, htr,
    apply_lockstepMoveAct_lmtCfg, hin, hhd]

/-- Generic execution theorem for any 3-state Fredkin `ScanLoop` (`scanEnter → … → scanExit`). -/
private theorem lmt_scanLoop_run {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool} {B : ℕ}
    (id : ScanId (k + 1)) (inPos : Fin (input.length + 2))
    (dTapes mTapes : Fin (k + 1) → ℤ → Option Bool) (heads : Fin (k + 1) → ℤ)
    (len : ℕ) (hlen : 1 ≤ len)
    (hother : ∀ j : Fin (k + 1), j ≠ scanTape id → -(B : ℤ) ≤ heads j ∧ heads j ≤ (B : ℤ))
    (hrange : ∀ u ≤ len, -(B : ℤ) ≤ heads (scanTape id) + (u : ℤ) * (scanDir id : ℤ) ∧
      heads (scanTape id) + (u : ℤ) * (scanDir id : ℤ) ≤ (B : ℤ))
    (hstart : scanKeep id (mTapes (scanTape id) (heads (scanTape id)))
      (dTapes (scanTape id) (heads (scanTape id))) = false)
    (hmid : ∀ u, 0 < u → u < len →
      scanKeep id (mTapes (scanTape id) (heads (scanTape id) + (u : ℤ) * (scanDir id : ℤ)))
        (dTapes (scanTape id) (heads (scanTape id) + (u : ℤ) * (scanDir id : ℤ))) = true)
    (hend : scanKeep id (mTapes (scanTape id) (heads (scanTape id) + (len : ℤ) * (scanDir id : ℤ)))
      (dTapes (scanTape id) (heads (scanTape id) + (len : ℤ) * (scanDir id : ℤ))) = false) :
    ReachesWithin M emptyAns B
      (lmtCfg M (some (.scanEnter id)) inPos dTapes mTapes heads [])
      (lmtCfg M (some (scanExit M id)) inPos dTapes mTapes
        (Function.update heads (scanTape id)
          (heads (scanTape id) + (len : ℤ) * (scanDir id : ℤ))) []) := by
  let i := scanTape id
  let d := scanDir id
  let z0 := heads i
  have hB_st : ∀ (st : Option (LmtState (k + 1) State M)) (u : ℕ), u ≤ len →
      InRange B (lmtCfg M st inPos dTapes mTapes
        (Function.update heads i (z0 + (u : ℤ) * (d : ℤ))) []) := fun _ u hu =>
    inRange_lmtCfg fun j => by
      by_cases hj : j = i
      · subst hj
        simpa only [Function.update_self] using hrange u hu
      · rw [Function.update_of_ne hj]
        exact hother j hj
  have hB0 : ∀ st, InRange B (lmtCfg M st inPos dTapes mTapes heads []) := fun st => by
    simpa [z0] using hB_st st 0 (Nat.zero_le _)
  have hstep1 : ReachesWithin M emptyAns B
      (lmtCfg M (some (.scanEnter id)) inPos dTapes mTapes heads [])
      (lmtCfg M (some (.scanMove id)) inPos dTapes mTapes heads []) :=
    lmt_reaches_noop M emptyAns (hB0 _) (by
      dsimp only [lmtTr]
      rw [lmtCfg_wMark, lmtCfg_wData, hstart, ite_eq_right (by decide)])
  have hstep2 : ReachesWithin M emptyAns B
      (lmtCfg M (some (.scanMove id)) inPos dTapes mTapes heads [])
      (lmtCfg M (some (.scanTest id)) inPos dTapes mTapes
        (Function.update heads i (z0 + (1 : ℕ) * (d : ℤ))) []) :=
    lmt_reaches_singleMove M emptyAns (hB0 _) (hB_st _ 1 hlen) rfl (by
      funext j
      by_cases hj : j = i <;> simp [hj, z0, i, d])
  have hloop : ∀ rem : ℕ, rem < len →
      ReachesWithin M emptyAns B
        (lmtCfg M (some (.scanTest id)) inPos dTapes mTapes
          (Function.update heads i (z0 + ((len - rem : ℕ) : ℤ) * (d : ℤ))) [])
        (lmtCfg M (some (scanExit M id)) inPos dTapes mTapes
          (Function.update heads i (z0 + (len : ℤ) * (d : ℤ))) []) := by
    intro rem
    induction rem with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      exact lmt_reaches_noop M emptyAns (hB_st _ len le_rfl) (by
        dsimp only [lmtTr]
        rw [lmtCfg_wMark, lmtCfg_wData, Function.update_self, hend, ite_eq_right (by decide)])
    | succ rem ih =>
      intro hlt
      let u := len - (rem + 1)
      have hu_succ : u + 1 = len - rem := by omega
      have hs1 : ReachesWithin M emptyAns B
          (lmtCfg M (some (.scanTest id)) inPos dTapes mTapes
            (Function.update heads i (z0 + (u : ℤ) * (d : ℤ))) [])
          (lmtCfg M (some (.scanMove id)) inPos dTapes mTapes
            (Function.update heads i (z0 + (u : ℤ) * (d : ℤ))) []) :=
        lmt_reaches_noop M emptyAns (hB_st _ u (by omega)) (by
          dsimp only [lmtTr]
          rw [lmtCfg_wMark, lmtCfg_wData, Function.update_self, hmid u (by omega) (by omega),
            ite_eq_left rfl])
      have hs2 : ReachesWithin M emptyAns B
          (lmtCfg M (some (.scanMove id)) inPos dTapes mTapes
            (Function.update heads i (z0 + (u : ℤ) * (d : ℤ))) [])
          (lmtCfg M (some (.scanTest id)) inPos dTapes mTapes
            (Function.update heads i (z0 + ((len - rem : ℕ) : ℤ) * (d : ℤ))) []) :=
        lmt_reaches_singleMove M emptyAns (hB_st _ u (by omega)) (hB_st _ (len - rem) (by omega))
          rfl (by
            funext j
            by_cases hj : j = i
            · subst hj
              simp only [Function.update_self, ← hu_succ, i, d]
              push_cast
              ring
            · simp [Function.update_of_ne hj, i])
      exact (hs1.trans hs2).trans (ih (by omega))
  have h1eq : len - (len - 1) = 1 := by omega
  exact (hstep1.trans hstep2).trans (by simpa only [h1eq] using hloop (len - 1) (by omega))

private theorem fenceTape_update_pos (S : ℕ) :
    Function.update (fenceTape S) ((S : ℤ) + 1) (some false) = fun z =>
      if z = 0 then some true
      else if -(S : ℤ) ≤ z ∧ z ≤ (S : ℤ) + 1 then some false
      else none := by
  funext z
  unfold fenceTape
  by_cases hz : z = (S : ℤ) + 1
  · subst hz
    simp only [Function.update_self, show (S : ℤ) + 1 ≠ 0 by omega, ↓reduceIte]
    rw [ite_eq_left (by omega)]
  · rw [Function.update_of_ne hz]
    by_cases h0 : z = 0
    · simp only [h0, ↓reduceIte]
    · simp only [h0, ↓reduceIte]
      have hiff : (-(S : ℤ) ≤ z ∧ z ≤ (S : ℤ)) ↔ (-(S : ℤ) ≤ z ∧ z ≤ (S : ℤ) + 1) := by omega
      simp only [hiff]

private theorem fenceTape_update_neg (S : ℕ) :
    Function.update (Function.update (fenceTape S) ((S : ℤ) + 1) (some false))
      (-((S : ℤ) + 1)) (some false) = fenceTape (S + 1) := by
  rw [fenceTape_update_pos]
  funext z
  unfold fenceTape
  by_cases hz : z = -((S : ℤ) + 1)
  · subst hz
    simp only [Function.update_self, show -((S : ℤ) + 1) ≠ 0 by omega, ↓reduceIte]
    rw [ite_eq_left (by push_cast; omega)]
  · rw [Function.update_of_ne hz]
    by_cases h0 : z = 0
    · simp only [h0, ↓reduceIte]
    · simp only [h0, ↓reduceIte]
      have hiff : (-(S : ℤ) ≤ z ∧ z ≤ (S : ℤ) + 1) ↔
          (-((S + 1 : ℕ) : ℤ) ≤ z ∧ z ≤ ((S + 1 : ℕ) : ℤ)) := by push_cast; omega
      simp only [hiff]

/-- Single-side fence extension (`extGo → extMark → extStep → extRet`) for either the positive
(`isRight = true`) or negative (`isRight = false`) endpoint of marker tape `i`. -/
private theorem lmt_extFence_side {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool}
    (S : ℕ) (inPos : Fin (input.length + 2))
    (dTapes mTapes mTapes' : Fin (k + 1) → ℤ → Option Bool) (i : Fin (k + 1))
    (goId retId : ScanId (k + 1)) (markSt stepSt : LmtState (k + 1) State M)
    (dOut : SignType) (zMark zOvershoot : ℤ)
    (hgo_tape : scanTape goId = i) (hgo_dir : scanDir goId = dOut)
    (hgo_keep : scanKeep goId = keepFalse) (hgo_exit : scanExit M goId = markSt)
    (hret_tape : scanTape retId = i) (hret_dir : scanDir retId = -dOut)
    (hret_keep : scanKeep retId = keepFalse)
    (hd_cases : (dOut = .pos ∧ zMark = (S : ℤ) + 1 ∧ zOvershoot = (S : ℤ) + 2) ∨
      (dOut = .neg ∧ zMark = -((S : ℤ) + 1) ∧ zOvershoot = -((S : ℤ) + 2)))
    (hm_mark : ∀ inp w, lmtTr M emptyAns markSt inp w =
      markWriteAct i (cycleOptBoolInv (wMark w i)) (some stepSt))
    (hm_step : ∀ inp w, lmtTr M emptyAns stepSt inp w =
      singleMoveAct i dOut (some (.scanEnter retId)))
    (hm_upd : Function.update mTapes i (Function.update (mTapes i) zMark (some false)) = mTapes')
    (hm0 : mTapes i 0 = some true)
    (hm_mid : ∀ u : ℕ, 0 < u → u < S + 1 → mTapes i ((u : ℤ) * (dOut : ℤ)) = some false)
    (hm_end : mTapes i zMark = none)
    (hm'_over : mTapes' i zOvershoot = none)
    (hm'_mid : ∀ u : ℕ, 0 < u → u < S + 2 →
      mTapes' i (zOvershoot + (u : ℤ) * ((-dOut : SignType) : ℤ)) = some false)
    (hm'_0 : mTapes' i 0 = some true) :
    ReachesWithin M emptyAns (S + 2)
      (lmtCfg M (some (.scanEnter goId)) inPos dTapes mTapes (fun _ => 0) [])
      (lmtCfg M (some (scanExit M retId)) inPos dTapes mTapes' (fun _ => 0) []) := by
  let h0 : Fin (k + 1) → ℤ := fun _ => 0
  have hd_val : ((dOut : SignType) : ℤ) * ((S + 1 : ℕ) : ℤ) = zMark ∧
      zMark + (dOut : ℤ) = zOvershoot ∧
      zOvershoot + ((S + 2 : ℕ) : ℤ) * ((-dOut : SignType) : ℤ) = 0 ∧
      (((dOut : SignType) : ℤ) = 1 ∧ ((-dOut : SignType) : ℤ) = -1 ∧
          zMark = (S : ℤ) + 1 ∧ zOvershoot = (S : ℤ) + 2 ∨
        ((dOut : SignType) : ℤ) = -1 ∧ ((-dOut : SignType) : ℤ) = 1 ∧
          zMark = -((S : ℤ) + 1) ∧ zOvershoot = -((S : ℤ) + 2)) := by
    rcases hd_cases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine ⟨by simp, by simp; ring, by simp, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
    · refine ⟨by simp, by simp; ring, by simp, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
  have hz : (0 : ℤ) + ((S + 1 : ℕ) : ℤ) * (dOut : ℤ) = zMark :=
    (zero_add _).trans ((mul_comm _ _).trans hd_val.1)
  have h1 : ReachesWithin M emptyAns (S + 2)
      (lmtCfg M (some (.scanEnter goId)) inPos dTapes mTapes h0 [])
      (lmtCfg M (some markSt) inPos dTapes mTapes (Function.update h0 i zMark) []) := by
    have hs := lmt_scanLoop_run M emptyAns (B := S + 2) goId inPos dTapes mTapes h0 (S + 1)
      (by omega) (fun _ _ => by dsimp only [h0]; omega)
      (fun u hu => by
        rw [hgo_tape, hgo_dir]
        dsimp only [h0]
        rcases hd_val.2.2.2 with ⟨hd1, _⟩ | ⟨hd1, _⟩ <;> rw [hd1] <;> omega)
      (by simp [hgo_tape, hgo_keep, keepFalse, h0, hm0])
      (fun u hu1 hu2 => by
        simp [hgo_tape, hgo_dir, hgo_keep, keepFalse, h0, hm_mid u hu1 hu2])
      (by
        rw [hgo_tape, hgo_dir, hgo_keep,
          show h0 i + ((S + 1 : ℕ) : ℤ) * (dOut : ℤ) = zMark from hz, hm_end]
        rfl)
    simpa only [hgo_exit, hgo_tape, hgo_dir, h0, hz] using hs
  have hir_upd : ∀ st mT z, -((S + 2 : ℕ) : ℤ) ≤ z → z ≤ ((S + 2 : ℕ) : ℤ) →
      InRange (S + 2) (lmtCfg M st inPos dTapes mT (Function.update h0 i z) []) :=
    fun _ _ z hz1 hz2 => inRange_lmtCfg fun j => by
      by_cases hj : j = i
      · subst hj
        simpa only [Function.update_self] using ⟨hz1, hz2⟩
      · rw [Function.update_of_ne hj]
        dsimp only [h0]
        omega
  have hir_m : ∀ st mT, InRange (S + 2)
      (lmtCfg M st inPos dTapes mT (Function.update h0 i zMark) []) := fun st mT =>
    hir_upd st mT zMark (by rcases hd_val.2.2.2 with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> omega)
      (by rcases hd_val.2.2.2 with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> omega)
  have hir_o : ∀ st, InRange (S + 2)
      (lmtCfg M st inPos dTapes mTapes' (Function.update h0 i zOvershoot) []) := fun st =>
    hir_upd st mTapes' zOvershoot
      (by rcases hd_val.2.2.2 with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> omega)
      (by rcases hd_val.2.2.2 with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> omega)
  have h2 : ReachesWithin M emptyAns (S + 2)
      (lmtCfg M (some markSt) inPos dTapes mTapes (Function.update h0 i zMark) [])
      (lmtCfg M (some stepSt) inPos dTapes mTapes' (Function.update h0 i zMark) []) := by
    refine ReachesWithin.step ?_ (hir_m _ _) (hir_m _ _)
    rw [step_of_state (q := markSt) rfl,
      show (lmtTM M emptyAns).tr _ _ _ = lmtTr M emptyAns _ _ _ from tr_ofTr _ _ _ _ _, hm_mark,
      lmtCfg_wMark, Function.update_self, hm_end, cycleOptBoolInv_none, apply_markWriteAct_lmtCfg,
      Function.update_self, hm_upd]
  have h3 : ReachesWithin M emptyAns (S + 2)
      (lmtCfg M (some stepSt) inPos dTapes mTapes' (Function.update h0 i zMark) [])
      (lmtCfg M (some (.scanEnter retId)) inPos dTapes mTapes'
        (Function.update h0 i zOvershoot) []) :=
    lmt_reaches_singleMove M emptyAns (hir_m _ _) (hir_o _) (hm_step _ _) (by
      funext j
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self, hd_val.2.1]
      · simp [Function.update_of_ne hj])
  have h4 : ReachesWithin M emptyAns (S + 2)
      (lmtCfg M (some (.scanEnter retId)) inPos dTapes mTapes'
        (Function.update h0 i zOvershoot) [])
      (lmtCfg M (some (scanExit M retId)) inPos dTapes mTapes' h0 []) := by
    have hs := lmt_scanLoop_run M emptyAns (B := S + 2) retId inPos dTapes mTapes'
      (Function.update h0 i zOvershoot) (S + 2) (by omega)
      (fun j hj => by
        rw [Function.update_of_ne (hret_tape ▸ hj)]
        dsimp only [h0]
        omega)
      (fun u hu => by
        simp only [hret_tape, hret_dir, Function.update_self]
        rcases hd_val.2.2.2 with ⟨_, hn1, _, rfl⟩ | ⟨_, hn1, _, rfl⟩ <;> rw [hn1] <;> omega)
      (by simp [hret_tape, hret_keep, keepFalse, Function.update_self, hm'_over])
      (fun u hu1 hu2 => by
        rw [hret_tape, hret_dir, hret_keep, Function.update_self, hm'_mid u hu1 hu2]
        rfl)
      (by
        rw [hret_tape, hret_dir, hret_keep, Function.update_self, hd_val.2.2.1, hm'_0]
        rfl)
    have hupd : Function.update (Function.update h0 i zOvershoot) i
        (zOvershoot + ((S + 2 : ℕ) : ℤ) * ((-dOut : SignType) : ℤ)) = h0 := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self, hd_val.2.2.1, h0]
      · simp [Function.update_of_ne hj]
    simpa only [hret_tape, hret_dir, Function.update_self, hupd] using hs
  exact ((h1.trans h2).trans h3).trans h4

/-- Extending fence `S` to `S + 1` on a single marker tape `i`. -/
private theorem lmt_extFence_tape {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool}
    (S : ℕ) (inPos : Fin (input.length + 2))
    (dTapes mTapes : Fin (k + 1) → ℤ → Option Bool) (i : Fin (k + 1))
    (hmi : mTapes i = fenceTape S) :
    ReachesWithin M emptyAns (S + 2)
      (lmtCfg M (some (.scanEnter (.extGoR i))) inPos dTapes mTapes (fun _ => 0) [])
      (lmtCfg M (some (scanExit M (.extRetR i))) inPos dTapes
        (Function.update mTapes i (fenceTape (S + 1))) (fun _ => 0) []) := by
  let mT1 := Function.update mTapes i (Function.update (fenceTape S) ((S : ℤ) + 1) (some false))
  let mT2 := Function.update mTapes i (fenceTape (S + 1))
  have hright := lmt_extFence_side M emptyAns S inPos dTapes mTapes mT1 i
    (.extGoR i) (.extRetL i) (.extMarkR i) (.extStepR i) .pos ((S : ℤ) + 1) ((S : ℤ) + 2)
    rfl rfl rfl rfl rfl rfl rfl (Or.inl ⟨rfl, rfl, rfl⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) (by simp [mT1, hmi])
    (by simp [hmi, fenceTape])
    (fun u hu1 hu2 => by
      simp only [hmi, fenceTape, signType_coe_pos, mul_one]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)])
    (by simp only [hmi, fenceTape]; rw [ite_eq_right (by omega), ite_eq_right (by omega)])
    (by
      simp only [mT1, Function.update_self, fenceTape_update_pos]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)])
    (fun u hu1 hu2 => by
      simp only [mT1, Function.update_self, fenceTape_update_pos, SignType.coe_neg,
        signType_coe_pos]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)])
    (by simp [mT1, fenceTape_update_pos])
  have hleft := lmt_extFence_side M emptyAns S inPos dTapes mT1 mT2 i
    (.extGoL i) (.extRetR i) (.extMarkL i) (.extStepL i) .neg (-((S : ℤ) + 1)) (-((S : ℤ) + 2))
    rfl rfl rfl rfl rfl rfl rfl (Or.inr ⟨rfl, rfl, rfl⟩)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (by
      funext j
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self, mT1, mT2]
        exact fenceTape_update_neg S
      · simp [Function.update_of_ne hj, mT1, mT2])
    (by simp [mT1, fenceTape_update_pos])
    (fun u hu1 hu2 => by
      simp only [mT1, Function.update_self, fenceTape_update_pos, signType_coe_neg]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)])
    (by
      simp only [mT1, Function.update_self, fenceTape_update_pos]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)])
    (by
      simp only [mT2, Function.update_self, fenceTape]
      rw [ite_eq_right (by omega), ite_eq_right (by push_cast; omega)])
    (fun u hu1 hu2 => by
      simp only [mT2, Function.update_self, fenceTape, SignType.coe_neg, signType_coe_neg]
      rw [ite_eq_right (by omega), ite_eq_left (by push_cast; omega)])
    (by simp [mT2, fenceTape])
  exact hright.trans hleft

/-- The 3-step `peekStartR b → peekTest b → peekBackL → scanEnter (.invRetTrue (Fin.last k) none)`
probe distinguishing initial boot (`S = 0`, `b = false`) from fence extension (`S ≥ 1`,
`b = true`). -/
private theorem lmt_peek_run {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool} {B : ℕ}
    (hB : 1 ≤ B) (S : ℕ) (b : Bool) (inPos : Fin (input.length + 2))
    (dTapes : Fin (k + 1) → ℤ → Option Bool)
    (hb : decide (fenceTape S 1 = some false) = b) :
    let h0 : Fin (k + 1) → ℤ := fun _ => 0
    ReachesWithin M emptyAns B
      (lmtCfg M (some (.peekStartR b)) inPos dTapes (fun _ => fenceTape S) h0 [])
      (lmtCfg M (some (.scanEnter (.invRetTrue (Fin.last k) none))) inPos dTapes
        (fun _ => fenceTape S) h0 []) := by
  let h0 : Fin (k + 1) → ℤ := fun _ => 0
  let mF : Fin (k + 1) → ℤ → Option Bool := fun _ => fenceTape S
  have hir0 : ∀ st, InRange B (lmtCfg M st inPos dTapes mF h0 []) := fun _ =>
    inRange_lmtCfg fun _ => by dsimp only [h0]; omega
  have hir1 : ∀ st, InRange B (lmtCfg M st inPos dTapes mF (Function.update h0 0 1) []) := fun _ =>
    inRange_lmtCfg fun j => by
      by_cases hj : j = 0
      · simp only [hj, Function.update_self]
        omega
      · simp only [Function.update_of_ne hj, h0]
        omega
  have hp1 : ReachesWithin M emptyAns B
      (lmtCfg M (some (.peekStartR b)) inPos dTapes mF h0 [])
      (lmtCfg M (some (.peekTest b)) inPos dTapes mF (Function.update h0 0 1) []) :=
    lmt_reaches_singleMove M emptyAns (hir0 _) (hir1 _) rfl (by simp [h0])
  have hp2 : ReachesWithin M emptyAns B
      (lmtCfg M (some (.peekTest b)) inPos dTapes mF (Function.update h0 0 1) [])
      (lmtCfg M (some .peekBackL) inPos dTapes mF (Function.update h0 0 1) []) :=
    lmt_reaches_noop M emptyAns (hir1 _) (by
      dsimp only [lmtTr]
      rw [lmtCfg_wMark, Function.update_self]
      have h1 : decide (mF 0 1 = some false) = b := hb
      simp [h1])
  have hp3 : ReachesWithin M emptyAns B
      (lmtCfg M (some .peekBackL) inPos dTapes mF (Function.update h0 0 1) [])
      (lmtCfg M (some (.scanEnter (.invRetTrue (Fin.last k) none))) inPos dTapes mF h0 []) :=
    lmt_reaches_singleMove M emptyAns (hir1 _) (hir0 _) rfl (by
      funext j
      by_cases hj : j = 0 <;> simp [hj, h0])
  exact (hp1.trans hp2).trans hp3

/-- Full fence extension from `atCInit none` (with `fenceTape S`) to
`scanEnter (.invRetTrue (Fin.last k) none)` (with `fenceTape (S + 1)`), staying in `InRange (S +
2)`. -/
private theorem lmt_extFence_run {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool}
    (S : ℕ) (inPos : Fin (input.length + 2)) (dTapes : Fin (k + 1) → ℤ → Option Bool) :
    ReachesWithin M emptyAns (S + 2)
      (lmtCfg M (some (.atCInit none)) inPos dTapes (fun _ => fenceTape S) (fun _ => 0) [])
      (lmtCfg M (some (.scanEnter (.invRetTrue (Fin.last k) none))) inPos dTapes
        (fun _ => fenceTape (S + 1)) (fun _ => 0) []) := by
  let h0 : Fin (k + 1) → ℤ := fun _ => 0
  have hir0 : InRange (S + 2)
      (lmtCfg M (some (.atCInit none)) inPos dTapes (fun _ => fenceTape S) h0 []) :=
    inRange_lmtCfg fun _ => by dsimp only [h0]; omega
  have hstep0 : ReachesWithin M emptyAns (S + 2)
      (lmtCfg M (some (.atCInit none)) inPos dTapes (fun _ => fenceTape S) h0 [])
      (lmtCfg M (some (.scanEnter (.extGoR 0))) inPos dTapes (fun _ => fenceTape S) h0 []) :=
    lmt_reaches_noop M emptyAns hir0 rfl
  let mAt (n : ℕ) : Fin (k + 1) → ℤ → Option Bool :=
    fun j => if j.val < n then fenceTape (S + 1) else fenceTape S
  have hiter : ∀ n : ℕ, (hn : n ≤ k + 1) →
      ReachesWithin M emptyAns (S + 2)
        (lmtCfg M (some (.scanEnter (.extGoR 0))) inPos dTapes (fun _ => fenceTape S) h0 [])
        (lmtCfg M (some (if h : n < k + 1 then .scanEnter (.extGoR ⟨n, h⟩) else .peekStartR true))
          inPos dTapes (mAt n) h0 []) := by
    intro n
    induction n with
    | zero =>
      intro _
      have hm0 : mAt 0 = fun _ => fenceTape S := funext fun j => by simp [mAt]
      rw [dite_eq_left (Nat.zero_lt_succ k), hm0]
      exact ReachesWithin.refl hir0
    | succ n ih =>
      intro hn
      have hlt : n < k + 1 := by omega
      have hprev := ih (by omega)
      rw [dite_eq_left hlt] at hprev
      have hstep := lmt_extFence_tape M emptyAns S inPos dTapes (mAt n) ⟨n, hlt⟩ (by simp [mAt])
      have hm_next : Function.update (mAt n) ⟨n, hlt⟩ (fenceTape (S + 1)) = mAt (n + 1) := by
        funext j
        by_cases hj : j = ⟨n, hlt⟩
        · subst hj
          simp [mAt]
        · rw [Function.update_of_ne hj]
          have hne : j.val ≠ n := fun heq => hj (Fin.ext heq)
          simp only [mAt, show (j.val < n) ↔ (j.val < n + 1) by omega]
      rw [hm_next] at hstep
      exact hprev.trans hstep
  have hall := hiter (k + 1) le_rfl
  rw [dite_eq_right (lt_irrefl _)] at hall
  have hmall : mAt (k + 1) = fun _ => fenceTape (S + 1) :=
    funext fun j => by simp only [mAt, j.isLt, ↓reduceIte]
  rw [hmall] at hall
  have hpeek := lmt_peek_run M emptyAns (B := S + 2) (by omega) (S + 1) true inPos dTapes (by
    unfold fenceTape
    rw [ite_eq_right (by omega), ite_eq_left (by push_cast; omega)]
    rfl)
  exact (hstep0.trans hall).trans hpeek

/-- Boot sequence on non-empty input `1 ≤ input.length`: creates `fenceTape 0` on all `k + 1`
marker tapes and enters `scanEnter (.invRetTrue (Fin.last k) none)` staying in `InRange 1`. -/
private theorem lmt_boot_run {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool}
    (hne : 1 ≤ input.length) :
    let h0 : Fin (k + 1) → ℤ := fun _ => 0
    ReachesWithin M emptyAns 1
      ((lmtTM M emptyAns).initCfg input)
      (lmtCfg M (some (.scanEnter (.invRetTrue (Fin.last k) none))) ⟨1, by omega⟩
        (fun _ _ => none) (fun _ => fenceTape 0) h0 []) := by
  let h0 : Fin (k + 1) → ℤ := fun _ => 0
  let p1 : Fin (input.length + 2) := ⟨1, by omega⟩
  have hinit_eq : (lmtTM M emptyAns).initCfg input =
      lmtCfg M (some .boot) p1 (fun _ _ => none) (fun _ _ => none) h0 [] := by
    apply Cfg.ext
    · rfl
    · exact Fin.ext rfl
    · funext j z
      rcases fin_castAdd_or_natAdd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · simp [lmtCfg, Cfg.init]
      · simp [lmtCfg, fin_addCases_addNat, Cfg.init]
    · funext j
      rcases fin_castAdd_or_natAdd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · simp [lmtCfg, Cfg.init, h0]
      · simp [lmtCfg, fin_addCases_addNat, Cfg.init, h0]
    · rfl
  rw [hinit_eq]
  have hir0 : ∀ (st : Option (LmtState (k + 1) State M))
      (mT : Fin (k + 1) → ℤ → Option Bool),
      InRange 1 (lmtCfg M st p1 (fun _ _ => none) mT h0 []) :=
    fun _ _ => inRange_lmtCfg fun _ => by dsimp only [h0]; omega
  have hs1 : ReachesWithin M emptyAns 1
      (lmtCfg M (some .boot) p1 (fun _ _ => none) (fun _ _ => none) h0 [])
      (lmtCfg M (some .bootMark) p1 (fun _ _ => none) (fun _ _ => none) h0 []) :=
    lmt_reaches_noop M emptyAns (hir0 _ _) (by
      have hin : (lmtCfg M (some .boot) p1 (fun _ _ => none) (fun _ _ => none) h0 []).inputSymbol =
          some (input[0]'(by omega)) :=
        inputSymbolInner (cfg := lmtCfg M (some .boot) p1 (fun _ _ => none) (fun _ _ => none) h0 [])
          0 rfl (by omega)
      rw [hin]
      rfl)
  have hs2 : ReachesWithin M emptyAns 1
      (lmtCfg M (some .bootMark) p1 (fun _ _ => none) (fun _ _ => none) h0 [])
      (lmtCfg M (some (.peekStartR false)) p1 (fun _ _ => none) (fun _ => fenceTape 0) h0 []) := by
    refine ReachesWithin.step ?_ (hir0 _ _) (hir0 _ _)
    rw [step_of_state (q := .bootMark) rfl,
      show (lmtTM M emptyAns).tr _ _ _ = lmtTr M emptyAns _ _ _ from tr_ofTr _ _ _ _ _]
    dsimp only [lmtTr]
    apply Cfg.ext
    · rfl
    · simp [Action.apply_inputPos, allMarkWriteAct, lmtCfg]
    · funext j z
      rw [Action.apply_workTapes_eq_ite]
      rcases fin_castAdd_or_natAdd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · simp [allMarkWriteAct, pairWorkAction_castAdd, lmtCfg]
      · simp only [allMarkWriteAct, pairWorkAction_natAdd, Option.getD_some]
        rw [lmtCfg_wMark]
        simp only [lmtCfg, Fin.addCases_right, h0, fenceTape]
        by_cases hz : z = 0
        · subst hz
          simp only [↓reduceIte, cycleOptBool_none]
        · simp only [hz, ↓reduceIte]
          rw [ite_eq_right (by omega)]
    · funext j
      rcases fin_castAdd_or_natAdd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · simp [Action.apply_workTapePos, allMarkWriteAct, pairWorkAction_castAdd, lmtCfg]
      · simp [Action.apply_workTapePos, allMarkWriteAct, pairWorkAction_addNat, fin_addCases_addNat,
          lmtCfg]
    · simp only [Action.apply_output, allMarkWriteAct, Option.toList_none, List.append_nil, lmtCfg]
  have hpeek := lmt_peek_run M emptyAns (B := 1) le_rfl 0 false p1 (fun _ _ => none)
    (by simp [fenceTape])
  exact (hs1.trans hs2).trans hpeek

/-- Predicate: data tape `i` is identically blank (`none`) on `[-S, S]`. -/
private def TapeBlankOn (S : ℕ) (t : ℤ → Option Bool) : Prop :=
  ∀ z : ℤ, -(S : ℤ) ≤ z → z ≤ (S : ℤ) → t z = none

/-- Scan along tape `i` from origin `0` to fence wall `±(S + 1)` under `keepFalse`. -/
private theorem lmt_scan_origin_to_wall {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool}
    (S : ℕ) (id : ScanId (k + 1)) (inPos : Fin (input.length + 2))
    (dTapes : Fin (k + 1) → ℤ → Option Bool) (i : Fin (k + 1)) (zEnd : ℤ)
    (htape : scanTape id = i) (hkeep : scanKeep id = keepFalse)
    (hdir : (scanDir id = .neg ∧ zEnd = -((S : ℤ) + 1)) ∨
      (scanDir id = .pos ∧ zEnd = (S : ℤ) + 1)) :
    let h0 : Fin (k + 1) → ℤ := fun _ => 0
    ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.scanEnter id)) inPos dTapes (fun _ => fenceTape S) h0 [])
      (lmtCfg M (some (scanExit M id)) inPos dTapes (fun _ => fenceTape S)
        (Function.update h0 i zEnd) []) := by
  let h0 : Fin (k + 1) → ℤ := fun _ => 0
  let mF : Fin (k + 1) → ℤ → Option Bool := fun _ => fenceTape S
  have hdz : ((scanDir id : SignType) : ℤ) * ((S + 1 : ℕ) : ℤ) = zEnd ∧
      (((scanDir id : SignType) : ℤ) = -1 ∨ ((scanDir id : SignType) : ℤ) = 1) := by
    rcases hdir with ⟨hd, rfl⟩ | ⟨hd, rfl⟩
    · rw [hd, signType_coe_neg]
      exact ⟨by push_cast; ring, Or.inl rfl⟩
    · rw [hd, signType_coe_pos]
      exact ⟨by push_cast; ring, Or.inr rfl⟩
  have hs := lmt_scanLoop_run M emptyAns (B := S + 1) id inPos dTapes mF h0 (S + 1)
    (by omega) (fun _ _ => by dsimp only [h0]; omega)
    (fun u hu => by dsimp only [h0]; rcases hdz.2 with h | h <;> rw [h] <;> omega)
    (by simp [htape, hkeep, keepFalse, mF, fenceTape, h0])
    (fun u hu1 hu2 => by
      simp only [htape, hkeep, keepFalse, mF, h0, zero_add, fenceTape]
      rcases hdz.2 with h | h <;> rw [h] <;>
        rw [ite_eq_right (by omega), ite_eq_left (by omega)] <;> rfl)
    (by
      simp only [htape, hkeep, keepFalse, mF, h0, zero_add, fenceTape]
      rcases hdz.2 with h | h <;> rw [h] <;>
        rw [ite_eq_right (by push_cast; omega), ite_eq_right (by push_cast; omega)] <;> rfl)
  have heq : (0 : ℤ) + ((S + 1 : ℕ) : ℤ) * ((scanDir id : SignType) : ℤ) = zEnd := by
    rw [zero_add, mul_comm]
    exact hdz.1
  simpa only [htape, h0, heq] using hs

/-- Scan along tape `i` from fence wall `∓(S + 1)` back to origin `0` under `keepFalse`. -/
private theorem lmt_scan_wall_to_origin {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool}
    (S : ℕ) (id : ScanId (k + 1)) (inPos : Fin (input.length + 2))
    (dTapes : Fin (k + 1) → ℤ → Option Bool) (i : Fin (k + 1)) (zStart : ℤ)
    (htape : scanTape id = i) (hkeep : scanKeep id = keepFalse)
    (hdir : (scanDir id = .pos ∧ zStart = -((S : ℤ) + 1)) ∨
      (scanDir id = .neg ∧ zStart = (S : ℤ) + 1)) :
    let h0 : Fin (k + 1) → ℤ := fun _ => 0
    ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.scanEnter id)) inPos dTapes (fun _ => fenceTape S)
        (Function.update h0 i zStart) [])
      (lmtCfg M (some (scanExit M id)) inPos dTapes (fun _ => fenceTape S) h0 []) := by
  let h0 : Fin (k + 1) → ℤ := fun _ => 0
  let mF : Fin (k + 1) → ℤ → Option Bool := fun _ => fenceTape S
  have hdz : (zStart = -((S : ℤ) + 1) ∧ ((scanDir id : SignType) : ℤ) = 1) ∨
      (zStart = (S : ℤ) + 1 ∧ ((scanDir id : SignType) : ℤ) = -1) := by
    rcases hdir with ⟨hd, rfl⟩ | ⟨hd, rfl⟩
    · rw [hd, signType_coe_pos]
      exact Or.inl ⟨rfl, rfl⟩
    · rw [hd, signType_coe_neg]
      exact Or.inr ⟨rfl, rfl⟩
  have hs := lmt_scanLoop_run M emptyAns (B := S + 1) id inPos dTapes mF
    (Function.update h0 i zStart) (S + 1) (by omega)
    (fun j hj => by
      rw [htape] at hj
      rw [Function.update_of_ne hj]
      dsimp only [h0]
      omega)
    (fun u hu => by
      simp only [htape, Function.update_self]
      rcases hdz with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [h] <;> omega)
    (by
      simp only [htape, hkeep, keepFalse, Function.update_self, mF, fenceTape]
      rcases hdz with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        rw [ite_eq_right (by omega), ite_eq_right (by omega)] <;> rfl)
    (fun u hu1 hu2 => by
      simp only [htape, hkeep, keepFalse, Function.update_self, mF, fenceTape]
      rcases hdz with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [h] <;>
        rw [ite_eq_right (by omega), ite_eq_left (by omega)] <;> rfl)
    (by
      simp only [htape, hkeep, keepFalse, Function.update_self, mF, fenceTape]
      rcases hdz with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [h] <;>
        rw [ite_eq_left (by push_cast; omega)] <;> rfl)
  have hupd : Function.update (Function.update h0 i zStart) i
      (zStart + ((S + 1 : ℕ) : ℤ) * ((scanDir id : SignType) : ℤ)) = h0 := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, h0]
      rcases hdz with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [h] <;> push_cast <;> ring
    · simp [Function.update_of_ne hj]
  simpa only [htape, Function.update_self, hupd] using hs

/-- Full wall-to-wall blank-tape scan on `[-S, S]` under `keepInBlank`. -/
private theorem lmt_scan_wall_to_wall_blank {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool}
    (S : ℕ) (id : ScanId (k + 1)) (inPos : Fin (input.length + 2))
    (dTapes : Fin (k + 1) → ℤ → Option Bool) (i : Fin (k + 1)) (zStart zEnd : ℤ)
    (htape : scanTape id = i) (hkeep : scanKeep id = keepInBlank)
    (hdir : (scanDir id = .pos ∧ zStart = -((S : ℤ) + 1) ∧ zEnd = (S : ℤ) + 1) ∨
      (scanDir id = .neg ∧ zStart = (S : ℤ) + 1 ∧ zEnd = -((S : ℤ) + 1)))
    (hbl : TapeBlankOn S (dTapes i)) :
    let h0 : Fin (k + 1) → ℤ := fun _ => 0
    ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.scanEnter id)) inPos dTapes (fun _ => fenceTape S)
        (Function.update h0 i zStart) [])
      (lmtCfg M (some (scanExit M id)) inPos dTapes (fun _ => fenceTape S)
        (Function.update h0 i zEnd) []) := by
  let h0 : Fin (k + 1) → ℤ := fun _ => 0
  let mF : Fin (k + 1) → ℤ → Option Bool := fun _ => fenceTape S
  have hdz : (zStart = -((S : ℤ) + 1) ∧ zEnd = (S : ℤ) + 1 ∧ ((scanDir id : SignType) : ℤ) = 1) ∨
      (zStart = (S : ℤ) + 1 ∧ zEnd = -((S : ℤ) + 1) ∧ ((scanDir id : SignType) : ℤ) = -1) := by
    rcases hdir with ⟨hd, rfl, rfl⟩ | ⟨hd, rfl, rfl⟩
    · rw [hd, signType_coe_pos]
      exact Or.inl ⟨rfl, rfl, rfl⟩
    · rw [hd, signType_coe_neg]
      exact Or.inr ⟨rfl, rfl, rfl⟩
  have hs := lmt_scanLoop_run M emptyAns (B := S + 1) id inPos dTapes mF
    (Function.update h0 i zStart) (2 * S + 2) (by omega)
    (fun j hj => by
      rw [htape] at hj
      rw [Function.update_of_ne hj]
      dsimp only [h0]
      omega)
    (fun u hu => by
      simp only [htape, Function.update_self]
      rcases hdz with ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩ <;> rw [h] <;> omega)
    (by
      simp only [htape, hkeep, keepInBlank, Function.update_self, mF, fenceTape]
      rcases hdz with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;>
        rw [ite_eq_right (by omega), ite_eq_right (by omega)] <;> rfl)
    (fun u hu1 hu2 => by
      simp only [htape, hkeep, keepInBlank, Function.update_self, mF]
      have hbd : -(S : ℤ) ≤ zStart + (u : ℤ) * ((scanDir id : SignType) : ℤ) ∧
          zStart + (u : ℤ) * ((scanDir id : SignType) : ℤ) ≤ (S : ℤ) := by
        rcases hdz with ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩ <;> rw [h] <;> omega
      have hm_some : (fenceTape S (zStart + (u : ℤ) * ((scanDir id : SignType) : ℤ))).isSome =
          true := by
        unfold fenceTape
        split_ifs <;> rfl
      rw [hm_some, hbl _ hbd.1 hbd.2]
      rfl)
    (by
      simp only [htape, hkeep, keepInBlank, Function.update_self, mF, fenceTape]
      rcases hdz with ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩ <;> rw [h] <;>
        rw [ite_eq_right (by push_cast; omega), ite_eq_right (by push_cast; omega)] <;> rfl)
  have hupd : Function.update (Function.update h0 i zStart) i
      (zStart + ((2 * S + 2 : ℕ) : ℤ) * ((scanDir id : SignType) : ℤ)) =
      Function.update h0 i zEnd := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      rcases hdz with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ <;> rw [h] <;> push_cast <;> ring
    · simp [Function.update_of_ne hj]
  simpa only [htape, Function.update_self, hupd] using hs

/-- Leftmost non-blank cell offset in `[0, 2*S]` when `¬ TapeBlankOn S t`. -/
private theorem lmt_nonblank_witness (S : ℕ) (t : ℤ → Option Bool) (hnbl : ¬ TapeBlankOn S t) :
    ∃ u0 : ℕ, u0 ≤ 2 * S ∧ t (-(S : ℤ) + (u0 : ℤ)) ≠ none ∧
      ∀ u < u0, t (-(S : ℤ) + (u : ℤ)) = none := by
  classical
  have hex : ∃ u : ℕ, u ≤ 2 * S ∧ t (-(S : ℤ) + (u : ℤ)) ≠ none := by
    by_contra hno
    apply hnbl
    intro z hz1 hz2
    by_contra hne
    exact hno ⟨(z + (S : ℤ)).toNat, by omega, by rwa [show -(S : ℤ) + ((z + S).toNat : ℤ) =
      z by omega]⟩
  obtain ⟨hu0_le, hu0_ne⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, hu0_le, hu0_ne, fun u hu => ?_⟩
  by_contra hne
  exact Nat.find_min hex hu ⟨by omega, hne⟩

/-- Scan right from left wall `-(S + 1)` to leftmost non-blank cell `zStar = -S + u0`. -/
private theorem lmt_scan_wallL_to_zStar {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool}
    (S : ℕ) (id : ScanId (k + 1)) (inPos : Fin (input.length + 2))
    (dTapes : Fin (k + 1) → ℤ → Option Bool) (i : Fin (k + 1)) (u0 : ℕ)
    (htape : scanTape id = i) (hkeep : scanKeep id = keepInBlank) (hdir : scanDir id = .pos)
    (hu0_le : u0 ≤ 2 * S) (hu0_ne : dTapes i (-(S : ℤ) + (u0 : ℤ)) ≠ none)
    (hu0_min : ∀ u < u0, dTapes i (-(S : ℤ) + (u : ℤ)) = none) :
    let h0 : Fin (k + 1) → ℤ := fun _ => 0
    ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.scanEnter id)) inPos dTapes (fun _ => fenceTape S)
        (Function.update h0 i (-((S : ℤ) + 1))) [])
      (lmtCfg M (some (scanExit M id)) inPos dTapes (fun _ => fenceTape S)
        (Function.update h0 i (-(S : ℤ) + (u0 : ℤ))) []) := by
  let h0 : Fin (k + 1) → ℤ := fun _ => 0
  let mF : Fin (k + 1) → ℤ → Option Bool := fun _ => fenceTape S
  have hs := lmt_scanLoop_run M emptyAns (B := S + 1) id inPos dTapes mF
    (Function.update h0 i (-((S : ℤ) + 1))) (u0 + 1) (by omega)
    (fun j hj => by
      rw [htape] at hj
      rw [Function.update_of_ne hj]
      dsimp only [h0]
      omega)
    (fun u hu => by simp only [htape, hdir, Function.update_self, signType_coe_pos]; omega)
    (by
      simp only [htape, hkeep, keepInBlank, Function.update_self, mF, fenceTape]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rfl)
    (fun u hu1 hu2 => by
      simp only [htape, hdir, hkeep, keepInBlank, Function.update_self, mF,
        signType_coe_pos, mul_one]
      have hm_some : (fenceTape S (-((S : ℤ) + 1) + (u : ℤ))).isSome = true := by
        unfold fenceTape
        split_ifs <;> first | rfl | omega
      have hd_none : dTapes i (-((S : ℤ) + 1) + (u : ℤ)) = none := by
        have := hu0_min (u - 1) (by omega)
        rwa [show -(S : ℤ) + ((u - 1 : ℕ) : ℤ) = -((S : ℤ) + 1) + (u : ℤ) by omega] at this
      rw [hm_some, hd_none]
      rfl)
    (by
      simp only [htape, hdir, hkeep, keepInBlank, Function.update_self, mF,
        signType_coe_pos, mul_one]
      have hd_ne : dTapes i (-((S : ℤ) + 1) + ((u0 + 1 : ℕ) : ℤ)) ≠ none := by
        rwa [show -((S : ℤ) + 1) + ((u0 + 1 : ℕ) : ℤ) = -(S : ℤ) + (u0 : ℤ) by push_cast; ring]
      cases hdt : dTapes i (-((S : ℤ) + 1) + ((u0 + 1 : ℕ) : ℤ)) with
      | none => exact absurd hdt hd_ne
      | some _ => simp)
  have hupd : Function.update (Function.update h0 i (-((S : ℤ) + 1))) i
      (-((S : ℤ) + 1) + ((u0 + 1 : ℕ) : ℤ) * (1 : ℤ)) =
      Function.update h0 i (-(S : ℤ) + (u0 : ℤ)) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      push_cast
      ring
    · simp [Function.update_of_ne hj]
  simpa only [htape, hdir, Function.update_self, signType_coe_pos, hupd] using hs

/-- Scan left from leftmost non-blank cell `zStar = -S + u0` back to left wall `-(S + 1)`. -/
private theorem lmt_scan_zStar_to_wallL {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool}
    (S : ℕ) (id : ScanId (k + 1)) (inPos : Fin (input.length + 2))
    (dTapes : Fin (k + 1) → ℤ → Option Bool) (i : Fin (k + 1)) (u0 : ℕ)
    (htape : scanTape id = i) (hkeep : scanKeep id = keepInBlank) (hdir : scanDir id = .neg)
    (hu0_le : u0 ≤ 2 * S) (hu0_ne : dTapes i (-(S : ℤ) + (u0 : ℤ)) ≠ none)
    (hu0_min : ∀ u < u0, dTapes i (-(S : ℤ) + (u : ℤ)) = none) :
    let h0 : Fin (k + 1) → ℤ := fun _ => 0
    ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.scanEnter id)) inPos dTapes (fun _ => fenceTape S)
        (Function.update h0 i (-(S : ℤ) + (u0 : ℤ))) [])
      (lmtCfg M (some (scanExit M id)) inPos dTapes (fun _ => fenceTape S)
        (Function.update h0 i (-((S : ℤ) + 1))) []) := by
  let h0 : Fin (k + 1) → ℤ := fun _ => 0
  let mF : Fin (k + 1) → ℤ → Option Bool := fun _ => fenceTape S
  have hs := lmt_scanLoop_run M emptyAns (B := S + 1) id inPos dTapes mF
    (Function.update h0 i (-(S : ℤ) + (u0 : ℤ))) (u0 + 1) (by omega)
    (fun j hj => by
      rw [htape] at hj
      rw [Function.update_of_ne hj]
      dsimp only [h0]
      omega)
    (fun u hu => by simp only [htape, hdir, Function.update_self, signType_coe_neg]; omega)
    (by
      simp only [htape, hkeep, keepInBlank, Function.update_self]
      cases hdt : dTapes i (-(S : ℤ) + (u0 : ℤ)) with
      | none => exact absurd hdt hu0_ne
      | some _ => simp)
    (fun u hu1 hu2 => by
      simp only [htape, hdir, hkeep, keepInBlank, Function.update_self, mF, signType_coe_neg]
      have hm_some : (fenceTape S (-(S : ℤ) + (u0 : ℤ) + (u : ℤ) * (-1 : ℤ))).isSome = true := by
        unfold fenceTape
        split_ifs <;> first | rfl | omega
      have hd_none : dTapes i (-(S : ℤ) + (u0 : ℤ) + (u : ℤ) * (-1 : ℤ)) = none := by
        have := hu0_min (u0 - u) (by omega)
        rwa [show -(S : ℤ) + ((u0 - u : ℕ) : ℤ) = -(S : ℤ) + (u0 : ℤ) + (u : ℤ) * (-1 : ℤ) by
          omega] at this
      rw [hm_some, hd_none]
      rfl)
    (by
      simp only [htape, hdir, hkeep, keepInBlank, Function.update_self, mF, signType_coe_neg,
        fenceTape]
      rw [ite_eq_right (by push_cast; omega), ite_eq_right (by push_cast; omega)]
      rfl)
  have hupd : Function.update (Function.update h0 i (-(S : ℤ) + (u0 : ℤ))) i
      (-(S : ℤ) + (u0 : ℤ) + ((u0 + 1 : ℕ) : ℤ) * (-1 : ℤ)) =
      Function.update h0 i (-((S : ℤ) + 1)) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      push_cast
      ring
    · simp [Function.update_of_ne hj]
  simpa only [htape, hdir, Function.update_self, signType_coe_neg, hupd] using hs

/-- Single-step marker branch for `cbSplitIn` / `invMergeT` / `invMergeF` at position `z` on tape
`i`. -/
private theorem lmt_checkBlank_branch_step {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool}
    (S : ℕ) (inPos : Fin (input.length + 2)) (dTapes : Fin (k + 1) → ℤ → Option Bool)
    (i : Fin (k + 1)) (z : ℤ) (hz : -((S + 1 : ℕ) : ℤ) ≤ z ∧ z ≤ ((S + 1 : ℕ) : ℤ))
    (q qT qF : LmtState (k + 1) State M)
    (hq : ∀ inp w, lmtTr M emptyAns q inp w =
      if (wMark w i).isNone then noopAct (some qT) else noopAct (some qF))
    (isNone : Bool) (hm : (fenceTape S z).isNone = isNone) :
    let h0 : Fin (k + 1) → ℤ := fun _ => 0
    ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some q) inPos dTapes (fun _ => fenceTape S) (Function.update h0 i z) [])
      (lmtCfg M (some (if isNone then qT else qF)) inPos dTapes (fun _ => fenceTape S)
        (Function.update h0 i z) []) := by
  let h0 : Fin (k + 1) → ℤ := fun _ => 0
  have hir : InRange (S + 1)
      (lmtCfg M (some q) inPos dTapes (fun _ => fenceTape S) (Function.update h0 i z) []) :=
    inRange_lmtCfg fun j => by
      by_cases hj : j = i
      · subst hj
        simpa only [Function.update_self] using hz
      · rw [Function.update_of_ne hj]
        dsimp only [h0]
        omega
  refine lmt_reaches_noop M emptyAns hir ?_
  rw [hq, lmtCfg_wMark, Function.update_self, hm]
  cases isNone <;> rfl

/-- Generic `checkBlank` round-trip when tape `i` has a non-blank cell on `[-S, S]`, covering
both forward (`cbGoL → invRetFalseR`) and reverse (`invRetFalseR → scanExit (.invGoR i f)`). -/
private theorem lmt_checkBlank_false_generic {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool}
    (S : ℕ) (inPos : Fin (input.length + 2)) (dTapes : Fin (k + 1) → ℤ → Option Bool)
    (i : Fin (k + 1)) (goId scanId retLId retRId : ScanId (k + 1))
    (midSt midOtherSt : LmtState (k + 1) State M)
    (h1 : scanTape goId = i ∧ scanKeep goId = keepFalse ∧ scanDir goId = .neg ∧
      scanExit M goId = .scanEnter scanId)
    (h2 : scanTape scanId = i ∧ scanKeep scanId = keepInBlank ∧ scanDir scanId = .pos ∧
      scanExit M scanId = midSt)
    (hmid : ∀ inp w, lmtTr M emptyAns midSt inp w =
      if (wMark w i).isNone then noopAct (some midOtherSt) else noopAct (some (.scanEnter retLId)))
    (h3 : scanTape retLId = i ∧ scanKeep retLId = keepInBlank ∧ scanDir retLId = .neg ∧
      scanExit M retLId = .scanEnter retRId)
    (h4 : scanTape retRId = i ∧ scanKeep retRId = keepFalse ∧ scanDir retRId = .pos)
    (hnbl : ¬ TapeBlankOn S (dTapes i)) :
    let h0 : Fin (k + 1) → ℤ := fun _ => 0
    ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.scanEnter goId)) inPos dTapes (fun _ => fenceTape S) h0 [])
      (lmtCfg M (some (scanExit M retRId)) inPos dTapes (fun _ => fenceTape S) h0 []) := by
  obtain ⟨u0, hu0_le, hu0_ne, hu0_min⟩ := lmt_nonblank_witness S (dTapes i) hnbl
  let zStar : ℤ := -(S : ℤ) + (u0 : ℤ)
  have hs1 := lmt_scan_origin_to_wall M emptyAns S goId inPos dTapes i (-((S : ℤ) + 1))
    h1.1 h1.2.1 (Or.inl ⟨h1.2.2.1, rfl⟩)
  rw [h1.2.2.2] at hs1
  have hs2 := lmt_scan_wallL_to_zStar M emptyAns S scanId inPos dTapes i u0
    h2.1 h2.2.1 h2.2.2.1 hu0_le hu0_ne hu0_min
  rw [h2.2.2.2] at hs2
  have hs3 := lmt_checkBlank_branch_step M emptyAns S inPos dTapes i zStar (by dsimp [zStar]; omega)
    midSt midOtherSt (.scanEnter retLId) hmid false (by
      simp only [fenceTape, zStar]
      split_ifs <;> first | rfl | omega)
  have hs4 := lmt_scan_zStar_to_wallL M emptyAns S retLId inPos dTapes i u0
    h3.1 h3.2.1 h3.2.2.1 hu0_le hu0_ne hu0_min
  rw [h3.2.2.2] at hs4
  have hs5 := lmt_scan_wall_to_origin M emptyAns S retRId inPos dTapes i (-((S : ℤ) + 1))
    h4.1 h4.2.1 (Or.inl ⟨h4.2.2, rfl⟩)
  exact (((hs1.trans hs2).trans hs3).trans hs4).trans hs5

private theorem lmt_checkBlank_fwd_true {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool}
    (S : ℕ) (inPos : Fin (input.length + 2)) (dTapes : Fin (k + 1) → ℤ → Option Bool)
    (i : Fin (k + 1)) (f : Option Bool) (hbl : TapeBlankOn S (dTapes i)) :
    let h0 : Fin (k + 1) → ℤ := fun _ => 0
    ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.scanEnter (.cbGoL i f))) inPos dTapes (fun _ => fenceTape S) h0 [])
      (lmtCfg M (some (scanExit M (.cbRetTrue i f))) inPos dTapes
        (fun _ => fenceTape S) h0 []) := by
  have h1 := lmt_scan_origin_to_wall M emptyAns S (.cbGoL i f) inPos dTapes i (-((S : ℤ) + 1))
    rfl rfl (Or.inl ⟨rfl, rfl⟩)
  have h2 := lmt_scan_wall_to_wall_blank M emptyAns S (.cbScanR i f) inPos dTapes i
    (-((S : ℤ) + 1)) ((S : ℤ) + 1) rfl rfl (Or.inl ⟨rfl, rfl, rfl⟩) hbl
  have h3 := lmt_checkBlank_branch_step M emptyAns S inPos dTapes i ((S : ℤ) + 1) (by omega)
    (.cbSplitIn i f) (.scanEnter (.cbRetTrue i f)) (.scanEnter (.cbRetFalseL i f)) (fun _ _ => rfl)
    true (by simp only [fenceTape]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl)
  have h4 := lmt_scan_wall_to_origin M emptyAns S (.cbRetTrue i f) inPos dTapes i ((S : ℤ) + 1)
    rfl rfl (Or.inr ⟨rfl, rfl⟩)
  exact ((h1.trans h2).trans h3).trans h4

/-- Forward `checkBlank` on tape `i` when tape `i` has a non-blank cell on `[-S, S]`, bouncing
directly into `invRetFalseR i f`! -/
private theorem lmt_checkBlank_fwd_false {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool}
    (S : ℕ) (inPos : Fin (input.length + 2)) (dTapes : Fin (k + 1) → ℤ → Option Bool)
    (i : Fin (k + 1)) (f : Option Bool) (hnbl : ¬ TapeBlankOn S (dTapes i)) :
    let h0 : Fin (k + 1) → ℤ := fun _ => 0
    ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.scanEnter (.cbGoL i f))) inPos dTapes (fun _ => fenceTape S) h0 [])
      (lmtCfg M (some (.scanEnter (.invRetFalseR i f))) inPos dTapes
        (fun _ => fenceTape S) h0 []) := by
  exact lmt_checkBlank_false_generic M emptyAns S inPos dTapes i (.cbGoL i f) (.cbScanR i f)
    (.cbRetFalseL i f) (.cbRetFalseR i f) (.cbSplitIn i f) (.scanEnter (.cbRetTrue i f))
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ => rfl) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
    hnbl

/-- Reverse `checkBlank⁻¹` on tape `i` from `invRetTrue` (when blank) or `invRetFalseR` (when
non-blank), both exiting cleanly at `scanExit M (.invGoR i f)`. -/
private theorem lmt_checkBlank_inv_true {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool}
    (S : ℕ) (inPos : Fin (input.length + 2)) (dTapes : Fin (k + 1) → ℤ → Option Bool)
    (i : Fin (k + 1)) (f : Option Bool) (hbl : TapeBlankOn S (dTapes i)) :
    let h0 : Fin (k + 1) → ℤ := fun _ => 0
    ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.scanEnter (.invRetTrue i f))) inPos dTapes (fun _ => fenceTape S) h0 [])
      (lmtCfg M (some (scanExit M (.invGoR i f))) inPos dTapes (fun _ => fenceTape S) h0 []) := by
  have h1 := lmt_scan_origin_to_wall M emptyAns S (.invRetTrue i f) inPos dTapes i ((S : ℤ) + 1)
    rfl rfl (Or.inr ⟨rfl, rfl⟩)
  have h2 := lmt_checkBlank_branch_step M emptyAns S inPos dTapes i ((S : ℤ) + 1) (by omega)
    (.invMergeT i f) (.scanEnter (.invScanL i f)) (.scanEnter (.cbRetTrue i f)) (fun _ _ => rfl)
    true (by simp only [fenceTape]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl)
  have h3 := lmt_scan_wall_to_wall_blank M emptyAns S (.invScanL i f) inPos dTapes i
    ((S : ℤ) + 1) (-((S : ℤ) + 1)) rfl rfl (Or.inr ⟨rfl, rfl, rfl⟩) hbl
  have h4 := lmt_scan_wall_to_origin M emptyAns S (.invGoR i f) inPos dTapes i (-((S : ℤ) + 1))
    rfl rfl (Or.inl ⟨rfl, rfl⟩)
  exact ((h1.trans h2).trans h3).trans h4

private theorem lmt_checkBlank_inv_false {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool}
    (S : ℕ) (inPos : Fin (input.length + 2)) (dTapes : Fin (k + 1) → ℤ → Option Bool)
    (i : Fin (k + 1)) (f : Option Bool) (hnbl : ¬ TapeBlankOn S (dTapes i)) :
    let h0 : Fin (k + 1) → ℤ := fun _ => 0
    ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.scanEnter (.invRetFalseR i f))) inPos dTapes (fun _ => fenceTape S) h0 [])
      (lmtCfg M (some (scanExit M (.invGoR i f))) inPos dTapes (fun _ => fenceTape S) h0 []) :=
  lmt_checkBlank_false_generic M emptyAns S inPos dTapes i (.invRetFalseR i f) (.invRetFalseL i f)
    (.invScanL i f) (.invGoR i f) (.invMergeF i f) (.scanEnter (.cbRetFalseL i f))
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ => rfl) ⟨rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl⟩ hnbl

private theorem moveInputPos_pred_succ {m : ℕ} (inPos pPrev : Fin (m + 2))
    (hp : pPrev.val + 1 = inPos.val) :
    moveInputPos inPos (-1 : SignType) = pPrev ∧ moveInputPos pPrev (1 : SignType) = inPos := by
  have hlt := inPos.isLt
  have hv1 := val_moveInputPos_eq inPos (-1 : SignType)
  have hv2 := val_moveInputPos_eq pPrev (1 : SignType)
  rw [show (-1 : SignType) = .neg by decide] at hv1 ⊢
  rw [show (1 : SignType) = .pos by decide] at hv2 ⊢
  simp only [SignType.cast] at hv1 hv2
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

private theorem inRange_origin {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) {input : List Bool} (S : ℕ)
    (st : Option (LmtState (k + 1) State M)) (p : Fin (input.length + 2))
    (dTapes : Fin (k + 1) → ℤ → Option Bool) :
    InRange (S + 1) (lmtCfg M st p dTapes (fun _ => fenceTape S) (fun _ => 0) []) :=
  inRange_lmtCfg fun _ => by omega

private theorem lmt_reaches_origin_inStep {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool} (S : ℕ)
    {q q' : LmtState (k + 1) State M} {p p' : Fin (input.length + 2)} {dIn : SignType}
    (dTapes : Fin (k + 1) → ℤ → Option Bool)
    (htr : lmtTr M emptyAns q (lmtCfg M (some q) p dTapes (fun _ => fenceTape S) (fun _ => 0)
        []).inputSymbol (lmtCfg M (some q) p dTapes (fun _ => fenceTape S) (fun _ => 0)
        []).workTapeSymbols = lockstepMoveAct dIn (fun _ => 0) (some q'))
    (hp : moveInputPos p dIn = p') :
    ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some q) p dTapes (fun _ => fenceTape S) (fun _ => 0) [])
      (lmtCfg M (some q') p' dTapes (fun _ => fenceTape S) (fun _ => 0) []) :=
  lmt_reaches_lockstep M emptyAns (inRange_origin M S _ _ _) (inRange_origin M S _ _ _) htr hp
    (by simp)

private theorem lmt_chk1BackUp_to_upInit {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool}
    (S : ℕ) (inPos pPrev : Fin (input.length + 2)) (hp : pPrev.val + 1 = inPos.val)
    (dTapes : Fin (k + 1) → ℤ → Option Bool) (f : Option Bool) :
    let h0 : Fin (k + 1) → ℤ := fun _ => 0
    ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.chk1BackUp f)) pPrev dTapes (fun _ => fenceTape S) h0 [])
      (lmtCfg M (some (.atChild .init (initZeroIdx M) f)) inPos dTapes
        (fun _ => fenceTape S) h0 []) := by
  have hs3 := lmt_reaches_origin_inStep M emptyAns S dTapes
    (q := .chk1BackUp f) (q' := .inv0 f) rfl (moveInputPos_pred_succ inPos pPrev hp).2
  have hs4 := lmt_reaches_noop M emptyAns (q := .inv0 f)
    (q' := .atChild .init (initZeroIdx M) f) (inRange_origin M S _ inPos dTapes) (by
      dsimp only [lmtTr]
      have hor : atOriginBool (lmtCfg M (some (.inv0 f)) inPos dTapes (fun _ => fenceTape S)
          (fun _ => 0) []).workTapeSymbols = true := by
        simp [atOriginBool, lmtCfg_wMark, fenceTape]
      rw [hor]
      rfl)
  exact hs3.trans hs4

/-- Unwinding `inv1StepL → inv1Test → chk1BackUp → inv0 → atChild .init 0 f` at `inPos = 1`
and `heads = 0`. -/
private theorem lmt_inv_exit_to_upInit {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool}
    (hne : 1 ≤ input.length) (S : ℕ) (dTapes : Fin (k + 1) → ℤ → Option Bool) (f : Option Bool) :
    let h0 : Fin (k + 1) → ℤ := fun _ => 0
    let p1 : Fin (input.length + 2) := ⟨1, by omega⟩
    ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.inv1StepL f)) p1 dTapes (fun _ => fenceTape S) h0 [])
      (lmtCfg M (some (.atChild .init (initZeroIdx M) f)) p1 dTapes
        (fun _ => fenceTape S) h0 []) := by
  let p1 : Fin (input.length + 2) := ⟨1, by omega⟩
  let p0 : Fin (input.length + 2) := ⟨0, by omega⟩
  have hs1 := lmt_reaches_origin_inStep M emptyAns S dTapes
    (q := .inv1StepL f) (q' := .inv1Test f) rfl (moveInputPos_pred_succ p1 p0 rfl).1
  have hs2 := lmt_reaches_noop M emptyAns (q := .inv1Test f) (q' := .chk1BackUp f)
    (inRange_origin M S _ p0 dTapes) (by
      dsimp only [lmtTr]
      rw [inputSymbol_eq_none_of_boundary (Or.inl rfl)]
      rfl)
  exact (hs1.trans hs2).trans (lmt_chk1BackUp_to_upInit M emptyAns S p1 p0 rfl dTapes f)

/-- Unwinding `invRetTrue (Fin.last k)` all the way to `atChild .init 0 f` when every tape is blank
on `[-S, S]`, `inPos = 1`, and `heads = 0`. -/
private theorem lmt_enterTour_from_inv {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool}
    (hne : 1 ≤ input.length) (S : ℕ) (dTapes : Fin (k + 1) → ℤ → Option Bool) (f : Option Bool)
    (hbl : ∀ i : Fin (k + 1), TapeBlankOn S (dTapes i)) :
    let h0 : Fin (k + 1) → ℤ := fun _ => 0
    let p1 : Fin (input.length + 2) := ⟨1, by omega⟩
    ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.scanEnter (.invRetTrue (Fin.last k) f))) p1 dTapes
        (fun _ => fenceTape S) h0 [])
      (lmtCfg M (some (.atChild .init (initZeroIdx M) f)) p1 dTapes
        (fun _ => fenceTape S) h0 []) := by
  let h0 : Fin (k + 1) → ℤ := fun _ => 0
  let p1 : Fin (input.length + 2) := ⟨1, by omega⟩
  let mF : Fin (k + 1) → ℤ → Option Bool := fun _ => fenceTape S
  have hdown : ∀ n : ℕ, (hn : n < k + 1) →
      ReachesWithin M emptyAns (S + 1)
        (lmtCfg M (some (.scanEnter (.invRetTrue ⟨n, hn⟩ f))) p1 dTapes mF h0 [])
        (lmtCfg M (some (.inv1StepL f)) p1 dTapes mF h0 []) := by
    intro n
    induction n with
    | zero =>
      intro hn
      have hstep := lmt_checkBlank_inv_true M emptyAns S p1 dTapes ⟨0, hn⟩ f (hbl _)
      simpa only [scanExit, lt_irrefl, ↓reduceDIte] using hstep
    | succ n ih =>
      intro hn
      have hstep := lmt_checkBlank_inv_true M emptyAns S p1 dTapes ⟨n + 1, hn⟩ f (hbl _)
      have hpos : 0 < (⟨n + 1, hn⟩ : Fin (k + 1)).val := Nat.succ_pos n
      simp only [scanExit, hpos, ↓reduceDIte, Nat.add_sub_cancel] at hstep
      exact hstep.trans (ih (by omega))
  exact (hdown k (Nat.lt_succ_self k)).trans (lmt_inv_exit_to_upInit M emptyAns hne S dTapes f)

/-- First two steps of `checkInit` at origin `heads = 0`: `chk0 f → chk1StepL f → chk1Test f`
at `pPrev` (`pPrev + 1 = inPos`). -/
private theorem lmt_chk0_to_chk1Test {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool}
    (S : ℕ) (inPos pPrev : Fin (input.length + 2)) (hp : pPrev.val + 1 = inPos.val)
    (dTapes : Fin (k + 1) → ℤ → Option Bool) (f : Option Bool) :
    let h0 : Fin (k + 1) → ℤ := fun _ => 0
    ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.chk0 f)) inPos dTapes (fun _ => fenceTape S) h0 [])
      (lmtCfg M (some (.chk1Test f)) pPrev dTapes (fun _ => fenceTape S) h0 []) := by
  have hc0 := lmt_reaches_noop M emptyAns (q := .chk0 f) (q' := .chk1StepL f)
    (inRange_origin M S _ inPos dTapes) (by
      dsimp only [lmtTr]
      have ho : atOriginBool (lmtCfg M (some (.chk0 f)) inPos dTapes (fun _ => fenceTape S)
          (fun _ => 0) []).workTapeSymbols = true := by
        simp [atOriginBool, lmtCfg_wMark, fenceTape]
      rw [ho]
      rfl)
  have hc1 := lmt_reaches_origin_inStep M emptyAns S dTapes
    (q := .chk1StepL f) (q' := .chk1Test f) rfl (moveInputPos_pred_succ inPos pPrev hp).1
  exact hc0.trans hc1

/-- Entry prefix of `checkInit` when `heads = 0` and `inPos = 1`: reaches `scanEnter (.cbGoL 0 f)`.
-/
private theorem lmt_chk0_to_cbGoL0 {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool}
    (hne : 1 ≤ input.length) (S : ℕ) (dTapes : Fin (k + 1) → ℤ → Option Bool) (f : Option Bool) :
    let h0 : Fin (k + 1) → ℤ := fun _ => 0
    let p1 : Fin (input.length + 2) := ⟨1, by omega⟩
    ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.chk0 f)) p1 dTapes (fun _ => fenceTape S) h0 [])
      (lmtCfg M (some (.scanEnter (.cbGoL 0 f))) p1 dTapes (fun _ => fenceTape S) h0 []) := by
  let p1 : Fin (input.length + 2) := ⟨1, by omega⟩
  let p0 : Fin (input.length + 2) := ⟨0, by omega⟩
  have h01 := lmt_chk0_to_chk1Test M emptyAns S p1 p0 rfl dTapes f
  have hc2 := lmt_reaches_noop M emptyAns (q := .chk1Test f) (q' := .chk1BackTrue f)
    (inRange_origin M S _ p0 dTapes) (by
      dsimp only [lmtTr]
      rw [inputSymbol_eq_none_of_boundary (Or.inl rfl)]
      rfl)
  have hc3 := lmt_reaches_origin_inStep M emptyAns S dTapes
    (q := .chk1BackTrue f) (q' := .scanEnter (.cbGoL 0 f)) rfl
    (moveInputPos_pred_succ p1 p0 rfl).2
  exact (h01.trans hc2).trans hc3

/-- `checkInit` at `c_init` (`inPos = 1`, `heads = 0`, all tapes blank on `[-S, S]`): lands cleanly
in `atCInit f`. -/
private theorem lmt_checkInit_cInit {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool}
    (hne : 1 ≤ input.length) (S : ℕ) (dTapes : Fin (k + 1) → ℤ → Option Bool) (f : Option Bool)
    (hbl : ∀ i : Fin (k + 1), TapeBlankOn S (dTapes i)) :
    let h0 : Fin (k + 1) → ℤ := fun _ => 0
    let p1 : Fin (input.length + 2) := ⟨1, by omega⟩
    ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.chk0 f)) p1 dTapes (fun _ => fenceTape S) h0 [])
      (lmtCfg M (some (.atCInit f)) p1 dTapes (fun _ => fenceTape S) h0 []) := by
  let h0 : Fin (k + 1) → ℤ := fun _ => 0
  let p1 : Fin (input.length + 2) := ⟨1, by omega⟩
  let mF : Fin (k + 1) → ℤ → Option Bool := fun _ => fenceTape S
  have hir : InRange (S + 1) (lmtCfg M (some (.scanEnter (.cbGoL 0 f))) p1 dTapes mF h0 []) :=
    inRange_lmtCfg fun _ => by dsimp only [h0]; omega
  have hup : ∀ n : ℕ, (hn : n ≤ k + 1) →
      ReachesWithin M emptyAns (S + 1)
        (lmtCfg M (some (.scanEnter (.cbGoL 0 f))) p1 dTapes mF h0 [])
        (lmtCfg M (some (if h : n < k + 1 then .scanEnter (.cbGoL ⟨n, h⟩ f) else .atCInit f))
          p1 dTapes mF h0 []) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [dite_eq_left (Nat.zero_lt_succ k)]
      exact ReachesWithin.refl hir
    | succ n ih =>
      intro hn
      have hlt : n < k + 1 := by omega
      have hprev := ih (by omega)
      rw [dite_eq_left hlt] at hprev
      exact hprev.trans (lmt_checkBlank_fwd_true M emptyAns S p1 dTapes ⟨n, hlt⟩ f (hbl _))
  have hall := hup (k + 1) le_rfl
  rw [dite_eq_right (lt_irrefl _)] at hall
  exact (lmt_chk0_to_cbGoL0 M emptyAns hne S dTapes f).trans hall

/-- `checkInit` at any non-`c_init` `.init` leaf (`heads ≠ 0 ∨ inPos ≠ 1 ∨ ∃ i, ¬ TapeBlankOn S`):
bounces cleanly via `checkInit⁻¹` straight into `atChild .init 0 f`! -/
private theorem lmt_checkInit_ne_cInit {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool}
    (hne : 1 ≤ input.length) (S : ℕ) (inPos : Fin (input.length + 2))
    (hin_bd : 1 ≤ inPos.val ∧ inPos.val ≤ input.length)
    (dTapes : Fin (k + 1) → ℤ → Option Bool) (heads : Fin (k + 1) → ℤ) (f : Option Bool)
    (hheads_in : ∀ i : Fin (k + 1), -(S : ℤ) ≤ heads i ∧ heads i ≤ (S : ℤ))
    (hnot_init : ¬ (heads = (fun _ => 0) ∧ inPos.val = 1 ∧
      ∀ i : Fin (k + 1), TapeBlankOn S (dTapes i))) :
    ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.chk0 f)) inPos dTapes (fun _ => fenceTape S) heads [])
      (lmtCfg M (some (.atChild .init (initZeroIdx M) f)) inPos dTapes
        (fun _ => fenceTape S) heads []) := by
  classical
  let mF : Fin (k + 1) → ℤ → Option Bool := fun _ => fenceTape S
  have hir_h : ∀ (st : Option (LmtState (k + 1) State M)) (p : Fin (input.length + 2)),
      InRange (S + 1) (lmtCfg M st p dTapes mF heads []) :=
    fun _ _ => inRange_lmtCfg fun i => by obtain ⟨h1, h2⟩ := hheads_in i; omega
  by_cases hor : heads = fun _ => 0
  · subst hor
    let h0 : Fin (k + 1) → ℤ := fun _ => 0
    by_cases hp1 : inPos.val = 1
    · have hp1_eq : inPos = ⟨1, Nat.succ_lt_succ (Nat.succ_pos input.length)⟩ := Fin.ext hp1
      subst hp1_eq
      have hex_nb : ∃ n : ℕ, ∃ hn : n < k + 1, ¬ TapeBlankOn S (dTapes ⟨n, hn⟩) := by
        by_contra hno
        apply hnot_init
        refine ⟨rfl, rfl, fun i => ?_⟩
        by_contra hnb
        exact hno ⟨i.val, i.isLt, hnb⟩
      let n0 := Nat.find hex_nb
      obtain ⟨hn0_lt, hn0_nb⟩ := Nat.find_spec hex_nb
      have hn0_min : ∀ n < n0, (hn : n < k + 1) → TapeBlankOn S (dTapes ⟨n, hn⟩) := fun n hn hlt =>
        by_contra fun hnb => Nat.find_min hex_nb hn ⟨hlt, hnb⟩
      have hup : ∀ n (hn : n ≤ n0),
          ReachesWithin M emptyAns (S + 1)
            (lmtCfg M (some (.scanEnter (.cbGoL 0 f))) ⟨1, by omega⟩ dTapes mF h0 [])
            (lmtCfg M (some (.scanEnter (.cbGoL ⟨n, by omega⟩ f))) ⟨1, by omega⟩ dTapes mF h0 []) :=
        fun n => by
          induction n with
          | zero => intro _; exact ReachesWithin.refl (hir_h _ _)
          | succ n ih =>
            intro hle
            have hstep := lmt_checkBlank_fwd_true M emptyAns (input := input) S
              ⟨1, by omega⟩ dTapes ⟨n, by omega⟩ f (hn0_min n (by omega) (by omega))
            simp only [scanExit, show n + 1 < k + 1 by omega, ↓reduceDIte] at hstep
            exact (ih (by omega)).trans hstep
      have hdown : ∀ n (hn : n ≤ n0),
          ReachesWithin M emptyAns (S + 1)
            (lmtCfg M (some (scanExit M (.invGoR ⟨n, by omega⟩ f))) ⟨1, by omega⟩ dTapes mF h0 [])
            (lmtCfg M (some (.inv1StepL f)) ⟨1, by omega⟩ dTapes mF h0 []) := fun n => by
        induction n with
        | zero =>
          intro _
          simp only [scanExit, lt_irrefl, ↓reduceDIte]
          exact ReachesWithin.refl (hir_h _ _)
        | succ n ih =>
          intro hle
          simp only [scanExit, show 0 < (⟨n + 1, by omega⟩ : Fin (k + 1)).val from Nat.succ_pos n,
            ↓reduceDIte, Nat.add_sub_cancel]
          exact (lmt_checkBlank_inv_true M emptyAns S ⟨1, by omega⟩ dTapes
            ⟨n, by omega⟩ f (hn0_min n (by omega) (by omega))).trans (ih (by omega))
      exact (((((lmt_chk0_to_cbGoL0 M emptyAns hne S dTapes f).trans (hup n0 le_rfl)).trans
        (lmt_checkBlank_fwd_false M emptyAns S ⟨1, by omega⟩ dTapes ⟨n0, hn0_lt⟩ f hn0_nb)).trans
        (lmt_checkBlank_inv_false M emptyAns S ⟨1, by omega⟩ dTapes ⟨n0, hn0_lt⟩ f hn0_nb)).trans
        (hdown n0 le_rfl)).trans (lmt_inv_exit_to_upInit M emptyAns hne S dTapes f)
    · let pPrev : Fin (input.length + 2) := ⟨inPos.val - 1, by have := inPos.isLt; omega⟩
      have hpPrev : pPrev.val + 1 = inPos.val := by dsimp only [pPrev]; omega
      have hc2 : ReachesWithin M emptyAns (S + 1)
          (lmtCfg M (some (.chk1Test f)) pPrev dTapes mF h0 [])
          (lmtCfg M (some (.chk1BackUp f)) pPrev dTapes mF h0 []) :=
        lmt_reaches_noop M emptyAns (hir_h _ _) (by
          dsimp only [lmtTr]
          have hin : (lmtCfg M (some (.chk1Test f)) pPrev dTapes mF h0 []).inputSymbol =
              some (input[inPos.val - 2]'(by omega)) :=
            inputSymbolInner (cfg := lmtCfg M (some (.chk1Test f)) pPrev dTapes mF h0 [])
              (inPos.val - 2) (by dsimp only [lmtCfg, pPrev]; omega) (by omega)
          rw [hin]
          rfl)
      exact ((lmt_chk0_to_chk1Test M emptyAns S inPos pPrev hpPrev dTapes f).trans hc2).trans
        (lmt_chk1BackUp_to_upInit M emptyAns S inPos pPrev hpPrev dTapes f)
  · refine lmt_reaches_noop M emptyAns (hir_h _ _) ?_
    dsimp only [lmtTr]
    have hnot_or : atOriginBool
        (lmtCfg M (some (.chk0 f)) inPos dTapes mF heads []).workTapeSymbols = false := by
      simp only [atOriginBool, decide_eq_false_iff_not, not_forall, lmtCfg_wMark, mF]
      have hex : ∃ i, heads i ≠ 0 := by
        by_contra hno
        exact hor (funext fun i => by_contra fun hne => hno ⟨i, hne⟩)
      obtain ⟨i, hi⟩ := hex
      refine ⟨i, ?_⟩
      unfold fenceTape
      rw [ite_eq_right hi]
      split_ifs <;> decide
    rw [hnot_or, ite_eq_right (by decide)]

/-! ### 5. Finite fenced configuration tree and reversible Euler tour -/

/-- Finite configuration of `paddedBoundaryTr` restricted to work-tape coordinates `[-S, S]`. -/
private structure FencedCfg (K : ℕ) (State : Type) (input : List Bool) (S : ℕ) where
  q : PaddedBdState State
  inPos : Fin (input.length + 2)
  tape : Fin K → Fin (2 * S + 1) → Option Bool
  head : Fin K → Fin (2 * S + 1)

private noncomputable instance instFintypeFencedCfg {K : ℕ} {State : Type} [Fintype State]
    {input : List Bool} {S : ℕ} : Fintype (FencedCfg K State input S) :=
  Fintype.ofEquiv
    (PaddedBdState State × Fin (input.length + 2) × (Fin K → Fin (2 * S + 1) → Option Bool) ×
      (Fin K → Fin (2 * S + 1)))
    { toFun := fun ⟨q, p, t, h⟩ => ⟨q, p, t, h⟩
      invFun := fun c => ⟨c.q, c.inPos, c.tape, c.head⟩
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

private def fcToInt (S : ℕ) (x : Fin (2 * S + 1)) : ℤ := (x.val : ℤ) - (S : ℤ)

private def fcOfInt (S : ℕ) (z : ℤ) (h1 : -(S : ℤ) ≤ z) (h2 : z ≤ (S : ℤ)) : Fin (2 * S + 1) :=
  ⟨(z + (S : ℤ)).toNat, by omega⟩

private theorem fcToInt_bounds (S : ℕ) (x : Fin (2 * S + 1)) :
    -(S : ℤ) ≤ fcToInt S x ∧ fcToInt S x ≤ (S : ℤ) := by
  have hx := x.isLt; unfold fcToInt; omega

private theorem fcToInt_ofInt (S : ℕ) (z : ℤ) (h1 : -(S : ℤ) ≤ z) (h2 : z ≤ (S : ℤ)) :
    fcToInt S (fcOfInt S z h1 h2) = z := by
  unfold fcToInt fcOfInt
  dsimp only
  rw [Int.toNat_of_nonneg (by omega)]; omega

private theorem fcOfInt_toInt (S : ℕ) (x : Fin (2 * S + 1)) :
    fcOfInt S (fcToInt S x) (fcToInt_bounds S x).1 (fcToInt_bounds S x).2 = x := by
  apply Fin.ext; unfold fcOfInt fcToInt; dsimp only; omega

private def fcTape {K : ℕ} {State : Type} {input : List Bool} {S : ℕ}
    (u : FencedCfg K State input S) (i : Fin K) (z : ℤ) : Option Bool :=
  if h : -(S : ℤ) ≤ z ∧ z ≤ (S : ℤ) then u.tape i (fcOfInt S z h.1 h.2) else none

private def fcHeads {K : ℕ} {State : Type} {input : List Bool} {S : ℕ}
    (u : FencedCfg K State input S) (i : Fin K) : ℤ :=
  fcToInt S (u.head i)

private theorem fcTape_at_head {K : ℕ} {State : Type} {input : List Bool} {S : ℕ}
    (u : FencedCfg K State input S) (i : Fin K) :
    fcTape u i (fcHeads u i) = u.tape i (u.head i) := by
  unfold fcTape fcHeads
  rw [dite_eq_left (fcToInt_bounds S (u.head i)), fcOfInt_toInt]

/-- Initial fenced configuration `c_init` for non-empty `input` (`1 ≤ input.length`). -/
private def fcInit {K : ℕ} {State : Type} {input : List Bool} (hne : 1 ≤ input.length) (S : ℕ) :
    FencedCfg K State input S where
  q := .init
  inPos := ⟨1, by omega⟩
  tape := fun _ _ => none
  head := fun _ => ⟨S, by omega⟩

private theorem fcTape_fcInit {K : ℕ} {State : Type} {input : List Bool} (hne : 1 ≤ input.length)
    (S : ℕ) : fcTape (fcInit (K := K) (State := State) hne S) = fun _ _ => none := by
  funext i z; unfold fcTape fcInit; split_ifs <;> rfl

private theorem fcHeads_fcInit {K : ℕ} {State : Type} {input : List Bool} (hne : 1 ≤ input.length)
    (S : ℕ) : fcHeads (fcInit (K := K) (State := State) hne S) = fun _ => 0 := by
  funext i; simp [fcHeads, fcInit, fcToInt]

/-- Parent function in the fenced configuration graph `G_S`: `some v` if `u` is locally consistent
and `paddedBoundaryTr` keeps all heads inside `[-S, S]`, else `none` (`u` is a root of `G_S`). -/
private noncomputable def fcParent? {K : ℕ} {State : Type} (M : MultiTapeTM K Bool State)
    {input : List Bool} {S : ℕ} (u : FencedCfg K State input S) :
    Option (FencedCfg K State input S) :=
  if _hok : lmtInpOk u.q (inputAt input u.inPos.val) = true then
    let w : Fin K → Option Bool := fun i => u.tape i (u.head i)
    let act := paddedBoundaryTr M u.q (inputAt input u.inPos.val) w
    if hin : ∀ i : Fin K, -(S : ℤ) ≤ fcToInt S (u.head i) + ((act.workTapes i).2 : ℤ) ∧
        fcToInt S (u.head i) + ((act.workTapes i).2 : ℤ) ≤ (S : ℤ) then
      some
        { q := paddedBoundaryNext M u.q (inputAt input u.inPos.val) w
          inPos := moveInputPos u.inPos act.inputTape
          tape := fun i x => if x = u.head i then (act.workTapes i).1.getD (w i) else u.tape i x
          head := fun i => fcOfInt S (fcToInt S (u.head i) + ((act.workTapes i).2 : ℤ))
            (hin i).1 (hin i).2 }
    else none
  else none

private noncomputable def fcIterParent {K : ℕ} {State : Type} (M : MultiTapeTM K Bool State)
    {input : List Bool} {S : ℕ} : ℕ → FencedCfg K State input S →
    Option (FencedCfg K State input S)
  | 0, u => some u
  | d + 1, u => (fcIterParent M d u).bind (fcParent? M)

private theorem fcIterParent_add {K : ℕ} {State : Type} (M : MultiTapeTM K Bool State)
    {input : List Bool} {S : ℕ} (a b : ℕ) (u : FencedCfg K State input S) :
    fcIterParent M (a + b) u = (fcIterParent M a u).bind (fcIterParent M b) := by
  induction b with
  | zero => simp [fcIterParent]
  | succ b ih =>
    rw [← Nat.add_assoc, fcIterParent, ih]
    cases fcIterParent M a u <;> rfl

private theorem fcIterParent_none_of_le {K : ℕ} {State : Type} (M : MultiTapeTM K Bool State)
    {input : List Bool} {S : ℕ} {d₁ d₂ : ℕ} {u : FencedCfg K State input S}
    (hle : d₁ ≤ d₂) (h : fcIterParent M d₁ u = none) : fcIterParent M d₂ u = none := by
  rw [show d₂ = d₁ + (d₂ - d₁) by omega, fcIterParent_add, h]; rfl

/-- `u` reaches `v` in the fenced forest `G_S`. -/
private def fcReaches {K : ℕ} {State : Type} (M : MultiTapeTM K Bool State)
    {input : List Bool} {S : ℕ} (u v : FencedCfg K State input S) : Prop :=
  ∃ d : ℕ, fcIterParent M d u = some v

private theorem fcReaches_trans {K : ℕ} {State : Type} {M : MultiTapeTM K Bool State}
    {input : List Bool} {S : ℕ} {u v w : FencedCfg K State input S}
    (h1 : fcReaches M u v) (h2 : fcReaches M v w) : fcReaches M u w := by
  obtain ⟨d₁, hd₁⟩ := h1
  obtain ⟨d₂, hd₂⟩ := h2
  exact ⟨d₁ + d₂, by rw [fcIterParent_add, hd₁]; exact hd₂⟩

/-- Well-founded subtree size decrease: whenever `u` reaches a root (`∃ D, fcIterParent M D u =
none`),
every child `v` of `u` (`fcParent? M v = some u`) has strictly fewer descendants in `FencedCfg`. -/
private theorem fc_card_sub_lt {K : ℕ} {State : Type} [Fintype State]
    {M : MultiTapeTM K Bool State} {input : List Bool} {S : ℕ}
    {u v : FencedCfg K State input S} (hacyc : ∃ D, fcIterParent M D u = none)
    (hp : fcParent? M v = some u) :
    letI := Classical.decPred (fun w => fcReaches M w v)
    letI := Classical.decPred (fun w => fcReaches M w u)
    (Finset.univ.filter fun w => fcReaches M w v).card <
      (Finset.univ.filter fun w => fcReaches M w u).card := by
  classical
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact fcReaches_trans hw ⟨1, hp⟩
  · intro heq
    have hu_in : u ∈ Finset.univ.filter (fun w => fcReaches M w u) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨0, rfl⟩
    rw [← heq] at hu_in
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu_in
    obtain ⟨d, hd⟩ := hu_in
    have hcyc : fcIterParent M (d + 1) u = some u := by rw [fcIterParent, hd]; exact hp
    have hloop : ∀ m : ℕ, fcIterParent M (m * (d + 1)) u = some u := by
      intro m
      induction m with
      | zero => simp [fcIterParent]
      | succ m ih => rw [Nat.succ_mul, fcIterParent_add, ih]; exact hcyc
    obtain ⟨D, hD⟩ := hacyc
    have hne := fcIterParent_none_of_le M (d₂ :=
      D * (d + 1)) (Nat.le_mul_of_pos_right D (Nat.succ_pos d)) hD
    rw [hloop D] at hne
    cases hne

/-- Lifting `FencedCfg` into a configuration of `lmtTM M emptyAns` at state `st`. -/
private def fcLift {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) {input : List Bool} {S : ℕ}
    (st : Option (LmtState (k + 1) State M)) (u : FencedCfg (k + 1) State input S) :
    Cfg ((k + 1) + (k + 1)) Bool (LmtState (k + 1) State M) input :=
  lmtCfg M st u.inPos (fcTape u) (fun _ => fenceTape S) (fcHeads u) []

private theorem inRange_fcLift {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) {input : List Bool} {S B : ℕ} (hSB : S ≤ B)
    (st : Option (LmtState (k + 1) State M)) (u : FencedCfg (k + 1) State input S) :
    InRange B (fcLift M st u) :=
  inRange_lmtCfg fun i => by
    dsimp only [fcHeads]
    obtain ⟨h1, h2⟩ := fcToInt_bounds S (u.head i)
    have hSB' : (S : ℤ) ≤ (B : ℤ) := by exact_mod_cast hSB
    omega

private theorem isSome_fenceTape_iff (S : ℕ) (z : ℤ) :
    (fenceTape S z).isSome = true ↔ -(S : ℤ) ≤ z ∧ z ≤ (S : ℤ) := by
  unfold fenceTape
  split_ifs with h0 hin
  · subst h0
    simp
  · simp [hin]
  · simp [hin]

private theorem inFenceBool_fcLift {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) {input : List Bool} {S : ℕ}
    (st : Option (LmtState (k + 1) State M)) (u : FencedCfg (k + 1) State input S) :
    inFenceBool (lmtCfg M st u.inPos (fcTape u) (fun _ => fenceTape S)
      (fcHeads u) []).workTapeSymbols = true := by
  simp only [inFenceBool, decide_eq_true_eq, lmtCfg_wMark, isSome_fenceTape_iff]
  intro i
  exact fcToInt_bounds S (u.head i)

private theorem fcHeads_shift_inRange {K : ℕ} {State : Type} {input : List Bool} {S : ℕ}
    (u : FencedCfg K State input S) (dW : Fin K → SignType) (i : Fin K) :
    -((S + 1 : ℕ) : ℤ) ≤ fcHeads u i + (dW i : ℤ) ∧
      fcHeads u i + (dW i : ℤ) ≤ ((S + 1 : ℕ) : ℤ) := by
  obtain ⟨h1, h2⟩ := fcToInt_bounds S (u.head i)
  have hd : -1 ≤ (dW i : ℤ) ∧ (dW i : ℤ) ≤ 1 := by cases dW i <;> decide
  dsimp only [fcHeads]
  push_cast
  omega

private theorem fcParent?_eq_some_iff {K : ℕ} {State : Type}
    (M : MultiTapeTM K Bool State) {input : List Bool} {S : ℕ}
    {v u : FencedCfg K State input S} :
    fcParent? M v = some u ↔
      ∃ (_ : lmtInpOk v.q (inputAt input v.inPos.val) = true),
        let act := paddedBoundaryTr M v.q (inputAt input v.inPos.val) (fun i => v.tape i (v.head i))
        ∃ (hin : ∀ i : Fin K, -(S : ℤ) ≤ fcToInt S (v.head i) + ((act.workTapes i).2 : ℤ) ∧
            fcToInt S (v.head i) + ((act.workTapes i).2 : ℤ) ≤ (S : ℤ)),
          u = { q := paddedBoundaryNext M v.q (inputAt input v.inPos.val)
                  (fun i => v.tape i (v.head i))
                inPos := moveInputPos v.inPos act.inputTape
                tape := fun i x =>
                  if x = v.head i then (act.workTapes i).1.getD (v.tape i (v.head i))
                  else v.tape i x
                head := fun i => fcOfInt S (fcToInt S (v.head i) + ((act.workTapes i).2 : ℤ))
                  (hin i).1 (hin i).2 } := by
  unfold fcParent?
  constructor
  · intro h
    by_cases hok : lmtInpOk v.q (inputAt input v.inPos.val) = true
    · rw [dite_eq_left hok] at h
      dsimp only at h
      by_cases hin : ∀ i : Fin K,
          -(S : ℤ) ≤ fcToInt S (v.head i) +
            (((paddedBoundaryTr M v.q (inputAt input v.inPos.val)
              (fun j => v.tape j (v.head j))).workTapes i).2 : ℤ) ∧
          fcToInt S (v.head i) +
            (((paddedBoundaryTr M v.q (inputAt input v.inPos.val)
              (fun j => v.tape j (v.head j))).workTapes i).2 : ℤ) ≤ (S : ℤ)
      · rw [dite_eq_left hin] at h
        injection h with heq
        exact ⟨hok, hin, heq.symm⟩
      · rw [dite_eq_right hin] at h
        cases h
    · rw [dite_eq_right hok] at h
      cases h
  · rintro ⟨hok, hin, rfl⟩
    rw [dite_eq_left hok, dite_eq_left hin]

/-- Shifted probe configuration reached from `u` by applying `-r` in lockstep. -/
private noncomputable def probeCfg {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) {input : List Bool} {S : ℕ}
    (u : FencedCfg (k + 1) State input S) (r : LmtStep (k + 1) State)
    (st : Option (LmtState (k + 1) State M)) :
    Cfg ((k + 1) + (k + 1)) Bool (LmtState (k + 1) State M) input :=
  let act := paddedBoundaryTr M r.val.1 r.val.2.1 r.val.2.2
  lmtCfg M st (moveInputPos u.inPos (-act.inputTape)) (fcTape u) (fun _ => fenceTape S)
    (fun i => fcHeads u i + ((-(act.workTapes i).2 : SignType) : ℤ)) []

private theorem inRange_probeCfg {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) {input : List Bool} {S : ℕ}
    (u : FencedCfg (k + 1) State input S) (r : LmtStep (k + 1) State)
    (st : Option (LmtState (k + 1) State M)) :
    InRange (S + 1) (probeCfg M u r st) :=
  inRange_lmtCfg fun i => fcHeads_shift_inRange u
    (fun j => -((paddedBoundaryTr M r.val.1 r.val.2.1 r.val.2.2).workTapes j).2) i

private theorem inRange_lmtCfg_fcHeads {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) {input : List Bool} {S : ℕ}
    (u : FencedCfg (k + 1) State input S) (st : Option (LmtState (k + 1) State M))
    (dT : Fin (k + 1) → ℤ → Option Bool) :
    InRange (S + 1) (lmtCfg M st u.inPos dT (fun _ => fenceTape S) (fcHeads u) []) :=
  inRange_lmtCfg fun i => by
    dsimp only [fcHeads]
    obtain ⟨h1, h2⟩ := fcToInt_bounds S (u.head i)
    push_cast
    omega

/-- Pre-image reconstruction from a matching `probeMatchBool`: constructs the unique in-fence
child `v` of `u` transitioning via `r` and records its head coordinates and input/work symbols. -/
private theorem fcParent?_of_probeMatch {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) {input : List Bool} (hne : 1 ≤ input.length) {S : ℕ}
    (u : FencedCfg (k + 1) State input S) (r : LmtStep (k + 1) State) (f : Option Bool)
    (hq_r : lmtStepNext M r = u.q) (hwk : BdWeakQ u.q u.inPos)
    (hmat : probeMatchBool M r (probeCfg M u r (some (.fromProbe r f))).inputSymbol
      (probeCfg M u r (some (.fromProbe r f))).workTapeSymbols = true) :
    let act := paddedBoundaryTr M r.val.1 r.val.2.1 r.val.2.2
    let pos' := moveInputPos u.inPos (-act.inputTape)
    let heads' : Fin (k + 1) → ℤ := fun i => fcHeads u i + ((-(act.workTapes i).2 : SignType) : ℤ)
    ∃ v : FencedCfg (k + 1) State input S,
      fcParent? M v = some u ∧ v.q = r.val.1 ∧ v.inPos = pos' ∧
      inputAt input v.inPos.val = r.val.2.1 ∧ (fun i => v.tape i (v.head i)) = r.val.2.2 ∧
      BdWeakQ v.q v.inPos ∧ (∀ i, fcHeads v i = heads' i) ∧
      (∀ i, fcTape u i (heads' i) = lmtPostWork M r i) ∧
      (∀ i z, (if z = heads' i then r.val.2.2 i else fcTape u i z) = fcTape v i z) := by
  let act := paddedBoundaryTr M r.val.1 r.val.2.1 r.val.2.2
  let pos' := moveInputPos u.inPos (-act.inputTape)
  let heads' : Fin (k + 1) → ℤ := fun i => fcHeads u i + ((-(act.workTapes i).2 : SignType) : ℤ)
  have hbw := bdWeakQ_backward M hne r (by rwa [hq_r])
  have hmat' : (∀ i : Fin (k + 1), (fenceTape S (heads' i)).isSome = true) ∧
      inputAt input pos'.val = r.val.2.1 ∧
      ∀ i : Fin (k + 1), fcTape u i (heads' i) = lmtPostWork M r i := by
    simp only [probeCfg, probeMatchBool, inFenceBool, Bool.and_eq_true, decide_eq_true_eq,
      Cfg.inputSymbol_eq_inputAt, lmtCfg_wMark, lmtCfg_wData] at hmat
    exact ⟨hmat.1, hmat.2.1, hmat.2.2⟩
  have hin_h : ∀ i : Fin (k + 1), -(S : ℤ) ≤ heads' i ∧ heads' i ≤ (S : ℤ) := fun i => by
    have hs := hmat'.1 i
    unfold fenceTape at hs
    split_ifs at hs with h0 hin
    · omega
    · exact hin
    · cases hs
  let v : FencedCfg (k + 1) State input S :=
    { q := r.val.1
      inPos := pos'
      tape := fun i x => if x = fcOfInt S (heads' i) (hin_h i).1 (hin_h i).2 then r.val.2.2 i
        else u.tape i x
      head := fun i => fcOfInt S (heads' i) (hin_h i).1 (hin_h i).2 }
  have hv_hd : ∀ i, fcHeads v i = heads' i :=
    fun i => fcToInt_ofInt S (heads' i) (hin_h i).1 (hin_h i).2
  have hv_sym : (fun i => v.tape i (v.head i)) = r.val.2.2 := funext fun i => by simp [v]
  have hact_eq :
      paddedBoundaryTr M v.q (inputAt input v.inPos.val) (fun i => v.tape i (v.head i)) = act := by
    rw [hv_sym]
    simp only [v, hmat'.2.1, act]
  have hstep_back : ∀ i, fcToInt S (v.head i) + ((act.workTapes i).2 : ℤ) = fcToInt S (u.head i) :=
    fun i => by
      rw [show fcToInt S (v.head i) = heads' i from hv_hd i]
      simp only [heads', fcHeads, SignType.coe_neg]
      ring
  have hv_par : fcParent? M v = some u := by
    rw [fcParent?_eq_some_iff]
    refine ⟨?_, fun i => ?_, ?_⟩
    · simp only [v, hmat'.2.1]
      exact r.property
    · rw [hact_eq, hstep_back i]
      exact fcToInt_bounds S (u.head i)
    · cases u with
      | mk uq up ut uh =>
        congr 1
        · rw [hv_sym]
          simpa only [v, hmat'.2.1, lmtStepNext] using hq_r.symm
        · rw [hv_sym]
          simpa only [v, hmat'.2.1] using hbw.2.2.1.symm
        · funext i x
          by_cases hx : x = v.head i
          · subst hx
            rw [hv_sym]
            simp only [↓reduceIte, v, hmat'.2.1]
            have hpw := hmat'.2.2 i
            unfold fcTape at hpw
            rw [dite_eq_left (hin_h i)] at hpw
            exact hpw
          · simp only [hx, ↓reduceIte, v]
        · funext i
          apply Fin.ext
          simp only [hact_eq, hstep_back i]
          exact (congrArg Fin.val (fcOfInt_toInt S (uh i))).symm
  refine ⟨v, hv_par, rfl, rfl, hmat'.2.1, hv_sym, hbw.2.2.2 hmat'.2.1, hv_hd, hmat'.2.2,
    fun i z => ?_⟩
  by_cases hz : z = heads' i
  · subst hz
    rw [ite_eq_left rfl]
    unfold fcTape
    rw [dite_eq_left (hin_h i)]
    simp only [v, ↓reduceIte]
  · rw [ite_eq_right hz]
    unfold fcTape
    split_ifs with h1
    · have hne_x : fcOfInt S z h1.1 h1.2 ≠ fcOfInt S (heads' i) (hin_h i).1 (hin_h i).2 := by
        intro heq
        have := congrArg (fcToInt S) heq
        rw [fcToInt_ofInt, fcToInt_ofInt] at this
        exact hz this
      simp only [v, hne_x, ↓reduceIte]
    · rfl

/-- Probe-hit branch of `lmt_euler_probe_step`: when `probeMatchBool` holds at the shifted
configuration `probeCfg`, constructs the in-fence child `v` with `fcParent? M v = some u` and
reaches child entry. -/
private theorem lmt_euler_probe_hit {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool}
    (hne : 1 ≤ input.length) {S : ℕ}
    (u : FencedCfg (k + 1) State input S) (r : LmtStep (k + 1) State) (f : Option Bool)
    (hq_r : lmtStepNext M r = u.q) (hwk : BdWeakQ u.q u.inPos)
    (hmat : probeMatchBool M r (probeCfg M u r (some (.fromProbe r f))).inputSymbol
      (probeCfg M u r (some (.fromProbe r f))).workTapeSymbols = true) :
    ∃ v : FencedCfg (k + 1) State input S,
      fcParent? M v = some u ∧ v.q = r.val.1 ∧
      inputAt input v.inPos.val = r.val.2.1 ∧ (fun i => v.tape i (v.head i)) = r.val.2.2 ∧
      BdWeakQ v.q v.inPos ∧
      ReachesWithin M emptyAns (S + 1) (probeCfg M u r (some (.fromProbe r f)))
        (fcLift M (some (match v.q with
          | .init => .chk0 f
          | q => .atChild q ⟨0, Nat.succ_pos _⟩ f)) v) := by
  obtain ⟨v, hv_par, hv_q, hv_pos, hv_inp, hv_sym, hv_wk, hv_hd, hpw, hv_tape⟩ :=
    fcParent?_of_probeMatch M hne u r f hq_r hwk hmat
  have hs3 := lmt_reaches_noop M emptyAns (q := .fromProbe r f) (q' := .enterChild r f)
    (inRange_probeCfg M u r _) (by
      dsimp only [lmtTr]
      rw [ite_eq_left (by simpa only [probeCfg] using hmat)])
  have hs4 : ReachesWithin M emptyAns (S + 1) (probeCfg M u r (some (.enterChild r f)))
      (fcLift M (some (match v.q with | .init => .chk0 f | q => .atChild q ⟨0, Nat.succ_pos _⟩ f))
        v) := by
    refine ReachesWithin.step ?_ (inRange_probeCfg M u r _) (inRange_fcLift M (by omega) _ v)
    rw [step_of_state (q := .enterChild r f) rfl,
      show (lmtTM M emptyAns).tr _ _ _ = lmtTr M emptyAns _ _ _ from tr_ofTr _ _ _ _ _]
    dsimp only [lmtTr, probeCfg]
    have hcond : (lmtCfg M (some (.enterChild r f)) v.inPos (fcTape u) (fun _ => fenceTape S)
        (fcHeads v) []).inputSymbol = r.val.2.1 ∧
        ∀ i : Fin (k + 1), wData (lmtCfg M (some (.enterChild r f)) v.inPos (fcTape u)
          (fun _ => fenceTape S) (fcHeads v) []).workTapeSymbols i = lmtPostWork M r i := by
      refine ⟨?_, fun i => ?_⟩
      · rw [Cfg.inputSymbol_eq_inputAt]
        exact hv_inp
      · rw [lmtCfg_wData, hv_hd i]
        exact hpw i
    have hcond' : (lmtCfg M (some (.enterChild r f))
        (moveInputPos u.inPos (-(paddedBoundaryTr M r.val.1 r.val.2.1 r.val.2.2).inputTape))
        (fcTape u) (fun _ => fenceTape S)
        (fun i => fcHeads u i +
          (((-((paddedBoundaryTr M r.val.1 r.val.2.1 r.val.2.2).workTapes i).2) : SignType) : ℤ))
        []).inputSymbol = r.val.2.1 ∧
        ∀ i : Fin (k + 1), wData (lmtCfg M (some (.enterChild r f))
          (moveInputPos u.inPos (-(paddedBoundaryTr M r.val.1 r.val.2.1 r.val.2.2).inputTape))
          (fcTape u) (fun _ => fenceTape S)
          (fun i => fcHeads u i +
            (((-((paddedBoundaryTr M r.val.1 r.val.2.1 r.val.2.2).workTapes i).2) : SignType) : ℤ))
          []).workTapeSymbols i = lmtPostWork M r i := by
      simpa only [hv_pos, funext hv_hd] using hcond
    rw [ite_eq_left hcond', apply_dataWriteAct_lmtCfg]
    unfold fcLift
    rw [hv_q, hv_pos]
    congr 1
    · funext i z
      simpa only [Option.getD_some] using hv_tape i z
    · exact funext fun i => (hv_hd i).symm
  exact ⟨v, hv_par, hv_q, hv_inp, hv_sym, hv_wk, hs3.trans hs4⟩

/-- Probe-miss branch of `lmt_euler_probe_step`: when `probeMatchBool` is false at `probeCfg`, no
`BdWeakQ` child `v` transitions to `u` via `r`, and `lmtTM` returns cleanly to `atChild u.q (j+1)`.
-/
private theorem lmt_euler_probe_miss {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool}
    (hne : 1 ≤ input.length) {S : ℕ}
    (u : FencedCfg (k + 1) State input S) (hwk : BdWeakQ u.q u.inPos)
    (j : Fin (inSteps M u.q).length) (f : Option Bool)
    (hmat : ¬ probeMatchBool M ((inSteps M u.q)[j.val]'j.isLt)
      (probeCfg M u ((inSteps M u.q)[j.val]'j.isLt)
        (some (.fromProbe ((inSteps M u.q)[j.val]'j.isLt) f))).inputSymbol
      (probeCfg M u ((inSteps M u.q)[j.val]'j.isLt)
        (some (.fromProbe ((inSteps M u.q)[j.val]'j.isLt) f))).workTapeSymbols = true) :
    let r := (inSteps M u.q)[j.val]'j.isLt
    (∀ v : FencedCfg (k + 1) State input S,
      BdWeakQ v.q v.inPos → fcParent? M v = some u →
        ¬ (v.q = r.val.1 ∧ inputAt input v.inPos.val = r.val.2.1 ∧
          (fun i => v.tape i (v.head i)) = r.val.2.2)) ∧
    ReachesWithin M emptyAns (S + 1) (probeCfg M u r (some (.fromProbe r f)))
      (fcLift M (some (.atChild u.q ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ f)) u) := by
  let r := (inSteps M u.q)[j.val]'j.isLt
  have hq_r : lmtStepNext M r = u.q := (mem_inSteps M u.q r).mp (List.getElem_mem j.isLt)
  have hj_r : (stepIdx M r).val = j.val := stepIdx_getElem M u.q j
  have hbw := bdWeakQ_backward M hne r (by rwa [hq_r])
  let act := paddedBoundaryTr M r.val.1 r.val.2.1 r.val.2.2
  let pos' := moveInputPos u.inPos (-act.inputTape)
  let heads' : Fin (k + 1) → ℤ := fun i => fcHeads u i + ((-(act.workTapes i).2 : SignType) : ℤ)
  have hno_child : ∀ v : FencedCfg (k + 1) State input S,
      BdWeakQ v.q v.inPos → fcParent? M v = some u →
      ¬ (v.q = r.val.1 ∧ inputAt input v.inPos.val = r.val.2.1 ∧
        (fun i => v.tape i (v.head i)) = r.val.2.2) := by
    intro v hv_bd hvp ⟨hvq, hvinp, hvw⟩
    apply hmat
    obtain ⟨hok_v, hin_v, hu_eq⟩ := (fcParent?_eq_some_iff M).mp hvp
    have hact_v : paddedBoundaryTr M v.q (inputAt input v.inPos.val)
        (fun i => v.tape i (v.head i)) = act := by
      rw [hvq, hvinp, hvw]
    have hfw := bdWeakQ_forward M hne (w := fun i => v.tape i (v.head i)) hv_bd hok_v
    have hnc_v : (v.inPos.val = 0 → act.inputTape ≠ .neg) ∧
        (v.inPos.val = input.length + 1 → act.inputTape ≠ .pos) := by
      simpa only [hact_v] using hfw.1
    have hpos_v : pos' = v.inPos := by
      have hup : u.inPos = moveInputPos v.inPos act.inputTape := by
        simpa only [hact_v] using congrArg FencedCfg.inPos hu_eq
      dsimp only [pos']
      rw [hup]
      exact (moveInputPos_neg_cancel v.inPos act.inputTape hnc_v).2.2
    have hhd_v : ∀ i : Fin (k + 1), heads' i = fcHeads v i := fun i => by
      have huh := congrFun (congrArg FencedCfg.head hu_eq) i
      dsimp only [heads', fcHeads] at huh ⊢
      rw [huh, fcToInt_ofInt, hact_v]
      simp only [SignType.coe_neg]
      ring
    simp only [probeCfg, probeMatchBool, inFenceBool, Bool.and_eq_true, decide_eq_true_eq,
      Cfg.inputSymbol_eq_inputAt, lmtCfg_wMark, lmtCfg_wData]
    dsimp only [pos', act, r] at hpos_v
    dsimp only [heads', act, r] at hhd_v
    refine ⟨fun i => ?_, by rw [hpos_v]; exact hvinp, fun i => ?_⟩
    · rw [hhd_v i, isSome_fenceTape_iff]
      exact fcToInt_bounds S (v.head i)
    · rw [hhd_v i]
      unfold fcTape fcHeads
      rw [dite_eq_left (fcToInt_bounds S (v.head i)), fcOfInt_toInt]
      have htp_u := congrFun (congrFun (congrArg FencedCfg.tape hu_eq) i) (v.head i)
      dsimp only at htp_u
      rw [htp_u, ite_eq_left rfl, hact_v, congrFun hvw i]
      rfl
  have hs3 : ReachesWithin M emptyAns (S + 1) (probeCfg M u r (some (.fromProbe r f)))
      (probeCfg M u r (some (.moveFwd r f))) :=
    lmt_reaches_noop M emptyAns (inRange_probeCfg M u r _) (by
      dsimp only [lmtTr]
      rw [ite_eq_right (by simpa only [probeCfg] using hmat)])
  have hs4 : ReachesWithin M emptyAns (S + 1) (probeCfg M u r (some (.moveFwd r f)))
      (fcLift M (some (.afterMoveFwd r f)) u) :=
    lmt_reaches_lockstep M emptyAns (inRange_probeCfg M u r _) (inRange_fcLift M (by omega) _ u)
      rfl hbw.2.2.1 (funext fun i => by
        simp only [SignType.coe_neg]
        ring)
  have hs5 : ReachesWithin M emptyAns (S + 1) (fcLift M (some (.afterMoveFwd r f)) u)
      (fcLift M (some (.atChild u.q ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ f)) u) :=
    lmt_reaches_noop M emptyAns (inRange_fcLift M (by omega) _ u) (by
      dsimp only [lmtTr]
      rw [inFenceBool_fcLift, ite_eq_left rfl]
      exact congrArg (fun x => noopAct (some x)) (atChild_congr hq_r (by simp [hj_r])))
  exact ⟨hno_child, (hs3.trans hs4).trans hs5⟩

/-- Exact characterization of when a candidate `r = (inSteps M u.q)[j]` yields a valid in-fence
child `v` of `u`: moving `-r` from `u` lands inside `[-S, S]` with matching input and post-write
data symbols iff `∃ v, fcParent? M v = some u` via `r`! -/
private theorem lmt_euler_probe_step {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool}
    (hne : 1 ≤ input.length) {S : ℕ}
    (u : FencedCfg (k + 1) State input S) (hwk : BdWeakQ u.q u.inPos)
    (j : Fin (inSteps M u.q).length) (f : Option Bool) :
    let r := (inSteps M u.q)[j.val]'j.isLt
    (∃ v : FencedCfg (k + 1) State input S,
        fcParent? M v = some u ∧ v.q = r.val.1 ∧
        inputAt input v.inPos.val = r.val.2.1 ∧ (fun i => v.tape i (v.head i)) = r.val.2.2 ∧
        BdWeakQ v.q v.inPos ∧
        ReachesWithin M emptyAns (S + 1)
          (fcLift M (some (.atChild u.q ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ f)) u)
          (fcLift M (some (match v.q with
            | .init => .chk0 f
            | q => .atChild q ⟨0, Nat.succ_pos _⟩ f)) v)) ∨
    ((∀ v : FencedCfg (k + 1) State input S,
        BdWeakQ v.q v.inPos → fcParent? M v = some u →
          ¬ (v.q = r.val.1 ∧ inputAt input v.inPos.val = r.val.2.1 ∧
            (fun i => v.tape i (v.head i)) = r.val.2.2)) ∧
      ReachesWithin M emptyAns (S + 1)
        (fcLift M (some (.atChild u.q ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ f)) u)
        (fcLift M (some (.atChild u.q ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ f)) u)) := by
  let r := (inSteps M u.q)[j.val]'j.isLt
  have hq_r : lmtStepNext M r = u.q := (mem_inSteps M u.q r).mp (List.getElem_mem j.isLt)
  have hs1 : ReachesWithin M emptyAns (S + 1)
      (fcLift M (some (.atChild u.q ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ f)) u)
      (fcLift M (some (.moveBack r f)) u) :=
    lmt_reaches_noop M emptyAns (inRange_fcLift M (by omega) _ u) (by
      dsimp only [lmtTr]
      rw [dite_eq_left j.isLt, inFenceBool_fcLift, ite_eq_left rfl])
  have hs2 : ReachesWithin M emptyAns (S + 1) (fcLift M (some (.moveBack r f)) u)
      (probeCfg M u r (some (.fromProbe r f))) :=
    lmt_reaches_lockstep M emptyAns (inRange_fcLift M (by omega) _ u) (inRange_probeCfg M u r _)
      rfl rfl rfl
  let cfgP := probeCfg M u r (some (.fromProbe r f))
  by_cases hmat : probeMatchBool M r cfgP.inputSymbol cfgP.workTapeSymbols = true
  · left
    obtain ⟨v, hv_par, hv_q, hv_inp, hv_sym, hv_wk, hhit⟩ :=
      lmt_euler_probe_hit M emptyAns hne u r f hq_r hwk hmat
    exact ⟨v, hv_par, hv_q, hv_inp, hv_sym, hv_wk, (hs1.trans hs2).trans hhit⟩
  · right
    obtain ⟨hno, hmiss⟩ := lmt_euler_probe_miss M emptyAns hne u hwk j f hmat
    exact ⟨hno, (hs1.trans hs2).trans hmiss⟩

/-- Single data-write step from `atChild u.q len f` to `fromUp r f` when `lmtInpOk` holds at `u`. -/
private theorem lmt_atChild_end_to_fromUp {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool} {S : ℕ}
    (u : FencedCfg (k + 1) State input S) (hok : lmtInpOk u.q (inputAt input u.inPos.val) = true)
    (f : Option Bool) :
    let w : Fin (k + 1) → Option Bool := fun i => u.tape i (u.head i)
    let r : LmtStep (k + 1) State := ⟨(u.q, inputAt input u.inPos.val, w), hok⟩
    let act := paddedBoundaryTr M u.q (inputAt input u.inPos.val) w
    let dTmid : Fin (k + 1) → ℤ → Option Bool := fun i z =>
      if z = fcHeads u i then (act.workTapes i).1.getD (fcTape u i z) else fcTape u i z
    ReachesWithin M emptyAns (S + 1)
      (fcLift M (some (.atChild u.q ⟨(inSteps M u.q).length, Nat.lt_succ_self _⟩ f)) u)
      (lmtCfg M (some (.fromUp r f)) u.inPos dTmid (fun _ => fenceTape S) (fcHeads u) []) := by
  let w : Fin (k + 1) → Option Bool := fun i => u.tape i (u.head i)
  let r : LmtStep (k + 1) State := ⟨(u.q, inputAt input u.inPos.val, w), hok⟩
  let act := paddedBoundaryTr M u.q (inputAt input u.inPos.val) w
  let dTmid : Fin (k + 1) → ℤ → Option Bool := fun i z =>
    if z = fcHeads u i then (act.workTapes i).1.getD (fcTape u i z) else fcTape u i z
  refine ReachesWithin.step ?_ (inRange_fcLift M (by omega) _ u) (inRange_lmtCfg_fcHeads M u _ _)
  rw [step_of_state (q := .atChild u.q ⟨(inSteps M u.q).length, Nat.lt_succ_self _⟩ f) rfl,
    show (lmtTM M emptyAns).tr _ _ _ = lmtTr M emptyAns _ _ _ from tr_ofTr _ _ _ _ _]
  dsimp only [lmtTr]
  have hin_sym : (fcLift M (some (.atChild u.q
    ⟨(inSteps M u.q).length, Nat.lt_succ_self _⟩ f)) u).inputSymbol =
      inputAt input u.inPos.val := Cfg.inputSymbol_eq_inputAt _
  have hwd : wData (fcLift M (some (.atChild u.q
    ⟨(inSteps M u.q).length, Nat.lt_succ_self _⟩ f)) u).workTapeSymbols = w :=
    funext fun i => by simp [fcLift, lmtCfg_wData, fcTape_at_head, w]
  rw [dite_eq_right (lt_irrefl _), hin_sym, dite_eq_left hok, hwd]
  unfold fcLift
  rw [apply_dataWriteAct_lmtCfg]

/-- `probeMatchBool` holds at the post-write midpoint `(u.inPos, dTmid, fcHeads u)`. -/
private theorem probeMatchBool_at_mid {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) {input : List Bool} {S : ℕ}
    (u : FencedCfg (k + 1) State input S) (hok : lmtInpOk u.q (inputAt input u.inPos.val) = true)
    (st : Option (LmtState (k + 1) State M)) :
    let w : Fin (k + 1) → Option Bool := fun i => u.tape i (u.head i)
    let r : LmtStep (k + 1) State := ⟨(u.q, inputAt input u.inPos.val, w), hok⟩
    let act := paddedBoundaryTr M u.q (inputAt input u.inPos.val) w
    let dTmid : Fin (k + 1) → ℤ → Option Bool := fun i z =>
      if z = fcHeads u i then (act.workTapes i).1.getD (fcTape u i z) else fcTape u i z
    probeMatchBool M r
      (lmtCfg M st u.inPos dTmid (fun _ => fenceTape S) (fcHeads u) []).inputSymbol
      (lmtCfg M st u.inPos dTmid (fun _ => fenceTape S) (fcHeads u) []).workTapeSymbols = true := by
  simp only [probeMatchBool, inFenceBool, Bool.and_eq_true, decide_eq_true_eq,
    Cfg.inputSymbol_eq_inputAt, lmtCfg_wMark, lmtCfg_wData]
  refine ⟨fun i => ?_, rfl, fun i => ?_⟩
  · obtain ⟨h1, h2⟩ := fcToInt_bounds S (u.head i)
    unfold fenceTape fcHeads
    split_ifs <;> first | rfl | omega
  · simp [fcTape_at_head, lmtPostWork]

/-- Stepping UP from `atChild u.q len f` to `atChild p.q (j + 1) f` when `fcParent? M u = some p`
(where `r` is `u`'s outgoing transition and `j = stepIdx M r`). -/
private theorem lmt_euler_step_up {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool} {S : ℕ}
    (u p : FencedCfg (k + 1) State input S) (hp : fcParent? M u = some p) (f : Option Bool) :
    ∃ (hok : lmtInpOk u.q (inputAt input u.inPos.val) = true),
      let r : LmtStep (k + 1) State :=
        ⟨(u.q, inputAt input u.inPos.val, fun i => u.tape i (u.head i)), hok⟩
      have hpq : lmtStepNext M r = p.q := by
        obtain ⟨_, _, hpeq⟩ := (fcParent?_eq_some_iff M).mp hp
        rw [hpeq]
        rfl
      ReachesWithin M emptyAns (S + 1)
        (fcLift M (some (.atChild u.q ⟨(inSteps M u.q).length, Nat.lt_succ_self _⟩ f)) u)
        (fcLift M (some (.atChild p.q
          ⟨(stepIdx M r).val + 1, by rw [← hpq]
                                     exact Nat.succ_lt_succ (stepIdx M r).isLt⟩ f)) p) := by
  obtain ⟨hok, hin, hp_eq⟩ := (fcParent?_eq_some_iff M).mp hp
  refine ⟨hok, ?_⟩
  let w : Fin (k + 1) → Option Bool := fun i => u.tape i (u.head i)
  let r : LmtStep (k + 1) State := ⟨(u.q, inputAt input u.inPos.val, w), hok⟩
  let act := paddedBoundaryTr M u.q (inputAt input u.inPos.val) w
  have hpq : lmtStepNext M r = p.q := by rw [hp_eq]; rfl
  let dTmid : Fin (k + 1) → ℤ → Option Bool := fun i z =>
    if z = fcHeads u i then (act.workTapes i).1.getD (fcTape u i z) else fcTape u i z
  have hdTmid_eq : dTmid = fcTape p := by
    funext i z
    rw [hp_eq]
    dsimp only [dTmid, fcTape, fcHeads]
    by_cases hz : z = fcToInt S (u.head i)
    · subst hz
      simp only [dite_eq_left (fcToInt_bounds S (u.head i)), fcOfInt_toInt, ↓reduceIte]
      rfl
    · simp only [hz, ↓reduceIte]
      by_cases h1 : -(S : ℤ) ≤ z ∧ z ≤ (S : ℤ)
      · simp only [h1, and_self, ↓reduceDIte]
        have hne : fcOfInt S z h1.1 h1.2 ≠ u.head i := by
          intro heq
          have := congrArg (fcToInt S) heq
          rw [fcToInt_ofInt] at this
          exact hz this
        simp only [hne, ↓reduceIte]
      · simp only [h1, ↓reduceDIte]
  have hs1 : ReachesWithin M emptyAns (S + 1)
      (fcLift M (some (.atChild u.q ⟨(inSteps M u.q).length, Nat.lt_succ_self _⟩ f)) u)
      (lmtCfg M (some (.fromUp r f)) u.inPos (fcTape p) (fun _ => fenceTape S) (fcHeads u) []) := by
    rw [← hdTmid_eq]
    exact lmt_atChild_end_to_fromUp M emptyAns u hok f
  have hs2 : ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.fromUp r f)) u.inPos (fcTape p) (fun _ => fenceTape S) (fcHeads u) [])
      (lmtCfg M (some (.moveFwd r f)) u.inPos (fcTape p) (fun _ => fenceTape S) (fcHeads u) []) :=
    lmt_reaches_noop M emptyAns (inRange_lmtCfg_fcHeads M u _ _) (by
      dsimp only [lmtTr]
      have hmid : probeMatchBool M r
          (lmtCfg M (some (.fromUp r f)) u.inPos (fcTape p) (fun _ => fenceTape S)
            (fcHeads u) []).inputSymbol
          (lmtCfg M (some (.fromUp r f)) u.inPos (fcTape p) (fun _ => fenceTape S)
            (fcHeads u) []).workTapeSymbols = true := by
        rw [← hdTmid_eq]
        exact probeMatchBool_at_mid M u hok (some (.fromUp r f))
      rw [ite_eq_left hmid])
  have hs3 : ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.moveFwd r f)) u.inPos (fcTape p) (fun _ => fenceTape S) (fcHeads u) [])
      (fcLift M (some (.afterMoveFwd r f)) p) :=
    lmt_reaches_lockstep M emptyAns (inRange_lmtCfg_fcHeads M u _ _)
      (inRange_fcLift M (by omega) _ p) rfl (by rw [hp_eq]) (funext fun i => by
        rw [hp_eq]
        dsimp only [fcHeads]
        exact (fcToInt_ofInt S _ _ _).symm)
  have hs4 : ReachesWithin M emptyAns (S + 1)
      (fcLift M (some (.afterMoveFwd r f)) p)
      (fcLift M (some (.atChild p.q
        ⟨(stepIdx M r).val + 1, by rw [← hpq]
                                   exact Nat.succ_lt_succ (stepIdx M r).isLt⟩ f)) p) :=
    lmt_reaches_noop M emptyAns (inRange_fcLift M (by omega) _ p) (by
      dsimp only [lmtTr]
      rw [inFenceBool_fcLift, ite_eq_left rfl]
      exact congrArg (fun x => noopAct (some x)) (atChild_congr hpq rfl))
  exact ((hs1.trans hs2).trans hs3).trans hs4

/-- Fence-boundary root bounce: when `fcParent? M u = none`, `u.q ≠ .init`, and `lmtInpOk` holds at
`u`, stepping forward leaves `[-S, S]`, bounces off `afterMoveFwd`, and returns cleanly to
`atChild u.q 0 f`. -/
private theorem lmt_euler_root_bounce {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool}
    (hne : 1 ≤ input.length) {S : ℕ}
    (u : FencedCfg (k + 1) State input S) (hwk : BdWeakQ u.q u.inPos)
    (hne_init : u.q ≠ .init) (hroot : fcParent? M u = none)
    (hok : lmtInpOk u.q (inputAt input u.inPos.val) = true) (f : Option Bool) :
    ReachesWithin M emptyAns (S + 1)
      (fcLift M (some (.atChild u.q ⟨(inSteps M u.q).length, Nat.lt_succ_self _⟩ f)) u)
      (fcLift M (some (.atChild u.q ⟨0, Nat.succ_pos _⟩ f)) u) := by
  let w : Fin (k + 1) → Option Bool := fun i => u.tape i (u.head i)
  let r : LmtStep (k + 1) State := ⟨(u.q, inputAt input u.inPos.val, w), hok⟩
  let act := paddedBoundaryTr M u.q (inputAt input u.inPos.val) w
  have hout_fence : ¬ (∀ i : Fin (k + 1),
      -(S : ℤ) ≤ fcToInt S (u.head i) + ((act.workTapes i).2 : ℤ) ∧
      fcToInt S (u.head i) + ((act.workTapes i).2 : ℤ) ≤ (S : ℤ)) := fun hin => by
    unfold fcParent? at hroot
    rw [dite_eq_left hok, dite_eq_left hin] at hroot
    cases hroot
  let dTmid : Fin (k + 1) → ℤ → Option Bool := fun i z =>
    if z = fcHeads u i then (act.workTapes i).1.getD (fcTape u i z) else fcTape u i z
  let posNext := moveInputPos u.inPos act.inputTape
  let headsNext : Fin (k + 1) → ℤ := fun i => fcHeads u i + ((act.workTapes i).2 : ℤ)
  have hir_n : ∀ st, InRange (S + 1)
      (lmtCfg M st posNext dTmid (fun _ => fenceTape S) headsNext []) := fun _ =>
    inRange_lmtCfg fun i => fcHeads_shift_inRange u (fun j => (act.workTapes j).2) i
  have hnot_inFence_n : inFenceBool
      (lmtCfg M (some (.afterMoveFwd r f)) posNext dTmid
        (fun _ => fenceTape S) headsNext []).workTapeSymbols = false := by
    simp only [inFenceBool, decide_eq_false_iff_not, lmtCfg_wMark, isSome_fenceTape_iff]
    exact hout_fence
  have hpos_back : moveInputPos posNext (-act.inputTape) = u.inPos :=
    (moveInputPos_neg_cancel u.inPos act.inputTape (bdWeakQ_forward M hne hwk hok).1).2.2
  have hmid_noop : ∀ (q q' : LmtState (k + 1) State M),
      (∀ inp ws, probeMatchBool M r inp ws = true → lmtTr M emptyAns q inp ws = noopAct (some q')) →
      ReachesWithin M emptyAns (S + 1)
        (lmtCfg M (some q) u.inPos dTmid (fun _ => fenceTape S) (fcHeads u) [])
        (lmtCfg M (some q') u.inPos dTmid (fun _ => fenceTape S) (fcHeads u) []) :=
    fun q q' htr => lmt_reaches_noop M emptyAns (inRange_lmtCfg_fcHeads M u _ _)
      (htr _ _ (probeMatchBool_at_mid M u hok (some q)))
  have hs1 := lmt_atChild_end_to_fromUp M emptyAns u hok f
  have hs2 := hmid_noop (.fromUp r f) (.moveFwd r f) fun _ _ h => by
    dsimp only [lmtTr]; rw [ite_eq_left h]
  have hs3 : ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.moveFwd r f)) u.inPos dTmid (fun _ => fenceTape S) (fcHeads u) [])
      (lmtCfg M (some (.afterMoveFwd r f)) posNext dTmid (fun _ => fenceTape S) headsNext []) :=
    lmt_reaches_lockstep M emptyAns (inRange_lmtCfg_fcHeads M u _ _) (hir_n _) rfl rfl rfl
  have hs4 : ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.afterMoveFwd r f)) posNext dTmid (fun _ => fenceTape S) headsNext [])
      (lmtCfg M (some (.moveBack r f)) posNext dTmid (fun _ => fenceTape S) headsNext []) :=
    lmt_reaches_noop M emptyAns (hir_n _) (by
      dsimp only [lmtTr]
      rw [hnot_inFence_n, ite_eq_right (by decide)])
  have hs5 : ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.moveBack r f)) posNext dTmid (fun _ => fenceTape S) headsNext [])
      (lmtCfg M (some (.fromProbe r f)) u.inPos dTmid (fun _ => fenceTape S) (fcHeads u) []) :=
    lmt_reaches_lockstep M emptyAns (hir_n _) (inRange_lmtCfg_fcHeads M u _ _) rfl hpos_back
      (funext fun i => by simp only [headsNext, r, act, SignType.coe_neg]; ring)
  have hs6 := hmid_noop (.fromProbe r f) (.enterChild r f) fun _ _ h => by
    dsimp only [lmtTr]; rw [ite_eq_left h]
  have hs7 : ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.enterChild r f)) u.inPos dTmid (fun _ => fenceTape S) (fcHeads u) [])
      (fcLift M (some (.atChild u.q ⟨0, Nat.succ_pos _⟩ f)) u) := by
    refine ReachesWithin.step ?_ (inRange_lmtCfg_fcHeads M u _ _) (inRange_fcLift M (by omega) _ u)
    rw [step_of_state (q := .enterChild r f) rfl,
      show (lmtTM M emptyAns).tr _ _ _ = lmtTr M emptyAns _ _ _ from tr_ofTr _ _ _ _ _]
    dsimp only [lmtTr]
    have hcond : (lmtCfg M (some (.enterChild r f)) u.inPos dTmid
      (fun _ => fenceTape S) (fcHeads u) []).inputSymbol = r.val.2.1 ∧
      ∀ i : Fin (k + 1), wData (lmtCfg M (some (.enterChild r f)) u.inPos dTmid
        (fun _ => fenceTape S) (fcHeads u) []).workTapeSymbols i = lmtPostWork M r i :=
      ⟨Cfg.inputSymbol_eq_inputAt _, fun i => by
        simp only [lmtCfg_wData, dTmid, ↓reduceIte, fcTape_at_head, lmtPostWork, act, w, r]⟩
    rw [ite_eq_left hcond, apply_dataWriteAct_lmtCfg]
    unfold fcLift
    have hst : (match r.val.1 with
        | .init => LmtState.chk0 (M := M) f
        | q => .atChild q ⟨0, Nat.succ_pos _⟩ f) =
        LmtState.atChild (M := M) u.q ⟨0, Nat.succ_pos _⟩ f := by
      dsimp only [r]
      cases hq : u.q with
      | init => exact absurd hq hne_init
      | run _ _ _ | checkBd _ _ _ | halt _ _ => rfl
    rw [hst]
    congr 1
    funext i z
    by_cases hz : z = fcHeads u i
    · subst hz
      simp [Option.getD_some, fcTape_at_head, w, r]
    · simp [hz, dTmid]
  exact (((((hs1.trans hs2).trans hs3).trans hs4).trans hs5).trans hs6).trans hs7

/-- Root turn-around at `u` when `fcParent? M u = none` and `u.q ≠ .init`:
- If `u.q = .halt ans bd`, toggles `f ↦ toggleAns ans f` and enters `atChild u.q 0 (toggleAns ans
f)`.
- Otherwise (fence-boundary root with `lmtInpOk = true`), steps outside the fence, bounces off
  `afterMoveFwd` back to `u`, and enters `atChild u.q 0 f`. -/
private theorem lmt_euler_root_turn {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool}
    (hne : 1 ≤ input.length) {S : ℕ}
    (u : FencedCfg (k + 1) State input S) (hwk : BdWeakQ u.q u.inPos)
    (hne_init : u.q ≠ .init) (hroot : fcParent? M u = none) (f : Option Bool) :
    ReachesWithin M emptyAns (S + 1)
      (fcLift M (some (.atChild u.q ⟨(inSteps M u.q).length, Nat.lt_succ_self _⟩ f)) u)
      (fcLift M (some (.atChild u.q ⟨0, Nat.succ_pos _⟩ (toggleIfHalt u.q f))) u) := by
  by_cases hok : lmtInpOk u.q (inputAt input u.inPos.val) = true
  · have htog : toggleIfHalt u.q f = f := by
      cases hq : u.q with
      | halt ans bd =>
        rw [hq] at hok
        simp [lmtInpOk] at hok
      | init | run _ _ _ | checkBd _ _ _ => rfl
    rw [htog]
    exact lmt_euler_root_bounce M emptyAns hne u hwk hne_init hroot hok f
  · refine lmt_reaches_noop M emptyAns (inRange_fcLift M (by omega) _ u) ?_
    rcases u with ⟨uq, up, ut, uh⟩
    dsimp only [lmtTr] at hne_init hok ⊢
    have hok' : lmtInpOk uq (lmtCfg M
        (some (.atChild uq ⟨(inSteps M uq).length, Nat.lt_succ_self _⟩ f)) up
        (fcTape ⟨uq, up, ut, uh⟩) (fun _ => fenceTape S)
        (fcHeads ⟨uq, up, ut, uh⟩) []).inputSymbol ≠ true := by
      rw [Cfg.inputSymbol_eq_inputAt]
      exact hok
    rw [dite_eq_right (lt_irrefl _), dite_eq_right hok']
    cases uq with
    | init => exact absurd rfl hne_init
    | halt _ _ | run _ _ _ | checkBd _ _ _ => rfl

private theorem match_init_eq_chk0 {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapeTM (k + 1) Bool State} {q : PaddedBdState State} (heq : q = .init)
    (f : Option Bool) :
    (match q with | .init => LmtState.chk0 (M := M) f | q => .atChild q ⟨0, Nat.succ_pos _⟩ f) =
      .chk0 f := by rw [heq]

private theorem match_init_eq_atChild {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapeTM (k + 1) Bool State} {q : PaddedBdState State} (hne : q ≠ .init)
    (f : Option Bool) :
    (match q with | .init => LmtState.chk0 (M := M) f | q => .atChild q ⟨0, Nat.succ_pos _⟩ f) =
      .atChild q ⟨0, Nat.succ_pos _⟩ f := by
  cases q with | init => exact absurd rfl hne | run _ _ _ | checkBd _ _ _ | halt _ _ => rfl

private theorem not_cInit_of_ne_fcInit {K : ℕ} {State : Type} {input : List Bool}
    (hne : 1 ≤ input.length) {S : ℕ} {v : FencedCfg K State input S}
    (hvq : v.q = .init) (hne_init : v ≠ fcInit hne S) :
    ¬ (fcHeads v = (fun _ => 0) ∧ v.inPos.val = 1 ∧
      ∀ i : Fin K, TapeBlankOn S (fcTape v i)) := by
  rintro ⟨hh, hip, hbl⟩
  apply hne_init
  cases v with
  | mk vq vp vt vh =>
    dsimp only at hvq hh hip hbl
    subst hvq
    congr 1
    · exact Fin.ext hip
    · funext i x
      have hx := hbl i (fcToInt S x) (fcToInt_bounds S x).1 (fcToInt_bounds S x).2
      unfold fcTape at hx
      rwa [dite_eq_left (fcToInt_bounds S x), fcOfInt_toInt] at hx
    · funext i
      have hi := congrFun hh i
      dsimp only [fcHeads, fcToInt] at hi
      apply Fin.ext
      dsimp only [fcInit]
      omega

/-- Off-spine `.init` leaf bounce: when `v.q = .init` and `v ≠ fcInit hne S`, `checkInit` returns
directly to `atChild v.q (inSteps M v.q).length fl`. -/
private theorem lmt_euler_init_leaf_bounce {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool}
    (hne : 1 ≤ input.length) {S : ℕ} {v : FencedCfg (k + 1) State input S} (fl : Option Bool)
    (hv_wk : BdWeakQ v.q v.inPos) (hvq : v.q = .init) (hv_noInit : ¬ fcReaches M (fcInit hne S) v) :
    ReachesWithin M emptyAns (S + 1)
      (fcLift M (some (match v.q with
        | .init => .chk0 fl
        | q => .atChild q ⟨0, Nat.succ_pos _⟩ fl)) v)
      (fcLift M (some (.atChild v.q ⟨(inSteps M v.q).length, Nat.lt_succ_self _⟩ fl)) v) := by
  have hchk := lmt_checkInit_ne_cInit M emptyAns hne S v.inPos
    (by simpa only [hvq, BdWeakQ] using hv_wk) (fcTape v) (fcHeads v) fl
    (fun i => fcToInt_bounds S (v.head i))
    (not_cInit_of_ne_fcInit hne hvq fun heq => hv_noInit ⟨0, heq ▸ rfl⟩)
  have hz : LmtState.atChild (M := M) .init (initZeroIdx M) fl =
      .atChild v.q ⟨(inSteps M v.q).length, Nat.lt_succ_self _⟩ fl :=
    atChild_congr hvq.symm (by simp [initZeroIdx, hvq, inSteps_init])
  rw [match_init_eq_chk0 hvq fl]
  unfold fcLift
  rwa [hz] at hchk

/-- Stepping UP from child `v` matching `(inSteps M u.q)[idx]` directly to `atChild u.q (idx+1)`. -/
private theorem lmt_euler_step_up_idx {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool} {S : ℕ}
    {v u : FencedCfg (k + 1) State input S} (hv_par : fcParent? M v = some u)
    (idx : Fin (inSteps M u.q).length) (f : Option Bool)
    (hv_q : v.q = ((inSteps M u.q)[idx.val]'idx.isLt).val.1)
    (hv_inp : inputAt input v.inPos.val = ((inSteps M u.q)[idx.val]'idx.isLt).val.2.1)
    (hv_sym : (fun i => v.tape i (v.head i)) = ((inSteps M u.q)[idx.val]'idx.isLt).val.2.2) :
    ReachesWithin M emptyAns (S + 1)
      (fcLift M (some (.atChild v.q ⟨(inSteps M v.q).length, Nat.lt_succ_self _⟩ f)) v)
      (fcLift M (some (.atChild u.q ⟨idx.val + 1, Nat.succ_lt_succ idx.isLt⟩ f)) u) := by
  obtain ⟨hok_v, h_up⟩ := lmt_euler_step_up M emptyAns v u hv_par f
  have hr_eq : (⟨(v.q, inputAt input v.inPos.val, fun i => v.tape i (v.head i)), hok_v⟩ :
      LmtStep (k + 1) State) = (inSteps M u.q)[idx.val]'idx.isLt :=
    Subtype.ext (Prod.ext hv_q (Prod.ext hv_inp hv_sym))
  have hidx_eq : (stepIdx M ⟨(v.q, inputAt input v.inPos.val, fun i => v.tape i (v.head i)),
      hok_v⟩).val = idx.val := hr_eq ▸ stepIdx_getElem M u.q idx
  convert h_up using 3
  exact atChild_congr rfl (by simp [hidx_eq])

/-- Advance `atChild u.q` across any index range `a ≤ b ≤ (inSteps M u.q).length` given
single-index transitions `idx → idx + 1`. -/
private theorem lmt_euler_advance_range {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool} {S : ℕ}
    (u : FencedCfg (k + 1) State input S) (f : Option Bool) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ (inSteps M u.q).length)
    (hstep : ∀ idx : Fin (inSteps M u.q).length, a ≤ idx.val → idx.val < b →
      ReachesWithin M emptyAns (S + 1)
        (fcLift M (some (.atChild u.q ⟨idx.val, Nat.lt_succ_of_lt idx.isLt⟩ f)) u)
        (fcLift M (some (.atChild u.q ⟨idx.val + 1, Nat.succ_lt_succ idx.isLt⟩ f)) u)) :
    ReachesWithin M emptyAns (S + 1)
      (fcLift M (some (.atChild u.q ⟨a, by omega⟩ f)) u)
      (fcLift M (some (.atChild u.q ⟨b, by omega⟩ f)) u) := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab
    exact ReachesWithin.refl (inRange_fcLift M (by omega) _ u)
  | succ b ih =>
    by_cases hlt : a ≤ b
    · exact (ih hlt (by omega) fun idx h1 h2 => hstep idx h1 (by omega)).trans
        (hstep ⟨b, by omega⟩ hlt (Nat.lt_succ_self b))
    · obtain rfl : a = b + 1 := by omega
      exact ReachesWithin.refl (inRange_fcLift M (by omega) _ u)

private theorem fcIterParent_succ_eq_some {K : ℕ} {State : Type}
    (M : MultiTapeTM K Bool State) {input : List Bool} {S : ℕ} {m : ℕ}
    {c u : FencedCfg K State input S} (h : fcIterParent M (m + 1) c = some u) :
    ∃ u', fcIterParent M m c = some u' ∧ fcParent? M u' = some u := by
  rw [fcIterParent] at h
  cases hm : fcIterParent M m c with
  | none =>
    rw [hm] at h
    cases h
  | some u' =>
    rw [hm] at h
    exact ⟨u', rfl, h⟩

/-- **Off-spine subtree Euler tour**: for any node `u` in an acyclic component (`∃ D, fcIterParent
M D u = none`) such that `fcInit ∉ sub(u)`, starting from `atChild u.q 0 f` traverses `u`'s entire
subtree and returns to `atChild u.q (len u.q) f` with `u` and `f` unchanged, staying in
`InRange (S + 1)`. -/
private theorem lmt_euler_subtree_tour {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool}
    (hne : 1 ≤ input.length) {S : ℕ} :
    ∀ n : ℕ, ∀ (u : FencedCfg (k + 1) State input S) (f : Option Bool),
      letI := Classical.decPred (fun w => fcReaches M w u)
      (Finset.univ.filter fun w => fcReaches M w u).card ≤ n →
      BdWeakQ u.q u.inPos →
      (∃ D, fcIterParent M D u = none) →
      ¬ fcReaches M (fcInit hne S) u →
      ∀ j : Fin ((inSteps M u.q).length + 1),
        ReachesWithin M emptyAns (S + 1)
          (fcLift M (some (.atChild u.q j f)) u)
          (fcLift M (some (.atChild u.q ⟨(inSteps M u.q).length, Nat.lt_succ_self _⟩ f)) u) := by
  classical
  intro n
  induction n with
  | zero =>
    intro u _ hcard _ _ _ _
    have hu_in : u ∈ Finset.univ.filter (fun w => fcReaches M w u) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨0, rfl⟩
    have hpos := Finset.card_pos.mpr ⟨u, hu_in⟩
    omega
  | succ n ih =>
    intro u f hcard hwk hacyc hnoInit j
    refine lmt_euler_advance_range M emptyAns u f (Nat.le_of_lt_succ j.isLt) le_rfl
      fun idx _ _ => ?_
    rcases lmt_euler_probe_step M emptyAns hne u hwk idx f with
      ⟨v, hv_par, hv_q, hv_inp, hv_sym, hv_wk, h_enter⟩ | ⟨_, h_miss⟩
    · have hv_card_lt := fc_card_sub_lt hacyc hv_par
      have hv_acyc : ∃ D, fcIterParent M D v = none := by
        obtain ⟨D, hD⟩ := hacyc
        exact ⟨D + 1, by
          rw [show D + 1 = 1 + D by omega, fcIterParent_add]
          simp [fcIterParent, hv_par, hD]⟩
      have hv_noInit : ¬ fcReaches M (fcInit hne S) v :=
        fun hr => hnoInit (fcReaches_trans hr ⟨1, hv_par⟩)
      have h_sub : ReachesWithin M emptyAns (S + 1)
          (fcLift M (some (match v.q with
            | .init => .chk0 f
            | q => .atChild q ⟨0, Nat.succ_pos _⟩ f)) v)
          (fcLift M (some (.atChild v.q ⟨(inSteps M v.q).length, Nat.lt_succ_self _⟩ f)) v) := by
        by_cases hvq_case : v.q = .init
        · exact lmt_euler_init_leaf_bounce M emptyAns hne f hv_wk hvq_case hv_noInit
        · rw [match_init_eq_atChild hvq_case f]
          exact ih v f (by omega) hv_wk hv_acyc hv_noInit ⟨0, Nat.succ_pos _⟩
      exact (h_enter.trans h_sub).trans
        (lmt_euler_step_up_idx M emptyAns hv_par idx f hv_q hv_inp hv_sym)
    · exact h_miss

private theorem lmt_euler_enter_to_end {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool}
    (hne : 1 ≤ input.length) {S : ℕ} (v : FencedCfg (k + 1) State input S) (fl : Option Bool)
    (hv_wk : BdWeakQ v.q v.inPos) (hv_acyc : ∃ D, fcIterParent M D v = none)
    (hv_noInit : ¬ fcReaches M (fcInit hne S) v) :
    ReachesWithin M emptyAns (S + 1)
      (fcLift M (some (match v.q with
        | .init => .chk0 fl
        | q => .atChild q ⟨0, Nat.succ_pos _⟩ fl)) v)
      (fcLift M (some (.atChild v.q ⟨(inSteps M v.q).length, Nat.lt_succ_self _⟩ fl)) v) := by
  classical
  by_cases hvq_c : v.q = .init
  · exact lmt_euler_init_leaf_bounce M emptyAns hne fl hv_wk hvq_c hv_noInit
  · rw [match_init_eq_atChild hvq_c fl]
    exact lmt_euler_subtree_tour M emptyAns hne
      (Finset.univ.filter fun w => fcReaches M w v).card v fl le_rfl hv_wk hv_acyc
      hv_noInit ⟨0, Nat.succ_pos _⟩

/-- Every configuration reachable along `fcIterParent` from `fcInit hne S` satisfies `BdWeakQ`. -/
private theorem fc_iterParent_bdWeakQ {K : ℕ} {State : Type}
    (M : MultiTapeTM K Bool State) {input : List Bool} (hne : 1 ≤ input.length) {S : ℕ} :
    ∀ m (u : FencedCfg K State input S),
      fcIterParent M m (fcInit hne S) = some u → BdWeakQ u.q u.inPos := by
  intro m
  induction m with
  | zero =>
    intro u hu
    injection hu with h
    subst h
    simp [fcInit, BdWeakQ, hne]
  | succ m ih =>
    intro u hu
    obtain ⟨u', hm, hpar⟩ := fcIterParent_succ_eq_some M hu
    obtain ⟨hok', _, heq⟩ := (fcParent?_eq_some_iff M).mp hpar
    rw [heq]
    exact (bdWeakQ_forward M hne (w := fun i => u'.tape i (u'.head i)) (ih u' hm) hok').2

private theorem fc_parent_ne_init {K : ℕ} {State : Type}
    (M : MultiTapeTM K Bool State) {input : List Bool} {S : ℕ}
    {a b : FencedCfg K State input S} (hab : fcParent? M a = some b) : b.q ≠ .init := by
  obtain ⟨_, _, heq⟩ := (fcParent?_eq_some_iff M).mp hab
  rw [heq]
  exact paddedBoundaryNext_ne_init M _ _ _

private theorem fc_parent_step_q {K : ℕ} {State : Type}
    (M : MultiTapeTM K Bool State) {input : List Bool} {S : ℕ}
    {a b : FencedCfg K State input S} (hab : fcParent? M a = some b)
    (hok : lmtInpOk a.q (inputAt input a.inPos.val) = true) :
    lmtStepNext M ⟨(a.q, inputAt input a.inPos.val, fun i => a.tape i (a.head i)), hok⟩ = b.q := by
  obtain ⟨_, _, heq⟩ := (fcParent?_eq_some_iff M).mp hab
  rw [heq]
  rfl

/-- Local backward injectivity of `fcParent?`: two `BdWeakQ` configurations sharing the same parent
`u` and the same local transition record `(q, inputSymbol, workTapeSymbols)` are identical. -/
private theorem fc_unique_child_of_step {K : ℕ} {State : Type}
    (M : MultiTapeTM K Bool State) {input : List Bool} (hne : 1 ≤ input.length) {S : ℕ}
    {v u' u : FencedCfg K State input S}
    (hv_wk : BdWeakQ v.q v.inPos) (hu'_wk : BdWeakQ u'.q u'.inPos)
    (hv_par : fcParent? M v = some u) (hu'_par : fcParent? M u' = some u)
    (hv_q : v.q = u'.q) (hv_inp : inputAt input v.inPos.val = inputAt input u'.inPos.val)
    (hv_sym : (fun i => v.tape i (v.head i)) = fun i => u'.tape i (u'.head i)) :
    v = u' := by
  obtain ⟨hok_v, _, hvu⟩ := (fcParent?_eq_some_iff M).mp hv_par
  obtain ⟨hok_u', _, huu⟩ := (fcParent?_eq_some_iff M).mp hu'_par
  have hact_eq : paddedBoundaryTr M v.q (inputAt input v.inPos.val)
      (fun i => v.tape i (v.head i)) =
      paddedBoundaryTr M u'.q (inputAt input u'.inPos.val) (fun i => u'.tape i (u'.head i)) := by
    rw [hv_q, hv_inp, hv_sym]
  have hpos_eq : v.inPos = u'.inPos := by
    have hmv : moveInputPos v.inPos (paddedBoundaryTr M u'.q (inputAt input u'.inPos.val)
        (fun i => u'.tape i (u'.head i))).inputTape =
        moveInputPos u'.inPos (paddedBoundaryTr M u'.q (inputAt input u'.inPos.val)
        (fun i => u'.tape i (u'.head i))).inputTape := by
      have h1 := congrArg FencedCfg.inPos hvu.symm
      dsimp only at h1
      rw [hact_eq] at h1
      have h2 := congrArg FencedCfg.inPos huu.symm
      dsimp only at h2
      exact h1.trans h2.symm
    have hfw1 := bdWeakQ_forward M hne (w := fun i => v.tape i (v.head i)) hv_wk hok_v
    have hfw2 := bdWeakQ_forward M hne (w := fun i => u'.tape i (u'.head i)) hu'_wk hok_u'
    rw [hact_eq] at hfw1
    exact moveInputPos_injective_of_noClamp hfw1.1 hfw2.1 hmv
  have hhd_eq : v.head = u'.head := funext fun i => by
    have h1 := congrFun (congrArg FencedCfg.head hvu.symm) i
    have h2 := congrFun (congrArg FencedCfg.head huu.symm) i
    dsimp only at h1 h2
    have h3 := congrArg (fcToInt S) (h1.trans h2.symm)
    rw [fcToInt_ofInt, fcToInt_ofInt, hact_eq] at h3
    have h4 : fcToInt S (v.head i) = fcToInt S (u'.head i) := by omega
    apply Fin.ext
    unfold fcToInt at h4
    omega
  have htp_eq : v.tape = u'.tape := funext fun i => funext fun x => by
    by_cases hx : x = u'.head i
    · subst hx
      have hhi := congrFun hhd_eq i
      rw [← hhi]
      exact (congrFun hv_sym i).trans (congrArg (u'.tape i) hhi.symm)
    · have h1 := congrFun (congrFun (congrArg FencedCfg.tape (hvu.symm.trans huu)) i) x
      dsimp only at h1
      rw [hhd_eq, ite_eq_right hx, ite_eq_right hx] at h1
      exact h1
  cases v
  cases u'
  congr 1

/-- Off-spine sibling probe step along the spine from `fcInit hne S` to root `r`: any non-spine
child index `idx ≠ stepIdx` advances `idx → idx + 1` leaving `u` and flag `fl` unchanged. -/
private theorem lmt_euler_non_spine_step {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool}
    (hne : 1 ≤ input.length) {S d m : ℕ} {r u' u : FencedCfg (k + 1) State input S}
    (hd : fcIterParent M d (fcInit hne S) = some r) (hroot : fcParent? M r = none)
    (hle : m + 1 ≤ d) (hm : fcIterParent M m (fcInit hne S) = some u')
    (hu : fcParent? M u' = some u)
    (hok' : lmtInpOk u'.q (inputAt input u'.inPos.val) = true)
    (fl : Option Bool) (idx : Fin (inSteps M u.q).length)
    (hne_idx : idx.val ≠ (stepIdx M
      ⟨(u'.q, inputAt input u'.inPos.val, fun i => u'.tape i (u'.head i)), hok'⟩).val) :
    ReachesWithin M emptyAns (S + 1)
      (fcLift M (some (.atChild u.q ⟨idx.val, Nat.lt_succ_of_lt idx.isLt⟩ fl)) u)
      (fcLift M (some (.atChild u.q ⟨idx.val + 1, Nat.succ_lt_succ idx.isLt⟩ fl)) u) := by
  let rStep : LmtStep (k + 1) State :=
    ⟨(u'.q, inputAt input u'.inPos.val, fun i => u'.tape i (u'.head i)), hok'⟩
  have hu2 : fcIterParent M (m + 1) (fcInit hne S) = some u := by
    rw [fcIterParent, hm]
    exact hu
  have hu_acyc : ∃ D, fcIterParent M D u = none := by
    refine ⟨(d - (m + 1)) + 1, ?_⟩
    have hadd := fcIterParent_add M (m + 1) (d - (m + 1)) (fcInit hne S)
    rw [show m + 1 + (d - (m + 1)) = d by omega, hd, hu2] at hadd
    dsimp only [Option.bind] at hadd
    rw [fcIterParent, ← hadd]
    exact hroot
  rcases lmt_euler_probe_step M emptyAns hne u (fc_iterParent_bdWeakQ M hne (m + 1) u hu2) idx fl
    with ⟨v, hv_par, hv_q, hv_inp, hv_sym, hv_wk, h_enter⟩ | ⟨_, h_miss⟩
  · have hv_ne_u' : v ≠ u' := by
      intro heq
      subst heq
      have hr_eq : rStep = (inSteps M u.q)[idx.val]'idx.isLt :=
        Subtype.ext (Prod.ext hv_q (Prod.ext hv_inp hv_sym))
      exact hne_idx (by
        change idx.val = (stepIdx M rStep).val
        rw [hr_eq, stepIdx_getElem M u.q idx])
    have hv_noInit : ¬ fcReaches M (fcInit hne S) v := by
      rintro ⟨dv, hdv⟩
      have hu1 : fcIterParent M (dv + 1) (fcInit hne S) = some u := by
        rw [fcIterParent, hdv]
        exact hv_par
      have hno_loop : ∀ p > 0, fcIterParent M p u ≠ some u := fun p hp hcyc => by
        obtain ⟨D, hD⟩ := hu_acyc
        have hloop : ∀ q : ℕ, fcIterParent M (q * p) u = some u := fun q => by
          induction q with
          | zero => simp [fcIterParent]
          | succ q ihq =>
            rw [Nat.succ_mul, fcIterParent_add, ihq]
            exact hcyc
        have hnone := fcIterParent_none_of_le M (d₂ := D * p) (Nat.le_mul_of_pos_right D hp) hD
        rw [hloop D] at hnone
        cases hnone
      have hdeq : dv = m := by
        by_contra hne_d
        rcases lt_or_gt_of_ne hne_d with hlt | hgt
        · have hadd := fcIterParent_add M (dv + 1) (m - dv) (fcInit hne S)
          rw [show dv + 1 + (m - dv) = m + 1 by omega, hu2, hu1] at hadd
          exact hno_loop (m - dv) (by omega) hadd.symm
        · have hadd := fcIterParent_add M (m + 1) (dv - m) (fcInit hne S)
          rw [show m + 1 + (dv - m) = dv + 1 by omega, hu1, hu2] at hadd
          exact hno_loop (dv - m) (by omega) hadd.symm
      subst hdeq
      rw [hm] at hdv
      injection hdv with hveq
      exact hv_ne_u' hveq.symm
    have hv_acyc : ∃ D, fcIterParent M D v = none := by
      obtain ⟨D, hD⟩ := hu_acyc
      exact ⟨D + 1, by
        rw [show D + 1 = 1 + D by omega, fcIterParent_add]
        simp [fcIterParent, hv_par, hD]⟩
    have h_sub := lmt_euler_enter_to_end M emptyAns hne v fl hv_wk hv_acyc hv_noInit
    exact (h_enter.trans h_sub).trans
      (lmt_euler_step_up_idx M emptyAns hv_par idx fl hv_q hv_inp hv_sym)
  · exact h_miss

/-- Spine ascent of `lmt_euler_round`: ascends from `fcInit hne S` (`m = 0`) to any node `u` on
the spine (`m ≤ d`), finishing all right off-spine siblings with flag `none`. -/
private theorem lmt_euler_spine_ascent {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool}
    (hne : 1 ≤ input.length) {S d : ℕ} {r : FencedCfg (k + 1) State input S}
    (hd : fcIterParent M d (fcInit hne S) = some r) (hroot : fcParent? M r = none) :
    ∀ m ≤ d, ∀ (u : FencedCfg (k + 1) State input S),
      fcIterParent M m (fcInit hne S) = some u →
      ReachesWithin M emptyAns (S + 1)
        (fcLift M (some (.atChild .init (initZeroIdx M) none)) (fcInit hne S))
        (fcLift M (some (.atChild u.q ⟨(inSteps M u.q).length, Nat.lt_succ_self _⟩ none)) u) := by
  intro m
  induction m with
  | zero =>
    intro _ u hu
    injection hu with h
    subst h
    have h0 : LmtState.atChild (M := M) .init (initZeroIdx M) none =
        .atChild (fcInit (K := k + 1) (State := State) hne S).q
          ⟨(inSteps M (fcInit hne S).q).length, Nat.lt_succ_self _⟩ none :=
      atChild_congr rfl (by simp [initZeroIdx, fcInit, inSteps_init])
    rw [h0]
    exact ReachesWithin.refl (inRange_fcLift M (by omega) _ _)
  | succ m ih =>
    intro hle u hu
    obtain ⟨u', hm, hpar⟩ := fcIterParent_succ_eq_some M hu
    have hprev := ih (by omega) u' hm
    obtain ⟨hok', hup⟩ := lmt_euler_step_up M emptyAns u' u hpar none
    let rStep : LmtStep (k + 1) State :=
      ⟨(u'.q, inputAt input u'.inPos.val, fun i => u'.tape i (u'.head i)), hok'⟩
    have hpq : lmtStepNext M rStep = u.q := fc_parent_step_q M hpar hok'
    have hj0_le : (stepIdx M rStep).val + 1 ≤ (inSteps M u.q).length := by
      rw [← hpq]
      exact Nat.succ_le_of_lt (stepIdx M rStep).isLt
    have hrest := lmt_euler_advance_range M emptyAns u none hj0_le le_rfl fun idx h1 _ =>
      lmt_euler_non_spine_step M emptyAns hne hd hroot hle hm hpar hok' none idx
        (by dsimp only [rStep] at h1; omega)
    exact (hprev.trans hup).trans hrest

/-- Spine descent of `lmt_euler_round`: descends from any spine node `u` (`m ≤ d`) down to
`chk0 f'` at `fcInit hne S`, exploring all left off-spine siblings with flag `f'`. -/
private theorem lmt_euler_spine_descent {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool}
    (hne : 1 ≤ input.length) {S d : ℕ} {r : FencedCfg (k + 1) State input S}
    (hd : fcIterParent M d (fcInit hne S) = some r) (hroot : fcParent? M r = none)
    (f' : Option Bool) :
    ∀ m ≤ d, ∀ (u : FencedCfg (k + 1) State input S),
      fcIterParent M m (fcInit hne S) = some u →
      ReachesWithin M emptyAns (S + 1)
        (fcLift M (some (match u.q with
          | .init => .chk0 f'
          | q => .atChild q ⟨0, Nat.succ_pos _⟩ f')) u)
        (fcLift M (some (.chk0 f')) (fcInit hne S)) := by
  intro m
  induction m with
  | zero =>
    intro _ u hu
    injection hu with h
    subst h
    exact ReachesWithin.refl (inRange_fcLift M (by omega) _ _)
  | succ m ih =>
    intro hle u hu
    obtain ⟨u', hm, hpar⟩ := fcIterParent_succ_eq_some M hu
    rw [match_init_eq_atChild (fc_parent_ne_init M hpar) f']
    obtain ⟨hok', _, _⟩ := (fcParent?_eq_some_iff M).mp hpar
    let rStep : LmtStep (k + 1) State :=
      ⟨(u'.q, inputAt input u'.inPos.val, fun i => u'.tape i (u'.head i)), hok'⟩
    have hpq : lmtStepNext M rStep = u.q := fc_parent_step_q M hpar hok'
    let jSpine : Fin (inSteps M u.q).length :=
      ⟨(stepIdx M rStep).val, by rw [← hpq]; exact (stepIdx M rStep).isLt⟩
    have hleft := lmt_euler_advance_range M emptyAns u f' (Nat.zero_le jSpine.val)
      (Nat.le_of_lt jSpine.isLt) fun idx _ h2 =>
        lmt_euler_non_spine_step M emptyAns hne hd hroot hle hm hpar hok' f' idx
          (by dsimp only [jSpine, rStep] at h2; omega)
    have hr_spine : (inSteps M u.q)[jSpine.val]'jSpine.isLt = rStep := by
      have := getElem_stepIdx M rStep
      simpa only [jSpine, hpq] using this
    rcases lmt_euler_probe_step M emptyAns hne u
        (fc_iterParent_bdWeakQ M hne (m + 1) u hu) jSpine f'
      with ⟨v, hv_par, hv_q, hv_inp, hv_sym, hv_wk, h_enter⟩ | ⟨hno_c, _⟩
    · rw [hr_spine] at hv_q hv_inp hv_sym
      have hv_eq_u' := fc_unique_child_of_step M hne hv_wk (fc_iterParent_bdWeakQ M hne m u' hm)
        hv_par hpar hv_q hv_inp hv_sym
      rw [hv_eq_u'] at h_enter
      exact (hleft.trans h_enter).trans (ih (by omega) u' hm)
    · exfalso
      rw [hr_spine] at hno_c
      exact hno_c u' (fc_iterParent_bdWeakQ M hne m u' hm) hpar ⟨rfl, rfl, rfl⟩

/-- **Full reversible Euler tour round at fence `S`**: assuming `fcInit hne S` reaches a root `r`
in `d ≥ 1` steps (`fcIterParent M d (fcInit hne S) = some r`, `fcParent? M r = none`), starting
from `atChild .init 0 none` at `c_init` traverses the entire tree `T_S` and arrives cleanly at
`atCInit (toggleIfHalt r.q none)` at `c_init`, staying inside `InRange (S + 1)`! -/
private theorem lmt_euler_round {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool}
    (hne : 1 ≤ input.length) {S : ℕ} {d : ℕ} {r : FencedCfg (k + 1) State input S}
    (hd : fcIterParent M d (fcInit hne S) = some r) (hroot : fcParent? M r = none) :
    ReachesWithin M emptyAns (S + 1)
      (fcLift M (some (.atChild .init (initZeroIdx M) none)) (fcInit hne S))
      (fcLift M (some (.atCInit (toggleIfHalt r.q none))) (fcInit hne S)) := by
  have hinit_par : (fcParent? M (fcInit hne S)).isSome = true := by
    let ci : FencedCfg (k + 1) State input S := fcInit hne S
    change (fcParent? M ci).isSome = true
    unfold fcParent?
    have hin : inputAt input ci.inPos.val = some (input[0]'(by omega)) := by
      simp [ci, fcInit, inputAt]
    have hok : lmtInpOk ci.q (inputAt input ci.inPos.val) = true := by
      rw [hin]
      rfl
    rw [dite_eq_left hok]
    dsimp only
    rw [dite_eq_left (fun i => by simp [ci, fcInit, fcToInt, paddedBoundaryTr])]
    rfl
  have hd_pos : 1 ≤ d := by
    cases d with
    | zero =>
      injection hd with hr
      subst hr
      rw [hroot] at hinit_par
      cases hinit_par
    | succ d' => exact Nat.succ_pos d'
  have hr_ne_init : r.q ≠ .init := by
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    rw [fcIterParent] at hd
    cases hm : fcIterParent M d' (fcInit hne S) with
    | none =>
      rw [hm] at hd
      cases hd
    | some u' =>
      rw [hm] at hd
      exact fc_parent_ne_init M hd
  let f' := toggleIfHalt r.q none
  have hasc := lmt_euler_spine_ascent M emptyAns hne hd hroot d le_rfl r hd
  have hturn := lmt_euler_root_turn M emptyAns hne r (fc_iterParent_bdWeakQ M hne d r hd)
    hr_ne_init hroot none
  have hdesc := lmt_euler_spine_descent M emptyAns hne hd hroot f' d le_rfl r hd
  rw [match_init_eq_atChild hr_ne_init f'] at hdesc
  have hchk' : ReachesWithin M emptyAns (S + 1)
      (fcLift M (some (.chk0 f')) (fcInit hne S))
      (fcLift M (some (.atCInit f')) (fcInit hne S)) := by
    unfold fcLift
    rw [fcHeads_fcInit]
    exact lmt_checkInit_cInit M emptyAns hne S
      (fcTape (fcInit (K := k + 1) (State := State) hne S)) f'
      (fun _ _ _ _ => by simp [fcTape_fcInit])
  exact (hasc.trans hturn).trans (hdesc.trans hchk')

/-! ### 6. Simulation of `M` in `FencedCfg` and iterative-deepening halting theorem -/

/-- Discrete intermediate value theorem on a `MultiTapeTM` run: if tape `i` visits at most `s`
distinct cells during steps `0 .. t`, every head position at steps `0 .. t` lies in `[-s, s]`. -/
private theorem head_bounds_of_runsInSpace {K : ℕ} {State : Type*}
    (M : MultiTapeTM K Bool State) {input : List Bool} {t s : ℕ}
    (hsp : M.RunsInSpace input s) (i : Fin K) :
    ∀ j ≤ t, -(s : ℤ) ≤ (M.runFrom (M.initCfg input) j).workTapePos i ∧
      (M.runFrom (M.initCfg input) j).workTapePos i ≤ (s : ℤ) := by
  let p := MultiTapeNTM.ComputationPath.ofDeterministic M input t
  let V := MultiTapeNTM.RunPath.visitedByTapeHead p.toRunPath i
  have hV_le : V.card ≤ s := by
    have hsum : V.card ≤ p.space := by
      have h1 : V.card = MultiTapeNTM.RunPath.spaceUsedByTape p.toRunPath i := rfl
      rw [h1]
      exact Finset.single_le_sum (f := fun j => MultiTapeNTM.RunPath.spaceUsedByTape p.toRunPath j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact hsum.trans (hsp p)
  have hmem_at : ∀ j ≤ t, (M.runFrom (M.initCfg input) j).workTapePos i ∈ V := by
    intro j hj
    rw [MultiTapeNTM.RunPath.mem_visitedByTapeHead]
    exact ⟨p.toRunPath ⟨j, Nat.lt_succ_of_le hj⟩, ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl⟩, rfl⟩
  have hstep_diff : ∀ j,
      -1 ≤ (M.runFrom (M.initCfg input) (j + 1)).workTapePos i -
        (M.runFrom (M.initCfg input) j).workTapePos i ∧
      (M.runFrom (M.initCfg input) (j + 1)).workTapePos i -
        (M.runFrom (M.initCfg input) j).workTapePos i ≤ 1 := by
    intro j
    have hsucc : M.runFrom (M.initCfg input) (j + 1) = M.step (M.runFrom (M.initCfg input) j) := by
      rw [runFrom, Function.iterate_succ_apply', ← runFrom]
    rw [hsucc]
    set cj := M.runFrom (M.initCfg input) j
    cases hst : cj.state with
    | none =>
      have hself : M.step cj = cj := step_of_halt hst
      rw [hself]; omega
    | some q =>
      rw [step_of_state hst, Action.apply_workTapePos]
      dsimp only
      have hd : -1 ≤ (((M.tr q cj.inputSymbol cj.workTapeSymbols).workTapes i).2 : ℤ) ∧
          (((M.tr q cj.inputSymbol cj.workTapeSymbols).workTapes i).2 : ℤ) ≤ 1 := by
        cases ((M.tr q cj.inputSymbol cj.workTapeSymbols).workTapes i).2 <;> decide
      omega
  have hivt : ∀ j ≤ t, ∀ z : ℤ,
      ((0 ≤ z ∧ z ≤ (M.runFrom (M.initCfg input) j).workTapePos i) ∨
        ((M.runFrom (M.initCfg input) j).workTapePos i ≤ z ∧ z ≤ 0)) → z ∈ V := by
    intro j
    induction j with
    | zero =>
      intro _ z hz
      have hz0 : z = 0 := by simp [runFrom, Cfg.init] at hz; omega
      subst hz0; exact hmem_at 0 (Nat.zero_le t)
    | succ j ih =>
      intro hj z hz
      have hdiff := hstep_diff j
      by_cases hcur : z = (M.runFrom (M.initCfg input) (j + 1)).workTapePos i
      · rw [hcur]; exact hmem_at (j + 1) hj
      · exact ih (by omega) z (by omega)
  intro j hj
  set x := (M.runFrom (M.initCfg input) j).workTapePos i
  constructor
  · by_cases hx : 0 ≤ x
    · omega
    · have hsub : Finset.Icc x 0 ⊆ V := fun z hz => by
        rw [Finset.mem_Icc] at hz; exact hivt j hj z (Or.inr hz)
      have hcard := Finset.card_le_card hsub
      rw [Int.card_Icc] at hcard; omega
  · by_cases hx : x ≤ 0
    · omega
    · have hsub : Finset.Icc 0 x ⊆ V := fun z hz => by
        rw [Finset.mem_Icc] at hz; exact hivt j hj z (Or.inl hz)
      have hcard := Finset.card_le_card hsub
      rw [Int.card_Icc] at hcard; omega

/-- `PaddedBdInv` at any non-halting state implies local input consistency `lmtInpOk = true`. -/
private theorem lmtInpOk_of_paddedBdInv {State : Type} {input : List Bool} (hne : 1 ≤ input.length)
    {q : PaddedBdState State} {pos : Fin (input.length + 2)}
    (hinv : PaddedBdInv q pos) (hnot_halt : ∀ a b', q ≠ .halt a b') :
    lmtInpOk q (inputAt input pos.val) = true := by
  cases q with
  | halt a b' => exact absurd rfl (hnot_halt a b')
  | checkBd _ _ _ => rfl
  | init =>
    dsimp only [PaddedBdInv] at hinv
    simp only [lmtInpOk, hinv, inputAt_succ, Option.isSome_iff_exists]
    exact ⟨input[0]'(by omega),
      by simp [List.getElem?_eq_getElem (by omega : 0 < input.length)]⟩
  | run _ bd' _ =>
    dsimp only [PaddedBdInv] at hinv
    have hlt := pos.isLt
    dsimp only [lmtInpOk]
    by_cases h1 : bd' = 1
    · rw [ite_eq_left h1]
      have hmid := hinv.2.2.mp h1
      cases hs : inputAt input pos.val with
      | some _ => rfl
      | none =>
        have := (inputAt_eq_none_iff input pos.val).mp hs
        omega
    · rw [ite_eq_right h1, Option.isNone_iff_eq_none, inputAt_eq_none_iff]
      have h02 : bd' = 0 ∨ bd' = 2 := by omega
      rcases h02 with rfl | rfl
      · exact Or.inl (hinv.1.mp rfl)
      · have h2 := hinv.2.1.mp rfl
        omega

/-- Single-step lifting of a `paddedBoundaryTM` configuration `cp` (matching `u` inside fence `s`)
to `fcParent? M u = some u'` matching `P.step cp`. -/
private theorem lmtBase_track_step {k : ℕ} {State : Type}
    (M : MultiTapeTM (k + 1) Bool State) {input : List Bool} {s : ℕ} (hne : 1 ≤ input.length)
    {cp : Cfg (k + 1) Bool (PaddedBdState State) input}
    {u : FencedCfg (k + 1) State input s}
    (hst : cp.state = some u.q) (hip : u.inPos = cp.inputPos)
    (htp : fcTape u = cp.workTapes) (hhd : fcHeads u = cp.workTapePos)
    (hinv : PaddedBdInv u.q u.inPos) (hnot_halt : ∀ a b', u.q ≠ .halt a b')
    (hwp_next : ∀ i : Fin (k + 1),
      -(s : ℤ) ≤ ((paddedBoundaryTM M).step cp).workTapePos i ∧
      ((paddedBoundaryTM M).step cp).workTapePos i ≤ (s : ℤ))
    (hbl_next : ∀ (i : Fin (k + 1)) (z : ℤ), ¬ (-(s : ℤ) ≤ z ∧ z ≤ (s : ℤ)) →
      ((paddedBoundaryTM M).step cp).workTapes i z = none) :
    ∃ u' : FencedCfg (k + 1) State input s,
      fcParent? M u = some u' ∧
      ((paddedBoundaryTM M).step cp).state = some u'.q ∧
      u'.inPos = ((paddedBoundaryTM M).step cp).inputPos ∧
      fcTape u' = ((paddedBoundaryTM M).step cp).workTapes ∧
      fcHeads u' = ((paddedBoundaryTM M).step cp).workTapePos := by
  let P := paddedBoundaryTM M
  have hok : lmtInpOk u.q (inputAt input u.inPos.val) = true :=
    lmtInpOk_of_paddedBdInv hne hinv hnot_halt
  have hsym : cp.inputSymbol = inputAt input u.inPos.val := by
    rw [Cfg.inputSymbol_eq_inputAt, hip]
  have hw : cp.workTapeSymbols = fun i => u.tape i (u.head i) := funext fun i => by
    rw [← fcTape_at_head, htp, hhd]
    rfl
  have hcp_step : P.step cp =
      (paddedBoundaryTr M u.q (inputAt input u.inPos.val)
        (fun i => u.tape i (u.head i))).apply cp := by
    rw [step_of_state hst, show P.tr _ _ _ = paddedBoundaryTr M _ _ _ from tr_ofTr _ _ _ _ _,
      hsym, hw]
  set act := paddedBoundaryTr M u.q (inputAt input u.inPos.val) (fun i => u.tape i (u.head i))
  have hwp_eq : ∀ i, fcToInt s (u.head i) + ((act.workTapes i).2 : ℤ) =
      (P.step cp).workTapePos i := fun i => by
    have hi := congrFun hhd i
    dsimp only [fcHeads] at hi
    rw [hi, hcp_step, Action.apply_workTapePos]
  have hin : ∀ i : Fin (k + 1),
      -(s : ℤ) ≤ fcToInt s (u.head i) + ((act.workTapes i).2 : ℤ) ∧
      fcToInt s (u.head i) + ((act.workTapes i).2 : ℤ) ≤ (s : ℤ) := fun i => by
    rw [hwp_eq i]
    exact hwp_next i
  let u' : FencedCfg (k + 1) State input s :=
    { q := paddedBoundaryNext M u.q (inputAt input u.inPos.val) (fun i => u.tape i (u.head i))
      inPos := moveInputPos u.inPos act.inputTape
      tape := fun i x => if x = u.head i then (act.workTapes i).1.getD (u.tape i (u.head i))
        else u.tape i x
      head := fun i => fcOfInt s (fcToInt s (u.head i) + ((act.workTapes i).2 : ℤ))
        (hin i).1 (hin i).2 }
  refine ⟨u', by rw [fcParent?_eq_some_iff]; exact ⟨hok, hin, rfl⟩,
    by rw [hcp_step, Action.apply_state, paddedBoundaryTr_state_eq_some],
    by rw [hcp_step, Action.apply_inputPos]; dsimp only [u']; rw [hip], ?_,
    funext fun i => by dsimp only [fcHeads, u']; rw [fcToInt_ofInt, hwp_eq]⟩
  rw [hcp_step]
  funext i z
  rw [Action.apply_workTapes_eq_ite]
  unfold fcTape
  by_cases hz_in : -(s : ℤ) ≤ z ∧ z ≤ (s : ℤ)
  · rw [dite_eq_left hz_in]
    have hhd_i : fcToInt s (u.head i) = cp.workTapePos i := congrFun hhd i
    by_cases hz : z = cp.workTapePos i
    · subst hz
      have hx_eq : fcOfInt s (cp.workTapePos i) hz_in.1 hz_in.2 = u.head i := by
        apply Fin.ext
        unfold fcOfInt
        dsimp only [fcToInt] at hhd_i ⊢
        omega
      simp only [u', hx_eq, ↓reduceIte, ← fcTape_at_head, htp, hhd]
    · have hx_ne : fcOfInt s z hz_in.1 hz_in.2 ≠ u.head i := fun heq => by
        have := congrArg (fcToInt s) heq
        rw [fcToInt_ofInt, hhd_i] at this
        exact hz this
      simp only [u', hx_ne, hz, ↓reduceIte]
      have htp_i := congrFun (congrFun htp i) z
      unfold fcTape at htp_i
      rw [dite_eq_left hz_in] at htp_i
      exact htp_i
  · rw [dite_eq_right hz_in]
    have hbl := hbl_next i z hz_in
    rw [hcp_step, Action.apply_workTapes_eq_ite] at hbl
    exact hbl.symm

private theorem lmtBase_sim_M {k : ℕ} {State : Type}
    (M : MultiTapeTM (k + 1) Bool State) {input : List Bool} {b : Bool} {t s : ℕ}
    (hne : 1 ≤ input.length) (hM : M.ComputesInTimeAndSpace input [b] t s) :
    ∃ (D : ℕ) (uH : FencedCfg (k + 1) State input s) (bd : Fin 3),
      fcIterParent M D (fcInit hne s) = some uH ∧ uH.q = .halt b bd := by
  classical
  let P := paddedBoundaryTM M
  obtain ⟨hlive, hvis, hhalt⟩ := paddedBoundaryTM_sim_M M hne hM
  have hwp_bd : ∀ T (i : Fin (k + 1)),
      -(s : ℤ) ≤ (P.runFrom (P.initCfg input) T).workTapePos i ∧
      (P.runFrom (P.initCfg input) T).workTapePos i ≤ (s : ℤ) := fun T i => by
    obtain ⟨j, hj, hpos⟩ := hvis T i
    rw [hpos]
    exact head_bounds_of_runsInSpace M hM.2.2 i j hj
  have hblank : ∀ T (i : Fin (k + 1)) (z : ℤ), ¬ (-(s : ℤ) ≤ z ∧ z ≤ (s : ℤ)) →
      (P.runFrom (P.initCfg input) T).workTapes i z = none := fun T => by
    induction T with
    | zero => intro _ _ _; rfl
    | succ T ih =>
      intro i z hout
      obtain ⟨q, hq, _⟩ := hlive T
      rw [runFrom, Function.iterate_succ_apply', ← runFrom, step_of_state hq,
        Action.apply_workTapes_eq_ite]
      rw [ite_eq_right fun heq => hout (by rw [heq]; exact hwp_bd T i)]
      exact ih i z hout
  have hex : ∃ d, ∃ ans bd, (P.runFrom (P.initCfg input) d).state = some (.halt ans bd) :=
    let ⟨bd, hbd⟩ := hhalt (2 * t + 2) le_rfl
    ⟨2 * t + 2, b, bd, hbd⟩
  let D := Nat.find hex
  obtain ⟨ans, bd, hstD⟩ := Nat.find_spec hex
  have hD_le : D ≤ 2 * t + 2 :=
    Nat.find_min' hex (let ⟨bd', hbd'⟩ := hhalt (2 * t + 2) le_rfl; ⟨b, bd', hbd'⟩)
  have hans : ans = b := by
    have hstay := paddedBoundaryTM_halt_stay M hstD (2 * t + 2 - D)
    rw [← runFrom_add, show D + (2 * t + 2 - D) = 2 * t + 2 by omega] at hstay
    obtain ⟨bd', hbd'⟩ := hhalt (2 * t + 2) le_rfl
    have heq : some (PaddedBdState.halt (State := State) ans bd) = some (.halt b bd') := by
      rw [← hstD, ← hstay]
      exact hbd'
    cases heq
    rfl
  subst hans
  have htrack : ∀ d ≤ D, ∃ u : FencedCfg (k + 1) State input s,
      fcIterParent M d (fcInit hne s) = some u ∧
      (P.runFrom (P.initCfg input) d).state = some u.q ∧
      u.inPos = (P.runFrom (P.initCfg input) d).inputPos ∧
      fcTape u = (P.runFrom (P.initCfg input) d).workTapes ∧
      fcHeads u = (P.runFrom (P.initCfg input) d).workTapePos := fun d => by
    induction d with
    | zero =>
      intro _
      exact ⟨fcInit hne s, rfl, rfl, rfl, fcTape_fcInit hne s, fcHeads_fcInit hne s⟩
    | succ d ih =>
      intro hd
      obtain ⟨u, hiter, hst, hip, htp, hhd⟩ := ih (by omega)
      have hcp_succ :
          P.runFrom (P.initCfg input) (d + 1) = P.step (P.runFrom (P.initCfg input) d) := by
        rw [runFrom, Function.iterate_succ_apply', ← runFrom]
      obtain ⟨q_d, hq_d, hinv_d⟩ := hlive d
      have hqu : q_d = u.q := Option.some.inj (hq_d.symm.trans hst)
      subst hqu
      obtain ⟨u', hpar, hst', hip', htp', hhd'⟩ := lmtBase_track_step M hne hst hip htp hhd
        (by rwa [hip])
        (fun a b' heq => Nat.find_min hex (by omega : d < D) ⟨a, b', by rw [hst, heq]⟩)
        (fun i => by rw [← hcp_succ]; exact hwp_bd (d + 1) i)
        (fun i z hz => by rw [← hcp_succ]; exact hblank (d + 1) i z hz)
      exact ⟨u', by rw [fcIterParent, hiter]; exact hpar,
        hcp_succ ▸ hst', hcp_succ ▸ hip', hcp_succ ▸ htp', hcp_succ ▸ hhd'⟩
  obtain ⟨uH, hD, hst, _, _, _⟩ := htrack D le_rfl
  exact ⟨D, uH, bd, hD, Option.some.inj (hst.symm.trans hstD)⟩

/-- Single-step restriction from fence `s` down to `S ≤ s`: either `uS'` hits a non-halting
fence-boundary root in `S`, or `fcParent? M uS'` stays inside `S` and matches `u`. -/
private theorem fc_trunc_or_match_step {k : ℕ} {State : Type}
    (M : MultiTapeTM (k + 1) Bool State) {input : List Bool} {s S : ℕ} (hSs : S ≤ s)
    {u' u : FencedCfg (k + 1) State input s} {uS' : FencedCfg (k + 1) State input S}
    (hu : fcParent? M u' = some u) (hq' : uS'.q = u'.q) (hip' : uS'.inPos = u'.inPos)
    (htp' : fcTape uS' = fcTape u') (hhd' : fcHeads uS' = fcHeads u') :
    (fcParent? M uS' = none ∧ ∀ ans bd, uS'.q ≠ .halt ans bd) ∨
    (∃ uS : FencedCfg (k + 1) State input S,
      fcParent? M uS' = some uS ∧ uS.q = u.q ∧ uS.inPos = u.inPos ∧
        fcTape uS = fcTape u ∧ fcHeads uS = fcHeads u) := by
  obtain ⟨hok, hin_s, hu_eq⟩ := (fcParent?_eq_some_iff M).mp hu
  have hokS : lmtInpOk uS'.q (inputAt input uS'.inPos.val) = true := by
    rw [hq', hip']
    exact hok
  have hw_eq : (fun i => uS'.tape i (uS'.head i)) = fun i => u'.tape i (u'.head i) :=
    funext fun i => by rw [← fcTape_at_head, ← fcTape_at_head, htp', hhd']
  let act := paddedBoundaryTr M u'.q (inputAt input u'.inPos.val) (fun i => u'.tape i (u'.head i))
  have hactS : paddedBoundaryTr M uS'.q (inputAt input uS'.inPos.val)
      (fun i => uS'.tape i (uS'.head i)) = act := by rw [hq', hip', hw_eq]
  by_cases hinS : ∀ i : Fin (k + 1),
      -(S : ℤ) ≤ fcToInt S (uS'.head i) + ((act.workTapes i).2 : ℤ) ∧
      fcToInt S (uS'.head i) + ((act.workTapes i).2 : ℤ) ≤ (S : ℤ)
  · right
    have hinS' : ∀ i : Fin (k + 1),
        -(S : ℤ) ≤ fcToInt S (uS'.head i) +
          (((paddedBoundaryTr M uS'.q (inputAt input uS'.inPos.val)
            (fun j => uS'.tape j (uS'.head j))).workTapes i).2 : ℤ) ∧
        fcToInt S (uS'.head i) +
          (((paddedBoundaryTr M uS'.q (inputAt input uS'.inPos.val)
            (fun j => uS'.tape j (uS'.head j))).workTapes i).2 : ℤ) ≤ (S : ℤ) := by
      simpa only [hactS] using hinS
    let uS : FencedCfg (k + 1) State input S :=
      { q := paddedBoundaryNext M uS'.q (inputAt input uS'.inPos.val)
          (fun i => uS'.tape i (uS'.head i))
        inPos := moveInputPos uS'.inPos act.inputTape
        tape := fun i x =>
          if x = uS'.head i then (act.workTapes i).1.getD (uS'.tape i (uS'.head i))
          else uS'.tape i x
        head := fun i => fcOfInt S (fcToInt S (uS'.head i) + ((act.workTapes i).2 : ℤ))
          (hinS i).1 (hinS i).2 }
    have hparS : fcParent? M uS' = some uS := by
      rw [fcParent?_eq_some_iff]
      exact ⟨hokS, hinS', by simp only [uS, hactS]⟩
    refine ⟨uS, hparS, by rw [hu_eq]; dsimp only [uS, paddedBoundaryNext]; rw [hactS],
      by rw [hu_eq]; dsimp only [uS]; rw [hip'], ?_, ?_⟩
    · funext i z
      rw [hu_eq]
      unfold fcTape
      have hhi : fcToInt S (uS'.head i) = fcToInt s (u'.head i) := congrFun hhd' i
      by_cases hzS : -(S : ℤ) ≤ z ∧ z ≤ (S : ℤ)
      · have hzs : -(s : ℤ) ≤ z ∧ z ≤ (s : ℤ) := by omega
        rw [dite_eq_left hzS, dite_eq_left hzs]
        by_cases hzh : z = fcToInt S (uS'.head i)
        · subst hzh
          have hx1 : fcOfInt S (fcToInt S (uS'.head i)) hzS.1 hzS.2 = uS'.head i :=
            fcOfInt_toInt S (uS'.head i)
          have hx2 : fcOfInt s (fcToInt S (uS'.head i)) hzs.1 hzs.2 = u'.head i :=
            Fin.ext (by unfold fcOfInt; dsimp only [fcToInt] at hhi ⊢; omega)
          simp only [uS, hx1, hx2, ↓reduceIte, congrFun hw_eq i]
          rfl
        · have hx1 : fcOfInt S z hzS.1 hzS.2 ≠ uS'.head i := fun heq => by
            have := congrArg (fcToInt S) heq
            rw [fcToInt_ofInt] at this
            exact hzh this
          have hx2 : fcOfInt s z hzs.1 hzs.2 ≠ u'.head i := fun heq => by
            have := congrArg (fcToInt s) heq
            rw [fcToInt_ofInt, ← hhi] at this
            exact hzh this
          simp only [uS, hx1, hx2, ↓reduceIte]
          have hti := congrFun (congrFun htp' i) z
          unfold fcTape at hti
          rw [dite_eq_left hzS, dite_eq_left hzs] at hti
          exact hti
      · rw [dite_eq_right hzS]
        by_cases hzs : -(s : ℤ) ≤ z ∧ z ≤ (s : ℤ)
        · rw [dite_eq_left hzs]
          have hx2 : fcOfInt s z hzs.1 hzs.2 ≠ u'.head i := fun heq => by
            have := congrArg (fcToInt s) heq
            rw [fcToInt_ofInt, ← hhi] at this
            exact hzS (this ▸ fcToInt_bounds S (uS'.head i))
          simp only [hx2, ↓reduceIte]
          have hti := congrFun (congrFun htp' i) z
          unfold fcTape at hti
          rw [dite_eq_right hzS, dite_eq_left hzs] at hti
          exact hti
        · rw [dite_eq_right hzs]
    · funext i
      rw [hu_eq]
      dsimp only [uS, fcHeads]
      have hhi : fcToInt S (uS'.head i) = fcToInt s (u'.head i) := congrFun hhd' i
      rw [fcToInt_ofInt, fcToInt_ofInt, hhi]
  · left
    have hnoneS : fcParent? M uS' = none := by
      unfold fcParent?
      rw [dite_eq_left hokS, dite_eq_right (by simpa only [hactS] using hinS)]
    refine ⟨hnoneS, fun ans bd heq => ?_⟩
    rw [heq] at hokS
    simp [lmtInpOk] at hokS

/-- Restricting a halting trajectory in fence `s` down to any smaller fence `S ≤ s` either hits a
non-halting fence-boundary root in `S`, or tracks the entire trajectory faithfully inside `S`. -/
private theorem fc_trunc_or_match {k : ℕ} {State : Type}
    (M : MultiTapeTM (k + 1) Bool State) {input : List Bool} (hne : 1 ≤ input.length)
    {s S : ℕ} (hSs : S ≤ s) :
    ∀ m : ℕ, ∀ u : FencedCfg (k + 1) State input s,
      fcIterParent M m (fcInit hne s) = some u →
      (∃ (d : ℕ) (r : FencedCfg (k + 1) State input S),
        fcIterParent M d (fcInit hne S) = some r ∧ fcParent? M r = none ∧
          ∀ ans bd, r.q ≠ .halt ans bd) ∨
      (∃ uS : FencedCfg (k + 1) State input S,
        fcIterParent M m (fcInit hne S) = some uS ∧ uS.q = u.q ∧ uS.inPos = u.inPos ∧
          fcTape uS = fcTape u ∧ fcHeads uS = fcHeads u) := by
  intro m
  induction m with
  | zero =>
    intro u hu
    injection hu with h
    subst h
    exact Or.inr ⟨fcInit hne S, rfl, rfl, rfl, by rw [fcTape_fcInit, fcTape_fcInit],
      by rw [fcHeads_fcInit, fcHeads_fcInit]⟩
  | succ m ih =>
    intro u hu
    rw [fcIterParent] at hu
    cases hm : fcIterParent M m (fcInit hne s) with
    | none =>
      rw [hm] at hu
      cases hu
    | some u' =>
      rw [hm] at hu
      dsimp only [Option.bind] at hu
      rcases ih u' hm with hroot | ⟨uS', hS', hq', hip', htp', hhd'⟩
      · exact Or.inl hroot
      · rcases fc_trunc_or_match_step M hSs hu hq' hip' htp' hhd' with
          ⟨hnoneS, hneH⟩ | ⟨uS, hparS, hq, hip, htp, hhd⟩
        · exact Or.inl ⟨m, uS', hS', hnoneS, hneH⟩
        · exact Or.inr ⟨uS, by rw [fcIterParent, hS']; exact hparS, hq, hip, htp, hhd⟩

private theorem lmtTM_spec_nil {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (b : Bool) (s : ℕ) :
    ∃ T : ℕ, (lmtTM M b).ComputesInTimeAndSpace [] [b] T (2 * (k + 1) * (2 * s + 5)) := by
  let L := lmtTM M b
  obtain ⟨h1, h2⟩ := lmtTM_runFrom_nil M b
  change L.runFrom (L.initCfg []) 1 = _ at h1
  change L.runFrom (L.initCfg []) 2 = _ at h2
  refine ⟨2, ?_⟩
  rw [computesInTimeAndSpace_iff_exists_runPath]
  let p := MultiTapeNTM.RunPath.ofDeterministic L (L.initCfg []) 2
  refine ⟨p, rfl, by change (L.runFrom (L.initCfg []) 2).state = none; rw [h2],
    by change (L.runFrom (L.initCfg []) 2).output = [b]; rw [h2], le_rfl, ?_⟩
  have hmem : ∀ c ∈ p, ∀ j : Fin ((k + 1) + (k + 1)), c.workTapePos j ∈ ({0} : Finset ℤ) := by
    rintro _ ⟨idx, rfl⟩ j
    have hidx : p idx = L.runFrom (L.initCfg []) idx.val := rfl
    rw [hidx, Finset.mem_singleton]
    rcases idx.val with _ | _ | m
    · rfl
    · rw [h1]
    · rw [runFrom_eq_of_halt L _ (by omega : 2 ≤ m + 2) (by rw [h2]), h2]
  have hsp := MultiTapeNTM.RunPath.space_le_sum_card p hmem
  simp only [Finset.card_singleton, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hsp
  have hbound : (k + 1) + (k + 1) ≤ 2 * (k + 1) * (2 * s + 5) :=
    (two_mul (k + 1)).symm ▸ Nat.le_mul_of_pos_right _ (by omega)
  exact hsp.trans hbound

/-- Iterative-deepening loop from fence `0` up to any fence `S ≤ S₀` (where no smaller fence
reaches a halting configuration). -/
private theorem lmtTM_deepen_to_fence {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool}
    (hne : 1 ≤ input.length) {b : Bool} {D s S₀ : ℕ} {uH : FencedCfg (k + 1) State input s}
    {bdH : Fin 3} (hD : fcIterParent M D (fcInit hne s) = some uH) (huH_q : uH.q = .halt b bdH)
    (hS₀_le : S₀ ≤ s)
    (hmin : ∀ S < S₀, ¬ ∃ (d : ℕ) (cH : FencedCfg (k + 1) State input S) (bd : Fin 3),
      fcIterParent M d (fcInit hne S) = some cH ∧ cH.q = .halt b bd) :
    let p1 : Fin (input.length + 2) := ⟨1, by omega⟩
    let h0 : Fin (k + 1) → ℤ := fun _ => 0
    ∀ S ≤ S₀,
      ReachesWithin M emptyAns (s + 2)
        (lmtCfg M (some (.scanEnter (.invRetTrue (Fin.last k) none))) p1
          (fun _ _ => none) (fun _ => fenceTape 0) h0 [])
        (lmtCfg M (some (.scanEnter (.invRetTrue (Fin.last k) none))) p1
          (fun _ _ => none) (fun _ => fenceTape S) h0 []) := by
  intro p1 h0 S
  induction S with
  | zero =>
    intro _
    exact ReachesWithin.refl (inRange_lmtCfg fun _ => by dsimp only [h0]; omega)
  | succ S ih =>
    intro hle
    have hroot_S : ∃ (dS : ℕ) (rS : FencedCfg (k + 1) State input S),
        fcIterParent M dS (fcInit hne S) = some rS ∧ fcParent? M rS = none ∧
          ∀ ans bd, rS.q ≠ .halt ans bd := by
      rcases fc_trunc_or_match M hne (by omega : S ≤ s) D uH hD with
        hfound | ⟨uS, hDS, hqS, _, _, _⟩
      · exact hfound
      · exact (hmin S (by omega) ⟨D, uS, bdH, hDS, hqS.trans huH_q⟩).elim
    obtain ⟨dS, rS, hdS, hparS, hneH⟩ := hroot_S
    have htog_none : toggleIfHalt rS.q none = none := by
      cases hq : rS.q with
      | halt ans bd => exact absurd hq (hneH ans bd)
      | init | run _ _ _ | checkBd _ _ _ => rfl
    have henter := (lmt_enterTour_from_inv M emptyAns hne S (fun _ _ => none) none
      (fun _ _ _ _ => rfl)).mono (by omega : S + 1 ≤ s + 2)
    have hround := (lmt_euler_round M emptyAns hne hdS hparS).mono (by omega : S + 1 ≤ s + 2)
    rw [htog_none] at hround
    have hround' : ReachesWithin M emptyAns (s + 2)
        (lmtCfg M (some (.atChild .init (initZeroIdx M) none)) p1
          (fun _ _ => none) (fun _ => fenceTape S) h0 [])
        (lmtCfg M (some (.atCInit none)) p1 (fun _ _ => none) (fun _ => fenceTape S) h0 []) := by
      unfold fcLift at hround
      rw [fcTape_fcInit, fcHeads_fcInit] at hround
      exact hround
    have hext :=
      (lmt_extFence_run M emptyAns S p1 (fun _ _ => none)).mono (by omega : S + 2 ≤ s + 2)
    exact (((ih (by omega)).trans henter).trans hround').trans hext

/-- Final three-step exit `atCInit (some b) → tourDone b → haltFinal b → none [b]` on non-empty
input. -/
private theorem lmt_finish_tour {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool}
    (hne : 1 ≤ input.length) (S₀ s : ℕ) (b : Bool) :
    let p1 : Fin (input.length + 2) := ⟨1, by omega⟩
    let h0 : Fin (k + 1) → ℤ := fun _ => 0
    ReachesWithin M emptyAns (s + 2)
      (lmtCfg M (some (.atCInit (some b))) p1 (fun _ _ => none) (fun _ => fenceTape S₀) h0 [])
      (lmtCfg M none p1 (fun _ _ => none) (fun _ => fenceTape S₀) h0 [b]) := by
  let p1 : Fin (input.length + 2) := ⟨1, by omega⟩
  let h0 : Fin (k + 1) → ℤ := fun _ => 0
  have hir0 : ∀ (st : Option (LmtState (k + 1) State M)) (out : List Bool),
      InRange (s + 2) (lmtCfg M st p1 (fun _ _ => none) (fun _ => fenceTape S₀) h0 out) :=
    fun _ _ => inRange_lmtCfg fun _ => by
      dsimp only [h0]
      omega
  have hfin1 : ReachesWithin M emptyAns (s + 2)
      (lmtCfg M (some (.atCInit (some b))) p1 (fun _ _ => none) (fun _ => fenceTape S₀) h0 [])
      (lmtCfg M (some (.tourDone b)) p1 (fun _ _ => none) (fun _ => fenceTape S₀) h0 []) :=
    lmt_reaches_noop M emptyAns (hir0 _ _) rfl
  have hfin2 : ReachesWithin M emptyAns (s + 2)
      (lmtCfg M (some (.tourDone b)) p1 (fun _ _ => none) (fun _ => fenceTape S₀) h0 [])
      (lmtCfg M (some (.haltFinal b)) p1 (fun _ _ => none) (fun _ => fenceTape S₀) h0 []) :=
    lmt_reaches_noop M emptyAns (hir0 _ _) (by
      have hin : (lmtCfg M (some (.tourDone b)) p1 (fun _ _ => none)
          (fun _ => fenceTape S₀) h0 []).inputSymbol = some (input[0]'(by omega)) :=
        inputSymbolInner (cfg := lmtCfg M (some (.tourDone b)) p1 (fun _ _ => none)
          (fun _ => fenceTape S₀) h0 []) 0 rfl (by omega)
      dsimp only [lmtTr]
      rw [hin])
  have hfin3 : ReachesWithin M emptyAns (s + 2)
      (lmtCfg M (some (.haltFinal b)) p1 (fun _ _ => none) (fun _ => fenceTape S₀) h0 [])
      (lmtCfg M none p1 (fun _ _ => none) (fun _ => fenceTape S₀) h0 [b]) := by
    refine ReachesWithin.step ?_ (hir0 _ _) (hir0 _ _)
    rw [step_of_state (q := .haltFinal b) rfl,
      show (lmtTM M emptyAns).tr _ _ _ = lmtTr M emptyAns _ _ _ from tr_ofTr _ _ _ _ _]
    dsimp only [lmtTr]
    apply Cfg.ext
    · rfl
    · simp [Action.apply_inputPos, lmtCfg]
    · funext j z
      rw [Action.apply_workTapes_eq_ite]
      simp only [Option.getD_none, ite_self]
      rfl
    · funext j
      simp only [Action.apply_workTapePos, SignType.coe_zero, add_zero]
      rfl
    · simp [Action.apply_output, lmtCfg]
  exact (hfin1.trans hfin2).trans hfin3

/-- **Lange–McKenzie–Tapp (2000) simulation specification**: on any `input` where `M` computes `[b]`
in time `t` and space `s`, `lmtTM M emptyAns` halts with output `[b]` while visiting at most
`2 * (k + 1) * (2 * s + 5)` total work-tape cells! -/
private theorem lmtTM_spec {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool} {b : Bool} {t s : ℕ}
    (hM : M.ComputesInTimeAndSpace input [b] t s) (hempty : input = [] → emptyAns = b) :
    ∃ T : ℕ, (lmtTM M emptyAns).ComputesInTimeAndSpace input [b] T (2 * (k + 1) * (2 * s + 5)) := by
  classical
  let L := lmtTM M emptyAns
  rcases Nat.eq_zero_or_pos input.length with hlen0 | hne
  · obtain rfl : input = [] := List.eq_nil_of_length_eq_zero hlen0
    obtain rfl : b = emptyAns := (hempty rfl).symm
    exact lmtTM_spec_nil M b s
  · obtain ⟨D, uH, bdH, hD, huH_q⟩ := lmtBase_sim_M M hne hM
    have hexS : ∃ S : ℕ, ∃ (d : ℕ) (cH : FencedCfg (k + 1) State input S) (bd : Fin 3),
        fcIterParent M d (fcInit hne S) = some cH ∧ cH.q = .halt b bd :=
      ⟨s, D, uH, bdH, hD, huH_q⟩
    set S₀ := Nat.find hexS with hS₀_def
    have hS₀_le : S₀ ≤ s := Nat.find_min' hexS ⟨D, uH, bdH, hD, huH_q⟩
    obtain ⟨d₀, cH₀, bd₀, hd₀, hcH₀_q⟩ := Nat.find_spec hexS
    have hroot₀ : fcParent? M cH₀ = none := by
      unfold fcParent?
      have hnot : lmtInpOk cH₀.q (inputAt input cH₀.inPos.val) ≠ true := by
        rw [hcH₀_q]
        simp [lmtInpOk]
      rw [dite_eq_right hnot]
    let p1 : Fin (input.length + 2) := ⟨1, by omega⟩
    let h0 : Fin (k + 1) → ℤ := fun _ => 0
    have hboot := (lmt_boot_run M emptyAns hne).mono (by omega : 1 ≤ s + 2)
    have hdeep := lmtTM_deepen_to_fence M emptyAns hne hD huH_q hS₀_le
      (fun S hS => Nat.find_min hexS hS) S₀ le_rfl
    have hfinal_enter := (lmt_enterTour_from_inv M emptyAns hne S₀ (fun _ _ => none) none
      (fun _ _ _ _ => rfl)).mono (by omega : S₀ + 1 ≤ s + 2)
    have hfinal_round := (lmt_euler_round M emptyAns hne hd₀ hroot₀).mono
      (by omega : S₀ + 1 ≤ s + 2)
    have htog_b : toggleIfHalt cH₀.q none = some b := by
      rw [hcH₀_q]
      rfl
    rw [htog_b] at hfinal_round
    have hfinal_round' : ReachesWithin M emptyAns (s + 2)
        (lmtCfg M (some (.atChild .init (initZeroIdx M) none)) p1
          (fun _ _ => none) (fun _ => fenceTape S₀) h0 [])
        (lmtCfg M (some (.atCInit (some b))) p1
          (fun _ _ => none) (fun _ => fenceTape S₀) h0 []) := by
      rw [← hS₀_def] at hfinal_round
      unfold fcLift at hfinal_round
      rw [fcTape_fcInit, fcHeads_fcInit] at hfinal_round
      exact hfinal_round
    have hfin := lmt_finish_tour M emptyAns hne S₀ s b
    obtain ⟨T, hT_end, hT_range⟩ :=
      (((hboot.trans hdeep).trans hfinal_enter).trans hfinal_round').trans hfin
    refine ⟨T, ?_⟩
    rw [computesInTimeAndSpace_iff_exists_runPath]
    let p := MultiTapeNTM.RunPath.ofDeterministic L (L.initCfg input) T
    have hst_none : p.last.state = none := by
      change (L.runFrom (L.initCfg input) T).state = none
      rw [hT_end]
      rfl
    have hout_b : p.last.output = [b] := by
      change (L.runFrom (L.initCfg input) T).output = [b]
      rw [hT_end]
      rfl
    refine ⟨p, rfl, hst_none, hout_b, le_rfl, ?_⟩
    have hmem : ∀ c ∈ p, ∀ j : Fin ((k + 1) + (k + 1)),
        c.workTapePos j ∈ Finset.Icc (-((s + 2 : ℕ) : ℤ)) ((s + 2 : ℕ) : ℤ) := by
      rintro _ ⟨idx, rfl⟩ j
      have hidx : p idx = L.runFrom (L.initCfg input) idx.val := rfl
      rw [hidx, Finset.mem_Icc]
      exact hT_range idx.val (Nat.lt_succ_iff.mp idx.isLt) j
    have hsp := MultiTapeNTM.RunPath.space_le_sum_card p hmem
    simp only [Int.card_Icc, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hsp
    have hcard : (((s + 2 : ℕ) : ℤ) + 1 - -((s + 2 : ℕ) : ℤ)).toNat = 2 * s + 5 := by omega
    rw [hcard] at hsp
    have hmul : ((k + 1) + (k + 1)) * (2 * s + 5) = 2 * (k + 1) * (2 * s + 5) := by ring
    omega

end BaseNormalForm

end Cslib.Complexity.LangeMcKenzieTapp

/-! ### 7. Headline theorems: `RevSPACE = DSPACE`, `RevL = L`, `RevPSPACE = PSPACE` -/

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Complexity.LangeMcKenzieTapp

/-- **Reversible deterministic space (`RevSPACE`)** [LangeMcKenzieTapp2000]: languages decided by a
halting `IsReversible` `MultiTapeTM` within visited work-tape space `O(s n)`, for some time bound
depending only on the input length `n`. -/
@[expose] def RevSPACE {α : Type*} (enc : α ↪ List Bool) (s : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ c₁ c₂ : ℕ, ∃ t : ℕ → ℕ,
    RevDecidableInTimeAndSpace A enc (fun a => t (enc a).length)
      fun a => c₁ * s (enc a).length + c₂}

/-- **Reversible deterministic logarithmic space (`RevL`)**: `RevSPACE enc Nat.log2`
[LangeMcKenzieTapp2000]. -/
@[expose] def RevL {α : Type*} (enc : α ↪ List Bool) : Set (Set α) :=
  RevSPACE enc Nat.log2

/-- **Reversible deterministic polynomial space (`RevPSPACE`)**: the union of
`RevSPACE enc (· ^ k)` over `k : ℕ` [LangeMcKenzieTapp2000]. -/
@[expose] def RevPSPACE {α : Type*} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ k, A ∈ RevSPACE enc (· ^ k)}

private theorem RevSPACE_subset_DSPACE {α : Type*} {enc : α ↪ List Bool} {s : ℕ → ℕ} :
    RevSPACE enc s ⊆ DSPACE enc s :=
  fun _ ⟨c₁, c₂, t, h⟩ => ⟨c₁, c₂, t, h.decidableInTimeAndSpace⟩

private theorem DSPACE_subset_RevSPACE {α : Type*} {enc : α ↪ List Bool} {s : ℕ → ℕ} :
    DSPACE enc s ⊆ RevSPACE enc s := by
  classical
  rintro A ⟨c₁, c₂, t, k, State, hfin, tm, htm⟩
  have : Fintype State := Fintype.ofFinite State
  let tm' := padOneTape tm
  let emptyAns : Bool :=
    if h : ∃ a : α, enc a = [] then indicator A (Classical.choose h) else false
  let L := lmtTM tm' emptyAns
  have hL_rev : L.IsReversible := lmtTM_isReversible tm' emptyAns
  have hL_each : ∀ a : α, ∃ T : ℕ, L.ComputesInTimeAndSpace (enc a) [indicator A a] T
      (2 * (k + 1) * (2 * (c₁ * s (enc a).length + c₂ + 1) + 5)) := by
    intro a
    have ha := padOneTape_spec tm (htm a)
    have hempty : enc a = [] → emptyAns = indicator A a := by
      intro hnil
      have hex : ∃ a' : α, enc a' = [] := ⟨a, hnil⟩
      simp only [emptyAns, hex, ↓reduceDIte]
      have heq : Classical.choose hex = a :=
        enc.injective ((Classical.choose_spec hex).trans hnil.symm)
      rw [heq]
    exact lmtTM_spec tm' emptyAns ha hempty
  let timeOfLen (n : ℕ) : ℕ :=
    Finset.univ.sup fun v : Fin n → Bool =>
      if h : ∃ a : α, enc a = List.ofFn v then
        Classical.choose (hL_each (Classical.choose h))
      else 0
  refine ⟨4 * (k + 1) * c₁, 4 * (k + 1) * c₂ + 14 * (k + 1), timeOfLen,
    (k + 1) + (k + 1), LmtState (k + 1) State tm', inferInstance, L, hL_rev, fun a => ?_⟩
  simp only [encBool_apply]
  set n := (enc a).length with hn_def
  let v : Fin n → Bool := fun i => (enc a)[i.val]
  have hv : List.ofFn v = enc a := by
    apply List.ext_getElem (by simp [n])
    intro i hi₁ hi₂; simp [v]
  have hex : ∃ a' : α, enc a' = List.ofFn v := ⟨a, hv.symm⟩
  have ha_eq : Classical.choose hex = a := enc.injective ((Classical.choose_spec hex).trans hv)
  have hspec := Classical.choose_spec (hL_each (Classical.choose hex))
  rw [ha_eq] at hspec
  have hT_le : Classical.choose (hL_each (Classical.choose hex)) ≤ timeOfLen n := by
    have hsup := Finset.le_sup (f := fun v : Fin n → Bool =>
      if h : ∃ a : α, enc a = List.ofFn v then Classical.choose (hL_each (Classical.choose h))
      else 0) (Finset.mem_univ v)
    simpa only [hex, ↓reduceDIte] using hsup
  rw [ha_eq] at hT_le
  have hsp_le : 2 * (k + 1) * (2 * (c₁ * s n + c₂ + 1) + 5) ≤
      4 * (k + 1) * c₁ * s n + (4 * (k + 1) * c₂ + 14 * (k + 1)) := by
    have heq : 2 * (k + 1) * (2 * (c₁ * s n + c₂ + 1) + 5) =
        4 * (k + 1) * c₁ * s n + (4 * (k + 1) * c₂ + 14 * (k + 1)) := by ring
    exact heq.le
  exact ⟨hspec.1, hspec.2.1.mono hT_le, hspec.2.2.mono hsp_le⟩

/-- **Lange–McKenzie–Tapp (2000)**: reversible deterministic space equals deterministic space,
`RevSPACE enc s = DSPACE enc s`, for every space bound `s : ℕ → ℕ` [LangeMcKenzieTapp2000]. -/
theorem RevSPACE_eq_DSPACE {α : Type*} (enc : α ↪ List Bool) (s : ℕ → ℕ) :
    RevSPACE enc s = DSPACE enc s :=
  Set.Subset.antisymm RevSPACE_subset_DSPACE DSPACE_subset_RevSPACE

/-- **Lange–McKenzie–Tapp (2000) logarithmic space**: `RevL enc = L enc` [LangeMcKenzieTapp2000]. -/
theorem RevL_eq_L {α : Type} (enc : α ↪ List Bool) : RevL enc = L enc := by
  ext A
  rw [mem_L_iff_mem_DSPACE, RevL, RevSPACE_eq_DSPACE]

/-- **Lange–McKenzie–Tapp (2000) polynomial space**: `RevPSPACE enc = PSPACE enc`
[LangeMcKenzieTapp2000]. -/
theorem RevPSPACE_eq_PSPACE {α : Type} (enc : α ↪ List Bool) : RevPSPACE enc = PSPACE enc := by
  ext A
  rw [mem_PSPACE_iff_exists_mem_DSPACE, RevPSPACE]
  simp only [Set.mem_ofPred_eq, RevSPACE_eq_DSPACE]

end Cslib.Complexity

