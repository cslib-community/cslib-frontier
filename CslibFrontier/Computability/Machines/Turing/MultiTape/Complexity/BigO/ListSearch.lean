/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Foundations.Data.BitString.List.Binary

import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OneWorkTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Time List Membership and Exponential Lexicographic Witness Search

Provides two `MultiTapeTM` `ComputableInO` primitives shared across the learning upper bounds:

* `computableInO_memList`: polymorphic linear-time membership test `decide (a ∈ L)` for any
  encoding `enc : α ↪ List Bool`, running in time `O(|encPair enc (encList enc) (a, L)|)` and
  workspace `|enc a| + 2` via a 7-state one-work-tape Turing machine.
* `lexFirstWitness`, `computableInO_findFirstWitness`, and `computableInO_lexFirstWitness`:
  computes the lexicographically first `q`-bit witness accepted by a verifier `V` in time
  `O((2 ^ q + 1) * (|encC c| + (q + 2) ^ 2 + T))` (where the `(q + 2) ^ 2` term is the
  quadratic bit-width overhead of `ComputableInO.iterate`'s `2 ^ q`-step binary counter) and
  workspace `O(|encC c| + q + S)`.
-/

public section

namespace Cslib

open Cslib Cslib.BitString
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.OneWorkTape

/-! ### 1. Linear-time list membership via a one-work-tape Turing machine -/

private inductive MemState where
  | copy
  | copyBit
  | rewind
  | scanTag (matched : Bool)
  | scanBit (matched : Bool)
  deriving DecidableEq

private def MemState.toFin : MemState → Fin 7
  | .copy => 0
  | .copyBit => 1
  | .rewind => 2
  | .scanTag false => 3
  | .scanTag true => 4
  | .scanBit false => 5
  | .scanBit true => 6

private instance : Finite MemState :=
  Finite.of_injective MemState.toFin fun a b h => by
    rcases a with _ | _ | _ | (_ | _) | (_ | _) <;>
      rcases b with _ | _ | _ | (_ | _) | (_ | _) <;>
      simp_all [MemState.toFin]

private def memListMachine : MultiTapeMachine 1 Bool MemState Empty Id :=
  let haltWith (o : Option Bool) : Action 1 Bool MemState :=
    { inputTape := 0, workTapes := fun _ => (none, 0), output := o, state := none }
  MultiTapeMachine.ofTr .copy fun state input work =>
    match state, input, work 0 with
    | .copy, some true, _ =>
      { inputTape := 1, workTapes := fun _ => (none, 0), output := none, state := some .copyBit }
    | .copy, some false, _ =>
      { inputTape := 1, workTapes := fun _ => (none, -1), output := none, state := some .rewind }
    | .copy, none, _ => haltWith (some false)
    | .copyBit, some bit, _ =>
      { inputTape := 1, workTapes := fun _ => (some (some bit), 1), output := none,
        state := some .copy }
    | .copyBit, none, _ => haltWith (some false)
    | .rewind, _, some _ =>
      { inputTape := 0, workTapes := fun _ => (none, -1), output := none, state := some .rewind }
    | .rewind, _, none =>
      { inputTape := 0, workTapes := fun _ => (none, 1), output := none,
        state := some (.scanTag true) }
    | .scanTag _, none, _ => haltWith (some false)
    | .scanTag m, some true, _ =>
      { inputTape := 1, workTapes := fun _ => (none, 0), output := none,
        state := some (.scanBit m) }
    | .scanTag true, some false, none => haltWith (some true)
    | .scanTag _, some false, _ =>
      { inputTape := 1, workTapes := fun _ => (none, -1), output := none, state := some .rewind }
    | .scanBit _, none, _ => haltWith (some false)
    | .scanBit true, some b, some y =>
      if b == y then
        { inputTape := 1, workTapes := fun _ => (none, 1), output := none,
          state := some (.scanTag true) }
      else
        { inputTape := 1, workTapes := fun _ => (none, 0), output := none,
          state := some (.scanTag false) }
    | .scanBit _, some _, _ =>
      { inputTape := 1, workTapes := fun _ => (none, 0), output := none,
        state := some (.scanTag false) }

private def memListTM : MultiTapeTM 1 Bool MemState := memListMachine.toTM

private def memTr (state : MemState) (input work : Option Bool) : Action 1 Bool MemState :=
  MultiTapeMachine.Action.emptyOracleEquiv
    (memListMachine.tr state input (fun _ => work) Empty.elim)

private lemma tr_memListTM (s : MemState) (x y : Option Bool) :
    memListTM.tr s x (fun _ => y) = memTr s x y := by
  simp [memListTM, memTr, memListMachine, MultiTapeMachine.toTM, MultiTapeMachine.ofTr_tr]

private lemma memTr_rewind_some (x : Option Bool) (b : Bool) :
    memTr .rewind x (some b) =
      { inputTape := 0, workTapes := fun _ => (none, -1), output := none,
        state := some .rewind } := by
  cases x <;> simp [memTr, memListMachine, MultiTapeMachine.ofTr_tr]

private lemma memTr_rewind_none (x : Option Bool) :
    memTr .rewind x none =
      { inputTape := 0, workTapes := fun _ => (none, 1), output := none,
        state := some (.scanTag true) } := by
  cases x <;> simp [memTr, memListMachine, MultiTapeMachine.ofTr_tr]

private lemma seg_mem_copy {u v : List Bool} {i : ℕ} (hi : i ≤ u.length) :
    Seg memListTM (cells u.length)
      (cfgAt (frame u ++ v) (some .copy) (2 * i + 1) (tapeOfList (u.take i)) i [])
      (cfgAt (frame u ++ v) (some .copy) (2 * u.length + 1) (tapeOfList u) u.length [])
      (2 * (u.length - i)) := by
  obtain ⟨d, hd⟩ : ∃ d, u.length - i = d := ⟨_, rfl⟩
  have hn := length_frame_append u v
  induction d generalizing i with
  | zero =>
    obtain rfl : i = u.length := by omega
    rw [List.take_length]
    exact (Seg.refl (cfgAt_mem_cells (by omega) le_rfl)).mono (Nat.zero_le _)
  | succ d ih =>
    have hi' : i < u.length := by omega
    obtain ⟨h₁, h₂⟩ := getElem?_frame_append u v hi'
    have s₁ : memListTM.step
        (cfgAt (frame u ++ v) (some .copy) (2 * i + 1) (tapeOfList (u.take i)) i []) =
        cfgAt (frame u ++ v) (some .copyBit) (2 * i + 2) (tapeOfList (u.take i)) i [] := by
      rw [step_cfgAt tr_memListTM]
      have hp : min (2 * i + 1) ((frame u ++ v).length + 1) = 2 * i + 1 := by omega
      have hx : inputAt (frame u ++ v) (2 * i + 1) = some true := by simpa [inputAt] using h₁
      simp only [hp, hx, memTr, memListMachine, MultiTapeMachine.ofTr_tr,
        MultiTapeMachine.Action.emptyOracleEquiv_step,
        moveInputPosNat_one (by omega : 2 * i + 1 ≤ (frame u ++ v).length),
        SignType.coe_zero, add_zero, List.append_nil, Option.toList_none]
    have s₂ : memListTM.step
        (cfgAt (frame u ++ v) (some .copyBit) (2 * i + 2) (tapeOfList (u.take i)) i []) =
        cfgAt (frame u ++ v) (some .copy) (2 * (i + 1) + 1) (tapeOfList (u.take (i + 1)))
          ((i + 1 : ℕ) : ℤ) [] := by
      rw [step_cfgAt tr_memListTM]
      have hp : min (2 * i + 2) ((frame u ++ v).length + 1) = 2 * i + 2 := by omega
      have hx : inputAt (frame u ++ v) (2 * i + 2) = some u[i] := by simpa [inputAt] using h₂
      have ht : Function.update (tapeOfList (u.take i)) (i : ℤ) (some u[i]) =
          tapeOfList (u.take (i + 1)) := by
        rw [List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some,
          tapeOfList_append_single, List.length_take, min_eq_left hi'.le]
      simp only [hp, hx, memTr, memListMachine, MultiTapeMachine.ofTr_tr,
        MultiTapeMachine.Action.emptyOracleEquiv_step,
        moveInputPosNat_one (by omega : 2 * i + 2 ≤ (frame u ++ v).length),
        SignType.coe_one, List.append_nil, Option.toList_none, ht]
      exact cfgAt_congr (by omega) (by push_cast; rfl)
    refine ((Seg.single (cfgAt_mem_cells (by omega) (by omega)) s₁
      (cfgAt_mem_cells (by omega) (by omega))).trans
      ((Seg.single (cfgAt_mem_cells (by omega) (by omega)) s₂
        (cfgAt_mem_cells (by omega) (by omega))).trans
        (ih (i := i + 1) (by omega) (by omega)))).mono (by omega)

private lemma step_mem_endFrame {u v : List Bool} :
    memListTM.step (cfgAt (frame u ++ v) (some .copy) (2 * u.length + 1) (tapeOfList u)
      u.length []) =
      cfgAt (frame u ++ v) (some .rewind) (2 * u.length + 2) (tapeOfList u)
        ((u.length : ℤ) - 1) [] := by
  have hn := length_frame_append u v
  rw [step_cfgAt tr_memListTM]
  have hp : min (2 * u.length + 1) ((frame u ++ v).length + 1) = 2 * u.length + 1 := by omega
  have hx : inputAt (frame u ++ v) (2 * u.length + 1) = some false := by
    simpa [inputAt] using getElem?_frame_append_length u v
  simp only [hp, hx, memTr, memListMachine, MultiTapeMachine.ofTr_tr,
    MultiTapeMachine.Action.emptyOracleEquiv_step,
    moveInputPosNat_one (by omega : 2 * u.length + 1 ≤ (frame u ++ v).length),
    SignType.coe_neg_one, List.append_nil, Option.toList_none]
  exact cfgAt_congr (by omega) (by omega)

private lemma seg_mem_rewind {w u : List Bool} {p i : ℕ} (hp : p ≤ w.length + 1)
    (hi : i ≤ u.length) :
    Seg memListTM (cells u.length)
      (cfgAt w (some .rewind) p (tapeOfList u) ((i : ℤ) - 1) [])
      (cfgAt w (some (.scanTag true)) p (tapeOfList u) 0 [])
      (i + 1) := by
  have hmin : min p (w.length + 1) = p := Nat.min_eq_left hp
  induction i with
  | zero =>
    refine Seg.single (cfgAt_mem_cells (by omega) (by omega)) ?_
      (cfgAt_mem_cells (by omega) (by omega))
    rw [step_cfgAt tr_memListTM, hmin, (by simp : ((0 : ℕ) : ℤ) - 1 = Int.negSucc 0),
      tapeOfList_negSucc, memTr_rewind_none, moveInputPosNat_zero hp]
    simp only [SignType.coe_one, List.append_nil, Option.toList_none]
    exact cfgAt_congr rfl (by omega)
  | succ i ih =>
    have hi' : i < u.length := by omega
    have hs : memListTM.step (cfgAt w (some .rewind) p (tapeOfList u) (((i + 1 : ℕ) : ℤ) - 1) []) =
        cfgAt w (some .rewind) p (tapeOfList u) ((i : ℤ) - 1) [] := by
      rw [step_cfgAt tr_memListTM, hmin, (by omega : ((i + 1 : ℕ) : ℤ) - 1 = ((i : ℕ) : ℤ)),
        tapeOfList_ofNat, List.getElem?_eq_getElem hi', memTr_rewind_some, moveInputPosNat_zero hp]
      simp only [SignType.coe_neg_one, List.append_nil, Option.toList_none]
      exact cfgAt_congr rfl (by omega)
    exact ((Seg.single (cfgAt_mem_cells (by omega) (by omega)) hs
      (cfgAt_mem_cells (by omega) (by omega))).trans (ih (by omega))).mono (by omega)

private lemma inputAt_append_add {a b : List Bool} {i : ℕ} (hi : i < b.length) :
    inputAt (a ++ b) (a.length + i + 1) = some b[i] := by
  simp only [inputAt, show a.length + i + 1 ≠ 0 by omega, ↓reduceIte,
    show a.length + i + 1 - 1 = a.length + i by omega, List.getElem?_append_right (by omega :
      a.length ≤ a.length + i), Nat.add_sub_cancel_left, List.getElem?_eq_getElem hi]

private lemma inputAt_length_add_one (w : List Bool) :
    inputAt w (w.length + 1) = none := by
  simp [inputAt]

/-- Scanning one framed element `frame e` starting at `p = pref.length + 1` in `w = pref ++
frame e ++ rest`. Either halts outputting `[true]` if `e = u`, or advances to `scanTag true` at
`p + (frame e).length` with work head `0` in at most `3 * e.length + 2` steps. -/
private lemma seg_mem_scanWord {pref rest u e : List Bool} :
    let w := pref ++ frame e ++ rest
    (e = u → ∃ cEnd, cEnd.state = none ∧ cEnd.output = [true] ∧
      Seg memListTM (cells u.length)
        (cfgAt w (some (.scanTag true)) (pref.length + 1) (tapeOfList u) 0 []) cEnd
        (2 * e.length + 1)) ∧
    (e ≠ u →
      Seg memListTM (cells u.length)
        (cfgAt w (some (.scanTag true)) (pref.length + 1) (tapeOfList u) 0 [])
        (cfgAt w (some (.scanTag true)) (pref.length + (frame e).length + 1) (tapeOfList u) 0 [])
        (3 * e.length + 2)) := by
  set w := pref ++ frame e ++ rest
  have hw_len : w.length = pref.length + (2 * e.length + 1) + rest.length := by
    simp only [w, List.length_append, length_frame]
  -- Walk through the `i` bits of `e`: track `matched` (`decide (e.take i = u.take i)`) and
  -- work-head `h` (`≤ min i u.length`, equal to `i` when `matched = true`).
  have hwalk : ∀ i ≤ e.length, ∃ (m : Bool) (h : ℕ),
      h ≤ u.length ∧ h ≤ i ∧
      (m = true ↔ i ≤ u.length ∧ e.take i = u.take i) ∧
      (m = true → h = i) ∧
      Seg memListTM (cells u.length)
        (cfgAt w (some (.scanTag true)) (pref.length + 1) (tapeOfList u) 0 [])
        (cfgAt w (some (.scanTag m)) (pref.length + 2 * i + 1) (tapeOfList u) h [])
        (2 * i) := by
    intro i hi
    induction i with
    | zero =>
      exact ⟨true, 0, Nat.zero_le _, le_rfl, by simp, fun _ => rfl,
        Seg.refl (cfgAt_mem_cells (by omega) (by omega))⟩
    | succ i ih =>
      obtain ⟨m, h, hhu, hhi, hm_iff, hmh, hseg⟩ := ih (by omega)
      have hi' : i < e.length := by omega
      have hpos1 : pref.length + 2 * i + 1 ≤ w.length := by omega
      have hpos2 : pref.length + 2 * i + 2 ≤ w.length := by omega
      have hin1 : inputAt w (pref.length + 2 * i + 1) = some true := by
        have h1 : (frame e ++ rest)[2 * i]? = some true := (getElem?_frame_append e rest hi').1
        have hlt1 : 2 * i < (frame e ++ rest).length := by
          simp only [List.length_append, length_frame]; omega
        rw [List.getElem?_eq_getElem hlt1, Option.some.injEq] at h1
        have h2 : w = pref ++ (frame e ++ rest) := List.append_assoc pref (frame e) rest
        rw [h2, inputAt_append_add hlt1, h1]
      have hin2 : inputAt w (pref.length + 2 * i + 2) = some e[i] := by
        have h1 : (frame e ++ rest)[2 * i + 1]? = some e[i] := (getElem?_frame_append e rest hi').2
        have hlt2 : 2 * i + 1 < (frame e ++ rest).length := by
          simp only [List.length_append, length_frame]; omega
        rw [List.getElem?_eq_getElem hlt2, Option.some.injEq] at h1
        have h2 : w = pref ++ (frame e ++ rest) := List.append_assoc pref (frame e) rest
        rw [h2, show pref.length + 2 * i + 2 = pref.length + (2 * i + 1) + 1 by omega,
          inputAt_append_add hlt2, h1]
      have s₁ : memListTM.step
          (cfgAt w (some (.scanTag m)) (pref.length + 2 * i + 1) (tapeOfList u) h []) =
          cfgAt w (some (.scanBit m)) (pref.length + 2 * i + 2) (tapeOfList u) h [] := by
        rw [step_cfgAt tr_memListTM, min_eq_left (by omega), hin1]
        cases m <;>
          simp only [memTr, memListMachine, MultiTapeMachine.ofTr_tr,
            MultiTapeMachine.Action.emptyOracleEquiv_step,
            moveInputPosNat_one hpos1, SignType.coe_zero, add_zero, List.append_nil,
            Option.toList_none]
      by_cases hnext : m = true ∧ ∃ hiu : i < u.length, e[i] = u[i]
      · obtain ⟨rfl, hiu, hbit⟩ := hnext
        have hheq : h = i := hmh rfl
        subst h
        have s₂ : memListTM.step
            (cfgAt w (some (.scanBit true)) (pref.length + 2 * i + 2) (tapeOfList u) i []) =
            cfgAt w (some (.scanTag true)) (pref.length + 2 * (i + 1) + 1) (tapeOfList u)
              ((i + 1 : ℕ) : ℤ) [] := by
          rw [step_cfgAt tr_memListTM, min_eq_left (by omega), hin2, tapeOfList_ofNat,
            List.getElem?_eq_getElem hiu]
          simp only [memTr, memListMachine, MultiTapeMachine.ofTr_tr, hbit, beq_self_eq_true,
            ↓reduceIte, MultiTapeMachine.Action.emptyOracleEquiv_step,
            moveInputPosNat_one hpos2, SignType.coe_one, List.append_nil, Option.toList_none]
          exact cfgAt_congr (by omega) (by push_cast; rfl)
        have htake_eq : e.take (i + 1) = u.take (i + 1) := by
          rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem hi',
            List.getElem?_eq_getElem hiu, (hm_iff.mp rfl).2, hbit]
        refine ⟨true, i + 1, hiu, le_rfl, ⟨fun _ => ⟨hiu, htake_eq⟩, fun _ => rfl⟩,
          fun _ => rfl, ?_⟩
        exact (hseg.trans ((Seg.single (cfgAt_mem_cells (by omega) (by omega)) s₁
          (cfgAt_mem_cells (by omega) (by omega))).trans
          (Seg.single (cfgAt_mem_cells (by omega) (by omega)) s₂
            (cfgAt_mem_cells (by omega) (by omega))))).mono (by omega)
      · have s₂ : memListTM.step
            (cfgAt w (some (.scanBit m)) (pref.length + 2 * i + 2) (tapeOfList u) h []) =
            cfgAt w (some (.scanTag false)) (pref.length + 2 * (i + 1) + 1)
              (tapeOfList u) h [] := by
          rw [step_cfgAt tr_memListTM, min_eq_left (by omega), hin2, tapeOfList_ofNat]
          cases m
          · rcases hget : u[h]? with _ | y <;>
              (simp only [memTr, memListMachine, MultiTapeMachine.ofTr_tr,
                MultiTapeMachine.Action.emptyOracleEquiv_step, moveInputPosNat_one hpos2,
                SignType.coe_zero, add_zero, List.append_nil, Option.toList_none];
               exact cfgAt_congr (by omega) rfl)
          · have hheq : h = i := hmh rfl
            subst h
            rcases hget : u[i]? with _ | y
            · simp only [memTr, memListMachine, MultiTapeMachine.ofTr_tr,
                MultiTapeMachine.Action.emptyOracleEquiv_step, moveInputPosNat_one hpos2,
                SignType.coe_zero, add_zero, List.append_nil, Option.toList_none]
              exact cfgAt_congr (by omega) rfl
            · have hiu : i < u.length := (List.getElem?_eq_some_iff.mp hget).1
              have hy : u[i] = y := (List.getElem?_eq_some_iff.mp hget).2
              have hne : (e[i] == y) = false := beq_false_of_ne fun heq =>
                hnext ⟨rfl, hiu, heq.trans hy.symm⟩
              simp only [memTr, memListMachine, MultiTapeMachine.ofTr_tr, hne, Bool.false_eq_true,
                ↓reduceIte, MultiTapeMachine.Action.emptyOracleEquiv_step,
                moveInputPosNat_one hpos2, SignType.coe_zero, add_zero, List.append_nil,
                Option.toList_none]
              exact cfgAt_congr (by omega) rfl
        have hnot_eq : ¬ (i + 1 ≤ u.length ∧ e.take (i + 1) = u.take (i + 1)) := by
          rintro ⟨hiu, htake⟩
          have hprev : e.take i = u.take i := by
            have := congrArg (List.take i) htake
            simpa only [List.take_take, Nat.min_eq_left (Nat.le_succ i)] using this
          have hmtrue : m = true := hm_iff.mpr ⟨by omega, hprev⟩
          have hbit : e[i] = u[i] := by
            have := congrArg (fun l => l[i]?) htake
            simp only [List.getElem?_take_of_lt (Nat.lt_succ_self i),
              List.getElem?_eq_getElem hi', List.getElem?_eq_getElem (by omega : i < u.length),
              Option.some.injEq] at this
            exact this
          exact hnext ⟨hmtrue, by omega, hbit⟩
        refine ⟨false, h, hhu, by omega,
          ⟨fun hf => (Bool.false_ne_true hf).elim, fun h => (hnot_eq h).elim⟩,
          fun hf => (Bool.false_ne_true hf).elim, ?_⟩
        exact (hseg.trans ((Seg.single (cfgAt_mem_cells (by omega) (by omega)) s₁
          (cfgAt_mem_cells (by omega) (by omega))).trans
          (Seg.single (cfgAt_mem_cells (by omega) (by omega)) s₂
            (cfgAt_mem_cells (by omega) (by omega))))).mono (by omega)
  obtain ⟨m, h, hhu, hhe, hm_iff, hmh, hseg⟩ := hwalk e.length le_rfl
  have hin_end : inputAt w (pref.length + 2 * e.length + 1) = some false := by
    have h1 : (frame e ++ rest)[2 * e.length]? = some false := getElem?_frame_append_length e rest
    have hlt_end : 2 * e.length < (frame e ++ rest).length := by
      simp only [List.length_append, length_frame]; omega
    rw [List.getElem?_eq_getElem hlt_end, Option.some.injEq] at h1
    have h2 : w = pref ++ (frame e ++ rest) := List.append_assoc pref (frame e) rest
    rw [h2, inputAt_append_add hlt_end, h1]
  constructor
  · rintro rfl
    have hmtrue : m = true := hm_iff.mpr ⟨le_rfl, by simp⟩
    have hheq : h = e.length := hmh hmtrue
    subst hmtrue; subst hheq
    have s_end : memListTM.step
        (cfgAt w (some (.scanTag true)) (pref.length + 2 * e.length + 1)
          (tapeOfList e) e.length []) =
        cfgAt w none (pref.length + 2 * e.length + 1) (tapeOfList e) e.length [true] := by
      rw [step_cfgAt tr_memListTM, min_eq_left (by omega), hin_end, tapeOfList_ofNat,
        List.getElem?_eq_none le_rfl]
      simp only [memTr, memListMachine, MultiTapeMachine.ofTr_tr,
        MultiTapeMachine.Action.emptyOracleEquiv_step,
        moveInputPosNat_zero (by omega : pref.length + 2 * e.length + 1 ≤ w.length + 1),
        SignType.coe_zero, add_zero, Option.toList_some, List.nil_append]
    exact ⟨_, rfl, rfl, (hseg.trans (Seg.single (cfgAt_mem_cells (by omega) le_rfl) s_end
      (cfgAt_mem_cells (by omega) le_rfl))).mono (by omega)⟩
  · intro hne
    have hnot_match : ¬ (m = true ∧ tapeOfList u h = none) := by
      rintro ⟨rfl, hnone⟩
      have hheq : h = e.length := hmh rfl
      subst hheq
      rw [tapeOfList_ofNat, List.getElem?_eq_none_iff] at hnone
      have ⟨hle, htake⟩ := hm_iff.mp rfl
      have hlen_eq : e.length = u.length := by omega
      rw [List.take_length, hlen_eq, List.take_length] at htake
      exact hne htake
    have s_end : memListTM.step
        (cfgAt w (some (.scanTag m)) (pref.length + 2 * e.length + 1) (tapeOfList u) h []) =
        cfgAt w (some .rewind) (pref.length + (frame e).length + 1) (tapeOfList u)
          ((h : ℤ) - 1) [] := by
      rw [step_cfgAt tr_memListTM, min_eq_left (by omega), hin_end]
      cases m
      · rcases ht : tapeOfList u h with _ | y <;>
          (simp only [memTr, memListMachine, MultiTapeMachine.ofTr_tr,
            MultiTapeMachine.Action.emptyOracleEquiv_step,
            moveInputPosNat_one (by omega : pref.length + 2 * e.length + 1 ≤ w.length),
            SignType.coe_neg_one, List.append_nil, Option.toList_none];
           exact cfgAt_congr (by simp only [length_frame]; omega) (by omega))
      · rcases ht : tapeOfList u h with _ | y
        · exact (hnot_match ⟨rfl, ht⟩).elim
        · simp only [memTr, memListMachine, MultiTapeMachine.ofTr_tr,
            MultiTapeMachine.Action.emptyOracleEquiv_step,
            moveInputPosNat_one (by omega : pref.length + 2 * e.length + 1 ≤ w.length),
            SignType.coe_neg_one, List.append_nil, Option.toList_none]
          exact cfgAt_congr (by simp only [length_frame]; omega) (by omega)
    have hrew := seg_mem_rewind (w := w) (u := u)
      (p := pref.length + (frame e).length + 1) (i := h) (by simp only [length_frame]; omega) hhu
    exact (hseg.trans ((Seg.single (cfgAt_mem_cells (by omega) (by omega)) s_end
      (cfgAt_mem_cells (by omega) (by omega))).trans hrew)).mono (by omega)

private lemma seg_mem_scanList {pref u : List Bool} {L : List (List Bool)} :
    let w := pref ++ encList encBits L
    ∃ cEnd, cEnd.state = none ∧ cEnd.output = encBool (decide (u ∈ L)) ∧
      Seg memListTM (cells u.length)
        (cfgAt w (some (.scanTag true)) (pref.length + 1) (tapeOfList u) 0 []) cEnd
        (2 * (encList encBits L).length + 1) := by
  induction L generalizing pref with
  | nil =>
    set w := pref ++ encList encBits []
    have hw : w = pref := by simp [w, encList_nil]
    have s_end : memListTM.step
        (cfgAt w (some (.scanTag true)) (pref.length + 1) (tapeOfList u) 0 []) =
        cfgAt w none (pref.length + 1) (tapeOfList u) 0 [false] := by
      rw [step_cfgAt tr_memListTM, min_eq_left (by simp [hw]), hw, inputAt_length_add_one]
      simp only [memTr, memListMachine, MultiTapeMachine.ofTr_tr,
        MultiTapeMachine.Action.emptyOracleEquiv_step,
        moveInputPosNat_zero (le_rfl : pref.length + 1 ≤ pref.length + 1),
        SignType.coe_zero, add_zero, Option.toList_some, List.nil_append]
    exact ⟨_, rfl, by simp [cfgAt, encBool_apply],
      (Seg.single (cfgAt_mem_cells (by omega) (by omega)) s_end
        (cfgAt_mem_cells (by omega) (by omega))).mono (by simp [encList_nil])⟩
  | cons e es ih =>
    have hw_eq : pref ++ encList encBits (e :: es) = pref ++ frame e ++ encList encBits es := by
      simp only [encList_cons, encBits_apply, List.append_assoc]
    have hword := seg_mem_scanWord (pref := pref) (rest := encList encBits es) (u := u) (e := e)
    by_cases he : e = u
    · obtain ⟨cEnd, hst, hout, hseg⟩ := hword.1 he
      rw [hw_eq]
      refine ⟨cEnd, hst, ?_, hseg.mono ?_⟩
      · simp [hout, he, encBool_apply]
      · simp only [encList_cons, encBits_apply, List.length_append, length_frame]; omega
    · have hseg1 := hword.2 he
      obtain ⟨cEnd, hst, hout, hseg2⟩ := ih (pref := pref ++ frame e)
      rw [hw_eq]
      refine ⟨cEnd, hst, ?_, ?_⟩
      · have hmem : (u ∈ e :: es) ↔ u ∈ es := by
          simp only [List.mem_cons, show u ≠ e from Ne.symm he, false_or]
        simp only [hout, hmem]
      · have hpos_eq : (pref ++ frame e).length + 1 = pref.length + (frame e).length + 1 := by
          rw [List.length_append]
        rw [hpos_eq] at hseg2
        refine (hseg1.trans hseg2).mono ?_
        simp only [encList_cons, encBits_apply, List.length_append, length_frame]; omega

/-- **Polymorphic linear-time list membership (`ComputableInO`)**: deciding `a ∈ L` takes time
`O(|encPair enc (encList enc) (a, L)|)` and workspace `O(|enc a| + 1)` on a one-work-tape
`MultiTapeTM`. -/
theorem computableInO_memList {α : Type} [DecidableEq α] (enc : α ↪ List Bool) :
    ComputableInO (fun p : α × List α => decide (p.1 ∈ p.2))
      (encPair enc (encList enc)) encBool
      (fun p => (encPair enc (encList enc) p).length)
      (fun p => (enc p.1).length + 2) := by
  have henc_list (L : List α) : encList enc L = encList encBits (L.map enc) := by
    induction L with
    | nil => rfl
    | cons a as ih => simp only [encList_cons, List.map_cons, encBits_apply, ih]
  have hmem_iff (a : α) (L : List α) : decide (a ∈ L) = decide (enc a ∈ L.map enc) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, List.mem_map, enc.injective.eq_iff, exists_eq_right]
  have hts : ComputableInTimeAndSpace (fun p : α × List α => decide (p.1 ∈ p.2))
      (encPair enc (encList enc)) encBool
      (fun p => 3 * (encPair enc (encList enc) p).length + 4)
      (fun p => (enc p.1).length + 2) := by
    refine ⟨1, MemState, inferInstance, memListTM, fun ⟨a, L⟩ => ?_⟩
    have hinp_eq : encPair enc (encList enc) (a, L) =
        frame (enc a) ++ encList encBits (L.map enc) := by
      simp only [encPair_apply, henc_list]
    dsimp only
    rw [hinp_eq, hmem_iff]
    set u := enc a
    set Ls := L.map enc
    have hn := length_frame_append u (encList encBits Ls)
    have hinit : memListTM.initCfg (frame u ++ encList encBits Ls) =
        cfgAt (frame u ++ encList encBits Ls) (some .copy) (2 * 0 + 1)
          (tapeOfList (u.take 0)) ((0 : ℕ) : ℤ) [] := by
      tm_step [MultiTapeNTM.initCfg, Cfg.init, cfgAt]
    obtain ⟨cEnd, hst, hout, hscan⟩ := seg_mem_scanList (pref := frame u) (u := u) (L := Ls)
    have hrew := seg_mem_rewind (w := frame u ++ encList encBits Ls) (u := u)
      (p := 2 * u.length + 2) (i := u.length) (by omega) le_rfl
    have hplen : (frame u).length + 1 = 2 * u.length + 2 := by rw [length_frame]
    rw [hplen] at hscan
    obtain ⟨steps, hsteps, hrun, hcells⟩ :=
      (show Seg memListTM (cells u.length)
          (memListTM.initCfg (frame u ++ encList encBits Ls)) cEnd
          (3 * (frame u ++ encList encBits Ls).length + 4) by
        rw [hinit]
        exact ((seg_mem_copy (Nat.zero_le _)).trans
          ((Seg.single (cfgAt_mem_cells (by omega) le_rfl) step_mem_endFrame
            (cfgAt_mem_cells (by omega) (by omega))).trans (hrew.trans hscan))).mono (by omega))
    have hhalt : (memListTM.runFrom (memListTM.initCfg (frame u ++ encList encBits Ls))
        steps).Halted := by rw [hrun]; exact hst
    refine ⟨⟨steps, hhalt, by rw [hrun]; exact hout⟩, runsInTime_of_halted ?_,
      runsInSpace_of_halted hhalt ?_⟩
    · rw [runFrom_eq_of_halt _ _ hsteps hhalt]; exact hhalt
    · simp only [MultiTapeNTM.RunPath.space, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      refine (spaceUsedByTape_le_card _ hcells).trans_eq ?_
      simp only [cells, Int.card_Icc]; omega
  exact ComputableInO.of_bounds hts 4 (fun p => by omega) (fun p => by omega)
    (fun p => by simp only [encBool_apply, List.length_singleton]; omega)

/-! ### 2. Lexicographically first witness and `O(T * 2 ^ q)` search (`ComputableInO`) -/

/-- The lexicographically first `ℓ |z|`-bit witness `w` accepted by `V(z, ·)`, or `none` if none
exists. -/
@[expose] def lexFirstWitness (V : List Bool × List Bool → Bool) (ℓ : ℕ → ℕ)
    (z : List Bool) : Option (List Bool) :=
  if h : ∃ m < 2 ^ ℓ z.length, V (z, BitString.binaryWord (ℓ z.length) m) = true then
    some (BitString.binaryWord (ℓ z.length) (Nat.find h))
  else none

theorem lexFirstWitness_eq_none_iff {V : List Bool × List Bool → Bool} {ℓ : ℕ → ℕ}
    {z : List Bool} :
    lexFirstWitness V ℓ z = none ↔
      ∀ w : List Bool, w.length = ℓ z.length → V (z, w) = false := by
  unfold lexFirstWitness
  split_ifs with h
  · simp only [false_iff, not_forall]
    obtain ⟨m, hm, hVm⟩ := h
    exact ⟨BitString.binaryWord (ℓ z.length) m, BitString.length_binaryWord hm, by simp [hVm]⟩
  · simp only [true_iff]
    intro w hw
    by_contra hne
    have ht : V (z, w) = true := Bool.eq_true_of_not_eq_false hne
    have hlt : BitString.binaryValue w < 2 ^ ℓ z.length := hw ▸ BitString.binaryValue_lt_two_pow w
    have hbw : BitString.binaryWord (ℓ z.length) (BitString.binaryValue w) = w := by
      rw [← hw]; exact BitString.binaryWord_binaryValue w
    exact h ⟨BitString.binaryValue w, hlt, hbw.symm ▸ ht⟩

theorem lexFirstWitness_isSome_iff {V : List Bool × List Bool → Bool} {ℓ : ℕ → ℕ}
    {z : List Bool} :
    (lexFirstWitness V ℓ z).isSome ↔
      ∃ w : List Bool, w.length = ℓ z.length ∧ V (z, w) = true := by
  cases h : lexFirstWitness V ℓ z with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro w hw hV
    exact Bool.false_ne_true ((lexFirstWitness_eq_none_iff.mp h w hw).symm.trans hV)
  | some w =>
    simp only [Option.isSome_some, true_iff]
    unfold lexFirstWitness at h
    split_ifs at h with hex
    have hw : w = BitString.binaryWord (ℓ z.length) (Nat.find hex) :=
      (Option.some.inj h).symm
    have hspec := Nat.find_spec hex
    exact ⟨w, hw ▸ BitString.length_binaryWord hspec.1, hw ▸ hspec.2⟩

theorem lexFirstWitness_eq_some_iff {V : List Bool × List Bool → Bool} {ℓ : ℕ → ℕ}
    {z w : List Bool} :
    lexFirstWitness V ℓ z = some w ↔
      w.length = ℓ z.length ∧ V (z, w) = true ∧
        ∀ w' : List Bool, w'.length = ℓ z.length → V (z, w') = true →
          BitString.binaryValue w ≤ BitString.binaryValue w' := by
  constructor
  · intro h
    unfold lexFirstWitness at h
    split_ifs at h with hex
    have hw : w = BitString.binaryWord (ℓ z.length) (Nat.find hex) := (Option.some.inj h).symm
    subst hw
    have hspec := Nat.find_spec hex
    refine ⟨BitString.length_binaryWord hspec.1, hspec.2, fun w' hw' hVw' => ?_⟩
    rw [BitString.binaryValue_binaryWord]
    have hlt : BitString.binaryValue w' < 2 ^ ℓ z.length :=
      hw' ▸ BitString.binaryValue_lt_two_pow w'
    have hbw : BitString.binaryWord (ℓ z.length) (BitString.binaryValue w') = w' := by
      rw [← hw']; exact BitString.binaryWord_binaryValue w'
    exact Nat.find_min' hex ⟨hlt, hbw.symm ▸ hVw'⟩
  · rintro ⟨hw, hVw, hmin⟩
    have hex : ∃ m < 2 ^ ℓ z.length, V (z, BitString.binaryWord (ℓ z.length) m) = true := by
      refine ⟨BitString.binaryValue w, hw ▸ BitString.binaryValue_lt_two_pow w, ?_⟩
      have hbw : BitString.binaryWord (ℓ z.length) (BitString.binaryValue w) = w := by
        rw [← hw]; exact BitString.binaryWord_binaryValue w
      rwa [hbw]
    unfold lexFirstWitness
    simp only [hex, ↓reduceDIte]
    congr 1
    have hspec := Nat.find_spec hex
    have hle1 : Nat.find hex ≤ BitString.binaryValue w := by
      have hbw : BitString.binaryWord (ℓ z.length) (BitString.binaryValue w) = w := by
        rw [← hw]; exact BitString.binaryWord_binaryValue w
      exact Nat.find_min' hex ⟨hw ▸ BitString.binaryValue_lt_two_pow w, hbw.symm ▸ hVw⟩
    have hle2 : BitString.binaryValue w ≤ Nat.find hex := by
      have := hmin _ (BitString.length_binaryWord hspec.1) hspec.2
      rwa [BitString.binaryValue_binaryWord] at this
    have heq : Nat.find hex = BitString.binaryValue w := le_antisymm hle1 hle2
    rw [heq, ← hw]
    exact BitString.binaryWord_binaryValue w

/-- Least-significant-bit-first increment on fixed-width bitstrings (modulo `2 ^ w.length`). -/
private def incLsbAux : Bool → List Bool → List Bool
  | _, [] => []
  | c, b :: bs => (b ^^ c) :: incLsbAux (b && c) bs

private def incLsb (w : List Bool) : List Bool := incLsbAux true w

private theorem length_incLsb (w : List Bool) : (incLsb w).length = w.length := by
  suffices ∀ c, (incLsbAux c w).length = w.length from this true
  induction w with
  | nil => intro _; rfl
  | cons b bs ih => intro c; simp [incLsbAux, ih]

/-- Least-significant-bit-first value of a bitstring. -/
private def lsbVal : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * lsbVal bs

private theorem lsbVal_eq_binaryValue_reverse (w : List Bool) :
    lsbVal w = BitString.binaryValue w.reverse := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    rw [List.reverse_cons, BitString.binaryValue_snoc, lsbVal, ih]
    omega

private theorem lsbVal_incLsb (w : List Bool) :
    lsbVal (incLsb w) = (lsbVal w + 1) % 2 ^ w.length := by
  suffices ∀ (c : Bool) (w : List Bool),
      lsbVal (incLsbAux c w) = (lsbVal w + c.toNat) % 2 ^ w.length from this true w
  intro c w
  induction w generalizing c with
  | nil => cases c <;> simp [incLsbAux, lsbVal]
  | cons b bs ih =>
    have hlt : lsbVal bs < 2 ^ bs.length := by
      rw [lsbVal_eq_binaryValue_reverse]
      simpa only [List.length_reverse] using BitString.binaryValue_lt_two_pow bs.reverse
    simp only [incLsbAux, lsbVal, List.length_cons, pow_succ']
    rw [ih]
    cases b <;> cases c <;> simp only [Bool.xor_false, Bool.xor_true, Bool.and_false, Bool.and_true,
      Bool.toNat_false, Bool.toNat_true, Bool.not_false, Bool.not_true, zero_add, add_zero]
    · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
    · have : 1 + 2 * lsbVal bs + 1 = 2 * (lsbVal bs + 1) := by omega
      rw [this, Nat.mul_mod_mul_left]

private theorem reverse_iterate_incLsb (q k : ℕ) (hk : k < 2 ^ q) :
    (incLsb^[k] (List.replicate q false)).reverse = BitString.binaryWord q k := by
  have hlen : ∀ j, (incLsb^[j] (List.replicate q false)).length = q := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply', length_incLsb, ih]
  have hzero : ∀ m, lsbVal (List.replicate m false) = 0 := fun m => by
    induction m with
    | zero => rfl
    | succ m ihm => simp [List.replicate_succ, lsbVal, ihm]
  have hval : ∀ j < 2 ^ q, lsbVal (incLsb^[j] (List.replicate q false)) = j := by
    intro j
    induction j with
    | zero => intro _; exact hzero q
    | succ j ih =>
      intro hj
      rw [Function.iterate_succ_apply', lsbVal_incLsb, hlen j, ih (by omega), Nat.mod_eq_of_lt hj]
  apply BitString.binaryValue_injective_of_length_eq
  · rw [List.length_reverse, hlen k, BitString.length_binaryWord hk]
  · rw [BitString.binaryValue_binaryWord, ← lsbVal_eq_binaryValue_reverse, hval k hk]

private def incLsbT : Transducer Bool Bool where
  q₀ := true
  step c b := (b && c, [b ^^ c])
  final _ := []
  length_step_le _ _ := by simp
  length_final_le _ := by simp

private theorem run_incLsbT (c : Bool) (w : List Bool) : incLsbT.run c w = incLsbAux c w := by
  induction w generalizing c with
  | nil => rfl
  | cons b bs ih => rw [Transducer.run_cons, ih]; rfl

private theorem computableInO_incLsb :
    ComputableInO incLsb encBits encBits (fun w => w.length) (fun w => w.length) :=
  ComputableInO.of_bounds
    (incLsbT.computableInTimeAndSpace fun w => (run_incLsbT true w).symm) 12
    (fun w => by simp only [encBits_apply]; omega)
    (fun _ => Nat.zero_le _)
    (fun w => by simp only [encBits_apply, length_incLsb]; omega)

private def zeroBitsT : Transducer Bool Unit where
  q₀ := ()
  step _ _ := ((), [false])
  final _ := []
  length_step_le _ _ := by simp
  length_final_le _ := by simp

private theorem run_zeroBitsT (n : ℕ) :
    zeroBitsT.run () (List.replicate n true) = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, Transducer.run_cons, ih]; rfl

/-- **Bounded lexicographically-first witness search.** Given a verifier `V` running in time
`O(Tv)` and space `O(Sv)`, finds the lexicographically first `q`-bit accepting witness
(`Option (List Bool)`) in time `O((2 ^ q + 1) * (|encC c| + (q + 2) ^ 2 + T))` and workspace
`O(|encC c| + q + S)`.

The `(q + 2) ^ 2` per-step term comes from the binary counter width `q + 1` in
`ComputableInO.iterate` over `2 ^ q` steps. -/
theorem computableInO_findFirstWitness {C : Type} [Inhabited C] {encC : C ↪ List Bool}
    {V : C × List Bool → Bool} {Tv Sv : C × List Bool → ℕ}
    (hV : ComputableInO V (encPair encC encBits) encBool Tv Sv)
    {T S : C × ℕ → ℕ}
    (hT : ∀ p w, w.length = p.2 → Tv (p.1, w) ≤ T p)
    (hS : ∀ p w, w.length = p.2 → Sv (p.1, w) ≤ S p) :
    ComputableInO
      (fun p : C × ℕ =>
        if h : ∃ m < 2 ^ p.2, V (p.1, BitString.binaryWord p.2 m) = true then
          some (BitString.binaryWord p.2 (Nat.find h))
        else none)
      (encPair encC encUnary) (encOption encBits)
      (fun p => (2 ^ p.2 + 1) * ((encC p.1).length + (p.2 + 2) ^ 2 + T p))
      (fun p => (encC p.1).length + p.2 + S p) := by
  let encSt : (C × List Bool) × Option (List Bool) ↪ List Bool :=
    encPair (encPair encC encBits) (encOption encBits)
  let step : (C × List Bool) × Option (List Bool) → (C × List Bool) × Option (List Bool) :=
    fun st =>
      let w := st.1.2.reverse
      let best := if st.2.isSome then st.2 else if V (st.1.1, w) then some w else none
      ((st.1.1, incLsb st.1.2), best)
  have hiter_eq (c : C) (q : ℕ) (k : ℕ) (hk : k ≤ 2 ^ q) :
      step^[k] ((c, List.replicate q false), none) =
        ((c, incLsb^[k] (List.replicate q false)),
          if h : ∃ m < k, V (c, BitString.binaryWord q m) = true then
            some (BitString.binaryWord q (Nat.find h))
          else none) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      simp only [step, Function.iterate_succ_apply']
      refine Prod.ext rfl ?_
      rw [reverse_iterate_incLsb q k (by omega)]
      by_cases h1 : ∃ m < k, V (c, BitString.binaryWord q m) = true
      · have h2 : ∃ m < k + 1, V (c, BitString.binaryWord q m) = true := by
          obtain ⟨m, hm, hVm⟩ := h1; exact ⟨m, Nat.lt_succ_of_lt hm, hVm⟩
        simp only [h1, h2, ↓reduceDIte, Option.isSome_some, ↓reduceIte]
        congr 1; congr 1
        have hmin1 := Nat.find_min' h2 (by
          obtain ⟨hlt, hV⟩ := Nat.find_spec h1; exact ⟨Nat.lt_succ_of_lt hlt, hV⟩)
        have hmin2 := Nat.find_min' h1 (by
          obtain ⟨hlt, hV⟩ := Nat.find_spec h2
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
          · exact ⟨hlt', hV⟩
          · exfalso; obtain ⟨m, hm, hVm⟩ := h1
            have := Nat.find_min' h2 ⟨Nat.lt_succ_of_lt hm, hVm⟩; omega)
        exact le_antisymm hmin2 hmin1
      · simp only [h1, ↓reduceDIte, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        by_cases hVk : V (c, BitString.binaryWord q k) = true
        · have h2 : ∃ m < k + 1, V (c, BitString.binaryWord q m) = true :=
            ⟨k, Nat.lt_succ_self k, hVk⟩
          simp only [hVk, ↓reduceIte, h2, ↓reduceDIte]
          congr 1; congr 1
          have hle1 : Nat.find h2 ≤ k := Nat.find_min' h2 ⟨Nat.lt_succ_self k, hVk⟩
          have hge1 : k ≤ Nat.find h2 := by
            by_contra hlt
            exact h1 ⟨Nat.find h2, by omega, (Nat.find_spec h2).2⟩
          exact le_antisymm hge1 hle1
        · have h2 : ¬ ∃ m < k + 1, V (c, BitString.binaryWord q m) = true := by
            rintro ⟨m, hm, hVm⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
            · exact h1 ⟨m, hlt, hVm⟩
            · exact hVk hVm
          have hVkf : V (c, BitString.binaryWord q k) = false := Bool.eq_false_iff.mpr hVk
          simp only [hVkf, Bool.false_eq_true, ↓reduceIte, h2, ↓reduceDIte]
  have hstep_inO : ComputableInO step encSt encSt
      (fun st => (encSt st).length + Tv (st.1.1, st.1.2.reverse))
      (fun st => (encSt st).length + Sv (st.1.1, st.1.2.reverse)) := by
    have h1 := ComputableInO.fst (encPair encC encBits) (encOption encBits)
    have h2 := ComputableInO.snd (encPair encC encBits) (encOption encBits)
    have hc := (ComputableInO.fst encC encBits).comp_linear h1
    have hcur := (ComputableInO.snd encC encBits).comp_linear h1
    have hinc := computableInO_incLsb.comp_linear hcur
    have hw := ComputableInDegree.bitsReverse.inO_one.comp_linear hcur
    have hisSome := (ComputableInDegree.of_finite (encIn := encBool) (encMid := encBool)
      (fun b : Bool => !b)).inO_one.comp_linear (ComputableInO.optionIsNone h2)
    have hV_st := hV.comp (hc.prod hw)
    have hsome_w := ComputableInO.some'.comp_linear hw
    have hnone := ComputableInO.const (encIn := encSt) (encMid := encOption encBits)
      (none : Option (List Bool))
    have hbest := hisSome.ite h2 (hV_st.ite hsome_w hnone)
    refine (((hc.prod hinc).prod hbest).mono 16 (fun st => ?_) (fun st => ?_)).of_enc_eq
      fun st => ?_
    · have hlen_cw : (encPair encC encBits (st.1.1, st.1.2.reverse)).length ≤
          (encSt st).length := by
        simp only [encSt, length_encPair, encBits_apply, List.length_reverse]; omega
      simp only [encSt, Function.comp_apply]
      split_ifs <;> omega
    · have hlen_cw : (encPair encC encBits (st.1.1, st.1.2.reverse)).length ≤
          (encSt st).length := by
        simp only [encSt, length_encPair, encBits_apply, List.length_reverse]; omega
      simp only [encSt, Function.comp_apply]
      split_ifs <;> omega
    · congr 1
      simp only [step, Function.comp_apply]
      cases st.2 <;> simp
  have hn_inO : ComputableInO (fun p : C × ℕ => 2 ^ p.2) (encPair encC encUnary) encNat
      (fun p => (encPair encC encUnary p).length) (fun p => (encPair encC encUnary p).length) :=
    Cslib.Computability.MultiTapeTM.computableInO_unary_twoPow.comp_linear
      (ComputableInO.snd encC encUnary)
  have hinit_inO : ComputableInO (fun p : C × ℕ => ((p.1, List.replicate p.2 false), none))
      (encPair encC encUnary) encSt
      (fun p => (encPair encC encUnary p).length) (fun p => (encPair encC encUnary p).length) := by
    have hrep : ComputableInO (fun n : ℕ => List.replicate n false) encUnary encBits
        (fun n => (encUnary n).length) (fun n => (encUnary n).length) :=
      ComputableInO.of_bounds
        (zeroBitsT.computableInTimeAndSpace fun n => by
          simpa [encUnary_apply] using (run_zeroBitsT n).symm) 12
        (fun n => by simp only [encUnary_apply, List.length_replicate]; omega)
        (fun _ => Nat.zero_le _)
        (fun n => by simp only [encBits_apply, encUnary_apply, List.length_replicate]; omega)
    refine (((ComputableInO.fst encC encUnary).prod
      (hrep.comp_linear (ComputableInO.snd encC encUnary))).prod
      (ComputableInO.const (encIn := encPair encC encUnary) (encMid := encOption encBits)
        (none : Option (List Bool)))).mono 4 (fun _ => by omega) (fun _ => by omega)
  have hlen_inc : ∀ q k, (incLsb^[k] (List.replicate q false)).length = q := fun q k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', length_incLsb, ih]
  have hst_len (p : C × ℕ) (k : ℕ) (hk : k ≤ 2 ^ p.2) :
      (encSt (step^[k] ((p.1, List.replicate p.2 false), none))).length ≤
        4 * (encC p.1).length + 3 * p.2 + 5 := by
    rw [hiter_eq p.1 p.2 k hk]
    simp only [encSt, length_encPair, encBits_apply, hlen_inc]
    split_ifs with h
    · have hspec := Nat.find_spec h
      have hbw := BitString.length_binaryWord (hspec.1.trans_le hk)
      simp only [encOption_some, encBits_apply, List.length_cons, hbw]; omega
    · simp only [encOption_none, List.length_nil]; omega
  have hloop := ComputableInO.iterate (encB := encSt) hn_inO hinit_inO hstep_inO
    (R := fun p => (4 * (encC p.1).length + 3 * p.2 + 5) + T p)
    (Q := fun p => (4 * (encC p.1).length + 3 * p.2 + 5) + S p)
    (B := fun p => 4 * (encC p.1).length + 3 * p.2 + 5)
    (fun p k hk => by
      have h1 := hst_len p k hk
      have hrev_len : ((step^[k] ((p.1, List.replicate p.2 false), none)).1.2.reverse).length =
          p.2 := by
        rw [hiter_eq p.1 p.2 k hk, List.length_reverse, hlen_inc]
      have h1_eq : (step^[k] ((p.1, List.replicate p.2 false), none)).1.1 = p.1 := by
        rw [hiter_eq p.1 p.2 k hk]
      have ht := hT p _ hrev_len
      rw [h1_eq]
      omega)
    (fun p k hk => by
      have h1 := hst_len p k hk
      have hrev_len : ((step^[k] ((p.1, List.replicate p.2 false), none)).1.2.reverse).length =
          p.2 := by
        rw [hiter_eq p.1 p.2 k hk, List.length_reverse, hlen_inc]
      have h1_eq : (step^[k] ((p.1, List.replicate p.2 false), none)).1.1 = p.1 := by
        rw [hiter_eq p.1 p.2 k hk]
      have hs := hS p _ hrev_len
      rw [h1_eq]
      omega)
    (fun p k hk => hst_len p k hk)
  have hproj := (ComputableInO.snd (encPair encC encBits) (encOption encBits)).comp_linear hloop
  refine (hproj.mono 32 (fun p => ?_) (fun p => ?_)).of_enc_eq fun p => ?_
  · have hpair : (encPair encC encUnary p).length = 2 * (encC p.1).length + p.2 + 1 := by
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
    have hlog : (encNat (2 ^ p.2)).length = p.2 + 1 := by
      simp only [encNat_two_pow, List.length_append, List.length_replicate, List.length_singleton]
    have hsq : p.2 ≤ (p.2 + 2) ^ 2 := by nlinarith
    have h2pos : 1 ≤ 2 ^ p.2 + 1 := Nat.succ_pos _
    have hmul_le : 2 * (encC p.1).length + p.2 + 1 ≤
        2 * ((2 ^ p.2 + 1) * ((encC p.1).length + (p.2 + 2) ^ 2 + T p)) := by
      have h1 : 2 * (encC p.1).length + p.2 + 1 ≤
          2 * ((encC p.1).length + (p.2 + 2) ^ 2 + T p) := by nlinarith
      exact h1.trans (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ h2pos))
    have hmul_inner :
        (2 ^ p.2 + 1) * ((4 * (encC p.1).length + 3 * p.2 + 5 + T p) +
          (4 * (encC p.1).length + 3 * p.2 + 5) + ((encNat (2 ^ p.2)).length + 1) ^ 2) ≤
        16 * ((2 ^ p.2 + 1) * ((encC p.1).length + (p.2 + 2) ^ 2 + T p)) := by
      rw [hlog, ← Nat.mul_assoc, Nat.mul_comm 16, Nat.mul_assoc]
      refine Nat.mul_le_mul_left _ ?_
      nlinarith
    omega
  · have hpair : (encPair encC encUnary p).length = 2 * (encC p.1).length + p.2 + 1 := by
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
    have hlog : (encNat (2 ^ p.2)).length = p.2 + 1 := by
      simp only [encNat_two_pow, List.length_append, List.length_replicate, List.length_singleton]
    omega
  · simp only [Function.comp_apply, hiter_eq p.1 p.2 (2 ^ p.2) le_rfl]

/-- **Certified `lexFirstWitness` search**: connects `lexFirstWitness V ℓ` directly to
`computableInO_findFirstWitness` for any unary length map `ℓ : ℕ → ℕ` computable in `O(Tℓ)`
time and `O(Sℓ)` space from the input length. -/
theorem computableInO_lexFirstWitness {V : List Bool × List Bool → Bool} {ℓ : ℕ → ℕ}
    {Tv Sv : List Bool × List Bool → ℕ} {Tℓ Sℓ : List Bool → ℕ}
    (hV : ComputableInO V (encPair encBits encBits) encBool Tv Sv)
    (hℓ : ComputableInO (fun z : List Bool => ℓ z.length) encBits encUnary Tℓ Sℓ)
    {T S : List Bool × ℕ → ℕ}
    (hT : ∀ p w, w.length = p.2 → Tv (p.1, w) ≤ T p)
    (hS : ∀ p w, w.length = p.2 → Sv (p.1, w) ≤ S p) :
    ComputableInO (lexFirstWitness V ℓ) encBits (encOption encBits)
      (fun z => Tℓ z + (2 ^ ℓ z.length + 1) * (z.length + (ℓ z.length + 2) ^ 2 + T (z, ℓ z.length)))
      (fun z => Sℓ z + (z.length + ℓ z.length + S (z, ℓ z.length))) := by
  have hsearch := computableInO_findFirstWitness hV hT hS
  have hcomp := hsearch.comp ((ComputableInO.of_eq (f := id) fun _ => rfl).prod hℓ)
  refine (hcomp.mono 2 (fun z => ?_) (fun z => ?_)).of_enc_eq fun z => ?_
  · simp only [id_eq, encBits_apply]
    have h1 : 1 ≤ 2 ^ ℓ z.length + 1 := Nat.succ_pos _
    nlinarith
  · simp only [id_eq, encBits_apply]
    omega
  · rfl

end Cslib
