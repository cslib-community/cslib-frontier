/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.SingleTape.CrossingSequence
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Deterministic
public import Mathlib.Data.List.Palindrome
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.InputAt
import CslibFrontier.Computability.Machines.Turing.MultiTape.OutView
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step
import CslibFrontier.Computability.Machines.Turing.SingleTape.PostTuringMachine
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith

/-!
# Bidirectional simulation between `SingleTapeTM` and `MultiTapeTM`, and linear-time palindromes

This module provides the three machine-level bridges required for Hennie's (1965) single-tape vs.
multi-tape time separation [Hennie1965]:

1. **Single-tape to multi-tape (`Cslib.Turing.SingleTapeTM.toMultiTapeTM`):** any deterministic
   single-tape Turing machine `tm : SingleTapeTM Symbol` over an arbitrary finite tape alphabet
   `[Fintype Symbol]` deciding under the head (`DecidesByHeadInTime`) is simulated by a binary
   multi-tape Turing machine (`MultiTapeTM m Bool _`) using `m = ⌈log₂ |Symbol|⌉ + 1` lockstep
   binary work tapes in `2 * n + t + 3` steps.
2. **Multi-tape to single-tape (`Cslib.Turing.SingleTapeTM.ofMultiTapeTM`):** any deterministic
   binary `k`-work-tape Turing machine `tm : MultiTapeTM k Bool State` (`[Fintype State]`) halting
   within `T` steps with output `[b]` is simulated by a deterministic single-tape Turing machine
   `SingleTapeTM (SimSym k)` answering under the head within `25 * (n + T + 1) ^ 2` steps via
   multi-track cells and four linear sweeps per simulated step.
3. **Linear-time 2-tape palindrome decider (`Turing.MultiTapeTM.palindromeTM`):** an explicit
   4-state, 1-work-tape (2-tape total: read-only input + 1 work tape) binary `MultiTapeTM` deciding
   `{w : List Bool | w.Palindrome}` within `3 * w.length + 4` steps.

## Main definitions

* `Cslib.Turing.SingleTapeTM.toMultiTapeTM`: linear-time binary multi-tape simulation of a
  single-tape decider over an arbitrary finite tape alphabet.
* `Cslib.Turing.SingleTapeTM.SimSym`, `Cslib.Turing.SingleTapeTM.ofMultiTapeTM`: quadratic-time
  single-tape multi-track simulation of a `k`-work-tape binary `MultiTapeTM`.
* `Turing.MultiTapeTM.palindromeTM`: 4-state, 1-work-tape linear-time palindrome decider.

## Main results

* `Cslib.Turing.SingleTapeTM.computesInTimeAndSpace_toMultiTapeTM`: linear-time simulation of
  head-output single-tape deciders on binary `MultiTapeTM`.
* `Cslib.Turing.SingleTapeTM.decidesByHead_ofMultiTapeTM`: quadratic-time single-tape simulation of
  binary `MultiTapeTM` deciders.
* `Turing.MultiTapeTM.computesInTimeAndSpace_palindromeTM`: `palindromeTM` decides binary
  palindromes in `3 * w.length + 4` steps.

## References

* [F. C. Hennie, *One-tape, off-line Turing machine computations*][Hennie1965]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [M. Sipser, *Introduction to the Theory of Computation*][Sipser2013]
-/

public section

open Cslib Cslib.Turing Relation
open _root_.Turing _root_.Turing.MultiTapeTM

/-- Shared left-to-right input copy loop for multi-tape machines that read each input bit `b` from
`q₀` / `qCopy`, write `f b i` on work tape `i`, and advance the input and all work heads right by
`1`. -/
private theorem runFrom_copy_loop {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (qCopy : State) (f : Bool → Fin k → Option Bool)
    (hStart : ∀ b work,
      tm.tr tm.q₀ (some b) work = ⟨1, fun i => (some (f b i), 1), none, some qCopy⟩)
    (hCopy : ∀ b work,
      tm.tr qCopy (some b) work = ⟨1, fun i => (some (f b i), 1), none, some qCopy⟩)
    (x : List Bool) (hx : 1 ≤ x.length) :
    ∀ (m : ℕ) (hm : m ≤ x.length), 1 ≤ m →
      tm.runFrom (tm.initCfg x) m =
        ⟨some qCopy, ⟨m + 1, by omega⟩,
          fun i p => if h : 0 ≤ p ∧ p < m then f (x[p.toNat]'(by omega)) i else none,
          fun _ => (m : ℤ), []⟩ := by
  intro m
  induction m with
  | zero => intro _ hm1; omega
  | succ m ih =>
    intro hm _
    cases m with
    | zero =>
      rw [runFrom_one]
      have h0 : 0 < x.length := by omega
      have hinp : (tm.initCfg x).inputSymbol = some x[0] :=
        inputSymbolInner 0 (by simp [MultiTapeNTM.initCfg, Cfg.init]) h0
      have hpos : moveInputPos (1 : Fin (x.length + 2)) 1 = ⟨0 + 1 + 1, by omega⟩ := by
        have h1 : (1 : Fin (x.length + 2)).val = 1 :=
          (Fin.val_one' _).trans (Nat.mod_eq_of_lt (by omega))
        simpa only [h1, SignType.pos_eq_one] using
          moveInputPos_pos_of_ne_right (1 : Fin (x.length + 2)) (by omega)
      have hst : (tm.initCfg x).state = some tm.q₀ := rfl
      rw [step_of_state hst, hinp, hStart]
      simp only [Action.apply]
      refine _root_.Turing.Cfg.ext rfl hpos ?_ ?_ rfl
      · funext i p
        simp only [MultiTapeNTM.initCfg, Cfg.init, Function.update_apply]
        by_cases hp : p = 0
        · subst hp; simp
        · rw [ite_eq_right hp, dite_eq_right (by omega)]
      · funext i
        simp [MultiTapeNTM.initCfg, Cfg.init]
    | succ m =>
      rw [runFrom_succ, ih (by omega) (by omega)]
      have hlt : m + 1 < x.length := by omega
      let cfg_m : _root_.Turing.Cfg k Bool State x :=
        ⟨some qCopy, ⟨m + 1 + 1, by omega⟩,
          fun i p => if h : 0 ≤ p ∧ p < m + 1 then f (x[p.toNat]'(by omega)) i else none,
          fun _ => ((m + 1 : ℕ) : ℤ), []⟩
      have hinp : cfg_m.inputSymbol = some x[m + 1] :=
        inputSymbolInner (m + 1) (by dsimp [cfg_m]; omega) hlt
      have hpos : moveInputPos (⟨m + 1 + 1, by omega⟩ : Fin (x.length + 2)) 1 =
          ⟨m + 1 + 1 + 1, by omega⟩ := by
        simpa only [SignType.pos_eq_one] using
          moveInputPos_pos_of_ne_right (⟨m + 1 + 1, by omega⟩ : Fin (x.length + 2))
            (by dsimp; omega)
      have hst : cfg_m.state = some qCopy := rfl
      change tm.step cfg_m = _
      rw [step_of_state hst, hinp, hCopy]
      simp only [Action.apply]
      refine _root_.Turing.Cfg.ext rfl hpos ?_ ?_ rfl
      · funext i p
        simp only [cfg_m, Function.update_apply]
        by_cases hp : p = (m + 1 : ℕ)
        · subst hp
          have hcond : (0 : ℤ) ≤ (m + 1 : ℕ) ∧ ((m + 1 : ℕ) : ℤ) < (m + 1 + 1 : ℕ) := by omega
          rw [ite_eq_left rfl, dite_eq_left hcond]
          simp
        · rw [ite_eq_right hp]
          by_cases h1 : 0 ≤ p ∧ p < (m : ℤ) + 1
          · have h2 : 0 ≤ p ∧ p < ((m + 1 + 1 : ℕ) : ℤ) := by omega
            rw [dite_eq_left h1, dite_eq_left h2]
          · have h2 : ¬ (0 ≤ p ∧ p < ((m + 1 + 1 : ℕ) : ℤ)) := by omega
            rw [dite_eq_right h1, dite_eq_right h2]
      · funext i
        change ((m + 1 : ℕ) : ℤ) + 1 = ((m + 1 + 1 : ℕ) : ℤ)
        omega

namespace Cslib.Turing.SingleTapeTM

/-! ### Section 1: Linear-time simulation of `SingleTapeTM Symbol` on binary `MultiTapeTM` -/

section ToMultiTape

variable {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]

/-- Number of lockstep binary work tapes used to encode `Symbol` (at least `1`). -/
def trackCount (Symbol : Type) [Fintype Symbol] : ℕ :=
  Nat.clog 2 (Fintype.card Symbol) + 1

omit [Inhabited Symbol] in
/-- The `trackCount Symbol` binary tracks have enough bit patterns for every symbol. -/
private theorem card_le_two_pow_trackCount :
    Fintype.card Symbol ≤ 2 ^ trackCount Symbol :=
  (Nat.le_pow_clog one_lt_two _).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

/-- Encode `s : Symbol` as a binary vector of length `trackCount Symbol`. -/
private noncomputable def encodeSym (s : Symbol) : Fin (trackCount Symbol) → Bool :=
  let idx : Fin (2 ^ trackCount Symbol) :=
    ⟨(Fintype.equivFin Symbol s).val,
      lt_of_lt_of_le (Fintype.equivFin Symbol s).isLt card_le_two_pow_trackCount⟩
  fun i => ((finFunctionFinEquiv (m := 2) (n := trackCount Symbol)).symm idx i).val == 1

/-- Decode a binary vector of length `trackCount Symbol` back to `Symbol`. -/
private noncomputable def decodeSym (bs : Fin (trackCount Symbol) → Bool) : Symbol :=
  let idx : Fin (2 ^ trackCount Symbol) :=
    finFunctionFinEquiv fun i => if bs i then (1 : Fin 2) else 0
  if h : idx.val < Fintype.card Symbol then
    (Fintype.equivFin Symbol).symm ⟨idx.val, h⟩
  else default

private theorem decodeSym_encodeSym (s : Symbol) : decodeSym (encodeSym s) = s := by
  unfold decodeSym encodeSym
  have hfun : (fun i : Fin (trackCount Symbol) =>
      if (((finFunctionFinEquiv (m := 2) (n := trackCount Symbol)).symm
          ⟨(Fintype.equivFin Symbol s).val,
            lt_of_lt_of_le (Fintype.equivFin Symbol s).isLt card_le_two_pow_trackCount⟩ i).val == 1)
      then (1 : Fin 2) else 0) =
      (finFunctionFinEquiv (m := 2) (n := trackCount Symbol)).symm
        ⟨(Fintype.equivFin Symbol s).val,
          lt_of_lt_of_le (Fintype.equivFin Symbol s).isLt card_le_two_pow_trackCount⟩ := by
    funext i
    generalize (finFunctionFinEquiv (m := 2) (n := trackCount Symbol)).symm _ i = d
    fin_cases d <;> rfl
  rw [hfun, Equiv.apply_symm_apply]
  simp only [(Fintype.equivFin Symbol s).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]

/-- Encode `Option Symbol` across `trackCount Symbol` binary cells: `none` maps to all-`none`, and
`some s` maps to `some (encodeSym s i)`. -/
private noncomputable def encodeOptSym : Option Symbol → (Fin (trackCount Symbol) → Option Bool)
  | none => fun _ => none
  | some s => fun i => some (encodeSym s i)

/-- Decode `trackCount Symbol` binary cells to `Option Symbol`. -/
private noncomputable def decodeOptSym
    (w : Fin (trackCount Symbol) → Option Bool) : Option Symbol :=
  match w ⟨0, Nat.succ_pos _⟩ with
  | none => none
  | some _ => some (decodeSym fun i => (w i).getD false)

private theorem decodeOptSym_encodeOptSym (s : Option Symbol) :
    decodeOptSym (encodeOptSym s) = s := by
  cases s with
  | none => rfl
  | some s =>
    simp only [decodeOptSym, encodeOptSym, Option.getD_some, decodeSym_encodeSym]

/-- Control states of `toMultiTapeTM`. -/
inductive ToMultiState (State : Type) where
  | start
  | copy
  | rewind
  | sim (q : State)
  | finish
  deriving DecidableEq

instance {State : Type} [Finite State] : Finite (ToMultiState State) := by
  let e : ToMultiState State ≃ Unit ⊕ Unit ⊕ Unit ⊕ State ⊕ Unit :=
    { toFun := fun
        | .start => .inl ()
        | .copy => .inr (.inl ())
        | .rewind => .inr (.inr (.inl ()))
        | .sim q => .inr (.inr (.inr (.inl q)))
        | .finish => .inr (.inr (.inr (.inr ())))
      invFun := fun
        | .inl () => .start
        | .inr (.inl ()) => .copy
        | .inr (.inr (.inl ())) => .rewind
        | .inr (.inr (.inr (.inl q))) => .sim q
        | .inr (.inr (.inr (.inr ()))) => .finish
      left_inv := fun s => by cases s <;> rfl
      right_inv := fun s => by rcases s with ⟨⟩ | ⟨⟩ | ⟨⟩ | q | ⟨⟩ <;> rfl }
  exact Finite.of_equiv _ e.symm

/-- Binary multi-tape machine simulating `tm : SingleTapeTM Symbol` on binary inputs written via
`ι : Bool → Symbol`, outputting `[true]` iff the halted head cell holds `some yes`. -/
noncomputable def toMultiTapeTM (tm : SingleTapeTM Symbol) (ι : Bool → Symbol) (yes : Symbol) :
    MultiTapeTM (trackCount Symbol) Bool (ToMultiState tm.State) :=
  letI := Classical.decEq Symbol
  ofTr .start fun q inp work =>
    match q with
    | .start =>
      match inp with
      | none => ⟨0, fun _ => (none, 0), none, some (.sim tm.q₀)⟩
      | some b => ⟨1, fun i => (some (encodeOptSym (some (ι b)) i), 1), none, some .copy⟩
    | .copy =>
      match inp with
      | none => ⟨0, fun _ => (none, -1), none, some .rewind⟩
      | some b => ⟨1, fun i => (some (encodeOptSym (some (ι b)) i), 1), none, some .copy⟩
    | .rewind =>
      match work ⟨0, Nat.succ_pos _⟩ with
      | some _ => ⟨0, fun _ => (none, -1), none, some .rewind⟩
      | none => ⟨0, fun _ => (none, 1), none, some (.sim tm.q₀)⟩
    | .sim s =>
      let res := tm.tr s (decodeOptSym work)
      let nxt := match res.2 with
        | some s' => some (.sim s')
        | none => some .finish
      ⟨0, fun i => (some (encodeOptSym res.1.symbol i), dirToSign res.1.movement), none, nxt⟩
    | .finish =>
      ⟨0, fun _ => (none, 0), some (decide (decodeOptSym work = some yes)), none⟩

private theorem toMultiTapeTM_copy_loop (tm : SingleTapeTM Symbol) (ι : Bool → Symbol)
    (yes : Symbol) (x : List Bool) (hx : 1 ≤ x.length) :
    ∀ (m : ℕ) (hm : m ≤ x.length), 1 ≤ m →
      (toMultiTapeTM tm ι yes).runFrom ((toMultiTapeTM tm ι yes).initCfg x) m =
        ⟨some .copy, ⟨m + 1, by omega⟩,
          fun i p => if h : 0 ≤ p ∧ p < m then encodeOptSym (some (ι (x[p.toNat]'(by omega)))) i
            else none,
          fun _ => (m : ℤ), []⟩ :=
  runFrom_copy_loop (toMultiTapeTM tm ι yes) .copy (fun b => encodeOptSym (some (ι b)))
    (fun _ _ => by simp [toMultiTapeTM, tr_ofTr])
    (fun _ _ => by simp [toMultiTapeTM, tr_ofTr])
    x hx

private theorem toMultiTapeTM_rewind_loop (tm : SingleTapeTM Symbol) (ι : Bool → Symbol)
    (yes : Symbol) (x : List Bool) (hx : 1 ≤ x.length) (inPos : Fin (x.length + 2)) :
    let tapes : Fin (trackCount Symbol) → ℤ → Option Bool :=
      fun i p => if h : 0 ≤ p ∧ p < x.length then
          encodeOptSym (some (ι (x[p.toNat]'(by omega)))) i
        else none
    ∀ (d : ℕ), d ≤ x.length →
      (toMultiTapeTM tm ι yes).runFrom ⟨some .rewind, inPos, tapes, fun _ => (x.length - 1 : ℤ), []⟩
        d =
        ⟨some .rewind, inPos, tapes, fun _ => (x.length - 1 : ℤ) - d, []⟩ := by
  intro tapes d
  induction d with
  | zero => intro _; simp [runFrom]
  | succ d ih =>
    intro hd
    rw [runFrom_succ, ih (by omega)]
    have hcond : (0 : ℤ) ≤ (x.length - 1 : ℤ) - d ∧ (x.length - 1 : ℤ) - d < x.length := by omega
    have hwork : tapes ⟨0, Nat.succ_pos _⟩ ((x.length - 1 : ℤ) - d) =
        some (encodeSym (ι (x[((x.length - 1 : ℤ) - d).toNat]'(by omega)))
          ⟨0, Nat.succ_pos _⟩) := by
      simp only [tapes, dite_eq_left hcond, encodeOptSym]
    let cfg_d : _root_.Turing.Cfg (trackCount Symbol) Bool (ToMultiState tm.State) x :=
      ⟨some .rewind, inPos, tapes, fun _ => (x.length - 1 : ℤ) - d, []⟩
    have hst : cfg_d.state = some .rewind := rfl
    change (toMultiTapeTM tm ι yes).step cfg_d = _
    rw [step_of_state hst]
    simp only [toMultiTapeTM, tr_ofTr, Cfg.workTapeSymbols, cfg_d, hwork, Action.apply,
      moveInputPos_zero]
    refine _root_.Turing.Cfg.ext rfl rfl rfl ?_ rfl
    funext i
    change (x.length - 1 : ℤ) - d + (-1) = (x.length - 1 : ℤ) - (d + 1 : ℕ)
    omega

private theorem toMultiTapeTM_sim_init (tm : SingleTapeTM Symbol) (ι : Bool → Symbol) (yes : Symbol)
    (x : List Bool) :
    ∃ (T₀ : ℕ) (inPos : Fin (x.length + 2)),
      T₀ ≤ 2 * x.length + 2 ∧
      (toMultiTapeTM tm ι yes).runFrom ((toMultiTapeTM tm ι yes).initCfg x) T₀ =
        ⟨some (.sim tm.q₀), inPos,
          fun i p => encodeOptSym ((tm.absInit (x.map ι)).cells p) i,
          fun _ => 0, []⟩ := by
  have hcells (p : ℤ) :
      (tm.absInit (x.map ι)).cells p =
        if h : 0 ≤ p ∧ p < x.length then some (ι (x[p.toNat]'(by omega))) else none := by
    simp only [absInit, BiTape.read_mk₁]
    by_cases h1 : 0 ≤ p
    · rw [ite_eq_left h1]
      by_cases h2 : p < x.length
      · have hlt : p.toNat < x.length := by omega
        rw [dite_eq_left ⟨h1, h2⟩, List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some]
      · rw [dite_eq_right (fun h => h2 h.2), List.getElem?_eq_none (by simp; omega)]
    · rw [ite_eq_right h1, dite_eq_right (fun h => h1 h.1)]
  by_cases hx : x.length = 0
  · refine ⟨1, 1, by omega, ?_⟩
    rw [runFrom_one]
    have hinp : ((toMultiTapeTM tm ι yes).initCfg x).inputSymbol = none :=
      inputSymbol_eq_none_of_boundary (Or.inr (by simp [MultiTapeNTM.initCfg, Cfg.init, hx]))
    have hst : ((toMultiTapeTM tm ι yes).initCfg x).state = some .start := rfl
    rw [step_of_state hst, hinp]
    simp only [toMultiTapeTM, tr_ofTr, Action.apply, moveInputPos_zero, MultiTapeNTM.initCfg,
      Cfg.init]
    refine _root_.Turing.Cfg.ext rfl rfl ?_ ?_ rfl
    · funext i p
      dsimp only
      rw [hcells p]
      have hneg : ¬ (0 ≤ p ∧ p < (x.length : ℤ)) := by omega
      simp [hneg, encodeOptSym]
    · funext i
      dsimp only
      simp
  · have hx1 : 1 ≤ x.length := by omega
    let tapes : Fin (trackCount Symbol) → ℤ → Option Bool :=
      fun i p => if h : 0 ≤ p ∧ p < x.length then
          encodeOptSym (some (ι (x[p.toNat]'(by omega)))) i
        else none
    have htapes_eq : tapes = fun i p => encodeOptSym ((tm.absInit (x.map ι)).cells p) i := by
      funext i p
      rw [hcells p]
      by_cases h : 0 ≤ p ∧ p < x.length <;> simp [tapes, h, encodeOptSym]
    refine ⟨2 * x.length + 2, ⟨x.length + 1, by omega⟩, le_rfl, ?_⟩
    have hsplit : 2 * x.length + 2 = x.length + 1 + x.length + 1 := by omega
    rw [hsplit, runFrom_add, runFrom_add, runFrom_add,
      toMultiTapeTM_copy_loop tm ι yes x hx1 x.length le_rfl hx1]
    let cfg_end : _root_.Turing.Cfg (trackCount Symbol) Bool (ToMultiState tm.State) x :=
      ⟨some .copy, ⟨x.length + 1, by omega⟩, tapes, fun _ => (x.length : ℤ), []⟩
    have hinp_end : cfg_end.inputSymbol = none :=
      inputSymbol_eq_none_of_boundary (Or.inr rfl)
    have hstep1 : (toMultiTapeTM tm ι yes).runFrom cfg_end 1 =
        ⟨some .rewind, ⟨x.length + 1, by omega⟩, tapes, fun _ => (x.length - 1 : ℤ), []⟩ := by
      have hst : cfg_end.state = some .copy := rfl
      rw [runFrom_one, step_of_state hst]
      simp only [toMultiTapeTM, tr_ofTr, hinp_end, Action.apply, moveInputPos_zero]
      refine _root_.Turing.Cfg.ext rfl rfl rfl ?_ rfl
      funext i
      change (x.length : ℤ) + (-1) = (x.length - 1 : ℤ)
      omega
    change (toMultiTapeTM tm ι yes).runFrom
      ((toMultiTapeTM tm ι yes).runFrom ((toMultiTapeTM tm ι yes).runFrom cfg_end 1) x.length) 1 = _
    rw [hstep1, toMultiTapeTM_rewind_loop tm ι yes x hx1 ⟨x.length + 1, by omega⟩ x.length le_rfl]
    have hpos_neg : (x.length - 1 : ℤ) - x.length = -1 := by omega
    have hwork_neg : tapes ⟨0, Nat.succ_pos _⟩ (-1) = none := by simp [tapes]
    let cfg_rew : _root_.Turing.Cfg (trackCount Symbol) Bool (ToMultiState tm.State) x :=
      ⟨some .rewind, ⟨x.length + 1, by omega⟩, tapes, fun _ => (x.length - 1 : ℤ) - x.length, []⟩
    have hst_rew : cfg_rew.state = some .rewind := rfl
    change (toMultiTapeTM tm ι yes).runFrom cfg_rew 1 = _
    rw [runFrom_one, step_of_state hst_rew]
    simp only [toMultiTapeTM, tr_ofTr, Cfg.workTapeSymbols, cfg_rew, hpos_neg, hwork_neg,
      Action.apply, moveInputPos_zero]
    refine _root_.Turing.Cfg.ext rfl rfl htapes_eq ?_ rfl
    funext i
    change (-1 : ℤ) + 1 = 0
    omega

open scoped Classical in
private theorem toMultiTapeTM_sim_halts (tm : SingleTapeTM Symbol) (ι : Bool → Symbol)
    (yes : Symbol) (x : List Bool) (inPos : Fin (x.length + 2)) :
    ∀ (t : ℕ) (a : tm.AbsCfg), (a.run t).state = none →
      ((toMultiTapeTM tm ι yes).runFrom
        ⟨some (match a.state with | some q => .sim q | none => .finish),
          inPos, fun i p => encodeOptSym (a.cells p) i, fun _ => a.pos, []⟩ (t + 1)).Halted ∧
      ((toMultiTapeTM tm ι yes).runFrom
        ⟨some (match a.state with | some q => .sim q | none => .finish),
          inPos, fun i p => encodeOptSym (a.cells p) i, fun _ => a.pos, []⟩ (t + 1)).output =
        [decide ((a.run t).scanned = some yes)] := by
  intro t
  induction t with
  | zero =>
    intro a ha
    let cfg_fin : _root_.Turing.Cfg (trackCount Symbol) Bool (ToMultiState tm.State) x :=
      ⟨some .finish, inPos, fun i p => encodeOptSym (a.cells p) i, fun _ => a.pos, []⟩
    have hstep : (toMultiTapeTM tm ι yes).runFrom cfg_fin 1 =
        ⟨none, inPos, fun i p => encodeOptSym (a.cells p) i, fun _ => a.pos,
          [decide (a.scanned = some yes)]⟩ := by
      have hst : cfg_fin.state = some .finish := rfl
      rw [runFrom_one, step_of_state hst]
      have hdec : decodeOptSym (fun i => encodeOptSym (a.cells a.pos) i) = a.scanned :=
        decodeOptSym_encodeOptSym _
      simp only [toMultiTapeTM, tr_ofTr, Action.apply, moveInputPos_zero, SignType.coe_zero,
        add_zero, Option.toList_some]
      change (⟨none, inPos, fun i p => encodeOptSym (a.cells p) i, fun _ => a.pos,
        [decide (decodeOptSym (fun i => encodeOptSym (a.cells a.pos) i) = some yes)]⟩ :
          _root_.Turing.Cfg _ _ _ _) = _
      rw [hdec]
    simp only [AbsCfg.run_zero] at ha ⊢
    rw [ha]
    change ((toMultiTapeTM tm ι yes).runFrom cfg_fin 1).Halted ∧
      ((toMultiTapeTM tm ι yes).runFrom cfg_fin 1).output = [decide (a.scanned = some yes)]
    rw [hstep]
    exact ⟨rfl, rfl⟩
  | succ t ih =>
    intro a ha
    rcases hs : a.state with _ | q
    · have hrun : a.run (t + 1) = a := AbsCfg.run_of_none hs (t + 1)
      have h0 := ih a (by rw [AbsCfg.run_of_none hs]; exact hs)
      rw [hs] at h0
      dsimp only at h0 ⊢
      have heq := runFrom_eq_of_halt (toMultiTapeTM tm ι yes)
        ⟨some .finish, inPos, fun i p => encodeOptSym (a.cells p) i, fun _ => a.pos, []⟩
        (Nat.le_succ (t + 1)) h0.1
      rw [heq]
      simpa only [hrun, AbsCfg.run_of_none hs] using h0
    · rw [AbsCfg.run_succ] at ha ⊢
      have hdec : decodeOptSym (fun i => encodeOptSym (a.cells a.pos) i) = a.cells a.pos :=
        decodeOptSym_encodeOptSym _
      have hnext : a.next = ⟨(tm.tr q (a.cells a.pos)).2,
          a.pos + moveShift (tm.tr q (a.cells a.pos)).1.movement,
          Function.update a.cells a.pos (tm.tr q (a.cells a.pos)).1.symbol⟩ := by
        rcases a with ⟨s, p, f⟩; simp only at hs; subst hs; rfl
      have hdir : ((dirToSign (tm.tr q (a.cells a.pos)).1.movement : SignType) : ℤ) =
          moveShift (tm.tr q (a.cells a.pos)).1.movement := by
        rcases (tm.tr q (a.cells a.pos)).1.movement with _ | _ | _ <;> rfl
      let cfg_q : _root_.Turing.Cfg (trackCount Symbol) Bool (ToMultiState tm.State) x :=
        ⟨some (.sim q), inPos, fun i p => encodeOptSym (a.cells p) i, fun _ => a.pos, []⟩
      have hstep : (toMultiTapeTM tm ι yes).step cfg_q =
          ⟨some (match a.next.state with | some q' => .sim q' | none => .finish),
            inPos, fun i p => encodeOptSym (a.next.cells p) i, fun _ => a.next.pos, []⟩ := by
        have hst : cfg_q.state = some (.sim q) := rfl
        rw [step_of_state hst, hnext]
        have hwk : cfg_q.workTapeSymbols = fun i => encodeOptSym (a.cells a.pos) i := rfl
        rw [hwk]
        simp only [toMultiTapeTM, tr_ofTr, Action.apply, moveInputPos_zero, Option.toList_none,
          List.append_nil, hdec, hdir]
        refine _root_.Turing.Cfg.ext ?_ rfl ?_ rfl rfl
        · cases (tm.tr q (a.cells a.pos)).2 <;> rfl
        · funext i p
          simp only [cfg_q, Function.update_apply]
          by_cases hp : p = a.pos <;> simp [hp]
      dsimp only
      rw [show t + 1 + 1 = 1 + (t + 1) by omega, runFrom_add, runFrom_one]
      change ((toMultiTapeTM tm ι yes).runFrom ((toMultiTapeTM tm ι yes).step cfg_q) (t + 1)).Halted
        ∧ ((toMultiTapeTM tm ι yes).runFrom ((toMultiTapeTM tm ι yes).step cfg_q) (t + 1)).output
          = _
      rw [hstep]
      exact ih a.next ha

/-- **Linear-time simulation of a single-tape decider on a binary multi-tape TM**: if `tm` halts
from `tm.initCfg (x.map ι)` within `t` steps with head symbol `some yes ↔ b = true`, then
`toMultiTapeTM tm ι yes` computes `[b]` in `2 * x.length + t + 3` steps. -/
theorem computesInTimeAndSpace_toMultiTapeTM (tm : SingleTapeTM Symbol) (ι : Bool → Symbol)
    (yes : Symbol) {x : List Bool} {c : tm.Cfg} {t : ℕ} {b : Bool}
    (hreach : RelatesWithinSteps tm.TransitionRelation (tm.initCfg (x.map ι)) c t)
    (hc : c.state = none) (hhead : c.BiTape.head = some yes ↔ b = true) :
    let T := 2 * x.length + t + 3
    (toMultiTapeTM tm ι yes).ComputesInTimeAndSpace x [b] T (trackCount Symbol * (T + 1)) := by
  classical
  intro T
  obtain ⟨hhalt_abs, hscan⟩ := absRun_of_relatesWithinSteps hreach hc
  obtain ⟨T₀, inPos, hT₀, hinit⟩ := toMultiTapeTM_sim_init tm ι yes x
  obtain ⟨hhalt_sim, hout_sim⟩ := toMultiTapeTM_sim_halts tm ι yes x inPos t (tm.absInit (x.map ι))
    hhalt_abs
  have htotal_le : T₀ + (t + 1) ≤ T := by omega
  have hrun_T₀ : (toMultiTapeTM tm ι yes).runFrom
      ((toMultiTapeTM tm ι yes).initCfg x) (T₀ + (t + 1)) =
      (toMultiTapeTM tm ι yes).runFrom
        ⟨some (.sim tm.q₀), inPos,
          fun i p => encodeOptSym ((tm.absInit (x.map ι)).cells p) i, fun _ => 0, []⟩ (t + 1) := by
    rw [runFrom_add, hinit]
  have hrun_T := runFrom_eq_of_halt (toMultiTapeTM tm ι yes)
    ((toMultiTapeTM tm ι yes).initCfg x) htotal_le (by rw [hrun_T₀]; exact hhalt_sim)
  have hhalt_T : ((toMultiTapeTM tm ι yes).runFrom
      ((toMultiTapeTM tm ι yes).initCfg x) T).Halted := by
    rw [hrun_T, hrun_T₀]; exact hhalt_sim
  have hout_T : ((toMultiTapeTM tm ι yes).runFrom
      ((toMultiTapeTM tm ι yes).initCfg x) T).output = [b] := by
    rw [hrun_T, hrun_T₀]
    have hout' : ((toMultiTapeTM tm ι yes).runFrom
        ⟨some (.sim tm.q₀), inPos,
          fun i p => encodeOptSym ((tm.absInit (x.map ι)).cells p) i, fun _ => 0, []⟩
        (t + 1)).output = [decide (((tm.absInit (x.map ι)).run t).scanned = some yes)] :=
      hout_sim
    rw [hout']
    congr 1
    rw [hscan]
    cases b <;> simp [hhead]
  refine ⟨⟨T, hhalt_T, hout_T⟩, runsInTime_of_halted hhalt_T, ?_⟩
  exact runsInSpace_of_halted (s := trackCount Symbol * (T + 1)) hhalt_T
    (MultiTapeNTM.RunPath.space_le_mul_time_add_one (.ofDeterministic _ _ T))

end ToMultiTape

/-! ### Section 2: Quadratic-time simulation of `MultiTapeTM k Bool State` on `SingleTapeTM` -/

section OfMultiTape

/-- Input-track content of a simulated multi-track single-tape cell. -/
inductive InTrack where
  | leftEnd
  | bit (b : Bool)
  | rightEnd
  | outside
  deriving DecidableEq, Fintype

/-- Read the input tape symbol encoded by an `InTrack` marker. -/
private def InTrack.toOption : InTrack → Option Bool
  | .bit b => some b
  | _ => none

/-- Multi-track tape alphabet for simulating a `k`-work-tape binary `MultiTapeTM` on a single
tape. -/
inductive SimSym (k : ℕ) where
  | raw (b : Bool)
  | leftWall
  | rightWall
  | cell (inTrack : InTrack) (inHead : Bool) (work : Fin k → Option Bool × Bool)
  | ans (b : Bool)
  deriving DecidableEq

instance (k : ℕ) : Inhabited (SimSym k) := ⟨.raw false⟩

instance (k : ℕ) : Fintype (SimSym k) :=
  let e : SimSym k ≃
      Bool ⊕ Unit ⊕ Unit ⊕ (InTrack × Bool × (Fin k → Option Bool × Bool)) ⊕ Bool :=
    { toFun := fun
        | .raw b => .inl b
        | .leftWall => .inr (.inl ())
        | .rightWall => .inr (.inr (.inl ()))
        | .cell t h w => .inr (.inr (.inr (.inl (t, h, w))))
        | .ans b => .inr (.inr (.inr (.inr b)))
      invFun := fun
        | .inl b => .raw b
        | .inr (.inl ()) => .leftWall
        | .inr (.inr (.inl ())) => .rightWall
        | .inr (.inr (.inr (.inl (t, h, w)))) => .cell t h w
        | .inr (.inr (.inr (.inr b))) => .ans b
      left_inv := fun s => by cases s <;> rfl
      right_inv := fun s => by rcases s with _ | ⟨⟩ | ⟨⟩ | ⟨_, _, _⟩ | _ <;> rfl }
  Fintype.ofEquiv _ e.symm

/-- Blank multi-track cell outside the input region with no heads present. -/
private def blankCell (k : ℕ) : SimSym k :=
  .cell .outside false (fun _ => (none, false))

/-- Control states of `ofMultiTapeTM`. -/
private inductive SimState (k : ℕ) (State : Type) where
  | setupStart
  | setupRight
  | setupRightWall
  | setupLeftSeek
  | setupLeftWall
  | scanRight (q : State) (ov : OutView) (inSym : Option Bool) (workSyms : Fin k → Option Bool)
  | expandRight (act : Action k Bool State) (ov : OutView)
  | updateLeft (act : Action k Bool State) (ov : OutView) (pendIn : Bool) (pendWork : Fin k → Bool)
  | expandLeft (act : Action k Bool State) (ov : OutView)
  | shiftRight (act : Action k Bool State) (ov : OutView) (pendIn : Bool) (pendWork : Fin k → Bool)
  | rewindLeft (next : Option State) (ov : OutView)
  | writeAns (b : Bool)

/-- `Fintype` instance on `SimState k State` when `State` is finite. -/
@[instance_reducible]
private def instFintypeSimState (k : ℕ) (State : Type) [Fintype State] :
    Fintype (SimState k State) :=
  letI : Fintype (Action k Bool State) :=
    Fintype.ofEquiv _
      (Turing.MultiTapeNTM.ConfigurationGraph.actionEquiv (k := k) (State := State)).symm
  let e : SimState k State ≃
      (Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit) ⊕
      (State × OutView × Option Bool × (Fin k → Option Bool)) ⊕
      (Action k Bool State × OutView) ⊕
      (Action k Bool State × OutView × Bool × (Fin k → Bool)) ⊕
      (Action k Bool State × OutView) ⊕
      (Action k Bool State × OutView × Bool × (Fin k → Bool)) ⊕
      (Option State × OutView) ⊕
      Bool :=
    { toFun := fun
        | .setupStart => .inl (.inl ())
        | .setupRight => .inl (.inr (.inl ()))
        | .setupRightWall => .inl (.inr (.inr (.inl ())))
        | .setupLeftSeek => .inl (.inr (.inr (.inr (.inl ()))))
        | .setupLeftWall => .inl (.inr (.inr (.inr (.inr ()))))
        | .scanRight q ov s ws => .inr (.inl (q, ov, s, ws))
        | .expandRight a ov => .inr (.inr (.inl (a, ov)))
        | .updateLeft a ov pi pw => .inr (.inr (.inr (.inl (a, ov, pi, pw))))
        | .expandLeft a ov => .inr (.inr (.inr (.inr (.inl (a, ov)))))
        | .shiftRight a ov pi pw => .inr (.inr (.inr (.inr (.inr (.inl (a, ov, pi, pw))))))
        | .rewindLeft n ov => .inr (.inr (.inr (.inr (.inr (.inr (.inl (n, ov)))))))
        | .writeAns b => .inr (.inr (.inr (.inr (.inr (.inr (.inr b))))))
      invFun := fun
        | .inl (.inl ()) => .setupStart
        | .inl (.inr (.inl ())) => .setupRight
        | .inl (.inr (.inr (.inl ()))) => .setupRightWall
        | .inl (.inr (.inr (.inr (.inl ())))) => .setupLeftSeek
        | .inl (.inr (.inr (.inr (.inr ())))) => .setupLeftWall
        | .inr (.inl (q, ov, s, ws)) => .scanRight q ov s ws
        | .inr (.inr (.inl (a, ov))) => .expandRight a ov
        | .inr (.inr (.inr (.inl (a, ov, pi, pw)))) => .updateLeft a ov pi pw
        | .inr (.inr (.inr (.inr (.inl (a, ov))))) => .expandLeft a ov
        | .inr (.inr (.inr (.inr (.inr (.inl (a, ov, pi, pw)))))) => .shiftRight a ov pi pw
        | .inr (.inr (.inr (.inr (.inr (.inr (.inl (n, ov))))))) => .rewindLeft n ov
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr b)))))) => .writeAns b
      left_inv := fun s => by cases s <;> rfl
      right_inv := fun s => by
        rcases s with (⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩) | ⟨_, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _⟩ |
          ⟨_, _, _, _⟩ | ⟨_, _⟩ | _ <;> rfl }
  Fintype.ofEquiv _ e.symm

/-- Single-tape transition function simulating `tm : MultiTapeTM k Bool State` in `O((n + T)²)`
steps via four monotone sweeps per simulated step. -/
noncomputable def ofMultiTapeTM {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) : SingleTapeTM (SimSym k) where
  State := SimState k State
  stateFintype := instFintypeSimState k State
  q₀ := .setupStart
  tr q sym :=
    match q with
    | .setupStart =>
      match sym with
      | some (.raw b) =>
        (⟨some (.cell (.bit b) true (fun _ => (none, true))), some .right⟩, some .setupRight)
      | _ =>
        (⟨some (.cell .rightEnd true (fun _ => (none, true))), some .right⟩, some .setupRightWall)
    | .setupRight =>
      match sym with
      | some (.raw b) =>
        (⟨some (.cell (.bit b) false (fun _ => (none, false))), some .right⟩, some .setupRight)
      | _ =>
        (⟨some (.cell .rightEnd false (fun _ => (none, false))), some .right⟩, some .setupRightWall)
    | .setupRightWall =>
      (⟨some .rightWall, some .left⟩, some .setupLeftSeek)
    | .setupLeftSeek =>
      match sym with
      | some c@(.cell _ _ _) => (⟨some c, some .left⟩, some .setupLeftSeek)
      | _ =>
        (⟨some (.cell .leftEnd false (fun _ => (none, false))), some .left⟩, some .setupLeftWall)
    | .setupLeftWall =>
      (⟨some .leftWall, some .right⟩, some (.scanRight tm.q₀ .empty none (fun _ => none)))
    | .scanRight s ov inSym workSyms =>
      match sym with
      | some (.cell trk inH work) =>
        let inSym' := if inH then trk.toOption else inSym
        let workSyms' := fun j => if (work j).2 then (work j).1 else workSyms j
        (⟨some (.cell trk inH work), some .right⟩, some (.scanRight s ov inSym' workSyms'))
      | _ =>
        let act := tm.tr s inSym workSyms
        let ov' := ov.push act.output
        (⟨some (blankCell k), some .right⟩, some (.expandRight act ov'))
    | .expandRight act ov =>
      (⟨some .rightWall, some .left⟩, some (.updateLeft act ov false (fun _ => false)))
    | .updateLeft act ov pendIn pendWork =>
      match sym with
      | some (.cell trk inH work) =>
        let leaveIn := inH && (act.inputTape == .neg) && (trk != .leftEnd)
        let inH' := (inH && !leaveIn) || pendIn
        let leaveW := fun j => (work j).2 && ((act.workTapes j).2 == .neg)
        let work' := fun j =>
          let sym' := if (work j).2 then (act.workTapes j).1.getD (work j).1 else (work j).1
          let h' := ((work j).2 && !(leaveW j)) || pendWork j
          (sym', h')
        (⟨some (.cell trk inH' work'), some .left⟩, some (.updateLeft act ov leaveIn leaveW))
      | _ =>
        (⟨some (.cell .outside pendIn (fun j => (none, pendWork j))), some .left⟩,
          some (.expandLeft act ov))
    | .expandLeft act ov =>
      (⟨some .leftWall, some .right⟩, some (.shiftRight act ov false (fun _ => false)))
    | .shiftRight act ov pendIn pendWork =>
      match sym with
      | some (.cell trk inH work) =>
        let leaveIn := inH && (act.inputTape == .pos) && (trk != .rightEnd)
        let inH' := (inH && !leaveIn) || pendIn
        let leaveW := fun j => (work j).2 && ((act.workTapes j).2 == .pos)
        let work' := fun j =>
          let h' := ((work j).2 && !(leaveW j)) || pendWork j
          ((work j).1, h')
        (⟨some (.cell trk inH' work'), some .right⟩, some (.shiftRight act ov leaveIn leaveW))
      | _ =>
        (⟨some .rightWall, some .left⟩, some (SimState.rewindLeft act.state ov))
    | .rewindLeft next ov =>
      match sym with
      | some c@(.cell _ _ _) => (⟨some c, some .left⟩, some (.rewindLeft next ov))
      | _ =>
        let nxt := match next with
          | some q' => some (.scanRight q' ov none (fun _ => none))
          | none => some (.writeAns (ov == OutView.one true))
        (⟨some .leftWall, some .right⟩, nxt)
    | .writeAns b =>
      (⟨some (.ans b), none⟩, none)

/-! #### Invariant and sweep lemmas for `ofMultiTapeTM` -/

private lemma absCfg_mk_eq {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]
    {tm : SingleTapeTM Symbol} {s₁ s₂ : Option tm.State} {p₁ p₂ : ℤ} {c₁ c₂ : ℤ → Option Symbol}
    (h1 : s₁ = s₂) (h2 : p₁ = p₂) (h3 : c₁ = c₂) :
    (⟨s₁, p₁, c₁⟩ : tm.AbsCfg) = ⟨s₂, p₂, c₂⟩ := by
  subst h1; subst h2; subst h3; rfl

/-- Canonical `InTrack` at coordinate `p : ℤ` for input word `x : List Bool`. -/
private def inTrackOf (x : List Bool) (p : ℤ) : InTrack :=
  if p = -1 then .leftEnd
  else if h : 0 ≤ p ∧ p < x.length then .bit (x[p.toNat]'(by omega))
  else if p = x.length then .rightEnd
  else .outside

private theorem inTrackOf_toOption (x : List Bool) (j : Fin (x.length + 2)) :
    (inTrackOf x ((j.val : ℤ) - 1)).toOption = inputAt x j.val := by
  unfold inTrackOf
  rcases hj : j.val with _ | q
  · simp [InTrack.toOption]
  · have hne : ((q + 1 : ℕ) : ℤ) - 1 ≠ -1 := by omega
    rw [ite_eq_right hne]
    by_cases hq : q < x.length
    · have hcond : 0 ≤ ((q + 1 : ℕ) : ℤ) - 1 ∧ ((q + 1 : ℕ) : ℤ) - 1 < x.length := by omega
      rw [dite_eq_left hcond]
      simp [InTrack.toOption, List.getElem?_eq_getElem hq]
    · have hcond : ¬ (0 ≤ ((q + 1 : ℕ) : ℤ) - 1 ∧ ((q + 1 : ℕ) : ℤ) - 1 < x.length) := by omega
      rw [dite_eq_right hcond]
      have hqeq : ((q + 1 : ℕ) : ℤ) - 1 = x.length := by have := j.isLt; omega
      have hle : x.length ≤ q := by omega
      rw [ite_eq_left hqeq]
      simp [InTrack.toOption, List.getElem?_eq_none hle]

/-- The simulated multi-track tape encoding `cfg` on active window `[L, R]`. -/
private def simTape {k : ℕ} {State : Type} {x : List Bool}
    (cfg : _root_.Turing.Cfg k Bool State x) (L R : ℤ) (p : ℤ) : Option (SimSym k) :=
  if p = L - 1 then some .leftWall
  else if p = R + 1 then some .rightWall
  else if L ≤ p ∧ p ≤ R then
    some (.cell (inTrackOf x p) (decide (p = (cfg.inputPos.val : ℤ) - 1))
      fun j => (cfg.workTapes j p, decide (p = cfg.workTapePos j)))
  else none

/-- Window invariant for `simTape cfg L R`: all input cells `[-1, |x|]` and all active heads
lie inside `[L, R]`, and work tapes are blank outside `[L, R]`. -/
private structure WindowInv {k : ℕ} {State : Type} {x : List Bool}
    (cfg : _root_.Turing.Cfg k Bool State x) (L R : ℤ) : Prop where
  le_left : L ≤ -1
  right_ge : (x.length : ℤ) ≤ R
  work_lo : ∀ j, L ≤ cfg.workTapePos j
  work_hi : ∀ j, cfg.workTapePos j ≤ R
  work_blank : ∀ j p, p < L ∨ R < p → cfg.workTapes j p = none

private theorem WindowInv.inPos_lo {k : ℕ} {State : Type} {x : List Bool}
    {cfg : _root_.Turing.Cfg k Bool State x} {L R : ℤ} (h : WindowInv cfg L R) :
    L ≤ (cfg.inputPos.val : ℤ) - 1 := by
  have := h.le_left; omega

private theorem WindowInv.inPos_hi {k : ℕ} {State : Type} {x : List Bool}
    {cfg : _root_.Turing.Cfg k Bool State x} {L R : ℤ} (h : WindowInv cfg L R) :
    (cfg.inputPos.val : ℤ) - 1 ≤ R := by
  have := h.right_ge; have := cfg.inputPos.isLt; omega

private theorem WindowInv.step {k : ℕ} {State : Type} {x : List Bool}
    {tm : MultiTapeTM k Bool State} {cfg : _root_.Turing.Cfg k Bool State x} {L R : ℤ}
    (h : WindowInv cfg L R) : WindowInv (tm.step cfg) (L - 1) (R + 1) := by
  have hL := h.le_left
  have hR := h.right_ge
  rcases hq : cfg.state with _ | q
  · have hfix : tm.step cfg = cfg := by
      simpa only [runFrom, Function.iterate_one, Function.iterate_zero, id_eq] using
        runFrom_eq_of_halt tm cfg (Nat.zero_le 1) hq
    rw [hfix]
    exact ⟨by omega, by omega,
      fun j => by have := h.work_lo j; omega,
      fun j => by have := h.work_hi j; omega,
      fun j p hp => h.work_blank j p (by omega)⟩
  · rw [step_of_state hq]
    set act := tm.tr q cfg.inputSymbol cfg.workTapeSymbols
    refine ⟨by omega, by omega, fun j => ?_, fun j => ?_, fun j p hp => ?_⟩
    · have h1 := abs_le.mp (workTapePos_apply_le act cfg j)
      have h2 := h.work_lo j
      omega
    · have h1 := abs_le.mp (workTapePos_apply_le act cfg j)
      have h2 := h.work_hi j
      omega
    · simp only [Action.apply]
      have hne : p ≠ cfg.workTapePos j := by
        have h1 := h.work_lo j
        have h2 := h.work_hi j
        omega
      cases (act.workTapes j).1 with
      | none => exact h.work_blank j p (by omega)
      | some _ =>
        dsimp only
        rw [Function.update_of_ne hne]
        exact h.work_blank j p (by omega)

private theorem inTrackOf_outside {x : List Bool} {p : ℤ} (hp : p < -1 ∨ (x.length : ℤ) < p) :
    inTrackOf x p = .outside := by
  unfold inTrackOf
  rw [ite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right (by omega)]

/-- Generic monotone sweep across `n` cells stepping by `δ ∈ {-1, 1}`, updating each visited cell
from `oldTape` to `newTape` and advancing state `st d` to `st (d + 1)`. Shared by `run_setup`,
`run_scanRight`, `run_updateLeft`, `run_shiftRight`, and `run_rewindLeft`. -/
private theorem run_sweep_update {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (right : Bool)
    (p₀ : ℤ) (st : ℕ → SimState k State) (oldTape newTape : ℤ → Option (SimSym k)) (n : ℕ)
    (hstep : ∀ d < n,
      let pos := if right then p₀ + d else p₀ - d
      (ofMultiTapeTM tm).tr (st d) (oldTape pos) =
        (⟨newTape pos, some (if right then .right else .left)⟩, some (st (d + 1)))) :
    ∀ d ≤ n,
      (⟨some (st 0), p₀, oldTape⟩ : (ofMultiTapeTM tm).AbsCfg).run d =
        ⟨some (st d), if right then p₀ + d else p₀ - d, fun q =>
          if (if right then p₀ ≤ q ∧ q < p₀ + d else p₀ - d < q ∧ q ≤ p₀) then newTape q
          else oldTape q⟩ := by
  intro d
  induction d with
  | zero =>
    intro _
    simp only [AbsCfg.run, Function.iterate_zero, id_eq, Nat.cast_zero, add_zero, sub_zero,
      ite_self]
    refine absCfg_mk_eq rfl rfl (funext fun q => ?_)
    cases right <;> simp
  | succ d ih =>
    intro hd
    rw [AbsCfg.run_add _ d 1, ih (by omega), show AbsCfg.run _ 1 = AbsCfg.next _ from rfl]
    set p := if right then p₀ + d else p₀ - d
    have hnot : ¬ (if right then p₀ ≤ p ∧ p < p₀ + d else p₀ - d < p ∧ p ≤ p₀) := by
      cases right <;> simp [p]
    have hmove : p + moveShift (some (if right then .right else .left)) =
        if right then p₀ + (d + 1 : ℕ) else p₀ - (d + 1 : ℕ) := by
      cases right <;> simp [p, moveShift] <;> omega
    have hst := hstep d (by omega)
    dsimp only at hst
    simp only [AbsCfg.next, hnot, ↓reduceIte]
    rw [hst]
    refine absCfg_mk_eq rfl hmove (funext fun q => ?_)
    rw [Function.update_apply]
    cases right <;> by_cases hqp : q = p
    · subst hqp
      simp [p]
    · rw [ite_eq_right hqp]
      simp only [p, Bool.false_eq_true, ↓reduceIte] at hqp ⊢
      split_ifs <;> first | rfl | omega
    · subst hqp
      simp [p]
    · rw [ite_eq_right hqp]
      simp only [p, ↓reduceIte] at hqp ⊢
      split_ifs <;> first | rfl | omega

/-- Generic left sweep over `.cell` symbols preserving the tape, shared by `setupLeftSeek` and
`rewindLeft`. -/
private theorem run_cell_sweepLeft {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (q : SimState k State)
    (hq : ∀ t h w, (ofMultiTapeTM tm).tr q (some (.cell t h w)) =
      (⟨some (.cell t h w), some .left⟩, some q))
    (cells : ℤ → Option (SimSym k)) (p₀ : ℤ) (n : ℕ)
    (hc : ∀ d < n, ∃ t h w, cells (p₀ - d) = some (.cell t h w)) :
    ∀ d ≤ n, (⟨some q, p₀, cells⟩ : (ofMultiTapeTM tm).AbsCfg).run d =
      ⟨some q, p₀ - d, cells⟩ := by
  intro d hd
  have h := run_sweep_update tm false p₀ (fun _ => q) cells cells n (fun i hi => by
    obtain ⟨t, h, w, hcell⟩ := hc i hi
    simpa [hcell] using hq t h w) d hd
  simpa using h

/-- Partial tape after converting the first `d` raw input symbols during setup. -/
private def afterSetup (k : ℕ) (x : List Bool) (d : ℕ) (p : ℤ) : Option (SimSym k) :=
  if h1 : 0 ≤ p ∧ p < d then
    some (.cell (inTrackOf x p) (decide (p = 0)) (fun _ => (none, decide (p = 0))))
  else if h2 : d ≤ p ∧ p < x.length then
    some (.raw (x[p.toNat]'(by omega)))
  else none

/-- Tail of setup from `setupRightWall` at `|x| + 1` through `setupLeftSeek` and `setupLeftWall`
to `scanRight` at `-1` (used in both empty and nonempty input branches). -/
private theorem run_setup_finish {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (x : List Bool) (cells : ℤ → Option (SimSym k))
    (hcells_eq : ∀ p : ℤ, p ≠ -2 → p ≠ -1 → p ≠ x.length + 1 →
      cells p = simTape (tm.initCfg x) (-1) x.length p)
    (hneg1 : cells (-1) = none) :
    (⟨some SimState.setupRightWall, (x.length : ℤ) + 1, cells⟩ :
        (ofMultiTapeTM tm).AbsCfg).run (x.length + 4) =
      ⟨some (SimState.scanRight tm.q₀ .empty none (fun _ => none)), -1,
        simTape (tm.initCfg x) (-1) x.length⟩ := by
  set M := ofMultiTapeTM tm
  let cells₁ := Function.update cells ((x.length : ℤ) + 1) (some .rightWall)
  have hstep_rw : (⟨some SimState.setupRightWall, (x.length : ℤ) + 1, cells⟩ : M.AbsCfg).run 1 =
      ⟨some SimState.setupLeftSeek, (x.length : ℤ), cells₁⟩ := by
    simp only [AbsCfg.run, Function.iterate_one, AbsCfg.next, M, ofMultiTapeTM, moveShift]
    exact absCfg_mk_eq rfl (by omega) rfl
  have hc₁ (d : ℕ) (hd : d < x.length + 1) :
      ∃ t h w, cells₁ ((x.length : ℤ) - d) = some (.cell t h w) := by
    set p : ℤ := (x.length : ℤ) - d
    have hne1 : p ≠ (x.length : ℤ) + 1 := by omega
    rw [show cells₁ p = cells p from Function.update_of_ne hne1 _ _,
      hcells_eq p (by omega) (by omega) hne1]
    simp only [simTape, show p ≠ -1 - 1 by omega, hne1, show -1 ≤ p ∧ p ≤ (x.length : ℤ) by omega,
      ↓reduceIte]
    exact ⟨_, _, _, rfl⟩
  rw [show x.length + 4 = 1 + ((x.length + 1) + (1 + 1)) by omega,
    AbsCfg.run_add, hstep_rw, AbsCfg.run_add,
    run_cell_sweepLeft tm .setupLeftSeek (fun _ _ _ => rfl) cells₁ _ (x.length + 1) hc₁ _ le_rfl]
  have hpos_m1 : (x.length : ℤ) - (x.length + 1 : ℕ) = -1 := by omega
  rw [hpos_m1, AbsCfg.run_add]
  have hc₁_m1 : cells₁ (-1) = none := by
    rw [show cells₁ (-1) = cells (-1) from Function.update_of_ne (by omega) _ _, hneg1]
  simp only [AbsCfg.run, Function.iterate_one, AbsCfg.next, ofMultiTapeTM, hc₁_m1, moveShift]
  refine absCfg_mk_eq rfl (by omega) (funext fun p => ?_)
  simp only [Function.update_apply, cells₁, simTape]
  by_cases hm2 : p = -1 - 1
  · subst hm2
    simp
  · by_cases hm1 : p = -1
    · subst hm1
      simp [inTrackOf, MultiTapeNTM.initCfg, Cfg.init, show (-1 : ℤ) ≠ x.length + 1 by omega]
    · by_cases hr : p = (x.length : ℤ) + 1
      · subst hr
        simp [show (x.length : ℤ) + 1 ≠ -1 by omega]
      · rw [ite_eq_right (by omega), ite_eq_right hm1, ite_eq_right hr, hcells_eq p hm2 hm1 hr]
        rfl

/-- Setup phase: from `absInit (x.map .raw)` in `2 * x.length + 5` steps we reach `scanRight` at
`pos = -1` with `simTape (tm.initCfg x) (-1) x.length`. -/
private theorem run_setup {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (x : List Bool) :
    ((ofMultiTapeTM tm).absInit (x.map SimSym.raw)).run (2 * x.length + 5) =
      ⟨some (.scanRight tm.q₀ .empty none (fun _ => none)), -1,
        simTape (tm.initCfg x) (-1) x.length⟩ := by
  set M := ofMultiTapeTM tm
  have hinit_cells (p : ℤ) : (M.absInit (x.map SimSym.raw)).cells p = afterSetup k x 0 p := by
    simp only [absInit, BiTape.read_mk₁, afterSetup]
    by_cases h1 : 0 ≤ p
    · rw [ite_eq_left h1, dite_eq_right (by omega)]
      by_cases h2 : p < x.length
      · rw [dite_eq_left ⟨h1, h2⟩, List.getElem?_map,
          List.getElem?_eq_getElem (by omega : p.toNat < x.length), Option.map_some]
      · rw [dite_eq_right (by omega), List.getElem?_eq_none (by simp; omega)]
    · rw [ite_eq_right h1, dite_eq_right (by omega), dite_eq_right (by omega)]
  by_cases hx : x.length = 0
  · rw [show 2 * x.length + 5 = 1 + (x.length + 4) by omega, AbsCfg.run_add]
    have hc0 : (M.absInit (x.map SimSym.raw)).cells 0 = none := by
      rw [hinit_cells]; simp [afterSetup, hx]
    have hstep0 : (M.absInit (x.map SimSym.raw)).run 1 =
        ⟨some SimState.setupRightWall, (x.length : ℤ) + 1,
          Function.update (M.absInit (x.map SimSym.raw)).cells 0
            (some (.cell .rightEnd true (fun _ => (none, true))))⟩ := by
      rw [show AbsCfg.run _ 1 = AbsCfg.next _ from rfl]
      simp only [AbsCfg.next, absInit, M, ofMultiTapeTM, show (BiTape.mk₁ _).read 0 = none from hc0,
        moveShift]
      exact absCfg_mk_eq rfl (by omega) rfl
    rw [hstep0]
    refine run_setup_finish tm x _ (fun p hm2 hm1 hr => ?_)
      (by rw [Function.update_of_ne (by omega), hinit_cells]; simp [afterSetup])
    rw [Function.update_apply]
    split_ifs with hp0
    · subst hp0
      simp [simTape, inTrackOf, hx, MultiTapeNTM.initCfg, Cfg.init]
    · rw [hinit_cells]
      dsimp only [afterSetup, simTape]
      rw [dite_eq_right (by omega), dite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · have hx1 : 1 ≤ x.length := by omega
    have hstep_cell (d : ℕ) (hd : d < x.length) (p : ℤ) :
        Function.update (afterSetup k x d) (d : ℤ)
          (some (.cell (.bit (x[d]'hd)) (decide (d = 0)) (fun _ => (none, decide (d = 0))))) p =
          afterSetup k x (d + 1) p := by
      rw [Function.update_apply]
      by_cases hpd : p = d
      · subst hpd
        simp [afterSetup, inTrackOf, hd, show (d : ℤ) ≠ -1 by omega, show (0 : ℤ) ≤ d by omega]
      · rw [ite_eq_right hpd]
        unfold afterSetup
        split_ifs <;> first | rfl | omega
    have hloop : ∀ (d : ℕ), d ≤ x.length → 1 ≤ d →
        (M.absInit (x.map SimSym.raw)).run d =
          ⟨some SimState.setupRight, (d : ℤ), afterSetup k x d⟩ := by
      intro d
      induction d with
      | zero => intro _ h; omega
      | succ d ih =>
        intro hd _
        have hraw : afterSetup k x d (d : ℤ) = some (.raw (x[d]'(by omega))) := by
          simp [afterSetup, show (d : ℤ) < x.length by omega]
        cases d with
        | zero =>
          rw [show AbsCfg.run _ 1 = AbsCfg.next _ from rfl]
          simp only [AbsCfg.next, absInit, M, ofMultiTapeTM,
            show (BiTape.mk₁ (x.map (SimSym.raw (k := k)))).read 0 = some (.raw (x[0]'(by omega)))
              from (hinit_cells 0).trans hraw, moveShift]
          refine absCfg_mk_eq rfl (by omega) (funext fun p => ?_)
          change Function.update (M.absInit (x.map SimSym.raw)).cells 0 _ p = afterSetup k x 1 p
          rw [show (M.absInit (x.map SimSym.raw)).cells = afterSetup k x 0 from funext hinit_cells]
          simpa using hstep_cell 0 (by omega) p
        | succ d =>
          rw [AbsCfg.run_add _ (d + 1) 1, ih (by omega) (by omega),
            show AbsCfg.run _ 1 = AbsCfg.next _ from rfl]
          simp only [AbsCfg.next, M, ofMultiTapeTM, hraw, moveShift]
          exact absCfg_mk_eq rfl (by omega) (funext fun p => by simpa using hstep_cell (d + 1) hd p)
    rw [show 2 * x.length + 5 = x.length + (1 + (x.length + 4)) by omega,
      AbsCfg.run_add, hloop x.length le_rfl hx1, AbsCfg.run_add]
    have hcn : afterSetup k x x.length x.length = none := by simp [afterSetup]
    simp only [AbsCfg.run, Function.iterate_one, AbsCfg.next, M, ofMultiTapeTM, hcn, moveShift]
    refine run_setup_finish tm x _ (fun p hm2 hm1 hr => ?_)
      (by rw [Function.update_of_ne (by omega)]; simp [afterSetup])
    rw [Function.update_apply]
    by_cases hpn : p = x.length
    · subst hpn
      have hxne : x ≠ [] := List.ne_nil_of_length_pos hx1
      have h1mod : 1 % (x.length + 2) = 1 := Nat.mod_eq_of_lt (by omega)
      simp [simTape, inTrackOf, hxne, MultiTapeNTM.initCfg, Cfg.init, h1mod,
        show (x.length : ℤ) ≠ -1 by omega, show (-1 : ℤ) ≤ x.length by omega]
    · rw [ite_eq_right hpn]
      have hpos : (((tm.initCfg x).inputPos.val : ℤ) - 1) = 0 := by
        have hval : (1 : Fin (x.length + 2)).val = 1 :=
          (Fin.val_one' _).trans (Nat.mod_eq_of_lt (by omega))
        change ((1 : Fin (x.length + 2)).val : ℤ) - 1 = 0
        omega
      simp only [afterSetup, simTape, show p ≠ -1 - 1 by omega, hr, ↓reduceIte]
      by_cases h0 : 0 ≤ p ∧ p < x.length
      · rw [dite_eq_left h0, ite_eq_left (by omega : -1 ≤ p ∧ p ≤ (x.length : ℤ)), hpos]
        rfl
      · simp [h0, show ¬ (-1 ≤ p ∧ p ≤ (x.length : ℤ)) by omega,
          show ¬ ((x.length : ℤ) ≤ p ∧ p < x.length) by omega]

/-- Sweep 1 (`scanRight` + `expandRight`): scans `[L, R]` to collect `cfg.inputSymbol` and
`cfg.workTapeSymbols`, expands `rightWall` from `R + 1` to `R + 2`, and enters `updateLeft` at
`R + 1` in `(R - L + 1).toNat + 2` steps. -/
private theorem run_scanRight {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) {x : List Bool} {cfg : _root_.Turing.Cfg k Bool State x}
    (q : State) (ov : OutView) {L R : ℤ} (hW : WindowInv cfg L R) :
    let M := ofMultiTapeTM tm
    let W := (R - L + 1).toNat
    let act := tm.tr q cfg.inputSymbol cfg.workTapeSymbols
    (⟨some (SimState.scanRight q ov none (fun _ => none)), L, simTape cfg L R⟩ : M.AbsCfg).run
        (W + 2) =
      ⟨some (SimState.updateLeft act (ov.push act.output) false (fun _ => false)), R + 1,
        Function.update (Function.update (simTape cfg L R) (R + 1) (some (blankCell k)))
          (R + 2) (some .rightWall)⟩ := by
  intro M W act
  have hLR : L ≤ R := by
    have := hW.le_left
    have := hW.right_ge
    omega
  have hloop : ∀ (d : ℕ), d ≤ W →
      (⟨some (SimState.scanRight q ov none (fun _ => none)), L, simTape cfg L R⟩ : M.AbsCfg).run d =
        ⟨some (SimState.scanRight q ov
            (if (cfg.inputPos.val : ℤ) - 1 < L + d then cfg.inputSymbol else none)
            (fun j => if cfg.workTapePos j < L + d then cfg.workTapeSymbols j else none)),
          L + d, simTape cfg L R⟩ := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [AbsCfg.run, Function.iterate_zero, id_eq, Nat.cast_zero, add_zero]
      have h1 : ¬ (cfg.inputPos.val : ℤ) - 1 < L := by
        have := hW.inPos_lo
        omega
      have h2 (j : Fin k) : ¬ cfg.workTapePos j < L := by
        have := hW.work_lo j
        omega
      simp [h1, h2]
    | succ d ih =>
      intro hd
      rw [AbsCfg.run_add _ d 1, ih (by omega), show AbsCfg.run _ 1 = AbsCfg.next _ from rfl]
      have hcell : simTape cfg L R (L + d) =
          some (.cell (inTrackOf x (L + d)) (decide (L + d = (cfg.inputPos.val : ℤ) - 1))
            fun j => (cfg.workTapes j (L + d), decide (L + d = cfg.workTapePos j))) := by
        simp [simTape, show L ≤ L + d by omega, show L + d ≤ R by omega,
          show L + d ≠ L - 1 by omega, show L + d ≠ R + 1 by omega]
      simp only [AbsCfg.next, M, ofMultiTapeTM, hcell, moveShift]
      refine absCfg_mk_eq ?_ (by omega) (Function.update_eq_self_iff.2 hcell.symm)
      congr 2
      · by_cases heq : L + d = (cfg.inputPos.val : ℤ) - 1
        · rw [ite_eq_left (decide_eq_true heq), ite_eq_left (by omega), heq, inTrackOf_toOption,
            Cfg.inputSymbol_eq_inputAt]
        · rw [ite_eq_right (by simpa using heq)]
          split_ifs <;> first | rfl | omega
      · funext j
        by_cases heq : L + d = cfg.workTapePos j
        · rw [ite_eq_left (decide_eq_true heq), ite_eq_left (by omega), heq]
          rfl
        · rw [ite_eq_right (by simpa using heq)]
          split_ifs <;> first | rfl | omega
  rw [show W + 2 = W + (1 + 1) by omega, AbsCfg.run_add, hloop W le_rfl, AbsCfg.run_add]
  have hLW : L + W = R + 1 := by omega
  have hinAll : (cfg.inputPos.val : ℤ) - 1 < L + W := by
    have := hW.inPos_hi
    omega
  have hwAll (j : Fin k) : cfg.workTapePos j < L + W := by
    have := hW.work_hi j
    omega
  simp only [hinAll, hwAll, ↓reduceIte]
  rw [hLW]
  have hwall : simTape cfg L R (R + 1) = some .rightWall := by
    simp [simTape, show R + 1 ≠ L - 1 by omega]
  simp only [AbsCfg.run, Function.iterate_one, AbsCfg.next, M, ofMultiTapeTM, hwall, moveShift]
  refine absCfg_mk_eq rfl (by omega) ?_
  rw [show R + 1 + 1 = R + 2 by omega]

/-- Closed form for `((moveInputPos pos d).val : ℤ) - 1` by sign case. -/
private lemma val_moveInputPos_sub_one {n : ℕ} (pos : Fin (n + 2)) (d : SignType) :
    ((moveInputPos pos d).val : ℤ) - 1 =
      match d with
      | .zero => (pos.val : ℤ) - 1
      | .neg => if pos.val = 0 then -1 else (pos.val : ℤ) - 2
      | .pos => if pos.val = n + 1 then (n : ℤ) else (pos.val : ℤ) := by
  rw [val_moveInputPos_eq_moveInputPosNat]
  have hlt := pos.isLt
  cases d with
  | zero => simp only [moveInputPosNat, SignType.zero_eq_zero, SignType.coe_zero]; omega
  | neg =>
    simp only [moveInputPosNat, SignType.neg_eq_neg_one, SignType.coe_neg_one]
    split_ifs <;> omega
  | pos =>
    simp only [moveInputPosNat, SignType.pos_eq_one, SignType.coe_one]
    split_ifs <;> omega

/-- Generic one-cell head-shift identity for monotone sweeps shifting a head by `δ` under `c`. -/
private theorem head_shift_eq (p pos δ : ℤ) (c : Bool) :
    let cur := decide (p = pos)
    let leave := cur && c
    let pend := decide (p - δ = pos) && c
    ((cur && !leave) || pend) = decide (p = if c then pos + δ else pos) := by
  cases c <;> simp [sub_eq_iff_eq_add]

private theorem inTrackOf_ne_leftEnd (x : List Bool) (p : ℤ) :
    (inTrackOf x p != .leftEnd) = decide (p ≠ -1) := by
  unfold inTrackOf
  by_cases h1 : p = -1
  · simp [h1]
  · rw [ite_eq_right h1]
    split_ifs <;> simp [h1]

private theorem inTrackOf_ne_rightEnd (x : List Bool) (p : ℤ) :
    (inTrackOf x p != .rightEnd) = decide (p ≠ x.length) := by
  unfold inTrackOf
  by_cases h1 : p = -1
  · simp [h1, show (-1 : ℤ) ≠ x.length by omega]
  · rw [ite_eq_right h1]
    by_cases h2 : 0 ≤ p ∧ p < x.length
    · simp [h2, show p ≠ x.length by omega]
    · rw [dite_eq_right h2]
      by_cases h3 : p = x.length <;> simp [h3]

/-- Input head position after Sweep 2 (`updateLeft`). -/
private def midInPos {k : ℕ} {State : Type} {x : List Bool}
    (cfg : _root_.Turing.Cfg k Bool State x) (act : Action k Bool State) : ℤ :=
  if act.inputTape == .neg then ((moveInputPos cfg.inputPos .neg).val : ℤ) - 1
  else (cfg.inputPos.val : ℤ) - 1

/-- Work head position after Sweep 2 (`updateLeft`). -/
private def midWorkPos {k : ℕ} {State : Type} {x : List Bool}
    (cfg : _root_.Turing.Cfg k Bool State x) (act : Action k Bool State) (j : Fin k) : ℤ :=
  if (act.workTapes j).2 == .neg then cfg.workTapePos j - 1
  else cfg.workTapePos j

private theorem midInPos_eq_shift {k : ℕ} {State : Type} {x : List Bool}
    (cfg : _root_.Turing.Cfg k Bool State x) (act : Action k Bool State) :
    (if (act.inputTape == .neg) && decide (cfg.inputPos.val ≠ 0) then
        (cfg.inputPos.val : ℤ) - 1 + (-1)
      else (cfg.inputPos.val : ℤ) - 1) = midInPos cfg act := by
  suffices ∀ d : SignType,
      (if (d == .neg) && decide (cfg.inputPos.val ≠ 0) then (cfg.inputPos.val : ℤ) - 1 + (-1)
        else (cfg.inputPos.val : ℤ) - 1) =
      if d == .neg then ((moveInputPos cfg.inputPos .neg).val : ℤ) - 1
      else (cfg.inputPos.val : ℤ) - 1 from this act.inputTape
  rintro (_ | _ | _)
  · simp
  · simp only [show (SignType.neg == .neg) = true from rfl, Bool.true_and, ↓reduceIte,
      val_moveInputPos_sub_one, decide_eq_true_eq]
    split_ifs <;> omega
  · simp

private theorem finInPos_eq_shift {k : ℕ} {State : Type} {x : List Bool}
    (cfg : _root_.Turing.Cfg k Bool State x) (act : Action k Bool State) :
    (if (act.inputTape == .pos) && decide (cfg.inputPos.val ≠ x.length + 1) then
        midInPos cfg act + 1
      else midInPos cfg act) = ((act.apply cfg).inputPos.val : ℤ) - 1 := by
  suffices ∀ d : SignType,
      (if (d == .pos) && decide (cfg.inputPos.val ≠ x.length + 1) then
          (if d == .neg then ((moveInputPos cfg.inputPos .neg).val : ℤ) - 1
            else (cfg.inputPos.val : ℤ) - 1) + 1
        else
          if d == .neg then ((moveInputPos cfg.inputPos .neg).val : ℤ) - 1
          else (cfg.inputPos.val : ℤ) - 1) =
        ((moveInputPos cfg.inputPos d).val : ℤ) - 1 from this act.inputTape
  rintro (_ | _ | _)
  · simp
  · simp
  · simp only [show (SignType.pos == .pos) = true from rfl,
      show (SignType.pos == .neg) = false from rfl, Bool.true_and, Bool.false_eq_true,
      ↓reduceIte, val_moveInputPos_sub_one, decide_eq_true_eq]
    split_ifs <;> omega

private theorem finWorkPos_eq_shift {k : ℕ} {State : Type} {x : List Bool}
    (cfg : _root_.Turing.Cfg k Bool State x) (act : Action k Bool State) (j : Fin k) :
    (if (act.workTapes j).2 == .pos then midWorkPos cfg act j + 1
      else midWorkPos cfg act j) = (act.apply cfg).workTapePos j := by
  suffices ∀ d : SignType,
      (if d == .pos then (if d == .neg then cfg.workTapePos j - 1 else cfg.workTapePos j) + 1
        else if d == .neg then cfg.workTapePos j - 1 else cfg.workTapePos j) =
        cfg.workTapePos j + (d : ℤ) from this (act.workTapes j).2
  rintro (_ | _ | _) <;> simp [sub_eq_add_neg]

/-- Intermediate tape between Sweep 2 (`updateLeft`) and Sweep 3 (`shiftRight`): work writes are
applied, `.neg` heads have moved left by 1, `.zero` heads stayed, and `.pos` heads are still at
their old positions waiting for Sweep 3. -/
private def midTape {k : ℕ} {State : Type} {x : List Bool}
    (cfg : _root_.Turing.Cfg k Bool State x) (act : Action k Bool State) (L R : ℤ) (p : ℤ) :
    Option (SimSym k) :=
  if p = L - 2 then some .leftWall
  else if p = R + 2 then some .rightWall
  else if L - 1 ≤ p ∧ p ≤ R + 1 then
    some (.cell (inTrackOf x p) (decide (p = midInPos cfg act))
      fun j => ((act.apply cfg).workTapes j p, decide (p = midWorkPos cfg act j)))
  else none

/-- Work-tape write expression for `Action.apply`. -/
private theorem workTapes_apply_eq_ite {k : ℕ} {State : Type} {x : List Bool}
    (cfg : _root_.Turing.Cfg k Bool State x) (act : Action k Bool State) (j : Fin k) (p : ℤ) :
    (if decide (p = cfg.workTapePos j) = true then (act.workTapes j).1.getD (cfg.workTapes j p)
      else cfg.workTapes j p) = (act.apply cfg).workTapes j p := by
  simp only [Action.apply, decide_eq_true_eq]
  cases (act.workTapes j).1 with
  | none => simp
  | some _ => by_cases hp : p = cfg.workTapePos j <;> simp [hp]

/-- Sweep 2 (`updateLeft` + `expandLeft`): updates work writes, shifts `.neg` heads left by 1,
expands `leftWall` from `L - 1` to `L - 2`, and enters `shiftRight` at `L - 1` in `W + 3` steps. -/
private theorem run_updateLeft {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) {x : List Bool} {cfg : _root_.Turing.Cfg k Bool State x}
    (act : Action k Bool State) (ov : OutView) {L R : ℤ} (hW : WindowInv cfg L R) :
    let M := ofMultiTapeTM tm
    let W := (R - L + 1).toNat
    let startCells :=
      Function.update (Function.update (simTape cfg L R) (R + 1) (some (blankCell k)))
        (R + 2) (some .rightWall)
    (⟨some (SimState.updateLeft act ov false (fun _ => false)), R + 1, startCells⟩ :
        M.AbsCfg).run (W + 3) =
      ⟨some (SimState.shiftRight act ov false (fun _ => false)), L - 1, midTape cfg act L R⟩ := by
  intro M W startCells
  have hL := hW.le_left
  have hR := hW.right_ge
  have hInLo := hW.inPos_lo
  have hInHi := hW.inPos_hi
  have hWLo := hW.work_lo
  have hWHi := hW.work_hi
  let cIn : Bool := (act.inputTape == .neg) && decide (cfg.inputPos.val ≠ 0)
  let cW (j : Fin k) : Bool := (act.workTapes j).2 == .neg
  have hmidIn : (if cIn then (cfg.inputPos.val : ℤ) - 1 + (-1) else (cfg.inputPos.val : ℤ) - 1) =
      midInPos cfg act := midInPos_eq_shift cfg act
  have hmidW (j : Fin k) :
      (if cW j then cfg.workTapePos j + (-1) else cfg.workTapePos j) = midWorkPos cfg act j := by
    simp only [cW, midWorkPos, sub_eq_add_neg]
  have hleaveIn (p : ℤ) :
      (decide (p = (cfg.inputPos.val : ℤ) - 1) && (act.inputTape == .neg) &&
        (inTrackOf x p != .leftEnd)) = (decide (p = (cfg.inputPos.val : ℤ) - 1) && cIn) := by
    rw [inTrackOf_ne_leftEnd, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, cIn]
    exact ⟨fun ⟨⟨rfl, ha⟩, _⟩ => ⟨rfl, ha, by omega⟩, fun ⟨rfl, ha, _⟩ => ⟨⟨rfl, ha⟩, by omega⟩⟩
  let st (d : ℕ) : SimState k State :=
    .updateLeft act ov
      (decide (R + 1 - d - (-1) = (cfg.inputPos.val : ℤ) - 1) && cIn)
      (fun j => decide (R + 1 - d - (-1) = cfg.workTapePos j) && cW j)
  have hst0 : st 0 = .updateLeft act ov false (fun _ => false) := by
    simp only [st, Nat.cast_zero, sub_zero, sub_neg_eq_add]
    congr 1
    · simp [show R + 1 + 1 ≠ (cfg.inputPos.val : ℤ) - 1 by omega]
    · funext j
      simp [show R + 1 + 1 ≠ cfg.workTapePos j by have := hWHi j; omega]
  have hloop := run_sweep_update tm false (R + 1) st startCells (midTape cfg act L R)
    (W + 1) (fun d hd => by
      simp only [Bool.false_eq_true, ↓reduceIte]
      set p := R + 1 - (d : ℤ)
      have hcell : startCells p =
          some (.cell (inTrackOf x p) (decide (p = (cfg.inputPos.val : ℤ) - 1))
            fun j => (cfg.workTapes j p, decide (p = cfg.workTapePos j))) := by
        simp only [startCells, Function.update_apply, show p ≠ R + 2 by omega]
        by_cases hR1 : p = R + 1
        · rw [ite_eq_left hR1, hR1]
          simp [blankCell, inTrackOf_outside (x := x) (p := R + 1) (Or.inr (by omega)),
            show R + 1 ≠ (cfg.inputPos.val : ℤ) - 1 by omega,
            fun j => show R + 1 ≠ cfg.workTapePos j from (hWHi j).trans_lt (lt_add_one R) |>.ne',
            fun j => hW.work_blank j (R + 1) (by omega)]
        · rw [ite_eq_right hR1]
          simp [simTape, show p ≠ L - 1 by omega, hR1, show L ≤ p by omega, show p ≤ R by omega]
      rw [hcell]
      simp only [st, ofMultiTapeTM, show R + 1 - (d + 1 : ℕ) - -1 = p by omega]
      refine Prod.ext ?_ (congrArg some (by congr 1; rw [hleaveIn]))
      dsimp only
      congr 1
      simp only [midTape, show p ≠ L - 2 by omega, show p ≠ R + 2 by omega,
        show L - 1 ≤ p ∧ p ≤ R + 1 by omega, ↓reduceIte]
      refine congrArg Option.some (congrArg₂ (SimSym.cell _) ?_
        (funext fun j => Prod.ext (workTapes_apply_eq_ite cfg act j p) ?_))
      · rw [hleaveIn, head_shift_eq, hmidIn]
      · simpa only [hmidW j] using head_shift_eq p (cfg.workTapePos j) (-1) (cW j)) (W + 1) le_rfl
  simp only [hst0, Bool.false_eq_true, ↓reduceIte] at hloop
  rw [show W + 3 = (W + 1) + (1 + 1) by omega, AbsCfg.run_add, hloop, AbsCfg.run_add]
  have hpos_L1 : R + 1 - (W + 1 : ℕ) = L - 1 := by omega
  rw [hpos_L1]
  have hwall : (if L - 1 < L - 1 ∧ L - 1 ≤ R + 1 then midTape cfg act L R (L - 1)
      else startCells (L - 1)) = some .leftWall := by
    simp only [lt_irrefl, false_and, ↓reduceIte, startCells, Function.update_apply,
      show L - 1 ≠ R + 2 by omega, show L - 1 ≠ R + 1 by omega, simTape]
  simp only [AbsCfg.run, Function.iterate_one, AbsCfg.next, M, ofMultiTapeTM, st, hpos_L1, hwall,
    moveShift]
  refine absCfg_mk_eq rfl (by omega) (funext fun p => ?_)
  simp only [Function.update_apply, midTape]
  by_cases hL2 : p = L - 2
  · subst hL2
    simp [show L - 1 + -1 = L - 2 by omega]
  · rw [ite_eq_right (by omega)]
    by_cases hL1 : p = L - 1
    · subst hL1
      simp only [↓reduceIte, hL2, show L - 1 ≠ R + 2 by omega,
        show L - 1 ≤ L - 1 ∧ L - 1 ≤ R + 1 by omega,
        inTrackOf_outside (x := x) (p := L - 1) (Or.inl (by omega))]
      refine congrArg Option.some (congrArg₂ (SimSym.cell _) ?_ (funext fun j => Prod.ext ?_ ?_))
      · simpa [show L - 1 ≠ (cfg.inputPos.val : ℤ) - 1 by omega, hmidIn] using
          head_shift_eq (L - 1) ((cfg.inputPos.val : ℤ) - 1) (-1) cIn
      · rw [← workTapes_apply_eq_ite]
        simp [((sub_one_lt L).trans_le (hWLo j)).ne, hW.work_blank j (L - 1) (by omega)]
      · simpa [((sub_one_lt L).trans_le (hWLo j)).ne, hmidW j] using
          head_shift_eq (L - 1) (cfg.workTapePos j) (-1) (cW j)
    · rw [ite_eq_right hL1]
      by_cases hmid : L - 1 < p ∧ p ≤ R + 1
      · simp [hmid, hL2, show p ≠ R + 2 by omega, show L - 1 ≤ p ∧ p ≤ R + 1 by omega]
      · rw [ite_eq_right hmid, ite_eq_right hL2]
        simp only [startCells, Function.update_apply]
        by_cases hR2 : p = R + 2
        · simp [hR2]
        · simp [hR2, simTape, hL1, show p ≠ R + 1 by omega, show ¬ (L ≤ p ∧ p ≤ R) by omega]
          omega

/-- Sweep 3 (`shiftRight`): shifts `.pos` heads right by 1 across `[L - 1, R + 1]`, producing
`simTape (act.apply cfg) (L - 1) (R + 1)` and entering `rewindLeft` at `R + 1` in `W + 3` steps. -/
private theorem run_shiftRight {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) {x : List Bool} {cfg : _root_.Turing.Cfg k Bool State x}
    (act : Action k Bool State) (ov : OutView) {L R : ℤ} (hW : WindowInv cfg L R) :
    let M := ofMultiTapeTM tm
    let W := (R - L + 1).toNat
    (⟨some (SimState.shiftRight act ov false (fun _ => false)), L - 1, midTape cfg act L R⟩ :
        M.AbsCfg).run (W + 3) =
      ⟨some (SimState.rewindLeft act.state ov), R + 1,
        simTape (act.apply cfg) (L - 1) (R + 1)⟩ := by
  intro M W
  have hLR : L ≤ R := by
    have := hW.le_left
    have := hW.right_ge
    omega
  let cIn : Bool := (act.inputTape == .pos) && decide (cfg.inputPos.val ≠ x.length + 1)
  let cW (j : Fin k) : Bool := (act.workTapes j).2 == .pos
  have hfinIn : (if cIn then midInPos cfg act + 1 else midInPos cfg act) =
      ((act.apply cfg).inputPos.val : ℤ) - 1 := finInPos_eq_shift cfg act
  have hfinW (j : Fin k) :
      (if cW j then midWorkPos cfg act j + 1 else midWorkPos cfg act j) =
        (act.apply cfg).workTapePos j := finWorkPos_eq_shift cfg act j
  have hleaveIn (p : ℤ) :
      (decide (p = midInPos cfg act) && (act.inputTape == .pos) &&
        (inTrackOf x p != .rightEnd)) = (decide (p = midInPos cfg act) && cIn) := by
    rw [inTrackOf_ne_rightEnd]
    apply Bool.eq_iff_iff.2
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, cIn, midInPos]
    generalize act.inputTape = d
    cases d
    · simp
    · simp
    · simp only [SignType.pos_eq_one, SignType.neg_eq_neg_one, SignType.self_eq_neg_iff,
        one_ne_zero, ↓reduceIte, and_true, ne_eq, true_and, and_congr_right_iff]
      intro rfl
      constructor <;> omega
  let st (d : ℕ) : SimState k State :=
    .shiftRight act ov
      (decide (L - 1 + d - 1 = midInPos cfg act) && cIn)
      (fun j => decide (L - 1 + d - 1 = midWorkPos cfg act j) && cW j)
  have hst0 : st 0 = .shiftRight act ov false (fun _ => false) := by
    have h1 : L - 1 - 1 ≠ midInPos cfg act := by
      have hL := hW.le_left
      have hin := hW.inPos_lo
      simp only [midInPos]
      split_ifs
      · rw [val_moveInputPos_sub_one]; dsimp only; split_ifs <;> omega
      · omega
    have h2 (j : Fin k) : L - 1 - 1 ≠ midWorkPos cfg act j := by
      have := hW.work_lo j
      simp only [midWorkPos]
      split_ifs <;> omega
    simp only [st, Nat.cast_zero, add_zero]
    congr 1
    · simp [h1]
    · funext j; simp [h2 j]
  have hloop := run_sweep_update tm true (L - 1) st (midTape cfg act L R)
    (simTape (act.apply cfg) (L - 1) (R + 1)) (W + 2) (fun d hd => by
      simp only [↓reduceIte]
      set p := L - 1 + (d : ℤ)
      have hcell : midTape cfg act L R p =
          some (.cell (inTrackOf x p) (decide (p = midInPos cfg act))
            fun j => ((act.apply cfg).workTapes j p, decide (p = midWorkPos cfg act j))) := by
        dsimp only [midTape]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [hcell]
      simp only [st, ofMultiTapeTM, show L - 1 + (d + 1 : ℕ) - 1 = p by omega]
      refine Prod.ext ?_ (congrArg some ?_)
      · dsimp only
        congr 1
        simp only [simTape, show p ≠ L - 1 - 1 by omega, show p ≠ R + 1 + 1 by omega,
          show L - 1 ≤ p ∧ p ≤ R + 1 by omega, ↓reduceIte]
        refine congrArg Option.some
          (congrArg₂ (SimSym.cell _) ?_ (funext fun j => Prod.ext rfl ?_))
        · rw [hleaveIn, head_shift_eq, hfinIn]
        · simpa only [hfinW j] using head_shift_eq p (midWorkPos cfg act j) 1 (cW j)
      · congr 1
        rw [hleaveIn]) (W + 2) le_rfl
  simp only [hst0, ↓reduceIte] at hloop
  rw [show W + 3 = (W + 2) + 1 by omega, AbsCfg.run_add, hloop]
  have hpos_R2 : L - 1 + (W + 2 : ℕ) = R + 2 := by omega
  rw [hpos_R2]
  have hwall : (if L - 1 ≤ R + 2 ∧ R + 2 < R + 2 then
        simTape (act.apply cfg) (L - 1) (R + 1) (R + 2)
      else midTape cfg act L R (R + 2)) = some .rightWall := by
    simp only [lt_irrefl, and_false, ↓reduceIte, midTape, show R + 2 ≠ L - 2 by omega]
  simp only [AbsCfg.run, Function.iterate_one, AbsCfg.next, M, ofMultiTapeTM, st, hwall, moveShift]
  refine absCfg_mk_eq rfl (by omega) (funext fun p => ?_)
  rw [Function.update_apply]
  by_cases hR2 : p = R + 2
  · subst hR2
    simp [simTape, show R + 1 + 1 ≠ L - 1 - 1 by omega, show R + 2 = R + 1 + 1 by omega]
  · rw [ite_eq_right hR2]
    split_ifs with hmid
    · rfl
    · simp only [midTape, simTape, show L - 2 = L - 1 - 1 by omega,
        show R + 2 = R + 1 + 1 by omega, show ¬ (L - 1 ≤ p ∧ p ≤ R + 1) by omega, ↓reduceIte]

/-- Sweep 4 (`rewindLeft`): walks from `R + 1` back to `L - 1` across `simTape cfg' (L - 1) (R + 1)`
in `W + 3` steps and transitions to `scanRight` (or `writeAns` on halt). -/
private theorem run_rewindLeft {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) {x : List Bool} {cfg' : _root_.Turing.Cfg k Bool State x}
    (ov : OutView) {L R : ℤ} (hLR : L ≤ R) :
    let M := ofMultiTapeTM tm
    let W := (R - L + 1).toNat
    (⟨some (SimState.rewindLeft cfg'.state ov), R + 1, simTape cfg' (L - 1) (R + 1)⟩ :
        M.AbsCfg).run (W + 3) =
      ⟨some (match cfg'.state with
          | some q' => SimState.scanRight q' ov none (fun _ => none)
          | none => SimState.writeAns (ov == OutView.one true)),
        L - 1, simTape cfg' (L - 1) (R + 1)⟩ := by
  intro M W
  have hc (d : ℕ) (hd : d < W + 2) :
      ∃ t h w, simTape cfg' (L - 1) (R + 1) (R + 1 - d) = some (.cell t h w) := by
    simp only [simTape, show R + 1 - d ≠ L - 1 - 1 by omega, show R + 1 - d ≠ R + 1 + 1 by omega,
      show L - 1 ≤ R + 1 - d ∧ R + 1 - d ≤ R + 1 by omega, ↓reduceIte]
    exact ⟨_, _, _, rfl⟩
  rw [show W + 3 = (W + 2) + 1 by omega, AbsCfg.run_add,
    run_cell_sweepLeft tm (.rewindLeft cfg'.state ov) (fun _ _ _ => rfl) _ _ (W + 2) hc _ le_rfl]
  have hpos_L2 : R + 1 - (W + 2 : ℕ) = L - 2 := by omega
  rw [hpos_L2]
  have hwall : simTape cfg' (L - 1) (R + 1) (L - 2) = some .leftWall := by
    simp [simTape, show L - 2 = L - 1 - 1 by omega]
  simp only [AbsCfg.run, Function.iterate_one, AbsCfg.next, M, ofMultiTapeTM, hwall, moveShift]
  exact absCfg_mk_eq (by cases cfg'.state <;> rfl) (by omega)
    (Function.update_eq_self_iff.2 hwall.symm)

/-- One full simulated step of `tm` takes `4 * (R - L + 1).toNat + 11` steps of
`ofMultiTapeTM tm`. -/
private theorem run_oneStep {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) {x : List Bool} {cfg : _root_.Turing.Cfg k Bool State x}
    {q : State} (hq : cfg.state = some q) {L R : ℤ} (hW : WindowInv cfg L R) :
    let M := ofMultiTapeTM tm
    let W := (R - L + 1).toNat
    (⟨some (SimState.scanRight q (OutView.ofList cfg.output) none (fun _ => none)),
        L, simTape cfg L R⟩ : M.AbsCfg).run (4 * W + 11) =
      ⟨some (match (tm.step cfg).state with
          | some q' =>
            SimState.scanRight q' (OutView.ofList (tm.step cfg).output) none (fun _ => none)
          | none =>
            SimState.writeAns (OutView.ofList (tm.step cfg).output == OutView.one true)),
        L - 1, simTape (tm.step cfg) (L - 1) (R + 1)⟩ := by
  intro M W
  have hLR : L ≤ R := by have := hW.le_left; have := hW.right_ge; omega
  have hstep_eq : tm.step cfg = (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).apply cfg :=
    step_of_state hq
  have hov : (OutView.ofList cfg.output).push
      (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).output =
      OutView.ofList (tm.step cfg).output := by
    rw [hstep_eq, Action.apply_output, OutView.ofList_append_toList]
  have hst_eq : (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).state = (tm.step cfg).state := by
    rw [hstep_eq]; rfl
  rw [show 4 * W + 11 = (W + 2) + ((W + 3) + ((W + 3) + (W + 3))) by omega,
    AbsCfg.run_add, run_scanRight tm q (OutView.ofList cfg.output) hW,
    AbsCfg.run_add, run_updateLeft tm _ _ hW,
    AbsCfg.run_add, run_shiftRight tm _ _ hW,
    ← hstep_eq, hov, hst_eq]
  exact run_rewindLeft tm (OutView.ofList (tm.step cfg).output) hLR

/-- Exact cumulative step count to simulate `s` steps of `tm` on input length `n`. -/
private def simStepSum (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => simStepSum n s + (4 * (n + 2 + 2 * s) + 11)

private theorem simStepSum_le (n s : ℕ) :
    simStepSum n s ≤ s * (4 * n + 8 * s + 19) := by
  induction s with
  | zero => simp [simStepSum]
  | succ s ih =>
    simp only [simStepSum]
    nlinarith

/-- Running `ofMultiTapeTM tm` through a halting run `HaltsAt (tm.initCfg x) u` (`1 ≤ u`) halts in
`2 * x.length + 5 + simStepSum x.length u + 1` steps scanning `some (.ans (output == [true]))`. -/
private theorem run_ofMultiTapeTM_of_haltsAt {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) {x : List Bool} {u : ℕ}
    (hu : tm.HaltsAt (tm.initCfg x) u) :
    let M := ofMultiTapeTM tm
    let T := 2 * x.length + 5 + simStepSum x.length u + 1
    ((M.absInit (x.map SimSym.raw)).run T).state = none ∧
      ((M.absInit (x.map SimSym.raw)).run T).scanned =
        some (.ans (OutView.ofList (tm.runFrom (tm.initCfg x) u).output == OutView.one true)) := by
  intro M T
  have hu1 : 1 ≤ u := by
    by_contra h0
    have hu0 : u = 0 := by omega
    subst hu0
    have := hu.1
    simp [MultiTapeNTM.initCfg, Cfg.init, Cfg.Halted, runFrom] at this
  have hW₀ : WindowInv (tm.initCfg x) (-1) x.length :=
    ⟨le_rfl, le_rfl, fun _ => by simp [MultiTapeNTM.initCfg, Cfg.init],
      fun _ => by simp [MultiTapeNTM.initCfg, Cfg.init],
      fun _ _ _ => rfl⟩
  have hWin (s : ℕ) : WindowInv (tm.runFrom (tm.initCfg x) s) (-1 - s) (x.length + s) := by
    induction s with
    | zero => simpa [runFrom] using hW₀
    | succ s ih =>
      rw [runFrom_succ]
      have hst := ih.step (tm := tm)
      simpa only [show (-1 : ℤ) - s - 1 = -1 - (s + 1 : ℕ) by omega,
        show (x.length : ℤ) + s + 1 = x.length + (s + 1 : ℕ) by omega] using hst
  have hpre : ∀ (s : ℕ) (hs : s < u),
      ∃ q : State, (tm.runFrom (tm.initCfg x) s).state = some q ∧
        (M.absInit (x.map SimSym.raw)).run (2 * x.length + 5 + simStepSum x.length s) =
          ⟨some (SimState.scanRight q (OutView.ofList (tm.runFrom (tm.initCfg x) s).output) none
              (fun _ => none)),
            -1 - s, simTape (tm.runFrom (tm.initCfg x) s) (-1 - s) (x.length + s)⟩ := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨tm.q₀, rfl, ?_⟩
      simpa [simStepSum, runFrom, MultiTapeNTM.initCfg, Cfg.init] using run_setup tm x
    | succ s ih =>
      intro hs
      obtain ⟨q, hq, hrun⟩ := ih (by omega)
      have hnot : ¬ (tm.runFrom (tm.initCfg x) (s + 1)).Halted := hu.2 (s + 1) hs
      rcases hq' : (tm.runFrom (tm.initCfg x) (s + 1)).state with _ | q'
      · exact absurd hq' hnot
      · refine ⟨q', rfl, ?_⟩
        rw [simStepSum, ← Nat.add_assoc, AbsCfg.run_add, hrun]
        have hstep := run_oneStep tm hq (hWin s)
        have hW_eq : ((x.length : ℤ) + s - (-1 - s) + 1).toNat = x.length + 2 + 2 * s := by omega
        rw [hW_eq, ← runFrom_succ, hq'] at hstep
        simpa only [show (-1 : ℤ) - s - 1 = -1 - (s + 1 : ℕ) by omega,
          show (x.length : ℤ) + s + 1 = x.length + (s + 1 : ℕ) by omega] using hstep
  obtain ⟨u', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
  obtain ⟨q, hq, hrun⟩ := hpre u' (Nat.lt_succ_self u')
  have hstep := run_oneStep tm hq (hWin u')
  have hW_eq : ((x.length : ℤ) + u' - (-1 - u') + 1).toNat = x.length + 2 + 2 * u' := by omega
  rw [hW_eq, ← runFrom_succ, hu.1] at hstep
  have hreach_write : (M.absInit (x.map SimSym.raw)).run
      (2 * x.length + 5 + simStepSum x.length (u' + 1)) =
      ⟨some (SimState.writeAns
          (OutView.ofList (tm.runFrom (tm.initCfg x) (u' + 1)).output == OutView.one true)),
        -1 - u' - 1, simTape (tm.runFrom (tm.initCfg x) (u' + 1)) (-1 - u' - 1)
          (x.length + u' + 1)⟩ := by
    rw [simStepSum, ← Nat.add_assoc, AbsCfg.run_add, hrun]
    exact hstep
  rw [show T = (2 * x.length + 5 + simStepSum x.length (u' + 1)) + 1 from rfl,
    AbsCfg.run_add, hreach_write, show AbsCfg.run _ 1 = AbsCfg.next _ from rfl]
  simp [AbsCfg.next, AbsCfg.scanned, M, ofMultiTapeTM, moveShift]

private theorem exists_relatesInSteps_of_agrees {Symbol : Type} [Inhabited Symbol]
    [Fintype Symbol] (tm : SingleTapeTM Symbol) :
    ∀ (t : ℕ) (c : tm.Cfg) (a : tm.AbsCfg), Agrees c a → (a.run t).state = none →
      ∃ m ≤ t, ∃ c', RelatesInSteps tm.TransitionRelation c c' m ∧ Agrees c' (a.run t)
  | 0, c, a, h, _ => ⟨0, le_rfl, c, .refl c, h⟩
  | t + 1, c, a, h, hhalt => by
    rcases hs : a.state with _ | q
    · rw [AbsCfg.run_of_none hs] at hhalt ⊢
      exact ⟨0, Nat.zero_le _, c, .refl c, h⟩
    · rcases c with ⟨_ | q', tape⟩
      · exact absurd ((show _ ∧ _ from h).1.trans hs) (by simp)
      · obtain ⟨m, hm, c', hrun, hag⟩ := exists_relatesInSteps_of_agrees tm t _ a.next
          (Agrees.step h (step_some tm q' tape)) (by rwa [AbsCfg.run_succ] at hhalt)
        rw [AbsCfg.run_succ]
        exact ⟨m + 1, by omega, c', .head _ _ _ _ (step_some tm q' tape) hrun, hag⟩

private theorem exists_relatesWithinSteps_of_absRun {Symbol : Type} [Inhabited Symbol]
    [Fintype Symbol] (tm : SingleTapeTM Symbol) (l : List Symbol) {t : ℕ}
    (hhalt : ((tm.absInit l).run t).state = none) :
    ∃ c : tm.Cfg,
      RelatesWithinSteps tm.TransitionRelation (tm.initCfg l) c t ∧
      c.state = none ∧
      c.BiTape.head = ((tm.absInit l).run t).scanned := by
  obtain ⟨m, hm, c, hrun, hag⟩ :=
    exists_relatesInSteps_of_agrees tm t _ _ (agrees_init l) hhalt
  exact ⟨c, ⟨m, hm, hrun⟩, hag.1.trans hhalt, hag.2.head⟩

/-- **Quadratic-time simulation of a `k`-work-tape binary `MultiTapeTM` on `SingleTapeTM`**:
if `tm` halts on `x` within `T` steps with output `[b]`, then `ofMultiTapeTM tm` reaches a halted
configuration from `initCfg (x.map SimSym.raw)` within `25 * (x.length + T + 1) ^ 2` steps with
head symbol `some (.ans true) ↔ b = true`. -/
theorem decidesByHead_ofMultiTapeTM {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) {x : List Bool} {T : ℕ} {b : Bool}
    (hcomp : tm.Computes x [b]) (htime : tm.RunsInTime x T) :
    ∃ c : (ofMultiTapeTM tm).Cfg,
      RelatesWithinSteps (ofMultiTapeTM tm).TransitionRelation
        ((ofMultiTapeTM tm).initCfg (x.map SimSym.raw)) c (25 * (x.length + T + 1) ^ 2) ∧
      c.state = none ∧ (c.BiTape.head = some (.ans true) ↔ b = true) := by
  have hhalt_T : (tm.runFrom (tm.initCfg x) T).Halted := runsInTime_iff_halted.1 htime
  obtain ⟨u, huT, hu⟩ := exists_haltsAt hhalt_T
  obtain ⟨hhalt, hscan⟩ := run_ofMultiTapeTM_of_haltsAt tm hu
  have hbound : 2 * x.length + 5 + simStepSum x.length u + 1 ≤ 25 * (x.length + T + 1) ^ 2 := by
    have h1 := simStepSum_le x.length u
    have h2 : u * (4 * x.length + 8 * u + 19) ≤ T * (4 * x.length + 8 * T + 19) :=
      Nat.mul_le_mul huT (by omega)
    nlinarith
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hbound
  have hrun_full :
      ((ofMultiTapeTM tm).absInit (x.map SimSym.raw)).run (25 * (x.length + T + 1) ^ 2) =
      ((ofMultiTapeTM tm).absInit (x.map SimSym.raw)).run
        (2 * x.length + 5 + simStepSum x.length u + 1) := by
    rw [hd, AbsCfg.run_add, AbsCfg.run_of_none hhalt]
  obtain ⟨c, hrel, hcs, hhead⟩ := exists_relatesWithinSteps_of_absRun (ofMultiTapeTM tm)
    (x.map SimSym.raw) (by rw [hrun_full]; exact hhalt)
  refine ⟨c, hrel, hcs, ?_⟩
  rw [hhead, hrun_full, hscan]
  have hout : (tm.runFrom (tm.initCfg x) u).output = [b] :=
    MultiTapeTM.Computes.output_eq_of_halted hcomp hu.1
  rw [hout]
  cases b <;> simp [OutView.ofList]

end OfMultiTape

end Cslib.Turing.SingleTapeTM

/-! ### Section 3: Explicit 4-state, 1-work-tape (2-tape total) linear-time palindrome decider -/

namespace Turing.MultiTapeTM

/-- Control states of `palindromeTM` (4 states). -/
inductive SimPalState where
  | start
  | copy
  | rewind
  | compare
  deriving DecidableEq

instance : Fintype SimPalState := by
  let e : SimPalState ≃ Fin 4 :=
    { toFun := fun | .start => 0 | .copy => 1 | .rewind => 2 | .compare => 3
      invFun := fun | ⟨0, _⟩ => .start | ⟨1, _⟩ => .copy | ⟨2, _⟩ => .rewind | ⟨3, _⟩ => .compare
      left_inv := fun s => by cases s <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  exact Fintype.ofEquiv _ e.symm

/-- Explicit 4-state, 1-work-tape (2-tape total: read-only input + 1 work tape) binary `MultiTapeTM`
deciding `{w : List Bool | w.Palindrome}` in at most `3 * w.length + 4` steps:
1. `start` / `copy`: copies `w` left-to-right onto work tape `0` (cells `0 .. n - 1`), leaving the
   work head at cell `n - 1` (or accepting `[]` immediately in 1 step).
2. `rewind`: rewinds the input head back to cell `1` (`w[0]`).
3. `compare`: walks the input head forward (`1 .. n`) and the work head backward (`n - 1 .. 0`),
   rejecting immediately on any mismatch and accepting upon reaching the right input sentinel. -/
def palindromeTM : MultiTapeTM 1 Bool SimPalState :=
  ofTr .start fun q inp work =>
    match q with
    | .start =>
      match inp with
      | none => ⟨0, fun _ => (none, 0), some true, none⟩
      | some b => ⟨1, fun _ => (some (some b), 1), none, some .copy⟩
    | .copy =>
      match inp with
      | none => ⟨-1, fun _ => (none, -1), none, some .rewind⟩
      | some b => ⟨1, fun _ => (some (some b), 1), none, some .copy⟩
    | .rewind =>
      match inp with
      | some _ => ⟨-1, fun _ => (none, 0), none, some .rewind⟩
      | none => ⟨1, fun _ => (none, 0), none, some .compare⟩
    | .compare =>
      match inp, work 0 with
      | none, _ => ⟨0, fun _ => (none, 0), some true, none⟩
      | some b, some c =>
        if b == c then ⟨1, fun _ => (none, -1), none, some .compare⟩
        else ⟨0, fun _ => (none, 0), some false, none⟩
      | some _, none => ⟨0, fun _ => (none, 0), some false, none⟩

private theorem palindromeTM_copy_loop (w : List Bool) (hw : 1 ≤ w.length) :
    ∀ (m : ℕ) (hm : m ≤ w.length), 1 ≤ m →
      palindromeTM.runFrom (palindromeTM.initCfg w) m =
        ⟨some .copy, ⟨m + 1, by omega⟩,
          fun _ p => if h : 0 ≤ p ∧ p < m then some (w[p.toNat]'(by omega)) else none,
          fun _ => (m : ℤ), []⟩ :=
  runFrom_copy_loop palindromeTM .copy (fun b _ => some b)
    (fun _ _ => by simp [palindromeTM, tr_ofTr])
    (fun _ _ => by simp [palindromeTM, tr_ofTr])
    w hw

private theorem palindromeTM_rewind_loop (w : List Bool) (tapes : Fin 1 → ℤ → Option Bool)
    (wPos : Fin 1 → ℤ) :
    ∀ (d : ℕ), d ≤ w.length →
      palindromeTM.runFrom
          (⟨some .rewind, ⟨w.length, by omega⟩, tapes, wPos, []⟩ : Cfg 1 Bool SimPalState w) d =
        ⟨some .rewind, ⟨w.length - d, by omega⟩, tapes, wPos, []⟩ := by
  intro d
  induction d with
  | zero => intro _; simp [runFrom]
  | succ d ih =>
    intro hd
    rw [runFrom_succ, ih (by omega)]
    have hlt : w.length - d - 1 < w.length := by omega
    let cfg_d : Cfg 1 Bool SimPalState w :=
      ⟨some .rewind, ⟨w.length - d, by omega⟩, tapes, wPos, []⟩
    have hinp : cfg_d.inputSymbol = some w[w.length - d - 1] :=
      inputSymbolInner (w.length - d - 1) (by dsimp [cfg_d]; omega) hlt
    have hpos : moveInputPos (⟨w.length - d, by omega⟩ : Fin (w.length + 2)) (-1) =
        ⟨w.length - (d + 1), by omega⟩ := by
      have hne : (⟨w.length - d, by omega⟩ : Fin (w.length + 2)) ≠ 0 := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simpa only [SignType.neg_eq_neg_one, show w.length - d - 1 = w.length - (d + 1) by omega]
        using moveInputPos_neg_of_ne_left (⟨w.length - d, by omega⟩ : Fin (w.length + 2)) hne
    have hst : cfg_d.state = some .rewind := rfl
    change palindromeTM.step cfg_d = _
    rw [step_of_state hst, hinp]
    simp only [palindromeTM, tr_ofTr, Action.apply, SignType.coe_zero, add_zero]
    exact Cfg.ext rfl hpos rfl rfl rfl

open scoped Classical in
private theorem palindromeTM_compare (w : List Bool) :
    let tapes : Fin 1 → ℤ → Option Bool :=
      fun _ p => if h : 0 ≤ p ∧ p < w.length then some (w[p.toNat]'(by omega)) else none
    ∀ (i : ℕ) (hi : i ≤ w.length),
      let c := palindromeTM.runFrom
        (⟨some .compare, ⟨i + 1, by omega⟩, tapes, fun _ => (w.length - 1 - i : ℤ), []⟩ :
          Cfg 1 Bool SimPalState w)
        (w.length - i + 1)
      c.Halted ∧ c.output =
        [decide (∀ j : ℕ, i ≤ j → (hj : j < w.length) →
          w[j] = w[w.length - 1 - j]'(by omega))] := by
  intro tapes i hi
  induction hrem : w.length - i generalizing i with
  | zero =>
    have hieq : i = w.length := by omega
    subst hieq
    let cfg_end : Cfg 1 Bool SimPalState w :=
      ⟨some .compare, ⟨w.length + 1, by omega⟩, tapes,
        fun _ => (w.length - 1 - w.length : ℤ), []⟩
    have hinp : cfg_end.inputSymbol = none :=
      inputSymbol_eq_none_of_boundary (Or.inr rfl)
    have hst : cfg_end.state = some .compare := rfl
    rw [show (0 : ℕ) + 1 = 1 from rfl, runFrom_one]
    change (palindromeTM.step cfg_end).Halted ∧ (palindromeTM.step cfg_end).output = _
    rw [step_of_state hst, hinp]
    have hvac : ∀ j : ℕ, w.length ≤ j → (hj : j < w.length) →
        w[j] = w[w.length - 1 - j]'(by omega) := fun _ h1 h2 => absurd h2 (by omega)
    simp only [palindromeTM, tr_ofTr, Action.apply, cfg_end, Option.toList_some, List.nil_append,
      Cfg.Halted, decide_eq_true hvac, and_self]
  | succ r ih =>
    have hilt : i < w.length := by omega
    have hrev_lt : w.length - 1 - i < w.length := by omega
    let cfg_i : Cfg 1 Bool SimPalState w :=
      ⟨some .compare, ⟨i + 1, by omega⟩, tapes, fun _ => (w.length - 1 - i : ℤ), []⟩
    have hinp : cfg_i.inputSymbol = some w[i] :=
      inputSymbolInner i (by dsimp [cfg_i]; omega) hilt
    have hwork : tapes 0 (w.length - 1 - i : ℤ) = some w[w.length - 1 - i] := by
      have hcond : (0 : ℤ) ≤ (w.length - 1 - i : ℤ) ∧ (w.length - 1 - i : ℤ) < w.length := by omega
      have hto : ((w.length - 1 - i : ℤ)).toNat = w.length - 1 - i := by omega
      simp only [tapes, dite_eq_left hcond, hto]
    have hst : cfg_i.state = some .compare := rfl
    by_cases heq : w[i] = w[w.length - 1 - i]
    · have hbeq : (w[i] == w[w.length - 1 - i]) = true := beq_iff_eq.2 heq
      have hstep : palindromeTM.step cfg_i =
          ⟨some .compare, ⟨i + 1 + 1, by omega⟩, tapes,
            fun _ => (w.length - 1 - (i + 1) : ℤ), []⟩ := by
        have hpos : moveInputPos (⟨i + 1, by omega⟩ : Fin (w.length + 2)) 1 =
            ⟨i + 1 + 1, by omega⟩ := by
          simpa only [SignType.pos_eq_one] using
            moveInputPos_pos_of_ne_right (⟨i + 1, by omega⟩ : Fin (w.length + 2)) (by dsimp; omega)
        rw [step_of_state hst]
        simp only [palindromeTM, tr_ofTr, hinp, Cfg.workTapeSymbols, cfg_i, hwork, hbeq, ↓reduceIte,
          Action.apply]
        refine Cfg.ext rfl hpos rfl ?_ rfl
        funext _
        change (w.length - 1 - i : ℤ) + (-1) = (w.length - 1 - (i + 1) : ℤ)
        omega
      rw [show r + 1 + 1 = 1 + (r + 1) by omega, runFrom_add, runFrom_one]
      change (palindromeTM.runFrom (palindromeTM.step cfg_i) (r + 1)).Halted ∧ _
      rw [hstep]
      have hrec := ih (i + 1) (by omega) (by omega)
      refine ⟨hrec.1, hrec.2.trans ?_⟩
      congr 1
      refine decide_eq_decide.2 ⟨fun h j hj hjl => ?_, fun h j hj hjl => h j (by omega) hjl⟩
      rcases eq_or_lt_of_le hj with rfl | hgt
      · exact heq
      · exact h j (by omega) hjl
    · have hbeq : (w[i] == w[w.length - 1 - i]) = false := beq_false_of_ne heq
      have hstep : palindromeTM.step cfg_i =
          ⟨none, ⟨i + 1, by omega⟩, tapes, fun _ => (w.length - 1 - i : ℤ), [false]⟩ := by
        rw [step_of_state hst]
        simp only [palindromeTM, tr_ofTr, hinp, Cfg.workTapeSymbols, cfg_i, hwork, hbeq,
          Bool.false_eq_true, ↓reduceIte, Action.apply, moveInputPos_zero, SignType.coe_zero,
          add_zero, Option.toList_some, List.nil_append]
      have h1 : palindromeTM.runFrom cfg_i 1 =
          ⟨none, ⟨i + 1, by omega⟩, tapes, fun _ => (w.length - 1 - i : ℤ), [false]⟩ := by
        rw [runFrom_one, hstep]
      have hstay := runFrom_eq_of_halt palindromeTM cfg_i
        (show 1 ≤ r + 1 + 1 by omega) (by rw [h1])
      change (palindromeTM.runFrom cfg_i (r + 1 + 1)).Halted ∧ _
      rw [hstay, h1]
      have hnot : ¬ ∀ j : ℕ, i ≤ j → (hj : j < w.length) →
          w[j] = w[w.length - 1 - j]'(by omega) :=
        fun h => heq (h i le_rfl hilt)
      simp [Cfg.Halted, decide_eq_false hnot]

private theorem palindrome_iff_forall_getElem (w : List Bool) :
    w.Palindrome ↔ ∀ j : ℕ, 0 ≤ j → (hj : j < w.length) →
      w[j] = w[w.length - 1 - j]'(by omega) := by
  rw [List.Palindrome.iff_reverse_eq]
  constructor
  · intro h j _ hj
    have hrev : w.reverse[j]'(by simp [hj]) = w[j] := by simp [h]
    rw [List.getElem_reverse] at hrev
    exact hrev.symm
  · intro h
    refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
    rw [List.getElem_reverse]
    exact (h j (Nat.zero_le j) hj₂).symm

/-- **Linear-time 2-tape palindrome decider**: `palindromeTM` (`1` work tape + read-only input tape)
decides `{w : List Bool | w.Palindrome}` within `3 * w.length + 4` steps. -/
theorem computesInTimeAndSpace_palindromeTM (w : List Bool) :
    palindromeTM.ComputesInTimeAndSpace w [decide w.Palindrome]
      (3 * w.length + 4) (3 * w.length + 5) := by
  classical
  by_cases hw : w.length = 0
  · have hnil : w = [] := List.eq_nil_of_length_eq_zero hw
    subst hnil
    have h1 : palindromeTM.runFrom (palindromeTM.initCfg []) 1 =
        ⟨none, 1, fun _ _ => none, fun _ => 0, [true]⟩ := by
      have hst : (palindromeTM.initCfg []).state = some .start := rfl
      have hinp : (palindromeTM.initCfg []).inputSymbol = none :=
        inputSymbol_eq_none_of_boundary (Or.inr (by simp [MultiTapeNTM.initCfg, Cfg.init]))
      rw [runFrom_one, step_of_state hst, hinp]
      simp only [palindromeTM, tr_ofTr, Action.apply, moveInputPos_zero,
        MultiTapeNTM.initCfg, Cfg.init, SignType.coe_zero, add_zero, Option.toList_some,
        List.nil_append]
    have hstay := runFrom_eq_of_halt palindromeTM (palindromeTM.initCfg [])
      (by omega : 1 ≤ 3 * ([] : List Bool).length + 4) (by rw [h1])
    have hhalt : (palindromeTM.runFrom (palindromeTM.initCfg [])
        (3 * ([] : List Bool).length + 4)).Halted := by rw [hstay, h1]
    have hout : (palindromeTM.runFrom (palindromeTM.initCfg [])
        (3 * ([] : List Bool).length + 4)).output = [decide ([] : List Bool).Palindrome] := by
      rw [hstay, h1, decide_eq_true List.Palindrome.nil]
    refine ⟨⟨3 * ([] : List Bool).length + 4, hhalt, hout⟩, runsInTime_of_halted hhalt, ?_⟩
    exact (runsInSpace_of_halted (s := 1 * (3 * ([] : List Bool).length + 4 + 1)) hhalt
      (MultiTapeNTM.RunPath.space_le_mul_time_add_one (.ofDeterministic _ _ _))).mono (by omega)
  · have hw1 : 1 ≤ w.length := by omega
    let tapes : Fin 1 → ℤ → Option Bool :=
      fun _ p => if h : 0 ≤ p ∧ p < w.length then some (w[p.toNat]'(by omega)) else none
    have hcopy := palindromeTM_copy_loop w hw1 w.length le_rfl hw1
    let cfg_copy_end : Cfg 1 Bool SimPalState w :=
      ⟨some .copy, ⟨w.length + 1, by omega⟩, tapes, fun _ => (w.length : ℤ), []⟩
    have hcopy_end : palindromeTM.runFrom cfg_copy_end 1 =
        ⟨some .rewind, ⟨w.length, by omega⟩, tapes, fun _ => (w.length - 1 : ℤ), []⟩ := by
      have hst : cfg_copy_end.state = some .copy := rfl
      have hinp : cfg_copy_end.inputSymbol = none :=
        inputSymbol_eq_none_of_boundary (Or.inr rfl)
      have hpos : moveInputPos (⟨w.length + 1, by omega⟩ : Fin (w.length + 2)) (-1) =
          ⟨w.length, by omega⟩ := by
        have hne : (⟨w.length + 1, by omega⟩ : Fin (w.length + 2)) ≠ 0 := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simpa only [SignType.neg_eq_neg_one, Nat.add_sub_cancel] using
          moveInputPos_neg_of_ne_left (⟨w.length + 1, by omega⟩ : Fin (w.length + 2)) hne
      rw [runFrom_one, step_of_state hst, hinp]
      simp only [palindromeTM, tr_ofTr, Action.apply]
      refine Cfg.ext rfl hpos rfl ?_ rfl
      funext _
      change (w.length : ℤ) + (-1) = (w.length - 1 : ℤ); omega
    have hrew := palindromeTM_rewind_loop w tapes (fun _ => (w.length - 1 : ℤ)) w.length le_rfl
    let cfg_rew_end : Cfg 1 Bool SimPalState w :=
      ⟨some .rewind, ⟨0, by omega⟩, tapes, fun _ => (w.length - 1 : ℤ), []⟩
    have hrew_end : palindromeTM.runFrom cfg_rew_end 1 =
        ⟨some .compare, ⟨1, by omega⟩, tapes, fun _ => (w.length - 1 - 0 : ℤ), []⟩ := by
      have hst : cfg_rew_end.state = some .rewind := rfl
      have hinp : cfg_rew_end.inputSymbol = none :=
        inputSymbol_eq_none_of_boundary (Or.inl rfl)
      have hpos : moveInputPos (⟨0, by omega⟩ : Fin (w.length + 2)) 1 = ⟨1, by omega⟩ := by
        simpa only [SignType.pos_eq_one] using
          moveInputPos_pos_of_ne_right (⟨0, by omega⟩ : Fin (w.length + 2)) (by dsimp; omega)
      rw [runFrom_one, step_of_state hst, hinp]
      simp only [palindromeTM, tr_ofTr, Action.apply, SignType.coe_zero, add_zero, sub_zero]
      exact Cfg.ext rfl hpos rfl rfl rfl
    have hcmp := palindromeTM_compare w 0 (Nat.zero_le _)
    have hreach : palindromeTM.runFrom (palindromeTM.initCfg w) (3 * w.length + 3) =
        palindromeTM.runFrom
          (⟨some .compare, ⟨0 + 1, by omega⟩, tapes,
            fun _ => (w.length - 1 - (0 : ℕ) : ℤ), []⟩ : Cfg 1 Bool SimPalState w)
          (w.length - 0 + 1) := by
      have h3 : 3 * w.length + 3 =
          w.length + (1 + (w.length + (1 + (w.length - 0 + 1)))) := by omega
      rw [h3, runFrom_add, hcopy, runFrom_add]
      change palindromeTM.runFrom
        (palindromeTM.runFrom cfg_copy_end 1) (w.length + (1 + (w.length - 0 + 1))) = _
      rw [hcopy_end, runFrom_add, hrew, runFrom_add]
      have hsub0 : (⟨w.length - w.length, by omega⟩ : Fin (w.length + 2)) = ⟨0, by omega⟩ :=
        Fin.ext (Nat.sub_self w.length)
      rw [hsub0]
      change palindromeTM.runFrom (palindromeTM.runFrom cfg_rew_end 1) (w.length - 0 + 1) = _
      rw [hrew_end]
      rfl
    have hstay := runFrom_eq_of_halt palindromeTM (palindromeTM.initCfg w)
      (by omega : 3 * w.length + 3 ≤ 3 * w.length + 4) (by rw [hreach]; exact hcmp.1)
    have hhalt : (palindromeTM.runFrom (palindromeTM.initCfg w) (3 * w.length + 4)).Halted := by
      rw [hstay, hreach]; exact hcmp.1
    have hout : (palindromeTM.runFrom (palindromeTM.initCfg w) (3 * w.length + 4)).output =
        [decide w.Palindrome] := by
      rw [hstay, hreach]
      exact hcmp.2.trans (by
        congr 1
        exact decide_eq_decide.2 (palindrome_iff_forall_getElem w).symm)
    refine ⟨⟨3 * w.length + 4, hhalt, hout⟩, runsInTime_of_halted hhalt, ?_⟩
    exact (runsInSpace_of_halted (s := 1 * (3 * w.length + 4 + 1)) hhalt
      (MultiTapeNTM.RunPath.space_le_mul_time_add_one (.ofDeterministic _ _ _))).mono (by omega)

end Turing.MultiTapeTM
