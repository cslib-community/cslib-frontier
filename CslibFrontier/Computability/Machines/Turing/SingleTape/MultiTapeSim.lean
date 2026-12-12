/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Machines.Turing.SingleTape.Deterministic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Deterministic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.TapeLemmas
import CslibFrontier.Computability.Machines.Turing.SingleTape.CrossingSequence
import CslibFrontier.Computability.Machines.Turing.SingleTape.PostTuringMachine
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Finite.Sum

/-!
# Linear-time binary multi-tape simulation of `SingleTapeTM`

This module simulates any deterministic single-tape Turing machine `tm : SingleTapeTM Symbol` over
an arbitrary finite tape alphabet `[Fintype Symbol]` that decides under its head
(`Cslib.Turing.SingleTapeTM.DecidesByHeadInTime`) by a binary multi-tape Turing machine
(`Turing.MultiTapeTM (trackCount Symbol) Bool (ToMultiState tm.State)`), using
`trackCount Symbol = ⌈log₂ |Symbol|⌉ + 1` lockstep binary work tapes in `2 * n + t + 3` steps.

For the reverse quadratic-time simulation of a multi-tape machine on a single tape, see
`Turing.MultiTapeTM.outputsWithinTime_toSingleTape` and
`Turing.MultiTapeTM.outputsWithinTime_toSingleTape_of_computesInTimeAndSpace` in
`CslibFrontier.Computability.Machines.Turing.MultiTape.ToSingleTape.Correct`; for a linear-time
2-tape binary palindrome decider and the resulting one-tape/two-tape time separation, see
`Turing.MultiTapeTM.computesInTimeAndSpace_palindromeDecider` and
`Turing.MultiTapeTM.palindrome_tape_separation` in
`CslibFrontier.Computability.Machines.Turing.MultiTape.Palindrome`.

## Main definitions

* `Cslib.Turing.SingleTapeTM.trackCount`: number of lockstep binary work tapes
  (`⌈log₂ |Symbol|⌉ + 1`) used to encode a finite tape alphabet `Symbol`.
* `Cslib.Turing.SingleTapeTM.ToMultiState`: control states of `toMultiTapeTM`.
* `Cslib.Turing.SingleTapeTM.toMultiTapeTM`: linear-time binary multi-tape simulation of a
  head-output single-tape decider over an arbitrary finite tape alphabet.

## Main results

* `Cslib.Turing.SingleTapeTM.computesInTimeAndSpace_toMultiTapeTM`: linear-time simulation of
  head-output single-tape deciders on binary `MultiTapeTM`.

## References

* [F. C. Hennie, *One-tape, off-line Turing machine computations*][Hennie1965]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [M. Sipser, *Introduction to the Theory of Computation*][Sipser2013]
-/

public section

open Cslib Cslib.Turing Relation
open _root_.Turing _root_.Turing.MultiTapeTM

namespace Cslib.Turing.SingleTapeTM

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
    rcases (finFunctionFinEquiv (m := 2) (n := trackCount Symbol)).symm _ i with ⟨_ | _ | _, hd⟩
    · rfl
    · rfl
    · omega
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
    (yes : Symbol) (x : List Bool) :
    ∀ (m : ℕ) (hm : m ≤ x.length),
      (toMultiTapeTM tm ι yes).runFrom ((toMultiTapeTM tm ι yes).initCfg x) m =
        ⟨some (if m = 0 then .start else .copy), ⟨m + 1, by omega⟩,
          fun i p => if h : 0 ≤ p ∧ p < m then encodeOptSym (some (ι (x[p.toNat]'(by omega)))) i
            else none,
          fun _ => (m : ℤ), []⟩ := by
  intro m
  induction m with
  | zero =>
    intro _
    refine _root_.Turing.Cfg.ext rfl (Fin.ext ?_) ?_ rfl rfl
    · exact (Fin.val_one' _).trans (Nat.mod_eq_of_lt (by omega))
    · funext i p
      simp [MultiTapeNTM.initCfg, Cfg.init, runFrom]
  | succ m ih =>
    intro hm
    rw [runFrom_succ, ih (by omega)]
    have hlt : m < x.length := by omega
    let cfg_m : _root_.Turing.Cfg (trackCount Symbol) Bool (ToMultiState tm.State) x :=
      ⟨some (if m = 0 then .start else .copy), ⟨m + 1, by omega⟩,
        fun i p => if h : 0 ≤ p ∧ p < m then encodeOptSym (some (ι (x[p.toNat]'(by omega)))) i
          else none,
        fun _ => (m : ℤ), []⟩
    have hinp : cfg_m.inputSymbol = some x[m] :=
      inputSymbolInner m (by dsimp [cfg_m]; omega) hlt
    have hpos : moveInputPos (⟨m + 1, by omega⟩ : Fin (x.length + 2)) 1 =
        ⟨m + 1 + 1, by omega⟩ := by
      simpa only [SignType.pos_eq_one] using
        moveInputPos_pos_of_ne_right (⟨m + 1, by omega⟩ : Fin (x.length + 2)) (by dsimp; omega)
    have htr : ∀ work, (toMultiTapeTM tm ι yes).tr (if m = 0 then .start else .copy) (some x[m])
        work = ⟨1, fun i => (some (encodeOptSym (some (ι x[m])) i), 1), none, some .copy⟩ := by
      intro work
      split_ifs <;> simp [toMultiTapeTM, tr_ofTr]
    change (toMultiTapeTM tm ι yes).step cfg_m = _
    rw [step_of_state rfl, hinp, htr]
    simp only [Action.apply, Nat.succ_ne_zero, ↓reduceIte]
    refine _root_.Turing.Cfg.ext rfl hpos ?_ ?_ rfl
    · funext i p
      simp only [cfg_m, Function.update_apply]
      by_cases hp : p = m
      · subst hp
        have hcond : (0 : ℤ) ≤ m ∧ (m : ℤ) < (m + 1 : ℕ) := by omega
        rw [ite_eq_left rfl, dite_eq_left hcond]
        simp
      · rw [ite_eq_right hp]
        by_cases h1 : 0 ≤ p ∧ p < (m : ℤ)
        · rw [dite_eq_left h1, dite_eq_left (by omega : 0 ≤ p ∧ p < ((m + 1 : ℕ) : ℤ))]
        · rw [dite_eq_right h1, dite_eq_right (by omega : ¬ (0 ≤ p ∧ p < ((m + 1 : ℕ) : ℤ)))]
    · funext i
      change (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ)
      omega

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
    have hcopy := toMultiTapeTM_copy_loop tm ι yes x x.length le_rfl
    simp only [hx, ↓reduceIte] at hcopy
    rw [hsplit, runFrom_add, runFrom_add, runFrom_add, hcopy]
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

end Cslib.Turing.SingleTapeTM
