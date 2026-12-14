/-
Copyright (c) 2026 Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick L. Leppelmeier
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UniformAC0Converse.Machine
public import Mathlib.Data.Nat.Size

import Mathlib.Tactic.Linarith

/-!
# Setup, length discovery, and register primitives for `UniformAC0Converse`

This module verifies Phases 1–3 of `ac0Machine`:

1. **Short inputs and `FindMax` length discovery** (`ac0Machine_short`, `findMax_*`): handles
   inputs of length `< 2` in at most two steps, and on inputs of length `≥ 2` computes `|w| - 1`
   in `L = Nat.size (|w| - 1)` little-endian bits via exponential doubling followed by binary
   search. Like the alternating FO-to-machine construction in
   `CslibFrontier.Computability.Complexity.Classes.LogarithmicTimeHierarchy.AlternatingLogTime`,
   both prefixes discover `|w| - 1` in `O(log |w|)` steps, but `ac0Machine` runs its `FindMax`
   phase directly over the shared `9 + 2 * kTM`-tape `AC0State` bank (with dedicated `tN`, `tW`,
   `tU`, `tG`, `tJ`, `tU'`, `tSc`, `tIn`, `tBnd` registers alongside simulation and visited tapes)
   so the discovered bit-length `L` feeds immediately into the `W`-bit width ruler on `tW` and
   the register-width `n` on `tN` without re-packing or re-indexing tapes.
2. **Width ruler and `n` construction** (`init_prefix_run`): builds `tapeBits W 0` on `tW` and
   `tapeBits W |w|` on `tN`.
3. **Register primitives** (`eval_cmp_run`, `eval_sub_run`, `eval_guess*`, `eval_erase*`,
   `eval_moveU'ToU_run`, `eval_copyIdx_readIdx_run`).
-/

public section

open Cslib Cslib.BitString Cslib.Complexity Cslib.Complexity.RandomAccessAltMachine
open _root_.Turing _root_.Turing.MultiTapeTM

namespace Cslib.Circuits.Boolean

/-! ### Phase 1: Short inputs and `FindMax` prefix -/

private theorem ac0_initCfg_eq {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw) :
    (ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos).initCfg =
      ({} : TapeState kTM).toCfg (.inl .checkZero) 0 := by
  dsimp only [RandomAccessAltMachine.initCfg, TapeState.toCfg]
  rw [mkWork_const, mkWork_const]

private theorem ac0Machine_short_step1 {kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (b0 b10 b11 : Bool) (Kw Cw d : ℕ)
    (Kwpos : 0 < Kw) (Cwpos : 0 < Cw) (w : List Bool) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    ∀ b, M.next w b M.initCfg =
      (match w with
        | [] => ({} : TapeState kTM).toCfg (.inr (.inr (.inl (if b0 then .acc else .rej)))) 1
        | bFirst :: _ => ({ idxT := tapeBits 1 1 } : TapeState kTM).toCfg
            (.inl (.checkOne bFirst)) 1) := by
  intro M b
  cases w with
  | nil =>
    have hnext := next_toCfg_of_action M [] b ({} : TapeState kTM) (.inl .checkZero) 0
      { next := .inr (.inr (.inl (if b0 then .acc else .rej))) } (Or.inl rfl) rfl
    rw [ac0_initCfg_eq, hnext]
    rfl
  | cons bFirst w' =>
    have hupd : Function.update (fun _ : ℤ => (none : Option Bool)) 0 (some true) =
        tapeBits 1 1 := by
      funext z
      by_cases hz : z = 0
      · subst hz
        rw [Function.update_self]
        rfl
      · rw [Function.update_of_ne hz, tapeBits_none (by omega)]
    have hnext := next_toCfg_of_action M (bFirst :: w') b ({} : TapeState kTM)
      (.inl .checkZero) 0 { next := .inl (.checkOne bFirst), iWrite := some (some true) }
      (Or.inl rfl) rfl
    rw [ac0_initCfg_eq, hnext]
    congr 1
    simp only [TapeState.applyAct, updTape, SignType.coe_zero, add_zero, hupd]

private theorem ac0Machine_short_one {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d Ttot : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    (hT : 2 ≤ Ttot) (bFirst : Bool) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    M.RunsInTimeAndAlt [bFirst] Ttot 0 ∧
    (M.AcceptsWithin [bFirst] Ttot M.initCfg ↔
      (if bFirst then b11 else b10) = true) := by
  intro M
  have h1 := ac0Machine_short_step1 tm b0 b10 b11 Kw Cw d Kwpos Cwpos [bFirst]
  have h2 : ∀ b, M.next [bFirst] b
      (({ idxT := tapeBits 1 1 } : TapeState kTM).toCfg (.inl (.checkOne bFirst)) 1) =
      ({ idxT := tapeBits 1 1 } : TapeState kTM).toCfg
        (.inr (.inr (.inl (if (if bFirst then b11 else b10) then .acc else .rej)))) 2 := by
    intro b
    have ha : (({ idxT := tapeBits 1 1 } : TapeState kTM).toCfg
        (.inl (.checkOne bFirst) : AC0State Kw Cw d kTM StateTM) 1).indexAddr = 1 :=
      lsbValue_readIndexBits_tapeBits (L := 1) (v := 1) (fuel := 2) (by decide) (by decide)
    have hnext := next_toCfg_of_action M [bFirst] b ({ idxT := tapeBits 1 1 } : TapeState kTM)
      (.inl (.checkOne bFirst)) 1
      { next := .inr (.inr (.inl (if (if bFirst then b11 else b10) then .acc else .rej))) }
      (Or.inl rfl) (by rw [ha]; rfl)
    rw [hnext]
    simp only [TapeState.applyAct, updTape, SignType.coe_zero, add_zero]
  have dr := (DetExRun.single M [bFirst] rfl h1).trans (DetExRun.single M [bFirst] rfl h2) rfl
  refine ⟨stepCoins_altCount_extend M [bFirst] hT (fun bs hbs => by
    obtain ⟨hs, ha⟩ := dr.1 bs hbs
    rw [hs]
    cases hb : (if bFirst then b11 else b10)
    · change M.altCount [bFirst] bs M.initCfg ≤ _ at ha
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at ha
      exact ⟨Or.inr rfl, ha⟩
    · change M.altCount [bFirst] bs M.initCfg ≤ _ at ha
      simp only [hb, ↓reduceIte, reduceCtorEq] at ha
      exact ⟨Or.inl rfl, ha⟩), ?_⟩
  have hacc := dr.2 (Ttot - 2)
  rw [show Ttot = 2 + (Ttot - 2) by omega, hacc]
  cases bFirst <;> cases b10 <;> cases b11 <;>
    first
    | exact ⟨fun h => absurd h (not_acceptsWithin_of_reject M _ _ rfl), fun h => by cases h⟩
    | exact ⟨fun _ => rfl, fun _ => acceptsWithin_of_accept M _ _ rfl⟩

/-- Short-input (`|w| < 2`) halting and acceptance specification for `ac0Machine`. -/
theorem ac0Machine_short {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d Ttot : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    (hT : 2 ≤ Ttot) {w : List Bool} (hw : w.length < 2) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    M.RunsInTimeAndAlt w Ttot 0 ∧
    (M.AcceptsWithin w Ttot M.initCfg ↔
      (match w with
        | [] => b0
        | [false] => b10
        | [true] => b11
        | _ => false) = true) := by
  intro M
  rcases w with _ | ⟨bFirst, _ | ⟨_, _⟩⟩
  · have h1 := ac0Machine_short_step1 tm b0 b10 b11 Kw Cw d Kwpos Cwpos []
    have dr := DetExRun.single M [] rfl h1
    refine ⟨stepCoins_altCount_extend M [] (by omega : 1 ≤ Ttot) (fun bs hbs => by
      obtain ⟨hs, ha⟩ := dr.1 bs hbs
      rw [hs]
      cases b0
      · change M.altCount [] bs M.initCfg ≤ _ at ha
        simp only [reduceCtorEq, ↓reduceIte] at ha
        exact ⟨Or.inr rfl, ha⟩
      · change M.altCount [] bs M.initCfg ≤ _ at ha
        simp only [reduceCtorEq, ↓reduceIte] at ha
        exact ⟨Or.inl rfl, ha⟩), ?_⟩
    have hacc := dr.2 (Ttot - 1)
    rw [show Ttot = 1 + (Ttot - 1) by omega, hacc]
    cases b0
    · exact ⟨fun h => absurd h (not_acceptsWithin_of_reject M [] _ rfl), fun h => by cases h⟩
    · exact ⟨fun _ => rfl, fun _ => acceptsWithin_of_accept M [] _ rfl⟩
  · cases bFirst with
    | false => exact ac0Machine_short_one tm b0 b10 b11 Kw Cw d Ttot Kwpos Cwpos hT false
    | true => exact ac0Machine_short_one tm b0 b10 b11 Kw Cw d Ttot Kwpos Cwpos hT true
  · simp only [List.length_cons] at hw
    omega

private def bsVal (n p : ℕ) : ℕ := ((n - 1) / 2 ^ p) * 2 ^ p

private theorem bsVal_bit (n p j : ℕ) :
    (bsVal n p).testBit j = if p ≤ j then (n - 1).testBit j else false := by
  dsimp only [bsVal]
  rw [Nat.testBit_mul_two_pow]
  by_cases hpj : p ≤ j
  · simp only [hpj, ↓reduceIte, decide_true, Bool.true_and, Nat.testBit_div_two_pow,
      Nat.sub_add_cancel hpj]
  · simp only [hpj, ↓reduceIte, decide_false, Bool.false_and]

private theorem findMax_doubling_step {kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (b0 b10 b11 : Bool) (Kw Cw d : ℕ)
    (Kwpos : 0 < Kw) (Cwpos : 0 < Cw) {w : List Bool} {r st : ℕ}
    (hlt : 2 ^ (1 + r) < w.length) (hr : 1 + r ≤ st) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetExRun M w 2
      (({ idxT := tapeBits (1 + r) 0, idxP := (1 + r : ℕ) } : TapeState kTM).toCfg
        (.inl .dblWrite) st)
      (({ idxT := tapeBits (1 + r + 1) 0, idxP := (1 + r + 1 : ℕ) } : TapeState kTM).toCfg
        (.inl .dblWrite) (st + 2)) := by
  intro M
  have hupd_pow2 : Function.update (tapeBits (1 + r) 0) (1 + r : ℕ) (some true) =
      tapeBits (1 + r + 1) (2 ^ (1 + r)) := by
    rw [tapeBits_eq_of_mod_eq (v := 2 ^ (1 + r)) (by simp only [Nat.zero_mod, Nat.mod_self]),
      ← (by simp only [Nat.testBit_two_pow, decide_true] : (2 ^ (1 + r)).testBit (1 + r) = true),
      tapeBits_update_bit]
  have hclear_pow2 : Function.update (tapeBits (1 + r + 1) (2 ^ (1 + r))) (1 + r : ℕ)
      (some false) = tapeBits (1 + r + 1) 0 :=
    tapeBits_update_cell (Nat.lt_succ_self (1 + r)) (Nat.zero_testBit _) fun i _ hne => by
      simp only [Nat.zero_testBit, Nat.testBit_two_pow, decide_eq_false hne.symm]
  have hs1 : ∀ b, M.next w b
      (({ idxT := tapeBits (1 + r) 0, idxP := (1 + r : ℕ) } : TapeState kTM).toCfg
        (.inl .dblWrite) st) =
      ({ idxT := tapeBits (1 + r + 1) (2 ^ (1 + r)), idxP := (1 + r : ℕ) } : TapeState kTM).toCfg
        (.inl .dblCheck) (st + 1) := by
    intro b
    have hnext := next_toCfg_of_action M w b
      ({ idxT := tapeBits (1 + r) 0, idxP := (1 + r : ℕ) } : TapeState kTM) (.inl .dblWrite) st
      { next := .inl .dblCheck, iWrite := some (some true) } (Or.inl rfl) rfl
    rw [hnext]
    congr 1
    simp only [TapeState.applyAct, updTape, SignType.coe_zero, add_zero, hupd_pow2]
  have hs2 : ∀ b, M.next w b
      (({ idxT := tapeBits (1 + r + 1) (2 ^ (1 + r)), idxP := (1 + r : ℕ) } : TapeState kTM).toCfg
        (.inl .dblCheck) (st + 1)) =
      ({ idxT := tapeBits (1 + r + 1) 0, idxP := (1 + r + 1 : ℕ) } : TapeState kTM).toCfg
        (.inl .dblWrite) (st + 2) := by
    intro b
    have haddr : (({ idxT := tapeBits (1 + r + 1) (2 ^ (1 + r)), idxP := (1 + r : ℕ) } :
        TapeState kTM).toCfg (.inl .dblCheck : AC0State Kw Cw d kTM StateTM)
          (st + 1)).indexAddr = 2 ^ (1 + r) :=
      lsbValue_readIndexBits_tapeBits
        (by
          dsimp only [TapeState.toCfg]
          omega)
        (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    have hnext := next_toCfg_of_action M w b
      ({ idxT := tapeBits (1 + r + 1) (2 ^ (1 + r)), idxP := (1 + r : ℕ) } : TapeState kTM)
      (.inl .dblCheck) (st + 1)
      { next := .inl .dblWrite, iWrite := some (some false), iDir := 1 } (Or.inl rfl)
      (by
        rw [haddr, List.getElem?_eq_getElem hlt])
    rw [hnext]
    congr 1
    simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
      hclear_pow2]
    simp only [Nat.cast_add, Nat.cast_one, add_assoc]
  exact (DetExRun.single M w rfl hs1).trans (DetExRun.single M w rfl hs2) rfl

private theorem findMax_doubling_tail {kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (b0 b10 b11 : Bool) (Kw Cw d : ℕ)
    (Kwpos : 0 < Kw) (Cwpos : 0 < Cw) {w : List Bool} (hw : 2 ≤ w.length) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let L := Nat.size (w.length - 1)
    DetExRun M w 3
      (({ idxT := tapeBits L 0, idxP := (L : ℕ) } : TapeState kTM).toCfg (.inl .dblWrite)
        (2 + 2 * (L - 1)))
      (({ idxT := tapeBits L (bsVal w.length (L - 1)), idxP := (L - 1 : ℕ) - 1 } :
        TapeState kTM).toCfg (.inl .bsSet) (2 + 2 * (L - 1) + 3)) := by
  intro M L
  have hLpos : 1 ≤ L := Nat.size_pos.mpr (by omega)
  have hpow_hi : w.length - 1 < 2 ^ L := Nat.lt_size_self (w.length - 1)
  have hpow_lo : 2 ^ (L - 1) ≤ w.length - 1 :=
    Nat.not_lt.mp fun hlt => Nat.not_lt.mpr (Nat.size_le.mpr hlt) (Nat.sub_lt hLpos Nat.zero_lt_one)
  let c0 := ({ idxT := tapeBits L 0, idxP := (L : ℕ) } : TapeState kTM).toCfg
    (.inl .dblWrite : AC0State Kw Cw d kTM StateTM) (2 + 2 * (L - 1))
  let c1 := ({ idxT := tapeBits (L + 1) (2 ^ L), idxP := (L : ℕ) } : TapeState kTM).toCfg
    (.inl .dblCheck : AC0State Kw Cw d kTM StateTM) (2 + 2 * (L - 1) + 1)
  let c2 := ({ idxT := tapeBits L 0, idxP := (L - 1 : ℕ) } : TapeState kTM).toCfg
    (.inl .bsInit : AC0State Kw Cw d kTM StateTM) (2 + 2 * (L - 1) + 2)
  let c3 := ({ idxT := tapeBits L (bsVal w.length (L - 1)), idxP := (L - 1 : ℕ) - 1 } :
    TapeState kTM).toCfg (.inl .bsSet : AC0State Kw Cw d kTM StateTM) (2 + 2 * (L - 1) + 3)
  have h3 : DetExRun M w 1 c0 c1 := DetExRun.single M w rfl fun b => by
    have hupd : Function.update (tapeBits L 0) (L : ℤ) (some true) = tapeBits (L + 1) (2 ^ L) := by
      rw [tapeBits_eq_of_mod_eq (v := 2 ^ L) (by simp only [Nat.zero_mod, Nat.mod_self]),
        ← (by simp only [Nat.testBit_two_pow, decide_true] : (2 ^ L).testBit L = true),
        tapeBits_update_bit]
    rw [next_toCfg_of_action M w b _ (.inl .dblWrite) _
      { next := .inl .dblCheck, iWrite := some (some true) } (Or.inl rfl) rfl]
    dsimp only [c1]
    simp only [TapeState.applyAct, updTape, SignType.coe_zero, add_zero, hupd]
  have h4 : DetExRun M w 1 c1 c2 := DetExRun.single M w rfl fun b => by
    have haddr : c1.indexAddr = 2 ^ L := lsbValue_readIndexBits_tapeBits
      (by
        dsimp only [c1, TapeState.toCfg]
        omega)
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self L))
    rw [next_toCfg_of_action M w b _ (.inl .dblCheck) _
      { next := .inl .bsInit, iWrite := some none, iDir := -1 } (Or.inl rfl) (by
        rw [haddr, List.getElem?_eq_none (by omega)])]
    dsimp only [c2]
    simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
      tapeBits_update_none]
    congr 1
    congr 1
    · exact tapeBits_eq_of_mod_eq (by simp only [Nat.mod_self, Nat.zero_mod])
    · omega
  have h5 : DetExRun M w 1 c2 c3 := DetExRun.single M w rfl fun b => by
    have hdiv : (w.length - 1) / 2 ^ (L - 1) = 1 := Nat.div_eq_of_lt_le
      (by simpa only [one_mul] using hpow_lo)
      (hpow_hi.trans_eq (by rw [← pow_succ', Nat.sub_add_cancel hLpos]))
    have hbs : bsVal w.length (L - 1) = 2 ^ (L - 1) := by simp only [bsVal, hdiv, one_mul]
    rw [next_toCfg_of_action M w b _ (.inl .bsInit) _
      { next := .inl .bsSet, iWrite := some (some true), iDir := -1 } (Or.inl rfl) rfl]
    dsimp only [c3]
    congr 1
    simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero, hbs,
      sub_eq_add_neg]
    congr 1
    exact tapeBits_update_cell (by omega : L - 1 < L)
      (by simp only [Nat.testBit_two_pow, decide_true])
      fun i _ hne => by simp only [Nat.zero_testBit, Nat.testBit_two_pow, decide_eq_false hne.symm]
  exact (h3.trans h4 rfl).trans h5 rfl

private theorem findMax_doubling {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {bFirst bSecond : Bool} {w'' : List Bool} :
    let w := bFirst :: bSecond :: w''
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let L := Nat.size (w.length - 1)
    DetExRun M w (2 + 2 * (L - 1) + 3) M.initCfg
      (({ idxT := tapeBits L (bsVal w.length (L - 1)), idxP := (L - 1 : ℕ) - 1 } :
        TapeState kTM).toCfg (.inl .bsSet) (2 + 2 * (L - 1) + 3)) := by
  intro w M L
  have hw : 2 ≤ w.length := Nat.le_add_left 2 w''.length
  have hLpos : 1 ≤ L := Nat.size_pos.mpr (by omega)
  have hpow_lo : 2 ^ (L - 1) ≤ w.length - 1 :=
    Nat.not_lt.mp fun hlt => Nat.not_lt.mpr (Nat.size_le.mpr hlt) (Nat.sub_lt hLpos Nat.zero_lt_one)
  have h1 := ac0Machine_short_step1 tm b0 b10 b11 Kw Cw d Kwpos Cwpos w
  have h01 : DetExRun M w 1 M.initCfg
      (({ idxT := tapeBits 1 1, idxP := 0 } : TapeState kTM).toCfg (.inl (.checkOne bFirst)) 1) :=
    DetExRun.single M w rfl fun b => by simpa only [w] using h1 b
  have h12 : ∀ b, M.next w b
      (({ idxT := tapeBits 1 1, idxP := 0 } : TapeState kTM).toCfg (.inl (.checkOne bFirst)) 1) =
      ({ idxT := tapeBits 1 0, idxP := 1 } : TapeState kTM).toCfg (.inl .dblWrite) 2 := by
    intro b
    have haddr : (({ idxT := tapeBits 1 1, idxP := 0 } : TapeState kTM).toCfg
        (.inl (.checkOne bFirst) : AC0State Kw Cw d kTM StateTM) 1).indexAddr = 1 :=
      lsbValue_readIndexBits_tapeBits (L := 1) (v := 1) (fuel := 2) (by decide) (by decide)
    have hnext := next_toCfg_of_action M w b
      ({ idxT := tapeBits 1 1, idxP := 0 } : TapeState kTM) (.inl (.checkOne bFirst)) 1
      { next := .inl .dblWrite, iWrite := some (some false), iDir := 1 }
      (Or.inl rfl) (by
        rw [haddr]
        rfl)
    rw [hnext]
    congr 1
    simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero]
    congr 1
    exact tapeBits_update_cell (j := 0) (by decide) rfl
      fun i hi hne => absurd (Nat.le_zero.mp (Nat.lt_succ_iff.mp hi)) hne
  have hdbl := DetExRun.iterate M w 2
    (fun r => ({ idxT := tapeBits (1 + r) 0, idxP := (1 + r : ℕ) } : TapeState kTM).toCfg
      (.inl .dblWrite) (2 + 2 * r)) (L - 1) (fun _ _ => rfl) fun r hr => by
      have hlt : 2 ^ (1 + r) < w.length :=
        lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : 1 + r ≤ L - 1)) (by omega)
      have h := findMax_doubling_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos
        (st := 2 + 2 * r) hlt (by omega)
      rw [show 2 + 2 * r + 2 = 2 + 2 * (r + 1) by omega] at h
      exact h
  have hL_eq : 1 + (L - 1) = L := by omega
  have hdbl' : DetExRun M w (2 * (L - 1))
      (({ idxT := tapeBits 1 0, idxP := 1 } : TapeState kTM).toCfg (.inl .dblWrite) 2)
      (({ idxT := tapeBits L 0, idxP := (L : ℕ) } : TapeState kTM).toCfg (.inl .dblWrite)
        (2 + 2 * (L - 1))) := by
    simpa only [Nat.add_zero, Nat.cast_one, mul_zero, hL_eq] using hdbl
  have htail := findMax_doubling_tail tm b0 b10 b11 Kw Cw d Kwpos Cwpos hw
  exact (show 1 + 1 + 2 * (L - 1) + 3 = 2 + 2 * (L - 1) + 3 by omega) ▸
    ((h01.trans (DetExRun.single M w rfl h12) rfl).trans hdbl' rfl).trans htail rfl

private theorem findMax_binsearch_cand {w : List Bool} (hw : 2 ≤ w.length) {p : ℕ}
    (hp : p < Nat.size (w.length - 1)) :
    let L := Nat.size (w.length - 1)
    let candVal := bsVal w.length (p + 1) + 2 ^ p
    candVal < 2 ^ L ∧
    (∀ j, candVal.testBit j = if j = p then true else (bsVal w.length (p + 1)).testBit j) ∧
    ((w[candVal]?).isSome = (w.length - 1).testBit p) := by
  intro L candVal
  have hpow_hi : w.length - 1 < 2 ^ L := Nat.lt_size_self (w.length - 1)
  have hlow : (2 ^ p : ℕ) < 2 ^ (p + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self p)
  have hcand_lt : candVal < 2 ^ L := by
    have hdiv_lt : (w.length - 1) / 2 ^ (p + 1) < 2 ^ (L - (p + 1)) :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
        (by rwa [← pow_add, show L - (p + 1) + (p + 1) = L by omega])
    have h1' : candVal < ((w.length - 1) / 2 ^ (p + 1) + 1) * 2 ^ (p + 1) := by
      dsimp only [candVal, bsVal]
      rw [Nat.succ_mul]
      omega
    exact h1'.trans_le ((Nat.mul_le_mul_right _ hdiv_lt).trans_eq
      (by rw [← pow_add, show L - (p + 1) + (p + 1) = L by omega]))
  have hcand_bit (j : ℕ) :
      candVal.testBit j = if j = p then true else (bsVal w.length (p + 1)).testBit j := by
    dsimp only [candVal]
    conv_lhs =>
      rw [show bsVal w.length (p + 1) = 2 ^ (p + 1) * ((w.length - 1) / 2 ^ (p + 1)) from
        Nat.mul_comm _ _, Nat.testBit_two_pow_mul_add _ hlow]
    by_cases hjp : j = p
    · subst hjp
      simp only [Nat.lt_succ_self, ↓reduceIte, Nat.testBit_two_pow, decide_true]
    · simp only [hjp, ↓reduceIte, bsVal_bit]
      by_cases hj : j < p + 1
      · simp only [hj, ↓reduceIte, Nat.testBit_two_pow, decide_eq_false (Ne.symm hjp),
          show ¬ (p + 1 ≤ j) by omega]
      · simp only [hj, ↓reduceIte, show p + 1 ≤ j by omega, Nat.testBit_div_two_pow,
          Nat.sub_add_cancel (by omega : p + 1 ≤ j)]
  have hcand_iff : candVal < w.length ↔ (w.length - 1).testBit p = true := by
    have hrem : (w.length - 1) / 2 ^ (p + 1) * 2 ^ (p + 1) +
        (w.length - 1) % 2 ^ (p + 1) = w.length - 1 := by
      simpa only [Nat.mul_comm] using Nat.div_add_mod (w.length - 1) (2 ^ (p + 1))
    have hmod : (w.length - 1) % 2 ^ (p + 1) =
        (w.length - 1) % 2 ^ p + ((w.length - 1).testBit p).toNat * 2 ^ p := by
      rw [Nat.mod_pow_succ, Nat.toNat_testBit, Nat.mul_comm (2 ^ p), Nat.add_comm]
    have hcv : candVal + (w.length - 1) % 2 ^ (p + 1) = (w.length - 1) + 2 ^ p := by
      dsimp only [candVal, bsVal]
      omega
    cases hbit : (w.length - 1).testBit p <;>
      simp only [hbit, Bool.false_eq_true, Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul,
        add_zero] at hmod ⊢
    · rw [hmod] at hcv
      exact iff_false_intro (by omega)
    · rw [hmod] at hcv
      exact iff_true_intro (by omega)
  refine ⟨hcand_lt, hcand_bit, ?_⟩
  by_cases hlt : candVal < w.length
  · rw [List.getElem?_eq_getElem hlt, Option.isSome_some, (hcand_iff.mp hlt).symm]
  · rw [List.getElem?_eq_none (by omega), Option.isSome_none,
      (Bool.eq_false_iff.mpr (mt hcand_iff.mpr hlt)).symm]

private theorem findMax_binsearch_step {kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (b0 b10 b11 : Bool) (Kw Cw d : ℕ)
    (Kwpos : 0 < Kw) (Cwpos : 0 < Cw) {w : List Bool} (hw : 2 ≤ w.length)
    {p st : ℕ} (hp : p < Nat.size (w.length - 1)) (hst : Nat.size (w.length - 1) ≤ st) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let L := Nat.size (w.length - 1)
    DetExRun M w 2
      (({ idxT := tapeBits L (bsVal w.length (p + 1)), idxP := (p : ℤ) } : TapeState kTM).toCfg
        (.inl .bsSet) st)
      (({ idxT := tapeBits L (bsVal w.length p), idxP := (p : ℤ) - 1 } : TapeState kTM).toCfg
        (.inl .bsSet) (st + 2)) := by
  intro M L
  obtain ⟨hcand_lt, hcand_bit, hisSome⟩ := findMax_binsearch_cand hw hp
  let candVal := bsVal w.length (p + 1) + 2 ^ p
  have hs1 : ∀ b, M.next w b
      (({ idxT := tapeBits L (bsVal w.length (p + 1)), idxP := (p : ℤ) } : TapeState kTM).toCfg
        (.inl .bsSet) st) =
      ({ idxT := tapeBits L candVal, idxP := (p : ℤ) } : TapeState kTM).toCfg
        (.inl .bsTest) (st + 1) := by
    intro b
    have hnext := next_toCfg_of_action M w b
      ({ idxT := tapeBits L (bsVal w.length (p + 1)), idxP := (p : ℤ) } : TapeState kTM)
      (.inl .bsSet) st { next := .inl .bsTest, iWrite := some (some true) } (Or.inl rfl)
      (by
        dsimp only [M, L]
        simp only [findMaxAct, tapeBits_at hp])
    rw [hnext]
    congr 1
    simp only [TapeState.applyAct, updTape, SignType.coe_zero, add_zero]
    congr 1
    exact tapeBits_update_cell hp (by simp only [candVal, hcand_bit, ↓reduceIte])
      fun i _ hne => by simp only [candVal, hcand_bit, hne, ↓reduceIte]
  have hs2 : ∀ b, M.next w b
      (({ idxT := tapeBits L candVal, idxP := (p : ℤ) } : TapeState kTM).toCfg
        (.inl .bsTest) (st + 1)) =
      ({ idxT := tapeBits L (bsVal w.length p), idxP := (p : ℤ) - 1 } : TapeState kTM).toCfg
        (.inl .bsSet) (st + 2) := by
    intro b
    have haddr : (({ idxT := tapeBits L candVal, idxP := (p : ℤ) } : TapeState kTM).toCfg
        (.inl .bsTest : AC0State Kw Cw d kTM StateTM) (st + 1)).indexAddr = candVal :=
      lsbValue_readIndexBits_tapeBits (by
        dsimp only [TapeState.toCfg]
        omega) hcand_lt
    have hnext := next_toCfg_of_action M w b
      ({ idxT := tapeBits L candVal, idxP := (p : ℤ) } : TapeState kTM) (.inl .bsTest) (st + 1)
      { next := .inl .bsSet, iWrite := some (some ((w.length - 1).testBit p)), iDir := -1 }
      (Or.inl rfl) (by
        rw [haddr, ← hisSome])
    rw [hnext]
    congr 1
    simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
      sub_eq_add_neg]
    congr 1
    exact tapeBits_update_cell hp (by simp only [bsVal_bit, le_rfl, ↓reduceIte])
      fun i _ hne => by
        rw [hcand_bit, bsVal_bit, bsVal_bit]
        simp only [hne, ↓reduceIte]
        by_cases hi1 : p + 1 ≤ i <;> by_cases hi0 : p ≤ i <;>
          simp only [hi1, hi0, ↓reduceIte] <;> omega
  exact (DetExRun.single M w rfl hs1).trans (DetExRun.single M w rfl hs2) rfl

private theorem findMax_binsearch {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} (hw : 2 ≤ w.length) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let L := Nat.size (w.length - 1)
    DetExRun M w (2 * (L - 1))
      (({ idxT := tapeBits L (bsVal w.length (L - 1)), idxP := (L - 1 : ℕ) - 1 } :
        TapeState kTM).toCfg (.inl .bsSet) (2 + 2 * (L - 1) + 3))
      (({ idxT := tapeBits L (w.length - 1), idxP := -1 } : TapeState kTM).toCfg
        (.inl .bsSet) (2 + 2 * (L - 1) + 3 + 2 * (L - 1))) := by
  intro M L
  have hLpos : 1 ≤ L := Nat.size_pos.mpr (by omega)
  have h := DetExRun.iterate_down M w 2
    (fun k' => ({ idxT := tapeBits L (bsVal w.length k'), idxP := (k' : ℤ) - 1 } :
      TapeState kTM).toCfg (.inl .bsSet) (2 + 2 * (L - 1) + 3 + 2 * ((L - 1) - k')))
    (L - 1) (fun _ _ => rfl) fun k' hk' => by
      have hcast : (((k' + 1 : ℕ) : ℤ) - 1) = (k' : ℤ) := by
        push_cast
        omega
      simpa only [hcast, show 2 + 2 * (L - 1) + 3 + 2 * ((L - 1) - (k' + 1)) + 2 =
          2 + 2 * (L - 1) + 3 + 2 * ((L - 1) - k') by omega] using
        findMax_binsearch_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos hw (p := k')
          (st := 2 + 2 * (L - 1) + 3 + 2 * ((L - 1) - (k' + 1))) (by omega) (by
            dsimp only [L]
            omega)
  simpa only [Nat.sub_self, mul_zero, add_zero, Nat.cast_zero, zero_sub, Nat.sub_zero,
    bsVal, pow_zero, Nat.div_one, mul_one] using h

private theorem findMax_copyOut_loop {kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (b0 b10 b11 : Bool) (Kw Cw d : ℕ)
    (Kwpos : 0 < Kw) (Cwpos : 0 < Cw) {w : List Bool} (L st1 : ℕ) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetExRun M w L
      (({ idxT := tapeBits L (w.length - 1), idxP := 0, tSc := tapeBits 0 (w.length - 1),
          pSc := 0 } : TapeState kTM).toCfg (.inl .copyOut) st1)
      (({ idxT := tapeBits L (w.length - 1), idxP := (L : ℤ), tSc := tapeBits L (w.length - 1),
          pSc := (L : ℤ) } : TapeState kTM).toCfg (.inl .copyOut) (st1 + L)) := by
  intro M
  have h := DetExRun.iterate M w 1
    (fun i =>
      ({ idxT := tapeBits L (w.length - 1), idxP := (i : ℤ),
         tSc := tapeBits i (w.length - 1), pSc := (i : ℤ) } : TapeState kTM).toCfg
        (.inl .copyOut) (st1 + i))
    L (fun _ _ => rfl) fun i hi => DetExRun.single M w rfl fun b => by
        have hnext := next_toCfg_of_action M w b
          ({ idxT := tapeBits L (w.length - 1), idxP := (i : ℤ),
             tSc := tapeBits i (w.length - 1), pSc := (i : ℤ) } : TapeState kTM)
          (.inl .copyOut) (st1 + i)
          { next := .inl .copyOut, iDir := 1,
            wSc := some (some ((w.length - 1).testBit i)), dSc := 1 }
          (Or.inl rfl) (by
            dsimp only [M]
            simp only [findMaxAct, tapeBits_at hi])
        rw [hnext]
        congr 1
        simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
          tapeBits_update_bit, Nat.cast_add, Nat.cast_one]
  simpa only [Nat.one_mul, Nat.cast_zero, add_zero] using h

private theorem findMax_eraseBack_loop {kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (b0 b10 b11 : Bool) (Kw Cw d : ℕ)
    (Kwpos : 0 < Kw) (Cwpos : 0 < Cw) {w : List Bool} (L st2 : ℕ) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetExRun M w L
      (({ idxT := tapeBits L (w.length - 1), idxP := (L : ℤ) - 1,
          tSc := tapeBits L (w.length - 1), pSc := (L : ℤ) - 1 } : TapeState kTM).toCfg
        (.inl .eraseBack) st2)
      (({ idxT := tapeBits 0 (w.length - 1), idxP := -1,
          tSc := tapeBits L (w.length - 1), pSc := -1 } : TapeState kTM).toCfg
        (.inl .eraseBack) (st2 + L)) := by
  intro M
  have h := DetExRun.iterate_down M w 1
    (fun k' =>
      ({ idxT := tapeBits k' (w.length - 1), idxP := (k' : ℤ) - 1,
         tSc := tapeBits L (w.length - 1), pSc := (k' : ℤ) - 1 } : TapeState kTM).toCfg
        (.inl .eraseBack) (st2 + (L - k'))) L (fun _ _ => rfl) fun k' hk' =>
      DetExRun.single M w rfl fun b => by
        have hcast : (((k' + 1 : ℕ) : ℤ) - 1) = (k' : ℤ) := by
          push_cast
          omega
        rw [hcast]
        have hnext := next_toCfg_of_action M w b
          ({ idxT := tapeBits (k' + 1) (w.length - 1), idxP := (k' : ℤ),
             tSc := tapeBits L (w.length - 1), pSc := (k' : ℤ) } : TapeState kTM)
          (.inl .eraseBack) (st2 + (L - (k' + 1)))
          { next := .inl .eraseBack, iWrite := some none, iDir := -1, dSc := -1 }
          (Or.inl rfl) (by
            dsimp only [M]
            simp only [findMaxAct, mkWork_tSc, tapeBits_at hk'])
        rw [hnext]
        congr 1
        · simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
            tapeBits_update_none, sub_eq_add_neg]
        · omega
  simpa only [Nat.one_mul, Nat.sub_self, add_zero, Nat.cast_zero, zero_sub, Nat.sub_zero] using h

private theorem findMax_eraseBack_end {kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (b0 b10 b11 : Bool) (Kw Cw d : ℕ)
    (Kwpos : 0 < Kw) (Cwpos : 0 < Cw) {w : List Bool} (L st0 : ℕ) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetExRun M w 1
      (({ idxT := tapeBits 0 (w.length - 1), idxP := -1,
          tSc := tapeBits L (w.length - 1), pSc := -1 } : TapeState kTM).toCfg
        (.inl .eraseBack) (st0 + 1 + L + 1 + L))
      (({ tSc := tapeBits L (w.length - 1) } : TapeState kTM).toCfg
        (.inr (.inl (.mul ⟨0, Kwpos⟩))) (st0 + 1 + L + 1 + L + 1)) :=
  DetExRun.single _ w rfl fun b => by
    have hnext := next_toCfg_of_action (ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos) w b
      ({ idxT := tapeBits 0 (w.length - 1), idxP := -1,
         tSc := tapeBits L (w.length - 1), pSc := -1 } : TapeState kTM)
      (.inl .eraseBack) (st0 + 1 + L + 1 + L)
      { next := .inr (.inl (.mul ⟨0, Kwpos⟩)), iDir := 1, dSc := 1 } (Or.inl rfl) (by
        simp only [findMaxAct, mkWork_tSc,
          tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < L))])
    rw [hnext]
    simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
      tapeBits_zero, neg_add_cancel]

private theorem findMax_copy_and_erase {kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (b0 b10 b11 : Bool) (Kw Cw d : ℕ)
    (Kwpos : 0 < Kw) (Cwpos : 0 < Cw) {w : List Bool} (hw : 2 ≤ w.length) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let L := Nat.size (w.length - 1)
    let st0 := 2 + 2 * (L - 1) + 3 + 2 * (L - 1)
    DetExRun M w (1 + L + 1 + L + 1)
      (({ idxT := tapeBits L (w.length - 1), idxP := -1 } : TapeState kTM).toCfg (.inl .bsSet) st0)
      (({ tSc := tapeBits L (w.length - 1) } : TapeState kTM).toCfg
        (.inr (.inl (.mul ⟨0, Kwpos⟩))) (6 * L + 4)) := by
  intro M L st0
  have hs1 : DetExRun M w 1
      (({ idxT := tapeBits L (w.length - 1), idxP := -1 } : TapeState kTM).toCfg (.inl .bsSet) st0)
      (({ idxT := tapeBits L (w.length - 1), tSc := tapeBits 0 (w.length - 1) } :
        TapeState kTM).toCfg (.inl .copyOut) (st0 + 1)) :=
    DetExRun.single M w rfl fun b => by
      have hnext := next_toCfg_of_action M w b
        ({ idxT := tapeBits L (w.length - 1), idxP := -1 } : TapeState kTM) (.inl .bsSet) st0
        { next := .inl .copyOut, iDir := 1 } (Or.inl rfl) (by
          simp only [M, findMaxAct,
            tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < L))])
      rw [hnext]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        neg_add_cancel]
      rw [tapeBits_zero]
  have hs2 : DetExRun M w 1
      (({ idxT := tapeBits L (w.length - 1), idxP := (L : ℤ),
          tSc := tapeBits L (w.length - 1), pSc := (L : ℤ) } : TapeState kTM).toCfg
        (.inl .copyOut) (st0 + 1 + L))
      (({ idxT := tapeBits L (w.length - 1), idxP := (L : ℤ) - 1,
          tSc := tapeBits L (w.length - 1), pSc := (L : ℤ) - 1 } : TapeState kTM).toCfg
        (.inl .eraseBack) (st0 + 1 + L + 1)) :=
    DetExRun.single M w rfl fun b => by
      have hnext := next_toCfg_of_action M w b
        ({ idxT := tapeBits L (w.length - 1), idxP := (L : ℤ),
           tSc := tapeBits L (w.length - 1), pSc := (L : ℤ) } : TapeState kTM)
        (.inl .copyOut) (st0 + 1 + L) { next := .inl .eraseBack, iDir := -1, dSc := -1 }
        (Or.inl rfl) (by
          simp only [M, findMaxAct,
            tapeBits_none (by omega : ¬ (0 ≤ (L : ℤ) ∧ (L : ℤ) < L))])
      rw [hnext]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        sub_eq_add_neg]
  have hL1 : 1 ≤ L := Nat.size_pos.mpr (by omega)
  have hs3 := findMax_eraseBack_end tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) L st0
  rw [show st0 + 1 + L + 1 + L + 1 = 6 * L + 4 by dsimp only [st0]; omega] at hs3
  exact (((hs1.trans (findMax_copyOut_loop tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) L (st0 + 1))
    rfl).trans hs2 rfl).trans
    (findMax_eraseBack_loop tm b0 b10 b11 Kw Cw d Kwpos Cwpos L (st0 + 1 + L + 1)) rfl).trans hs3
    rfl

/-! ### Phase 2: Building `tW` and `tN` from `n - 1` -/

private theorem initWN_mul_step_next {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {L : ℕ} (v i : ℕ) (hi : i < L) (st0 k : ℕ) (hk : k < Kw) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetExRun M w 1
      (({ tW := tapeBits (Kw * i + k) 0, pW := (Kw * i + k : ℕ),
          tSc := tapeBits L v, pSc := (i : ℤ) } : TapeState kTM).toCfg
        (.inr (.inl (.mul ⟨k, hk⟩))) (st0 + k))
      (if hlt1 : k + 1 < Kw then
        ({ tW := tapeBits (Kw * i + (k + 1)) 0, pW := (Kw * i + (k + 1) : ℕ),
            tSc := tapeBits L v, pSc := (i : ℤ) } : TapeState kTM).toCfg
          (.inr (.inl (.mul ⟨k + 1, hlt1⟩))) (st0 + (k + 1))
      else
        ({ tW := tapeBits (Kw * (i + 1)) 0, pW := (Kw * (i + 1) : ℕ),
            tSc := tapeBits L v, pSc := (i + 1 : ℕ) } : TapeState kTM).toCfg
          (.inr (.inl (.mul ⟨0, Kwpos⟩))) (st0 + Kw)) :=
  DetExRun.single _ w rfl fun b => by
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    by_cases hlt1 : k + 1 < Kw
    · have hnext := next_toCfg_of_action M w b
        ({ tW := tapeBits (Kw * i + k) 0, pW := (Kw * i + k : ℕ),
            tSc := tapeBits L v, pSc := (i : ℤ) } : TapeState kTM)
        (.inr (.inl (.mul ⟨k, hk⟩))) (st0 + k)
        { next := .inr (.inl (.mul ⟨k + 1, hlt1⟩)), wW := some (some false), dW := 1 }
        (Or.inl rfl) (by simp only [M, initWNAct, mkWork_tSc, tapeBits_at hi,
          hlt1, ↓reduceDIte])
      have hupd : Function.update (tapeBits (Kw * i + k) 0) (Kw * i + k : ℕ) (some false) =
          tapeBits (Kw * i + (k + 1)) 0 := by
        rw [← Nat.add_assoc]
        simpa only [Nat.zero_testBit] using tapeBits_update_bit (i := Kw * i + k) (v := 0)
      simp only [hlt1, ↓reduceDIte]
      rw [hnext]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero]
      rw [hupd]
      simp only [Nat.cast_add, Nat.cast_one, add_assoc]
    · have hkeq : Kw * i + (k + 1) = Kw * (i + 1) := by nlinarith
      have hnext := next_toCfg_of_action M w b
        ({ tW := tapeBits (Kw * i + k) 0, pW := (Kw * i + k : ℕ),
            tSc := tapeBits L v, pSc := (i : ℤ) } : TapeState kTM)
        (.inr (.inl (.mul ⟨k, hk⟩))) (st0 + k)
        { next := .inr (.inl (.mul ⟨0, Kwpos⟩)), wW := some (some false), dW := 1, dSc := 1 }
        (Or.inl rfl) (by simp only [M, initWNAct, mkWork_tSc, tapeBits_at hi,
          hlt1, ↓reduceDIte])
      have hupd : Function.update (tapeBits (Kw * i + k) 0) (Kw * i + k : ℕ) (some false) =
          tapeBits (Kw * (i + 1)) 0 := by
        rw [← hkeq, ← Nat.add_assoc]
        simpa only [Nat.zero_testBit] using tapeBits_update_bit (i := Kw * i + k) (v := 0)
      have hpeq : ((Kw * i + k : ℕ) : ℤ) + 1 = ((Kw * (i + 1) : ℕ) : ℤ) := by omega
      simp only [hlt1, ↓reduceDIte]
      rw [hnext]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero, hupd,
        hpeq]
      congr 1
      omega

private theorem initWN_mul_step {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {L : ℕ} (v i : ℕ) (hi : i < L) (st0 : ℕ) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetExRun M w Kw
      (({ tW := tapeBits (Kw * i) 0, pW := (Kw * i : ℕ),
          tSc := tapeBits L v, pSc := (i : ℤ) } : TapeState kTM).toCfg
        (.inr (.inl (.mul ⟨0, Kwpos⟩))) st0)
      (({ tW := tapeBits (Kw * (i + 1)) 0, pW := (Kw * (i + 1) : ℕ),
          tSc := tapeBits L v, pSc := (i + 1 : ℕ) } : TapeState kTM).toCfg
        (.inr (.inl (.mul ⟨0, Kwpos⟩))) (st0 + Kw)) := by
  intro M
  have hloop : ∀ k ≤ Kw,
      DetExRun M w k
        (({ tW := tapeBits (Kw * i) 0, pW := (Kw * i : ℕ),
            tSc := tapeBits L v, pSc := (i : ℤ) } : TapeState kTM).toCfg
          (.inr (.inl (.mul ⟨0, Kwpos⟩))) st0)
        (if hk : k < Kw then
          ({ tW := tapeBits (Kw * i + k) 0, pW := (Kw * i + k : ℕ),
              tSc := tapeBits L v, pSc := (i : ℤ) } : TapeState kTM).toCfg
            (.inr (.inl (.mul ⟨k, hk⟩))) (st0 + k)
        else
          ({ tW := tapeBits (Kw * (i + 1)) 0, pW := (Kw * (i + 1) : ℕ),
              tSc := tapeBits L v, pSc := (i + 1 : ℕ) } : TapeState kTM).toCfg
            (.inr (.inl (.mul ⟨0, Kwpos⟩))) (st0 + Kw)) := by
    intro k hk
    induction k with
    | zero =>
      simp only [Kwpos, ↓reduceDIte, Nat.add_zero]
      exact DetRun.rfl false M w _
    | succ k ih =>
      have ih' := ih (Nat.le_of_succ_le hk)
      have hlt : k < Kw := by omega
      simp only [hlt, ↓reduceDIte] at ih'
      exact ih'.trans (initWN_mul_step_next tm b0 b10 b11 Kw Cw d Kwpos Cwpos v i hi st0 k hlt) rfl
  simpa only [lt_irrefl, ↓reduceDIte] using hloop Kw le_rfl

private theorem initWN_const_loop_next {kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {L st0 : ℕ} (v k : ℕ) (hk : k < Cw) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let W := Kw * L + Cw
    DetExRun M w 1
      (({ tW := tapeBits (Kw * L + k) 0, pW := (Kw * L + k : ℕ),
          tSc := tapeBits L v, pSc := (L : ℤ) } : TapeState kTM).toCfg
        (.inr (.inl (.const ⟨k, hk⟩))) (st0 + k))
      (if hlt1 : k + 1 < Cw then
        ({ tW := tapeBits (Kw * L + (k + 1)) 0, pW := (Kw * L + (k + 1) : ℕ),
            tSc := tapeBits L v, pSc := (L : ℤ) } : TapeState kTM).toCfg
          (.inr (.inl (.const ⟨k + 1, hlt1⟩))) (st0 + (k + 1))
      else
        ({ tW := tapeBits W 0, pW := (W : ℕ),
            tSc := tapeBits L v, pSc := (L : ℤ) } : TapeState kTM).toCfg
          (.inr (.inl .rewSc0)) (st0 + Cw)) :=
  DetExRun.single _ w rfl fun b => by
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let W := Kw * L + Cw
    by_cases hlt1 : k + 1 < Cw
    · have hnext := next_toCfg_of_action M w b
        ({ tW := tapeBits (Kw * L + k) 0, pW := (Kw * L + k : ℕ),
            tSc := tapeBits L v, pSc := (L : ℤ) } : TapeState kTM)
        (.inr (.inl (.const ⟨k, hk⟩))) (st0 + k)
        { next := .inr (.inl (.const ⟨k + 1, hlt1⟩)), wW := some (some false), dW := 1 }
        (Or.inl rfl) (by simp only [M, initWNAct, hlt1, ↓reduceDIte])
      have hupd : Function.update (tapeBits (Kw * L + k) 0) (Kw * L + k : ℕ) (some false) =
          tapeBits (Kw * L + (k + 1)) 0 := by
        rw [← Nat.add_assoc]
        simpa only [Nat.zero_testBit] using tapeBits_update_bit (i := Kw * L + k) (v := 0)
      simp only [hlt1, ↓reduceDIte]
      rw [hnext]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero]
      rw [hupd]
      simp only [Nat.cast_add, Nat.cast_one, add_assoc]
    · have hkeq : Kw * L + (k + 1) = W := by
        dsimp only [W]
        omega
      have hnext := next_toCfg_of_action M w b
        ({ tW := tapeBits (Kw * L + k) 0, pW := (Kw * L + k : ℕ),
            tSc := tapeBits L v, pSc := (L : ℤ) } : TapeState kTM)
        (.inr (.inl (.const ⟨k, hk⟩))) (st0 + k)
        { next := .inr (.inl .rewSc0), wW := some (some false), dW := 1 }
        (Or.inl rfl) (by simp only [M, initWNAct, hlt1, ↓reduceDIte])
      have hupd : Function.update (tapeBits (Kw * L + k) 0) (Kw * L + k : ℕ) (some false) =
          tapeBits W 0 := by
        rw [← hkeq, ← Nat.add_assoc]
        simpa only [Nat.zero_testBit] using tapeBits_update_bit (i := Kw * L + k) (v := 0)
      have hpeq : ((Kw * L + k : ℕ) : ℤ) + 1 = (W : ℤ) := by omega
      simp only [hlt1, ↓reduceDIte]
      rw [hnext]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero, hupd,
        hpeq]
      congr 1
      omega

private theorem initWN_const_loop {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {L st0 : ℕ} (v : ℕ) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let W := Kw * L + Cw
    DetExRun M w Cw
      (({ tW := tapeBits (Kw * L) 0, pW := (Kw * L : ℕ),
          tSc := tapeBits L v, pSc := (L : ℤ) } : TapeState kTM).toCfg
        (.inr (.inl (.const ⟨0, Cwpos⟩))) st0)
      (({ tW := tapeBits W 0, pW := (W : ℕ),
          tSc := tapeBits L v, pSc := (L : ℤ) } : TapeState kTM).toCfg
        (.inr (.inl .rewSc0)) (st0 + Cw)) := by
  intro M W
  have hloop : ∀ k ≤ Cw,
      DetExRun M w k
        (({ tW := tapeBits (Kw * L) 0, pW := (Kw * L : ℕ),
            tSc := tapeBits L v, pSc := (L : ℤ) } : TapeState kTM).toCfg
          (.inr (.inl (.const ⟨0, Cwpos⟩))) st0)
        (if hk : k < Cw then
          ({ tW := tapeBits (Kw * L + k) 0, pW := (Kw * L + k : ℕ),
              tSc := tapeBits L v, pSc := (L : ℤ) } : TapeState kTM).toCfg
            (.inr (.inl (.const ⟨k, hk⟩))) (st0 + k)
        else
          ({ tW := tapeBits W 0, pW := (W : ℕ),
              tSc := tapeBits L v, pSc := (L : ℤ) } : TapeState kTM).toCfg
            (.inr (.inl .rewSc0)) (st0 + Cw)) := by
    intro k hk
    induction k with
    | zero =>
      simp only [Cwpos, ↓reduceDIte, Nat.add_zero]
      exact DetRun.rfl false M w _
    | succ k ih =>
      have ih' := ih (Nat.le_of_succ_le hk)
      have hlt : k < Cw := by omega
      simp only [hlt, ↓reduceDIte] at ih'
      exact ih'.trans (initWN_const_loop_next tm b0 b10 b11 Kw Cw d Kwpos Cwpos v k hlt) rfl
  simpa only [lt_irrefl, ↓reduceDIte] using hloop Cw le_rfl

private theorem initWN_rewSc_rewW {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {L st0 : ℕ} (v : ℕ) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let W := Kw * L + Cw
    DetExRun M w ((1 + L + 1) + (1 + W + 1))
      (({ tW := tapeBits W 0, pW := (W : ℕ), tSc := tapeBits L v, pSc := (L : ℤ) } :
        TapeState kTM).toCfg (.inr (.inl .rewSc0)) st0)
      (({ tW := tapeBits W 0, tSc := tapeBits L v } : TapeState kTM).toCfg
        (.inr (.inl .copyN)) (st0 + ((1 + L + 1) + (1 + W + 1)))) := by
  intro M W
  have hr1 : DetExRun M w 1
      (({ tW := tapeBits W 0, pW := (W : ℕ), tSc := tapeBits L v, pSc := (L : ℤ) } :
        TapeState kTM).toCfg (.inr (.inl .rewSc0)) st0)
      (({ tW := tapeBits W 0, pW := (W : ℕ), tSc := tapeBits L v, pSc := (L : ℤ) - 1 } :
        TapeState kTM).toCfg (.inr (.inl .rewSc)) (st0 + 1)) :=
    DetExRun.single M w rfl fun b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inl .rewSc0)) st0
        { next := .inr (.inl .rewSc), dSc := -1 } (Or.inl rfl) rfl]
      rfl
  have hr23 := DetRun.rew_down false M w (.inr (.inl .rewSc)) (.inr (.inl .rewW0))
    (fun p => { tW := tapeBits W 0, pW := (W : ℕ), tSc := tapeBits L v, pSc := p })
    ({ tW := tapeBits W 0, pW := (W : ℕ), tSc := tapeBits L v, pSc := 0 }) L (st0 + 1) rfl
    (fun k hk b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inl .rewSc)) _
        { next := .inr (.inl .rewSc), dSc := -1 } (Or.inl rfl)
        (by simp only [M, initWNAct, mkWork_tSc, tapeBits_at hk])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        sub_eq_add_neg]
      congr 1
      omega)
    (fun b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inl .rewSc)) (st0 + 1 + L)
        { next := .inr (.inl .rewW0), dSc := 1 } (Or.inl rfl)
        (by simp only [M, initWNAct, mkWork_tSc,
          tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < L))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        neg_add_cancel, Nat.add_assoc])
  have hw1 : DetExRun M w 1
      (({ tW := tapeBits W 0, pW := (W : ℕ), tSc := tapeBits L v, pSc := 0 } :
        TapeState kTM).toCfg (.inr (.inl .rewW0)) (st0 + 1 + (L + 1)))
      (({ tW := tapeBits W 0, pW := (W : ℕ) - 1, tSc := tapeBits L v, pSc := 0 } :
        TapeState kTM).toCfg (.inr (.inl .rewW)) (st0 + 1 + (L + 1) + 1)) :=
    DetExRun.single M w rfl fun b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inl .rewW0)) _
        { next := .inr (.inl .rewW), dW := -1 } (Or.inl rfl) rfl]
      rfl
  have hw23 := DetRun.rew_down false M w (.inr (.inl .rewW)) (.inr (.inl .copyN))
    (fun p => { tW := tapeBits W 0, pW := p, tSc := tapeBits L v })
    ({ tW := tapeBits W 0, tSc := tapeBits L v }) W (st0 + 1 + (L + 1) + 1) rfl
    (fun k hk b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inl .rewW)) _
        { next := .inr (.inl .rewW), dW := -1 } (Or.inl rfl)
        (by simp only [M, initWNAct, mkWork_tW, tapeBits_at hk])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        sub_eq_add_neg]
      congr 1
      omega)
    (fun b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inl .rewW)) _
        { next := .inr (.inl .copyN), dW := 1 } (Or.inl rfl)
        (by simp only [M, initWNAct, mkWork_tW,
          tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < W))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        neg_add_cancel, Nat.add_assoc])
  have hcomp := (((hr1.trans hr23 rfl).trans hw1 rfl).trans hw23 rfl)
  simpa only [Nat.add_assoc] using hcomp

private theorem initWN_buildW {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {L st : ℕ} (v : ℕ) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let W := Kw * L + Cw
    DetExRun M w (W + 1 + (1 + L + 1) + (1 + W + 1))
      (({ tSc := tapeBits L v } : TapeState kTM).toCfg (.inr (.inl (.mul ⟨0, Kwpos⟩))) st)
      (({ tW := tapeBits W 0, tSc := tapeBits L v } : TapeState kTM).toCfg
        (.inr (.inl .copyN)) (st + (W + 1 + (1 + L + 1) + (1 + W + 1)))) := by
  intro M W
  have hmul_all := DetExRun.iterate M w Kw
    (fun i =>
      ({ tW := tapeBits (Kw * i) 0, pW := (Kw * i : ℕ),
         tSc := tapeBits L v, pSc := (i : ℤ) } : TapeState kTM).toCfg
        (.inr (.inl (.mul ⟨0, Kwpos⟩))) (st + Kw * i))
    L (fun _ _ => rfl) fun i hi => by
      simpa only [Nat.mul_add, Nat.mul_one, Nat.add_assoc] using
        initWN_mul_step tm b0 b10 b11 Kw Cw d Kwpos Cwpos v i hi (st + Kw * i)
  have hmul0 : ({ tSc := tapeBits L v } : TapeState kTM).toCfg
      (.inr (.inl (.mul ⟨0, Kwpos⟩)) : AC0State Kw Cw d kTM StateTM) st =
      ({ tW := tapeBits (Kw * 0) 0, pW := (Kw * 0 : ℕ), tSc := tapeBits L v, pSc := (0 : ℤ) } :
        TapeState kTM).toCfg (.inr (.inl (.mul ⟨0, Kwpos⟩))) (st + Kw * 0) := by
    simp only [Nat.mul_zero, tapeBits_zero, Nat.cast_zero, add_zero]
  have hmul_end : DetExRun M w 1
      (({ tW := tapeBits (Kw * L) 0, pW := (Kw * L : ℕ), tSc := tapeBits L v, pSc := (L : ℤ) } :
        TapeState kTM).toCfg (.inr (.inl (.mul ⟨0, Kwpos⟩))) (st + Kw * L))
      (({ tW := tapeBits (Kw * L) 0, pW := (Kw * L : ℕ), tSc := tapeBits L v, pSc := (L : ℤ) } :
        TapeState kTM).toCfg (.inr (.inl (.const ⟨0, Cwpos⟩))) (st + Kw * L + 1)) :=
    DetExRun.single M w rfl fun b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inl (.mul ⟨0, Kwpos⟩))) (st + Kw * L)
        { next := .inr (.inl (.const ⟨0, Cwpos⟩)) } (Or.inl rfl) (by
          dsimp only [M]
          simp only [initWNAct, mkWork_tSc,
            tapeBits_none (by omega : ¬ (0 ≤ (L : ℤ) ∧ (L : ℤ) < L))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_zero, add_zero]
  rw [hmul0]
  have h1 := ((hmul_all.trans hmul_end rfl).trans
    (initWN_const_loop tm b0 b10 b11 Kw Cw d Kwpos Cwpos v) rfl).trans
    (initWN_rewSc_rewW tm b0 b10 b11 Kw Cw d Kwpos Cwpos v) rfl
  have heq1 : Kw * L + 1 + Cw + (1 + L + 1 + (1 + (Kw * L + Cw) + 1)) =
      W + 1 + (1 + L + 1) + (1 + W + 1) := by
    dsimp only [W]
    omega
  have heq2 : st + Kw * L + 1 + Cw + (1 + L + 1 + (1 + (Kw * L + Cw) + 1)) =
      st + (W + 1 + (1 + L + 1) + (1 + W + 1)) := by
    dsimp only [W]
    omega
  rw [heq1, heq2] at h1
  simpa only [Nat.cast_zero] using h1

private theorem initWN_copy_pad {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {L st0 : ℕ} (v : ℕ) (hv : v < 2 ^ L) (hLW : L ≤ Kw * L + Cw) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let W := Kw * L + Cw
    DetExRun M w (L + 1 + (W - L) + 1)
      (({ tW := tapeBits W 0, tSc := tapeBits L v } : TapeState kTM).toCfg (.inr (.inl .copyN)) st0)
      (({ tN := tapeBits W v, pN := (W : ℕ) - 1, tW := tapeBits W 0, pW := (W : ℕ) - 1,
          tSc := tapeBits L v, pSc := (L : ℤ) - 1 } : TapeState kTM).toCfg
        (.inr (.inl .eraseSc0)) (st0 + (L + 1 + (W - L) + 1))) := by
  intro M W
  have hcopy := DetRun.fwd_up false M w (.inr (.inl .copyN)) (.inr (.inl .padN))
    (fun i =>
      { tN := tapeBits i v, pN := (i : ℤ), tW := tapeBits W 0, pW := (i : ℤ),
        tSc := tapeBits L v, pSc := (i : ℤ) })
    (fun _ => .inr (.inl .copyN))
    ({ tN := tapeBits L v, pN := (L : ℤ), tW := tapeBits W 0, pW := (L : ℤ),
       tSc := tapeBits L v, pSc := (L : ℤ) })
    L st0 rfl (fun _ _ => rfl)
    (fun i hi b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inl .copyN)) (st0 + i)
        { next := .inr (.inl .copyN), wN := some (some (v.testBit i)), dN := 1, dW := 1, dSc := 1 }
        (Or.inl rfl) (by
          dsimp only [M]
          simp only [initWNAct, mkWork_tSc, tapeBits_at hi])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        tapeBits_update_bit, Nat.cast_add, Nat.cast_one, add_assoc])
    (fun b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inl .copyN)) (st0 + L) { next := .inr (.inl .padN) }
        (Or.inl rfl) (by
          dsimp only [M]
          simp only [initWNAct, mkWork_tSc,
            tapeBits_none (by omega : ¬ (0 ≤ (L : ℤ) ∧ (L : ℤ) < L))])]
      rfl)
  rw [tapeBits_zero, Nat.cast_zero] at hcopy
  have hW_eq : L + (W - L) = W := by omega
  have hpad := DetRun.fwd_up false M w (.inr (.inl .padN)) (.inr (.inl .eraseSc0))
    (fun j =>
      { tN := tapeBits (L + j) v, pN := (L + j : ℕ), tW := tapeBits W 0,
        pW := (L + j : ℕ), tSc := tapeBits L v, pSc := (L : ℤ) })
    (fun _ => .inr (.inl .padN))
    ({ tN := tapeBits W v, pN := (W : ℕ) - 1, tW := tapeBits W 0, pW := (W : ℕ) - 1,
       tSc := tapeBits L v, pSc := (L : ℤ) - 1 })
    (W - L) (st0 + (L + 1)) rfl (fun _ _ => rfl)
    (fun j hj b => by
      have hbit : v.testBit (L + j) = false := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [next_toCfg_of_action M w b _ (.inr (.inl .padN)) (st0 + (L + 1) + j)
        { next := .inr (.inl .padN), wN := some (some false), dN := 1, dW := 1 } (Or.inl rfl) (by
          dsimp only [M]
          simp only [initWNAct, mkWork_tW, tapeBits_at (by omega : L + j < W)])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        ← hbit, tapeBits_update_bit]
      simp only [Nat.cast_add, Nat.cast_one, add_assoc])
    (fun b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inl .padN)) (st0 + (L + 1) + (W - L))
        { next := .inr (.inl .eraseSc0), dN := -1, dW := -1, dSc := -1 } (Or.inl rfl) (by
          dsimp only [M]
          simp only [hW_eq, initWNAct, mkWork_tW,
            tapeBits_none (by omega : ¬ (0 ≤ (W : ℤ) ∧ (W : ℤ) < W))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        hW_eq, sub_eq_add_neg]
      congr 1)
  rw [Nat.add_zero, Nat.add_assoc] at hpad
  exact (show L + 1 + (W - L + 1) = L + 1 + (W - L) + 1 by omega) ▸ hcopy.trans hpad rfl

private theorem initWN_eraseSc_run {kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (b0 b10 b11 : Bool) (Kw Cw d : ℕ)
    (Kwpos : 0 < Kw) (Cwpos : 0 < Cw) {w : List Bool} {L W st0 : ℕ} (v : ℕ) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetExRun M w (L + 1)
      (({ tN := tapeBits W v, pN := (W : ℕ) - 1, tW := tapeBits W 0, pW := (W : ℕ) - 1,
          tSc := tapeBits L v, pSc := (L : ℤ) - 1 } : TapeState kTM).toCfg
        (.inr (.inl .eraseSc)) st0)
      (({ tN := tapeBits W v, pN := (W : ℕ) - 1, tW := tapeBits W 0, pW := (W : ℕ) - 1 } :
        TapeState kTM).toCfg (.inr (.inl .rewNW)) (st0 + (L + 1))) := by
  intro M
  have he := DetRun.rew_down false M w (.inr (.inl .eraseSc)) (.inr (.inl .rewNW))
    (fun p =>
      { tN := tapeBits W v, pN := (W : ℕ) - 1, tW := tapeBits W 0, pW := (W : ℕ) - 1,
        tSc := tapeBits (p + 1).toNat v, pSc := p })
    ({ tN := tapeBits W v, pN := (W : ℕ) - 1, tW := tapeBits W 0, pW := (W : ℕ) - 1 } :
      TapeState kTM) L st0 rfl
    (fun k hk b => by
      have hk1 : (((k : ℤ) + 1).toNat) = k + 1 := by omega
      have hk0 : (((k : ℤ) + -1) + 1).toNat = k := by omega
      rw [next_toCfg_of_action M w b _ (.inr (.inl .eraseSc)) _
        { next := .inr (.inl .eraseSc), wSc := some none, dSc := -1 } (Or.inl rfl) (by
          simp only [M, hk1, initWNAct, mkWork_tSc,
            tapeBits_at (by omega : k < k + 1)])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        hk1, sub_eq_add_neg, hk0, tapeBits_update_none]
      rw [show st0 + (L - (k + 1)) + 1 = st0 + (L - k) by omega])
    (fun b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inl .eraseSc)) (st0 + L)
        { next := .inr (.inl .rewNW), dSc := 1 } (Or.inl rfl) (by
          simp only [M, show ((-1 : ℤ) + 1).toNat = 0 from rfl, initWNAct, mkWork_tSc,
            tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < 0))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        Int.toNat_zero, tapeBits_zero, neg_add_cancel]
      congr 1)
  rwa [show (((L : ℤ) - 1) + 1).toNat = L by omega] at he

private theorem initWN_rewNW_run {kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (b0 b10 b11 : Bool) (Kw Cw d : ℕ)
    (Kwpos : 0 < Kw) (Cwpos : 0 < Cw) {w : List Bool} {W st0 : ℕ} (v : ℕ) (_hW1 : 1 ≤ W) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetExRun M w (W + 1)
      (({ tN := tapeBits W v, pN := (W : ℕ) - 1, tW := tapeBits W 0, pW := (W : ℕ) - 1 } :
        TapeState kTM).toCfg (.inr (.inl .rewNW)) st0)
      (({ tN := tapeBits W v, tW := tapeBits W 0 } : TapeState kTM).toCfg
        (.inr (.inl (.incN true))) (st0 + (W + 1))) := by
  intro M
  have hrw := DetRun.rew_down false M w (.inr (.inl .rewNW)) (.inr (.inl (.incN true)))
    (fun p => { tN := tapeBits W v, pN := p, tW := tapeBits W 0, pW := p })
    ({ tN := tapeBits W v, tW := tapeBits W 0 }) W st0 rfl
    (fun k hk b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inl .rewNW)) _
        { next := .inr (.inl .rewNW), dN := -1, dW := -1 } (Or.inl rfl)
        (by simp only [M, initWNAct, mkWork_tW, tapeBits_at hk])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        sub_eq_add_neg]
      congr 1
      omega)
    (fun b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inl .rewNW)) _
        { next := .inr (.inl (.incN true)), dN := 1, dW := 1 } (Or.inl rfl) (by
          simp only [M, initWNAct, mkWork_tW,
            tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < W))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        neg_add_cancel]
      congr 1)
  exact hrw

private theorem initWN_eraseSc_rewNW {kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (b0 b10 b11 : Bool) (Kw Cw d : ℕ)
    (Kwpos : 0 < Kw) (Cwpos : 0 < Cw) {w : List Bool} {L st0 : ℕ} (v : ℕ) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let W := Kw * L + Cw
    DetExRun M w ((1 + L + 1) + (W + 1))
      (({ tN := tapeBits W v, pN := (W : ℕ) - 1, tW := tapeBits W 0, pW := (W : ℕ) - 1,
          tSc := tapeBits L v, pSc := (L : ℤ) - 1 } : TapeState kTM).toCfg
        (.inr (.inl .eraseSc0)) st0)
      (({ tN := tapeBits W v, tW := tapeBits W 0 } : TapeState kTM).toCfg
        (.inr (.inl (.incN true))) (st0 + ((1 + L + 1) + (W + 1)))) := by
  intro M W
  have hW1 : 1 ≤ W := by dsimp only [W]; omega
  have he1 : DetExRun M w 1
      (({ tN := tapeBits W v, pN := (W : ℕ) - 1, tW := tapeBits W 0, pW := (W : ℕ) - 1,
          tSc := tapeBits L v, pSc := (L : ℤ) - 1 } : TapeState kTM).toCfg
        (.inr (.inl .eraseSc0)) st0)
      (({ tN := tapeBits W v, pN := (W : ℕ) - 1, tW := tapeBits W 0, pW := (W : ℕ) - 1,
          tSc := tapeBits L v, pSc := (L : ℤ) - 1 } : TapeState kTM).toCfg
        (.inr (.inl .eraseSc)) (st0 + 1)) := DetExRun.single M w rfl fun b => by
    rw [next_toCfg_of_action M w b
      ({ tN := tapeBits W v, pN := (W : ℕ) - 1, tW := tapeBits W 0, pW := (W : ℕ) - 1,
          tSc := tapeBits L v, pSc := (L : ℤ) - 1 } : TapeState kTM)
      (.inr (.inl .eraseSc0)) st0 { next := .inr (.inl .eraseSc) } (Or.inl rfl) rfl]
    simp only [TapeState.applyAct, updTape, SignType.coe_zero, add_zero]
  have he23 := initWN_eraseSc_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (W := W) v (L := L)
    (st0 := st0 + 1)
  have hrw := initWN_rewNW_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) v
    (st0 := st0 + 1 + (L + 1)) hW1
  have htot := (he1.trans he23 rfl).trans hrw rfl
  rw [show 1 + (L + 1) + (W + 1) = (1 + L + 1) + (W + 1) by omega,
    show st0 + 1 + (L + 1) + (W + 1) = st0 + ((1 + L + 1) + (W + 1)) by omega] at htot
  exact htot

private def incPrefixTape (v W k : ℕ) (z : ℤ) : Option Bool :=
  if 0 ≤ z ∧ z < W then
    some (if z.toNat < k then (incAcc v W).1.testBit z.toNat else v.testBit z.toNat)
  else none

private theorem incPrefixTape_zero (v W : ℕ) : incPrefixTape v W 0 = tapeBits W v := by
  funext z
  simp only [tapeBits, incPrefixTape, Nat.not_lt_zero, ↓reduceIte]

private theorem incPrefixTape_eq {v W : ℕ} (hv : v + 1 < 2 ^ W) :
    incPrefixTape v W W = tapeBits W (v + 1) := by
  funext z
  simp only [incPrefixTape, tapeBits]
  split_ifs with hz hlt
  · rw [incAcc_eq_succ hv]
  · exfalso
    exact hlt (by omega)
  · rfl

private theorem incPrefixTape_update (v W : ℕ) {k : ℕ} (hk : k < W) :
    Function.update (incPrefixTape v W k) (k : ℤ)
      (some (v.testBit k ^^ (incAcc v k).2)) = incPrefixTape v W (k + 1) := by
  funext z
  by_cases hz : z = (k : ℤ)
  · subst hz
    simp only [Function.update_self, incPrefixTape, Nat.cast_nonneg, Nat.cast_lt.mpr hk,
      and_self, ↓reduceIte, Int.toNat_natCast, Nat.lt_succ_self, incAcc_testBit hk]
  · rw [Function.update_of_ne hz, incPrefixTape, incPrefixTape]
    split_ifs with h1 h2 h3 <;> first | rfl | omega

private theorem initWN_rewEnd_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 : ℕ} (v : ℕ) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetExRun M w (W + 1)
      (({ tN := tapeBits W (v + 1), pN := (W : ℕ) - 1,
          tW := tapeBits W 0, pW := (W : ℕ) - 1 } : TapeState kTM).toCfg
        (.inr (.inl .rewEnd)) st0)
      (({ tN := tapeBits W (v + 1), tW := tapeBits W 0 } : TapeState kTM).toCfg
        (.inr (.inr (.inl .guessOutFwd))) (st0 + (W + 1))) :=
  DetRun.rew_down false (ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos) w
    (.inr (.inl .rewEnd)) (.inr (.inr (.inl .guessOutFwd)))
    (fun p => { tN := tapeBits W (v + 1), pN := p, tW := tapeBits W 0, pW := p })
    ({ tN := tapeBits W (v + 1), tW := tapeBits W 0 }) W st0 rfl
    (fun k hk b => by
      let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
      rw [next_toCfg_of_action M w b _ (.inr (.inl .rewEnd)) _
        { next := .inr (.inl .rewEnd), dN := -1, dW := -1 } (Or.inl rfl)
        (by simp only [M, initWNAct, mkWork_tW, tapeBits_at hk])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        sub_eq_add_neg]
      congr 1
      omega)
    (fun b => by
      let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
      rw [next_toCfg_of_action M w b _ (.inr (.inl .rewEnd)) _
        { next := .inr (.inr (.inl .guessOutFwd)), dN := 1, dW := 1 } (Or.inl rfl) (by
          simp only [M, initWNAct, mkWork_tW,
            tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < W))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        neg_add_cancel]
      congr 1)

private theorem initWN_inc_rew {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {L st0 : ℕ} (v : ℕ) (hv : v + 1 < 2 ^ (Kw * L + Cw)) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let W := Kw * L + Cw
    DetExRun M w (W + 1 + (W + 1))
      (({ tN := tapeBits W v, tW := tapeBits W 0 } : TapeState kTM).toCfg
        (.inr (.inl (.incN true))) st0)
      (({ tN := tapeBits W (v + 1), tW := tapeBits W 0 } : TapeState kTM).toCfg
        (.inr (.inr (.inl .guessOutFwd))) (st0 + (W + 1 + (W + 1)))) := by
  intro M W
  have hfwd := DetRun.fwd_up false M w (.inr (.inl (.incN true))) (.inr (.inl .rewEnd))
    (fun k => { tN := incPrefixTape v W k, pN := (k : ℤ), tW := tapeBits W 0, pW := (k : ℤ) })
    (fun k => .inr (.inl (.incN (incAcc v k).2)))
    ({ tN := tapeBits W (v + 1), pN := (W : ℤ) - 1, tW := tapeBits W 0, pW := (W : ℤ) - 1 })
    W st0 (by simp only [incAcc_zero]) (fun _ _ => rfl)
    (fun k hk b => by
      have hread : incPrefixTape v W k (k : ℤ) = some (v.testBit k) := by
        simp only [incPrefixTape, Nat.cast_nonneg, Nat.cast_lt.mpr hk, and_self, ↓reduceIte,
          Int.toNat_natCast, lt_irrefl]
      rw [next_toCfg_of_action M w b _ (.inr (.inl (.incN (incAcc v k).2))) (st0 + k)
        { next := .inr (.inl (.incN (v.testBit k && (incAcc v k).2))),
          wN := some (some (v.testBit k ^^ (incAcc v k).2)), dN := 1, dW := 1 }
        (Or.inl rfl) (by
          simp only [M, initWNAct, mkWork_tW, mkWork_tN, tapeBits_at hk, hread,
            Option.getD_some])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        incPrefixTape_update v W hk, incAcc_succ, Nat.cast_add, Nat.cast_one, add_assoc])
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + W)
        { next := .inr (.inl .rewEnd), dN := -1, dW := -1 } (Or.inl rfl) (by
          simp only [M, initWNAct, mkWork_tW,
            tapeBits_none (by omega : ¬ (0 ≤ (W : ℤ) ∧ (W : ℤ) < W))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        sub_eq_add_neg, incPrefixTape_eq (W := W) hv]
      congr 1)
  rw [incPrefixTape_zero, Nat.cast_zero] at hfwd
  have hrew := initWN_rewEnd_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (W := W)
    (st0 := st0 + (W + 1)) v
  rw [show ((W : ℕ) : ℤ) - 1 = (W : ℤ) - 1 from rfl] at hrew
  exact (Nat.add_assoc st0 (W + 1) (W + 1)) ▸ (hfwd.trans hrew rfl)

/-- Deterministic Phase 1–2 prefix computing `n = |w|` and ruler width `W` on `tN` and `tW`. -/
theorem init_prefix_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} (hw : 2 ≤ w.length)
    (hW : w.length < 2 ^ (Kw * Nat.size (w.length - 1) + Cw)) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let L := Nat.size (w.length - 1)
    let W := Kw * L + Cw
    let Tinit := (6 * L + 4) + ((W + 1 + (1 + L + 1) + (1 + W + 1)) +
      (L + 1 + (W - L) + 1) + ((1 + L + 1) + (W + 1)) + (W + 1 + (W + 1)))
    DetExRun M w Tinit M.initCfg
      (({ tN := tapeBits W w.length, tW := tapeBits W 0 } : TapeState kTM).toCfg
        (.inr (.inr (.inl .guessOutFwd))) Tinit) := by
  intro M L W Tinit
  rcases w with _ | ⟨bFirst, _ | ⟨bSecond, w''⟩⟩
  · simp only [List.length_nil] at hw
    omega
  · simp only [List.length_cons, List.length_nil] at hw
    omega
  · have hfm1 := findMax_doubling tm b0 b10 b11 Kw Cw d Kwpos Cwpos (bFirst := bFirst)
      (bSecond := bSecond) (w'' := w'')
    have hfm2 := findMax_binsearch tm b0 b10 b11 Kw Cw d Kwpos Cwpos hw
    have hfm3 := findMax_copy_and_erase tm b0 b10 b11 Kw Cw d Kwpos Cwpos hw
    have hfm : DetExRun M (bFirst :: bSecond :: w'') (6 * L + 4) M.initCfg
        (({ tSc := tapeBits L ((bFirst :: bSecond :: w'').length - 1) } : TapeState kTM).toCfg
          (.inr (.inl (.mul ⟨0, Kwpos⟩))) (6 * L + 4)) := by
      have hc := (hfm1.trans hfm2 rfl).trans hfm3 rfl
      have hL1 : 1 ≤ L := Nat.size_pos.mpr (by simp)
      exact (show 2 + 2 * (L - 1) + 3 + 2 * (L - 1) + (1 + L + 1 + L + 1) = 6 * L + 4 by
        omega) ▸ hc
    have hLW : L ≤ W := by
      have h1 : L ≤ Kw * L := Nat.le_mul_of_pos_left L Kwpos
      omega
    have hlt : (bFirst :: bSecond :: w'').length - 1 < 2 ^ L := Nat.lt_size_self _
    have hinc_lt : (bFirst :: bSecond :: w'').length - 1 + 1 < 2 ^ W := by
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ (bFirst :: bSecond :: w'').length)] using hW
    have hi1 := initWN_buildW tm b0 b10 b11 Kw Cw d Kwpos Cwpos
      (w := bFirst :: bSecond :: w'') (L := L) (st := 6 * L + 4)
      ((bFirst :: bSecond :: w'').length - 1)
    have hi2 := initWN_copy_pad tm b0 b10 b11 Kw Cw d Kwpos Cwpos
      (w := bFirst :: bSecond :: w'')
      (st0 := 6 * L + 4 + (W + 1 + (1 + L + 1) + (1 + W + 1)))
      ((bFirst :: bSecond :: w'').length - 1) hlt hLW
    have hi3 := initWN_eraseSc_rewNW tm b0 b10 b11 Kw Cw d Kwpos Cwpos
      (w := bFirst :: bSecond :: w'') (L := L)
      (st0 := 6 * L + 4 + (W + 1 + (1 + L + 1) + (1 + W + 1)) + (L + 1 + (W - L) + 1))
      ((bFirst :: bSecond :: w'').length - 1)
    have hi4 := initWN_inc_rew tm b0 b10 b11 Kw Cw d Kwpos Cwpos
      (w := bFirst :: bSecond :: w'')
      (st0 := 6 * L + 4 + (W + 1 + (1 + L + 1) + (1 + W + 1)) + (L + 1 + (W - L) + 1) +
        ((1 + L + 1) + (W + 1)))
      ((bFirst :: bSecond :: w'').length - 1) hinc_lt
    have hfin := (((hfm.trans hi1 rfl).trans hi2 rfl).trans hi3 rfl).trans hi4 rfl
    have hlen : (bFirst :: bSecond :: w'').length - 1 + 1 = (bFirst :: bSecond :: w'').length :=
      Nat.sub_add_cancel (by omega)
    have hT : (6 * L + 4) + (W + 1 + (1 + L + 1) + (1 + W + 1)) + (L + 1 + (W - L) + 1) +
        ((1 + L + 1) + (W + 1)) + (W + 1 + (W + 1)) = Tinit := by
      dsimp only [Tinit]
      omega
    rw [hlen, hT] at hfin
    exact hfin

/-! ### Phase 3: Register primitives (`guess`, `cmp`, `sub`, `moveU'ToU`, `erase`, `copyIdx`) -/

private theorem foldCmp_lt_iff {u n W : ℕ} (hu : u < 2 ^ W) (hn : n < 2 ^ W) :
    foldCmp u n W = .lt ↔ u < n := by
  rw [foldCmp_eq_compare, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hn]
  simp only [Ord.compare, compareOfLessAndEq]
  split_ifs with h1 h2
  · exact ⟨fun _ => h1, fun _ => rfl⟩
  · exact ⟨fun hc => (by cases hc), fun hn => absurd hn h1⟩
  · exact ⟨fun hc => (by cases hc), fun hn => absurd hn h1⟩

private theorem eval_cmp_rew {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 u n : ℕ} (hu : u < 2 ^ W) (hn : n < 2 ^ W)
    (r : Fin (d + 1)) (neg : Bool) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0) (hpN : ts.pN = 0) (hpU : ts.pU = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let nextQ : EvalSt d :=
      if u < n then .copyIdx r neg
      else if hr : r.val = 0 then .rej
      else .subFwd ⟨r.val - 1, by omega⟩ neg false
    DetExRun M w (W + 1)
      (({ ts with pW := (W : ℤ) - 1, pU := (W : ℤ) - 1, pN := (W : ℤ) - 1 } : TapeState kTM).toCfg
        (.inr (.inr (.inl (.cmpRew r neg (foldCmp u n W))))) st0)
      (ts.toCfg (.inr (.inr (.inl nextQ))) (st0 + (W + 1))) := by
  intro M nextQ
  exact DetRun.rew_down false M w (.inr (.inr (.inl (.cmpRew r neg (foldCmp u n W)))))
    (.inr (.inr (.inl nextQ))) (fun p => { ts with pW := p, pU := p, pN := p }) ts W st0 rfl
    (fun k hk b => by
      rw [next_toCfg_of_action M w b _ _ _
        { next := .inr (.inr (.inl (.cmpRew r neg (foldCmp u n W)))), dW := -1, dU := -1, dN := -1 }
        (Or.inl rfl) (by simp only [M, evalAct, mkWork_tW, htW, tapeBits_at hk])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        sub_eq_add_neg]
      congr 1
      omega)
    (fun b => by
      have hact_eq : (if foldCmp u n W = .lt then EvalSt.copyIdx r neg
          else if hr : r.val = 0 then EvalSt.rej
          else EvalSt.subFwd ⟨r.val - 1, by omega⟩ neg false) = nextQ := by
        by_cases h : u < n <;> simp only [nextQ, foldCmp_lt_iff hu hn, h, ↓reduceIte]
      rw [next_toCfg_of_action M w b _ _ (st0 + W)
        { next := .inr (.inr (.inl nextQ)), dW := 1, dU := 1, dN := 1 } (Or.inl rfl) (by
          simp only [M, evalAct, mkWork_tW, htW,
            tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < W))]
          rw [← hact_eq]
          split_ifs <;> rfl)]
      have hts1 : ({ ts with pW := -1 + 1, pU := -1 + 1, pN := -1 + 1 } : TapeState kTM) = ts := by
        cases ts
        simp_all
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero, hts1,
        Nat.add_assoc])

/-- Phase 3 comparison primitive branching to `copyIdx`, `rej`, or `subFwd`. -/
theorem eval_cmp_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 u n : ℕ} (hu : u < 2 ^ W) (hn : n < 2 ^ W)
    (r : Fin (d + 1)) (neg : Bool) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htN : ts.tN = tapeBits W n) (hpN : ts.pN = 0)
    (htU : ts.tU = tapeBits W u) (hpU : ts.pU = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let nextQ : EvalSt d :=
      if u < n then .copyIdx r neg
      else if hr : r.val = 0 then .rej
      else .subFwd ⟨r.val - 1, by omega⟩ neg false
    DetExRun M w (1 + W + 1 + W + 1) (ts.toCfg (.inr (.inr (.inl (.checkInput r neg)))) st0)
      (ts.toCfg (.inr (.inr (.inl nextQ))) (st0 + (1 + W + 1 + W + 1))) := by
  intro M nextQ
  have hfwd := DetRun.fwd_up false M w (.inr (.inr (.inl (.cmpFwd r neg .eq))))
    (.inr (.inr (.inl (.cmpRew r neg (foldCmp u n W)))))
    (fun k => { ts with pW := (k : ℤ), pU := (k : ℤ), pN := (k : ℤ) })
    (fun k => .inr (.inr (.inl (.cmpFwd r neg (foldCmp u n k)))))
    ({ ts with pW := (W : ℤ) - 1, pU := (W : ℤ) - 1, pN := (W : ℤ) - 1 })
    W (st0 + 1) (by simp only [foldCmp_zero]) (fun _ _ => rfl)
    (fun k hk b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + 1 + k)
        { next := .inr (.inr (.inl (.cmpFwd r neg (updateCmp (foldCmp u n k) (u.testBit k)
            (n.testBit k))))), dW := 1, dU := 1, dN := 1 } (Or.inl rfl)
        (by simp only [M, evalAct, mkWork_tW, mkWork_tU, mkWork_tN,
          htW, htU, htN, tapeBits_at hk, Option.getD_some])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        foldCmp_succ, Nat.cast_add, Nat.cast_one, add_assoc])
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + 1 + W)
        { next := .inr (.inr (.inl (.cmpRew r neg (foldCmp u n W)))), dW := -1, dU := -1, dN := -1 }
        (Or.inl rfl) (by simp only [M, evalAct, mkWork_tW, htW,
          tapeBits_none (by omega : ¬ (0 ≤ (W : ℤ) ∧ (W : ℤ) < W))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        sub_eq_add_neg]
      congr 1)
  have hts0 : ({ ts with pW := (0 : ℤ), pU := (0 : ℤ), pN := (0 : ℤ) } : TapeState kTM) = ts := by
    cases ts
    simp_all
  rw [Nat.cast_zero, hts0] at hfwd
  have hrew := eval_cmp_rew tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (st0 := st0 + 1 + (W + 1))
    hu hn r neg ts htW hpW hpN hpU
  have hres := ((DetExRun.single M w rfl fun b => by
    rw [next_toCfg_of_action M w b ts (.inr (.inr (.inl (.checkInput r neg)))) st0
      { next := .inr (.inr (.inl (.cmpFwd r neg .eq))) } (Or.inl rfl) rfl]
    simp only [TapeState.applyAct, updTape, SignType.coe_zero, add_zero]).trans
    hfwd rfl).trans hrew rfl
  rw [show 1 + (W + 1) + (W + 1) = 1 + W + 1 + W + 1 by omega,
    show st0 + 1 + (W + 1) + (W + 1) = st0 + (1 + W + 1 + W + 1) by omega] at hres
  exact hres

private def subPrefixTape (u n _W k : ℕ) (z : ℤ) : Option Bool :=
  if 0 ≤ z ∧ z < k then some ((subAcc u n k).1.testBit z.toNat) else none

private theorem subPrefixTape_zero (u n W : ℕ) : subPrefixTape u n W 0 = fun _ => none := by
  funext z
  simp only [subPrefixTape]
  rw [ite_eq_right_iff]
  intro h
  omega

private theorem subPrefixTape_update {u n W k : ℕ} :
    Function.update (subPrefixTape u n W k) (k : ℤ)
      (some (subBit (u.testBit k) (n.testBit k) (subAcc u n k).2)) =
    subPrefixTape u n W (k + 1) := by
  funext z
  by_cases hz : z = (k : ℤ)
  · subst hz
    rw [Function.update_self]
    simp only [subPrefixTape, Nat.cast_nonneg, Nat.cast_lt.mpr (Nat.lt_succ_self k), and_self,
      ↓reduceIte, Int.toNat_natCast, (subAcc_spec u n (k + 1)).2.2 k (Nat.lt_succ_self k)]
  · rw [Function.update_of_ne hz, subPrefixTape, subPrefixTape]
    split_ifs with h1 h2
    · have hk : z.toNat < k := by omega
      simp only [subAcc_testBit_lt hk, subAcc_testBit_lt (Nat.lt_succ_of_lt hk)]
    · omega
    · omega
    · rfl

private theorem subPrefixTape_eq {u n W : ℕ} (hu : u < 2 ^ W) (hn : n ≤ u) :
    subPrefixTape u n W W = tapeBits W (u - n) := by
  funext z
  simp only [subPrefixTape, tapeBits]
  split_ifs with hz
  · rw [subAcc_eq_sub hu hn]
  · rfl

private theorem eval_sub_fwd {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 u n : ℕ} (hu : u < 2 ^ W) (hn : n ≤ u)
    (r' : Fin d) (neg : Bool) (ts : TapeState kTM)
    (htN : ts.tN = tapeBits W n) (hpN : ts.pN = 0)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htU : ts.tU = tapeBits W u) (hpU : ts.pU = 0)
    (htG : ts.tG = fun _ => none) (hpG : ts.pG = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetExRun M w (W + 1)
      (ts.toCfg (.inr (.inr (.inl (.subFwd r' neg false)))) st0)
      (({ ts with
          pW := (W : ℤ) - 1, pU := (W : ℤ) - 1, pN := (W : ℤ) - 1,
          tG := tapeBits W (u - n), pG := (W : ℤ) - 1 } : TapeState kTM).toCfg
        (.inr (.inr (.inl (.subRew r' neg)))) (st0 + (W + 1))) := by
  intro M
  have hfwd := DetRun.fwd_up false M w (.inr (.inr (.inl (.subFwd r' neg false))))
    (.inr (.inr (.inl (.subRew r' neg))))
    (fun k =>
      ({ ts with
          pW := (k : ℤ), pU := (k : ℤ), pN := (k : ℤ),
          tG := subPrefixTape u n W k, pG := (k : ℤ) } : TapeState kTM))
    (fun k => .inr (.inr (.inl (.subFwd r' neg (subAcc u n k).2))))
    ({ ts with
        pW := (W : ℤ) - 1, pU := (W : ℤ) - 1, pN := (W : ℤ) - 1,
        tG := tapeBits W (u - n), pG := (W : ℤ) - 1 })
    W st0 (by simp only [subAcc_zero]) (fun _ _ => rfl)
    (fun k hk b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inr (.inl (.subFwd r' neg (subAcc u n k).2))))
        (st0 + k)
        { next := .inr (.inr (.inl (.subFwd r' neg
          (subBorrow (u.testBit k) (n.testBit k) (subAcc u n k).2)))),
          wG := some (some (subBit (u.testBit k) (n.testBit k) (subAcc u n k).2)),
          dW := 1, dU := 1, dN := 1, dG := 1 }
        (Or.inl rfl) (by simp only [M, evalAct, mkWork_tW, mkWork_tU, mkWork_tN,
          htW, htU, htN, tapeBits_at hk, Option.getD_some])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        subPrefixTape_update, subAcc_succ, Nat.cast_add, Nat.cast_one, add_assoc])
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + W)
        { next := .inr (.inr (.inl (.subRew r' neg))), dW := -1, dU := -1, dN := -1, dG := -1 }
        (Or.inl rfl) (by simp only [M, evalAct, mkWork_tW, htW,
          tapeBits_none (by omega : ¬ (0 ≤ (W : ℤ) ∧ (W : ℤ) < W))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        subPrefixTape_eq hu hn, sub_eq_add_neg, Nat.add_assoc])
  have hts0 : ({ ts with
      pW := (0 : ℤ), pU := (0 : ℤ), pN := (0 : ℤ),
      tG := subPrefixTape u n W 0, pG := (0 : ℤ) } : TapeState kTM) = ts := by
    cases ts
    simp_all [subPrefixTape_zero]
  rw [Nat.cast_zero, hts0] at hfwd
  exact hfwd

/-- Phase 3 subtraction primitive writing `tapeBits W (u - n)` onto `tG`. -/
theorem eval_sub_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 u n : ℕ} (hu : u < 2 ^ W) (hn : n ≤ u)
    (r' : Fin d) (neg : Bool) (ts : TapeState kTM)
    (htN : ts.tN = tapeBits W n) (hpN : ts.pN = 0)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htU : ts.tU = tapeBits W u) (hpU : ts.pU = 0)
    (htG : ts.tG = fun _ => none) (hpG : ts.pG = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetExRun M w (W + 1 + W + 1)
      (ts.toCfg (.inr (.inr (.inl (.subFwd r' neg false)))) st0)
      (({ ts with tG := tapeBits W (u - n) } : TapeState kTM).toCfg
        (.inr (.inr (.inr (⟨false, 1, .tapeG, .const0, .const0, .afterKind r' neg 0⟩, .initBnd))))
        (st0 + (W + 1 + W + 1))) := by
  intro M
  have hfwd := eval_sub_fwd tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (st0 := st0)
    hu hn r' neg ts htN hpN htW hpW htU hpU htG hpG
  have hrew := DetRun.rew_down false M w (.inr (.inr (.inl (.subRew r' neg))))
    (.inr (.inr (.inr (⟨false, 1, .tapeG, .const0, .const0, .afterKind r' neg 0⟩, .initBnd))))
    (fun p => { ts with pW := p, pU := p, pN := p, tG := tapeBits W (u - n), pG := p })
    ({ ts with tG := tapeBits W (u - n) }) W (st0 + (W + 1)) rfl
    (fun k hk b => by
      rw [next_toCfg_of_action M w b _ _ _
        { next := .inr (.inr (.inl (.subRew r' neg))), dW := -1, dU := -1, dN := -1, dG := -1 }
        (Or.inl rfl) (by simp only [M, evalAct, mkWork_tW, htW, tapeBits_at hk])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        sub_eq_add_neg]
      congr 1
      omega)
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + (W + 1) + W)
        { next := .inr (.inr (.inr (⟨false, 1, .tapeG, .const0, .const0, .afterKind r' neg 0⟩,
            .initBnd))), dW := 1, dU := 1, dN := 1, dG := 1 }
        (Or.inl rfl) (by simp only [M, evalAct, mkWork_tW, htW,
          tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < W))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        neg_add_cancel, Nat.add_assoc, show ({ ts with
            tG := tapeBits W (u - n), pW := 0, pU := 0, pN := 0, pG := 0 } : TapeState kTM) =
            { ts with tG := tapeBits W (u - n) } from by
          cases ts
          simp_all])
  rw [Nat.add_assoc] at hrew
  exact hfwd.trans hrew rfl

private theorem tapeBits_lsbValue_snoc (bs : List Bool) (b : Bool) :
    Function.update (tapeBits bs.length (lsbValue bs)) (bs.length : ℤ) (some b) =
      tapeBits (bs ++ [b]).length (lsbValue (bs ++ [b])) := by
  have hlen : (bs ++ [b]).length = bs.length + 1 := by
    simp only [List.length_append, List.length_singleton]
  have hlt_snoc : bs.length < (bs ++ [b]).length := by
    rw [hlen]
    omega
  rw [hlen]
  funext z
  by_cases hz : z = (bs.length : ℤ)
  · subst hz
    simp only [Function.update_self, tapeBits, Nat.cast_nonneg, Nat.cast_add, Nat.cast_one,
      lt_add_one, and_self, ↓reduceIte, Int.toNat_natCast, testBit_lsbValue,
      List.getD_eq_getElem _ _ hlt_snoc,
      List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
  · rw [Function.update_of_ne hz, tapeBits, tapeBits]
    by_cases h1 : 0 ≤ z ∧ z < (bs.length : ℤ)
    · have h2 : 0 ≤ z ∧ z < ((bs.length + 1 : ℕ) : ℤ) := ⟨h1.1, by omega⟩
      have hz_lt : z.toNat < bs.length := by omega
      have hzt : z.toNat < (bs ++ [b]).length := lt_trans hz_lt hlt_snoc
      simp only [h1, h2, and_self, ↓reduceIte, testBit_lsbValue,
        List.getD_eq_getElem _ _ hz_lt,
        List.getD_eq_getElem _ _ hzt,
        List.getElem_append_left hz_lt]
    · have h2 : ¬ (0 ≤ z ∧ z < ((bs.length + 1 : ℕ) : ℤ)) := by omega
      simp only [h1, h2, ↓reduceIte]

private theorem eval_guessU'_post {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 : ℕ} (isUniv : Bool)
    (qFwd qRew : EvalSt d) (qEnd : AC0State Kw Cw d kTM StateTM)
    (hkFwd : ac0Kind (Kw := Kw) (Cw := Cw) (kTM := kTM) (StateTM := StateTM)
      (.inr (.inr (.inl qFwd))) = if isUniv then .universal else .existential)
    (hkRew : ac0Kind (Kw := Kw) (Cw := Cw) (kTM := kTM) (StateTM := StateTM)
      (.inr (.inr (.inl qRew))) = if isUniv then .universal else .existential)
    (hactFwd : ∀ ib wN wW wU wU' b,
      evalAct (Kw := Kw) (Cw := Cw) (d := d) (kTM := kTM) (StateTM := StateTM)
        qFwd ib wN wW wU wU' b =
      match wW with
      | some _ => { next := .inr (.inr (.inl qFwd)), wU' := some (some b), dW := 1, dU' := 1 }
      | none => { next := .inr (.inr (.inl qRew)), dW := -1, dU' := -1 })
    (hactRew : ∀ ib wN wW wU wU' b,
      evalAct (Kw := Kw) (Cw := Cw) (d := d) (kTM := kTM) (StateTM := StateTM)
        qRew ib wN wW wU wU' b =
      match wW with
      | some _ => { next := .inr (.inr (.inl qRew)), dW := -1, dU' := -1 }
      | none => { next := qEnd, dW := 1, dU' := 1 })
    (ts : TapeState kTM) (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0) (hpU' : ts.pU' = 0)
    (bs : List Bool) (hbs : bs.length = W) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetRun isUniv M w (W + 2)
      (({ ts with
            tU' := tapeBits bs.length (lsbValue bs), pW := (bs.length : ℤ),
            pU' := (bs.length : ℤ) } : TapeState kTM).toCfg
        (.inr (.inr (.inl qFwd))) (st0 + bs.length))
      (({ ts with tU' := tapeBits W (lsbValue bs) } : TapeState kTM).toCfg qEnd
        (st0 + (2 * W + 2))) := by
  intro M
  have hts1 : ({ ts with tU' := tapeBits W (lsbValue bs), pW := 0, pU' := 0 } : TapeState kTM) =
      { ts with tU' := tapeBits W (lsbValue bs) } := by
    cases ts
    simp_all
  have hsw : DetRun isUniv M w 1
      (({ ts with
            tU' := tapeBits bs.length (lsbValue bs), pW := (bs.length : ℤ),
            pU' := (bs.length : ℤ) } : TapeState kTM).toCfg
        (.inr (.inr (.inl qFwd))) (st0 + bs.length))
      (({ ts with
            tU' := tapeBits W (lsbValue bs), pW := (W : ℤ) - 1,
            pU' := (W : ℤ) - 1 } : TapeState kTM).toCfg
        (.inr (.inr (.inl qRew))) (st0 + W + 1)) := by
    refine DetRun.single isUniv M w hkFwd fun b => ?_
    rw [next_toCfg_of_action M w b _ (.inr (.inr (.inl qFwd))) (st0 + bs.length)
      { next := .inr (.inr (.inl qRew)), dW := -1, dU' := -1 } (alt_or_of_eq hkFwd)
      (by simp only [M, mkWork_tW, htW, hbs,
        tapeBits_none (by omega : ¬ (0 ≤ (W : ℤ) ∧ (W : ℤ) < W)), hactFwd])]
    simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
      hbs, sub_eq_add_neg]
  have hrew := DetRun.rew_down isUniv M w (.inr (.inr (.inl qRew))) qEnd
    (fun p => { ts with tU' := tapeBits W (lsbValue bs), pW := p, pU' := p })
    ({ ts with tU' := tapeBits W (lsbValue bs) }) W (st0 + W + 1) hkRew
    (fun k hk b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inr (.inl qRew))) _
        { next := .inr (.inr (.inl qRew)), dW := -1, dU' := -1 } (alt_or_of_eq hkRew)
        (by simp only [M, mkWork_tW, htW, tapeBits_at hk, hactRew])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero,
        add_zero, sub_eq_add_neg]
      congr 1
      omega)
    (fun b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inr (.inl qRew))) _
        { next := qEnd, dW := 1, dU' := 1 } (alt_or_of_eq hkRew) (by
          simp only [M, mkWork_tW, htW,
            tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < W)), hactRew])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        neg_add_cancel, hts1]
      congr 1)
  rw [show st0 + W + 1 + (W + 1) = st0 + (2 * W + 2) by omega] at hrew
  exact (show 1 + (W + 1) = W + 2 by omega) ▸ hsw.trans hrew hkRew

private theorem eval_guessU'_generic {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 : ℕ} (isUniv : Bool)
    (qFwd qRew : EvalSt d) (qEnd : AC0State Kw Cw d kTM StateTM)
    (hkFwd : ac0Kind (Kw := Kw) (Cw := Cw) (kTM := kTM) (StateTM := StateTM)
      (.inr (.inr (.inl qFwd))) = if isUniv then .universal else .existential)
    (hkRew : ac0Kind (Kw := Kw) (Cw := Cw) (kTM := kTM) (StateTM := StateTM)
      (.inr (.inr (.inl qRew))) = if isUniv then .universal else .existential)
    (hactFwd : ∀ ib wN wW wU wU' b,
      evalAct (Kw := Kw) (Cw := Cw) (d := d) (kTM := kTM) (StateTM := StateTM)
        qFwd ib wN wW wU wU' b =
      match wW with
      | some _ => { next := .inr (.inr (.inl qFwd)), wU' := some (some b), dW := 1, dU' := 1 }
      | none => { next := .inr (.inr (.inl qRew)), dW := -1, dU' := -1 })
    (hactRew : ∀ ib wN wW wU wU' b,
      evalAct (Kw := Kw) (Cw := Cw) (d := d) (kTM := kTM) (StateTM := StateTM)
        qRew ib wN wW wU wU' b =
      match wW with
      | some _ => { next := .inr (.inr (.inl qRew)), dW := -1, dU' := -1 }
      | none => { next := qEnd, dW := 1, dU' := 1 })
    (ts : TapeState kTM) (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htU' : ts.tU' = fun _ => none) (hpU' : ts.pU' = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let c0 := ts.toCfg (.inr (.inr (.inl qFwd))) st0
    let cEnd v := ({ ts with tU' := tapeBits W v } : TapeState kTM).toCfg qEnd (st0 + (2 * W + 2))
    (∀ coins, coins.length = 2 * W + 2 → ∃ v < 2 ^ W,
      M.stepCoins w coins c0 = cEnd v ∧
      M.altCount w coins c0 ≤
        if M.kind qEnd = (if isUniv then .existential else .universal) then 1 else 0) ∧
    (∀ rem, M.AcceptsWithin w (2 * W + 2 + rem) c0 ↔
      if isUniv then ∀ v < 2 ^ W, M.AcceptsWithin w rem (cEnd v)
      else ∃ v < 2 ^ W, M.AcceptsWithin w rem (cEnd v)) := by
  intro M c0 cEnd
  let cfgFwd (bs : List Bool) :=
    ({ ts with
        tU' := tapeBits bs.length (lsbValue bs), pW := (bs.length : ℤ),
        pU' := (bs.length : ℤ) } : TapeState kTM).toCfg
      (.inr (.inr (.inl qFwd)) : AC0State Kw Cw d kTM StateTM) (st0 + bs.length)
  have hc0 : cfgFwd [] = c0 := by
    simp only [cfgFwd, c0, List.length_nil, tapeBits_zero, Nat.cast_zero, add_zero]
    congr 1
    cases ts
    simp_all
  have hspec := guess_run_spec isUniv M w W (W + 2) cfgFwd cEnd (fun _ _ => hkFwd)
    (fun bs b hlen => by
      rw [next_toCfg_of_action M w b _ (.inr (.inr (.inl qFwd))) (st0 + bs.length)
        { next := .inr (.inr (.inl qFwd)), wU' := some (some b), dW := 1, dU' := 1 }
        (alt_or_of_eq hkFwd)
        (by simp only [M, mkWork_tW, htW, tapeBits_at hlen, hactFwd])]
      simp only [cfgFwd, TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero,
        add_zero, tapeBits_lsbValue_snoc, List.length_append, List.length_singleton, Nat.cast_add,
        Nat.cast_one, Nat.add_assoc])
    (fun bs hbs => eval_guessU'_post tm b0 b10 b11 Kw Cw d Kwpos Cwpos isUniv qFwd qRew qEnd
      hkFwd hkRew hactFwd hactRew ts htW hpW hpU' bs hbs)
  rw [hc0, show W + (W + 2) = 2 * W + 2 by omega] at hspec
  exact hspec

/-- Existentially guess the `W`-bit output wire `u` onto `tU`. -/
theorem eval_guessOut_spec {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 : ℕ} (ts : TapeState kTM) (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htU' : ts.tU' = fun _ => none) (hpU' : ts.pU' = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let qEnd : AC0State Kw Cw d kTM StateTM :=
      .inr (.inr (.inr (⟨false, 0, .tapeU', .const0, .const0, .afterOutput⟩, .initBnd)))
    let c0 := ts.toCfg (.inr (.inr (.inl .guessOutFwd)) : AC0State Kw Cw d kTM StateTM) st0
    let cEnd v := ({ ts with tU' := tapeBits W v } : TapeState kTM).toCfg qEnd (st0 + (2 * W + 2))
    (∀ coins, coins.length = 2 * W + 2 → ∃ v < 2 ^ W,
      M.stepCoins w coins c0 = cEnd v ∧ M.altCount w coins c0 = 0) ∧
    (∀ rem, M.AcceptsWithin w (2 * W + 2 + rem) c0 ↔
      ∃ v < 2 ^ W, M.AcceptsWithin w rem (cEnd v)) := by
  intro M qEnd c0 cEnd
  have h := eval_guessU'_generic tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (W := W) (st0 := st0)
    false .guessOutFwd .guessOutRew qEnd rfl rfl (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
    ts htW hpW htU' hpU'
  refine ⟨fun coins hc => ?_,
    fun rem => by simpa only [Bool.false_eq_true, ↓reduceIte] using h.2 rem⟩
  obtain ⟨v, hv, hs, ha⟩ := h.1 coins hc
  simp only [Bool.false_eq_true, ↓reduceIte] at ha
  exact ⟨v, hv, hs, Nat.le_zero.mp ha⟩

/-- Deterministically flip evaluation polarity `neg` while keeping `u` on `tU`. -/
theorem eval_guessNot_spec {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 : ℕ} (r' : Fin d) (neg : Bool) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htU' : ts.tU' = fun _ => none) (hpU' : ts.pU' = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let qEnd : AC0State Kw Cw d kTM StateTM :=
      .inr (.inr (.inr (⟨false, 2, .tapeG, .const0, .tapeU', .afterEdge false r' (!neg)⟩,
        .initBnd)))
    let c0 := ts.toCfg (.inr (.inr (.inl (.guessNotFwd r' neg))) : AC0State Kw Cw d kTM StateTM) st0
    let cEnd v := ({ ts with tU' := tapeBits W v } : TapeState kTM).toCfg qEnd (st0 + (2 * W + 2))
    (∀ coins, coins.length = 2 * W + 2 → ∃ v < 2 ^ W,
      M.stepCoins w coins c0 = cEnd v ∧ M.altCount w coins c0 = 0) ∧
    (∀ rem, M.AcceptsWithin w (2 * W + 2 + rem) c0 ↔
      ∃ v < 2 ^ W, M.AcceptsWithin w rem (cEnd v)) := by
  intro M qEnd c0 cEnd
  have h := eval_guessU'_generic tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (W := W) (st0 := st0)
    false (.guessNotFwd r' neg) (.guessNotRew r' neg) qEnd rfl rfl (fun _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ => rfl) ts htW hpW htU' hpU'
  refine ⟨fun coins hc => ?_,
    fun rem => by simpa only [Bool.false_eq_true, ↓reduceIte] using h.2 rem⟩
  obtain ⟨v, hv, hs, ha⟩ := h.1 coins hc
  simp only [Bool.false_eq_true, ↓reduceIte] at ha
  exact ⟨v, hv, hs, Nat.le_zero.mp ha⟩

/-- Guess the `W`-bit child wire `u'` onto `tU'` and dispatch edge DCL verification. -/
theorem eval_guessU'_spec {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 : ℕ} (isUniv : Bool) (r' : Fin d) (neg : Bool) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htU' : ts.tU' = fun _ => none) (hpU' : ts.pU' = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let qEnd : AC0State Kw Cw d kTM StateTM :=
      .inr (.inr (.inr
        (⟨isUniv, 2, .tapeG, .tapeJ, .tapeU', .afterEdge isUniv r' neg⟩, .initBnd)))
    let c0 :=
      ts.toCfg (.inr (.inr (.inl (.guessU'Fwd isUniv r' neg))) : AC0State Kw Cw d kTM StateTM) st0
    let cEnd v := ({ ts with tU' := tapeBits W v } : TapeState kTM).toCfg qEnd (st0 + (2 * W + 2))
    (∀ coins, coins.length = 2 * W + 2 → ∃ v < 2 ^ W,
      M.stepCoins w coins c0 = cEnd v ∧ M.altCount w coins c0 = 0) ∧
    (∀ rem, M.AcceptsWithin w (2 * W + 2 + rem) c0 ↔
      if isUniv then ∀ v < 2 ^ W, M.AcceptsWithin w rem (cEnd v)
      else ∃ v < 2 ^ W, M.AcceptsWithin w rem (cEnd v)) := by
  intro M qEnd c0 cEnd
  have h := eval_guessU'_generic tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (W := W) (st0 := st0)
    isUniv (.guessU'Fwd isUniv r' neg) (.guessU'Rew isUniv r' neg) qEnd
    (by cases isUniv <;> rfl) (by cases isUniv <;> rfl)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) ts htW hpW htU' hpU'
  refine ⟨fun coins hc => ?_, h.2⟩
  obtain ⟨v, hv, hs, ha⟩ := h.1 coins hc
  refine ⟨v, hv, hs, Nat.le_zero.mp ?_⟩
  cases isUniv
  · simp only [Bool.false_eq_true, ↓reduceIte] at ha
    exact ha
  · simp only [↓reduceIte] at ha
    exact ha

private theorem eval_guessJ_rew {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 : ℕ} (isUniv : Bool) (r' : Fin d) (neg : Bool) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0) (hpJ : ts.pJ = 0) (v : ℕ) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetRun isUniv M w (W + 1)
      (({ ts with tJ := tapeBits W v, pW := (W : ℤ) - 1, pJ := (W : ℤ) - 1 } :
        TapeState kTM).toCfg (.inr (.inr (.inl (.guessJRew isUniv r' neg)))) (st0 + W + 1))
      (({ ts with tJ := tapeBits W v } : TapeState kTM).toCfg
        (.inr (.inr (.inl (.guessU'Fwd isUniv r' neg)))) (st0 + (2 * W + 2))) := by
  intro M
  have hk_or : M.kind (.inr (.inr (.inl (.guessJRew isUniv r' neg)))) = .existential ∨
      M.kind (.inr (.inr (.inl (.guessJRew isUniv r' neg)))) = .universal :=
    alt_or_of_eq (b := isUniv) (by cases isUniv <;> rfl)
  have hrew := DetRun.rew_down isUniv M w (.inr (.inr (.inl (.guessJRew isUniv r' neg))))
    (.inr (.inr (.inl (.guessU'Fwd isUniv r' neg))))
    (fun p => { ts with tJ := tapeBits W v, pW := p, pJ := p }) ({ ts with tJ := tapeBits W v })
    W (st0 + W + 1) (by cases isUniv <;> rfl)
    (fun k hk b => by
      rw [next_toCfg_of_action M w b _ _ _
        { next := .inr (.inr (.inl (.guessJRew isUniv r' neg))), dW := -1, dJ := -1 }
        hk_or
        (by simp only [M, mkWork_tW, htW, tapeBits_at hk, evalAct])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        sub_eq_add_neg]
      congr 1
      omega)
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ _
        { next := .inr (.inr (.inl (.guessU'Fwd isUniv r' neg))), dW := 1, dJ := 1 }
        hk_or (by
          simp only [M, mkWork_tW, htW,
            tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < W)), evalAct])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        neg_add_cancel]
      congr 1
      cases ts
      simp_all)
  simpa only [show st0 + W + 1 + (W + 1) = st0 + (2 * W + 2) by omega] using hrew

/-- Guess the `W`-bit child edge index `j` onto `tJ`. -/
theorem eval_guessJ_spec {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 : ℕ} (isUniv : Bool) (r' : Fin d) (neg : Bool) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0) (htJ : ts.tJ = fun _ => none) (hpJ : ts.pJ = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let qEnd : AC0State Kw Cw d kTM StateTM := .inr (.inr (.inl (.guessU'Fwd isUniv r' neg)))
    let c0 :=
      ts.toCfg (.inr (.inr (.inl (.guessJFwd isUniv r' neg))) : AC0State Kw Cw d kTM StateTM) st0
    let cEnd j := ({ ts with tJ := tapeBits W j } : TapeState kTM).toCfg qEnd (st0 + (2 * W + 2))
    (∀ coins, coins.length = 2 * W + 2 → ∃ j < 2 ^ W,
      M.stepCoins w coins c0 = cEnd j ∧ M.altCount w coins c0 = 0) ∧
    (∀ rem, M.AcceptsWithin w (2 * W + 2 + rem) c0 ↔
      if isUniv then ∀ j < 2 ^ W, M.AcceptsWithin w rem (cEnd j)
      else ∃ j < 2 ^ W, M.AcceptsWithin w rem (cEnd j)) := by
  intro M qEnd c0 cEnd
  let cfgFwd (bs : List Bool) :=
    ({ ts with
        tJ := tapeBits bs.length (lsbValue bs), pW := (bs.length : ℤ),
        pJ := (bs.length : ℤ) } : TapeState kTM).toCfg
      (.inr (.inr (.inl (.guessJFwd isUniv r' neg))) : AC0State Kw Cw d kTM StateTM)
      (st0 + bs.length)
  have hc0 : cfgFwd [] = c0 := by
    simp only [cfgFwd, c0, List.length_nil, tapeBits_zero, Nat.cast_zero, add_zero]
    congr 1
    cases ts
    simp_all
  have hspec := guess_run_spec isUniv M w W (W + 2) cfgFwd cEnd (fun _ _ => by cases isUniv <;> rfl)
    (fun bs b hlen => by
      rw [next_toCfg_of_action M w b
        ({ ts with
            tJ := tapeBits bs.length (lsbValue bs), pW := (bs.length : ℤ),
            pJ := (bs.length : ℤ) } : TapeState kTM)
        (.inr (.inr (.inl (.guessJFwd isUniv r' neg)))) (st0 + bs.length)
        { next := .inr (.inr (.inl (.guessJFwd isUniv r' neg))),
          wJ := some (some b), dW := 1, dJ := 1 }
        (alt_or_of_eq (b := isUniv) (by cases isUniv <;> rfl))
        (by simp only [M, mkWork_tW, htW, tapeBits_at hlen, evalAct])]
      simp only [cfgFwd, TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero,
        add_zero, tapeBits_lsbValue_snoc, List.length_append, List.length_singleton, Nat.cast_add,
        Nat.cast_one, Nat.add_assoc])
    (fun bs hbs => by
      have hsw : DetRun isUniv M w 1 (cfgFwd bs)
          (({ ts with
              tJ := tapeBits W (lsbValue bs), pW := (W : ℤ) - 1,
              pJ := (W : ℤ) - 1 } : TapeState kTM).toCfg
            (.inr (.inr (.inl (.guessJRew isUniv r' neg)))) (st0 + W + 1)) := by
        refine DetRun.single isUniv M w (by cases isUniv <;> rfl) fun b => ?_
        dsimp only [cfgFwd]
        rw [next_toCfg_of_action M w b _ (.inr (.inr (.inl (.guessJFwd isUniv r' neg))))
          (st0 + bs.length)
          { next := .inr (.inr (.inl (.guessJRew isUniv r' neg))), dW := -1, dJ := -1 }
          (alt_or_of_eq (b := isUniv) (by cases isUniv <;> rfl)) (by
            simp only [M, mkWork_tW, htW, hbs,
              tapeBits_none (by omega : ¬ (0 ≤ (W : ℤ) ∧ (W : ℤ) < W)), evalAct])]
        simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
          hbs, sub_eq_add_neg]
      have hrew := eval_guessJ_rew tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (st0 := st0)
        isUniv r' neg ts htW hpW hpJ (lsbValue bs)
      exact (show 1 + (W + 1) = W + 2 by omega) ▸ hsw.trans hrew (by cases isUniv <;> rfl))
  rw [hc0, show W + (W + 2) = 2 * W + 2 by omega] at hspec
  refine ⟨fun coins hc => ?_, hspec.2⟩
  obtain ⟨j, hj, hs, ha⟩ := hspec.1 coins hc
  refine ⟨j, hj, hs, Nat.le_zero.mp ?_⟩
  cases isUniv
  · simp only [Bool.false_eq_true, ↓reduceIte] at ha
    exact ha
  · simp only [↓reduceIte] at ha
    exact ha

private def clearPrefix (t0 : ℤ → Option Bool) (k : ℕ) (z : ℤ) : Option Bool :=
  if 0 ≤ z ∧ z < k then none else t0 z

private theorem clearPrefix_zero (t0 : ℤ → Option Bool) : clearPrefix t0 0 = t0 := by
  funext z
  simp only [clearPrefix, Nat.cast_zero]
  rw [ite_eq_right_iff]
  intro h
  omega

private theorem clearPrefix_eq {t0 : ℤ → Option Bool} {W : ℕ}
    (ht0 : ∀ z : ℤ, ¬ (0 ≤ z ∧ z < W) → t0 z = none) :
    clearPrefix t0 W = fun _ => none := by
  funext z
  simp only [clearPrefix]
  split_ifs with h
  · rfl
  · exact ht0 z h

private theorem clearPrefix_update (t0 : ℤ → Option Bool) (k : ℕ) :
    Function.update (clearPrefix t0 k) (k : ℤ) none = clearPrefix t0 (k + 1) := by
  funext z
  by_cases hz : z = (k : ℤ)
  · subst hz
    rw [Function.update_self, clearPrefix]
    simp only [Nat.cast_nonneg, Nat.cast_add, Nat.cast_one, lt_add_one, and_self, ↓reduceIte]
  · rw [Function.update_of_ne hz, clearPrefix, clearPrefix]
    split_ifs with h1 h2 <;> first | rfl | omega

/-- Erase `tG` back to all blanks before returning to the output or gate loop. -/
theorem eval_eraseG_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 : ℕ} (r' : Fin d) (neg : Bool) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htG : ∀ z : ℤ, ¬ (0 ≤ z ∧ z < W) → ts.tG z = none) (hpG : ts.pG = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetExRun M w (W + 1 + (W + 1))
      (ts.toCfg (.inr (.inr (.inl (.eraseGJ1Fwd r' neg)))) st0)
      (({ ts with tG := fun _ => none } : TapeState kTM).toCfg
        (.inr (.inr (.inl (.eraseGJ2Fwd r' neg)))) (st0 + (W + 1 + (W + 1)))) := by
  intro M
  have hts0 : ({ ts with pW := (0 : ℤ), tG := clearPrefix ts.tG 0, pG := (0 : ℤ) } :
      TapeState kTM) = ts := by
    cases ts
    dsimp only at hpW hpG
    simp [hpW, hpG, clearPrefix_zero]
  have hts1 : ({ ts with tG := fun _ => none, pW := 0, pG := 0 } : TapeState kTM) =
      { ts with tG := fun _ => none } := by
    cases ts
    dsimp only at hpW hpG
    simp [hpW, hpG]
  have hfwd := DetRun.fwd_up false M w (.inr (.inr (.inl (.eraseGJ1Fwd r' neg))))
    (.inr (.inr (.inl (.eraseGJ1Rew r' neg))))
    (fun k => { ts with pW := (k : ℤ), tG := clearPrefix ts.tG k, pG := (k : ℤ) })
    (fun _ => .inr (.inr (.inl (.eraseGJ1Fwd r' neg))))
    ({ ts with pW := (W : ℤ) - 1, tG := fun _ => none, pG := (W : ℤ) - 1 })
    W st0 rfl (fun _ _ => rfl)
    (fun k hk b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + k)
        { next := .inr (.inr (.inl (.eraseGJ1Fwd r' neg))), wG := some none, dW := 1, dG := 1 }
        (Or.inl rfl) (by simp only [M, evalAct, mkWork_tW, htW, tapeBits_at hk])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        clearPrefix_update, Nat.cast_add, Nat.cast_one, add_assoc])
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + W)
        { next := .inr (.inr (.inl (.eraseGJ1Rew r' neg))), dW := -1, dG := -1 } (Or.inl rfl)
        (by
          simp only [M, evalAct, mkWork_tW, htW,
            tapeBits_none (by omega : ¬ (0 ≤ (W : ℤ) ∧ (W : ℤ) < W))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        clearPrefix_eq htG, sub_eq_add_neg]
      congr 1)
  rw [Nat.cast_zero, hts0] at hfwd
  have hrew := DetRun.rew_down false M w (.inr (.inr (.inl (.eraseGJ1Rew r' neg))))
    (.inr (.inr (.inl (.eraseGJ2Fwd r' neg))))
    (fun p => { ts with pW := p, tG := fun _ => none, pG := p })
    ({ ts with tG := fun _ => none }) W (st0 + (W + 1)) rfl
    (fun k hk b => by
      rw [next_toCfg_of_action M w b _ _ _
        { next := .inr (.inr (.inl (.eraseGJ1Rew r' neg))), dW := -1, dG := -1 } (Or.inl rfl)
        (by simp only [M, evalAct, mkWork_tW, htW, tapeBits_at hk])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        sub_eq_add_neg]
      congr 1
      omega)
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + (W + 1) + W)
        { next := .inr (.inr (.inl (.eraseGJ2Fwd r' neg))), dW := 1, dG := 1 } (Or.inl rfl)
        (by
          simp only [M, evalAct, mkWork_tW, htW,
            tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < W))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        neg_add_cancel, hts1, Nat.add_assoc])
  rw [Nat.add_assoc] at hrew
  exact hfwd.trans hrew rfl

private theorem eval_eraseJ_rew {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 : ℕ} (r' : Fin d) (neg : Bool) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0) (hpJ : ts.pJ = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetExRun M w (W + 1)
      (({ ts with pW := (W : ℤ) - 1, tJ := fun _ => none, pJ := (W : ℤ) - 1 } :
        TapeState kTM).toCfg (.inr (.inr (.inl (.eraseGJ2Rew r' neg)))) st0)
      (({ ts with tJ := fun _ => none } : TapeState kTM).toCfg
        (.inr (.inr (.inl (.moveU'ToUFwd r'.castSucc neg)))) (st0 + (W + 1))) := by
  intro M
  have hts1 : ({ ts with tJ := fun _ => none, pW := 0, pJ := 0 } : TapeState kTM) =
      { ts with tJ := fun _ => none } := by
    cases ts
    dsimp only at hpW hpJ
    simp [hpW, hpJ]
  exact DetRun.rew_down false M w (.inr (.inr (.inl (.eraseGJ2Rew r' neg))))
    (.inr (.inr (.inl (.moveU'ToUFwd r'.castSucc neg))))
    (fun p => { ts with pW := p, tJ := fun _ => none, pJ := p })
    ({ ts with tJ := fun _ => none }) W st0 rfl
    (fun k hk b => by
      rw [next_toCfg_of_action M w b _ _ _
        { next := .inr (.inr (.inl (.eraseGJ2Rew r' neg))), dW := -1, dJ := -1 } (Or.inl rfl)
        (by simp only [M, evalAct, mkWork_tW, htW, tapeBits_at hk])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        sub_eq_add_neg]
      congr 1
      omega)
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + W)
        { next := .inr (.inr (.inl (.moveU'ToUFwd r'.castSucc neg))), dW := 1, dJ := 1 }
        (Or.inl rfl) (by
          simp only [M, evalAct, mkWork_tW, htW,
            tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < W))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        neg_add_cancel, hts1, Nat.add_assoc])

/-- Erase `tJ` back to all blanks while advancing to `moveU'ToUFwd`. -/
theorem eval_eraseJ_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 : ℕ} (r' : Fin d) (neg : Bool) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htJ : ∀ z : ℤ, ¬ (0 ≤ z ∧ z < W) → ts.tJ z = none) (hpJ : ts.pJ = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetExRun M w (W + 1 + (W + 1))
      (ts.toCfg (.inr (.inr (.inl (.eraseGJ2Fwd r' neg)))) st0)
      (({ ts with tJ := fun _ => none } : TapeState kTM).toCfg
        (.inr (.inr (.inl (.moveU'ToUFwd r'.castSucc neg)))) (st0 + (W + 1 + (W + 1)))) := by
  intro M
  have hts0 : ({ ts with pW := (0 : ℤ), tJ := clearPrefix ts.tJ 0, pJ := (0 : ℤ) } :
      TapeState kTM) = ts := by
    cases ts
    dsimp only at hpW hpJ
    simp [hpW, hpJ, clearPrefix_zero]
  have hfwd := DetRun.fwd_up false M w (.inr (.inr (.inl (.eraseGJ2Fwd r' neg))))
    (.inr (.inr (.inl (.eraseGJ2Rew r' neg))))
    (fun k => { ts with pW := (k : ℤ), tJ := clearPrefix ts.tJ k, pJ := (k : ℤ) })
    (fun _ => .inr (.inr (.inl (.eraseGJ2Fwd r' neg))))
    ({ ts with pW := (W : ℤ) - 1, tJ := fun _ => none, pJ := (W : ℤ) - 1 })
    W st0 rfl (fun _ _ => rfl)
    (fun k hk b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + k)
        { next := .inr (.inr (.inl (.eraseGJ2Fwd r' neg))), wJ := some none, dW := 1, dJ := 1 }
        (Or.inl rfl) (by simp only [M, evalAct, mkWork_tW, htW, tapeBits_at hk])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        clearPrefix_update, Nat.cast_add, Nat.cast_one, add_assoc])
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + W)
        { next := .inr (.inr (.inl (.eraseGJ2Rew r' neg))), dW := -1, dJ := -1 } (Or.inl rfl) (by
          simp only [M, evalAct, mkWork_tW, htW,
            tapeBits_none (by omega : ¬ (0 ≤ (W : ℤ) ∧ (W : ℤ) < W))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        clearPrefix_eq htJ, sub_eq_add_neg]
      congr 1)
  rw [Nat.cast_zero, hts0] at hfwd
  have hrew := eval_eraseJ_rew tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (W := W)
    (st0 := st0 + (W + 1)) r' neg ts htW hpW hpJ
  rw [Nat.add_assoc] at hrew
  exact hfwd.trans hrew rfl

private def movePrefix (t0 : ℤ → Option Bool) (v k : ℕ) (z : ℤ) : Option Bool :=
  if 0 ≤ z ∧ z < k then some (v.testBit z.toNat) else t0 z

private theorem movePrefix_zero (t0 : ℤ → Option Bool) (v : ℕ) : movePrefix t0 v 0 = t0 := by
  funext z
  simp only [movePrefix, Nat.cast_zero]
  rw [ite_eq_right_iff]
  intro h
  omega

private theorem movePrefix_eq {t0 : ℤ → Option Bool} {v W : ℕ}
    (ht0 : ∀ z : ℤ, ¬ (0 ≤ z ∧ z < W) → t0 z = none) :
    movePrefix t0 v W = tapeBits W v := by
  funext z
  simp only [movePrefix, tapeBits]
  split_ifs with h
  · rfl
  · exact ht0 z h

private theorem movePrefix_update (t0 : ℤ → Option Bool) (v k : ℕ) :
    Function.update (movePrefix t0 v k) (k : ℤ) (some (v.testBit k)) = movePrefix t0 v (k + 1) := by
  funext z
  by_cases hz : z = (k : ℤ)
  · subst hz
    rw [Function.update_self, movePrefix]
    simp only [Nat.cast_nonneg, Nat.cast_add, Nat.cast_one, lt_add_one, and_self, ↓reduceIte,
      Int.toNat_natCast]
  · rw [Function.update_of_ne hz, movePrefix, movePrefix]
    split_ifs with h1 h2 <;> first | rfl | omega

private theorem eval_moveU'ToU_rew {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 v : ℕ} (r : Fin (d + 1)) (neg : Bool) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0) (hpU : ts.pU = 0) (hpU' : ts.pU' = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetExRun M w (W + 1)
      (({ ts with
          pW := (W : ℤ) - 1, tU := tapeBits W v, pU := (W : ℤ) - 1,
          tU' := fun _ => none, pU' := (W : ℤ) - 1 } : TapeState kTM).toCfg
        (.inr (.inr (.inl (.moveU'ToURew r neg)))) st0)
      (({ ts with tU := tapeBits W v, tU' := fun _ => none } : TapeState kTM).toCfg
        (.inr (.inr (.inl (.checkInput r neg)))) (st0 + (W + 1))) := by
  intro M
  have hts1 : ({ ts with tU := tapeBits W v, tU' := fun _ => none, pW := 0, pU := 0, pU' := 0 } :
      TapeState kTM) = { ts with tU := tapeBits W v, tU' := fun _ => none } := by
    cases ts
    simp_all
  exact DetRun.rew_down false M w (.inr (.inr (.inl (.moveU'ToURew r neg))))
    (.inr (.inr (.inl (.checkInput r neg))))
    (fun p => { ts with pW := p, tU := tapeBits W v, pU := p, tU' := fun _ => none, pU' := p })
    ({ ts with tU := tapeBits W v, tU' := fun _ => none }) W st0 rfl
    (fun k hk b => by
      rw [next_toCfg_of_action M w b _ _ _
        { next := .inr (.inr (.inl (.moveU'ToURew r neg))), dW := -1, dU := -1, dU' := -1 }
        (Or.inl rfl) (by simp only [M, evalAct, mkWork_tW, htW, tapeBits_at hk])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        sub_eq_add_neg]
      congr 1
      omega)
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + W)
        { next := .inr (.inr (.inl (.checkInput r neg))), dW := 1, dU := 1, dU' := 1 }
        (Or.inl rfl) (by simp only [M, evalAct, mkWork_tW, htW,
          tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < W))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        neg_add_cancel, hts1, Nat.add_assoc])

/-- Move the `W`-bit value on `tU'` onto `tU` and erase `tU'`. -/
theorem eval_moveU'ToU_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 v : ℕ} (r : Fin (d + 1)) (neg : Bool) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htU : ∀ z : ℤ, ¬ (0 ≤ z ∧ z < W) → ts.tU z = none) (hpU : ts.pU = 0)
    (htU' : ts.tU' = tapeBits W v) (hpU' : ts.pU' = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetExRun M w (W + 1 + (W + 1))
      (ts.toCfg (.inr (.inr (.inl (.moveU'ToUFwd r neg)))) st0)
      (({ ts with tU := tapeBits W v, tU' := fun _ => none } : TapeState kTM).toCfg
        (.inr (.inr (.inl (.checkInput r neg)))) (st0 + (W + 1 + (W + 1)))) := by
  intro M
  have hts0 : ({ ts with
      pW := (0 : ℤ), tU := movePrefix ts.tU v 0, pU := (0 : ℤ),
      tU' := clearPrefix (tapeBits W v) 0, pU' := (0 : ℤ) } : TapeState kTM) = ts := by
    cases ts
    simp_all [movePrefix_zero, clearPrefix_zero]
  have hfwd := DetRun.fwd_up false M w (.inr (.inr (.inl (.moveU'ToUFwd r neg))))
    (.inr (.inr (.inl (.moveU'ToURew r neg))))
    (fun k =>
      ({ ts with
          pW := (k : ℤ), tU := movePrefix ts.tU v k, pU := (k : ℤ),
          tU' := clearPrefix (tapeBits W v) k, pU' := (k : ℤ) } : TapeState kTM))
    (fun _ => .inr (.inr (.inl (.moveU'ToUFwd r neg))))
    ({ ts with
        pW := (W : ℤ) - 1, tU := tapeBits W v, pU := (W : ℤ) - 1,
        tU' := fun _ => none, pU' := (W : ℤ) - 1 })
    W st0 rfl (fun _ _ => rfl)
    (fun k hk b => by
      have hread : clearPrefix (tapeBits W v) k (k : ℤ) = some (v.testBit k) := by
        simp only [clearPrefix, lt_self_iff_false, and_false, ↓reduceIte, tapeBits_at hk]
      rw [next_toCfg_of_action M w b _ _ (st0 + k)
        { next := .inr (.inr (.inl (.moveU'ToUFwd r neg))), wU := some (some (v.testBit k)),
          wU' := some none, dW := 1, dU := 1, dU' := 1 }
        (Or.inl rfl) (by
          simp only [M, evalAct, mkWork_tW, mkWork_tU', htW, tapeBits_at hk, hread])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        movePrefix_update, clearPrefix_update, Nat.cast_add, Nat.cast_one, add_assoc])
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + W)
        { next := .inr (.inr (.inl (.moveU'ToURew r neg))), dW := -1, dU := -1, dU' := -1 }
        (Or.inl rfl) (by simp only [M, evalAct, mkWork_tW, htW,
          tapeBits_none (by omega : ¬ (0 ≤ (W : ℤ) ∧ (W : ℤ) < W))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        movePrefix_eq htU, clearPrefix_eq (fun z hz => tapeBits_none hz), sub_eq_add_neg]
      congr 1)
  rw [Nat.cast_zero, hts0] at hfwd
  have hrew := eval_moveU'ToU_rew tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (W := W)
    (st0 := st0 + (W + 1)) (v := v) r neg ts htW hpW hpU hpU'
  rw [Nat.add_assoc] at hrew
  exact hfwd.trans hrew rfl

/-- Copy `u < n` from `tU` to the index tape and read `w[u]`. -/
theorem eval_copyIdx_readIdx_run {kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 u : ℕ} (hu : u < 2 ^ W) (huw : u < w.length)
    (r : Fin (d + 1)) (neg : Bool) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htU : ts.tU = tapeBits W u) (hpU : ts.pU = 0)
    (htIdx : ts.idxT = fun _ => none) (hpIdx : ts.idxP = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetExRun M w (W + 2)
      (ts.toCfg (.inr (.inr (.inl (.copyIdx r neg)))) st0)
      (({ ts with idxT := tapeBits W u, idxP := (W : ℤ), pW := (W : ℤ), pU := (W : ℤ) } :
        TapeState kTM).toCfg (.inr (.inr (.inl (if w[u] == !neg then .acc else .rej))))
        (st0 + (W + 2))) := by
  intro M
  have hts0 : ({ ts with idxT := tapeBits 0 u, idxP := (0 : ℤ), pW := (0 : ℤ), pU := (0 : ℤ) } :
      TapeState kTM) = ts := by
    cases ts
    dsimp only at htIdx hpIdx hpW hpU
    simp [htIdx, hpIdx, hpW, hpU, tapeBits_zero]
  have hfwd := DetRun.fwd_up false M w (.inr (.inr (.inl (.copyIdx r neg))))
    (.inr (.inr (.inl (.readIdx neg))))
    (fun k => { ts with idxT := tapeBits k u, idxP := (k : ℤ), pW := (k : ℤ), pU := (k : ℤ) })
    (fun _ => .inr (.inr (.inl (.copyIdx r neg))))
    ({ ts with idxT := tapeBits W u, idxP := (W : ℤ), pW := (W : ℤ), pU := (W : ℤ) })
    W st0 rfl (fun _ _ => rfl)
    (fun k hk b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + k)
        { next := .inr (.inr (.inl (.copyIdx r neg))), iWrite := some (some (u.testBit k)),
          iDir := 1, dW := 1, dU := 1 } (Or.inl rfl) (by
          dsimp only [M]
          simp only [evalAct, mkWork_tW, mkWork_tU, htW, htU, tapeBits_at hk])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        tapeBits_update_bit, Nat.cast_add, Nat.cast_one, add_assoc])
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + W)
        { next := .inr (.inr (.inl (.readIdx neg))) } (Or.inl rfl) (by
          dsimp only [M]
          simp only [evalAct, mkWork_tW, htW,
            tapeBits_none (by omega : ¬ (0 ≤ (W : ℤ) ∧ (W : ℤ) < W))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_zero, add_zero, Nat.add_assoc])
  rw [Nat.cast_zero, hts0] at hfwd
  have hread : DetExRun M w 1
      (({ ts with idxT := tapeBits W u, idxP := (W : ℤ), pW := (W : ℤ), pU := (W : ℤ) } :
          TapeState kTM).toCfg (.inr (.inr (.inl (.readIdx neg)))) (st0 + (W + 1)))
      (({ ts with idxT := tapeBits W u, idxP := (W : ℤ), pW := (W : ℤ), pU := (W : ℤ) } :
          TapeState kTM).toCfg
        (.inr (.inr (.inl (if w[u] == !neg then .acc else .rej)))) (st0 + (W + 1) + 1)) :=
    DetExRun.single M w rfl fun b => by
      have haddr :
          (({ ts with idxT := tapeBits W u, idxP := (W : ℤ), pW := (W : ℤ), pU := (W : ℤ) } :
              TapeState kTM).toCfg
            (.inr (.inr (.inl (.readIdx neg))) : AC0State Kw Cw d kTM StateTM)
            (st0 + (W + 1))).indexAddr = u :=
        lsbValue_readIndexBits_tapeBits (by
          dsimp only [TapeState.toCfg]
          omega) hu
      rw [next_toCfg_of_action M w b
        ({ ts with idxT := tapeBits W u, idxP := (W : ℤ), pW := (W : ℤ), pU := (W : ℤ) } :
          TapeState kTM)
        (.inr (.inr (.inl (.readIdx neg)))) (st0 + (W + 1))
        { next := .inr (.inr (.inl (if w[u] == !neg then .acc else .rej))) } (Or.inl rfl) (by
          dsimp only [M]
          simp only [evalAct, haddr, List.getElem?_eq_getElem huw])]
      simp only [TapeState.applyAct, updTape, SignType.coe_zero, add_zero]
  rw [Nat.add_assoc] at hread
  exact (show W + 1 + 1 = W + 2 by omega) ▸ hfwd.trans hread rfl


end Cslib.Circuits.Boolean
