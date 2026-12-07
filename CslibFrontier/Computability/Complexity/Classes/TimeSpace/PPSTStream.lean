/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Init
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OneWorkTape

/-!
# Linear streaming primitives for PPST (1983)

Shared quantitative `ComputableInO` building blocks supporting the Paul–Pippenger–Szemerédi–Trotter
(1983) linear-time speedup and transcript verification:

1. **`checkMaxFrameLen` (`checkMaxFrameLen_inO`):** a 6-state, 1-work-tape linear-time machine
   testing in `O(cap + |raw|)` time and `O(cap)` space whether every framed entry of a raw
   `encList`-encoded bitstring has decoded length at most `cap`.
2. **`listLenNat_inO`:** linear-time binary list length on `encList encBits` (via
   `Turing.MultiTapeTM.ComputableInO.listLengthUnary`).

## Main definitions

* `Cslib.Complexity.PPST.checkMaxFrameLenAux`: stateful left-to-right framed-word length scanner.
* `Cslib.Complexity.PPST.checkMaxFrameLen`: tests whether every framed entry of a raw bitstring has
  decoded bit-length at most `cap`.
* `Cslib.Complexity.PPST.maxWordLen`: maximum bit-length among a list of bitstrings.

## Main results

* `Cslib.Complexity.PPST.checkMaxFrameLen_encList_iff`: characterizes `checkMaxFrameLen` on
  `encList`-encoded lists.
* `Cslib.Complexity.PPST.checkMaxFrameLen_inO`: computes `checkMaxFrameLen` in linear time and
  space under `encProd encUnary encBits`.
* `Cslib.Complexity.PPST.listLenNat_inO`: computes `List.length` in binary in linear time and space
  on `encList encBits`.
* `Cslib.Complexity.PPST.length_le_maxWordLen`, `Cslib.Complexity.PPST.maxWordLen_le_of_forall`:
  element and uniform upper-bound characterizations of `maxWordLen`.
-/

public section

namespace Cslib.Complexity.PPST

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.OneWorkTape
open _root_.Turing.MultiTapeTM.Encodings

/-! ### Part 1: Linear-time `checkMaxFrameLen` via a 6-state 1-work-tape TM -/

/-- Pure specification of `checkMaxFrameLen cap raw`: scans framed words in `raw` left-to-right and
returns `true` iff no framed word contains more than `cap` payload bits. -/
@[expose] def checkMaxFrameLenAux (cap : ℕ) : Bool → ℕ → List Bool → Bool
  | _, _, [] => true
  | false, cur, true :: rest =>
    if cur < cap then checkMaxFrameLenAux cap true (cur + 1) rest else false
  | false, _, false :: rest => checkMaxFrameLenAux cap false 0 rest
  | true, cur, _ :: rest => checkMaxFrameLenAux cap false cur rest

/-- Tests whether every framed entry of `raw` has decoded bit-length at most `cap`. -/
@[expose] def checkMaxFrameLen (cap : ℕ) (raw : List Bool) : Bool :=
  checkMaxFrameLenAux cap false 0 raw

private theorem checkMaxFrameLenAux_frame_append (cap : ℕ) (w rest : List Bool) :
    checkMaxFrameLenAux cap false 0 (delimit w ++ rest) =
      (decide (w.length ≤ cap) && checkMaxFrameLenAux cap false 0 rest) := by
  suffices h : ∀ (cur : ℕ) (u : List Bool), cur ≤ cap →
      checkMaxFrameLenAux cap false cur (delimit u ++ rest) =
        (decide (cur + u.length ≤ cap) && checkMaxFrameLenAux cap false 0 rest) by
    simpa only [zero_add] using h 0 w (Nat.zero_le cap)
  intro cur u
  induction u generalizing cur with
  | nil =>
    intro hcur
    simp only [delimit_nil, List.singleton_append, checkMaxFrameLenAux, List.length_nil, add_zero,
      hcur, decide_true, Bool.true_and]
  | cons b u ih =>
    intro hcur
    simp only [delimit_cons, List.cons_append, checkMaxFrameLenAux, List.length_cons]
    by_cases hlt : cur < cap
    · rw [ite_eq_left hlt]
      simpa only [show cur + 1 + u.length = cur + (u.length + 1) by omega] using
        ih (cur + 1) (by omega)
    · rw [ite_eq_right hlt]
      have hnot : ¬ cur + (u.length + 1) ≤ cap := by omega
      simp [hnot]

/-- Characterization of `checkMaxFrameLen` on `encList`: returns `true` iff every element has
encoded bit-length at most `cap`. -/
theorem checkMaxFrameLen_encList_iff {α : Type} (enc : α ↪ List Bool) (cap : ℕ) (l : List α) :
    checkMaxFrameLen cap (encList enc l) = true ↔ ∀ a ∈ l, (enc a).length ≤ cap := by
  induction l with
  | nil => simp [checkMaxFrameLen, checkMaxFrameLenAux]
  | cons a l ih =>
    rw [checkMaxFrameLen, encList_cons, checkMaxFrameLenAux_frame_append, Bool.and_eq_true,
      decide_eq_true_eq]
    change (enc a).length ≤ cap ∧ checkMaxFrameLen cap (encList enc l) = true ↔ _
    rw [ih]
    simp

/-- States of the 1-work-tape linear-time frame-length checker. -/
private inductive CheckFrameState
  | capEven | capOdd | rewindCap | scanEven | scanOdd | rewindFrame
  deriving DecidableEq

private instance : Finite CheckFrameState :=
  Finite.of_injective
    (fun s : CheckFrameState => match s with
      | .capEven => (0 : Fin 6)
      | .capOdd => 1
      | .rewindCap => 2
      | .scanEven => 3
      | .scanOdd => 4
      | .rewindFrame => 5)
    (fun a b h => by cases a <;> cases b <;> first | rfl | (simp at h))

private def checkFrameAction : CheckFrameState → Option Bool → Option Bool →
    Action 1 Bool CheckFrameState
  | .capEven, some true, _ => ⟨1, fun _ => (some (some true), 1), none, some .capOdd⟩
  | .capEven, _, _ => ⟨1, fun _ => (none, -1), none, some .rewindCap⟩
  | .capOdd, _, _ => ⟨1, fun _ => (none, 0), none, some .capEven⟩
  | .rewindCap, _, some _ => ⟨0, fun _ => (none, -1), none, some .rewindCap⟩
  | .rewindCap, _, none => ⟨0, fun _ => (none, 1), none, some .scanEven⟩
  | .scanEven, none, _ => ⟨0, fun _ => (none, 0), some true, none⟩
  | .scanEven, some true, some _ => ⟨1, fun _ => (none, 1), none, some .scanOdd⟩
  | .scanEven, some true, none => ⟨0, fun _ => (none, 0), some false, none⟩
  | .scanEven, some false, _ => ⟨1, fun _ => (none, -1), none, some .rewindFrame⟩
  | .scanOdd, none, _ => ⟨0, fun _ => (none, 0), some true, none⟩
  | .scanOdd, some _, _ => ⟨1, fun _ => (none, 0), none, some .scanEven⟩
  | .rewindFrame, _, some _ => ⟨0, fun _ => (none, -1), none, some .rewindFrame⟩
  | .rewindFrame, _, none => ⟨0, fun _ => (none, 1), none, some .scanEven⟩

private def checkFrameTM : MultiTapeTM 1 Bool CheckFrameState :=
  MultiTapeTM.ofTr .capEven fun s i ws => checkFrameAction s i (ws 0)

private lemma checkFrameTM_tr (s : CheckFrameState) (i y : Option Bool) :
    checkFrameTM.tr s i (fun _ => y) = checkFrameAction s i y := by
  rw [checkFrameTM, MultiTapeTM.tr_ofTr]

/-- The work-tape marking cells `0, …, cap - 1` with `some true` and all other cells with `none`. -/
private def capTape (cap : ℕ) : ℤ → Option Bool :=
  fun z => if 0 ≤ z ∧ z < cap then some true else none

private lemma seg_copyCap (cap : ℕ) (raw : List Bool) :
    let w := delimit (encUnary cap) ++ raw
    ∀ m ≤ cap,
      Seg checkFrameTM (cells cap)
        (cfgAt w (some .capEven) (1 + 2 * m) (capTape m) (m : ℤ) [])
        (cfgAt w (some .capEven) (1 + 2 * cap) (capTape cap) (cap : ℤ) [])
        (2 * (cap - m)) := by
  intro w m hm
  induction d : cap - m generalizing m with
  | zero =>
    have hmeq : m = cap := by omega
    subst hmeq
    exact Seg.refl (cfgAt_mem_cells (by omega) (by omega))
  | succ d ih =>
    have hm_lt : m < cap := by omega
    have hw_len : w.length = 2 * cap + 1 + raw.length := by
      simp only [w, List.length_append, length_delimit, encUnary_apply, List.length_replicate]
    have hin1 : inputAt w (min (1 + 2 * m) (w.length + 1)) = some true := by
      rw [Nat.min_eq_left (by omega)]
      simp only [w, inputAt, show 1 + 2 * m ≠ 0 by omega, ↓reduceIte,
        show 1 + 2 * m - 1 = 2 * m by omega]
      exact (getElem?_delimit_append (encUnary cap) raw (i := m)
        (by simp [encUnary_apply, hm_lt])).1
    have hin2 : inputAt w (min (1 + 2 * m + 1) (w.length + 1)) = some true := by
      rw [Nat.min_eq_left (by omega)]
      simp only [w, inputAt, show 1 + 2 * m + 1 ≠ 0 by omega, ↓reduceIte,
        show 1 + 2 * m + 1 - 1 = 2 * m + 1 by omega]
      have h2 := (getElem?_delimit_append (encUnary cap) raw (i := m)
        (by simp [encUnary_apply, hm_lt])).2
      simpa [encUnary_apply] using h2
    have hupd : Function.update (capTape m) (m : ℤ) (some true) = capTape (m + 1) := by
      funext z
      simp only [Function.update_apply, capTape]
      split_ifs <;> first | rfl | omega
    have hstep1 : checkFrameTM.step
        (cfgAt w (some .capEven) (1 + 2 * m) (capTape m) (m : ℤ) []) =
        cfgAt w (some .capOdd) (1 + 2 * m + 1) (capTape (m + 1)) ((m + 1 : ℕ) : ℤ) [] := by
      rw [step_cfgAt (f := checkFrameAction) checkFrameTM_tr, hin1]
      simp only [checkFrameAction, List.append_nil, Option.toList_none, SignType.coe_one]
      rw [hupd, Nat.min_eq_left (by omega), moveInputPosNat_one (by omega)]
      exact cfgAt_congr rfl (by push_cast; rfl)
    have hstep2 : checkFrameTM.step
        (cfgAt w (some .capOdd) (1 + 2 * m + 1) (capTape (m + 1)) ((m + 1 : ℕ) : ℤ) []) =
        cfgAt w (some .capEven) (1 + 2 * (m + 1)) (capTape (m + 1)) ((m + 1 : ℕ) : ℤ) [] := by
      rw [step_cfgAt (f := checkFrameAction) checkFrameTM_tr, hin2]
      simp only [checkFrameAction, List.append_nil, Option.toList_none, SignType.coe_zero, add_zero]
      rw [Nat.min_eq_left (by omega), moveInputPosNat_one (by omega)]
      exact cfgAt_congr (by omega) rfl
    have h1 := Seg.single (S := cells cap) (cfgAt_mem_cells (by omega) (by omega)) hstep1
      (cfgAt_mem_cells (by omega) (by omega))
    have h2 := Seg.single (S := cells cap) (cfgAt_mem_cells (by omega) (by omega)) hstep2
      (cfgAt_mem_cells (by omega) (by omega))
    exact ((h1.trans h2).trans (ih (m + 1) (by omega) (by omega))).mono (by omega)

private lemma seg_rewind (cap : ℕ) (raw : List Bool) (st : CheckFrameState)
    (hst : st = .rewindCap ∨ st = .rewindFrame) (p : ℕ) :
    let w := delimit (encUnary cap) ++ raw
    ∀ k ≤ cap,
      Seg checkFrameTM (cells cap)
        (cfgAt w (some st) p (capTape cap) ((k : ℤ) - 1) [])
        (cfgAt w (some .scanEven) p (capTape cap) 0 [])
        (k + 1) := by
  intro w k hk
  induction k with
  | zero =>
    have hcell : capTape cap ((0 : ℤ) - 1) = none := by simp [capTape]
    have hstep : checkFrameTM.step (cfgAt w (some st) p (capTape cap) ((0 : ℤ) - 1) []) =
        cfgAt w (some .scanEven) p (capTape cap) 0 [] := by
      rw [step_cfgAt (f := checkFrameAction) checkFrameTM_tr, hcell]
      rcases hst with rfl | rfl <;>
        · simp only [checkFrameAction, List.append_nil, Option.toList_none, SignType.coe_one]
          rw [moveInputPosNat_zero (Nat.min_le_right _ _)]
          exact cfgAt_congr (Nat.min_eq_left (Nat.min_le_right _ _)) (by omega)
    exact Seg.single (cfgAt_mem_cells (by omega) (by omega)) hstep
      (cfgAt_mem_cells (by omega) (by omega))
  | succ k ih =>
    have hcell : capTape cap (((k + 1 : ℕ) : ℤ) - 1) = some true := by
      simp only [capTape]; rw [ite_eq_left (by omega)]
    have hstep : checkFrameTM.step (cfgAt w (some st) p (capTape cap) (((k + 1 : ℕ) : ℤ) - 1) []) =
        cfgAt w (some st) p (capTape cap) ((k : ℤ) - 1) [] := by
      rw [step_cfgAt (f := checkFrameAction) checkFrameTM_tr, hcell]
      rcases hst with rfl | rfl <;>
        · simp only [checkFrameAction, List.append_nil, Option.toList_none, SignType.coe_neg_one]
          rw [moveInputPosNat_zero (Nat.min_le_right _ _)]
          exact cfgAt_congr (Nat.min_eq_left (Nat.min_le_right _ _)) (by push_cast; omega)
    exact ((Seg.single (S := cells cap) (cfgAt_mem_cells (by omega) (by omega)) hstep
      (cfgAt_mem_cells (by omega) (by omega))).trans (ih (by omega))).mono (by omega)

private lemma seg_step {cap : ℕ} {w : List Bool} {s₁ s₂ : Option CheckFrameState} {p₁ p₂ : ℕ}
    {t₁ t₂ : ℤ → Option Bool} {h₁ h₂ : ℤ} {o₁ o₂ : List Bool}
    (hstep : checkFrameTM.step (cfgAt w s₁ p₁ t₁ h₁ o₁) = cfgAt w s₂ p₂ t₂ h₂ o₂)
    (hh₁ : -1 ≤ h₁ ∧ h₁ ≤ cap) (hh₂ : -1 ≤ h₂ ∧ h₂ ≤ cap) :
    Seg checkFrameTM (cells cap) (cfgAt w s₁ p₁ t₁ h₁ o₁) (cfgAt w s₂ p₂ t₂ h₂ o₂) 1 :=
  Seg.single (cfgAt_mem_cells hh₁.1 hh₁.2) hstep (cfgAt_mem_cells hh₂.1 hh₂.2)

private lemma seg_scan (cap : ℕ) (raw : List Bool) :
    let w := delimit (encUnary cap) ++ raw
    ∀ (rest : List Bool) (inBit : Bool) (cur : ℕ),
      cur ≤ cap →
      raw.drop (raw.length - rest.length) = rest →
      rest.length ≤ raw.length →
      ∃ (p' : ℕ) (h' : ℤ), -1 ≤ h' ∧ h' ≤ cap ∧
        Seg checkFrameTM (cells cap)
          (cfgAt w (some (if inBit then .scanOdd else .scanEven))
            (2 * cap + 2 + (raw.length - rest.length)) (capTape cap) (cur : ℤ) [])
          (cfgAt w none p' (capTape cap) h'
            [checkMaxFrameLenAux cap inBit cur rest])
          (2 * rest.length + cur + 2) := by
  intro w rest
  have hw_len : w.length = 2 * cap + 1 + raw.length := by
    simp only [w, List.length_append, length_delimit, encUnary_apply, List.length_replicate]
  induction rest with
  | nil =>
    intro inBit cur hcur _ _
    have hin : inputAt w (min (2 * cap + 2 + (raw.length - 0)) (w.length + 1)) = none := by
      rw [Nat.sub_zero, Nat.min_eq_left (by omega)]
      simp only [inputAt, show 2 * cap + 2 + raw.length ≠ 0 by omega, ↓reduceIte,
        show 2 * cap + 2 + raw.length - 1 = w.length by omega, List.getElem?_eq_none le_rfl]
    refine ⟨2 * cap + 2 + raw.length, cur, by omega, by omega,
      (seg_step ?_ (by omega) (by omega)).mono (by omega)⟩
    simp only [List.length_nil, checkMaxFrameLenAux]
    rw [step_cfgAt (f := checkFrameAction) checkFrameTM_tr, hin]
    cases inBit <;>
      · simp only [Bool.false_eq_true, ↓reduceIte, checkFrameAction, List.nil_append,
          Option.toList_some, SignType.coe_zero, add_zero]
        rw [moveInputPosNat_zero (Nat.min_le_right _ _)]
        exact cfgAt_congr (by omega) rfl
  | cons b rest ih =>
    intro inBit cur hcur hdrop hlen
    simp only [List.length_cons] at hdrop hlen ⊢
    set pos := 2 * cap + 2 + (raw.length - (rest.length + 1))
    have hpos_lt : pos ≤ w.length := by omega
    have hpos_next : pos + 1 = 2 * cap + 2 + (raw.length - rest.length) := by omega
    have hin : inputAt w (min pos (w.length + 1)) = some b := by
      rw [Nat.min_eq_left (by omega)]
      simp only [w, inputAt, show pos ≠ 0 by omega, ↓reduceIte]
      have hidx : pos - 1 = (delimit (encUnary cap)).length + (raw.length - (rest.length + 1)) := by
        simp only [length_delimit, encUnary_apply, List.length_replicate]; omega
      rw [hidx, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      have hget : raw[raw.length - (rest.length + 1)]? =
          (raw.drop (raw.length - (rest.length + 1)))[0]? := by simp [List.getElem?_drop]
      rw [hget, hdrop]; rfl
    have hdrop_next : raw.drop (raw.length - rest.length) = rest := by
      rw [show raw.length - rest.length = raw.length - (rest.length + 1) + 1 by omega,
        ← List.tail_drop, hdrop]; rfl
    cases inBit
    · cases b
      · have hstep : checkFrameTM.step (cfgAt w (some .scanEven) pos (capTape cap) (cur : ℤ) []) =
            cfgAt w (some .rewindFrame) (pos + 1) (capTape cap) ((cur : ℤ) - 1) [] := by
          rw [step_cfgAt (f := checkFrameAction) checkFrameTM_tr, hin]
          simp only [checkFrameAction, List.append_nil, Option.toList_none, SignType.coe_neg_one]
          rw [Nat.min_eq_left (by omega), moveInputPosNat_one hpos_lt]
          exact cfgAt_congr rfl (by omega)
        have hrew := seg_rewind cap raw .rewindFrame (Or.inr rfl) (pos + 1) cur hcur
        obtain ⟨p', h', h1, h2, hrest⟩ := ih false 0 (Nat.zero_le cap) hdrop_next (by omega)
        rw [← hpos_next] at hrest
        exact ⟨p', h', h1, h2, by
          simpa only [Bool.false_eq_true, ↓reduceIte, checkMaxFrameLenAux] using
            ((seg_step hstep (by omega) (by omega)).trans (hrew.trans hrest)).mono (by omega)⟩
      · by_cases hlt : cur < cap
        · have hcell : capTape cap (cur : ℤ) = some true := by
            simp only [capTape]; rw [ite_eq_left (by omega)]
          have hstep : checkFrameTM.step (cfgAt w (some .scanEven) pos (capTape cap) (cur : ℤ) []) =
              cfgAt w (some .scanOdd) (pos + 1) (capTape cap) ((cur + 1 : ℕ) : ℤ) [] := by
            rw [step_cfgAt (f := checkFrameAction) checkFrameTM_tr, hin, hcell]
            simp only [checkFrameAction, List.append_nil, Option.toList_none, SignType.coe_one]
            rw [Nat.min_eq_left (by omega), moveInputPosNat_one hpos_lt]
            exact cfgAt_congr rfl (by push_cast; omega)
          obtain ⟨p', h', h1, h2, hrest⟩ := ih true (cur + 1) (by omega) hdrop_next (by omega)
          rw [← hpos_next] at hrest
          exact ⟨p', h', h1, h2, by
            simpa only [Bool.false_eq_true, ↓reduceIte, checkMaxFrameLenAux, hlt] using
              ((seg_step hstep (by omega) (by omega)).trans hrest).mono (by omega)⟩
        · have hcell : capTape cap (cur : ℤ) = none := by
            simp only [capTape]; rw [ite_eq_right (by omega)]
          refine ⟨pos, cur, by omega, by omega, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte, checkMaxFrameLenAux, hlt]
          refine (seg_step (cap := cap) ?_ (by omega) (by omega)).mono (by omega)
          rw [step_cfgAt (f := checkFrameAction) checkFrameTM_tr, hin, hcell]
          simp only [checkFrameAction, List.nil_append, Option.toList_some, SignType.coe_zero,
            add_zero]
          rw [moveInputPosNat_zero (Nat.min_le_right _ _)]
          exact cfgAt_congr (Nat.min_eq_left (Nat.min_le_right _ _)) rfl
    · have hstep : checkFrameTM.step (cfgAt w (some .scanOdd) pos (capTape cap) (cur : ℤ) []) =
          cfgAt w (some .scanEven) (pos + 1) (capTape cap) (cur : ℤ) [] := by
        rw [step_cfgAt (f := checkFrameAction) checkFrameTM_tr, hin]
        simp only [checkFrameAction, List.append_nil, Option.toList_none, SignType.coe_zero,
          add_zero]
        rw [Nat.min_eq_left (by omega), moveInputPosNat_one hpos_lt]
      obtain ⟨p', h', h1, h2, hrest⟩ := ih false cur hcur hdrop_next (by omega)
      rw [← hpos_next] at hrest
      exact ⟨p', h', h1, h2, by
        simpa only [Bool.false_eq_true, ↓reduceIte, checkMaxFrameLenAux] using
          ((seg_step hstep (by omega) (by omega)).trans hrest).mono (by omega)⟩

/-- **`checkMaxFrameLen` in strictly linear time `O(cap + |raw|)` and space `O(cap)`.** -/
theorem checkMaxFrameLen_inO :
    ComputableInO (fun p : ℕ × List Bool => checkMaxFrameLen p.1 p.2)
      (encProd encUnary encBits) encBool
      (fun p => (encProd encUnary encBits p).length)
      (fun p => (encProd encUnary encBits p).length) := by
  have hcomp : ComputableInTimeAndSpace (fun p : ℕ × List Bool => checkMaxFrameLen p.1 p.2)
      (encProd encUnary encBits) encBool
      (fun p => 4 * p.1 + 2 * p.2.length + 6) (fun p => p.1 + 2) := by
    refine ⟨1, CheckFrameState, inferInstance, checkFrameTM, fun ⟨cap, raw⟩ => ?_⟩
    set w := delimit (encUnary cap) ++ raw
    have hw_len : w.length = 2 * cap + 1 + raw.length := by
      simp only [w, List.length_append, length_delimit, encUnary_apply, List.length_replicate]
    have hinit : checkFrameTM.initCfg w = cfgAt w (some .capEven) 1 (capTape 0) 0 [] := by
      refine Cfg.ext rfl (Fin.ext (by simp [Cfg.init, cfgAt]))
        (funext fun i => funext fun z => by simp [Cfg.init, cfgAt, capTape])
        (funext fun i => by simp [Cfg.init, cfgAt]) rfl
    have hcopy := seg_copyCap cap raw 0 (Nat.zero_le cap)
    have hclose_in : inputAt w (min (1 + 2 * cap) (w.length + 1)) = some false := by
      rw [Nat.min_eq_left (by omega)]
      simp only [w, inputAt, show 1 + 2 * cap ≠ 0 by omega, ↓reduceIte,
        show 1 + 2 * cap - 1 = 2 * cap by omega]
      simpa only [encUnary_apply, List.length_replicate] using
        getElem?_delimit_append_length (encUnary cap) raw
    have hclose : checkFrameTM.step
        (cfgAt w (some .capEven) (1 + 2 * cap) (capTape cap) (cap : ℤ) []) =
        cfgAt w (some .rewindCap) (2 * cap + 2) (capTape cap) ((cap : ℤ) - 1) [] := by
      rw [step_cfgAt (f := checkFrameAction) checkFrameTM_tr, hclose_in]
      simp only [checkFrameAction, List.append_nil, Option.toList_none, SignType.coe_neg_one]
      rw [Nat.min_eq_left (by omega), moveInputPosNat_one (by omega)]
      exact cfgAt_congr (by omega) (by omega)
    have hrew := seg_rewind cap raw .rewindCap (Or.inl rfl) (2 * cap + 2) cap le_rfl
    obtain ⟨p', h', -, -, hscan⟩ := seg_scan cap raw raw false 0 (Nat.zero_le cap)
      (by simp) le_rfl
    simp only [Nat.sub_self, add_zero, Bool.false_eq_true, ↓reduceIte] at hscan
    have htotal : Seg checkFrameTM (cells cap) (checkFrameTM.initCfg w)
        (cfgAt w none p' (capTape cap) h' [checkMaxFrameLen cap raw])
        (4 * cap + 2 * raw.length + 6) := by
      rw [hinit]
      have h1 : Seg checkFrameTM (cells cap)
          (cfgAt w (some .capEven) 1 (capTape 0) 0 [])
          (cfgAt w (some .capEven) (1 + 2 * cap) (capTape cap) (cap : ℤ) []) (2 * cap) := by
        simpa only [Nat.mul_zero, add_zero, Nat.sub_zero, Nat.cast_zero] using hcopy
      have h2 := Seg.single (S := cells cap) (cfgAt_mem_cells (by omega) (by omega)) hclose
        (cfgAt_mem_cells (by omega) (by omega))
      exact ((h1.trans h2).trans (hrew.trans hscan)).mono (by omega)
    obtain ⟨m, hm, hrun, hcells⟩ := htotal
    have hhalt : (checkFrameTM.runFrom (checkFrameTM.initCfg w) m).Halted := by
      rw [hrun]; rfl
    change checkFrameTM.ComputesInTimeAndSpace w [checkMaxFrameLen cap raw]
      (4 * cap + 2 * raw.length + 6) (cap + 2)
    refine ⟨⟨m, hhalt, by rw [hrun]; rfl⟩, runsInTime_of_halted ?_,
      runsInSpace_of_halted hhalt ?_⟩
    · rw [runFrom_eq_of_halt _ _ hm hhalt]; exact hhalt
    · simp only [MultiTapeNTM.RunPath.space, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      refine (spaceUsedByTape_le_card _ hcells).trans_eq ?_
      simp only [cells, Int.card_Icc]
      omega
  refine ComputableInO.of_bounds hcomp 8 (fun p => ?_) (fun p => ?_) (fun p => ?_)
  · simp only [length_encProd, encUnary_apply, List.length_replicate, encBits_apply]; omega
  · simp only [length_encProd, encUnary_apply, List.length_replicate, encBits_apply]; omega
  · simp only [encBool_apply, List.length_singleton]; omega

/-! ### Part 2: Linear-time binary list length on `encList encBits` -/

/-- Linear-time length of a `List (List Bool)` in binary. -/
theorem listLenNat_inO :
    ComputableInO (List.length (α := List Bool)) (encList encBits) encNat
      (fun xs => (encList encBits xs).length) (fun xs => (encList encBits xs).length) :=
  (ComputableInO.unaryToNat.comp (ComputableInO.listLengthUnary encBits)).mono 2
    (fun xs => by have := length_le_length_encList encBits xs; omega)
    (fun xs => by have := length_le_length_encList encBits xs; omega)

/-! ### Part 3: Maximum word length in a list of bitstrings -/

/-- Maximum bit-length among the words in `xs` (returning `0` on the empty list). -/
@[expose] def maxWordLen (xs : List (List Bool)) : ℕ :=
  xs.foldl (fun m w => max m w.length) 0

/-- Every element of `xs` has length at most `maxWordLen xs`. -/
theorem length_le_maxWordLen {xs : List (List Bool)} {w : List Bool} (hw : w ∈ xs) :
    w.length ≤ maxWordLen xs := by
  suffices h : ∀ (acc : ℕ) (ys : List (List Bool)),
      (w ∈ ys → w.length ≤ ys.foldl (fun m u => max m u.length) acc) ∧
      acc ≤ ys.foldl (fun m u => max m u.length) acc from (h 0 xs).1 hw
  intro acc ys
  induction ys generalizing acc with
  | nil => exact ⟨fun h => by simp at h, le_rfl⟩
  | cons u ys ih =>
    simp only [List.foldl_cons, List.mem_cons]
    refine ⟨fun h => ?_, (le_max_left acc u.length).trans (ih (max acc u.length)).2⟩
    rcases h with rfl | hmem
    · exact (le_max_right acc w.length).trans (ih (max acc w.length)).2
    · exact (ih (max acc u.length)).1 hmem

/-- If every element of `xs` has length at most `B`, then `maxWordLen xs ≤ B`. -/
theorem maxWordLen_le_of_forall {xs : List (List Bool)} {B : ℕ}
    (h : ∀ w ∈ xs, w.length ≤ B) : maxWordLen xs ≤ B := by
  suffices hgen : ∀ (acc : ℕ), acc ≤ B →
      xs.foldl (fun m u => max m u.length) acc ≤ B from hgen 0 (Nat.zero_le B)
  induction xs with
  | nil => intro acc hacc; exact hacc
  | cons u xs ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    exact ih (fun w hw => h w (List.mem_cons_of_mem u hw)) (max acc u.length)
      (max_le hacc (h u (List.mem_cons_self ..)))

end Cslib.Complexity.PPST
