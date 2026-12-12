/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Windowed
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.List.ZipSum
import Mathlib.Tactic.Linarith

/-!
# The size of windowed configurations

Encodings of windowed configurations and of the problems, solutions and saved data of the
divide-and-conquer form of the windowed simulation, and bounds on their sizes.

A windowed configuration satisfies `Turing.MultiTapeTM.Universal.Windowed.WInv D B h L` when its
state is at most `D`, it has at most `D + 1` windows, the heads of its windows are within `h` of
`0`, every window holds at most `L` cells and every cell is at most `B`. Its encoded length is then
at most `winBound D B h L`. The windowed simulation of `n` steps with a description of length at
most `B` preserves the bounds on the state and the cells, moves the heads by at most one, adds at
most `2 * n` cells to every window, and emits at most `n` symbols, each at most the length of the
description.

## Main definitions

* `Turing.MultiTapeTM.Universal.Windowed.eWin`: the encoding of windowed configurations.
* `Turing.MultiTapeTM.Universal.Windowed.cells`: the number of cells of a window.
* `Turing.MultiTapeTM.Universal.Windowed.WInv`: bounds on a windowed configuration.
* `Turing.MultiTapeTM.Universal.Windowed.winBound`: the resulting bound on its encoded length.

## Main results

* `Turing.MultiTapeTM.Universal.Windowed.length_eWin_le`: the size of a windowed configuration.
* `Turing.MultiTapeTM.Universal.Windowed.WInv.sim`: the bounds after the windowed simulation.
* `Turing.MultiTapeTM.Universal.Windowed.WInv.restore_sim`: the bounds after simulating on cut
  windows and pasting them back.
-/

public section

namespace Turing.MultiTapeTM.Universal.Windowed

/-! ### Encodings -/

/-- Framing encoding of windowed configurations: the state and the windows. -/
enc_structure eWin : Win where
  state : eSym, tapes : (encList eTape)

/-- Problems of the divide-and-conquer simulation: the description, the number of steps in unary
and the windows. -/
structure Prob where
  /-- Encoded machine description. -/
  desc : Desc
  /-- Number of simulation steps (encoded in unary). -/
  steps : ℕ
  /-- Current windowed tape configuration. -/
  win : Win

/-- Right-nested encoding of `desc`, unary `steps`, and `win`. -/
enc_structure eProb : Prob where
  desc : eDesc, steps : encUnary, win : eWin

/-- Framing encoding of solutions: the windows and the unary-encoded emitted symbols. -/
enc_structure eSol : Sol where
  win : eWin, out : (encList encUnary)

/-- Saved data: the number of steps of the second half, the windows after the first half and the
symbols it emitted. -/
structure Saved where
  /-- Number of steps remaining for the second half (encoded in unary). -/
  steps : ℕ
  /-- Windows after pasting the first half back. -/
  win : Win
  /-- Output symbols emitted during the first half. -/
  out : List ℕ

/-- Right-nested encoding of unary `steps`, `win`, and unary-encoded `out`. -/
enc_structure eSaved : Saved where
  steps : encUnary, win : eWin, out : (encList encUnary)

/-! ### Bounds -/

/-- The number of cells of a window. -/
@[expose] def cells (t : Tape) : ℕ := t.left.length + t.right.length

/-- Bounds on a windowed configuration: the state is at most `D`, there are at most `D + 1`
windows, their heads are within `h` of `0`, they hold at most `L` cells each, and every cell is at
most `B`. -/
structure WInv (D B h L : ℕ) (w : Win) : Prop where
  state : w.state.getD 0 ≤ D
  tapes : w.tapes.length ≤ D + 1
  head : ∀ t ∈ w.tapes, t.head.natAbs ≤ h
  cells : ∀ t ∈ w.tapes, cells t ≤ L
  val : ∀ t ∈ w.tapes, ∀ o ∈ t.left ++ t.right, o.getD 0 ≤ B

/-- The bound on the encoded length of a windowed configuration satisfying `WInv D B h L`. -/
@[expose] def winBound (D B h L : ℕ) : ℕ :=
  2 * D + 3 + (D + 1) * (4 * h + 4 * L * (2 * B + 3) + 9)

/-- **The size of a windowed configuration.** -/
theorem length_eWin_le {D B h L : ℕ} {w : Win} (hw : WInv D B h L w) :
    (eWin w).length ≤ winBound D B h L := by
  obtain ⟨q, ts⟩ := w
  have h₂ := length_encList_le eTape ts (b := 2 * h + 4 + 2 * L * (2 * B + 3)) fun t ht => by
    have hc := Nat.mul_le_mul_right (2 * B + 3) (hw.cells t ht)
    simp only [cells, eTape_apply, length_encProd] at hc ⊢
    nlinarith [length_encIntUnary_le t.head, hw.head t ht,
      length_cells_le fun o ho => hw.val t ht o (List.mem_append_left t.right ho),
      length_cells_le fun o ho => hw.val t ht o (List.mem_append_right t.left ho)]
  simp only [eWin_apply, eWinFields, length_encProd, winBound]
  nlinarith [length_eSym_le hw.state,
    Nat.mul_le_mul_right (2 * (2 * h + 4 + 2 * L * (2 * B + 3)) + 1) hw.tapes]

/-- Weakening the bounds. -/
theorem WInv.mono {D B h L h' L' : ℕ} {w : Win} (hw : WInv D B h L w) (hh : h ≤ h')
    (hL : L ≤ L') : WInv D B h' L' w :=
  ⟨hw.state, hw.tapes, fun t ht => (hw.head t ht).trans hh, fun t ht => (hw.cells t ht).trans hL,
    hw.val⟩

/-- Weakening the cell-value bound. -/
theorem WInv.mono_val {D B B' h L : ℕ} {w : Win} (hw : WInv D B h L w) (hB : B ≤ B') :
    WInv D B' h L w :=
  ⟨hw.state, hw.tapes, hw.head, hw.cells, fun t ht o ho => (hw.val t ht o ho).trans hB⟩

/-- Cutting windows of radius `r`: the heads are at `0` and every window holds at most `2 * r + 1`
cells, and at most as many as before. -/
theorem WInv.extract {D B h L : ℕ} {w : Win} (hw : WInv D B h L w) (r : ℕ) :
    WInv D B 0 (min L (2 * r + 1)) (Windowed.extract r w) := by
  refine ⟨hw.state, by simpa [Windowed.extract] using hw.tapes, ?_, ?_, ?_⟩ <;>
    simp only [Windowed.extract, List.mem_map] <;> rintro _ ⟨t, ht, rfl⟩
  · simp [cut]
  · have := hw.cells t ht
    simp only [Windowed.cells, cut, List.length_take] at this ⊢; omega
  · intro o ho
    simp only [cut, List.mem_append] at ho
    exact hw.val t ht o (List.mem_append.mpr (ho.imp List.mem_of_mem_take List.mem_of_mem_take))

/-- The windows of the initial configuration. -/
theorem winv_initWin (d : Desc) (x : List ℕ) :
    WInv (descLen d) (descLen d + listMax id x + 1) 0 (x.length + 1) (initWin d x) := by
  refine ⟨by simpa [initWin] using Universal.q₀_le d, by simpa [initWin] using Universal.tapes_le d,
    ?_, ?_, ?_⟩ <;>
    simp only [initWin, List.mem_cons, List.mem_replicate]
  · rintro t (rfl | ⟨-, rfl⟩) <;> simp
  · rintro t (rfl | ⟨-, rfl⟩) <;> simp [cells, Nat.add_comm]
  · rintro t (rfl | ⟨-, rfl⟩) o ho
    · simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_map] at ho
      rcases ho with rfl | ⟨a, ha, rfl⟩
      · simp
      · simpa using (le_listMax (f := id) ha).trans (by omega)
    · simp at ho

/-! ### One step -/

/-- The cells of a window are at most `B`. -/
private abbrev ValLe (B : ℕ) (t : Tape) : Prop := ∀ o ∈ t.left ++ t.right, o.getD 0 ≤ B

private lemma valLe_move {B : ℕ} {t : Tape} (h : ValLe B t) (m : SignType) :
    ValLe B (t.move m) := by
  have hl : ∀ o ∈ t.left, o.getD 0 ≤ B := fun o ho => h o (List.mem_append_left _ ho)
  have hr : ∀ o ∈ t.right, o.getD 0 ≤ B := fun o ho => h o (List.mem_append_right _ ho)
  have hd {l : List (Option ℕ)} (hl : ∀ o ∈ l, o.getD 0 ≤ B) : (l.headD none).getD 0 ≤ B := by
    cases l with
    | nil => simp
    | cons o _ => exact hl o (List.mem_cons_self ..)
  intro o ho
  rcases m with _ | _ | _ <;>
    simp only [Tape.move, Tape.read, List.mem_append, List.mem_cons] at ho
  · exact h o (List.mem_append.mpr ho)
  · exact ho.elim (fun hm => hl o (List.mem_of_mem_tail hm)) (·.elim (· ▸ hd hl) (hr o))
  · exact ho.elim (·.elim (· ▸ hd hr) (hl o)) (fun hm => hr o (List.mem_of_mem_tail hm))

private lemma valLe_apply {B : ℕ} {t : Tape} (h : ValLe B t) {a : TapeAct}
    (ha : (a.1.getD none).getD 0 ≤ B) : ValLe B (t.apply a) := by
  obtain ⟨_ | o, m⟩ := a
  · exact valLe_move h m
  · refine valLe_move (fun o' ho' => ?_) m
    simp only [Option.elim, Tape.write, List.mem_append, List.mem_cons] at ho'
    exact ho'.elim (fun hm => h o' (List.mem_append_left _ hm))
      (·.elim (· ▸ ha) fun hm => h o' (List.mem_append_right _ (List.mem_of_mem_tail hm)))

private lemma head_move (t : Tape) (m : SignType) : (t.move m).head.natAbs ≤ t.head.natAbs + 1 := by
  rcases m with _ | _ | _ <;> simp only [Tape.move] <;> omega

private lemma cells_move (t : Tape) (m : SignType) : cells (t.move m) ≤ cells t + 1 := by
  rcases m with _ | _ | _ <;> simp only [Tape.move, cells, List.length_cons, List.length_tail] <;>
    omega

private lemma head_apply (t : Tape) (a : TapeAct) :
    (t.apply a).head.natAbs ≤ t.head.natAbs + 1 := by
  obtain ⟨_ | o, m⟩ := a <;> exact head_move _ m

private lemma cells_apply (t : Tape) (a : TapeAct) : cells (t.apply a) ≤ cells t + 2 := by
  obtain ⟨_ | o, m⟩ := a
  · simpa only [Tape.apply, Option.elim] using (cells_move t m).trans (by omega)
  · have h1 := cells_move (t.write o) m
    simp only [Tape.apply, Option.elim, cells, Tape.write, List.length_cons,
      List.length_tail] at h1 ⊢
    omega

/-- How a window may change in `n` steps: the head moves by at most one and at most `2 * n` cells
are added. -/
private abbrev Grow (n : ℕ) (t t' : Tape) : Prop :=
  t'.head.natAbs ≤ t.head.natAbs + 1 ∧ cells t' ≤ cells t + 2 * n

private lemma forall₂_grow_refl (n : ℕ) (ts : List Tape) : List.Forall₂ (Grow n) ts ts :=
  List.forall₂_same.mpr fun _ _ => ⟨by omega, by omega⟩

private lemma grow_moveIn (t : Tape) (p p' : ℕ) : Grow 1 t (moveIn t p p') := by
  unfold moveIn
  split_ifs
  · exact ⟨head_move t _, by have := cells_move t .pos; omega⟩
  · exact ⟨head_move t _, by have := cells_move t .neg; omega⟩
  · exact ⟨by omega, by omega⟩

private lemma valLe_moveIn {B : ℕ} {t : Tape} (h : ValLe B t) (p p' : ℕ) :
    ValLe B (moveIn t p p') := by
  unfold moveIn
  split_ifs <;> first | exact valLe_move h _ | exact h

/-- Applying actions moves every head by at most one and adds at most two cells. -/
private lemma forall₂_applyTapes (ts : List Tape) (as : List TapeAct) :
    List.Forall₂ (Grow 1) ts (applyTapes ts as) := by
  induction ts generalizing as with
  | nil => cases as <;> exact .nil
  | cons t ts ih =>
    cases as with
    | nil => exact forall₂_grow_refl 1 _
    | cons a as => exact .cons ⟨head_apply t a, by have := cells_apply t a; omega⟩ (ih as)

private lemma valLe_applyTapes {B : ℕ} {ts : List Tape} (hts : ∀ t ∈ ts, ValLe B t)
    {as : List TapeAct} (has : ∀ a ∈ as, (a.1.getD none).getD 0 ≤ B) :
    ∀ t ∈ applyTapes ts as, ValLe B t := by
  induction ts generalizing as with
  | nil => cases as <;> simp [applyTapes]
  | cons t ts ih =>
    cases as with
    | nil => exact hts
    | cons a as =>
      simp only [applyTapes, List.mem_cons, forall_eq_or_imp]
      exact ⟨valLe_apply (hts t (List.mem_cons_self ..)) (has a (List.mem_cons_self ..)),
        ih (fun t ht => hts t (List.mem_cons_of_mem _ ht))
          (fun a ha => has a (List.mem_cons_of_mem _ ha))⟩

/-- The three outcomes of a step: halted, no transition, or a transition from the table. -/
private lemma stepWith_cases (d : Desc) (c : SCfg) (a : Option ℕ) :
    stepWith d c a = (c, none) ∨ stepWith d c a = (⟨none, c.inputPos, c.workTapes⟩, none) ∨
      ∃ e ∈ d.table, stepWith d c a = (⟨e.2.state, moveInput c.inputPos a e.2.inputTape,
        applyTapes c.workTapes e.2.workTapes⟩, e.2.output) := by
  unfold stepWith
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl rfl)
    · next e he => exact Or.inr (Or.inr ⟨e, List.mem_of_find?_eq_some he, rfl⟩)

/-- The outcomes of a windowed step. -/
private lemma wstep_cases (d : Desc) (w : Win) :
    wstep d w = (w, none) ∨ ∃ i ts p p', w.tapes = i :: ts ∧
      (wstep d w = (⟨w.state, moveIn i p p' :: ts⟩, none) ∨
        wstep d w = (⟨none, moveIn i p p' :: ts⟩, none) ∨
        ∃ e ∈ d.table,
          wstep d w = (⟨e.2.state, moveIn i p p' :: applyTapes ts e.2.workTapes⟩, e.2.output)) := by
  obtain ⟨q, _ | ⟨i, ts⟩⟩ := w
  · exact Or.inl rfl
  · refine Or.inr ⟨i, ts, inPos i.read,
      (stepWith d ⟨q, inPos i.read, ts⟩ (inSym i.read)).1.inputPos, rfl, ?_⟩
    rcases stepWith_cases d ⟨q, inPos i.read, ts⟩ (inSym i.read) with h | h | ⟨e, he, h⟩
    · simp [wstep, h]
    · simp [wstep, h]
    · exact Or.inr (Or.inr ⟨e, he, by simp [wstep, h]⟩)

/-! ### Pasting -/

/-- Pasting replaces the cells of the cut window by those of the inner window. -/
private lemma cells_paste (r : ℕ) (o i : Tape) :
    cells (paste r o i) + cells (cut r o) = cells o + cells i := by
  simp only [cells, paste, cut, List.length_append, List.length_drop, List.length_take]
  omega

private lemma forall₂_zipWith_paste {r k : ℕ} {ts ts' : List Tape}
    (h : List.Forall₂ (fun t t' => cells t' ≤ cells (cut r t) + k) ts ts') :
    List.Forall₂ (fun t t' => t'.head = 0 ∧ cells t' ≤ cells t + k) ts
      (List.zipWith (paste r) ts ts') := by
  induction h with
  | nil => exact .nil
  | @cons t t' _ _ h _ ih =>
    exact .cons ⟨rfl, by have := cells_paste r t t'; omega⟩ ih

private lemma exists_of_forall₂ {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {b : β} (hb : b ∈ l₂) : ∃ a ∈ l₁, R a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    exact (List.mem_cons.mp hb).elim (fun h => h ▸ ⟨_, List.mem_cons_self .., hab⟩)
      fun hb => (ih hb).imp fun _ ⟨ha, h⟩ => ⟨List.mem_cons_of_mem _ ha, h⟩

private lemma forall₂_trans {α β γ : Type} {R : α → β → Prop} {S : β → γ → Prop}
    {T : α → γ → Prop} (H : ∀ a b c, R a b → S b c → T a c) {l₁ : List α} {l₂ : List β}
    {l₃ : List γ} (h₁ : List.Forall₂ R l₁ l₂) (h₂ : List.Forall₂ S l₂ l₃) :
    List.Forall₂ T l₁ l₃ := by
  induction h₁ generalizing l₃ with
  | nil => cases h₂; exact .nil
  | cons h _ ih =>
    cases h₂ with
    | cons h' h₂ => exact .cons (H _ _ _ h h') (ih h₂)

private lemma valLe_restore {B r : ℕ} {outer inner : Win} (ho : ∀ t ∈ outer.tapes, ValLe B t)
    (hi : ∀ t ∈ inner.tapes, ValLe B t) : ∀ t ∈ (restore r outer inner).tapes, ValLe B t := by
  intro t ht v hv
  obtain ⟨o, hmo, i, hmi, rfl⟩ := List.exists_of_mem_zipWith ht
  simp only [paste, List.mem_append] at hv
  exact hv.elim
    (·.elim (fun h => hi i hmi v (List.mem_append_left _ h))
      fun h => ho o hmo v (List.mem_append_left _ (List.mem_of_mem_drop h)))
    (·.elim (fun h => hi i hmi v (List.mem_append_right _ h))
      fun h => ho o hmo v (List.mem_append_right _ (List.mem_of_mem_drop h)))

private lemma valLe_extract {B r : ℕ} {w : Win} (h : ∀ t ∈ w.tapes, ValLe B t) :
    ∀ t ∈ (extract r w).tapes, ValLe B t := by
  simp only [extract, List.mem_map]
  rintro _ ⟨t, ht, rfl⟩ o ho
  simp only [cut, List.mem_append] at ho
  exact h t ht o (List.mem_append.mpr (ho.imp List.mem_of_mem_take List.mem_of_mem_take))

/-! ### The windowed simulation -/

private lemma firstHalf_add_half (n : ℕ) : firstHalf n + n / 2 = n := by
  simp only [firstHalf]; omega

/-- Paste the windows, simulated for `m` steps after cutting with radius `r`, back. -/
private lemma forall₂_restore {r m : ℕ} {w inner : Win}
    (h : List.Forall₂ (Grow m) (extract r w).tapes inner.tapes) :
    List.Forall₂ (fun t t' => t'.head = 0 ∧ cells t' ≤ cells t + 2 * m) w.tapes
      (restore r w inner).tapes :=
  forall₂_zipWith_paste (List.forall₂_map_left_iff.mp h |>.imp fun _ _ h => h.2)

/-- Window by window, the windowed simulation of `n` steps moves the heads by at most one and
adds at most `2 * n` cells. -/
private lemma forall₂_sim (d : Desc) (n : ℕ) (w : Win) :
    List.Forall₂ (Grow n) w.tapes (sim d n w).win.tapes := by
  fun_induction sim d n w with
  | case1 => exact forall₂_grow_refl 0 _ -- 0 steps
  | case2 w => -- 1 step: `wstep`
    rcases wstep_cases d w with h | ⟨i, ts, p, p', hw, h | h | ⟨e, -, h⟩⟩ <;> rw [h] <;>
      try rw [hw]
    · exact forall₂_grow_refl 1 _
    all_goals refine .cons (grow_moveIn i p p') ?_
    all_goals first | exact forall₂_grow_refl 1 _ | exact forall₂_applyTapes ts _
  | case3 n w r₁ w₁ r₂ ih₁ ih₂ => -- n + 2 steps: first half, then second half
    have hs := firstHalf_add_half (n + 2)
    exact forall₂_trans (fun _ _ _ ha hb => ⟨by omega, by omega⟩) (forall₂_restore ih₁)
      (forall₂_restore ih₂)

/-- The windowed simulation keeps a bound on the state above the length of the description. -/
private lemma state_sim {d : Desc} {D : ℕ} (hD : descLen d ≤ D) (n : ℕ) {w : Win}
    (hw : w.state.getD 0 ≤ D) : (sim d n w).win.state.getD 0 ≤ D := by
  fun_induction sim d n w with
  | case1 => exact hw -- 0 steps
  | case2 w => -- 1 step: `wstep`
    rcases wstep_cases d w with h | ⟨i, ts, p, p', -, h | h | ⟨e, he, h⟩⟩ <;> rw [h]
    all_goals first | exact hw | exact Nat.zero_le D | exact (state_le he).trans hD
  | case3 n w r₁ w₁ r₂ ih₁ ih₂ => exact ih₂ (ih₁ hw) -- n + 2 steps: first half, then second half

/-- The windowed simulation keeps a bound on the cells above the length of the description. -/
private lemma valLe_sim {d : Desc} {B : ℕ} (hB : descLen d ≤ B) (n : ℕ) {w : Win}
    (hw : ∀ t ∈ w.tapes, ValLe B t) : ∀ t ∈ (sim d n w).win.tapes, ValLe B t := by
  fun_induction sim d n w with
  | case1 => exact hw -- 0 steps
  | case2 w => -- 1 step: `wstep`
    rcases wstep_cases d w with h | ⟨i, ts, p, p', hw', h | h | ⟨e, he, h⟩⟩ <;> rw [h]
    · exact hw
    all_goals
      rw [hw'] at hw
      simp only [List.mem_cons, forall_eq_or_imp] at hw ⊢
      refine ⟨valLe_moveIn hw.1 p p', ?_⟩
    all_goals first | exact hw.2 |
      exact valLe_applyTapes hw.2 fun ta hta => (write_le he hta).trans hB
  | case3 n w r₁ w₁ r₂ ih₁ ih₂ => -- n + 2 steps: first half, then second half
    have h₁ : ∀ t ∈ w₁.tapes, ValLe B t := valLe_restore hw (ih₁ (valLe_extract hw))
    exact valLe_restore h₁ (ih₂ (valLe_extract h₁))

/-- **The bounds after the windowed simulation** of `n` steps, for a description of length at most
`B`: the heads move by at most one and every window gains at most `2 * n` cells. -/
theorem WInv.sim {d : Desc} {B h L : ℕ} (hDB : descLen d ≤ B) {w : Win}
    (hw : WInv (descLen d) B h L w) (n : ℕ) :
    WInv (descLen d) B (h + 1) (L + 2 * n) (Windowed.sim d n w).win := by
  have hf := forall₂_sim d n w
  refine ⟨state_sim le_rfl n hw.state, by simpa only [length_sim] using hw.tapes,
    fun t' ht' => ?_, fun t' ht' => ?_, valLe_sim hDB n hw.val⟩ <;>
    obtain ⟨t, ht, hg⟩ := exists_of_forall₂ hf ht'
  · exact hg.1.trans (Nat.add_le_add_right (hw.head t ht) 1)
  · exact hg.2.trans (Nat.add_le_add_right (hw.cells t ht) _)

/-- **The bounds after simulating on cut windows and pasting them back**: simulating `m` steps on
the windows of radius `r` and pasting the result back adds at most `2 * m` cells to every window,
and puts the heads at `0`. -/
theorem WInv.restore_sim {d : Desc} {B h L : ℕ} (hDB : descLen d ≤ B) {w : Win}
    (hw : WInv (descLen d) B h L w) (r m : ℕ) :
    WInv (descLen d) B 0 (L + 2 * m)
      (restore r w (Windowed.sim d m (Windowed.extract r w)).win) := by
  have hf := forall₂_restore (forall₂_sim d m (Windowed.extract r w))
  refine ⟨state_sim le_rfl m hw.state, hf.length_eq ▸ hw.tapes,
    fun t' ht' => ?_, fun t' ht' => ?_,
    valLe_restore hw.val (valLe_sim hDB m (valLe_extract hw.val))⟩ <;>
    obtain ⟨t, ht, hg⟩ := exists_of_forall₂ hf ht'
  · simp [hg.1]
  · exact hg.2.trans (Nat.add_le_add_right (hw.cells t ht) _)

/-- The windowed simulation of `n` steps emits at most `n` symbols, each at most the length of the
description. -/
private lemma sim_out (d : Desc) (n : ℕ) (w : Win) :
    (sim d n w).out.length ≤ n ∧ ∀ o ∈ (sim d n w).out, o ≤ descLen d := by
  fun_induction sim d n w with
  | case1 => simp -- 0 steps
  | case2 w => -- 1 step: `wstep`
    rcases wstep_cases d w with h | ⟨i, ts, p, p', -, h | h | ⟨e, he, h⟩⟩ <;> rw [h] <;> simp
    have := output_le he
    cases hop : e.2.output <;> simp_all
  | case3 n w r₁ w₁ r₂ ih₁ ih₂ => -- n + 2 steps: first half, then second half
    refine ⟨?_, fun o ho => (List.mem_append.mp ho).elim (ih₁.2 o) (ih₂.2 o)⟩
    simp only [r₂, r₁, List.length_append]
    linarith [ih₁.1, ih₂.1, firstHalf_add_half (n + 2)]

/-- The windowed simulation of `n` steps emits at most `n` symbols. -/
theorem length_sim_out (d : Desc) (n : ℕ) (w : Win) : (sim d n w).out.length ≤ n :=
  (sim_out d n w).1

/-- The symbols emitted by the windowed simulation are at most the length of the description. -/
theorem le_of_mem_sim_out {d : Desc} {n : ℕ} {w : Win} {o : ℕ} (ho : o ∈ (sim d n w).out) :
    o ≤ descLen d :=
  (sim_out d n w).2 o ho

/-- The size of the emitted symbols. -/
theorem length_encList_sim_out_le (d : Desc) (n : ℕ) (w : Win) :
    (encList encUnary (sim d n w).out).length ≤ n * (2 * descLen d + 1) :=
  (length_encList_le encUnary _ (b := descLen d) fun o ho => by
    simpa [encUnary_apply] using le_of_mem_sim_out ho).trans
    (Nat.mul_le_mul_right _ (length_sim_out d n w))

/-- **The size of a windowed simulation solution** after `n` steps from a radius-`n` `WInv`-bounded
configuration. -/
theorem length_eSol_sim_le {d : Desc} {B n : ℕ} {w : Win}
    (hw : WInv (descLen d) B 0 (2 * n + 1) w) :
    (eSol (sim d n w)).length ≤
      200 * ((descLen d + 1) * (max (descLen d) B + 1) * (n + 1)) := by
  have hwin := length_eWin_le ((hw.mono_val (le_max_right _ _)).sim (le_max_left _ _) n)
  have hout := length_encList_sim_out_le d n w
  set M := max (descLen d) B
  have h1 : 4 * (0 + 1) + 4 * (2 * n + 1 + 2 * n) * (2 * M + 3) + 9 ≤ 64 * ((M + 1) * (n + 1)) := by
    nlinarith
  have h2 : (descLen d + 1) * (4 * (0 + 1) + 4 * (2 * n + 1 + 2 * n) * (2 * M + 3) + 9) ≤
      64 * ((descLen d + 1) * (M + 1) * (n + 1)) := by
    nlinarith [Nat.mul_le_mul_left (descLen d + 1) h1]
  have h3 : (descLen d + 1) * (n + 1) ≤ (descLen d + 1) * (M + 1) * (n + 1) :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos M))
  have h4 : descLen d + 1 ≤ (descLen d + 1) * (M + 1) * (n + 1) :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos n)).trans h3
  have hwb : 2 * winBound (descLen d) M (0 + 1) (2 * n + 1 + 2 * n) + 1 +
      n * (2 * descLen d + 1) ≤ 200 * ((descLen d + 1) * (M + 1) * (n + 1)) := by
    unfold winBound
    nlinarith
  rw [eSol_apply, eSolFields, length_encProd (enc₁ := eWin)]
  dsimp only
  omega

end Turing.MultiTapeTM.Universal.Windowed
