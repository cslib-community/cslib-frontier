/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Machine
import CslibFrontier.Foundations.Data.List.Lookup
import Mathlib.Data.List.GetD

/-!
# Windowed simulation

In `n` steps, a head reads only cells within distance `n` of where it started. The windowed
simulation exploits this to simulate `n` steps on *windows*: for every tape, the zipper of the
cells within distance `n` of its head. It cuts the windows of radius `⌈n / 2⌉` around the heads,
simulates the first `⌈n / 2⌉` steps on them recursively, pastes the result back, and does the same
for the remaining `⌊n / 2⌋` steps. A single step is `Turing.MultiTapeTM.Universal.stepWith`.

Cutting and pasting take time linear in the enclosing window, so `n` steps take time
`O(n log n)` for a fixed machine; that cost analysis is
`Turing.MultiTapeTM.Universal.computableInO_universal_nlogn`, in a separate module. This module
defines the simulation and proves that it computes the universal function.

A windowed configuration (`Turing.MultiTapeTM.Universal.Windowed.Win`) holds the state, then the
input window followed by the work windows. The `head` fields of the window zippers are not used.
Input cells are coded so that a step can be taken without the position of the input head:
`some 0` is the left end at position `0`, `some (a + 1)` the input symbol `a`, and `none` a blank
after the input.

The correctness proof follows each window against its tape cell by cell: if every window agrees
with its tape within distance `n` of the head, then `n` windowed steps take the same steps, the
windows keep agreeing with the tapes there, and the cells beyond are untouched. Pasting a window
back is exact because a list of a cut window either has exactly the cut length, in which case the
run keeps it aligned with the rest of the outer list, or ends early, in which case the outer list
has no cells beyond it either.

## Main definitions

* `Turing.MultiTapeTM.Universal.Windowed.extract`, `.restore`: cutting windows and pasting them
  back.
* `Turing.MultiTapeTM.Universal.Windowed.wstep`: one step on windows.
* `Turing.MultiTapeTM.Universal.Windowed.sim`: the recursive simulation of `n` steps.
* `Turing.MultiTapeTM.Universal.Windowed.initWin`: the windows of the initial configuration.

## Main results

* `Turing.MultiTapeTM.Universal.Windowed.sim_spec`: from the windows of any configuration that
  agree with its tapes within distance `n` of the heads, `n` windowed steps emit the symbols and
  reach the state of `n` steps, and the windows keep agreeing with the tapes.
* `Turing.MultiTapeTM.Universal.Windowed.sim_block_spec`, `.sim_block_covered`: block-level
  correctness and visited-cell space preservation (`CoveredAt`) after `paste n`.
* `Turing.MultiTapeTM.Universal.Windowed.universal_eq_sim`: the windowed simulation of `t` steps
  from the radius-`t` windows of the initial configuration computes the universal function.
* `Turing.MultiTapeTM.Universal.Windowed.length_sim`, `.length_sim_le`, `.sim_cells`,
  `.sim_state`, `.sim_output`: the number and lengths of the windows, their cells, the state and
  the emitted symbols, for the cost analysis.
-/

public section

namespace Turing.MultiTapeTM.Universal.Windowed

/-- A windowed configuration: the state, then the input window followed by the work windows. -/
structure Win where
  /-- The state of the windowed configuration, `none` once the machine has halted. -/
  state : Option ℕ
  /-- The windows of the windowed configuration: the input window followed by the work windows. -/
  tapes : List Tape

/-- The result of a windowed simulation: the updated windows and the emitted output symbols. -/
structure Sol where
  /-- The windows after the simulated steps. -/
  win : Win
  /-- The output symbols emitted during the simulated steps. -/
  out : List ℕ

/-- The cells of `t` within distance `r` of its head, as a zipper with head field `0`. -/
@[expose] def cut (r : ℕ) (t : Tape) : Tape := ⟨0, t.left.take r, t.right.take (r + 1)⟩

/-- The window `inner`, cut from `outer` with radius `r` and then run, with the cells of `outer`
beyond distance `r` of its head put back around it. -/
@[expose] def paste (r : ℕ) (outer inner : Tape) : Tape :=
  ⟨0, inner.left ++ outer.left.drop r, inner.right ++ outer.right.drop (r + 1)⟩

/-- The windows of radius `r`. -/
@[expose] def extract (r : ℕ) (w : Win) : Win := ⟨w.state, w.tapes.map (cut r)⟩

/-- The windows `inner`, extracted from `outer` with radius `r` and then run, pasted back. -/
@[expose] def restore (r : ℕ) (outer inner : Win) : Win :=
  ⟨inner.state, List.zipWith (paste r) outer.tapes inner.tapes⟩

/-- The input symbol of a coded input cell. -/
@[expose] def inSym (c : Option ℕ) : Option ℕ :=
  c.bind fun v => if v = 0 then none else some (v - 1)

/-- A stand-in for the position of the input head on a coded input cell: `0` at the left end and
`1` elsewhere. `Turing.MultiTapeTM.Universal.moveInput` distinguishes only these cases. -/
@[expose] def inPos (c : Option ℕ) : ℕ := if c = some 0 then 0 else 1

/-- The input window, moved as the input head moved from `p` to `p'`. -/
@[expose] def moveIn (t : Tape) (p p' : ℕ) : Tape :=
  if p' = p + 1 then t.move .pos else if p' + 1 = p then t.move .neg else t

/-- One step on a windowed configuration, and the symbol it emits. -/
@[expose] def wstep (d : Desc) (w : Win) : Win × Option ℕ :=
  match w.tapes with
  | [] => (w, none)
  | i :: ts =>
    (⟨(stepWith d ⟨w.state, inPos i.read, ts⟩ (inSym i.read)).1.state,
      moveIn i (inPos i.read) (stepWith d ⟨w.state, inPos i.read, ts⟩ (inSym i.read)).1.inputPos ::
        (stepWith d ⟨w.state, inPos i.read, ts⟩ (inSym i.read)).1.workTapes⟩,
      (stepWith d ⟨w.state, inPos i.read, ts⟩ (inSym i.read)).2)

/-- The number of steps of the first half of a block of `n` steps. -/
@[expose] def firstHalf (n : ℕ) : ℕ := n - n / 2

/-- The windowed simulation of `n` steps, and the symbols emitted. -/
@[expose] def sim (d : Desc) : ℕ → Win → Sol
  | 0, w => ⟨w, []⟩
  | 1, w => ⟨(wstep d w).1, (wstep d w).2.toList⟩
  | n + 2, w =>
    let r₁ := sim d (firstHalf (n + 2)) (extract (firstHalf (n + 2)) w)
    let w₁ := restore (firstHalf (n + 2)) w r₁.win
    let r₂ := sim d ((n + 2) / 2) (extract ((n + 2) / 2) w₁)
    ⟨restore ((n + 2) / 2) w₁ r₂.win, r₁.out ++ r₂.out⟩
termination_by n => n
decreasing_by all_goals first | omega | (simp only [firstHalf]; omega)

/-- The windows of the initial configuration on the input `x`: the input head on the first input
symbol, after the left end, and blank work tapes. -/
@[expose] def initWin (d : Desc) (x : List ℕ) : Win :=
  ⟨some d.q₀, ⟨0, [some 0], x.map fun a => some (a + 1)⟩ :: List.replicate d.tapes ⟨0, [], []⟩⟩

/-! ### Cells of zippers -/

/-- The cell of `t` at offset `i` from its head; the cells beyond the lists are blank. -/
@[expose] def cellAt (t : Tape) (i : ℤ) : Option ℕ :=
  if 0 ≤ i then t.right.getD i.toNat none else t.left.getD (-i - 1).toNat none

private lemma getD_drop' (l : List (Option ℕ)) (k m : ℕ) :
    (l.drop k).getD m none = l.getD (k + m) none := by
  rcases Nat.lt_or_ge (k + m) l.length with h | h
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_drop, List.getD_eq_getElem _ _ h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ h]

private lemma getD_take' (l : List (Option ℕ)) (k m : ℕ) :
    (l.take k).getD m none = if m < k then l.getD m none else none := by
  split_ifs with hmk
  · simpa only [List.drop_zero, Nat.zero_add] using (List.getD_take_drop l 0 hmk none)
  · exact List.getD_eq_default _ _ (by simp; omega)

lemma cellAt_of_nonneg (t : Tape) {i : ℤ} (h : 0 ≤ i) :
    cellAt t i = t.right.getD i.toNat none :=
  ite_eq_left h

lemma cellAt_of_neg (t : Tape) {i : ℤ} (h : i < 0) :
    cellAt t i = t.left.getD (-i - 1).toNat none :=
  ite_eq_right h.not_ge

private lemma cellAt_zero (t : Tape) : cellAt t 0 = t.read := by
  obtain ⟨_, _, _ | _⟩ := t <;> rfl

private lemma cellAt_recenter (t : Tape) (h z : ℤ) :
    cellAt t (z - h) = ({ t with head := h } : Tape).cellAt z := by
  by_cases hz : h ≤ z
  · simp [cellAt, Tape.cellAt, hz]
  · simp [cellAt, Tape.cellAt, hz, neg_sub]

private lemma cellAt_apply (t : Tape) (a : Option (Option ℕ) × SignType) (h z : ℤ) :
    cellAt (t.apply a) (z - (h + a.2)) =
      if z = h then a.1.getD (cellAt t (z - h)) else cellAt t (z - h) := by
  have hh : ({ t with head := h } : Tape).apply a =
      { t.apply a with head := h + a.2 } := by
    obtain ⟨_ | _, _ | _ | _⟩ := a <;>
      simp [Tape.apply, Tape.move, Tape.write, Tape.read, SignType.cast, sub_eq_add_neg]
  rw [cellAt_recenter, ← hh, Tape.cellAt_apply, cellAt_recenter]
  obtain ⟨_ | _, _⟩ := a <;> simp [Function.update_apply]

private lemma length_left_apply (t : Tape) (a : Option (Option ℕ) × SignType)
    (h : 1 ≤ t.left.length) : ((t.apply a).left.length : ℤ) = t.left.length + a.2 := by
  obtain ⟨_ | o, _ | _ | _⟩ := a <;>
    simp [Tape.apply, Tape.move, Tape.write, SignType.zero_eq_zero, SignType.neg_eq_neg_one,
      SignType.pos_eq_one] <;> omega

private lemma length_right_apply (t : Tape) (a : Option (Option ℕ) × SignType)
    (h : 2 ≤ t.right.length) : ((t.apply a).right.length : ℤ) + a.2 = t.right.length := by
  obtain ⟨_ | o, _ | _ | _⟩ := a <;>
    simp [Tape.apply, Tape.move, Tape.write, Tape.read, SignType.zero_eq_zero,
      SignType.neg_eq_neg_one, SignType.pos_eq_one] <;> omega

lemma cellAt_cut (r : ℕ) (t : Tape) (i : ℤ) :
    cellAt (cut r t) i = if -(r : ℤ) ≤ i ∧ i ≤ r then cellAt t i else none := by
  simp only [cellAt, cut, getD_take']
  split_ifs <;> first | rfl | omega

/-- The cells of `A ++ B.drop k`, when `A` is either exactly the part of the list `B` before `k`,
shifted by `s`, or `B` has no cells at `k` and beyond and neither has `A`. -/
private lemma getD_append_drop {A B : List (Option ℕ)} {k : ℕ} {s : ℤ}
    (hk : k ≤ B.length → (A.length : ℤ) + s = k)
    (hA : ∀ m : ℕ, (k : ℤ) ≤ m + s → A.getD m none = none) (m : ℕ) :
    (A ++ B.drop k).getD m none =
      if (m : ℤ) + s < k then A.getD m none else B.getD (m + s).toNat none := by
  by_cases hm : m < A.length
  · rw [List.getD_append _ _ _ _ hm]
    split_ifs with h
    · rfl
    · rw [hA m (by omega), List.getD_eq_default B none
        (not_lt.mp fun hlt => absurd (hk (by omega)) (by omega))]
  · rw [List.getD_append_right _ _ _ _ (by omega), getD_drop', List.getD_eq_default A _ (by omega)]
    by_cases hb : k ≤ B.length
    · have := hk hb
      rw [ite_eq_right (by omega)]
      congr 1
      omega
    · rw [List.getD_eq_default B none (by omega)]
      split_ifs <;> first | rfl | exact (List.getD_eq_default B none (by omega)).symm

private lemma cellAt_paste {r : ℕ} {O I : Tape} {h h' : ℤ} (h₁ : h - r ≤ h') (h₂ : h' ≤ h + r)
    (hL : r ≤ O.left.length → (I.left.length : ℤ) + h = r + h')
    (hR : r + 1 ≤ O.right.length → (I.right.length : ℤ) + h' = h + r + 1)
    (hB : ∀ z, (z < h - r ∨ h + r < z) → cellAt I (z - h') = none) (z : ℤ) :
    cellAt (paste r O I) (z - h') =
      if h - r ≤ z ∧ z ≤ h + r then cellAt I (z - h') else cellAt O (z - h) := by
  by_cases hz : 0 ≤ z - h'
  · have e := getD_append_drop (A := I.right) (B := O.right) (k := r + 1) (s := h' - h)
      (by intro hb; have := hR hb; push_cast; omega)
      (fun m hm => by
        have := hB (h' + m) (Or.inr (by push_cast at hm; omega))
        simpa [cellAt] using this) (z - h').toNat
    simp only [cellAt, paste, ite_eq_left hz, e]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  · have e := getD_append_drop (A := I.left) (B := O.left) (k := r) (s := h - h')
      (by intro hb; have := hL hb; omega)
      (fun m hm => by
        have := hB (h' - m - 1) (Or.inl (by omega))
        simp only [cellAt, ite_eq_right (by omega : ¬0 ≤ h' - (m : ℤ) - 1 - h')] at this
        exact (congrArg (I.left.getD · none) (by omega)).trans this) (-(z - h') - 1).toNat
    simp only [cellAt, paste, ite_eq_right hz, e]
    split_ifs <;> first | rfl | omega | (congr 1; omega)

/-! ### Steps on windows -/

/-- The action taken in the state `q`, with the input head reading `a` and the work-tape heads
reading `rs`. In a halting configuration, or without a matching transition, it changes nothing
but the state. -/
private def act (d : Desc) : Option ℕ → Option ℕ → List (Option ℕ) → Act
  | none, _, _ => ⟨.zero, [], none, none⟩
  | some q, a, rs =>
    match d.table.find? (·.1 = ⟨q, a, rs⟩) with
    | none => ⟨.zero, [], none, none⟩
    | some e => e.2

private lemma getElem?_applyTapes (ts : List Tape) (as : List (Option (Option ℕ) × SignType))
    (k : ℕ) : (applyTapes ts as)[k]? = ts[k]?.map (·.apply (as.getD k (none, .zero))) := by
  induction ts generalizing as k with
  | nil => rfl
  | cons t ts ih =>
    cases as with
    | nil => simp [applyTapes, Tape.apply_none_zero]
    | cons a as => cases k <;> simp [applyTapes, ih]

private lemma stepWith_eq (d : Desc) (c : SCfg) (a : Option ℕ) :
    stepWith d c a = (⟨(act d c.state a (c.workTapes.map Tape.read)).state,
      moveInput c.inputPos a (act d c.state a (c.workTapes.map Tape.read)).inputTape,
      applyTapes c.workTapes (act d c.state a (c.workTapes.map Tape.read)).workTapes⟩,
      (act d c.state a (c.workTapes.map Tape.read)).output) := by
  obtain ⟨_ | q, p, ts⟩ := c
  · simp [stepWith, act, moveInput, applyTapes_nil_right]
  · simp only [stepWith, act]
    split <;> (rename_i h; simp [h, moveInput, applyTapes_nil_right])

private lemma wstep_eq (d : Desc) (q : Option ℕ) (i : Tape) (ts : List Tape) :
    wstep d ⟨q, i :: ts⟩ =
      (⟨(act d q (inSym i.read) (ts.map Tape.read)).state,
        moveIn i (inPos i.read) (moveInput (inPos i.read) (inSym i.read)
          (act d q (inSym i.read) (ts.map Tape.read)).inputTape) ::
          applyTapes ts (act d q (inSym i.read) (ts.map Tape.read)).workTapes⟩,
        (act d q (inSym i.read) (ts.map Tape.read)).output) := by
  simp only [wstep, stepWith_eq]

/-- The coded input cell at position `z`: `some 0` at `0`, `some (a + 1)` for the input symbol `a`
and blank elsewhere. -/
@[expose] def inCell (x : List ℕ) (z : ℤ) : Option ℕ :=
  if z = 0 then some 0 else if 0 < z then x[(z - 1).toNat]?.map (· + 1) else none

private lemma inSym_inCell (x : List ℕ) (p : ℕ) : inSym (inCell x p) = inputSymbol x p := by
  rcases p with _ | p
  · simp [inSym, inCell, inputSymbol]
  · obtain ⟨h0, h1, hto⟩ :
        ((p + 1 : ℕ) : ℤ) ≠ 0 ∧ (0 : ℤ) < (p + 1 : ℕ) ∧ (((p + 1 : ℕ) : ℤ) - 1).toNat = p := by
      omega
    rw [inCell, ite_eq_right h0, ite_eq_left h1, hto]
    cases h : x[p]? <;> simp [inputSymbol, inSym, h]

private lemma inPos_inCell (x : List ℕ) (p : ℕ) : inPos (inCell x p) = 0 ↔ p = 0 := by
  rcases p with _ | p
  · simp [inPos, inCell]
  · rw [inCell, ite_eq_right (by omega), ite_eq_left (by omega)]
    cases x[(((p + 1 : ℕ) : ℤ) - 1).toNat]? <;> simp [inPos]

private lemma moveIn_eq (i : Tape) {P p : ℕ} (hP : P = 0 ∨ P = 1) (hPp : P = 0 ↔ p = 0)
    (a : Option ℕ) (mv : SignType) :
    ∃ m : SignType, moveIn i P (moveInput P a mv) = i.move m ∧
      ((moveInput p a mv : ℕ) : ℤ) = p + m := by
  rcases hP with rfl | rfl
  · obtain rfl : p = 0 := hPp.1 rfl
    cases mv with
    | zero | neg =>
      exact ⟨.zero, by simp [moveIn, moveInput, Tape.move],
        by simp [moveInput, SignType.zero_eq_zero]⟩
    | pos => exact ⟨.pos, by simp [moveIn, moveInput], by simp [moveInput, SignType.pos_eq_one]⟩
  · have hp : p ≠ 0 := fun h => absurd (hPp.2 h) (by omega)
    rcases mv with _ | _ | _
    · exact ⟨.zero, by simp [moveIn, moveInput, Tape.move], by simp [moveInput,
        SignType.zero_eq_zero]⟩
    · exact ⟨.neg, by simp [moveIn, moveInput], by simp [moveInput, SignType.neg_eq_neg_one]; omega⟩
    · exact ⟨if a.isSome then .pos else .zero,
        by cases a <;> simp [moveIn, moveInput, Tape.move],
        by cases a <;> simp [moveInput, SignType.pos_eq_one, SignType.zero_eq_zero, hp]⟩

/-! ### Windows agreeing with tapes -/

/-- An abstract tape: its cells by absolute position, and the position of its head. -/
abbrev ATape := (ℤ → Option ℕ) × ℤ

/-- The window `W`, with its head at the head of `F`, agrees with `F` within distance `n` of the
head. -/
@[expose] def Agr (n : ℕ) (W : Tape) (F : ATape) : Prop :=
  ∀ z, F.2 - n ≤ z → z ≤ F.2 + n → cellAt W (z - F.2) = F.1 z

/-- A run of `n` steps took the window `W` agreeing with `F` to `W'`, and the tape `F` to `F'`: the
head moved by at most `n`, the cells of `F` within distance `n` of its head are mirrored in `W'`,
the other cells of `F` and `W` are unchanged, and lists of `W` long enough for the run keep their
place. -/
structure Tr (n : ℕ) (W : Tape) (F : ATape) (W' : Tape) (F' : ATape) : Prop where
  le_head : F.2 - n ≤ F'.2
  head_le : F'.2 ≤ F.2 + n
  real : ∀ z, z < F.2 - n ∨ F.2 + n < z → F'.1 z = F.1 z
  agree : ∀ z, F.2 - n ≤ z → z ≤ F.2 + n → cellAt W' (z - F'.2) = F'.1 z
  outside : ∀ z, z < F.2 - n ∨ F.2 + n < z → cellAt W' (z - F'.2) = cellAt W (z - F.2)
  left : n ≤ W.left.length → (W'.left.length : ℤ) + F.2 = W.left.length + F'.2
  right : n + 1 ≤ W.right.length → (W'.right.length : ℤ) + F'.2 = W.right.length + F.2

/-- The effect of an action on an abstract tape. -/
private def absApply (F : ATape) (a : Option (Option ℕ) × SignType) : ATape :=
  (fun z => if z = F.2 then a.1.getD (F.1 z) else F.1 z, F.2 + a.2)

/-- A work tape as an abstract tape. -/
@[expose] def realView (t : Tape) : ATape := (fun z => cellAt t (z - t.head), t.head)

private lemma realView_apply (t : Tape) (a : Option (Option ℕ) × SignType) :
    realView (t.apply a) = absApply (realView t) a := by
  simp only [realView, absApply, Tape.head_apply]
  congr 1 with z : 1
  exact cellAt_apply t a t.head z

private lemma sign_bounds (m : SignType) : -1 ≤ (m : ℤ) ∧ (m : ℤ) ≤ 1 := by
  rcases m with _ | _ | _ <;>
    simp [SignType.zero_eq_zero, SignType.neg_eq_neg_one, SignType.pos_eq_one]

private lemma tr_zero {W : Tape} {F : ATape} (h : Agr 0 W F) : Tr 0 W F W F :=
  ⟨by omega, by omega, fun _ _ => rfl, h, fun _ _ => rfl, fun _ => by omega, fun _ => by omega⟩

private lemma tr_apply {W : Tape} {F : ATape} (h : Agr 1 W F)
    (a : Option (Option ℕ) × SignType) : Tr 1 W F (W.apply a) (absApply F a) := by
  obtain ⟨f, p⟩ := F
  have hm := sign_bounds a.2
  dsimp only [absApply]
  refine ⟨by omega,
    by omega,
    fun z hz => ite_eq_right (by omega),
    fun z h1 h2 => by rw [cellAt_apply, h z h1 h2],
    fun z hz => (cellAt_apply W a p z).trans (ite_eq_right (by omega)),
    fun hl => by linarith [length_left_apply W a hl],
    fun hr => by linarith [length_right_apply W a hr]⟩

private lemma Agr.mono {n m : ℕ} {W : Tape} {F : ATape} (h : Agr n W F) (hmn : m ≤ n) :
    Agr m W F :=
  fun z h1 h2 => h z (by omega) (by omega)

lemma Agr.cut {r : ℕ} {W : Tape} {F : ATape} (h : Agr r W F) : Agr r (cut r W) F :=
  fun z h1 h2 => (cellAt_cut r W (z - F.2)).trans ((ite_eq_left (by omega)).trans (h z h1 h2))

lemma tr_paste {r : ℕ} {O I : Tape} {F F' : ATape} (hT : Tr r (cut r O) F I F')
    {lo hi : ℤ} (hO : ∀ z, lo ≤ z → z ≤ hi → cellAt O (z - F.2) = F.1 z) :
    (∀ z, lo ≤ z → z ≤ hi → cellAt (paste r O I) (z - F'.2) = F'.1 z) ∧
    (∀ z, z < F.2 - r ∨ F.2 + r < z → cellAt (paste r O I) (z - F'.2) = cellAt O (z - F.2)) ∧
    (r ≤ O.left.length → ((paste r O I).left.length : ℤ) + F.2 = O.left.length + F'.2) ∧
    (r + 1 ≤ O.right.length →
      ((paste r O I).right.length : ℤ) + F'.2 = O.right.length + F.2) := by
  have hl : r ≤ O.left.length → (I.left.length : ℤ) + F.2 = r + F'.2 := fun hl => by
    simpa [cut, hl] using hT.left (by simp [cut, hl])
  have hr : r + 1 ≤ O.right.length → (I.right.length : ℤ) + F'.2 = F.2 + r + 1 := fun hr => by
    have := hT.right (by simp [cut, hr])
    simp only [cut, List.length_take, Nat.min_eq_left hr, Nat.cast_add, Nat.cast_one] at this
    linarith
  have hP := cellAt_paste (O := O) hT.le_head hT.head_le hl hr
    (fun z hz => by rw [hT.outside z hz, cellAt_cut, ite_eq_right (by omega)])
  refine ⟨fun z h1 h2 => ?_, fun z hz => ?_, fun h => ?_, fun h => ?_⟩
  · rw [hP]
    split_ifs with hz
    · exact hT.agree z hz.1 hz.2
    · rw [hO z h1 h2, hT.real z (by omega)]
  · rw [hP, ite_eq_right (by omega)]
  · simp only [paste, List.length_append, List.length_drop, Nat.cast_add, Nat.cast_sub h]
    linarith [hl h]
  · simp only [paste, List.length_append, List.length_drop, Nat.cast_add, Nat.cast_sub h,
      Nat.cast_one]
    linarith [hr h]

private lemma agr_mid {n r s : ℕ} (hn : r + s = n) {W I : Tape} {F F₁ : ATape} (hW : Agr n W F)
    (h₁ : Tr r (cut r W) F I F₁) : Agr s (cut s (paste r W I)) F₁ := by
  obtain ⟨a, -, -, -⟩ := tr_paste h₁ (lo := F.2 - n) (hi := F.2 + n) hW
  obtain ⟨_, _⟩ : _ ∧ _ := ⟨h₁.le_head, h₁.head_le⟩
  exact Agr.cut fun z h1 h2 => a z (by omega) (by omega)

private lemma tr_comp {n r s : ℕ} (hn : r + s = n) {W I J : Tape} {F F₁ F₂ : ATape}
    (hW : Agr n W F) (h₁ : Tr r (cut r W) F I F₁) (h₂ : Tr s (cut s (paste r W I)) F₁ J F₂) :
    Tr n W F (paste s (paste r W I) J) F₂ := by
  obtain ⟨b₁, b₂, b₃, b₄⟩ : _ ∧ _ ∧ _ ∧ _ := ⟨h₁.le_head, h₁.head_le, h₂.le_head, h₂.head_le⟩
  obtain ⟨a₁, o₁, l₁, r₁⟩ := tr_paste h₁ (lo := F.2 - n) (hi := F.2 + n) hW
  obtain ⟨a₂, o₂, l₂, r₂⟩ := tr_paste h₂ (lo := F.2 - n) (hi := F.2 + n) a₁
  refine ⟨by omega, by omega, fun z hz => ?_, a₂, fun z hz => ?_, fun hl => ?_, fun hr => ?_⟩
  · rw [h₂.real z (by omega), h₁.real z (by omega)]
  · rw [o₂ z (by omega), o₁ z (by omega)]
  · linarith [l₁ (by omega), l₂ (by omega)]
  · linarith [r₁ (by omega), r₂ (by omega)]

/-! ### Correctness of the windowed simulation -/

/-- The windowed simulation of `n + 2` steps: the first half on cut windows, pasted back, then the
second half. -/
theorem sim_add_two (d : Desc) (n : ℕ) (w : Win) :
    sim d (n + 2) w =
      ⟨restore ((n + 2) / 2) (restore (firstHalf (n + 2)) w
          (sim d (firstHalf (n + 2)) (extract (firstHalf (n + 2)) w)).win)
        (sim d ((n + 2) / 2) (extract ((n + 2) / 2) (restore (firstHalf (n + 2)) w
          (sim d (firstHalf (n + 2)) (extract (firstHalf (n + 2)) w)).win))).win,
      (sim d (firstHalf (n + 2)) (extract (firstHalf (n + 2)) w)).out ++
        (sim d ((n + 2) / 2) (extract ((n + 2) / 2) (restore (firstHalf (n + 2)) w
          (sim d (firstHalf (n + 2)) (extract (firstHalf (n + 2)) w)).win))).out⟩ := by
  rw [sim]

private lemma exists_getElem?_of_length {α β : Type} {l : List α} {l' : List β} {k : ℕ} {a : α}
    (h : l'.length = l.length) (hk : l[k]? = some a) : ∃ b, l'[k]? = some b := by
  have : k < l.length := (List.getElem?_eq_some_iff.1 hk).1
  exact ⟨l'[k], List.getElem?_eq_getElem (by omega)⟩

lemma length_restore (r : ℕ) (o i : Win) :
    (restore r o i).tapes.length = min o.tapes.length i.tapes.length :=
  List.length_zipWith

lemma getElem?_extract {r k : ℕ} {w : Win} {W : Tape} (h : w.tapes[k]? = some W) :
    (extract r w).tapes[k]? = some (cut r W) := by
  simp [extract, h]

private lemma getElem?_restore {r k : ℕ} {o i : Win} {W I : Tape} (hW : o.tapes[k]? = some W)
    (hI : i.tapes[k]? = some I) : (restore r o i).tapes[k]? = some (paste r W I) := by
  simp [restore, List.getElem?_zipWith, hW, hI]

/-- `n` steps from `c`, collecting the emitted symbols. -/
@[expose] def run (d : Desc) (x : List ℕ) (n : ℕ) (c : SCfg) : SCfg × List ℕ :=
  (stepOut d x)^[n] (c, [])

private lemma iterate_stepOut (d : Desc) (x : List ℕ) (n : ℕ) (c : SCfg) (o : List ℕ) :
    (stepOut d x)^[n] (c, o) = ((run d x n c).1, o ++ (run d x n c).2) := by
  induction n generalizing c o with
  | zero => simp [run]
  | succ n ih =>
    dsimp only [run]
    simp [Function.iterate_succ_apply, stepOut, ih]

lemma run_add (d : Desc) (x : List ℕ) (m n : ℕ) (c : SCfg) :
    run d x (m + n) c = ((run d x n (run d x m c).1).1,
      (run d x m c).2 ++ (run d x n (run d x m c).1).2) := by
  change (stepOut d x)^[m + n] (c, []) = _
  rw [add_comm, Function.iterate_add_apply]
  exact iterate_stepOut d x n _ _

private lemma length_workTapes_run (d : Desc) (x : List ℕ) (n : ℕ) (c : SCfg) :
    (run d x n c).1.workTapes.length = c.workTapes.length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_add]
    change (step d x (run d x n c).1).1.workTapes.length = _
    rw [step_eq_stepWith, stepWith_eq, length_applyTapes_eq, ih]

/-- A configuration as abstract tapes: the coded input, then the work tapes. -/
@[expose] def view (x : List ℕ) (c : SCfg) : List ATape :=
  (inCell x, (c.inputPos : ℤ)) :: c.workTapes.map realView

lemma length_view_run (d : Desc) (x : List ℕ) (n : ℕ) (c : SCfg) :
    (view x (run d x n c).1).length = (view x c).length := by
  simp [view, length_workTapes_run]

private lemma wstep_reads_eq (x : List ℕ) (q : Option ℕ) (p : ℕ) (i : Tape) (ws ts : List Tape)
    (hlen : (i :: ws).length = (view x ⟨q, p, ts⟩).length)
    (hagr : ∀ (k : ℕ) W F, (i :: ws)[k]? = some W → (view x ⟨q, p, ts⟩)[k]? = some F → Agr 1 W F) :
    Agr 1 i (inCell x, p) ∧
    (∀ (k : ℕ) W t, ws[k]? = some W → ts[k]? = some t → Agr 1 W (realView t)) ∧
    i.read = inCell x p ∧ ws.map Tape.read = ts.map Tape.read := by
  have hlen' : ws.length = ts.length := by simpa [view] using hlen
  have hi : Agr 1 i (inCell x, p) := hagr 0 i _ rfl rfl
  have hws : ∀ k W t, ws[k]? = some W → ts[k]? = some t → Agr 1 W (realView t) :=
    fun k W t hW ht => hagr (k + 1) W (realView t) (by simpa using hW) (by simp [view, ht])
  have hread : i.read = inCell x p := by simpa [cellAt_zero] using hi p (by simp) (by simp)
  have hreads : ws.map Tape.read = ts.map Tape.read := List.ext_getElem? fun k => by
    simp only [List.getElem?_map]
    rcases hW : ws[k]? with _ | W
    · simp [List.getElem?_eq_none_iff.2 (hlen'.symm.trans_le (List.getElem?_eq_none_iff.1 hW))]
    · obtain ⟨t, ht⟩ := exists_getElem?_of_length hlen'.symm hW
      have := hws k W t hW ht t.head (by simp [realView]) (by simp [realView])
      simp only [realView, sub_self, cellAt_zero] at this
      simp [ht, this]
  exact ⟨hi, hws, hread, hreads⟩

/-- **Correctness of the windowed simulation.** If every window agrees with its tape within
distance `n` of the head, then `n` windowed steps emit the symbols and reach the state of `n`
steps, and the windows keep agreeing with the tapes. -/
theorem sim_spec (d : Desc) (x : List ℕ) (n : ℕ) : ∀ (c : SCfg) (w : Win),
    w.state = c.state → w.tapes.length = (view x c).length →
    (∀ (k : ℕ) W F, w.tapes[k]? = some W → (view x c)[k]? = some F → Agr n W F) →
    (sim d n w).out = (run d x n c).2 ∧ (sim d n w).win.state = (run d x n c).1.state ∧
    (sim d n w).win.tapes.length = w.tapes.length ∧
    ∀ (k : ℕ) W F W' F', w.tapes[k]? = some W → (view x c)[k]? = some F →
      (sim d n w).win.tapes[k]? = some W' →
      (view x (run d x n c).1)[k]? = some F' → Tr n W F W' F' := by
  intro c w
  revert c
  fun_induction sim d n w with
  | case1 w => -- 0 steps
    intro c hq _ hagr
    refine ⟨rfl, hq, rfl, fun k W F W' F' hW hF hW' hF' => ?_⟩
    change (view x c)[k]? = some F' at hF'
    obtain rfl : W' = W := Option.some.inj (hW'.symm.trans hW)
    obtain rfl : F' = F := Option.some.inj (hF'.symm.trans hF)
    exact tr_zero (hagr k W' F' hW hF)
  | case2 w => -- 1 step: `wstep`
    obtain ⟨st, _ | ⟨i, ws⟩⟩ := w <;> rintro ⟨q, p, ts⟩ (rfl : st = q) hlen hagr
    · simp [view] at hlen
    obtain ⟨hi, hws, hread, hreads⟩ := wstep_reads_eq x st p i ws ts hlen hagr
    obtain ⟨m, hm₁, hm₂⟩ := moveIn_eq i (P := inPos i.read) (p := p)
      (by unfold inPos; split_ifs <;> simp) (by rw [hread, inPos_inCell]) (inputSymbol x p)
      (act d st (inputSymbol x p) (ts.map Tape.read)).inputTape
    have hw : wstep d ⟨st, i :: ws⟩ =
        (⟨(act d st (inputSymbol x p) (ts.map Tape.read)).state,
          i.move m :: applyTapes ws (act d st (inputSymbol x p) (ts.map Tape.read)).workTapes⟩,
          (act d st (inputSymbol x p) (ts.map Tape.read)).output) := by
      rw [wstep_eq, hreads, hread, inSym_inCell, ← hm₁, hread]
    simp only [hw, run, Function.iterate_one, stepOut, step_eq_stepWith, stepWith_eq]
    refine ⟨rfl, trivial, by simp [length_applyTapes_eq], fun k W F W' F' hW hF hW' hF' => ?_⟩
    rcases k with _ | k
    · simp only [List.getElem?_cons_zero, view, Option.some.injEq] at hW hF hW' hF'
      subst hW hF hW' hF'
      simpa [Tape.apply, absApply, ← hm₂] using tr_apply hi (none, m)
    · rw [List.getElem?_cons_succ] at hW
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 (by simpa [view] using hF)
      simp only [view, List.getElem?_cons_succ, List.getElem?_map, getElem?_applyTapes, hW, ht,
        Option.map_some, Option.some.injEq] at hW' hF'
      exact hW' ▸ hF' ▸ realView_apply t _ ▸ tr_apply (hws k W t hW ht) _
  | case3 n w r₁ w₁ r₂ ih₁ ih₂ => -- n + 2 steps: first half, then second half
    intro c hq hlen hagr
    have hrs : firstHalf (n + 2) + (n + 2) / 2 = n + 2 := by simp only [firstHalf]; omega
    dsimp only [Nat.succ_eq_add_one, Nat.add_assoc] at hagr ⊢
    simp only [r₂, w₁, r₁] at ih₂ ⊢
    clear r₂ w₁ r₁
    generalize firstHalf (n + 2) = r at hrs ih₁ ih₂ ⊢
    generalize (n + 2) / 2 = s at hrs ih₂ ⊢
    obtain ⟨o₁, q₁, l₁, t₁⟩ := ih₁ c hq (by simpa [extract] using hlen)
      (fun k W F hW hF => by
        obtain ⟨W₀, hW₀, rfl⟩ := Option.map_eq_some_iff.1 (by simpa [extract] using hW)
        exact ((hagr k W₀ F hW₀ hF).mono (by omega)).cut)
    have hle : ∀ r w, (extract r w).tapes.length = w.tapes.length := by simp [extract]
    have hlen₁ : (extract s (restore r w (sim d r (extract r w)).win)).tapes.length =
        (view x (run d x r c).1).length := by
      simp only [hle, restore, List.length_zipWith, l₁, length_view_run]; omega
    obtain ⟨o₂, q₂, l₂, t₂⟩ := ih₂ (run d x r c).1 q₁ hlen₁ (fun k W F₁ hW hF₁ => by
        simp only [extract, restore, List.getElem?_map, Option.map_eq_some_iff,
          List.getElem?_zipWith_eq_some] at hW
        obtain ⟨_, ⟨W₀, I, hW₀, hI, rfl⟩, rfl⟩ := hW
        obtain ⟨F, hF⟩ := exists_getElem?_of_length (length_view_run d x r c).symm hF₁
        exact agr_mid hrs (hagr k W₀ F hW₀ hF)
          (t₁ k _ F I F₁ (getElem?_extract hW₀) hF hI hF₁))
    rw [← hrs, run_add]
    refine ⟨by rw [o₁, o₂], q₂, ?_, fun k W F W' F' hW hF hW' hF' => ?_⟩
    · simp only [length_restore, l₂, hle, l₁]; omega
    · simp only [restore, List.getElem?_zipWith_eq_some] at hW'
      obtain ⟨_, J, ⟨W₀, I, hW₀, hI, rfl⟩, hJ, rfl⟩ := hW'
      cases hW.symm.trans hW₀
      obtain ⟨F₁, hF₁⟩ := exists_getElem?_of_length (length_view_run d x r c) hF
      exact tr_comp rfl (hrs ▸ hagr k W F hW hF)
        (t₁ k _ F I F₁ (getElem?_extract hW) hF hI hF₁)
        (t₂ k _ F₁ J F' (getElem?_extract (getElem?_restore hW hI)) hF₁ hJ hF')

/-- The input window of `initWin` agrees with the coded input everywhere. -/
lemma cellAt_initWin_input (x : List ℕ) (z : ℤ) :
    cellAt ⟨0, [some 0], x.map fun a => some (a + 1)⟩ (z - (1 : ℕ)) = inCell x z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [cellAt_of_neg _ (by omega), List.getD_eq_default _ _ (by simp; omega)]
    simp [inCell, ne_of_lt hz, not_lt_of_gt hz]
  · simp [cellAt, inCell]
  · rw [cellAt_of_nonneg _ (by omega)]
    simp only [Nat.cast_one, Int.pred_toNat, inCell, ne_of_gt hz, ↓reduceIte, hz]
    rcases Nat.lt_or_ge (z.toNat - 1) x.length with h | h
    · rw [List.getD_eq_getElem _ _ (by simp [h]), List.getElem_map, List.getElem?_eq_getElem h,
        Option.map_some]
    · rw [List.getD_eq_default _ _ (by simp [h]), List.getElem?_eq_none h, Option.map_none]

/-- **The windowed simulation computes the universal function**: started from the radius-`t`
windows of the initial configuration, `t` windowed steps give the output and the halting status
after `t` steps. -/
theorem universal_eq_sim (d : Desc) (x : List ℕ) (t : ℕ) :
    universal (d, x, t) = ((sim d t (extract t (initWin d x))).out,
      (sim d t (extract t (initWin d x))).win.state.isNone) := by
  have hagr (k : ℕ) (W : Tape) (F : ATape) (hW : (extract t (initWin d x)).tapes[k]? = some W)
      (hF : (view x (init d))[k]? = some F) : Agr t W F := by
    rcases k with _ | k
    · simp only [extract, initWin, view, List.map_cons, List.getElem?_cons_zero,
        Option.some.injEq] at hW hF
      subst hW hF
      exact Agr.cut fun z _ _ => cellAt_initWin_input x z
    · simp only [extract, initWin, view, init, List.map_cons, List.map_replicate,
        List.getElem?_cons_succ] at hW hF
      obtain rfl := List.eq_of_mem_replicate (List.mem_of_getElem? hW)
      obtain rfl := List.eq_of_mem_replicate (List.mem_of_getElem? hF)
      exact Agr.cut fun _ _ _ => rfl
  obtain ⟨o, q, -, -⟩ := sim_spec d x t (init d) (extract t (initWin d x)) rfl
    (by simp [extract, initWin, view, init]) hagr
  exact Prod.ext o.symm (congrArg Option.isNone q.symm)

private lemma agr_block (x : List ℕ) (n : ℕ) (c : SCfg) (inW : Tape) (ws : List Tape)
    (hin_agr : ∀ i : ℤ, -(n : ℤ) ≤ i → i ≤ n → cellAt inW i = inCell x (c.inputPos + i))
    (hws_agr : ∀ (k : ℕ) W t, ws[k]? = some W → c.workTapes[k]? = some t →
      ∀ z : ℤ, cellAt W z = cellAt t z) :
    ∀ (k : ℕ) W F, (⟨c.state, inW :: ws.map (cut n)⟩ : Win).tapes[k]? = some W →
      (view x c)[k]? = some F → Agr n W F := by
  intro k W F hW hF
  rcases k with _ | k
  · simp only [view, List.getElem?_cons_zero, Option.some.injEq] at hW hF
    subst hW hF
    intro z h1 h2
    have := hin_agr (z - c.inputPos) (by omega) (by omega)
    simpa only [add_sub_cancel] using this
  · simp only [view, List.getElem?_cons_succ, List.getElem?_map, Option.map_eq_some_iff] at hW hF
    obtain ⟨W₀, hW₀, rfl⟩ := hW
    obtain ⟨t₀, ht₀, rfl⟩ := hF
    exact Agr.cut fun z _ _ => hws_agr k W₀ t₀ hW₀ ht₀ (z - t₀.head)

private lemma sim_block_work_tr (d : Desc) (x : List ℕ) (n : ℕ) (c : SCfg) (inW : Tape)
    (ws : List Tape) (hws_len : ws.length = c.workTapes.length)
    (htr : ∀ (k : ℕ) W F W' F', (⟨c.state, inW :: ws.map (cut n)⟩ : Win).tapes[k]? = some W →
      (view x c)[k]? = some F → (sim d n ⟨c.state, inW :: ws.map (cut n)⟩).win.tapes[k]? = some W' →
      (view x (run d x n c).1)[k]? = some F' → Tr n W F W' F')
    {k : ℕ} {W t : Tape}
    (hW : (List.zipWith (paste n) ws
      (sim d n ⟨c.state, inW :: ws.map (cut n)⟩).win.tapes.tail)[k]? = some W)
    (ht : ((stepOut d x)^[n] (c, [])).1.workTapes[k]? = some t) :
    ∃ W₀ I t₀, ws[k]? = some W₀ ∧
      (sim d n ⟨c.state, inW :: ws.map (cut n)⟩).win.tapes[k + 1]? = some I ∧
      c.workTapes[k]? = some t₀ ∧ paste n W₀ I = W ∧
      Tr n (cut n W₀) (realView t₀) I (realView t) := by
  rw [List.getElem?_zipWith_eq_some] at hW
  obtain ⟨W₀, I, hW₀, hI, rfl⟩ := hW
  have hI' : (sim d n ⟨c.state, inW :: ws.map (cut n)⟩).win.tapes[k + 1]? = some I := by
    simpa only [List.getElem?_tail] using hI
  have ht_len : k < c.workTapes.length := by
    have := (List.getElem?_eq_some_iff.1 hW₀).1
    omega
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, c.workTapes[k]? = some t₀ :=
    ⟨c.workTapes[k], List.getElem?_eq_getElem ht_len⟩
  exact ⟨W₀, I, t₀, hW₀, hI', ht₀, rfl, htr (k + 1) (cut n W₀) (realView t₀) I (realView t)
    (by simp [hW₀]) (by simp [view, ht₀]) hI' (by simp [view, run, ht])⟩

/-- **Block correctness of the windowed simulation.** Starting from any configuration `c`, if `inW`
agrees with the coded input around `c.inputPos` within radius `n` (with at least `n` cells on its
left) and each `ws[k]` agrees with `c.workTapes[k]` at every offset, then `n` windowed steps emit
the same symbols, reach the same state, shift `inW.left.length` by the exact change in `inputPos`,
and after `paste n` recover every work tape cell of `(stepOut d x)^[n] (c, [])`. -/
theorem sim_block_spec (d : Desc) (x : List ℕ) (n : ℕ) (c : SCfg) (inW : Tape) (ws : List Tape)
    (hws_len : ws.length = c.workTapes.length) (hin_left : n ≤ inW.left.length)
    (hin_agr : ∀ i : ℤ, -(n : ℤ) ≤ i → i ≤ n → cellAt inW i = inCell x (c.inputPos + i))
    (hws_agr : ∀ (k : ℕ) W t, ws[k]? = some W → c.workTapes[k]? = some t →
      ∀ z : ℤ, cellAt W z = cellAt t z) :
    let out := (stepOut d x)^[n] (c, [])
    let ⟨⟨q, ws'⟩, emitted⟩ := sim d n ⟨c.state, inW :: ws.map (cut n)⟩
    emitted = out.2 ∧
    q = out.1.state ∧
    ws'.length = c.workTapes.length + 1 ∧
    ((ws'.headD ⟨0, [], []⟩).left.length : ℤ) + c.inputPos =
      inW.left.length + out.1.inputPos ∧
    ∀ (k : ℕ) W t, (List.zipWith (paste n) ws ws'.tail)[k]? = some W →
      out.1.workTapes[k]? = some t → ∀ z : ℤ, cellAt W z = cellAt t z := by
  have hagr := agr_block x n c inW ws hin_agr hws_agr
  obtain ⟨o, q, hlen, htr⟩ := sim_spec d x n c ⟨c.state, inW :: ws.map (cut n)⟩ rfl
    (by simp [view, hws_len]) hagr
  dsimp only
  have hlen' : (sim d n ⟨c.state, inW :: ws.map (cut n)⟩).win.tapes.length =
      c.workTapes.length + 1 := by
    simpa [hws_len] using hlen
  refine ⟨o, q, hlen', ?_, ?_⟩
  · obtain ⟨W', hW'⟩ :
        ∃ W', (sim d n ⟨c.state, inW :: ws.map (cut n)⟩).win.tapes[0]? = some W' := by
      cases h : (sim d n ⟨c.state, inW :: ws.map (cut n)⟩).win.tapes with
      | nil => simp [h] at hlen'
      | cons hd tl => exact ⟨hd, rfl⟩
    have hhd : (sim d n ⟨c.state, inW :: ws.map (cut n)⟩).win.tapes.headD ⟨0, [], []⟩ = W' := by
      cases h : (sim d n ⟨c.state, inW :: ws.map (cut n)⟩).win.tapes with
      | nil => simp [h] at hW'
      | cons hd tl =>
        simp only [h, List.getElem?_cons_zero, Option.some.injEq] at hW'
        subst hW'
        rfl
    rw [hhd]
    exact (htr 0 inW (inCell x, c.inputPos) W' (inCell x, (run d x n c).1.inputPos)
      rfl rfl hW' rfl).left hin_left
  · intro k W t hW ht z
    obtain ⟨W₀, I, t₀, hW₀, _, ht₀, rfl, hT⟩ :=
      sim_block_work_tr d x n c inW ws hws_len htr hW ht
    have hp := (tr_paste hT (lo := t.head + z) (hi := t.head + z)
      (fun u _ _ => hws_agr k W₀ t₀ hW₀ ht₀ (u - t₀.head))).1 (t.head + z) le_rfl le_rfl
    simpa only [realView, add_sub_cancel_left] using hp

/-- A zipper `t` whose cells, relative to an external head coordinate `h`, all lie in `V`. -/
structure CoveredAt (t : Tape) (h : ℤ) (V : Set ℤ) : Prop where
  /-- Every cell stored in `t.left` lies at an address in `V`. -/
  left : ∀ k < t.left.length, h - 1 - k ∈ V
  /-- Every cell stored in `t.right` lies at an address in `V`. -/
  right : ∀ k < t.right.length, h + k ∈ V

private lemma coveredAt_cut {r : ℕ} {t : Tape} {h : ℤ} {V : Set ℤ} (ht : CoveredAt t h V) :
    CoveredAt (cut r t) h V :=
  ⟨fun k hk => ht.left k (by simp only [cut, List.length_take] at hk; omega),
   fun k hk => ht.right k (by simp only [cut, List.length_take] at hk; omega)⟩

private lemma coveredAt_apply {t : Tape} {h : ℤ} {V : Set ℤ} (ht : CoveredAt t h V) (hh : h ∈ V)
    (a : Option (Option ℕ) × SignType) (ha : h + a.2 ∈ V) :
    CoveredAt (t.apply a) (h + a.2) V := by
  obtain ⟨hl, hr⟩ := ht
  obtain ⟨w, m⟩ := a
  have hw : CoveredAt (w.elim t t.write) h V := by
    rcases w with _ | o
    · exact ⟨hl, hr⟩
    · refine ⟨hl, fun k hk => ?_⟩
      simp only [Option.elim, Tape.write, List.length_cons, List.length_tail] at hk ⊢
      rcases k with _ | k
      · simpa using hh
      · exact hr (k + 1) (by omega)
  obtain ⟨hl', hr'⟩ := hw
  simp only [Tape.apply]
  generalize w.elim t t.write = u at *
  rcases m with _ | _ | _
  · simpa [Tape.move, SignType.zero_eq_zero] using ⟨hl', hr'⟩
  · have hm : ((SignType.neg : SignType) : ℤ) = -1 := by simp [SignType.neg_eq_neg_one]
    rw [hm] at ha ⊢
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · simp only [Tape.move, List.length_tail] at hk
      have := hl' (k + 1) (by omega)
      convert this using 1; omega
    · simp only [Tape.move, List.length_cons] at hk
      rcases k with _ | k
      · convert ha using 1; omega
      · have := hr' k (by omega)
        convert this using 1; omega
  · have hm : ((SignType.pos : SignType) : ℤ) = 1 := by simp [SignType.pos_eq_one]
    rw [hm] at ha ⊢
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · simp only [Tape.move, List.length_cons] at hk
      rcases k with _ | k
      · convert hh using 1; omega
      · have := hl' k (by omega)
        convert this using 1; omega
    · simp only [Tape.move, List.length_tail] at hk
      have := hr' (k + 1) (by omega)
      convert this using 1; omega

private lemma coveredAt_paste {r : ℕ} {O I : Tape} {F F' : ATape} {V : Set ℤ}
    (hT : Tr r (cut r O) F I F') (hO : CoveredAt O F.2 V) (hI : CoveredAt I F'.2 V) :
    CoveredAt (paste r O I) F'.2 V := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · simp only [paste, List.length_append, List.length_drop] at hk
    by_cases hki : k < I.left.length
    · exact hI.left k hki
    · have hrO : r ≤ O.left.length := by omega
      have hlen := hT.left (by simp [cut, hrO])
      simp only [cut, List.length_take, Nat.min_eq_left hrO] at hlen
      have := hO.left (r + (k - I.left.length)) (by omega)
      convert this using 1; omega
  · simp only [paste, List.length_append, List.length_drop] at hk
    by_cases hki : k < I.right.length
    · exact hI.right k hki
    · have hrO : r + 1 ≤ O.right.length := by omega
      have hlen := hT.right (by simp [cut, hrO])
      simp only [cut, List.length_take, Nat.min_eq_left hrO] at hlen
      have := hO.right (r + 1 + (k - I.right.length)) (by omega)
      convert this using 1; omega

private theorem sim_covered (d : Desc) (x : List ℕ) (n : ℕ) (V : ℕ → Set ℤ) :
    ∀ (c : SCfg) (w : Win), w.state = c.state → w.tapes.length = (view x c).length →
    (∀ (k : ℕ) W F, w.tapes[k]? = some W → (view x c)[k]? = some F → Agr n W F) →
    (∀ (k : ℕ) W t, w.tapes[k + 1]? = some W → c.workTapes[k]? = some t →
      CoveredAt W t.head (V k)) →
    (∀ j ≤ n, ∀ (k : ℕ) t, (run d x j c).1.workTapes[k]? = some t → t.head ∈ V k) →
    ∀ (k : ℕ) W' t', (sim d n w).win.tapes[k + 1]? = some W' →
      (run d x n c).1.workTapes[k]? = some t' → CoveredAt W' t'.head (V k) := by
  intro c w
  revert c
  fun_induction sim d n w with
  | case1 w =>
    intro c _ _ _ hcov _ k W' t' hW' ht'
    exact hcov k W' t' hW' ht'
  | case2 w =>
    obtain ⟨st, _ | ⟨i, ws⟩⟩ := w <;> rintro ⟨q, p, ts⟩ (rfl : st = q) hlen hagr hcov hvis
    · simp [view] at hlen
    obtain ⟨_, _, hread, hreads⟩ := wstep_reads_eq x st p i ws ts hlen hagr
    intro k W' t' hW' ht'
    simp only [wstep_eq, hreads, hread, inSym_inCell, List.getElem?_cons_succ,
      getElem?_applyTapes, Option.map_eq_some_iff] at hW'
    obtain ⟨W₀, hW₀, rfl⟩ := hW'
    simp only [run, Function.iterate_one, stepOut, step_eq_stepWith, stepWith_eq,
      getElem?_applyTapes, Option.map_eq_some_iff] at ht'
    obtain ⟨t₀, ht₀, rfl⟩ := ht'
    have hhead : (t₀.apply ((act d st (inputSymbol x p) (ts.map Tape.read)).workTapes.getD k
        (none, .zero))).head = t₀.head +
        ((act d st (inputSymbol x p) (ts.map Tape.read)).workTapes.getD k (none, .zero)).2 :=
      Tape.head_apply t₀ _
    rw [hhead]
    refine coveredAt_apply (hcov k W₀ t₀ (by simpa using hW₀) ht₀)
      (hvis 0 (Nat.zero_le 1) k t₀ ht₀) _ ?_
    rw [← hhead]
    exact hvis 1 le_rfl k _ (by
      simp [run, stepOut, step_eq_stepWith, stepWith_eq, getElem?_applyTapes, ht₀])
  | case3 n w r₁ w₁ r₂ ih₁ ih₂ =>
    intro c hq hlen hagr hcov hvis
    have hrs : firstHalf (n + 2) + (n + 2) / 2 = n + 2 := by simp only [firstHalf]; omega
    dsimp only [Nat.succ_eq_add_one, Nat.add_assoc] at hagr hvis ⊢
    simp only [r₂, w₁, r₁] at ih₂ ⊢
    clear r₂ w₁ r₁
    generalize firstHalf (n + 2) = r at hrs ih₁ ih₂ ⊢
    generalize (n + 2) / 2 = s at hrs ih₂ ⊢
    have hagr₁ : ∀ (k : ℕ) W F, (extract r w).tapes[k]? = some W → (view x c)[k]? = some F →
        Agr r W F := fun k W F hW hF => by
      obtain ⟨W₀, hW₀, rfl⟩ := Option.map_eq_some_iff.1 (by simpa [extract] using hW)
      exact ((hagr k W₀ F hW₀ hF).mono (by omega)).cut
    obtain ⟨_, q₁, l₁, t₁⟩ :=
      sim_spec d x r c (extract r w) hq (by simpa [extract] using hlen) hagr₁
    have hcov₁ := ih₁ c hq (by simpa [extract] using hlen) hagr₁
      (fun k W t hW ht => by
        obtain ⟨W₀, hW₀, rfl⟩ := Option.map_eq_some_iff.1 (by simpa [extract] using hW)
        exact coveredAt_cut (hcov k W₀ t hW₀ ht))
      (fun j hj => hvis j (by omega))
    have hcov_w1 : ∀ (k : ℕ) W t, (restore r w (sim d r (extract r w)).win).tapes[k + 1]? = some W →
        (run d x r c).1.workTapes[k]? = some t → CoveredAt W t.head (V k) := by
      intro k W t hW ht
      simp only [restore, List.getElem?_zipWith_eq_some] at hW
      obtain ⟨W₀, I, hW₀, hI, rfl⟩ := hW
      have hlen_c : (run d x r c).1.workTapes.length = c.workTapes.length := length_workTapes_run ..
      obtain ⟨t₀, ht₀⟩ := exists_getElem?_of_length hlen_c.symm ht
      have hT := t₁ (k + 1) (cut r W₀) (realView t₀) I (realView t)
        (getElem?_extract hW₀) (by simp [view, ht₀]) hI (by simp [view, ht])
      exact coveredAt_paste hT (hcov k W₀ t₀ hW₀ ht₀) (hcov₁ k I t hI ht)
    have hle : ∀ r w, (extract r w).tapes.length = w.tapes.length := by simp [extract]
    have hlen₁ : (extract s (restore r w (sim d r (extract r w)).win)).tapes.length =
        (view x (run d x r c).1).length := by
      simp only [hle, restore, List.length_zipWith, l₁, length_view_run]; omega
    have hagr₂ : ∀ (k : ℕ) W F₁,
        (extract s (restore r w (sim d r (extract r w)).win)).tapes[k]? = some W →
        (view x (run d x r c).1)[k]? = some F₁ → Agr s W F₁ := fun k W F₁ hW hF₁ => by
      simp only [extract, restore, List.getElem?_map, Option.map_eq_some_iff,
        List.getElem?_zipWith_eq_some] at hW
      obtain ⟨_, ⟨W₀, I, hW₀, hI, rfl⟩, rfl⟩ := hW
      obtain ⟨F, hF⟩ := exists_getElem?_of_length (length_view_run d x r c).symm hF₁
      exact agr_mid hrs (hagr k W₀ F hW₀ hF)
        (t₁ k _ F I F₁ (getElem?_extract hW₀) hF hI hF₁)
    obtain ⟨_, _, _, t₂⟩ := sim_spec d x s (run d x r c).1
      (extract s (restore r w (sim d r (extract r w)).win)) q₁ hlen₁ hagr₂
    have hcov₂ := ih₂ (run d x r c).1 q₁ hlen₁ hagr₂
      (fun k W t hW ht => by
        obtain ⟨W₀, hW₀, rfl⟩ := Option.map_eq_some_iff.1 (by simpa [extract] using hW)
        exact coveredAt_cut (hcov_w1 k W₀ t hW₀ ht))
      (fun j hj k t ht => by
        have hrun : (run d x (r + j) c).1 = (run d x j (run d x r c).1).1 := by rw [run_add]
        exact hvis (r + j) (by omega) k t (hrun ▸ ht))
    intro k W' t' hW' ht'
    have hrun' : (run d x (r + s) c).1 = (run d x s (run d x r c).1).1 := by rw [run_add]
    rw [← hrs, hrun'] at ht'
    rw [restore, List.getElem?_zipWith_eq_some] at hW'
    obtain ⟨W₁, J, hW₁, hJ, rfl⟩ := hW'
    have hlen_r : (run d x s (run d x r c).1).1.workTapes.length =
        (run d x r c).1.workTapes.length := length_workTapes_run ..
    obtain ⟨t₁', ht₁'⟩ := exists_getElem?_of_length hlen_r.symm ht'
    have hT := t₂ (k + 1) (cut s W₁) (realView t₁') J (realView t')
      (getElem?_extract hW₁) (by simp [view, ht₁']) hJ (by simp [view, ht'])
    exact coveredAt_paste hT (hcov_w1 k W₁ t₁' hW₁ ht₁') (hcov₂ k J t' hJ ht')

/-- **Space preservation of a windowed block step.** If each starting tape `ws[k]` is covered by
`V k` relative to `c.workTapes[k].head`, and every work-head position during the `n`-step run
stays in `V k`, then every pasted work tape stays covered by `V k`. -/
theorem sim_block_covered (d : Desc) (x : List ℕ) (n : ℕ) (V : ℕ → Set ℤ) (c : SCfg)
    (inW : Tape) (ws : List Tape)
    (hws_len : ws.length = c.workTapes.length)
    (hin_agr : ∀ i : ℤ, -(n : ℤ) ≤ i → i ≤ n → cellAt inW i = inCell x (c.inputPos + i))
    (hws_agr : ∀ (k : ℕ) W t, ws[k]? = some W → c.workTapes[k]? = some t →
      ∀ z : ℤ, cellAt W z = cellAt t z)
    (hcov : ∀ (k : ℕ) W t, ws[k]? = some W → c.workTapes[k]? = some t → CoveredAt W t.head (V k))
    (hvis : ∀ j ≤ n, ∀ (k : ℕ) t, ((stepOut d x)^[j] (c, [])).1.workTapes[k]? = some t →
      t.head ∈ V k) :
    let out := (stepOut d x)^[n] (c, [])
    let ⟨⟨_, ws'⟩, _⟩ := sim d n ⟨c.state, inW :: ws.map (cut n)⟩
    ∀ (k : ℕ) W t, (List.zipWith (paste n) ws ws'.tail)[k]? = some W →
      out.1.workTapes[k]? = some t → CoveredAt W t.head (V k) := by
  have hagr := agr_block x n c inW ws hin_agr hws_agr
  obtain ⟨_, _, _, htr⟩ := sim_spec d x n c ⟨c.state, inW :: ws.map (cut n)⟩ rfl
    (by simp [view, hws_len]) hagr
  have hcov_sim := sim_covered d x n V c ⟨c.state, inW :: ws.map (cut n)⟩ rfl
    (by simp [view, hws_len]) hagr
    (fun k W t hW ht => by
      simp only [List.getElem?_cons_succ, List.getElem?_map, Option.map_eq_some_iff] at hW
      obtain ⟨W₀, hW₀, rfl⟩ := hW
      exact coveredAt_cut (hcov k W₀ t hW₀ ht))
    hvis
  dsimp only
  intro k W t hW ht
  obtain ⟨W₀, I, t₀, hW₀, hI', ht₀, rfl, hT⟩ :=
    sim_block_work_tr d x n c inW ws hws_len htr hW ht
  exact coveredAt_paste hT (hcov k W₀ t₀ hW₀ ht₀) (hcov_sim k I t hI' ht)

/-! ### Sizes of the windows

Facts about the shapes of the windows, the cells they hold, the state and the emitted symbols, for
the cost analysis of the windowed simulation. -/

private lemma getElem?_restore_eq_some {r k : ℕ} {o i : Win} {W' : Tape} :
    (restore r o i).tapes[k]? = some W' ↔
      ∃ W I, o.tapes[k]? = some W ∧ i.tapes[k]? = some I ∧ paste r W I = W' :=
  List.getElem?_zipWith_eq_some

private lemma act_cases (d : Desc) (q a : Option ℕ) (rs : List (Option ℕ)) :
    act d q a rs = ⟨.zero, [], none, none⟩ ∨ ∃ e ∈ d.table, act d q a rs = e.2 := by
  rcases q with _ | q
  · exact Or.inl rfl
  · simp only [act]
    split
    · exact Or.inl rfl
    · exact Or.inr ⟨_, List.mem_of_find?_eq_some ‹_›, rfl⟩

/-- The windowed simulation keeps the number of windows. -/
theorem length_sim (d : Desc) (n : ℕ) (w : Win) :
    (sim d n w).win.tapes.length = w.tapes.length := by
  fun_induction sim d n w with
  | case1 => rfl -- 0 steps
  | case2 w => -- 1 step: `wstep`
    obtain ⟨q, _ | ⟨i, ws⟩⟩ := w
    · rfl
    · simp [wstep_eq, length_applyTapes_eq]
  | case3 n w r₁ w₁ r₂ ih₁ ih₂ => -- n + 2 steps: first half, then second half
    have hle : ∀ r w, (extract r w).tapes.length = w.tapes.length := by simp [extract]
    simp only [r₂, w₁, r₁, length_restore, ih₁, ih₂, hle]; omega

private lemma length_apply_le (t : Tape) (a : Option (Option ℕ) × SignType) :
    (t.apply a).left.length ≤ t.left.length + 1 ∧
      (t.apply a).right.length ≤ max t.right.length 1 + 1 := by
  obtain ⟨_ | o, _ | _ | _⟩ := a <;> simp [Tape.apply, Tape.move, Tape.write] <;> omega

/-- In `n` windowed steps, each window grows by at most `n` cells on each side, where the right
list, which holds the cell under the head, counts as at least one cell. -/
theorem length_sim_le (d : Desc) (n : ℕ) (w : Win) {k : ℕ} {W W' : Tape}
    (hW : w.tapes[k]? = some W) (hW' : (sim d n w).win.tapes[k]? = some W') :
    W'.left.length ≤ W.left.length + n ∧ W'.right.length ≤ max W.right.length 1 + n := by
  fun_induction sim d n w generalizing k W W' with
  | case1 w => -- 0 steps
    obtain rfl := Option.some.inj (hW.symm.trans hW')
    omega
  | case2 w => -- 1 step: `wstep`
    obtain ⟨q, _ | ⟨i, ws⟩⟩ := w
    · simp at hW
    rw [wstep_eq] at hW'
    rcases k with _ | k
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hW hW'
      subst hW hW'
      unfold moveIn
      split_ifs <;>
        first | omega | exact length_apply_le _ (none, .pos) | exact length_apply_le _ (none, .neg)
    · simp only [List.getElem?_cons_succ] at hW
      simp only [List.getElem?_cons_succ, getElem?_applyTapes, hW, Option.map_some,
        Option.some.injEq] at hW'
      exact hW' ▸ length_apply_le W _
  | case3 n w r₁ w₁ r₂ ih₁ ih₂ => -- n + 2 steps: first half, then second half
    obtain ⟨P, J, hP, hJ, rfl⟩ := getElem?_restore_eq_some.mp hW'
    obtain ⟨W₀, I, hW₀, hI, rfl⟩ := getElem?_restore_eq_some.mp hP
    obtain rfl := Option.some.inj (hW.symm.trans hW₀)
    have h₁ := ih₁ (getElem?_extract hW) hI
    have h₂ := ih₂ (getElem?_extract (getElem?_restore hW hI)) hJ
    simp only [cut, paste, firstHalf, List.length_append, List.length_drop,
      List.length_take] at h₁ h₂ ⊢
    omega

/-- All cells of the window `t` satisfy `S`. -/
private def Cells (S : Option ℕ → Prop) (t : Tape) : Prop := ∀ o ∈ t.left ++ t.right, S o

private lemma cells_move {S : Option ℕ → Prop} (h0 : S none) {t : Tape} (h : Cells S t)
    (m : SignType) : Cells S (t.move m) := by
  have hl : ∀ o ∈ t.left, S o := fun o ho => h o (List.mem_append_left _ ho)
  have hr : ∀ o ∈ t.right, S o := fun o ho => h o (List.mem_append_right _ ho)
  have hd : ∀ l : List (Option ℕ), (∀ o ∈ l, S o) → S (l.headD none)
    | [], _ => h0
    | a :: _, hl' => hl' a List.mem_cons_self
  intro o ho
  rcases m with _ | _ | _
  · exact h o ho
  · simp only [Tape.move, List.mem_append, List.mem_cons] at ho
    exact ho.elim (fun h' => hl o (List.mem_of_mem_tail h'))
      (·.elim (· ▸ hd _ hl) (hr o))
  · simp only [Tape.move, List.mem_append, List.mem_cons] at ho
    exact ho.elim (·.elim (· ▸ hd _ hr) (hl o))
      (fun h' => hr o (List.mem_of_mem_tail h'))

private lemma cells_apply {S : Option ℕ → Prop} (h0 : S none) {t : Tape} (h : Cells S t)
    {a : Option (Option ℕ) × SignType} (ha : ∀ o, a.1 = some o → S o) : Cells S (t.apply a) := by
  obtain ⟨_ | o, m⟩ := a
  · exact cells_move h0 h m
  · change Cells S ((t.write o).move m)
    refine cells_move h0 (fun o' ho' => ?_) m
    simp only [Tape.write, List.mem_append, List.mem_cons] at ho'
    rcases ho' with ho' | rfl | ho'
    · exact h o' (List.mem_append_left _ ho')
    · exact ha _ rfl
    · exact h o' (List.mem_append_right _ (List.mem_of_mem_tail ho'))

private lemma cells_applyTapes {S : Option ℕ → Prop} (h0 : S none) {ts : List Tape}
    (h : ∀ t ∈ ts, Cells S t) {as : List (Option (Option ℕ) × SignType)}
    (ha : ∀ a ∈ as, ∀ o, a.1 = some o → S o) : ∀ t ∈ applyTapes ts as, Cells S t := by
  induction ts generalizing as with
  | nil => simp [Universal.applyTapes]
  | cons t ts ih =>
    cases as with
    | nil => simpa [Universal.applyTapes] using h
    | cons a as =>
      simp only [Universal.applyTapes, List.mem_cons, forall_eq_or_imp] at h ha ⊢
      exact ⟨cells_apply h0 h.1 ha.1, ih h.2 ha.2⟩

private lemma cells_cut {S : Option ℕ → Prop} {t : Tape} (h : Cells S t) (r : ℕ) :
    Cells S (cut r t) := fun o ho =>
  h o (List.mem_append.2 ((List.mem_append.1 ho).imp List.mem_of_mem_take List.mem_of_mem_take))

private lemma cells_paste {S : Option ℕ → Prop} {O I : Tape} (hO : Cells S O) (hI : Cells S I)
    (r : ℕ) : Cells S (paste r O I) := fun o ho => by
  simp only [Windowed.paste, List.mem_append] at ho
  rcases ho with (ho | ho) | (ho | ho)
  · exact hI o (List.mem_append_left _ ho)
  · exact hO o (List.mem_append_left _ (List.mem_of_mem_drop ho))
  · exact hI o (List.mem_append_right _ ho)
  · exact hO o (List.mem_append_right _ (List.mem_of_mem_drop ho))

/-- **The cells of the windows** after the windowed simulation come from the windows before it or
are written by a transition: a property of cells that holds for the blank, for every symbol
written by a transition and for all cells of the windows before, holds for all cells after. -/
theorem sim_cells (d : Desc) (S : Option ℕ → Prop) (h0 : S none)
    (htable : ∀ e ∈ d.table, ∀ a ∈ e.2.workTapes, ∀ o, a.1 = some o → S o) (n : ℕ) (w : Win)
    (hw : ∀ W ∈ w.tapes, ∀ o ∈ W.left ++ W.right, S o) :
    ∀ W ∈ (sim d n w).win.tapes, ∀ o ∈ W.left ++ W.right, S o := by
  change ∀ W ∈ (sim d n w).win.tapes, Cells S W
  change ∀ W ∈ w.tapes, Cells S W at hw
  fun_induction sim d n w with
  | case1 => exact hw -- 0 steps
  | case2 w => -- 1 step: `wstep`
    obtain ⟨q, _ | ⟨i, ws⟩⟩ := w
    · exact hw
    rw [wstep_eq]
    simp only [List.mem_cons, forall_eq_or_imp] at hw ⊢
    refine ⟨?_, cells_applyTapes h0 hw.2 ?_⟩
    · unfold moveIn
      split_ifs <;> first | exact hw.1 | exact cells_move h0 hw.1 _
    · rcases act_cases d q (inSym i.read) (ws.map Tape.read) with h | ⟨e, he, h⟩ <;> rw [h]
      · simp
      · exact htable e he
  | case3 n w r₁ w₁ r₂ ih₁ ih₂ => -- n + 2 steps: first half, then second half
    have hr : ∀ r w, (∀ W ∈ w.tapes, Cells S W) → ∀ W ∈ (extract r w).tapes, Cells S W :=
      fun r w hw => List.forall_mem_map.2 fun W hW => cells_cut (hw W hW) r
    have hp : ∀ r o i, (∀ W ∈ o.tapes, Cells S W) → (∀ W ∈ i.tapes, Cells S W) →
        ∀ W ∈ (restore r o i).tapes, Cells S W := fun r o i ho hi W hW => by
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hW
      obtain ⟨O, I, hO, hI, rfl⟩ := getElem?_restore_eq_some.1 hk
      exact cells_paste (ho O (List.mem_of_getElem? hO)) (hi I (List.mem_of_getElem? hI)) r
    have h₁ : ∀ W ∈ w₁.tapes, Cells S W := hp _ w _ hw (ih₁ (hr _ w hw))
    exact hp _ _ _ h₁ (ih₂ (hr _ _ h₁))

/-- The state after the windowed simulation is the state before it, the halting state, or the next
state of a transition. -/
theorem sim_state (d : Desc) (T : Option ℕ → Prop) (h0 : T none)
    (htable : ∀ e ∈ d.table, T e.2.state) (n : ℕ) (w : Win) (hw : T w.state) :
    T (sim d n w).win.state := by
  fun_induction sim d n w with
  | case1 => exact hw -- 0 steps
  | case2 w => -- 1 step: `wstep`
    obtain ⟨q, _ | ⟨i, ws⟩⟩ := w
    · exact hw
    rw [wstep_eq]
    rcases act_cases d q (inSym i.read) (ws.map Tape.read) with h | ⟨e, he, h⟩ <;> rw [h]
    · exact h0
    · exact htable e he
  | case3 n w r₁ w₁ r₂ ih₁ ih₂ => exact ih₂ (ih₁ hw) -- n + 2 steps: first half, then second half

/-- Every symbol emitted by the windowed simulation is the output of a transition. -/
theorem sim_output (d : Desc) (n : ℕ) (w : Win) :
    ∀ o ∈ (sim d n w).out, ∃ e ∈ d.table, e.2.output = some o := by
  fun_induction sim d n w with
  | case1 => simp -- 0 steps
  | case2 w => -- 1 step: `wstep`
    obtain ⟨q, _ | ⟨i, ws⟩⟩ := w
    · simp [wstep]
    rw [wstep_eq]
    rcases act_cases d q (inSym i.read) (ws.map Tape.read) with h | ⟨e, he, h⟩ <;> rw [h]
    · simp
    · exact fun o ho => ⟨e, he, by simpa using ho⟩
  | case3 n w r₁ w₁ r₂ ih₁ ih₂ => -- n + 2 steps: first half, then second half
    exact fun o ho => (List.mem_append.1 ho).elim (ih₁ o) (ih₂ o)

end Turing.MultiTapeTM.Universal.Windowed
