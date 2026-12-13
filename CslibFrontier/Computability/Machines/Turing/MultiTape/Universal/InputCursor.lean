/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InputHead
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.UnaryCursor

/-!
# The universal interpreter's physical input cursor

In a description followed by framed unary symbols, store a simulated head position on the
read-only input tape itself. The last data bit of the description and its delimiter are both
false. They represent the simulated left blank and first input position. Subsequent false
separators precede each symbol and the final blank. The run of true bits to the left of every
input separator is even, except immediately before the simulated left blank.
-/

@[expose] public section

namespace Turing.MultiTapeTM.Universal

/-- Input of an unclocked interpreter: a framed description, followed by the concatenated frames
of the unary input symbols. -/
abbrev eCursorInput := encProd eDesc (encList encUnary)

/-- Physical separator representing a logical input position. The extra zero-length unary token
stands between the left blank and the first input position. -/
def physicalInputPos (d : Desc) (x : List ℕ) (p : ℕ) : ℕ :=
  2 * descLen d + (encList encUnary ((0 :: x).take p)).length

private theorem final_false (pre : List Bool) {α : Type} (enc : α ↪ List Bool) (xs : List α) :
    ∃ u, pre ++ [false] ++ encList enc xs = u ++ [false] := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨pre, by simp⟩
  | append_singleton xs a _ =>
    exact ⟨pre ++ [false] ++ encList enc xs ++ (enc a).flatMap (fun b => [true, b]), by
      simp [delimit_eq, List.append_assoc]⟩

private theorem trailing_trues (s : List Bool) :
    ∃ u n, false :: s = u ++ false :: List.replicate n true := by
  induction s using List.reverseRecOn with
  | nil => exact ⟨[], 0, rfl⟩
  | append_singleton s b h =>
    cases b with
    | false => exact ⟨false :: s, 0, by simp⟩
    | true =>
      obtain ⟨u, n, h⟩ := h
      refine ⟨u, n + 1, ?_⟩
      simpa [List.replicate_succ', List.append_assoc] using congrArg (· ++ [true]) h

private theorem description_tail (d : Desc) :
    ∃ u n, delimit (eDesc d) =
      u ++ false :: (List.replicate (2 * n + 1) true ++ [false, false]) := by
  let f := fun b : Bool => [true, b]
  obtain ⟨v, hv⟩ := final_false ((encUnary d.q₀).flatMap f) (encProd eKey eAct) d.table
  have hdesc : eDesc d = (encUnary d.tapes).flatMap f ++ false :: (v ++ [false]) := by
    simp only [eDesc_apply, encProd_apply, delimit_eq]
    simpa [f, List.append_assoc] using congrArg ((encUnary d.tapes).flatMap f ++ false :: ·) hv
  obtain ⟨u, n, h⟩ := trailing_trues v
  let a := (encUnary d.tapes).flatMap f ++ u
  have hraw : eDesc d = a ++ false :: (List.replicate n true ++ [false]) := by
    rw [hdesc]
    simpa [a, List.append_assoc] using congrArg
      (fun z => (encUnary d.tapes).flatMap f ++ z ++ [false]) h
  have hd : (List.replicate n true).flatMap f = List.replicate (2 * n) true := by
    have he := delimit_replicate_true n
    simpa only [delimit_eq, List.append_cancel_right_eq, f] using he
  refine ⟨a.flatMap f ++ [true], n, ?_⟩
  rw [hraw, delimit_eq]
  change (a ++ false :: (List.replicate n true ++ [false])).flatMap f ++ [false] = _
  simp [List.flatMap_append, hd, f, List.replicate_succ', List.append_assoc]

private theorem input_layout (d : Desc) (x : List ℕ) :
    ∃ pre n, let stub := pre ++ false :: (List.replicate (2 * n + 1) true ++ [false])
      stub.length = 2 * descLen d ∧ eCursorInput (d, x) = stub ++ encList encUnary (0 :: x) := by
  obtain ⟨pre, n, h⟩ := description_tail d
  refine ⟨pre, n, ?_, ?_⟩
  · have hl := congrArg List.length h
    simp only [length_delimit, List.length_append, List.length_cons, List.length_nil,
      List.length_replicate] at *
    change _ = 2 * (eDesc d).length
    omega
  · rw [encProd_apply, h, encList_cons]
    change _ = _ ++ ([false] ++ encList encUnary x)
    simp [List.append_assoc]

/-- Every represented separator is a valid cell of the physical read-only input. -/
theorem physicalInputPos_lt (d : Desc) (x : List ℕ) (j : ℕ) :
    physicalInputPos d x j < (eCursorInput (d, x)).length + 2 := by
  obtain ⟨pre, n, hlen, hbits⟩ := input_layout d x
  let y := 0 :: x
  have hprefix : (encList encUnary (y.take j)).length ≤ (encList encUnary y).length := by
    conv_rhs => rw [← List.take_append_drop j y, encList_append, List.length_append]
    omega
  rw [hbits, List.length_append, hlen]
  change 2 * descLen d + (encList encUnary (y.take j)).length < 2 * descLen d +
    (encList encUnary y).length + 2
  omega

/-- The gap to the next physical separator is the doubled unary code of the current token.
The dummy token at the simulated left blank has value zero. -/
theorem physicalInputPos_token (d : Desc) (x : List ℕ) (j : ℕ) (hj : j < (0 :: x).length) :
    let a := (0 :: x)[j]
    ∃ pre post, eCursorInput (d, x) =
        pre ++ false :: (List.replicate (2 * a) true ++ false :: post) ∧
      physicalInputPos d x j = pre.length + 1 ∧
      physicalInputPos d x (j + 1) = pre.length + 1 + 2 * a + 1 := by
  obtain ⟨guard, n, hlen, hbits⟩ := input_layout d x
  let y := 0 :: x
  let base := guard ++ false :: List.replicate (2 * n + 1) true
  have hb : base.length + 1 = 2 * descLen d := by
    simpa [base, Nat.add_assoc] using hlen
  obtain ⟨pre, hpre⟩ := final_false base encUnary (y.take j)
  have hleft : physicalInputPos d x j = pre.length + 1 := by
    have := congrArg List.length hpre
    simp only [List.length_append, List.length_singleton] at this
    simpa [physicalInputPos, y, ← hb] using this
  have hframe : delimit (encUnary y[j]) = List.replicate (2 * y[j]) true ++ [false] :=
    delimit_replicate_true _
  refine ⟨pre, encList encUnary (y.drop (j + 1)), ?_, hleft, ?_⟩
  · have hx : eCursorInput (d, x) = (base ++ [false]) ++ encList encUnary y := by
      simpa [base, y, List.append_assoc] using hbits
    rw [hx]
    conv_lhs => rw [← List.take_append_drop j y, encList_append, List.drop_eq_getElem_cons hj,
      encList_cons, hframe, ← List.append_assoc, hpre]
    simp [y, List.append_assoc]
  · unfold physicalInputPos at *
    change 2 * descLen d + (encList encUnary (y.take (j + 1))).length = _
    rw [← List.take_concat_get' y j hj, encList_append, Cslib.Encoding.encList_singleton, hframe]
    simp only [List.length_append, List.length_replicate, List.length_singleton]
    change 2 * descLen d + (encList encUnary (y.take j)).length = _ at hleft
    dsimp only [y] at *
    omega

/-- The logical right blank sits on the final false separator of the entire input. -/
theorem physicalInputPos_end (d : Desc) (x : List ℕ) :
    ∃ pre, eCursorInput (d, x) = pre ++ [false] ∧
      physicalInputPos d x (x.length + 1) = pre.length + 1 := by
  obtain ⟨guard, n, hlen, hbits⟩ := input_layout d x
  let base := guard ++ false :: List.replicate (2 * n + 1) true
  obtain ⟨pre, hpre⟩ := final_false base encUnary (0 :: x)
  have he : eCursorInput (d, x) = pre ++ [false] := by
    rw [hbits, ← hpre]; simp [base, List.append_assoc]
  have hp : physicalInputPos d x (x.length + 1) = pre.length + 1 := by
    have hl := congrArg List.length hpre
    simp only [List.length_append, List.length_singleton] at hl
    simp only [base, List.length_append, List.length_cons, List.length_replicate] at hl
    simp only [List.length_append, List.length_cons, List.length_nil,
      List.length_replicate] at hlen
    change 2 * descLen d + (encList encUnary ((0 :: x).take (0 :: x).length)).length = _
    rw [List.take_length]
    omega
  exact ⟨pre, he, hp⟩

/-- A physical clock for a unary cursor command. A rightward scan crosses the current token.
A leftward scan or a stationary parity probe may also retrace its path. At the left blank this
path lies in the framed description. -/
def unaryCursorTime (d : Desc) (x : List ℕ) (j : ℕ) (m : SignType) : ℕ :=
  if m = 1 then 2 * (inputSymbol x j).getD 0 + 2
  else if j = 0 then 4 * descLen d
  else 4 * (inputSymbol x (j - 1)).getD 0 + 3

private theorem token_eq_inputSymbol (x : List ℕ) (j : ℕ) (hj : j < (0 :: x).length) :
    (0 :: x)[j] = (inputSymbol x j).getD 0 := by
  cases j with
  | zero => rfl
  | succ j =>
    have h : j < x.length := by simpa using hj
    simp [inputSymbol, List.head?_drop, List.getElem?_eq_getElem h]

/-- The physical cursor executes the simulated head motion on every valid position of a
description-first input. Both blanks clamp in the correct direction. A stationary request
additionally reports the left-end bit needed by the local universal transition. The same native
table works for all descriptions, input lengths, and symbol sizes, using zero work cells. -/
theorem transformsTapesAt_unaryCursor_moveInput (d : Desc) (x : List ℕ) (j : ℕ)
    (hj : j ≤ x.length + 1) (m : SignType) :
    TransformsTapesAt (MultiTapeMachine.unaryCursor m).toTM
      (fun input p _ => input = eCursorInput (d, x) ∧ p.val = physicalInputPos d x j)
      (fun _ _ ws p' ws' e =>
        p'.val = physicalInputPos d x (moveInput j (inputSymbol x j) m) ∧
        ws' = ws ∧ e = (if m = 0 then [decide (j = 0)] else [])) (unaryCursorTime d x j m) 0 := by
  by_cases hm : m = 1
  · subst m
    by_cases h : j < (0 :: x).length
    · let a := (0 :: x)[j]
      obtain ⟨pre, post, he, hleft, hright⟩ := physicalInputPos_token d x j h
      have hm : moveInput j (inputSymbol x j) 1 = j + 1 := by
        by_cases hj₀ : j = 0
        · simp [moveInput, hj₀]
        · have hs := (isSome_inputSymbol x j).mpr ⟨by omega, by simpa using h⟩
          simp [moveInput, hs]
      apply (transformsTapesAt_unaryCursor 1 pre post (2 * a)).imp _ _ _ le_rfl
      · rintro _ p _ ⟨rfl, hp⟩; simp [he, hp, hleft, a]
      · rintro _ _ _ _ _ _ _ ⟨hp, hw, ho⟩; simpa [hm, hright, a] using And.intro hp ⟨hw, ho⟩
      · simp [unaryCursorTime, a, token_eq_inputSymbol]
    · obtain rfl : j = x.length + 1 := by simp at h; omega
      obtain ⟨pre, he, hp⟩ := physicalInputPos_end d x
      have hm : moveInput (x.length + 1) (inputSymbol x (x.length + 1)) 1 = x.length + 1 := by
        simp [moveInput, inputSymbol]
      apply (transformsTapesAt_unaryCursor_end pre).imp _ _ _ le_rfl
      · rintro _ p _ ⟨rfl, h⟩; exact ⟨he, h.trans hp⟩
      · rintro _ p _ _ _ _ ⟨_, h⟩ ⟨rfl, hw, ho⟩; simpa [hm] using And.intro h ⟨hw, ho⟩
      · simp [unaryCursorTime]
  · cases j with
    | zero =>
      obtain ⟨pre, n, hlen, hbits⟩ := input_layout d x
      let post := encList encUnary (0 :: x)
      have he : eCursorInput (d, x) =
          pre ++ false :: (List.replicate (2 * n + 1) true ++ false :: post) := by
        simpa [post, List.append_assoc] using hbits
      simp only [List.length_append, List.length_cons, List.length_nil,
        List.length_replicate] at hlen
      have hp : physicalInputPos d x 0 = pre.length + 1 + (2 * n + 1) + 1 := by
        simp [physicalInputPos]; omega
      apply (transformsTapesAt_unaryCursor m pre post (2 * n + 1)).imp _ _ _ le_rfl
      · rintro _ p _ ⟨rfl, h⟩; simp [he, h, hp, hm]
      · rintro _ _ _ _ _ _ _ ⟨h, hw, ho⟩
        cases m <;> simp_all [moveInput, Nat.add_mod]
      · simp [unaryCursorTime, hm, Nat.add_mod]; omega
    | succ j =>
      have hj' : j < (0 :: x).length := by simp; omega
      let a := (0 :: x)[j]
      obtain ⟨pre, post, he, hleft, hright⟩ := physicalInputPos_token d x j hj'
      apply (transformsTapesAt_unaryCursor m pre post (2 * a)).imp _ _ _ le_rfl
      · rintro _ p _ ⟨rfl, h⟩; simp [he, h, hright, hm, a]
      · rintro _ _ _ _ _ _ _ ⟨h, hw, ho⟩
        cases m <;> simp_all [moveInput, a]
      · split <;> simp [unaryCursorTime, hm, a, token_eq_inputSymbol] <;> omega

/-- The unary cursor implements every valid simulated input move. -/
theorem exists_time_unaryCursor_moveInput (d : Desc) (x : List ℕ) (j : ℕ)
    (hj : j ≤ x.length + 1) (m : SignType) :
    ∃ time, TransformsTapesAt (MultiTapeMachine.unaryCursor m).toTM
      (fun input p _ => input = eCursorInput (d, x) ∧ p.val = physicalInputPos d x j)
      (fun _ _ ws p' ws' e =>
        p'.val = physicalInputPos d x (moveInput j (inputSymbol x j) m) ∧
        ws' = ws ∧ e = (if m = 0 then [decide (j = 0)] else [])) time 0 :=
  ⟨_, transformsTapesAt_unaryCursor_moveInput d x j hj m⟩

/-- Recover a movement command from the change in the local position field of a universal
transition. The two inputs have values at most two on a valid marker transition. -/
def markerMove (before after : ℕ) : SignType :=
  if after = before + 1 then 1 else if after + 1 = before then -1 else 0

/-- The pending movement for one exact simulated transition, using only the local head marker. -/
def InputCursor.motion (d : Desc) (x : List ℕ) (c : SCfg) : SignType :=
  markerMove c.withInputMarker.inputPos
    (stepWith d c.withInputMarker (inputSymbol x c.inputPos)).1.inputPos

private theorem exists_inputMove (d : Desc) (c : SCfg) (a : Option ℕ) :
    ∃ m : SignType, (stepWith d c a).1.inputPos = moveInput c.inputPos a m := by
  unfold stepWith
  split
  · exact ⟨0, rfl⟩
  · split
    · exact ⟨0, rfl⟩
    · exact ⟨_, rfl⟩

/-- The direction recovered from a local marker implements the actual next input position. -/
theorem moveInput_markerMove (d : Desc) (x : List ℕ) (c : SCfg) :
    moveInput c.inputPos (inputSymbol x c.inputPos) (InputCursor.motion d x c) =
      (step d x c).1.inputPos := by
  let a := inputSymbol x c.inputPos
  let next := stepWith d c.withInputMarker a
  change moveInput c.inputPos a (markerMove (min c.inputPos 1) next.1.inputPos) = _
  obtain ⟨mv, hmv⟩ := exists_inputMove d c.withInputMarker a
  change next.1.inputPos = moveInput (min c.inputPos 1) a mv at hmv
  have hpos : (step d x c).1.inputPos = c.inputPos - 1 + next.1.inputPos := by
    rw [step_eq_stepWith, stepWith_withInputMarker]
  rw [hpos, hmv]
  generalize c.inputPos = p
  cases p <;> cases a <;> cases mv <;> simp [moveInput, markerMove]

/-- Starting at the physical separator of a simulated configuration, the motion computed from
its local marker transition reaches the separator of the actual next configuration. This holds
on every valid configuration, including a halted state and a missing transition. On a stay, the
probe also returns the left-end bit for the next marker. -/
theorem exists_time_unaryCursor_step (d : Desc) (x : List ℕ) (c : SCfg)
    (hc : c.inputPos ≤ x.length + 1) :
    let m := InputCursor.motion d x c
    ∃ time, TransformsTapesAt (MultiTapeMachine.unaryCursor m).toTM
      (fun input p _ => input = eCursorInput (d, x) ∧ p.val = physicalInputPos d x c.inputPos)
      (fun _ _ ws p' ws' e => p'.val = physicalInputPos d x (step d x c).1.inputPos ∧
        ws' = ws ∧ e = (if m = 0 then [decide (c.inputPos = 0)] else [])) time 0 := by
  dsimp only
  rw [← moveInput_markerMove d x c]
  exact exists_time_unaryCursor_moveInput d x c.inputPos hc _

end Turing.MultiTapeTM.Universal
