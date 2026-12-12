/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.SourceMotionStack
-- The bounds read the private replay, owner, origin and completion steps of the forward stack.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ForwardTerminal
-- The bounds unfold the private selection steps and the recursion of the terminal motion.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.SourceMotionStack
-- The bounds unfold the direct source entry, which is not exposed.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RecursiveVisit

/-!
# Contour moves keep the cursor in the field

A terminal contour moves a shared cursor through source entries, exact descriptor moves, map
completions and paired moves of lower rows. Each of these moves either keeps the cursor or
returns a point of the field of the replayed row, provided the field contains the vertex set of
the time layers. This file proves that the cursor stays below the field size `P` along the
terminal graph, the recursive paired row motion, the source graph with or without a step guard,
and the replies of the paired children, whenever the fields of the rows involved are at most `P`.

## Main results

* `ActiveTrail.terminalRecursivePairedRowMotion_cursorBelow`: the recursive paired row motion
  keeps the cursor below `P` when every replayed row's field is at most `P` (for rows that start
  in a field of size `P ≥ 2`, `SourceTour.replayRoot_modulus_le`).
* `ActiveTrail.terminalGraphReply_cursor_lt`, `SourceTour.transitionReply_cursor_lt`,
  `SourceTour.transitionReply_guardSteps_cursor_lt`, `pairedReply_cursor_lt`: the contour's
  replies keep the cursor below `P`.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal

variable {m K : ℕ}

/-- Every successful move of the row motion that starts below `P` ends below `P`. -/
def PairedRowMotion.CursorBelow (M : PairedRowMotion m K) (P : ℕ) : Prop :=
  ∀ row dir i x j y, M.move row dir i x = some (j, y) → x < P → y < P

theorem PairedRowMotion.left_cursor_lt {M : PairedRowMotion m K} {P : ℕ} (hM : M.CursorBelow P)
    {row : RowCallData m} {x y : ℕ} {i : Fin K} (h : M.left row x = some (i, y)) (hx : x < P) :
    y < P := by
  obtain ⟨o, -, hm⟩ := Option.bind_eq_some_iff.mp h
  exact hM _ _ _ _ _ _ hm hx

theorem PairedRowMotion.back_cursor_lt {M : PairedRowMotion m K} {P : ℕ} (hM : M.CursorBelow P)
    {row : RowCallData m} {x y : ℕ} {i : Fin K} (h : M.back row i y = some x) (hy : y < P) :
    x < P := by
  obtain ⟨o, -, hm⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨j, z⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp hm
  exact hM _ _ _ _ _ _ (Option.filter_eq_some_iff.mp hf).1 hy

private theorem directSourceEntry_le (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (x : ℕ) :
    (D.directSourceEntry p τ rounds N M d P σ x).2 ≤ x := by
  unfold Desc.directSourceEntry
  split
  · split
    · unfold Desc.copyVisitEntry
      split
      · split
        · exact copyEnter_cursor_le
        · exact le_rfl
      · exact le_rfl
    · exact le_rfl
  · exact le_rfl

private theorem directSourceEntry_lt (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) {x : ℕ}
    (h : (D.directSourceEntry p τ rounds N M d P σ x).1 = true) : x < P := by
  unfold Desc.directSourceEntry at h
  split at h
  · assumption
  · cases h

variable (p : EstimatorParams) (rounds N : ℕ)

/-- A source entry keeps the cursor below `P` if the lower motion does. -/
theorem TerminalFrame.sourceEntry_cursor_lt {M : PairedRowMotion m K} {P : ℕ}
    (hM : M.CursorBelow P) (f : TerminalFrame) (parent : Context m) {x y : ℕ}
    {t : Option (Fin K)} (h : f.sourceEntry p rounds N parent M.left x = some (t, y))
    (hx : x < P) : y < P := by
  unfold TerminalFrame.sourceEntry at h
  obtain ⟨⟨owner, r⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  unfold Desc.sourceEntry at h
  split_ifs at h with hk
  · obtain ⟨row, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨i, z⟩, hf, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact PairedRowMotion.left_cursor_lt hM (Option.filter_eq_some_iff.mp hf).1 hx
  · dsimp only at h
    split_ifs at h
    cases h
    exact (directSourceEntry_le ..).trans_lt hx

/-- A source return keeps the cursor below `P` if the lower motion does and the parent's
field is at most `P`. -/
theorem TerminalFrame.sourceReturn_cursor_lt {M : PairedRowMotion m K} {P : ℕ}
    (hM : M.CursorBelow P) (f : TerminalFrame) (parent : Context m) (hP : parent.modulus ≤ P)
    {x y : ℕ} {t : Option (Fin K)} (h : f.sourceReturn p rounds N parent M.back t y = some x)
    (hy : y < P) : x < P := by
  unfold TerminalFrame.sourceReturn at h
  obtain ⟨⟨owner, r⟩, ho, h⟩ := Option.bind_eq_some_iff.mp h
  have same : owner.modulus = parent.modulus := by
    obtain ⟨-, -, ho⟩ := Option.bind_eq_some_iff.mp ho
    obtain ⟨c, hc, ho⟩ := Option.bind_eq_some_iff.mp ho
    obtain ⟨row, -, ho⟩ := Option.bind_eq_some_iff.mp ho
    cases ho
    unfold TerminalFrame.owner at hc
    obtain ⟨r', -, hc⟩ := Option.bind_eq_some_iff.mp hc
    split at hc
    · cases hc
      rfl
    · cases hc
  dsimp only at h
  unfold Desc.sourceReturn at h
  split_ifs at h with hk hi
  · obtain ⟨i, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨row, -, h⟩ := Option.bind_eq_some_iff.mp h
    exact PairedRowMotion.back_cursor_lt hM (Option.filter_eq_some_iff.mp h).1 hy
  · dsimp only at h
    split_ifs at h with ok
    cases h
    unfold Desc.directSourceReturn at ok ⊢
    dsimp only at ok ⊢
    split_ifs at ok ⊢ with pass
    · exact (directSourceEntry_lt (h := (Bool.and_eq_true_iff.mp pass).1) ..).trans_le
        (same ▸ hP)

namespace SourceTour

open Cslib.Complexity

variable (root : Context m) {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc)
  (a : α) {M : PairedRowMotion m K}

/-- The replay guard keeps a field of size at least two at most `P`. -/
theorem replayRoot_modulus_le (rounds depth : ℕ) {root : Context m} {P : ℕ} (h2 : 2 ≤ P)
    (hP : root.modulus ≤ P) : (replayRoot rounds depth root).modulus ≤ P := by
  unfold replayRoot
  split
  · exact hP
  · exact h2

private theorem terminalTour_step_cursor_lt (hF : F.dim a ≤ root.modulus) {x y : ℕ}
    {k k' : TerminalTour.Node}
    (h : (TerminalTour.graph F a p rounds N root (fun _ => true)).step (x, k) = some (y, k'))
    (hx : x < root.modulus) : y < root.modulus := by
  have bound := TerminalTour.oracle_cursor_lt F a p rounds N root hF hx (some ⟨k, none⟩)
  change (TerminalTour.moveReply (TerminalTour.step F a p rounds N root (x, k)) x).2 < _ at bound
  change TerminalTour.step F a p rounds N root (x, k) = _ at h
  rwa [h] at bound

private theorem terminalTour_pre_cursor_lt (hF : F.dim a ≤ root.modulus) {x y : ℕ}
    {k k' : TerminalTour.Node} {i : TerminalTour.Candidate}
    (h : (TerminalTour.graph F a p rounds N root (fun _ => true)).pre (y, k) i = some (x, k'))
    (hy : y < root.modulus) : x < root.modulus := by
  have bound := TerminalTour.oracle_cursor_lt F a p rounds N root hF hy (some ⟨k, some i⟩)
  change (TerminalTour.moveReply (TerminalTour.pre F a p rounds N root (y, k) i) y).2 < _ at bound
  change TerminalTour.pre F a p rounds N root (y, k) i = _ at h
  rwa [h] at bound

private theorem focus_modulus {o : ExactOrigin} {d : ℕ} {f : TerminalFrame} {owner : Context m}
    (h : focus p rounds N root o d = some (f, owner)) : owner.modulus = root.modulus := by
  obtain ⟨g, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact TerminalFrame.replay_modulus p rounds N root hc

/-- The source graph keeps the cursor in the root's field, given that the field contains the
vertex set and the lower motion keeps the cursor in it. -/
theorem graph_step_cursor_lt (hM : M.CursorBelow root.modulus) (hF : F.dim a ≤ root.modulus)
    {x y : ℕ} {k k' : Node K}
    (h : (graph p rounds N root M.left M.back F a).step (x, k) = some (y, k'))
    (hx : x < root.modulus) : y < root.modulus := by
  change step p rounds N root M.left _ (x, k) = _ at h
  cases k with
  | motion k =>
    obtain ⟨⟨z, b⟩, hz, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact terminalTour_step_cursor_lt p rounds N root F a hF hz hx
  | source o ts =>
    cases ts with
    | nil => cases h
    | cons token older =>
      obtain ⟨z, hz, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      obtain ⟨⟨f, owner⟩, -, hz⟩ := Option.bind_eq_some_iff.mp hz
      obtain ⟨⟨t, w⟩, hw, hz⟩ := Option.bind_eq_some_iff.mp hz
      dsimp only at hz
      split at hz
      · cases hz
        exact TerminalFrame.sourceEntry_cursor_lt p rounds N hM f owner hw hx
      · cases hz

/-- The inverse steps of the source graph keep the cursor in the root's field. -/
theorem graph_pre_cursor_lt (hM : M.CursorBelow root.modulus) (hF : F.dim a ≤ root.modulus)
    {x y : ℕ} {k k' : Node K} {i : Candidate K}
    (h : (graph p rounds N root M.left M.back F a).pre (y, k) i = some (x, k'))
    (hy : y < root.modulus) : x < root.modulus := by
  change pre p rounds N root M.back _ (y, k) i = _ at h
  cases i with
  | motion i =>
    cases k with
    | motion k =>
      obtain ⟨⟨z, b⟩, hz, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      exact terminalTour_pre_cursor_lt p rounds N root F a hF hz hy
    | source => cases h
  | entry i =>
    obtain ⟨⟨o, ts⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z, hz, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    obtain ⟨⟨f, owner⟩, ho, hz⟩ := Option.bind_eq_some_iff.mp hz
    exact TerminalFrame.sourceReturn_cursor_lt p rounds N hM f owner
      (focus_modulus p rounds N root ho).le hz hy

/-- A source-graph reply keeps the cursor in the root's field. -/
theorem transitionReply_cursor_lt (hM : M.CursorBelow root.modulus)
    (hF : F.dim a ≤ root.modulus) (q : Query K) {x : ℕ} (hx : x < root.modulus) :
    (transitionReply (graph p rounds N root M.left M.back F a) q x).2 < root.modulus := by
  rw [transitionReply_def]
  cases q with
  | nop => exact hx
  | step k =>
    dsimp only
    cases h : (graph p rounds N root M.left M.back F a).step (x, k) with
    | none => exact hx
    | some r =>
      obtain ⟨y, l⟩ := r
      exact graph_step_cursor_lt p rounds N root F a hM hF h hx
  | pre k i =>
    dsimp only
    cases h : (graph p rounds N root M.left M.back F a).pre (x, k) i with
    | none => exact hx
    | some r =>
      obtain ⟨y, l⟩ := r
      exact graph_pre_cursor_lt p rounds N root F a hM hF h hx

/-- A reply of the source graph with guarded steps keeps the cursor in the root's field. -/
theorem transitionReply_guardSteps_cursor_lt (hM : M.CursorBelow root.modulus)
    (hF : F.dim a ≤ root.modulus) (accept : ℕ × Node K → Bool) (q : Query K) {x : ℕ}
    (hx : x < root.modulus) :
    (transitionReply ((graph p rounds N root M.left M.back F a).guardSteps accept) q x).2 <
      root.modulus := by
  rw [transitionReply_def]
  cases q with
  | nop => exact hx
  | step k =>
    simp only [Turing.MultiTapeTM.Tour.guardSteps]
    split
    · cases h : (graph p rounds N root M.left M.back F a).step (x, k) with
      | none => exact hx
      | some r =>
        obtain ⟨y, l⟩ := r
        exact graph_step_cursor_lt p rounds N root F a hM hF h hx
    · exact hx
  | pre k i =>
    simp only [Turing.MultiTapeTM.Tour.guardSteps]
    cases h : (graph p rounds N root M.left M.back F a).pre (x, k) i with
    | none => exact hx
    | some r =>
      obtain ⟨y, l⟩ := r
      cases hf : Option.filter accept (some (y, l)) with
      | none => exact hx
      | some r' =>
        cases (Option.filter_eq_some_iff.mp hf).1
        exact graph_pre_cursor_lt p rounds N root F a hM hF h hx

/-- A paired child's reply keeps the cursor below `P` if the row motion does. -/
theorem pairedReply_cursor_lt {P : ℕ} (hM : M.CursorBelow P)
    (prepared : Option (PairedAddress K × PairedReplay m)) (q : ProductVisit.Request K)
    {x : ℕ} (hx : x < P) : (pairedReply p rounds N M prepared q x).2 < P := by
  unfold pairedReply
  cases prepared with
  | none => exact hx
  | some pr =>
    obtain ⟨address, u⟩ := pr
    cases ho : outgoingPort (K := K) u.row with
    | none => simpa [ho] using hx
    | some o =>
      simp only [Option.bind_some, ho, Option.map_some, Option.getD_some]
      cases q with
      | source | midpoint | right => exact hx
      | left =>
        simp only [ProductVisit.oracle]
        cases h : M.move u.row address.forward _ x with
        | none => exact hx
        | some r => exact hM _ _ _ _ _ _ h hx
      | undo token =>
        simp only [ProductVisit.oracle]
        cases h : M.move u.row (!address.forward) token x with
        | none => exact hx
        | some r => exact hM _ _ _ _ _ _ h hx

end SourceTour

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack

namespace ActiveTrail

open Cslib.Complexity Turing.MultiTapeTM

variable {m K : ℕ} (p : EstimatorParams) (rounds N : ℕ) (root : Context m)
  (resolve : Context m → ℕ → Option TerminalFrame) (accept : ℕ × Node K → Bool)
  {motion : PairedRowMotion m K} {P : ℕ}

/-- The recursive-entry steps keep the cursor below `P` if the lower motion does. -/
theorem graph_step_cursor_lt (hM : motion.CursorBelow P) {x y : ℕ} {k k' : State K}
    (h : (graph p rounds N root resolve accept motion).step (x, k) = some (y, k'))
    (hx : x < P) : y < P := by
  change step p rounds N root resolve accept motion.left (x, k) = _ at h
  obtain ⟨owner, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨f, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨token, z⟩, hz, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · cases h
    exact TerminalFrame.sourceEntry_cursor_lt p rounds N hM f owner hz hx
  · cases h

/-- The recursive-entry inverse steps keep the cursor below `P` if the lower motion does and the
root's field is at most `P`. -/
theorem graph_pre_cursor_lt (hM : motion.CursorBelow P) (hP : root.modulus ≤ P) {x y : ℕ}
    {k k' : State K} {i : Option (Fin K)}
    (h : (graph p rounds N root resolve accept motion).pre (y, k) i = some (x, k'))
    (hy : y < P) : x < P := by
  change pre p rounds N root resolve accept motion.back (y, k) i = _ at h
  cases k with
  | start => cases h
  | entered r older =>
    obtain ⟨k'', -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨owner, ho, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
      exact TerminalFrame.sourceReturn_cursor_lt p rounds N hM _ owner
        ((TerminalFrame.replay_modulus p rounds N root ho).trans_le hP) hz hy
    · cases h

variable {α : Type} {e : α ↪ List Bool} (F : PairedTimeLayerFamily e) (a : α)

/-- The terminal graph keeps the cursor below `P` when the root's field is at most `P`, the vertex
set fits in `P` and the lower motion keeps the cursor below `P`. -/
theorem terminalGraph_step_cursor_lt (hM : motion.CursorBelow P) (hP : root.modulus ≤ P)
    (hF : F.dim a ≤ P) {x y : ℕ} {s s' : TerminalState K}
    (h : (terminalGraph p rounds N root resolve accept motion F a).step (x, s) = some (y, s'))
    (hx : x < P) : y < P := by
  change terminalStep p rounds N root resolve accept motion F a (x, s) = _ at h
  cases s with
  | select k =>
    simp only [terminalStep] at h
    cases hs : exactSelection p rounds N root resolve k x with
    | none =>
      rw [hs] at h
      obtain ⟨⟨z, b⟩, hz, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      exact graph_step_cursor_lt p rounds N root resolve accept hM hz hx
    | some f =>
      rw [hs] at h
      cases h
      exact hx
  | exact records leaf =>
    simp only [terminalStep] at h
    cases hm : (origin records leaf).move F a p rounds N root none x with
    | mk q z =>
      rw [hm] at h
      cases q with
      | none => cases h
      | some q =>
        cases h
        exact (ExactOrigin.move_source_target_lt F a p rounds N root hm).2.trans_le hF
  | arrived =>
    simp only [terminalStep] at h
    cases h
    exact hx
  | complete records =>
    cases records with
    | nil => cases h
    | cons r older =>
      simp only [terminalStep, List.map_cons] at h
      obtain ⟨⟨z, b⟩, hz, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      obtain ⟨parent, hp, hn⟩ := Option.bind_eq_some_iff.mp hz
      obtain ⟨w, hw, hw'⟩ := Option.bind_eq_some_iff.mp hn
      cases hw'
      exact (TerminalFrame.popStack_cursor_lt p rounds N root hz).trans_le hP

/-- The inverse steps of the terminal graph keep the cursor below `P` under the same
conditions. -/
theorem terminalGraph_pre_cursor_lt (hM : motion.CursorBelow P) (hP : root.modulus ≤ P)
    (hF : F.dim a ≤ P) {x y : ℕ} {s s' : TerminalState K} {i : TerminalIndex K}
    (h : (terminalGraph p rounds N root resolve accept motion F a).pre (y, s) i = some (x, s'))
    (hy : y < P) : x < P := by
  change terminalPre p rounds N root resolve accept motion F a (y, s) i = _ at h
  rcases s with k | ⟨records, leaf⟩ | ⟨records, leaf, q⟩ | records <;>
    rcases i with port | ⟨_ | f | ⟨f, q'⟩, _ | token⟩ <;>
    simp only [terminalPre, reduceCtorEq] at h
  · obtain ⟨⟨z, b⟩, hz, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact graph_pre_cursor_lt p rounds N root resolve accept hM hP hz hy
  · obtain ⟨k, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
      exact hy
    · cases h
  · cases hm : (origin records leaf).move F a p rounds N root (some q) y with
    | mk o z =>
      rw [hm] at h
      cases o with
      | none => cases h
      | some o =>
        cases h
        exact (ExactOrigin.move_source_target_lt F a p rounds N root
          ((ExactOrigin.move_eq_some_iff F a p rounds N root _).mpr ⟨o, hm⟩)).1.trans_le hF
  all_goals first
    | (cases h; exact hy)
    | (obtain ⟨⟨z, b⟩, hz, he⟩ := Option.map_eq_some_iff.mp h
       cases he
       exact (TerminalFrame.unpopStack_cursor_lt p rounds N root hz).trans_le hP)

/-- A terminal callback keeps the cursor below `P` under the conditions of
`terminalGraph_step_cursor_lt`. -/
theorem terminalGraphReply_cursor_lt (hM : motion.CursorBelow P) (hP : root.modulus ≤ P)
    (hF : F.dim a ≤ P) (q : TerminalRequest K) {x : ℕ} (hx : x < P) :
    (terminalGraphReply p rounds N F a resolve accept motion root q x).2 < P := by
  unfold terminalGraphReply terminalResult
  cases q with
  | idle => exact hx
  | step k =>
    dsimp only
    cases h : (terminalGraph p rounds N root resolve accept motion F a).step (x, k) with
    | none => exact hx
    | some r =>
      obtain ⟨y, l⟩ := r
      exact terminalGraph_step_cursor_lt p rounds N root resolve accept F a hM hP hF h hx
  | back k i =>
    dsimp only
    cases h : (terminalGraph p rounds N root resolve accept motion F a).pre (x, k) i with
    | none => exact hx
    | some r =>
      obtain ⟨y, l⟩ := r
      exact terminalGraph_pre_cursor_lt p rounds N root resolve accept F a hM hP hF h hx

variable (depth : ℕ) (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
  (initial : RowCallData m → Context m)

/-- A row motion made of terminal contours keeps the cursor below `P` if its lower motion does,
the vertex set fits in `P` and every replayed row's field is at most `P`. -/
theorem terminalPairedRowMotion_cursorBelow (hM : motion.CursorBelow P) (hF : F.dim a ≤ P)
    (hP : ∀ row, (replayRoot rounds depth (initial row)).modulus ≤ P) :
    (terminalPairedRowMotion p rounds N depth F a resolve accept motion hN hdepth
      initial).CursorBelow P := by
  intro row dir i x j y h hx
  have run := (terminalPairedRowMotion_eq_some p rounds N depth F a resolve accept motion hN
    hdepth initial row dir i j x y).mp h
  exact (run.congr (Inv := (· < P)) (fun _ q _ _ hs => ⟨rfl,
    terminalGraphReply_cursor_lt p rounds N _ resolve accept F a hM (hP row) hF q hs⟩) hx).2

/-- **The recursive paired row motion keeps the cursor below `P`**, when the vertex set fits in
`P` and every replayed row's field is at most `P`. -/
theorem terminalRecursivePairedRowMotion_cursorBelow
    (accept : Context m → ℕ × Node K → Bool) (hF : F.dim a ≤ P)
    (hP : ∀ row, (replayRoot rounds depth (initial row)).modulus ≤ P) :
    (terminalRecursivePairedRowMotion p rounds N depth F a resolve accept hN hdepth
      initial).CursorBelow P := by
  have below (limit : ℕ) : (terminalMotionBelow p rounds N depth F a resolve accept hN hdepth
      initial limit).CursorBelow P := by
    induction limit using Nat.strong_induction_on with
    | _ limit ih =>
      intro row dir i x j y h hx
      rw [terminalMotionBelow_move] at h
      split at h
      · rename_i hc
        exact terminalPairedRowMotion_cursorBelow p rounds N resolve _ F a depth hN hdepth
          initial (ih row.clock hc.2) hF hP row dir i x j y h hx
      · cases h
  intro row
  exact below (row.clock + 1) row

end ActiveTrail

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack
