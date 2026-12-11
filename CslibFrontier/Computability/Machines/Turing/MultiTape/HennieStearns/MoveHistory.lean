/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.HennieStearns.Cost
public import CslibFrontier.Computability.Machines.Turing.MultiTape.TapeLemmas

/-!
# A work head's move history and visited space

Removing stationary steps leaves the signed displacement of the head unchanged. Translating the
remaining walk by the head's starting position gives visited source cells, which bound the size
of each triggered zone.
-/

public section

namespace Turing.MultiTapeTM.HennieStearns

variable {k : ℕ} {Symbol State : Type}

/-- Append the direction of a transition to a head's history when the head moves. -/
@[expose] def recordMove (p : List Side) (m : SignType) : List Side :=
  if m ≠ 0 then p ++ [Side.ofSign m] else p

/-- The chronological nonstationary moves of work head `i` in the first `n` source steps from `c₀`.
The halting transition contributes its movement. Later steps leave the history fixed. -/
@[expose] noncomputable def moveHistory (tm : MultiTapeTM k Symbol State)
    {x : List Symbol} (c₀ : Cfg k Symbol State x) : ℕ → Fin k → List Side
  | 0, _ => []
  | n + 1, i =>
    let c := tm.runFrom c₀ n
    let prev := moveHistory tm c₀ n i
    match c.state with
    | none => prev
    | some q =>
      let m := ((tm.tr q c.inputSymbol c.workTapeSymbols).workTapes i).2
      recordMove prev m

variable (tm : MultiTapeTM k Symbol State) {x : List Symbol} (c₀ : Cfg k Symbol State x)

theorem moveHistory_prefix_succ (n : ℕ) (i : Fin k) :
    moveHistory tm c₀ n i <+: moveHistory tm c₀ (n + 1) i := by
  rw [moveHistory]
  dsimp only
  split
  · exact List.prefix_refl _
  · unfold recordMove
    split <;> first | exact List.prefix_append _ _ | exact List.prefix_refl _

theorem length_moveHistory_le (n : ℕ) (i : Fin k) : (moveHistory tm c₀ n i).length ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [moveHistory]
    dsimp only
    split
    · omega
    · unfold recordMove
      split
      · simp only [List.length_append, List.length_singleton]; omega
      · omega

/-- The recorded moves give the head's signed displacement from its starting position. -/
theorem displacement_moveHistory (n : ℕ) (i : Fin k) :
    Side.displacement (moveHistory tm c₀ n i) =
      (tm.runFrom c₀ n).workTapePos i - c₀.workTapePos i := by
  induction n with
  | zero => exact (sub_self _).symm
  | succ n ih =>
    rw [moveHistory, runFrom_succ]
    dsimp only
    split
    · rename_i h
      simpa only [step_of_halt h] using ih
    · rename_i q h
      rw [step_of_state h]
      change Side.displacement _ = (tm.runFrom c₀ n).workTapePos i + _ - c₀.workTapePos i
      unfold recordMove
      split
      · rename_i hm
        rw [Side.displacement_concat, ih, add_sub_right_comm]
        congr 1
        generalize he : ((tm.tr q _ _).workTapes i).2 = m at hm ⊢
        cases m <;> first | rfl | contradiction
      · rename_i hm
        rw [ih]
        rw [not_ne_iff.mp hm, SignType.coe_zero, add_zero]

private theorem exists_history_of_prefix {p : List Side} (n : ℕ) (i : Fin k)
    (hp : p <+: moveHistory tm c₀ n i) : ∃ j ≤ n, p = moveHistory tm c₀ j i := by
  induction n with
  | zero => exact ⟨0, le_rfl, List.eq_nil_of_prefix_nil hp⟩
  | succ n ih =>
    by_cases h : p.length ≤ (moveHistory tm c₀ n i).length
    · obtain ⟨j, hj, e⟩ := ih (List.prefix_of_prefix_length_le hp (moveHistory_prefix_succ ..) h)
      exact ⟨j, Nat.le_succ_of_le hj, e⟩
    · refine ⟨n + 1, le_rfl, hp.eq_of_length_le ?_⟩
      suffices (moveHistory tm c₀ (n + 1) i).length ≤ (moveHistory tm c₀ n i).length + 1 by omega
      rw [moveHistory]
      dsimp only
      split
      · omega
      · unfold recordMove
        split <;> simp

/-- Every rearrangement needed by a work head fits in a radius bounded by that head's actual
number of visited source cells, even if time is arbitrarily large compared with space. -/
theorem two_pow_trig_le_spaceUsedByTape {Y : ZTrack Symbol} {J : ℕ}
    (hV : Y.Valid J) (hB : Y.Balanced) {n : ℕ} {i : Fin k} {p : List Side}
    (hp : p <+: moveHistory tm c₀ n i) (s : Side) :
    2 ^ ((Y.run J p).trig (J + p.length) s) ≤
      (MultiTapeNTM.RunPath.ofDeterministic tm c₀ n).spaceUsedByTape i := by
  obtain ⟨L, H, hI⟩ := exists_visitedByTapeHead_eq_Icc (tm := tm) c₀ n i
  have hspan (q : List Side) (hq : q <+: p) :
      L - c₀.workTapePos i ≤ Side.displacement q ∧ Side.displacement q ≤ H - c₀.workTapePos i := by
    obtain ⟨j, hj, rfl⟩ := exists_history_of_prefix tm c₀ n i (hq.trans hp)
    rw [displacement_moveHistory]
    have hpos : (tm.runFrom c₀ j).workTapePos i ∈ Finset.Icc L H :=
      hI ▸ MultiTapeNTM.RunPath.mem_visitedByTapeHead_ofDeterministic.mpr ⟨j, hj, rfl⟩
    obtain ⟨hL, hH⟩ := Finset.mem_Icc.mp hpos
    exact ⟨sub_le_sub_right hL _, sub_le_sub_right hH _⟩
  have hnonempty := hspan p List.prefix_rfl
  have h := ZTrack.two_pow_trig_le_span hV hB p s hspan
  unfold MultiTapeNTM.RunPath.spaceUsedByTape
  rw [hI, Int.card_Icc]
  omega

end Turing.MultiTapeTM.HennieStearns
