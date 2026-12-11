/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.HennieStearns.Scan

/-!
# Gathering

The gathering passes of a move at level `j` of the Hennie–Stearns machine: the other side of the
moving track up to zone `j`, with the center (`runFrom_gatherD`), and then its own side
(`runFrom_gatherS`), each onto a list on work tape `1`.
-/

public section

namespace Turing.MultiTapeTM.HennieStearns

variable {k : ℕ} {Symbol State : Type} {input : List (HSym k Symbol)}
  (tm : MultiTapeTM k Symbol State) (q : State) (mv : Fin k → SignType) (i : Fin k)
  (p : Fin (input.length + 2)) (out : List (HSym k Symbol))

/-- What the gathering of side `s` (with the center if `withCenter`) collects from cell `n`. -/
private def gathered (Z : Fin k → ZTrack Symbol) (s : Side) (withCenter : Bool) (n : ℕ) :
    List (Option Symbol) :=
  if n = 0 then (if withCenter then [(Z i).center] else []) else
    ((Z i).zone s (lvl n))[off n]?.toList

/-- Both gatherings collect the zones up to `j`. -/
private lemma flatMap_gathered (Z : Fin k → ZTrack Symbol) {J : ℕ} (hV : (Z i).Valid J) (s : Side)
    (w : Bool) (j : ℕ) :
    (List.range (zs (j + 1))).flatMap (gathered i Z s w) =
      (if w then [(Z i).center] else []) ++ (List.range (j + 1)).flatMap ((Z i).zone s) := by
  exact flatMap_cells (l := (Z i).zone s) (c := if w then [(Z i).center] else []) j
    fun j' _ => hV.zone_length_le s j'

variable {tm q mv i p out}

/-- A step of a gathering pass on a zone cell before the end of the pass. -/
lemma gather_no_stop (Z : Fin k → ZTrack Symbol) {j : ℕ} (n : ℕ) (hn : 1 ≤ n)
    (hnE : n < zs (j + 1)) :
    (decide (zs j < n) && (zoneCell Z (some j) n).start) = false := by
  simp only [zoneCell, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt]
  by_contra h
  simp only [not_or, not_not, not_le] at h
  obtain ⟨h₁, h₂⟩ := h
  have hl := zs_lvl_le hn
  simp only [off] at h₂
  have : j < lvl n := by
    by_contra h'
    have := zs_mono (show lvl n ≤ j by omega)
    omega
  have := zs_mono (show j + 1 ≤ lvl n by omega)
  omega

lemma trig_zoneCell (Z : Fin k → ZTrack Symbol) {j : ℕ} (n : ℕ) (hn : 1 ≤ n) :
    (zoneCell Z (some j) n).trig = decide (n = zs j) := by
  simp only [zoneCell, Option.some.injEq, decide_eq_decide]
  constructor
  · rintro ⟨rfl, h⟩
    have := zs_lvl_le hn
    simp only [off] at h
    omega
  · rintro rfl
    exact ⟨(lvl_zs j).symm, off_zs j⟩

variable (tm q mv i p out) in
/-- Stopping a pass at the end of zone `j` (cell `zs (j + 1)`). -/
lemma step_end_pass (ph : Phase) (nx : Next) (Z : Fin k → ZTrack Symbol) {J j : ℕ}
    (tg : Option ℕ) (B : ℤ → Option (HSym k Symbol)) (pB : ℤ)
    (hstop : ∀ a : Option (ACell k Symbol),
      (∀ c, a = some c → c.center = false ∧ c.start = true) →
      opTr q mv i ph a (readB (B pB)) = act none (-1) none 0 (some (.op q mv i (.back nx)))) :
    (hennieStearns tm).step (C q mv i p out ph (encA Z J tg) B (zs (j + 1)) pB) =
      C q mv i p out (.back nx) (encA Z J tg) B (zs (j + 1) - 1) pB := by
  rw [step_op, readA_encA_nat]
  have h : opTr q mv i ph (aCell Z J tg (zs (j + 1))) (readB (B pB)) =
      act none (-1) none 0 (some (.op q mv i (.back nx))) := by
    apply hstop
    intro c hc
    rcases Nat.lt_or_ge (j + 1) J with hJ | hJ
    · rw [aCell_of_lt (one_le_zs _) (by rw [lvl_zs]; exact hJ)] at hc
      cases hc
      exact ⟨rfl, by simp [zoneCell, off_zs]⟩
    · rw [aCell_of_le (one_le_zs _) (by rw [lvl_zs]; exact hJ)] at hc
      cases hc
  rw [h, act_apply]
  simp only [Option.elim_none]
  congr 1; simp

/-- The destination pass reads the side opposite the move, and the source pass reads its side. -/
private def gatherSide (mv : Fin k → SignType) (i : Fin k) (destination : Bool) : Side :=
  if destination then (srcSide mv i).other else srcSide mv i

private def gatherPhase (destination seen : Bool) : Phase :=
  if destination then .gatherD seen else .gatherS seen

/-- Put the collected symbols in the selected field, keeping the other list on work tape 1. -/
private def gatherTape (destination : Bool) (other collected : List (Option Symbol)) :
    ℤ → Option (HSym k Symbol) :=
  if destination then encB other collected else encB collected other

private def gatherWrite (destination : Bool) (b : BCell Symbol) (v : Option Symbol) :
    BCell Symbol :=
  if destination then { b with d := some v } else { b with s := some v }

private lemma gatherTape_append (destination : Bool) (other collected : List (Option Symbol))
    (v : Option Symbol) :
    Function.update (gatherTape (k := k) destination other collected) ((collected.length : ℤ) + 1)
        (bWrite (gatherWrite destination
          (readB (gatherTape (k := k) destination other collected ((collected.length : ℤ) + 1)))
          v)) =
      gatherTape destination other (collected ++ [v]) := by
  have hpos : 0 < (collected.length : ℤ) + 1 := by lia
  have hnat : ((collected.length : ℤ) + 1).toNat = collected.length + 1 := by lia
  cases destination
  · simpa only [gatherTape, Bool.false_eq_true, ↓reduceIte, gatherWrite, readB_encB_pos _ _ hpos,
      hnat] using encB_update_s (k := k) collected other v
  · simpa only [gatherTape, ↓reduceIte, gatherWrite, readB_encB_pos _ _ hpos, hnat] using
      encB_update_d (k := k) other collected v

/-- A zone cell contributes its symbol when the selected track slot is filled. -/
private lemma opTr_gather_zone (destination seen : Bool) (c : ACell k Symbol)
    (b : BCell Symbol) (hc : c.center = false) (hns : (seen && c.start) = false) :
    opTr q mv i (gatherPhase destination seen) (some c) b =
      match c.part (gatherSide mv i destination) i with
      | none => act none 1 none 0 (some (.op q mv i (gatherPhase destination (seen || c.trig))))
      | some v => act none 1 (some (bWrite (gatherWrite destination b v))) 1
          (some (.op q mv i (gatherPhase destination (seen || c.trig)))) := by
  cases destination <;>
    simp only [gatherSide, gatherPhase, Bool.false_eq_true, ↓reduceIte, opTr, hc, hns]
  · cases c.part (srcSide mv i) i <;> rfl
  · cases c.part (srcSide mv i).other i <;> rfl

variable (tm q mv i p out) in
/-- Both passes scan the zone cells in order. The destination pass also collects the center,
and each pass returns to the state for the next operation. -/
private lemma runFrom_gather_pass (destination : Bool) (other : List (Option Symbol))
    (Z : Fin k → ZTrack Symbol) {J j : ℕ} (hV : (Z i).Valid J) (hj : j < J) :
    let L := (if destination then [(Z i).center] else []) ++
      (List.range (j + 1)).flatMap ((Z i).zone (gatherSide mv i destination))
    (hennieStearns tm).runFrom
        (C q mv i p out (gatherPhase destination false) (encA Z J (some j))
          (gatherTape destination other []) 0 1)
        (zs (j + 1) + 1) =
      C q mv i p out (.back (if destination then .gatherS else .writeS)) (encA Z J (some j))
        (gatherTape destination other L) (zs (j + 1) - 1) (L.length + 1) := by
  dsimp only
  let cell := gathered i Z (gatherSide mv i destination) destination
  let L (t : ℕ) := (List.range t).flatMap cell
  let G (t : ℕ) := C q mv i p out (gatherPhase destination (decide (zs j < t))) (encA Z J (some j))
    (gatherTape destination other (L t)) t ((L t).length + 1)
  have hstep : ∀ t < zs (j + 1), (hennieStearns tm).step (G t) = G (t + 1) := by
    intro t ht
    have hL : L (t + 1) = L t ++ cell t := by
      simp only [L, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    dsimp only [G]
    rw [hL, step_op, readA_encA_nat]
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · -- At the center only the destination pass writes and advances on the collection tape.
      have hseen : decide (zs j < 0 + 1) = false :=
        decide_eq_false (not_lt.2 (one_le_zs j))
      have hc : (centerCell Z).r i = some (Z i).center := rfl
      rw [aCell_zero, hseen]
      cases destination
      · simp only [gatherPhase, Bool.false_eq_true, ↓reduceIte, Nat.not_lt_zero, decide_false, opTr,
          centerCell_center, act_apply, Option.elim_none, cell, gathered, List.append_nil]
        rfl
      · have happend := gatherTape_append (k := k) true other (L 0) (Z i).center
        simp only [gatherWrite, ↓reduceIte] at happend
        rw [show cell 0 = [(Z i).center] by rfl]
        simp only [Nat.not_lt_zero, decide_false, gatherPhase, ↓reduceIte, opTr, centerCell_center,
          hc, act_apply, Option.elim_none, Option.elim_some]
        rw [happend]
        rfl
    · have hl : lvl t < J := (lvl_lt_of_lt_zs ht0 ht).trans_le (Nat.succ_le_of_lt hj)
      have hnext : (decide (zs j < t) || (zoneCell Z (some j) t).trig) =
          decide (zs j < t + 1) := by
        rw [trig_zoneCell Z t ht0, decide_lt_or_eq]
      rw [aCell_of_lt ht0 hl,
        opTr_gather_zone _ _ _ _ (zoneCell_center Z _ _) (gather_no_stop Z t ht0 ht),
        part_zoneCell, hnext]
      simp only [cell, gathered, Nat.ne_of_gt ht0, ↓reduceIte]
      cases ((Z i).zone (gatherSide mv i destination) (lvl t))[off t]?
      · simp only [Option.toList_none, List.append_nil, act_apply, Option.elim_none]
        congr 1
      · simp only [Option.toList_some, act_apply, Option.elim_none, Option.elim_some,
          gatherTape_append, List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
        rfl
  have hrun := runFrom_of_step tm (W := zs (j + 1)) hstep
  simp only [G, L, List.range_zero, List.flatMap_nil, List.length_nil, Nat.cast_zero, zero_add,
    Nat.not_lt_zero, decide_false] at hrun
  rw [runFrom_add, hrun, runFrom_one, flatMap_gathered _ _ hV,
    decide_eq_true (zs_strictMono (Nat.lt_succ_self j))]
  apply step_end_pass
  intro a ha
  cases a with
  | none => cases destination <;> rfl
  | some c =>
    obtain ⟨hc, hs⟩ := ha c rfl
    cases destination <;> simp [gatherPhase, opTr, hc, hs]

variable (tm q mv i p out) in
/-- **Gathering the other side.** From the center, the machine collects the center and the
symbols of the other side of track `i` up to zone `j` onto work tape `1`, and stops at the end of
zone `j`. -/
lemma runFrom_gatherD (Z : Fin k → ZTrack Symbol) {J j : ℕ} (hV : (Z i).Valid J) (hj : j < J) :
    (hennieStearns tm).runFrom
        (C q mv i p out (.gatherD false) (encA Z J (some j)) (encB [] []) 0 1) (zs (j + 1) + 1) =
      C q mv i p out (.back .gatherS) (encA Z J (some j))
        (encB [] ((Z i).center :: (List.range (j + 1)).flatMap ((Z i).zone (srcSide mv i).other)))
        (zs (j + 1) - 1)
        (((Z i).center :: (List.range (j + 1)).flatMap ((Z i).zone (srcSide mv i).other)).length +
          1) :=
  runFrom_gather_pass tm q mv i p out true [] Z hV hj

variable (tm q mv i p out) in
/-- **Gathering the side of the move.** From the center, the machine collects the symbols of the
side of the move of track `i` up to zone `j` onto work tape `1`, and stops at the end of zone
`j`. -/
lemma runFrom_gatherS (Z : Fin k → ZTrack Symbol) {J j : ℕ} (hV : (Z i).Valid J) (hj : j < J)
    (D : List (Option Symbol)) :
    (hennieStearns tm).runFrom
        (C q mv i p out (.gatherS false) (encA Z J (some j)) (encB [] D) 0 1) (zs (j + 1) + 1) =
      C q mv i p out (.back .writeS) (encA Z J (some j))
        (encB ((List.range (j + 1)).flatMap ((Z i).zone (srcSide mv i))) D)
        (zs (j + 1) - 1)
        (((List.range (j + 1)).flatMap ((Z i).zone (srcSide mv i))).length + 1) :=
  runFrom_gather_pass tm q mv i p out false D Z hV hj

end Turing.MultiTapeTM.HennieStearns
