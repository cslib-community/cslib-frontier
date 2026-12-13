/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.CopyBlock
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.CountedMotion
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapes
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Sequential
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.RunsBetween
import Mathlib.Tactic.FinCases

/-!
# Native transfer and motion of fixed-width tape cells

Tape `2` holds a reusable width template. A transfer copies tape `0` into tape `1` and returns
every head to its own start. A shift moves tape `0` by a signed multiple of the width and leaves
the other heads at their starts. Neither operation uses the machine's input or output.
-/

public section

namespace Turing.MultiTapeTM.Universal.WorkCell

variable {input : List Bool}

/-- A nonblank width template between two blank boundary cells. Exterior cells are arbitrary. -/
structure WidthAt (tape : ℤ → Option Bool) (start : ℤ) (w : ℕ) : Prop where
  before : tape (start - 1) = none
  inside : ∀ j < w, tape (start + j) ≠ none
  after : tape (start + w) = none

/-- A unary word at the origin is a reusable width template. -/
theorem WidthAt.unary (w : ℕ) : WidthAt (tapeOfList (List.replicate w true)) 0 w := by
  constructor
  · exact (tapeOfList_eq_none_iff _ _).mpr (Or.inl (by decide))
  · intro j hj hn
    have := (tapeOfList_eq_none_iff _ _).mp hn
    simp_all
  · exact (tapeOfList_eq_none_iff _ _).mpr (Or.inr (by simp))

private def edge (s : SignType) (i : Fin 3) : SignType := if i = 2 then s else 0

private def backwardStride (d : Fin 3 → SignType) (i : Fin 3) : SignType :=
  if i = 2 then -1 else d i

/-- Rewind the width tape by one block, moving each data head by the block width times
its stride. The width tape is tape `2`. -/
def backward (d : Fin 3 → SignType) : MultiTapeTM 3 Bool Bool :=
  countedMotion 2 (edge (-1)) (backwardStride d) (edge 1)

private def forward : MultiTapeTM 3 Bool Bool :=
  countedMotion 2 0 (edge 1) 0

private theorem backwardMarkers (d : Fin 3 → SignType) (c : Cfg 3 Bool Unit input)
    {w : ℕ} (hw : WidthAt (c.workTapes 2) (c.workTapePos 2 - w) w) :
    (∀ j < w, c.workTapes 2 (CountedMotion.position (edge (-1)) (backwardStride d) c 2 j) ≠ none) ∧
      c.workTapes 2 (CountedMotion.position (edge (-1)) (backwardStride d) c 2 w) = none := by
  simp only [CountedMotion.position, edge, backwardStride, ↓reduceIte, SignType.coe_neg_one,
    mul_neg, mul_one]
  constructor
  · intro j hj
    convert hw.inside (w - 1 - j) (by omega) using 2
    omega
  · convert hw.before using 1
    congr 1
    omega

private theorem forwardMarkers (c : Cfg 3 Bool Unit input) {w : ℕ}
    (hw : WidthAt (c.workTapes 2) (c.workTapePos 2) w) :
    (∀ j < w, c.workTapes 2 (CountedMotion.position 0 (edge 1) c 2 j) ≠ none) ∧
      c.workTapes 2 (CountedMotion.position 0 (edge 1) c 2 w) = none := by
  simpa [CountedMotion.position, edge] using And.intro hw.inside hw.after

private def rewound (d : Fin 3 → SignType) (c : Cfg 3 Bool Unit input) (w : ℕ) :
    Cfg 3 Bool Unit input :=
  { c with workTapePos := fun i =>
      if i = 2 then c.workTapePos i - w else c.workTapePos i + w * (d i : ℤ) }

private def backwardCells (d : Fin 3 → SignType) (c : Cfg 3 Bool Unit input) (w : ℕ) (i : Fin 3) :
    Finset ℤ :=
  if i = 2 then Finset.Icc (c.workTapePos i - w - 1) (c.workTapePos i) else
    Finset.uIcc (c.workTapePos i) (c.workTapePos i + w * (d i : ℤ))

private theorem backwardSpec (d : Fin 3 → SignType) (c : Cfg 3 Bool Unit input) (w : ℕ)
    (hw : WidthAt (c.workTapes 2) (c.workTapePos 2 - w) w) :
    let tm := backward d
    tm.runFrom (c.withState (some tm.q₀)) (w + 2) = (rewound d c w).withState none ∧
      tm.HaltsAt (c.withState (some tm.q₀)) (w + 2) ∧
      ∀ n i, (tm.runFrom (c.withState (some tm.q₀)) n).workTapePos i ∈ backwardCells d c w i := by
  obtain ⟨hn, he⟩ := backwardMarkers d c hw
  obtain ⟨hr, hh⟩ := CountedMotion.run 2 _ _ _ c w hn he
  refine ⟨hr.trans ?_, hh, ?_⟩
  · refine Cfg.ext rfl rfl rfl (funext fun i => ?_) rfl
    by_cases hi : i = 2 <;>
      simp [CountedMotion.finish, CountedMotion.position, rewound, backwardStride, edge, hi]
    omega
  · intro n i
    rcases CountedMotion.workTapePos_runFrom 2 _ _ _ c w hn he n i with
      h | ⟨j, hj, h⟩ | h <;>
      change ((countedMotion 2 _ _ _).runFrom (c.withState (some false)) n).workTapePos i ∈ _ <;>
      rw [h] <;> by_cases hi : i = 2
    all_goals cases hd : d i <;>
      simp [backwardCells, CountedMotion.finish, CountedMotion.position, edge, backwardStride,
        hi, hd] <;> omega

/-- Starting at the right boundary of a width template, the rewind halts after `w + 2`
steps and changes only the head positions. -/
theorem backward_run (d : Fin 3 → SignType) (c : Cfg 3 Bool Unit input) (w : ℕ)
    (hw : WidthAt (c.workTapes 2) (c.workTapePos 2 - w) w) :
    let tm := backward d
    tm.runFrom (c.withState (some tm.q₀)) (w + 2) =
      ({ c with workTapePos := fun i =>
          if i = 2 then c.workTapePos i - w else c.workTapePos i + w * (d i : ℤ)
      }).withState (none : Option Bool) ∧
      tm.HaltsAt (c.withState (some tm.q₀)) (w + 2) := by
  obtain ⟨hr, hh, _⟩ := backwardSpec d c w hw
  exact ⟨hr, hh⟩

/-- Copy a block from tape `0` to tape `1`, restoring all three heads. -/
noncomputable def transfer : MultiTapeTM 3 Bool (Unit ⊕ Bool) :=
  (copyBlock false false).seq (backward fun _ => -1)

private def shiftStride (d : SignType) (i : Fin 3) : SignType := if i = 0 then d else 0

/-- Move the head on tape `0` by one logical cell in direction `d`. -/
noncomputable def shift (d : SignType) : MultiTapeTM 3 Bool (Bool ⊕ Bool) :=
  forward.seq (backward (shiftStride d))

/-- The destination tape receives the width-sized source block. Every other tape and every
head is unchanged. -/
@[expose] def transferred (c : Cfg 3 Bool Unit input) (w : ℕ) : Cfg 3 Bool Unit input :=
  { c with workTapes := Function.update c.workTapes 1 (CopyBlock.writeBlock
      (c.workTapes 1) (c.workTapePos 1) (fun j => c.workTapes 0 (c.workTapePos 0 + j)) w) }

/-- The new position of head `0` after one width-sized logical move. -/
@[expose] def shifted (c : Cfg 3 Bool Unit input) (w : ℕ) (d : SignType) : Cfg 3 Bool Unit input :=
  { c with workTapePos := Function.update c.workTapePos 0 (c.workTapePos 0 + w * (d : ℤ)) }

/-- An exact halting run with each work-tape head confined to its stated local interval. -/
structure BlockRun {State : Type} (tm : MultiTapeTM 3 Bool State) (c f : Cfg 3 Bool Unit input)
    (time : ℕ) (cells : Fin 3 → Finset ℤ) : Prop where
  reaches : tm.runFrom (c.withState (some tm.q₀)) time = f.withState none
  haltsAt : tm.HaltsAt (c.withState (some tm.q₀)) time
  confined : ∀ i,
    (MultiTapeNTM.RunPath.ofDeterministic tm (c.withState (some tm.q₀)) time).visitedByTapeHead i ⊆
      cells i

private theorem compose {S₀ S₁ : Type} {a : MultiTapeTM 3 Bool S₀} {b : MultiTapeTM 3 Bool S₁}
    {c m f : Cfg 3 Bool Unit input} {u v : ℕ} {cells : Fin 3 → Finset ℤ}
    (ha : a.runFrom (c.withState (some a.q₀)) u = m.withState none)
    (hu : a.HaltsAt (c.withState (some a.q₀)) u)
    (hb : b.runFrom (m.withState (some b.q₀)) v = f.withState none)
    (hv : b.HaltsAt (m.withState (some b.q₀)) v)
    (hs : ∀ n i, (a.runFrom (c.withState (some a.q₀)) n).workTapePos i ∈ cells i)
    (ht : ∀ n i, (b.runFrom (m.withState (some b.q₀)) n).workTapePos i ∈ cells i) :
    BlockRun (a.seq b) c f (u + v) cells := by
  have hstart : c.withState (some (a.seq b).q₀) =
      (c.withState (some a.q₀)).mapState (handOver b.q₀) := rfl
  constructor
  · rw [hstart, hu.runFrom_seq, ha]
    change (b.runFrom (m.withState (some b.q₀)) v).mapState _ = _
    rw [hb]
    rfl
  · rw [hstart]
    exact hu.seq (by rw [ha]; exact hv)
  · intro i
    apply (a.seq b).visitedByTapeHead_subset
    intro n _
    rw [hstart]
    exact withState_runFrom_seq (P := fun cfg => cfg.workTapePos i ∈ cells i) ha rfl
      (fun j _ => hs j i) (fun j => ht j i) n

/-- A head stays in its certified interval even after the machine halts. -/
theorem BlockRun.workTapePos_mem {S : Type} {tm : MultiTapeTM 3 Bool S}
    {c f : Cfg 3 Bool Unit input} {time : ℕ} {cells : Fin 3 → Finset ℤ}
    (h : BlockRun tm c f time cells) (n : ℕ) (i : Fin 3) :
    (tm.runFrom (c.withState (some tm.q₀)) n).workTapePos i ∈ cells i := by
  apply h.confined i
  apply MultiTapeNTM.RunPath.mem_visitedByTapeHead_ofDeterministic.mpr
  rcases le_total n time with hn | hn
  · exact ⟨n, hn, rfl⟩
  · exact ⟨time, le_rfl, congrArg (·.workTapePos i) (h.haltsAt.runFrom_eq hn).symm⟩

/-- Sequential block runs add their exact times and visit only the union of their intervals. -/
theorem BlockRun.seq {S₀ S₁ : Type} {a : MultiTapeTM 3 Bool S₀} {b : MultiTapeTM 3 Bool S₁}
    {c m f : Cfg 3 Bool Unit input} {u v : ℕ} {cells₀ cells₁ : Fin 3 → Finset ℤ}
    (ha : BlockRun a c m u cells₀) (hb : BlockRun b m f v cells₁) :
    BlockRun (a.seq b) c f (u + v) (fun i => cells₀ i ∪ cells₁ i) :=
  compose ha.reaches ha.haltsAt hb.reaches hb.haltsAt
    (fun n i => Finset.mem_union_left _ (ha.workTapePos_mem n i))
    (fun n i => Finset.mem_union_right _ (hb.workTapePos_mem n i))

/-- A transfer scans the block on each data tape and both boundaries on the width tape. -/
@[expose] def transferCells (c : Cfg 3 Bool Unit input) (w : ℕ) (i : Fin 3) : Finset ℤ :=
  Finset.Icc (c.workTapePos i - (if i = 2 then 1 else 0)) (c.workTapePos i + w)

/-- A shift visits the segment between data-head positions and both boundaries of the template. -/
@[expose] def shiftCells (c : Cfg 3 Bool Unit input) (w : ℕ) (d : SignType) (i : Fin 3) :
    Finset ℤ :=
  if i = 2 then Finset.Icc (c.workTapePos i - 1) (c.workTapePos i + w) else
    Finset.uIcc (c.workTapePos i) ((shifted c w d).workTapePos i)

/-- Transfer visits only the source and destination blocks with their right boundaries, and
the template including both boundary blanks. The first halting time is exactly `2 * w + 3`. -/
theorem transfer_run (c : Cfg 3 Bool Unit input) (w : ℕ)
    (hw : WidthAt (c.workTapes 2) (c.workTapePos 2) w) :
    BlockRun transfer c (transferred c w) (2 * w + 3) (transferCells c w) := by
  unfold transferCells
  let init := c.withState (some ())
  let m := CopyBlock.finish false init w false
  have ha := CopyBlock.runFrom_copyBlock false init w rfl hw.inside hw.after false
  have hu := CopyBlock.haltsAt_copyBlock false init w rfl hw.inside hw.after false
  have hw' : WidthAt (m.workTapes 2) (m.workTapePos 2 - w) w := by
    simpa [m, init, CopyBlock.finish, CopyBlock.progress, CopyBlock.tapes, Cfg.withState] using hw
  obtain ⟨hb, hv, hm⟩ := backwardSpec (fun _ => -1) m w hw'
  rw [show 2 * w + 3 = w + 1 + (w + 2) by omega]
  refine compose (a := copyBlock false false) (b := backward fun _ => -1) (m := m) ha hu
    (hb.trans ?_) hv ?_ ?_
  · refine Cfg.ext rfl rfl (funext fun i => ?_) (funext fun i => ?_) rfl
    · fin_cases i <;> simp [rewound, m, init, transferred, CopyBlock.finish, CopyBlock.progress,
        CopyBlock.tapes, Function.update, Cfg.withState]
    · fin_cases i <;> simp [rewound, m, init, transferred, CopyBlock.finish, CopyBlock.progress,
        Cfg.withState]
  · intro n i
    change ((copyBlock false false).runFrom init n).workTapePos i ∈ _
    rw [CopyBlock.workTapePos_runFrom false init w rfl hw.inside hw.after n i false]
    simp only [Finset.mem_Icc]
    change c.workTapePos i - _ ≤ c.workTapePos i + _ ∧ c.workTapePos i + _ ≤ _
    split <;> constructor <;> omega
  · intro n i
    have h := hm n i
    by_cases hi : i = 2 <;>
      simpa [backwardCells, hi, m, init, CopyBlock.finish, CopyBlock.progress,
        Finset.mem_uIcc, Finset.mem_Icc] using h

/-- Shifting visits the interval between the two signed physical addresses on tape `0`, fixes
the scratch head on tape `1`, and scans both boundary blanks of the template. -/
theorem shift_run (c : Cfg 3 Bool Unit input) (w : ℕ) (d : SignType)
    (hw : WidthAt (c.workTapes 2) (c.workTapePos 2) w) :
    BlockRun (shift d) c (shifted c w d) (2 * w + 4) (shiftCells c w d) := by
  unfold shiftCells
  let m := CountedMotion.finish 0 (edge 1) 0 c w
  obtain ⟨hn, he⟩ := forwardMarkers c hw
  obtain ⟨ha, hu⟩ := CountedMotion.run 2 0 (edge 1) 0 c w hn he
  have hw' : WidthAt (m.workTapes 2) (m.workTapePos 2 - w) w := by
    simpa [m, CountedMotion.finish, CountedMotion.position, edge] using hw
  obtain ⟨hb, hv, hm⟩ := backwardSpec (shiftStride d) m w hw'
  rw [show 2 * w + 4 = w + 2 + (w + 2) by omega]
  refine compose (a := forward) (b := backward (shiftStride d)) (m := m) ha hu
    (hb.trans ?_) hv ?_ ?_
  · refine Cfg.ext rfl rfl rfl (funext fun i => ?_) rfl
    fin_cases i <;> simp [rewound, m, shifted, CountedMotion.finish, CountedMotion.position,
      edge, shiftStride, Function.update]
  · intro n i
    rcases CountedMotion.workTapePos_runFrom 2 0 (edge 1) 0 c w hn he n i with
      h | ⟨j, hj, h⟩ | h <;>
      change ((countedMotion 2 _ _ _).runFrom (c.withState (some false)) n).workTapePos i ∈ _ <;>
      rw [h] <;> fin_cases i <;>
      simp [CountedMotion.finish, CountedMotion.position, edge, shifted, Function.update] <;> omega
  · intro n i
    have h := hm n i
    fin_cases i <;> simpa [backwardCells, shiftStride, shifted, Function.update, m,
      CountedMotion.finish, CountedMotion.position, edge] using h

/-- Use a width template to move any selected tape head. The template is on `e 2`,
the head to move is `e 0`, and all other tapes and heads are preserved. -/
theorem shift_extendTapes_run {K : ℕ} (e : Fin 3 ↪ Fin K) (c : Cfg K Bool Unit input)
    (w : ℕ) (d : SignType) (hw : WidthAt (c.workTapes (e 2)) (c.workTapePos (e 2)) w) :
    let tm := (shift d).extendTapes e
    tm.runFrom (c.withState (some tm.q₀)) (2 * w + 4) =
      ({ c with
        workTapePos := Function.update c.workTapePos (e 0)
          (c.workTapePos (e 0) + w * (d : ℤ)) }).withState none := by
  let view := viewCfg e c
  have h := (RunsBetween.of_runFrom (shift_run view w d hw).reaches).extendTapes e
  have he : embed e (shifted view w d) c.workTapes c.workTapePos =
      { c with
        workTapePos := Function.update c.workTapePos (e 0)
          (c.workTapePos (e 0) + w * (d : ℤ)) } := by
    have hkeep : (shifted view w d).workTapes = view.workTapes := rfl
    refine Cfg.ext rfl rfl ?_ (funext fun i => ?_) rfl
    · rw [show (embed e (shifted view w d) c.workTapes c.workTapePos).workTapes =
          (embed e view c.workTapes c.workTapePos).workTapes from by
            simp only [embed, hkeep], embed_viewCfg]
    · by_cases hi : i ∈ Set.range e
      · obtain ⟨j, rfl⟩ := hi
        rw [embed_workTapePos_embed]
        by_cases hj : j = 0
        · subst j
          simp [shifted, view, viewCfg]
        · simp [shifted, view, viewCfg, Function.update_of_ne hj,
            Function.update_of_ne (e.injective.ne hj)]
      · simp [embed, partialInv_eq_none e hi, Function.update_of_ne (fun h => hi ⟨0, h.symm⟩)]
  rw [he] at h
  exact h.1

end Turing.MultiTapeTM.Universal.WorkCell
