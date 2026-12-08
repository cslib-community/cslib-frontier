/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkCell
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WordsCfg

/-!
# Comparing one reported work-tape read

A native machine compares the physical cells on tapes `0` and `1` while the width
template on tape `2` remains nonblank. Its state remembers whether the cells read so far
agree. It can compare a simulated tape cell with a transcript field wherever the two heads
start. The first blank width cell triggers the result.
-/

namespace Turing.MultiTapeTM.Universal.WorkCell

/-- Compare two local blocks under a reusable width template. Each nonblank template
cell advances all three heads. A blank template cell emits the decision and halts. -/
@[expose] public def compareBlock : MultiTapeTM 3 Bool Bool :=
  ofTr true fun equal _ work =>
    if (work 2).isSome then
      { inputTape := 0, workTapes := fun _ => (none, 1)
        output := none, state := some (equal && decide (work 0 = work 1)) }
    else
      { inputTape := 0, workTapes := fun _ => (none, 0), output := some equal, state := none }

variable {input : List Bool}

/-- The two blocks of length `n` from the current data-head positions agree, including
where a block contains physical blanks. -/
@[expose] public def BlocksAgree {S : Type} (c : Cfg 3 Bool S input) (n : ℕ) : Prop :=
  ∀ j : Fin n, c.workTapes 0 (c.workTapePos 0 + (j : ℕ)) =
    c.workTapes 1 (c.workTapePos 1 + (j : ℕ))

public instance {S : Type} (c : Cfg 3 Bool S input) (n : ℕ) :
    Decidable (BlocksAgree c n) := by
  unfold BlocksAgree
  infer_instance

private theorem blocksAgree_succ (c : Cfg 3 Bool Unit input) (n : ℕ) :
    BlocksAgree c (n + 1) ↔ BlocksAgree c n ∧
      c.workTapes 0 (c.workTapePos 0 + n) = c.workTapes 1 (c.workTapePos 1 + n) := by
  simp only [BlocksAgree, Fin.forall_fin_succ', Fin.val_castSucc, Fin.val_last]

private def progress (c : Cfg 3 Bool Unit input) (n : ℕ) : Cfg 3 Bool Bool input :=
  { c with state := some (decide (BlocksAgree c n))
           workTapePos := fun i => c.workTapePos i + n }

private theorem runFrom_progress (c : Cfg 3 Bool Unit input) (n : ℕ)
    (hcount : ∀ j < n, c.workTapes 2 (c.workTapePos 2 + j) ≠ none) :
    compareBlock.runFrom (c.withState (some compareBlock.q₀)) n = progress c n := by
  induction n with
  | zero =>
    simp [runFrom, compareBlock, progress, BlocksAgree, Cfg.withState]
  | succ n ih =>
    rw [runFrom_succ, ih (fun j hj => hcount j (Nat.lt_succ_of_lt hj)), step_of_state (by rfl)]
    have hit := Option.isSome_iff_ne_none.mpr (hcount n (Nat.lt_succ_self n))
    simp only [compareBlock, tr_ofTr, Cfg.workTapeSymbols, progress, hit, ite_true]
    refine Cfg.ext ?_ (by simp [Action.apply]) (by simp [Action.apply]) ?_
      (by simp [Action.apply])
    · simp [Action.apply, blocksAgree_succ]; rfl
    · funext i
      simp [Action.apply, add_assoc]

/-- Comparing blocks of width `w` takes exactly `w + 1` native transitions. The machine
preserves the input head and work tapes, advances each work head by `w`, and appends the
agreement bit. -/
public theorem compareBlock_run (c : Cfg 3 Bool Unit input) {w : ℕ}
    (hw : WidthAt (c.workTapes 2) (c.workTapePos 2) w) :
    compareBlock.runFrom (c.withState (some compareBlock.q₀)) (w + 1) =
      { c with state := (none : Option Bool)
               workTapePos := fun i => c.workTapePos i + w
               output := c.output ++ [decide (BlocksAgree c w)] } ∧
    compareBlock.HaltsAt (c.withState (some compareBlock.q₀)) (w + 1) := by
  have hr : compareBlock.runFrom (c.withState (some compareBlock.q₀)) (w + 1) =
      { c with state := (none : Option Bool)
               workTapePos := fun i => c.workTapePos i + w
               output := c.output ++ [decide (BlocksAgree c w)] } := by
    rw [runFrom_succ, runFrom_progress c w hw.inside, step_of_state (by rfl)]
    simp [compareBlock, Cfg.workTapeSymbols, progress, hw.after, Action.apply]
  refine ⟨hr, ⟨by rw [hr], ?_⟩⟩
  intro t ht
  rw [runFrom_progress c t (fun j hj => hw.inside j (by omega))]
  simp [Cfg.Halted, progress]

private theorem word_eq_of_cells {w : ℕ} {a b : List Bool}
    (ha : a.length ≤ w) (hb : b.length ≤ w)
    (h : ∀ j : Fin w, tapeOfList a (j.val : ℤ) = tapeOfList b (j.val : ℤ)) : a = b := by
  apply tapeOfList_injective
  funext z
  by_cases hz : 0 ≤ z ∧ z < (w : ℤ)
  · let j : Fin w := ⟨z.toNat, by omega⟩
    have hj : (j.val : ℤ) = z := Int.toNat_of_nonneg hz.1
    rw [← hj]
    exact h j
  · rw [(tapeOfList_eq_none_iff _ _).mpr (by omega),
      (tapeOfList_eq_none_iff _ _).mpr (by omega)]

/-- Comparing a stored word with a template through the template's first blank decides
exact word equality. The stored word can be longer than the template. -/
public theorem blocksAgree_words_iff (c : Cfg 3 Bool Unit input) (a b : List Bool)
    (ha : c.workTapes 0 = tapeOfList a) (hb : c.workTapes 1 = tapeOfList b)
    (pa : c.workTapePos 0 = 0) (pb : c.workTapePos 1 = 0) :
    BlocksAgree c (b.length + 1) ↔ a = b := by
  have he : BlocksAgree c (b.length + 1) ↔ ∀ j : Fin (b.length + 1),
      tapeOfList a (j.val : ℤ) = tapeOfList b (j.val : ℤ) := by
    simp only [BlocksAgree, ha, hb, pa, pb, zero_add]
  rw [he]
  refine ⟨fun h => ?_, fun h j => by rw [h]⟩
  have hblank := (h (Fin.last b.length)).trans
    ((tapeOfList_eq_none_iff _ _).mpr (by simp))
  have hlen := (tapeOfList_eq_none_iff _ _).mp hblank
  exact word_eq_of_cells (by simp only [Fin.val_last] at hlen; omega) (by omega) h

/-- For well-sized symbol words, comparing the local tape blocks checks exactly the equality
of the report and the actual symbol. -/
public theorem blocksAgree_iff (c : Cfg 3 Bool Unit input) {w : ℕ} {actual report : Option ℕ}
    (hc : SymbolAt w (c.workTapes 0) (c.workTapePos 0) actual)
    (hr : SymbolAt w (c.workTapes 1) (c.workTapePos 1) report)
    (ha : (eSym actual).length ≤ w) (hb : (eSym report).length ≤ w) :
    BlocksAgree c w ↔ actual = report := by
  have hoffset (j : Fin w) :
      c.workTapes 0 (c.workTapePos 0 + (j : ℕ)) = tapeOfList (eSym actual) (j : ℕ) ∧
      c.workTapes 1 (c.workTapePos 1 + (j : ℕ)) = tapeOfList (eSym report) (j : ℕ) := by
    have hj : (j : ℕ) < w := j.isLt
    exact ⟨hc _ (by positivity) (by exact_mod_cast hj), hr _ (by positivity) (by exact_mod_cast hj)⟩
  constructor
  · intro h
    exact eSym.injective (word_eq_of_cells ha hb fun j =>
      (hoffset j).1.symm.trans ((h j).trans (hoffset j).2))
  · intro eq j
    rw [(hoffset j).1, (hoffset j).2, eq]

end Turing.MultiTapeTM.Universal.WorkCell
