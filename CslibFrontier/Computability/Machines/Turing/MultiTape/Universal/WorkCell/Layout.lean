/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.CopyBlock

/-!
# A binary tape of fixed-width logical cells

A signed logical address `p` starts at physical address `w * p`. Each block contains an optional
unary symbol followed by physical blanks. Euclidean division gives the same layout on both sides
of the origin. A counted transfer reads one logical symbol into an empty scratch tape, or updates
one logical address while preserving every other block.
-/

public section

namespace Turing.MultiTapeTM.Universal.WorkCell

/-- Represent a tape of optional natural-number symbols in blocks of width `w`. -/
@[expose] def tape (w : ℕ) (T : ℤ → Option ℕ) (z : ℤ) : Option Bool :=
  tapeOfList (eSym (T (z / w))) (z % w)

/-- Each offset of a logical block reads the corresponding cell of its symbol word. -/
theorem tape_at {w : ℕ} (hw : 0 < w) (T : ℤ → Option ℕ) (p j : ℤ)
    (hj : 0 ≤ j) (hjw : j < (w : ℤ)) :
    tape w T (w * p + j) = tapeOfList (eSym (T p)) j := by
  obtain ⟨hd, hm⟩ := (Int.ediv_emod_unique (a := w * p + j) (by exact_mod_cast hw)).mpr
    ⟨add_comm _ _, hj, hjw⟩
  simp only [tape, hd, hm]

/-- The block at `start` contains the first `w` cells of the symbol's unary word, with blanks
after a shorter word. Longer words are truncated and cells outside the block are arbitrary. -/
@[expose] def SymbolAt (w : ℕ) (cells : ℤ → Option Bool) (start : ℤ) (v : Option ℕ) : Prop :=
  ∀ j : ℤ, 0 ≤ j → j < w → cells (start + j) = tapeOfList (eSym v) j

/-- Each slot of the work tape contains its logical symbol. -/
theorem symbolAt_tape {w : ℕ} (hw : 0 < w) (T : ℤ → Option ℕ) (p : ℤ) :
    SymbolAt w (tape w T) (w * p) (T p) :=
  tape_at hw T p

/-- Transferring the block to a scratch tape that is blank outside the block gives the complete
symbol at its origin. -/
theorem readBlock {w : ℕ} (hw : 0 < w) (T : ℤ → Option ℕ) (p : ℤ)
    (hfit : (eSym (T p)).length ≤ w) (scratch : ℤ → Option Bool := fun _ => none)
    (hout : ∀ z, z < 0 ∨ (w : ℤ) ≤ z → scratch z = none := by intros; rfl) :
    CopyBlock.writeBlock scratch 0 (fun j => tape w T (w * p + j)) w =
      tapeOfList (eSym (T p)) := by
  funext z
  by_cases hz : 0 ≤ z ∧ z < (w : ℤ)
  · simpa [CopyBlock.writeBlock, hz] using
      tape_at hw T p z hz.1 hz.2
  · simp only [CopyBlock.writeBlock, zero_add, hz, ite_false]
    rw [hout z (by omega)]
    exact ((tapeOfList_eq_none_iff _ _).mpr (by omega)).symm

/-- Writing a symbol word into a block implements a single logical tape update. -/
theorem writeBlock {w : ℕ} (hw : 0 < w) (T : ℤ → Option ℕ) (p : ℤ) (v : Option ℕ) :
    CopyBlock.writeBlock (tape w T) (w * p) (tapeOfList (eSym v)) w =
      tape w (Function.update T p v) := by
  funext z
  by_cases hz : (w : ℤ) * p ≤ z ∧ z < w * p + w
  · let j := z - w * p
    have hj : 0 ≤ j ∧ j < (w : ℤ) := by dsimp [j]; omega
    conv_rhs => rw [show z = w * p + j by dsimp [j]; omega, tape_at hw _ p j hj.1 hj.2]
    simp [CopyBlock.writeBlock, hz, j]
  · have hpos : (0 : ℤ) < w := by exact_mod_cast hw
    have hne : z / w ≠ p := fun h =>
      hz (by simpa only [mul_comm p] using (Int.ediv_eq_iff_of_pos hpos).mp h)
    simp [CopyBlock.writeBlock, hz, tape, Function.update_of_ne hne]

end Turing.MultiTapeTM.Universal.WorkCell
