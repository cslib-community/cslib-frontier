/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatroidIntersection.Candidate
public import CslibFrontier.Computability.WordRAM.ListArray
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Foundations.Data.Finset.SymmDiff

/-!
# Applying a matroid-intersection augmenting path on the word RAM

`augment` scans a separate array of path vertices, toggling one membership word per vertex.
The path cursor and its exclusive end are present on entry. Each iteration reads the next
vertex, computes its membership address, loads, complements and stores its membership bit,
then advances the cursor. With the loop branch and jump this takes eight instructions per
vertex, plus two for loop exit.

The graph search supplies a shortest augmenting walk. Its vertices are distinct, so toggling
them computes the symmetric difference in the verified solver's augmenting branch.
`AugmentInput` gives the register and memory layout. `augment_exec` specifies the exact
clock, updated membership bitmap and memory frame. `augment_exec_of_exchSearch_eq_inl`
connects the machine execution to common independence and the cardinality increase.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatroidIntersection

open Cslib.WordRAM
open Cslib.Algorithms.Lean.Matroid
open scoped symmDiff

private abbrev base : Fin 6 := 0
private abbrev cur : Fin 6 := 1
private abbrev stop : Fin 6 := 2
private abbrev one : Fin 6 := 3

/-- Consume one path word and toggle its indexed membership word. -/
@[expose] def augmentStep : Code .standard 6 :=
  let base : Fin 6 := 0
  let cur : Fin 6 := 1
  let one : Fin 6 := 3
  let addr : Fin 6 := 4
  let flag : Fin 6 := 5
  ram[ addr ← *cur; addr ← base + addr; flag ← *addr; flag ← one - flag;
    *addr ← flag; cur ← cur + one ]

/-- Toggle the path's vertices in an existing membership buffer. Registers 0, 1, 2 and 3
hold its base, the path cursor, the exclusive path end and one. Registers 4 and 5 are scratch. -/
@[expose] def augment : Code .standard 6 := .loop (.lt 1 2) augmentStep

/-- The bitmap base, exclusive path end and one constant survive every execution. -/
theorem augment_preserves {j : Fin 6} (hj : j = 0 ∨ j = 2 ∨ j = 3) : augment.Preserves j := by
  rcases hj with rfl | rfl | rfl <;> decide

private theorem update_bit {n : ℕ} (I : Finset (Fin n)) (i : Fin n) :
    Function.update (membership I) i (1 - membership I i) = membership (I ∆ {i}) := by
  funext j
  by_cases h : j = i <;> by_cases hi : i ∈ I <;>
    simp [membership, Finset.symmDiff_singleton_eq, h, hi]

private theorem body_exec {w : ℕ} {b : Block} (I : Finset (Fin b.length))
    (i : Fin b.length) (d : Data 6) (hb : d.regs base = b.base) (ho : d.regs one = 1)
    (hh : d.mem (d.regs cur) = i.val) (hm : b.Realizes d.mem (membership I))
    (hw : Fits w (b.base + i.val)) (hn : Fits w (d.regs cur + 1)) :
    ∃ e, Exec w augmentStep d e 6 ∧ b.Realizes e.mem (membership (I ∆ {i})) ∧
      e.regs cur = d.regs cur + 1 ∧ e.regs base = b.base ∧ e.regs stop = d.regs stop ∧
      e.regs one = 1 ∧ ∀ a, ¬b.Owns a → e.mem a = d.mem a := by
  have hbit : d.mem (b.base + i.val) = membership I i := hm i
  have hflip : Fits w (1 - membership I i) := hn.of_le (by omega)
  wram_exec [augmentStep, hb, ho, hh, hbit, hw, hn, hflip]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← update_bit]
    exact hm.update i _
  · wram_simp
  · wram_simp [hb]
  · wram_simp
  · wram_simp [ho]
  · intro a ha
    have hne : a ≠ b.base + i.val := by
      rintro rfl
      exact ha ⟨by omega, Nat.add_lt_add_left i.isLt _⟩
    wram_simp [hne]

/-- Memory layout at the start of augmentation. The path is the array of consecutive words
between registers 1 and 2. Its addresses are disjoint from the membership bitmap. -/
structure AugmentInput (w : ℕ) (b : Block) (p : List (Fin b.length))
    (I : Finset (Fin b.length)) (d : Data 6) : Prop where
  /-- Start of the membership block. -/
  base : d.regs 0 = b.base
  /-- Constant used for both bit complementation and cursor advance. -/
  one : d.regs 3 = 1
  /-- The cursor has exactly the path length left to traverse. -/
  end_eq : d.regs 2 = d.regs 1 + p.length
  /-- The final cursor fits the word width. -/
  end_fits : Fits w (d.regs 2)
  /-- Each membership address fits the word width. -/
  member_fits : ∀ i : Fin b.length, Fits w (b.base + i.val)
  /-- Each membership word is one precisely on the set `I`. -/
  members : b.Realizes d.mem fun i => if i ∈ I then 1 else 0
  /-- Each path word contains its vertex index. -/
  path : Block.HoldsList (d.regs 1) (p.map Fin.val) d.mem
  /-- Writing membership words leaves each path word intact. -/
  disjoint : ∀ a, d.regs 1 ≤ a → a < d.regs 2 → ¬b.Owns a

/-- Scan the path in exactly `8 * p.length + 2` instructions. The membership block changes
by symmetric difference, the path cursor reaches its end, and all cells outside the membership
block are preserved. An empty path takes only the final loop test and exit. -/
theorem augment_exec {w : ℕ} {b : Block} (p : List (Fin b.length)) (I : Finset (Fin b.length))
    (d : Data 6) (hnd : p.Nodup) (h : AugmentInput w b p I d) :
    ∃ e, Exec w augment d e (8 * p.length + 2) ∧
      b.Realizes e.mem (fun i => if i ∈ I ∆ p.toFinset then 1 else 0) ∧
      e.regs 1 = d.regs 2 ∧ (∀ a, ¬b.Owns a → e.mem a = d.mem a) := by
  rcases h with ⟨hb, ho, hs, hw, hfit, hm, hp, hdisj⟩
  induction p generalizing I d with
  | nil =>
    have hc : ¬(Cond.lt cur stop).Holds d := by simp [cur, stop, hs]
    exact ⟨d, Exec.loop_exit hc, by simpa [symmDiff] using hm,
      by simpa using hs.symm, fun _ _ => rfl⟩
  | cons i tail ih =>
    have hs' : d.regs stop = d.regs cur + (tail.length + 1) := hs
    have hc : (Cond.lt cur stop).Holds d := by
      change d.regs cur < d.regs stop
      omega
    obtain ⟨hhead, htail⟩ := Block.holdsList_cons_iff.mp hp
    have hnext : Fits w (d.regs cur + 1) := hw.of_le (by change _ ≤ d.regs stop; omega)
    obtain ⟨a, ha, hbits, hcur, hbase, hstop, hone, hframe⟩ :=
      body_exec I i d hb ho hhead hm (hfit i) hnext
    have hdisj' (k : ℕ) (hk : a.regs cur ≤ k) (hk' : k < a.regs stop) : ¬b.Owns k :=
      hdisj k (by change d.regs cur ≤ k; omega) (hstop ▸ hk')
    have hp' : Block.HoldsList (a.regs cur) (tail.map Fin.val) a.mem := by
      rw [hcur]
      apply htail.frame
      intro k hk hk'
      rw [List.length_map] at hk'
      apply hframe k (hdisj' k (hcur ▸ hk) ?_)
      rw [hstop, hs']
      change k < (d.regs cur + 1) + tail.length at hk'
      omega
    have hsa : a.regs 2 = a.regs 1 + tail.length := by
      change a.regs stop = a.regs cur + _
      omega
    obtain ⟨e, he, hfinal, hend, hframe'⟩ :=
      ih (I ∆ {i}) a hnd.tail hbase hone hsa (hstop ▸ hw) hbits hp' hdisj'
    refine ⟨e, ?_, ?_, hend.trans hstop, fun x hx => (hframe' x hx).trans (hframe x hx)⟩
    · have ht : 8 * (i :: tail).length + 2 = 6 + (8 * tail.length + 2) + 2 := by
        rw [List.length_cons, Nat.mul_succ]
        omega
      rw [ht]
      exact Exec.loop_iter hc ha he
    · have hi : i ∉ tail.toFinset := by simpa using (List.nodup_cons.mp hnd).1
      have hset : (I ∆ {i}) ∆ tail.toFinset = I ∆ (i :: tail).toFinset := by
        rw [symmDiff_assoc, symmDiff_comm ({i} : Finset _) _, Finset.symmDiff_singleton_eq]
        simp [hi]
      simpa only [hset] using hfinal

/-- When the solver's exchange search returns a walk, executing the RAM augmentation produces
a common independent subset of the candidates with one more element. -/
theorem augment_exec_of_exchSearch_eq_inl {w : ℕ} {b : Block}
    {M₁ M₂ : Matroid (Fin b.length)} {indep₁ indep₂ : Finset (Fin b.length) → Bool}
    (h₁ : ∀ S, indep₁ S = true ↔ M₁.Indep (S : Set (Fin b.length)))
    (h₂ : ∀ S, indep₂ S = true ↔ M₂.Indep (S : Set (Fin b.length)))
    {V : List (Fin b.length)} {I : Finset (Fin b.length)} (hI : I ⊆ V.toFinset)
    {p : List (Fin b.length)} (hp : exchSearch V (exchTables indep₁ indep₂ V I) = .inl p)
    {d : Data 6} (h : AugmentInput w b p I d) :
    ∃ e, Exec w augment d e (8 * p.length + 2) ∧
      ∃ S ⊆ V.toFinset, b.Realizes e.mem (fun i => if i ∈ S then 1 else 0) ∧
        IsCommonIndep M₁ M₂ S ∧ S.card = I.card + 1 := by
  have hshort := isShortestExchAugWalk_of_exchSearch_eq_inl h₁ h₂ hI hp
  obtain ⟨e, he, hmem, _⟩ := augment_exec p I d hshort.nodup h
  obtain ⟨hsub, hind, hcard⟩ := hshort.augment hI
  exact ⟨e, he, I ∆ p.toFinset, hsub, hmem, hind, hcard⟩

end Cslib.Algorithms.WordRAM.MatroidIntersection
