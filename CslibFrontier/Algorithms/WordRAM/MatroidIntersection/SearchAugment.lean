/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatroidIntersection.Traceback
public import CslibFrontier.Algorithms.WordRAM.MatroidIntersection.TracebackPath
public import CslibFrontier.Algorithms.WordRAM.MatroidIntersection.Augment
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Tactic.FinIndex

/-!
# Applying a shortest exchange path directly from the predecessor table

The traceback writes a vertex array and returns the exclusive end in a register. The
augmentation immediately scans the emitted words. The caller supplies the predecessor,
membership and output addresses. The program discovers the path length during execution.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatroidIntersection

open Cslib.WordRAM Cslib.Algorithms.Lean.Matroid Cslib.Algorithms.Lean.MaxFlow
open scoped symmDiff

/-- Reconstruct and apply the exchange path. Registers 0, 6 and 7 hold the predecessor
table, membership bitmap and output array bases. The two passes share the physical memory. -/
@[expose] def tracebackAugment : Code .standard 8 :=
  let cursor : Fin 8 := 1
  let start : Fin 8 := 7
  .seq (ram[ cursor ← start ]) (.seq (traceback.rename (Fin.castAdd 2))
    (augment.rename ![6, 7, 1, 2, 4, 5]))

private theorem apply_chain {w : ℕ} (b : Block) (p : List (Fin b.length))
    (I : Finset (Fin b.length)) (x : Data 8) (hnd : p.Nodup)
    (hc : (1 :: (p.map (fun i => i.val + 2) ++ [0])).IsChain
      (fun a c => x.mem (x.regs 0 + a) = c))
    (hb : x.regs 6 = b.base) (hm : b.Realizes x.mem (membership I))
    (hout : Fits w (x.regs 7 + p.length))
    (hbit : ∀ i : Fin b.length, Fits w (b.base + i.val))
    (hsep : x.regs 0 + b.length + 2 ≤ x.regs 7)
    (hdisj : ∀ a, x.regs 7 ≤ a → a < x.regs 7 + p.length → ¬ b.Owns a) :
    ∃ z, Exec w tracebackAugment x z (15 * p.length + 9) ∧
      b.Realizes z.mem (membership (I ∆ p.toFinset)) ∧
      Block.HoldsList (x.regs 7) (p.map Fin.val) z.mem ∧
      (∀ a, ¬b.Owns a → a < x.regs 7 ∨ x.regs 7 + p.length ≤ a → z.mem a = x.mem a) := by
  let low := Fin.castAdd (n := 6) 2
  let bank : Fin 6 → Fin 8 := ![6, 7, 1, 2, 4, 5]
  have hi : Function.Injective low := Fin.castAdd_injective 6 2
  have hj : Function.Injective bank := by decide +kernel
  let a := x.set 1 (x.regs 7)
  have hstart : Fits w (x.regs 7) := hout.of_le (by omega)
  have init : Exec w (.op (.copy 1 7) : Code .standard 8) x a 1 := by
    wram_exec [a, hstart]
  have aout : (a.comap low).regs 1 = x.regs 7 := by simp [a, low, Data.comap, Data.set]
  have abase : (a.comap low).regs 0 = x.regs 0 := by simp [a, low, Data.comap, Data.set]
  obtain ⟨t, ht, path, endpos, unit, tf⟩ := traceback_exec p (a.comap low)
    (abase ▸ hc) (aout ▸ hout) (abase ▸ aout ▸ hsep)
  let u := t.extend low a
  have ru : Exec w (traceback.rename low) a u (7 * p.length + 6) := ht.rename hi
  have lowreg (i : Fin 6) : u.regs (low i) = t.regs i :=
    Data.extend_regs_of_eq hi t a i _ rfl
  have upper (i : Fin 8) (hi : 6 ≤ i.val) : u.regs i = a.regs i :=
    Data.extend_regs_of_forall_ne t a i fun j => by fin_index [low]
  have addr : (u.comap bank).regs 0 = b.base := by
    change u.regs 6 = b.base
    rw [upper 6 (by decide)]
    simpa [a, Data.set] using hb
  have start : (u.comap bank).regs 1 = x.regs 7 := by
    change u.regs 7 = x.regs 7
    rw [upper 7 (by decide)]
    simp [a, Data.set]
  have stop : (u.comap bank).regs 2 = x.regs 7 + p.length := by
    exact (lowreg 1).trans (endpos.trans (congrArg (· + p.length) aout))
  have readmem (k : ℕ) (hk : k < x.regs 7 ∨ x.regs 7 + p.length ≤ k) : u.mem k = x.mem k :=
    tf k (aout ▸ hk)
  have layout : AugmentInput w b p I (u.comap bank) := by
    refine ⟨addr, (lowreg 2).trans unit, stop.trans (congrArg (· + p.length) start.symm),
      stop ▸ hout, hbit, ?_, ?_, ?_⟩
    · intro i
      have hown : b.Owns (b.base + i.val) := ⟨by omega, Nat.add_lt_add_left i.isLt _⟩
      have outside : b.base + i.val < x.regs 7 ∨ x.regs 7 + p.length ≤ b.base + i.val := by
        by_contra! h
        exact hdisj _ h.1 h.2 hown
      exact (readmem _ outside).trans (hm i)
    · rw [start, ← aout]
      exact path
    · simpa only [start, stop] using hdisj
  obtain ⟨v, hv, hmem, _, vf⟩ := augment_exec p I (u.comap bank) hnd layout
  refine ⟨v.extend bank u, ?_, hmem, ?_, fun k hk hp => (vf _ hk).trans (readmem k hp)⟩
  · rw [show 15 * p.length + 9 = 1 + ((7 * p.length + 6) + (8 * p.length + 2)) by omega]
    exact init.seq (ru.seq (hv.rename hj))
  · rw [aout] at path
    apply path.frame
    intro k hk hend
    exact vf _ (hdisj _ hk (by simpa using hend))

/-- On a successful exchange search, the physical predecessor words determine a shortest
augmenting walk. Reconstructing and toggling it costs exactly fifteen instructions per
original vertex plus nine. The resulting bitmap is a common independent set one vertex larger. -/
theorem tracebackAugment_exec_of_predecessors {w : ℕ} (b : Block)
    {M₁ M₂ : Matroid (Fin b.length)} {indep₁ indep₂ : Finset (Fin b.length) → Bool}
    (h₁ : ∀ S, indep₁ S = true ↔ M₁.Indep (S : Set (Fin b.length)))
    (h₂ : ∀ S, indep₂ S = true ↔ M₂.Indep (S : Set (Fin b.length)))
    (I : Finset (Fin b.length)) (x : Data 8) (hb : x.regs 6 = b.base)
    (hm : b.Realizes x.mem (membership I))
    (hout : Fits w (x.regs 7 + b.length)) (hbit : ∀ i : Fin b.length, Fits w (b.base + i.val))
    (hsep : x.regs 0 + b.length + 2 ≤ x.regs 7)
    (hdisj : ∀ a, x.regs 7 ≤ a → a < x.regs 7 + b.length → ¬ b.Owns a) :
    let V := List.finRange b.length
    let T := exchTables indep₁ indep₂ V I
    let N := searchNetwork T
    let f := Network.Flow.zero N
    f.resDist N.t < 2 + b.length →
    (∀ v, 0 < f.resDist v → f.resDist v < 2 + b.length → ∃ u,
      x.mem (x.regs 0 + v.val) = u.val ∧ f.resDist u + 1 = f.resDist v ∧ 0 < N.cap u v) →
    ∃ (p : List (Fin b.length)) (z : Data 8),
      IsShortestExchAugWalk M₁ M₂ V.toFinset I p ∧ p.length ≤ b.length ∧
      (1 :: (p.reverse.map (fun i => i.val + 2) ++ [0])).IsChain
        (fun a c => x.mem (x.regs 0 + a) = c) ∧
      Block.HoldsList (x.regs 7) (p.reverse.map Fin.val) z.mem ∧
      Exec w tracebackAugment x z (15 * p.length + 9) ∧
      b.Realizes z.mem (membership (I ∆ p.toFinset)) ∧
      IsCommonIndep M₁ M₂ (I ∆ p.toFinset) ∧ (I ∆ p.toFinset).card = I.card + 1 ∧
      ∀ a, ¬b.Owns a → a < x.regs 7 ∨ x.regs 7 + p.length ≤ a → z.mem a = x.mem a := by
  intro V T N f reach pred
  obtain ⟨p, hwalk, hnd, hc⟩ := exists_shortestWalk_of_predecessors T x.mem (x.regs 0) reach pred
  have hIV : I ⊆ V.toFinset := by simp [V]
  have hshort := isShortestExchAugWalk_of_exchTables h₁ h₂ hIV hwalk
  have hlen : p.length ≤ b.length := by simpa using hnd.length_le_card
  have hr : p.reverse.length = p.length := List.length_reverse
  obtain ⟨z, run, bits, stored, frame⟩ := apply_chain b p.reverse I x (by simpa using hnd) hc hb hm
    (hout.of_le (by omega)) hbit hsep (fun a ha h => hdisj a ha (by omega))
  obtain ⟨_, hind, hcard⟩ := hshort.augment hIV
  exact ⟨p, z, hshort, hlen, hc, stored, by simpa only [hr] using run,
    by simpa using bits, hind, hcard, by simpa only [hr] using frame⟩

end Cslib.Algorithms.WordRAM.MatroidIntersection
