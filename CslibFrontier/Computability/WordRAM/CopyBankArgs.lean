/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.RegisterBanks
public import CslibFrontier.Computability.WordRAM.RegisterCopy
import Cslib.Foundations.Data.Fin.Tuple

/-!
# Copying arguments between disjoint register banks

A caller keeps its registers in the low bank and a template for the next
program in the high bank. The copy loads parameters into selected registers
of the template. Unselected registers and shared memory are unchanged.

## Main results

* `copyBank_exec_banks` identifies the entire state after passing arguments.
-/

public section

namespace Cslib.WordRAM

/-- Use the low bank to populate an injective list of destinations in the high bank.
The same source register may supply several arguments. -/
theorem copyBank_exec_banks {B : Basis} {w s r k : ℕ} {src : Fin k → Fin s} {dst : Fin k → Fin r}
    (idle : Fin r) (hd : dst.Injective) (x : Data s) (before after : Fin r → ℕ)
    (hz : ∀ i, after (dst i) = x.regs (src i))
    (ht : ∀ j, (∀ i, dst i ≠ j) → after j = before j) :
    ExecWithin w (copyBank (B := B) (Fin.castAdd r ∘ src) (Fin.natAdd s ∘ dst)
      (Fin.natAdd s idle)) (x.banks before) (x.banks after) (k + 1) := by
  have inj := Fin.natAdd_injective r s
  obtain ⟨y, hy, hym, hRead, hFrame⟩ := copyBank_exec (B := B) _ _ (Fin.natAdd s idle)
    (inj.comp hd) (fun i j => Fin.castAdd_ne_natAdd (src i) (dst j)) w (x.banks before)
  suffices y = x.banks after by rwa [← this]
  refine Data.ext (funext <| Fin.addCases (fun j => ?_) fun j => ?_) hym
  · rw [hFrame _ fun i => (Fin.castAdd_ne_natAdd j (dst i)).symm]
    simp only [Data.banks, Fin.addCases_left]
  · simp only [Data.banks, Fin.addCases_right]
    by_cases h : ∃ i, dst i = j
    · obtain ⟨i, rfl⟩ := h
      exact (hRead i).trans (by simp only [Data.banks, Fin.addCases_left, hz])
    · rw [hFrame _ fun i he => h ⟨i, inj he⟩, ht j fun i he => h ⟨i, he⟩]
      simp only [Data.banks, Fin.addCases_right]

end Cslib.WordRAM
