/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Algorithms.WordRAM.MatroidIntersection.OracleSearch

/-!
# Searching a one-vertex exchange graph from two physical RAM oracles

Both matroids accept every subset. The start state contains only the empty current bitmap and
static arguments. No endpoint, arc list, delimiter or matrix contents are supplied.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.MatroidIntersectionOracleSearch

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure
open Cslib.Algorithms.Lean.Matroid Cslib.Algorithms.WordRAM.MatroidIntersection
open Cslib.Algorithms.WordRAM.EdmondsKarp

private def g : Fin 9 ↪ Fin 9 := Function.Embedding.refl _
private def ask : Code .standard 9 := .op (.const 8 1)
private def b : Block := ⟨0, 1⟩
private def c : Ctx := ⟨3, 1, 10, 1⟩
private def mat : Fin 16 → ℕ := ![1, 57, 57, 57, 57, 57, 3, 1, 2, 57, 57, 0, 10, 19, 0, 1]
private def oracle : Fin 14 → ℕ := ![57, 57, 57, 57, 57, 0, 57, 57, 0, 1, 57, 1, 10, 57]

private theorem routine : IndepRoutine g 6 32 1 b (fun _ => true) ask := by
  constructor
  intro S d _ _ _
  exact ⟨d.set 8 1, 1, Exec.const (by decide), le_rfl, by change (d.set 8 1).regs 8 = 1; simp,
    fun i _ hi => Function.update_of_ne hi _ _, fun _ _ => rfl⟩

/-- The exported program has a real, bounded successful execution starting from a dirty matrix
and empty membership bitmap. The single original vertex is still absent from that bitmap. -/
example : ∃ (s C : ℕ) (code : Code .standard ((16 + s) + 14)) (d z : Data ((16 + s) + 14)),
    d.mem 10 = 57 ∧ ExecWithin 6 code d z (2 + C * 16) ∧ z.mem 0 = 0 ∧
      z.mem (distAddr c 1) < 3 := by
  obtain ⟨s, C, fr, args, _, hdis, run⟩ := exists_oracleSearch_code
  obtain ⟨code, run⟩ := run g ask ask
  let bfsRegs : Fin s → ℕ := Function.extend args (WordEncoding.encode (c, 0))
    (fun i => if i = fr then 25 else 57)
  let d : Data ((16 + s) + 14) :=
    ⟨Fin.addCases (Fin.addCases mat bfsRegs) oracle, fun i => if i = 0 then 0 else 57⟩
  have ha (i : Fin 5) : bfsRegs (args i) = WordEncoding.encode (c, 0) i :=
    args.injective.extend_apply _ _ i
  have hf : bfsRegs fr = 25 := by
    simp [bfsRegs, Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; exact hdis i hi)]
  have hb : d.Bounded 6 := by
    constructor
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · simpa [d] using (show ∀ i, Fits 6 (mat i) by decide) j
        · change Fits 6 (Fin.addCases (Fin.addCases mat bfsRegs) oracle _)
          rw [Fin.addCases_left, Fin.addCases_right]
          by_cases hj : ∃ i, args i = j
          · obtain ⟨i, rfl⟩ := hj
            rw [ha]
            exact (show ∀ i : Fin 5, Fits 6 (WordEncoding.encode (c, 0) i) by decide) i
          · rw [show bfsRegs j = (if j = fr then 25 else 57) from
                Function.extend_apply' _ _ _ hj]
            split <;> decide
      · simpa [d] using (show ∀ i, Fits 6 (oracle i) by decide) j
    · intro j
      change Fits 6 (if j = 0 then 0 else 57)
      split <;> decide
  have hrow : RowRegisters g b none ((d.comap (Fin.natAdd (16 + s))).comap (Fin.natAdd 5)) := by
    refine ⟨?_, fun i hi => False.elim (Option.not_mem_none i hi), ?_, ?_, ?_⟩ <;>
      simp only [Data.comap_regs, d, Fin.addCases_right] <;> decide
  have hregs : OracleSearchRegisters fr args 1 1 10 (d.comap (Fin.castAdd 14)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [d, mat, Data.comap]
    · funext i
      fin_cases i <;> simp [d, mat, Data.comap]
    · funext i
      simpa [d, Data.comap, c] using ha i
    · simpa [d, Data.comap, hf] using (show 10 + ekScratch 3 ≤ 25 by decide)
  have mem : b.Realizes d.mem (membership (∅ : Finset (Fin 1))) := by
    change (Block.mk 0 1).Realizes (fun i => if i = 0 then 0 else 57) (membership ∅)
    unfold Block.Realizes
    decide
  obtain ⟨z, hz, hbitmap, _, _, hreach, _⟩ := run b (fun _ => true) (fun _ => true) ∅ 1 10 d hb
    mem hrow hregs routine routine (by decide) (by decide) (by decide)
    (by simp only [d, Fin.addCases_right]; decide) (by simp only [d, Fin.addCases_right]; decide)
  refine ⟨s, C, code, d, z, by rfl, ?_, ?_, hreach.mpr (by decide)⟩
  · convert hz using 1
    change 2 + C * 16 = 2 * (1 - (∅ : Finset (Fin 1)).card) *
      (1 + (∅ : Finset (Fin 1)).card) + C * 16
    rfl
  · exact hbitmap (0 : Fin 1)

end CslibFrontierTests.MatroidIntersectionOracleSearch
