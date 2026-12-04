/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.Basic

/-!
# Shared Native Word-RAM Realization Helpers for KickTree Tests

Provides `EmittedSubroutine` and `exists_emitted_not_readsWidth`, instantiating any uniform
`Realizes` certificate on a concrete disjoint register bank to witness emitted width-free
(`¬ReadsWidth`) native `WordRAM.Code` for concrete execution tests in `KickTree.lean`,
`KickTreeSmallRegime.lean`, and `KickTreeQuotientCode.lean`.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure

/-- Simulation and width-freedom contract for an emitted native `Code` realizing `prog`. -/
@[expose] def EmittedSubroutine (B : Basis) {k l : ℕ} {δ α : Type}
    (prog : δ → Memory.Prog α) (input : δ ↪ (Fin k → ℕ)) (output : α ↪ (Fin l → ℕ))
    (safe : ℕ → δ → Memory.State → Prop) (work : δ → Memory.State → ℕ) : Prop :=
  ∃ (r C : ℕ) (frontier : Fin r) (src : Fin k → Fin r) (res : Fin l → Fin r) (c : Code B r),
    ¬c.ReadsWidth ∧ k + l ≤ frontier.val ∧ (∀ i : Fin k, (src i).val = i.val) ∧
    (∀ j : Fin l, (res j).val = k + j.val) ∧
    ∀ (w : ℕ) (d : δ) (x : Data r), x.Bounded w → x.regs ∘ src = input d →
      safe w d (memoryState frontier x) →
      (Memory.spec w).ValidHistory (memoryState frontier x)
        ((Memory.spec w).clientHistory (memoryState frontier x) (prog d)) →
      ∃ y, ExecWithin w c x y
          (C * (memoryCost (prog d) (memoryState frontier x) +
            work d (memoryState frontier x) + 1)) ∧
        memoryState frontier y = (Memory.spec w).clientState (memoryState frontier x) (prog d) ∧
        ∀ i : Fin l, y.regs (res i) =
          output ((Memory.spec w).clientResult (memoryState frontier x) (prog d)) i

/-- Instantiate any `Realizes` certificate on a concrete disjoint register bank to witness emitted
`WordRAM.Code` satisfying `¬ReadsWidth` alongside its native `ExecWithin` contract. -/
theorem exists_emitted_not_readsWidth {B : Basis} {k l : ℕ} {δ α : Type}
    {prog : δ → Memory.Prog α} {input : δ ↪ (Fin k → ℕ)} {output : α ↪ (Fin l → ℕ)}
    {safe : ℕ → δ → Memory.State → Prop} {work : δ → Memory.State → ℕ}
    (h : Realizes B prog input output safe work) :
    EmittedSubroutine B prog input output safe work := by
  obtain ⟨n, C, emit, hspec⟩ := h
  let r := k + (l + n + 1) + 1
  let frontier : Fin r := ⟨k + (l + n + 1), by omega⟩
  let src : Fin k → Fin r := fun i => ⟨i.val, by omega⟩
  let tmp : Fin (l + n + 1) → Fin r := fun j => ⟨k + j.val, by omega⟩
  have hinj : Function.Injective tmp := fun j₁ j₂ heq => by
    have hval := congrArg Fin.val heq
    dsimp only [tmp] at hval
    exact Fin.ext (by omega)
  have hdisj : ∀ i j, src i ≠ tmp j := fun i j heq => by
    have hval := congrArg Fin.val heq
    dsimp only [src, tmp] at hval
    omega
  have htf : ∀ j, tmp j ≠ frontier := fun j heq => by
    have hval := congrArg Fin.val heq
    dsimp only [tmp, frontier] at hval
    omega
  have hsf : ∀ i, src i ≠ frontier := fun i heq => by
    have hval := congrArg Fin.val heq
    dsimp only [src, frontier] at hval
    omega
  obtain ⟨hnw, hrun⟩ := hspec frontier src tmp hinj hdisj htf hsf
  have hkl_le : k + l ≤ frontier.val := by
    dsimp only [frontier]
    omega
  refine ⟨r, C, frontier, src, fun i => tmp (Fin.castAdd (n + 1) i),
    emit frontier src tmp, hnw, hkl_le, fun _ => rfl, fun _ => rfl,
    fun w d x hx hin hs hv => ?_⟩
  obtain ⟨y, hy, hm, hout, _⟩ := hrun w d x hx hin hs hv
  exact ⟨y, hy, hm, hout⟩

end CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport
