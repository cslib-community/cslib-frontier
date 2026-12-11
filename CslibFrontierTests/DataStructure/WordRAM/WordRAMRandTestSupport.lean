/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Computability.WordRAM.Realization.Random
public import CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport

/-!
# Shared Native Randomized Word-RAM Realization Helpers for Tests

Provides `runNativeRandShared`, instantiating any uniform `RealizesRand .exact` certificate on a
disjoint register bank via `KickTreeTestSupport.mkTestData` to witness emitted width-free
(`¬Code.ReadsWidth`) native `WordRAM.Code` for randomized execution tests across
`SubconstantBitstreamSample` and `SubconstantSchemeSampler`.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.WordRAMRandTestSupport

open Cslib
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport

/-- Instantiate a `RealizesRand .exact` certificate on a concrete disjoint register bank using
`mkTestData` initial states and a single reusable width-free (`¬Code.ReadsWidth`) native
`Code .exact r`. -/
theorem runNativeRandShared {δ α : Type} [WordEncoding δ] [WordEncoding α]
    {prog : δ → ProbOracleComp Memory.Op.Result α} {safe : ℕ → δ → Memory.State → Prop}
    {time calls : δ → Memory.State → ℕ}
    (hreal : RealizesRand .exact prog WordEncoding.encode WordEncoding.encode safe time calls) :
    ∃ (r C : ℕ) (frontier : Fin r) (src : Fin (WordEncoding.width δ) → Fin r)
      (res : Fin (WordEncoding.width α) → Fin r) (c : Code .exact r),
      ¬c.ReadsWidth ∧
      ∀ (w : ℕ) (d : δ) (s₀ : Memory.State),
        (∀ i, Fits w (WordEncoding.encode d i)) → Memory.WellFormed w s₀ → safe w d s₀ →
        (Memory.spec w).toRandomized.withCoins.toSpec.DemonicValid s₀ (prog d) →
        ∃ x : Data r,
          x = mkTestData frontier s₀.frontier (WordEncoding.encode d) s₀.mem ∧
          x.Bounded w ∧ x.regs ∘ src = WordEncoding.encode d ∧
          (∀ i, x.regs (res i) = 0) ∧ memoryState frontier x = s₀ ∧
          ExecRandLaw w c x (fun _ => True) (C * (time d s₀ + 1)) (calls d s₀)
            (fun y => (fun i => y.regs (res i), memoryState frontier y))
            (((Memory.spec w).toRandomized.withCoins.run (prog d) s₀).map
              fun (a, s) => (WordEncoding.encode a, s)) := by
  obtain ⟨n, C, emit, hspec⟩ := hreal
  let k := WordEncoding.width δ
  let l := WordEncoding.width α
  let r := k + (l + n + 1) + 1
  let frontier : Fin r := ⟨k + (l + n + 1), by omega⟩
  let src : Fin k → Fin r := fun i => ⟨i.val, by omega⟩
  let tmp : Fin (l + n + 1) → Fin r := fun j => ⟨k + j.val, by omega⟩
  obtain ⟨hnw, hrun⟩ := hspec frontier src tmp
    (fun _ _ h => Fin.ext (by
      have := congrArg Fin.val h
      dsimp only [tmp] at this
      omega))
    (fun _ _ h => by
      have := congrArg Fin.val h
      dsimp only [src, tmp] at this
      omega)
    (fun _ h => by
      have := congrArg Fin.val h
      dsimp only [tmp, frontier] at this
      omega)
    (fun _ h => by
      have := congrArg Fin.val h
      dsimp only [src, frontier] at this
      omega)
  refine ⟨r, C, frontier, src, fun i => tmp (Fin.castAdd (n + 1) i), emit frontier src tmp, hnw,
    fun w d s₀ hfit hwf hpre hdv => ?_⟩
  let x := mkTestData frontier s₀.frontier (WordEncoding.encode d) s₀.mem
  have hms : memoryState frontier x = s₀ := Memory.State.ext rfl (by
    dsimp only [memoryState, x, mkTestData, frontier]
    rw [dite_eq_right (by omega), ite_eq_left rfl])
  have hsrc : x.regs ∘ src = WordEncoding.encode d := funext fun i => by
    dsimp only [Function.comp_apply, x, mkTestData, src]
    rw [dite_eq_left i.isLt]
  have hres0 : ∀ i : Fin l, x.regs (tmp (Fin.castAdd (n + 1) i)) = 0 := fun i => by
    dsimp only [x, mkTestData, tmp, frontier]
    rw [dite_eq_right (by
      dsimp only [k]
      omega),
      ite_eq_right fun h => by
        have := congrArg Fin.val h
        dsimp only [k, l] at this
        omega]
  have hxb : x.Bounded w := ⟨fun reg => by
    dsimp only [x, mkTestData]
    split_ifs with h1 h2
    · exact hfit ⟨reg.val, h1⟩
    · exact hwf.frontier_fits
    · exact Nat.two_pow_pos w, hwf.mem_fits⟩
  have hex := hrun w d x hxb hsrc (hms ▸ hpre) (hms ▸ hdv)
  rw [hms] at hex
  exact ⟨x, rfl, hxb, hsrc, hres0, hms, hex.mono (fun _ _ => trivial) le_rfl le_rfl⟩

end CslibFrontierTests.DataStructure.WordRAM.WordRAMRandTestSupport

end
