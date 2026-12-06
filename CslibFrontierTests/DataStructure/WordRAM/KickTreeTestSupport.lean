/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.Absorb
public import CslibFrontier.Computability.WordRAM.Realization.Basic

/-!
# Shared Native Word-RAM Realization Helpers for KickTree and Word-RAM Tests

Provides `EmittedSubroutine`, `exists_emitted_not_readsWidth`, `mkTestDataWith`, `mkTestData`,
`runNativeSharedWith`, `runNativeShared`, `ne_of_reg_fresh`, and `ne_of_reg_ne_init`, instantiating
any uniform `Realizes` certificate on a concrete disjoint register bank to witness emitted
width-free (`¬ReadsWidth`) native `WordRAM.Code` for concrete execution tests across `KickTree`,
`KickTreeSmallRegime`, `SubconstantBitstream`, `SubconstantClmulTab`, `SubconstantLeafSpillover`,
and `SubconstantLeafMinimap`.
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
    ¬c.ReadsWidth ∧ k ≤ frontier.val ∧ (∀ i : Fin k, (src i).val = i.val) ∧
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
  have hk_le : k ≤ frontier.val := by
    dsimp only [frontier]
    omega
  refine ⟨r, C, frontier, src, fun i => tmp (Fin.castAdd (n + 1) i),
    emit frontier src tmp, hnw, hk_le, fun _ => rfl, fun w d x hx hin hs hv => ?_⟩
  obtain ⟨y, hy, hm, hout, _⟩ := hrun w d x hx hin hs hv
  exact ⟨y, hy, hm, hout⟩

/-- Construct a concrete `Data r` test state from `k` initial input registers, `frontier`,
background register fill `rInit`, and memory `mem`. -/
@[expose] def mkTestDataWith {r k : ℕ} (frontier : Fin r) (fVal rInit : ℕ) (vals : Fin k → ℕ)
    (mem : ℕ → ℕ) : Data r where
  regs reg := if h : reg.val < k then vals ⟨reg.val, h⟩ else if reg = frontier then fVal else rInit
  mem := mem

/-- Construct a concrete `Data r` test state from `k` initial input registers, `frontier`, and
memory `mem` (with non-input, non-frontier registers initialized to `0`). -/
@[expose] def mkTestData {r k : ℕ} (frontier : Fin r) (fVal : ℕ) (vals : Fin k → ℕ)
    (mem : ℕ → ℕ) : Data r where
  regs reg := if h : reg.val < k then vals ⟨reg.val, h⟩ else if reg = frontier then fVal else 0
  mem := mem

/-- Instantiate a zero-work `Realizes .exact` certificate with `mkTestDataWith` initial states and a
single reusable native `Code .exact r`. -/
theorem runNativeSharedWith {δ α : Type} [WordEncoding δ] [WordEncoding α]
    {prog : δ → Memory.Prog α} {safe : ℕ → δ → Memory.State → Prop}
    (hreal : Realizes .exact prog WordEncoding.encode WordEncoding.encode safe (fun _ _ => 0)) :
    ∃ (r C : ℕ) (frontier : Fin r) (src : Fin (WordEncoding.width δ) → Fin r)
      (res : Fin (WordEncoding.width α) → Fin r) (c : Code .exact r),
      ¬c.ReadsWidth ∧
      ∀ (w rInit : ℕ) (d : δ) (s : Memory.State),
        Fits w rInit → (∀ i, Fits w (WordEncoding.encode d i)) → Memory.WellFormed w s →
        safe w d s → (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (prog d)) →
        ∃ x y : Data r,
          x = mkTestDataWith frontier s.frontier rInit (WordEncoding.encode d) s.mem ∧
          x.regs ∘ src = WordEncoding.encode d ∧ memoryState frontier x = s ∧
          ExecWithin w c x y (C * (memoryCost (prog d) s + 1)) ∧
          memoryState frontier y = (Memory.spec w).clientState s (prog d) ∧
          ∀ i, y.regs (res i) =
            WordEncoding.encode ((Memory.spec w).clientResult s (prog d)) i := by
  obtain ⟨r, C, frontier, src, res, c, hwidth, hbank, hsrcBank, hrun⟩ :=
    exists_emitted_not_readsWidth hreal
  refine ⟨r, C, frontier, src, res, c, hwidth, fun w rInit d s hri hfit hwf hsafe hhistory => ?_⟩
  let x := mkTestDataWith frontier s.frontier rInit (WordEncoding.encode d) s.mem
  have hstate : memoryState frontier x = s := Memory.State.ext rfl (by
    dsimp only [memoryState, x, mkTestDataWith]
    rw [dite_eq_right (Nat.not_lt_of_ge hbank), ite_eq_left rfl])
  have hsrc : x.regs ∘ src = WordEncoding.encode d := funext fun i => by
    dsimp only [Function.comp_apply, x, mkTestDataWith]
    rw [dite_eq_left (show (src i).val < WordEncoding.width δ from hsrcBank i ▸ i.isLt)]
    exact congrArg (WordEncoding.encode d) (Fin.ext (hsrcBank i))
  have hx : x.Bounded w := ⟨fun reg => by
    dsimp only [x, mkTestDataWith]
    split_ifs with hinput hfrontier
    · exact hfit ⟨reg.val, hinput⟩
    · exact hwf.frontier_fits
    · exact hri, hwf.mem_fits⟩
  obtain ⟨y, hex, hm, hout⟩ := hrun w d x hx hsrc (hstate ▸ hsafe) (hstate ▸ hhistory)
  rw [hstate] at hex hm hout
  exact ⟨x, y, rfl, hsrc, hstate, by simpa only [add_zero] using hex, hm, hout⟩

/-- Instantiate a zero-work `Realizes .exact` certificate with `mkTestData` initial states and a
single reusable native `Code .exact r`. -/
theorem runNativeShared {δ α : Type} [WordEncoding δ] [WordEncoding α]
    {prog : δ → Memory.Prog α} {safe : ℕ → δ → Memory.State → Prop}
    (hreal : Realizes .exact prog WordEncoding.encode WordEncoding.encode safe (fun _ _ => 0)) :
    ∃ (r C : ℕ) (frontier : Fin r) (src : Fin (WordEncoding.width δ) → Fin r)
      (res : Fin (WordEncoding.width α) → Fin r) (c : Code .exact r),
      ¬c.ReadsWidth ∧
      ∀ (w : ℕ) (d : δ) (s : Memory.State),
        (∀ i, Fits w (WordEncoding.encode d i)) → Memory.WellFormed w s → safe w d s →
        (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (prog d)) →
        ∃ x y : Data r,
          x = mkTestData frontier s.frontier (WordEncoding.encode d) s.mem ∧
          x.regs ∘ src = WordEncoding.encode d ∧ memoryState frontier x = s ∧
          ExecWithin w c x y (C * (memoryCost (prog d) s + 1)) ∧
          memoryState frontier y = (Memory.spec w).clientState s (prog d) ∧
          ∀ i, y.regs (res i) =
            WordEncoding.encode ((Memory.spec w).clientResult s (prog d)) i := by
  obtain ⟨r, C, frontier, src, res, c, hwidth, hrun⟩ := runNativeSharedWith hreal
  exact ⟨r, C, frontier, src, res, c, hwidth, fun w d s hfit hwf hsafe hhistory =>
    hrun w 0 d s (Nat.two_pow_pos w) hfit hwf hsafe hhistory⟩

/-- Prove `y ≠ x` from an output register value `v` that differs from `rInit`, `fVal`, and all
input register values in a `mkTestDataWith` initial state. -/
theorem ne_of_reg_fresh {r k : ℕ} {frontier : Fin r} {fVal rInit v : ℕ}
    {vals : Fin k → ℕ} {mem : ℕ → ℕ} {x y : Data r} {reg : Fin r}
    (hinit : x = mkTestDataWith frontier fVal rInit vals mem) (hy : y.regs reg = v)
    (hvr : v ≠ rInit) (hvf : v ≠ fVal) (hvals : ∀ j, vals j ≠ v) : y ≠ x := by
  intro heq
  rw [heq, hinit] at hy
  dsimp only [mkTestDataWith] at hy
  split at hy
  · exact hvals ⟨reg.val, ‹_›⟩ hy
  · split at hy
    · exact hvf hy.symm
    · exact hvr hy.symm

/-- Prove `y ≠ x` from an output register value `v` that differs from `0`, `fVal`, and all input
register values in a `mkTestData` initial state. -/
theorem ne_of_reg_ne_init {r k : ℕ} {frontier : Fin r} {fVal : ℕ}
    {vals : Fin k → ℕ} {mem : ℕ → ℕ} {x y : Data r} {reg : Fin r} {v : ℕ}
    (hinit : x = mkTestData frontier fVal vals mem) (hy : y.regs reg = v)
    (hv0 : v ≠ 0) (hvf : v ≠ fVal) (hvals : ∀ j, vals j ≠ v) : y ≠ x :=
  ne_of_reg_fresh hinit hy hv0 hvf hvals

end CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport
