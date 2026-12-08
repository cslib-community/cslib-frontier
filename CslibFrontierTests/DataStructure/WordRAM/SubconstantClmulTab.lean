/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
import CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport

/-!
# Concrete and Native Word-RAM Tests for `ClmulTabProg`

Tests the bit-packed Four-Russians carryless multiplication table initializer (`ClmulTabProg`)
toward `#5349` ([LiLiangYuZhou2024], Section 5.1) via ordinary `import` (no `import all`):

* behavioral `initClmulTabGenProg_framedTriple` checks at `w = 16` for both the `b_tri = 0`
  boundary (`1` entry) and `b_tri = 2` (`16` entries of `4` bits), verifying `ClmulTabRep`,
  `ClmulTabRep.congr`, concrete carryless products (`clmul 3 3 = 5`, `clmul 2 3 = 6`,
  `clmul 3 0 = 0`), `Memory.WellFormed`, cost bounds, and outside-frame sentinel preservation;
* a behavioral check at `w = 7`, `b_tri = 3` for an entry that straddles two words and whose
  bit offset in the whole table exceeds one machine word;
* shared-code native `ExecWithin 16` (`¬ReadsWidth`, `y ≠ x`) execution via
  `realizes_initClmulTabGen` running ONE compiled `Code .exact r` on both `b_tri = 0` and
  `b_tri = 2` with explicit initial-state, `clientState`, `clientResult`, `readPacked`, and
  sentinel checks in the theorem statement.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DataStructure.WordRAM.SubconstantClmulTab

open Cslib Cslib.WordRAM Cslib.WordRAM.Realization Cslib.WordRAM.FourRussians
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport

private theorem mkTestData_memoryState {r k : ℕ} {f : Fin r} (hf : k ≤ f.val)
    (vals : Fin k → ℕ) (s : Memory.State) :
    memoryState f (mkTestData f s.frontier vals s.mem) = s :=
  Memory.State.ext rfl (by
    dsimp only [memoryState, mkTestData]
    rw [dite_eq_right (by omega), ite_eq_left rfl])

private theorem mkTestData_src {r k : ℕ} {f : Fin r} (hk : k ≤ r) (vals : Fin k → ℕ)
    (s : Memory.State) :
    (mkTestData f s.frontier vals s.mem).regs ∘ (fun i : Fin k => (⟨i.val, by omega⟩ : Fin r)) =
      vals :=
  funext fun i => by
    dsimp only [Function.comp_apply, mkTestData]
    rw [dite_eq_left i.isLt]

private theorem mkTestData_reg_zero {r k : ℕ} {f reg : Fin r} (hge : k ≤ reg.val) (hne : reg ≠ f)
    (vals : Fin k → ℕ) (s : Memory.State) :
    (mkTestData f s.frontier vals s.mem).regs reg = 0 := by
  dsimp only [mkTestData]
  rw [dite_eq_right (by omega), ite_eq_right hne]

private theorem mkTestData_bounded {r k : ℕ} {f : Fin r} {vals : Fin k → ℕ} {s : Memory.State}
    (hfit : ∀ i, Fits 16 (vals i)) (hwf : Memory.WellFormed 16 s) :
    (mkTestData f s.frontier vals s.mem).Bounded 16 :=
  ⟨fun reg => by
    dsimp only [mkTestData]
    split_ifs with h1 h2
    · exact hfit ⟨reg.val, h1⟩
    · exact hwf.frontier_fits
    · exact Nat.two_pow_pos 16, hwf.mem_fits⟩

private def m₀ : ℕ → ℕ := fun a => if a = 2 then 777 else 0
private def s₀ : Memory.State := ⟨m₀, 3⟩
private def env₀ : ClmulInitEnv := ⟨0, 0, 16⟩

private def m₂ : ℕ → ℕ := fun a => if a = 0 then 555 else if a = 7 then 999 else 0
private def s₂ : Memory.State := ⟨m₂, 8⟩
private def env₂ : ClmulInitEnv := ⟨1, 2, 16⟩

private theorem hwf₀ : Memory.WellFormed 16 s₀ :=
  ⟨by decide, fun a => by dsimp only [Fits, s₀, m₀]; split_ifs <;> decide⟩

private theorem hwf₂ : Memory.WellFormed 16 s₂ :=
  ⟨by decide, fun a => by dsimp only [Fits, s₂, m₂]; split_ifs <;> decide⟩

private theorem hspec₀ :
    iterationSafe initClmulStepGenProg InitClmulStepPre 16 env₀ 1 0 s₀ ∧
    Memory.FramedTriple 16 s₀ (initClmulTabGenProg ((env₀, 0), 1)) (6 * 1)
      (Set.Ico 0 (0 + packedWords 1 0 16)) fun r t =>
        r = 1 ∧ t.frontier = 3 ∧ Memory.WellFormed 16 t ∧ ClmulTabRep 0 0 16 t.mem :=
  initClmulTabGenProg_framedTriple (w := 16) (clmulBase := 0) (b_tri := 0) (s₀ := s₀)
    hwf₀ (by change 0 + packedWords 1 0 16 ≤ 3; decide)

private theorem hspec₂ :
    iterationSafe initClmulStepGenProg InitClmulStepPre 16 env₂ 16 0 s₂ ∧
    Memory.FramedTriple 16 s₂ (initClmulTabGenProg ((env₂, 0), 16)) (6 * 16)
      (Set.Ico 1 (1 + packedWords 16 4 16)) fun r t =>
        r = 16 ∧ t.frontier = 8 ∧ Memory.WellFormed 16 t ∧ ClmulTabRep 1 2 16 t.mem :=
  initClmulTabGenProg_framedTriple (w := 16) (clmulBase := 1) (b_tri := 2) (s₀ := s₂)
    hwf₂ (by change 1 + packedWords 16 4 16 ≤ 8; decide)

/-- Behavioral `initClmulTabGenProg_framedTriple` checks at `w = 16` for `b_tri = 0` (`1` entry)
and `b_tri = 2` (`16` entries at `clmulBase = 1` with sentinels `mem 0 = 555`, `mem 7 = 999`),
verifying concrete `readPacked` carryless products, `ClmulTabRep`, `ClmulTabRep.congr`, and frame
preservation. -/
theorem test_clmulTab_zero_and_two_bit_behavioral :
    let p₀ := initClmulTabGenProg ((env₀, 0), 1)
    let t₀ := (Memory.spec 0).clientState s₀ p₀
    let p₂ := initClmulTabGenProg ((env₂, 0), 16)
    let t₂ := (Memory.spec 0).clientState s₂ p₂
    let m₂Mut : ℕ → ℕ := fun a => if a = 0 then 1234 else if a = 7 then 4321 else t₂.mem a
    iterationSafe initClmulStepGenProg InitClmulStepPre 16 env₀ 1 0 s₀ ∧
    memoryCost p₀ s₀ ≤ 6 ∧
    (Memory.spec 0).clientResult s₀ p₀ = 1 ∧
    t₀.frontier = 3 ∧ Memory.WellFormed 16 t₀ ∧ ClmulTabRep 0 0 16 t₀.mem ∧
    readPacked 0 0 16 t₀.mem 0 = 0 ∧ t₀.mem 2 = 777 ∧
    iterationSafe initClmulStepGenProg InitClmulStepPre 16 env₂ 16 0 s₂ ∧
    memoryCost p₂ s₂ ≤ 96 ∧
    (Memory.spec 0).clientResult s₂ p₂ = 16 ∧
    t₂.frontier = 8 ∧ Memory.WellFormed 16 t₂ ∧ ClmulTabRep 1 2 16 t₂.mem ∧
    ClmulTabRep 1 2 16 m₂Mut ∧
    readPacked 1 4 16 t₂.mem 15 = 5 ∧
    readPacked 1 4 16 t₂.mem 11 = 6 ∧
    readPacked 1 4 16 t₂.mem 12 = 0 ∧
    t₂.mem 0 = 555 ∧ t₂.mem 7 = 999 := by
  intro p₀ t₀ p₂ t₂ m₂Mut
  obtain ⟨hsafe₀, hft₀⟩ := hspec₀
  obtain ⟨hsafe₂, hft₂⟩ := hspec₂
  obtain ⟨_, hcost₀_w, hmod₀, hres₀, hfr₀, hwf₀', hrep₀⟩ := framedTriple_iff.mp hft₀
  obtain ⟨_, hcost₂_w, hmod₂, hres₂, hfr₂, hwf₂', hrep₂⟩ := framedTriple_iff.mp hft₂
  rw [clientResult_width] at hres₀ hres₂
  rw [clientState_width] at hfr₀ hwf₀' hrep₀ hfr₂ hwf₂' hrep₂ hmod₀ hmod₂
  have hcost₀ : memoryCost p₀ s₀ ≤ 6 := (memoryCost_eq_totalCost 16 p₀ s₀).symm ▸ hcost₀_w
  have hcost₂ : memoryCost p₂ s₂ ≤ 96 := (memoryCost_eq_totalCost 16 p₂ s₂).symm ▸ hcost₂_w
  have hcongr₂ : ClmulTabRep 1 2 16 m₂Mut := hrep₂.congr (by decide) fun a h1 h2 => by
    have hp : packedWords (2 ^ (2 * 2)) (2 * 2) 16 = 6 := by decide
    dsimp only [m₂Mut]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hp15 : readPacked 1 4 16 t₂.mem 15 = 5 := by
    simpa only [StorageBackend.bitPacked_read] using (hrep₂ 15 (by decide)).trans (by
      change clmul 3 3 = 5
      rw [clmul_step, show (3 >>> 1) = 1 from rfl, clmul_step, show (1 >>> 1) = 0 from rfl,
        clmul_zero_right]
      decide)
  have hp11 : readPacked 1 4 16 t₂.mem 11 = 6 := by
    simpa only [StorageBackend.bitPacked_read] using (hrep₂ 11 (by decide)).trans (by
      change clmul 2 3 = 6
      rw [clmul_step, show (3 >>> 1) = 1 from rfl, clmul_step, show (1 >>> 1) = 0 from rfl,
        clmul_zero_right]
      decide)
  have hp12 : readPacked 1 4 16 t₂.mem 12 = 0 := by
    simpa only [StorageBackend.bitPacked_read] using (hrep₂ 12 (by decide)).trans (by
      change clmul 3 0 = 0
      exact clmul_zero_right 3)
  have hout₀2 : t₀.mem 2 = 777 :=
    hmod₀.2 2 (by decide)
      (by simp only [Set.mem_Ico]; change ¬(0 ≤ 2 ∧ 2 < 0 + packedWords 1 0 16); decide)
  have hout₂0 : t₂.mem 0 = 555 :=
    hmod₂.2 0 (by decide) (by simp only [Set.mem_Ico]; omega)
  have hout₂7 : t₂.mem 7 = 999 :=
    hmod₂.2 7 (by decide)
      (by simp only [Set.mem_Ico]; change ¬(1 ≤ 7 ∧ 7 < 1 + packedWords 16 4 16); decide)
  exact ⟨hsafe₀, hcost₀, hres₀, hfr₀, hwf₀', hrep₀,
    by simpa only [StorageBackend.bitPacked_read] using
      (hrep₀ 0 (by decide)).trans (by change clmul 0 0 = 0; exact clmul_zero_right 0),
    hout₀2, hsafe₂, hcost₂, hres₂, hfr₂, hwf₂', hrep₂, hcongr₂, hp15, hp11, hp12, hout₂0, hout₂7⟩

/-- At word width seven, entry 31 starts at bit 186 and stores nonzero bits in both words. -/
theorem test_clmulTab_straddles_words :
    let s : Memory.State := ⟨fun a => if a = 0 then 109 else if a = 58 then 77 else 0, 59⟩
    let env : ClmulInitEnv := ⟨1, 3, 7⟩
    let p := initClmulTabGenProg ((env, 0), 64)
    let out := (Memory.spec 7).clientState s p
    readPacked 1 6 7 out.mem 31 = 9 ∧ out.mem 0 = 109 ∧ out.mem 58 = 77 := by
  intro s env p out
  have hwf : Memory.WellFormed 7 s :=
    ⟨by decide, fun a => by dsimp only [Fits, s]; split_ifs <;> decide⟩
  obtain ⟨_, hft⟩ := initClmulTabGenProg_framedTriple
    (w := 7) (clmulBase := 1) (b_tri := 3) hwf (by decide)
  obtain ⟨_, _, hmod, _, _, _, hrep⟩ := framedTriple_iff.mp hft
  have hval : readPacked 1 6 7 out.mem 31 = 9 := by
    have h31 := hrep 31 (by decide)
    simp only [StorageBackend.bitPacked_read, clmulLayout, clmulSpec] at h31
    have hmul : (2 * 3 : ℕ) = 6 := rfl
    have hpow : (2 ^ (2 * 3) : ℕ) = 64 := rfl
    rw [hmul, hpow] at h31
    refine h31.trans ?_
    change clmul 3 7 = 9
    rw [clmul_step, show (7 >>> 1) = 3 from rfl, clmul_step, show (3 >>> 1) = 1 from rfl,
      clmul_step, show (1 >>> 1) = 0 from rfl, clmul_zero_right]
    decide
  exact ⟨hval, hmod.2 0 (by decide) (by simp only [Set.mem_Ico]; omega),
    hmod.2 58 (by decide) (by change ¬(1 ≤ 58 ∧ 58 < 1 + packedWords 64 6 7); decide)⟩

/-- Shared-code native `ExecWithin 16` (`¬ReadsWidth`, `y ≠ x`) execution via
`realizes_initClmulTabGen`: ONE compiled `Code .exact r` builds both the `b_tri = 0` table and the
16-entry `b_tri = 2` table, preserving sentinels and matching `clientState` and `clientResult`. -/
theorem test_native_clmulTab_execWithin_shared_code :
    ∃ (r T₀ T₂ : ℕ) (f : Fin r) (src : Fin 5 → Fin r) (res : Fin 1 → Fin r) (c : Code .exact r)
      (x₀ y₀ x₂ y₂ : Data r),
      ¬c.ReadsWidth ∧
      x₀.regs ∘ src = WordEncoding.encode ((env₀, 0), 1) ∧ x₀.regs (res 0) = 0 ∧
      memoryState f x₀ = s₀ ∧ ExecWithin 16 c x₀ y₀ T₀ ∧
      memoryState f y₀ =
        (Memory.spec 16).clientState (memoryState f x₀) (initClmulTabGenProg ((env₀, 0), 1)) ∧
      (∀ i, y₀.regs (res i) =
        WordEncoding.encode ((Memory.spec 16).clientResult (memoryState f x₀)
          (initClmulTabGenProg ((env₀, 0), 1))) i) ∧
      y₀.regs (res 0) = 1 ∧ y₀.regs f = 3 ∧ ClmulTabRep 0 0 16 y₀.mem ∧
      y₀.mem 2 = 777 ∧ y₀ ≠ x₀ ∧
      x₂.regs ∘ src = WordEncoding.encode ((env₂, 0), 16) ∧ x₂.regs (res 0) = 0 ∧
      memoryState f x₂ = s₂ ∧ ExecWithin 16 c x₂ y₂ T₂ ∧
      memoryState f y₂ =
        (Memory.spec 16).clientState (memoryState f x₂) (initClmulTabGenProg ((env₂, 0), 16)) ∧
      (∀ i, y₂.regs (res i) =
        WordEncoding.encode ((Memory.spec 16).clientResult (memoryState f x₂)
          (initClmulTabGenProg ((env₂, 0), 16))) i) ∧
      y₂.regs (res 0) = 16 ∧ y₂.regs f = 8 ∧ ClmulTabRep 1 2 16 y₂.mem ∧
      readPacked 1 4 16 y₂.mem 15 = 5 ∧ readPacked 1 4 16 y₂.mem 11 = 6 ∧
      readPacked 1 4 16 y₂.mem 12 = 0 ∧ y₂.mem 0 = 555 ∧ y₂.mem 7 = 999 ∧ y₂ ≠ x₂ := by
  obtain ⟨n, C, emit, hspec⟩ := realizes_initClmulTabGen
  let r := 5 + (1 + n + 1) + 1
  let f : Fin r := ⟨5 + (1 + n + 1), by omega⟩
  let src : Fin 5 → Fin r := fun i => ⟨i.val, by omega⟩
  let tmp : Fin (1 + n + 1) → Fin r := fun j => ⟨5 + j.val, by omega⟩
  let res : Fin 1 → Fin r := fun i => tmp (Fin.castAdd (n + 1) i)
  obtain ⟨hnw, hrun⟩ := hspec f src tmp
    (fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only [tmp] at this; omega))
    (fun _ _ h => by have := congrArg Fin.val h; dsimp only [src, tmp] at this; omega)
    (fun _ h => by have := congrArg Fin.val h; dsimp only [tmp, f] at this; omega)
    (fun _ h => by have := congrArg Fin.val h; dsimp only [src, f] at this; omega)
  let mkX (d : (ClmulInitEnv × ℕ) × ℕ) (s : Memory.State) : Data r :=
    mkTestData (k := 5) f s.frontier (WordEncoding.encode d) s.mem
  have hmk_ms (d : (ClmulInitEnv × ℕ) × ℕ) (s : Memory.State) : memoryState f (mkX d s) = s :=
    mkTestData_memoryState (by dsimp only [f]; omega) _ _
  have hmk_src (d : (ClmulInitEnv × ℕ) × ℕ) (s : Memory.State) :
      (mkX d s).regs ∘ src = WordEncoding.encode d :=
    mkTestData_src (by omega) _ _
  have hmk_res0 (d : (ClmulInitEnv × ℕ) × ℕ) (s : Memory.State) : (mkX d s).regs (res 0) = 0 :=
    mkTestData_reg_zero (by dsimp only [res, tmp, Fin.castAdd]; omega)
      (fun h => by have := congrArg Fin.val h; dsimp only [res, tmp, f, Fin.castAdd] at this; omega)
      _ _
  obtain ⟨hsafe₀, hft₀⟩ := hspec₀
  obtain ⟨hsafe₂, hft₂⟩ := hspec₂
  obtain ⟨y₀, hex₀, hm₀, hout₀, _⟩ := hrun 16 ((env₀, 0), 1) (mkX ((env₀, 0), 1) s₀)
    (mkTestData_bounded (fun i => by fin_cases i <;> decide) hwf₀) (hmk_src _ _)
    (hmk_ms _ _ ▸ hsafe₀) (hmk_ms _ _ ▸ hft₀.validHistory)
  obtain ⟨y₂, hex₂, hm₂, hout₂, _⟩ := hrun 16 ((env₂, 0), 16) (mkX ((env₂, 0), 16) s₂)
    (mkTestData_bounded (fun i => by fin_cases i <;> decide) hwf₂) (hmk_src _ _)
    (hmk_ms _ _ ▸ hsafe₂) (hmk_ms _ _ ▸ hft₂.validHistory)
  obtain ⟨_, _, hres₀, hfr₀, _, hrep₀, _, hout₀2, _, _, hres₂, hfr₂, _, hrep₂, _, hp15, hp11, hp12,
      hout₂0, hout₂7⟩ := test_clmulTab_zero_and_two_bit_behavioral
  have hst₀ :
      memoryState f y₀ = (Memory.spec 0).clientState s₀ (initClmulTabGenProg ((env₀, 0), 1)) := by
    rw [hm₀, hmk_ms, clientState_width]
  have hst₂ :
      memoryState f y₂ = (Memory.spec 0).clientState s₂ (initClmulTabGenProg ((env₂, 0), 16)) := by
    rw [hm₂, hmk_ms, clientState_width]
  have hr₀ : y₀.regs (res 0) = 1 := by
    have h := hout₀ 0
    rw [hmk_ms, clientResult_width, hres₀] at h
    exact h
  have hr₂ : y₂.regs (res 0) = 16 := by
    have h := hout₂ 0
    rw [hmk_ms, clientResult_width, hres₂] at h
    exact h
  have hym₀ :
      y₀.mem = ((Memory.spec 0).clientState s₀ (initClmulTabGenProg ((env₀, 0), 1))).mem :=
    congrArg Memory.State.mem hst₀
  have hym₂ :
      y₂.mem = ((Memory.spec 0).clientState s₂ (initClmulTabGenProg ((env₂, 0), 16))).mem :=
    congrArg Memory.State.mem hst₂
  have hyf₀ : y₀.regs f = 3 := (congrArg Memory.State.frontier hst₀).trans hfr₀
  have hyf₂ : y₂.regs f = 8 := (congrArg Memory.State.frontier hst₂).trans hfr₂
  exact ⟨r, _, _, f, src, res, emit f src tmp, mkX ((env₀, 0), 1) s₀, y₀,
    mkX ((env₂, 0), 16) s₂, y₂, hnw, hmk_src _ _, hmk_res0 _ _, hmk_ms _ _, hex₀, hm₀, hout₀,
    hr₀, hyf₀, hym₀ ▸ hrep₀, hym₀ ▸ hout₀2,
    fun heq => by have h0 := hmk_res0 ((env₀, 0), 1) s₀; rw [← heq, hr₀] at h0; omega,
    hmk_src _ _, hmk_res0 _ _, hmk_ms _ _, hex₂, hm₂, hout₂, hr₂, hyf₂,
    hym₂ ▸ hrep₂, hym₂ ▸ hp15, hym₂ ▸ hp11, hym₂ ▸ hp12, hym₂ ▸ hout₂0, hym₂ ▸ hout₂7,
    fun heq => by have h0 := hmk_res0 ((env₂, 0), 16) s₂; rw [← heq, hr₂] at h0; omega⟩

end CslibFrontierTests.DataStructure.WordRAM.SubconstantClmulTab
