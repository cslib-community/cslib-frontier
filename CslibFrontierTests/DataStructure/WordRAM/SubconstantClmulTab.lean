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
* shared-code native `ExecWithin 16` (`¬ReadsWidth`, `y₂ ≠ x₂`) execution via
  `realizes_initClmulTabGen` running ONE compiled `Code .exact r` on both `b_tri = 0` and
  `b_tri = 2` with explicit initial-state, `clientState`, `readPacked`, and sentinel checks in the
  theorem statement.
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
private abbrev layout₀ : TableLayout := clmulLayout 0 0 16

private def m₂ : ℕ → ℕ := fun a => if a = 0 then 555 else if a = 7 then 999 else 0
private def s₂ : Memory.State := ⟨m₂, 8⟩
private abbrev layout₂ : TableLayout := clmulLayout 1 2 16

private theorem hwf₀ : Memory.WellFormed 16 s₀ :=
  ⟨by decide, fun a => by dsimp only [Fits, s₀, m₀]; split_ifs <;> decide⟩

private theorem hwf₂ : Memory.WellFormed 16 s₂ :=
  ⟨by decide, fun a => by dsimp only [Fits, s₂, m₂]; split_ifs <;> decide⟩

private theorem hspec₀ :
    Memory.FramedTriple 16 s₀ (initClmulTabGenProg (0, layout₀)) (6 * 1)
      (Set.Ico 0 (0 + packedWords 1 0 16)) fun _ t =>
        t.frontier = 3 ∧ Memory.WellFormed 16 t ∧ ClmulTabRep 0 0 16 t.mem :=
  initClmulTabGenProg_framedTriple (w := 16) (clmulBase := 0) (b_tri := 0) (s₀ := s₀)
    hwf₀ (by change 0 + packedWords 1 0 16 ≤ 3; decide)

private theorem hspec₂ :
    Memory.FramedTriple 16 s₂ (initClmulTabGenProg (2, layout₂)) (6 * 16)
      (Set.Ico 1 (1 + packedWords 16 4 16)) fun _ t =>
        t.frontier = 8 ∧ Memory.WellFormed 16 t ∧ ClmulTabRep 1 2 16 t.mem :=
  initClmulTabGenProg_framedTriple (w := 16) (clmulBase := 1) (b_tri := 2) (s₀ := s₂)
    hwf₂ (by change 1 + packedWords 16 4 16 ≤ 8; decide)

/-- Behavioral `initClmulTabGenProg_framedTriple` checks at `w = 16` for `b_tri = 0` (`1` entry)
and `b_tri = 2` (`16` entries at `clmulBase = 1` with sentinels `mem 0 = 555`, `mem 7 = 999`),
verifying concrete `readPacked` carryless products, `ClmulTabRep`, `ClmulTabRep.congr`, and frame
preservation. -/
theorem test_clmulTab_zero_and_two_bit_behavioral :
    let p₀ := initClmulTabGenProg (0, layout₀)
    let t₀ := (Memory.spec 0).clientState s₀ p₀
    let p₂ := initClmulTabGenProg (2, layout₂)
    let t₂ := (Memory.spec 0).clientState s₂ p₂
    let m₂Mut : ℕ → ℕ := fun a => if a = 0 then 1234 else if a = 7 then 4321 else t₂.mem a
    memoryCost p₀ s₀ ≤ 6 ∧
    t₀.frontier = 3 ∧ Memory.WellFormed 16 t₀ ∧ ClmulTabRep 0 0 16 t₀.mem ∧
    readPacked 0 0 16 t₀.mem 0 = 0 ∧ t₀.mem 2 = 777 ∧
    memoryCost p₂ s₂ ≤ 96 ∧
    t₂.frontier = 8 ∧ Memory.WellFormed 16 t₂ ∧ ClmulTabRep 1 2 16 t₂.mem ∧
    ClmulTabRep 1 2 16 m₂Mut ∧
    readPacked 1 4 16 t₂.mem 15 = 5 ∧
    readPacked 1 4 16 t₂.mem 11 = 6 ∧
    readPacked 1 4 16 t₂.mem 12 = 0 ∧
    t₂.mem 0 = 555 ∧ t₂.mem 7 = 999 := by
  intro p₀ t₀ p₂ t₂ m₂Mut
  obtain ⟨_, hcost₀_w, hmod₀, hfr₀, hwf₀', hrep₀⟩ := framedTriple_iff.mp hspec₀
  obtain ⟨_, hcost₂_w, hmod₂, hfr₂, hwf₂', hrep₂⟩ := framedTriple_iff.mp hspec₂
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
  exact ⟨hcost₀, hfr₀, hwf₀', hrep₀,
    by simpa only [StorageBackend.bitPacked_read] using
      (hrep₀ 0 (by decide)).trans (by change clmul 0 0 = 0; exact clmul_zero_right 0),
    hout₀2, hcost₂, hfr₂, hwf₂', hrep₂, hcongr₂, hp15, hp11, hp12, hout₂0, hout₂7⟩

/-- At word width seven, entry 31 starts at bit 186 and stores nonzero bits in both words. -/
theorem test_clmulTab_straddles_words :
    let s : Memory.State := ⟨fun a => if a = 0 then 109 else if a = 58 then 77 else 0, 59⟩
    let p := initClmulTabGenProg (3, clmulLayout 1 3 7)
    let out := (Memory.spec 7).clientState s p
    readPacked 1 6 7 out.mem 31 = 9 ∧ out.mem 0 = 109 ∧ out.mem 58 = 77 := by
  intro s p out
  have hwf : Memory.WellFormed 7 s :=
    ⟨by decide, fun a => by dsimp only [Fits, s]; split_ifs <;> decide⟩
  have hft := initClmulTabGenProg_framedTriple (w := 7) (clmulBase := 1) (b_tri := 3) hwf
    (by decide)
  obtain ⟨_, _, hmod, _, _, hrep⟩ := framedTriple_iff.mp hft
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

/-- Shared-code native `ExecWithin 16` (`¬ReadsWidth`, `y₂ ≠ x₂`) execution via
`realizes_initClmulTabGen`: ONE compiled `Code .exact r` builds both the `b_tri = 0` table and the
16-entry `b_tri = 2` table, preserving sentinels and matching `clientState`. -/
theorem test_native_clmulTab_execWithin_shared_code :
    ∃ (r T₀ T₂ : ℕ) (f : Fin r) (src : Fin 5 → Fin r) (c : Code .exact r)
      (x₀ y₀ x₂ y₂ : Data r),
      ¬c.ReadsWidth ∧
      x₀.regs ∘ src =
        appendWords (WordEncoding.encode (α := ℕ)) tableLayoutWords (0, layout₀) ∧
      memoryState f x₀ = s₀ ∧ ExecWithin 16 c x₀ y₀ T₀ ∧
      memoryState f y₀ =
        (Memory.spec 16).clientState (memoryState f x₀) (initClmulTabGenProg (0, layout₀)) ∧
      y₀.regs f = 3 ∧ ClmulTabRep 0 0 16 y₀.mem ∧ y₀.mem 2 = 777 ∧
      x₂.regs ∘ src =
        appendWords (WordEncoding.encode (α := ℕ)) tableLayoutWords (2, layout₂) ∧
      memoryState f x₂ = s₂ ∧ ExecWithin 16 c x₂ y₂ T₂ ∧
      memoryState f y₂ =
        (Memory.spec 16).clientState (memoryState f x₂) (initClmulTabGenProg (2, layout₂)) ∧
      y₂.regs f = 8 ∧ ClmulTabRep 1 2 16 y₂.mem ∧
      readPacked 1 4 16 y₂.mem 15 = 5 ∧ readPacked 1 4 16 y₂.mem 11 = 6 ∧
      readPacked 1 4 16 y₂.mem 12 = 0 ∧ y₂.mem 0 = 555 ∧ y₂.mem 7 = 999 ∧ y₂ ≠ x₂ := by
  obtain ⟨n, C, emit, hspec⟩ := realizes_initClmulTabGen.toRealizes
  let enc := appendWords (WordEncoding.encode (α := ℕ)) tableLayoutWords
  let r := 5 + (0 + n + 1) + 1
  let f : Fin r := ⟨5 + (0 + n + 1), by omega⟩
  let src : Fin 5 → Fin r := fun i => ⟨i.val, by omega⟩
  let tmp : Fin (0 + n + 1) → Fin r := fun j => ⟨5 + j.val, by omega⟩
  obtain ⟨hnw, hrun⟩ := hspec f src tmp
    (fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only [tmp] at this; omega))
    (fun _ _ h => by have := congrArg Fin.val h; dsimp only [src, tmp] at this; omega)
    (fun _ h => by have := congrArg Fin.val h; dsimp only [tmp, f] at this; omega)
    (fun _ h => by have := congrArg Fin.val h; dsimp only [src, f] at this; omega)
  let mkX (d : ℕ × TableLayout) (s : Memory.State) : Data r :=
    mkTestData (k := 5) f s.frontier (enc d) s.mem
  have hmk_ms (d : ℕ × TableLayout) (s : Memory.State) : memoryState f (mkX d s) = s :=
    mkTestData_memoryState (by dsimp only [f]; omega) _ _
  have hmk_src (d : ℕ × TableLayout) (s : Memory.State) : (mkX d s).regs ∘ src = enc d :=
    mkTestData_src (by omega) _ _
  have hok₀ : layout₀.Ok StorageBackend.bitPacked.toStorageOps s₀.frontier := by
    simp [StorageBackend.bitPacked_ok, layout₀, s₀, packedWords]
  have hok₂ : layout₂.Ok StorageBackend.bitPacked.toStorageOps s₂.frontier := by
    simp [StorageBackend.bitPacked_ok, layout₂, s₂, packedWords]
  obtain ⟨y₀, hex₀, hm₀, _, _⟩ := hrun 16 (0, layout₀) (mkX (0, layout₀) s₀)
    (mkTestData_bounded (fun i => by fin_cases i <;> decide) hwf₀) (hmk_src _ _)
    (hmk_ms _ _ ▸ ⟨rfl, hok₀, rfl, rfl⟩) (hmk_ms _ _ ▸ hspec₀.validHistory)
  obtain ⟨y₂, hex₂, hm₂, _, _⟩ := hrun 16 (2, layout₂) (mkX (2, layout₂) s₂)
    (mkTestData_bounded (fun i => by fin_cases i <;> decide) hwf₂) (hmk_src _ _)
    (hmk_ms _ _ ▸ ⟨rfl, hok₂, rfl, rfl⟩) (hmk_ms _ _ ▸ hspec₂.validHistory)
  obtain ⟨_, hfr₀, _, hrep₀, _, hout₀2, _, hfr₂, _, hrep₂, _, hp15, hp11, hp12,
      hout₂0, hout₂7⟩ := test_clmulTab_zero_and_two_bit_behavioral
  have hst₀ :
      memoryState f y₀ = (Memory.spec 0).clientState s₀ (initClmulTabGenProg (0, layout₀)) := by
    rw [hm₀, hmk_ms, clientState_width]
  have hst₂ :
      memoryState f y₂ = (Memory.spec 0).clientState s₂ (initClmulTabGenProg (2, layout₂)) := by
    rw [hm₂, hmk_ms, clientState_width]
  have hym₀ : y₀.mem = ((Memory.spec 0).clientState s₀ (initClmulTabGenProg (0, layout₀))).mem :=
    congrArg Memory.State.mem hst₀
  have hym₂ : y₂.mem = ((Memory.spec 0).clientState s₂ (initClmulTabGenProg (2, layout₂))).mem :=
    congrArg Memory.State.mem hst₂
  have hyf₀ : y₀.regs f = 3 := (congrArg Memory.State.frontier hst₀).trans hfr₀
  have hyf₂ : y₂.regs f = 8 := (congrArg Memory.State.frontier hst₂).trans hfr₂
  refine ⟨r, _, _, f, src, emit f src tmp, mkX (0, layout₀) s₀, y₀,
    mkX (2, layout₂) s₂, y₂, hnw, hmk_src _ _, hmk_ms _ _, hex₀, hm₀,
    hyf₀, hym₀ ▸ hrep₀, hym₀ ▸ hout₀2,
    hmk_src _ _, hmk_ms _ _, hex₂, hm₂,
    hyf₂, hym₂ ▸ hrep₂, hym₂ ▸ hp15, hym₂ ▸ hp11, hym₂ ▸ hp12, hym₂ ▸ hout₂0, hym₂ ▸ hout₂7, ?_⟩
  intro heq
  have hmem15 := congrArg (fun d => readPacked 1 4 16 d.mem 15) heq
  have hy15 : readPacked 1 4 16 y₂.mem 15 = 5 := hym₂ ▸ hp15
  have hx15 : readPacked 1 4 16 (mkX (2, layout₂) s₂).mem 15 = 0 :=
    readPacked_eq_zero_of_zero_range (N := 16) (by decide) (by decide) fun a ha1 ha2 => by
      have hp : packedWords 16 4 16 = 6 := by decide
      have hm : (mkX (2, layout₂) s₂).mem a = s₂.mem a :=
        congrArg (fun u => u.mem a) (hmk_ms (2, layout₂) s₂)
      rw [hm]
      dsimp only [s₂, m₂]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  omega

end CslibFrontierTests.DataStructure.WordRAM.SubconstantClmulTab
