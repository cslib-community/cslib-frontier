/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaInitProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaOpsProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaTickProg
import CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPageArenaBase

/-!
# Concrete Invariant and Native Word-RAM Tests for `PageArenaTickProg`

Reuses `testPgL`, `oneItemMem`, and `wellFormed_oneItemMem` from
`ResizableSuccinctWhpPageArenaBase` together with `pageInitTailBatchProg` and
`pageSwapTailSlotsProg` to verify:
1. Native `ExecBounded 12` + `¬Code.ReadsWidth` + `y ≠ x` execution of
   `pageRunTicksBatchProg (tickTestPgL, 2)` from a `WellBalanced` 88-item state
   (`tailCount false = 88`, `job = .idle`) whose first two tail slots were transposed via
   `pageSwapTailSlotsProg`, launching `.promote false 0` on tick `1` and executing a nontrivial
   `[⟨1, 0⟩]` swap across nonzero seeded items on tick `2` alongside
   `iterSwaps PagePairState.tick 2` and `arenaPairAt` preservation over all `p < tickTestPgL.nCap`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPageArenaTick

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
open CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpTestSupport
open CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPageArenaBase

/-- `testPgL` widened to `maxPages = 6`, `nCap = 128`, `offTail = 24`, `itemBase = 500` so
`tailCount = 88` fits under `nCap ≤ (maxPages - 2) * pgB` inside `frontier = 700`. -/
private def tickTestPgL : PageArenaLayout :=
  { testPgL with maxPages := 6, nCap := 128, offTail := 24, itemBase := 500 }

private theorem valid_tickTestPgL : tickTestPgL.Valid 12 where
  hwEq := rfl
  hptrB := by decide
  hqBits := by decide
  hvBits := by decide
  hpgB := by decide
  hpgTail := by decide
  hmaxPages := by decide
  hmaxPagesCap := by decide
  hnCapPages := by decide
  hnCapFit := by decide
  hdisjHdrDir := Set.disjoint_left.mpr fun _ h1 h2 => by
    simp only [tickTestPgL, testPgL, PageArenaLayout.hdrSet, PageArenaLayout.dirSet,
      Set.mem_Ico] at h1 h2
    have hpw : packedWords (4 * 6) 10 12 ≤ 24 := by decide
    omega
  hdisjHdrTail := Set.disjoint_left.mpr fun _ h1 h2 => by
    simp only [tickTestPgL, testPgL, PageArenaLayout.hdrSet, PageArenaLayout.tailSet,
      Set.mem_Ico] at h1 h2
    have hpw : packedWords (16 * 32) 10 12 = 429 := by decide
    omega
  hdisjHdrItem := Set.disjoint_left.mpr fun _ h1 h2 => by
    simp only [tickTestPgL, testPgL, PageArenaLayout.hdrSet, PageArenaLayout.itemSet,
      Set.mem_Ico] at h1 h2
    have hpw : packedWords 128 (8 + 4) 12 ≤ 150 := by decide
    omega
  hdirTail := by decide
  htailItem := by decide

private theorem inFrontier_tickTestPgL : tickTestPgL.inFrontier 700 :=
  ⟨by decide, by decide, by decide, by decide⟩

private theorem fits_runTicks_tickTestPgL (i : Fin 13) :
    Fits 12 (WordEncoding.encode (α := PageArenaLayout × ℕ) (tickTestPgL, 2) i) := by
  fin_cases i <;> decide

private example (i : Fin 12) :
    WordEncoding.encode (α := PageArenaLayout × ℕ) (tickTestPgL, 2) (Fin.castAdd 1 i) =
      encPageArenaLayout tickTestPgL i := by
  fin_cases i <;> rfl

/-- Ground memory image with `pageSize = 32`, `tailCount false = 88`, and nonzero item slots at
`itemBase` (`500`, `501`). -/
private def promoteSeedMem : ℕ → ℕ :=
  Function.update (Function.update (Function.update oneItemMem 5 88) 500 291) 501 74

private theorem wellFormed_promoteSeedMem : Memory.WellFormed 12 ⟨promoteSeedMem, 700⟩ :=
  ⟨by decide, fun a => by
    simp only [promoteSeedMem, Function.update_apply]
    split_ifs <;> first | decide | exact wellFormed_oneItemMem.mem_fits a⟩

/-- Native `ExecBounded 12` + `¬Code.ReadsWidth` + `y ≠ x` execution of
`pageRunTicksBatchProg (tickTestPgL, 2)` after a `pageSwapTailSlotsProg (0, 1)` setup step,
launching `.promote false 0` on tick `1` and running the nontrivial `[⟨1, 0⟩]` promotion swap
to `.promote false 1` on tick `2`. -/
private theorem runTicks_promote_native :
    let sInit := (Memory.spec 12).clientState ⟨promoteSeedMem, 700⟩
      (pageInitTailBatchProg (((tickTestPgL, 0), 0), 88))
    let s₀ := (Memory.spec 12).clientState sInit (pageSwapTailSlotsProg (tickTestPgL, (0, 1)))
    let s₁ := (Memory.spec 12).clientState s₀ (pageRunTicksBatchProg (tickTestPgL, 2))
    let res := iterSwaps PagePairState.tick 2 (extractPagePair tickTestPgL s₀.mem)
    extractPageUnperm tickTestPgL s₁.mem = ⟨res.1, 0, 0, 0⟩ ∧
    (extractPagePair tickTestPgL s₁.mem).job = .promote false 1 ∧
    res.2 = [⟨1, 0⟩] ∧
    arenaPairAt tickTestPgL s₀.mem 0 ≠ (0, 0) ∧
    arenaPairAt tickTestPgL s₁.mem 0 ≠ (0, 0) ∧
    arenaPairAt tickTestPgL s₁.mem 0 ≠ arenaPairAt tickTestPgL s₀.mem 0 ∧
    (∀ p < tickTestPgL.nCap,
      arenaPairAt tickTestPgL s₁.mem p = applySwaps res.2 (arenaPairAt tickTestPgL s₀.mem) p) ∧
    ∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 13 → Fin r)
      (_out : Fin 0 → Fin r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.mem = s₀.mem ∧ x.regs fr = 700 ∧
      x.regs ∘ src = WordEncoding.encode (α := PageArenaLayout × ℕ) (tickTestPgL, 2) ∧
      ExecBounded 12 (y.regs fr) c x y
        (C * (memoryCost (pageRunTicksBatchProg (tickTestPgL, 2)) (memoryState fr x) + 1)) ∧
      memoryState fr y = s₁ ∧ y ≠ x := by
  intro sInit s₀ s₁ res
  have hw12 : tickTestPgL.w = 12 := rfl
  have hpgB : tickTestPgL.pgB = 32 := rfl
  have hi := pageInitTailBatchProg_framedTriple (L := tickTestPgL) (s := ⟨promoteSeedMem, 700⟩)
    wellFormed_promoteSeedMem valid_tickTestPgL inFrontier_tickTestPgL (n₀ := 0) (by decide)
    (cur := 0) (by decide) 88
  rw [hw12] at hi
  have hwfInit : Memory.WellFormed 12 sInit := hi.post.2.1
  have hfrInit : sInit.frontier = 700 := hi.post.2.2.1
  have hhdr : ∀ k < 14, sInit.mem k = promoteSeedMem k := fun k hk =>
    hi.modifies.2 k (by dsimp only; omega) fun hm =>
      Set.disjoint_left.mp valid_tickTestPgL.hdisjHdrTail ⟨Nat.zero_le _, hk⟩ hm
  have hpsInit : (extractPagePair tickTestPgL sInit.mem).pageSize = 32 := by
    simpa [extractPagePair, promoteSeedMem, oneItemMem, tickTestPgL, testPgL] using
      hhdr 2 (by decide)
  have hfpInit : ∀ s, (extractPagePair tickTestPgL sInit.mem).fullPages s = 0 := fun s => by
    cases s <;> simp [extractPagePair, hhdr 3 (by decide), hhdr 4 (by decide),
      promoteSeedMem, oneItemMem, tickTestPgL, testPgL]
  have htcInit :
      (extractPagePair tickTestPgL sInit.mem).tailCount = fun s => if s then 0 else 88 := by
    ext s
    cases s <;> simp [extractPagePair, hhdr 5 (by decide), hhdr 6 (by decide),
      promoteSeedMem, oneItemMem, tickTestPgL, testPgL]
  have hthInit : ∀ s, (extractPagePair tickTestPgL sInit.mem).tailHead s = 0 := fun s => by
    cases s <;> simp [extractPagePair, hhdr 7 (by decide), hhdr 8 (by decide),
      promoteSeedMem, oneItemMem, tickTestPgL, testPgL]
  have hjobInit : (extractPagePair tickTestPgL sInit.mem).job = .idle := by
    simp [extractPagePair, hhdr 9 (by decide), promoteSeedMem, oneItemMem, tickTestPgL, testPgL,
      decodePageJob]
  have hqb : pageInitTailQbMod tickTestPgL 0 = 0 := by decide
  have htrInit : ∀ k < 88, (extractPagePair tickTestPgL sInit.mem).tailRes false k = k :=
    fun k hk => by
    have h := hi.post.2.2.2.1 k (Nat.zero_le k) (by rw [hpgB]; omega) false
    rwa [hqb, Nat.zero_add, Nat.mod_eq_of_lt (by rw [hpgB]; omega)] at h
  have htoInit : ∀ p < 88, (extractPagePair tickTestPgL sInit.mem).tailOwnerSide p = false ∧
      (extractPagePair tickTestPgL sInit.mem).tailOwnerRing p = p := fun p hp => by
    have h := hi.post.2.2.2.2.1 p (Nat.zero_le p) (by rw [hpgB]; omega)
    rwa [hqb, Nat.sub_zero, hpgB, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
  have hsf (s : Bool) {t : ℕ} (ht : t < (extractPagePair tickTestPgL sInit.mem).tailCount s) :
      s = false ∧ t < 88 := by
    rw [htcInit] at ht
    cases s <;> simp_all
  have hvInit : (extractPagePair tickTestPgL sInit.mem).Valid :=
    { pageSize_pos := by omega
      tailCount_lt := fun s => by cases s <;> simp [htcInit, hpsInit]
      tailHead_lt := fun s => by simp [hthInit, hpsInit]
      page_lt := fun _ _ h => absurd (hfpInit _ ▸ h) (Nat.not_lt_zero _)
      pageOf_owner := fun _ h => by simp [PagePairState.totalPages, hfpInit] at h
      owner_pageOf := fun _ _ h => absurd (hfpInit _ ▸ h) (Nat.not_lt_zero _)
      tailRes_lt := fun s t ht => by
        rcases hsf s ht with ⟨rfl, ht'⟩
        rw [PagePairState.ringSlot, hthInit, hpsInit, Nat.zero_add,
          Nat.mod_eq_of_lt (by omega : t < 4 * 32), htrInit t ht']
        omega
      tail_lt := fun s t ht => by
        rcases hsf s ht with ⟨rfl, ht'⟩
        simp only [PagePairState.tailPhys, PagePairState.ringSlot, PagePairState.totalPages,
          PagePairState.totalItems, PagePairState.virtLen, hfpInit, htcInit, hthInit, hpsInit,
          denseOfCirc, Nat.zero_add, Nat.zero_mul, Nat.zero_mod, Nat.sub_zero,
          Bool.false_eq_true, ↓reduceIte]
        rw [ite_eq_right (by decide : 8 * 32 ≠ 0), Nat.mod_eq_of_lt (by omega : t < 4 * 32),
          htrInit t ht', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : t < 8 * 32)]
        omega
      owner_tail := fun s t ht => by
        rcases hsf s ht with ⟨rfl, ht'⟩
        simp only [PagePairState.ringSlot, hthInit, hpsInit, Nat.zero_add,
          Nat.mod_eq_of_lt (by omega : t < 4 * 32), htrInit t ht']
        exact htoInit t ht'
      tail_owner := fun p _ hhi => by
        simp only [PagePairState.totalItems, PagePairState.virtLen, hfpInit, htcInit, hpsInit,
          Nat.zero_mul, Nat.zero_add, Bool.false_eq_true, ↓reduceIte] at hhi
        simp only [hpsInit, Nat.mod_eq_of_lt (by omega : p < 8 * 32), (htoInit p hhi).1,
          (htoInit p hhi).2, PagePairState.tailPhys, PagePairState.ringSlot,
          PagePairState.totalPages, hfpInit, hthInit, denseOfCirc, circOffset,
          Nat.zero_add, Nat.zero_mul, Nat.zero_mod, Nat.sub_zero]
        rw [ite_eq_right (by decide : 4 * 32 ≠ 0), ite_eq_right (by decide : 8 * 32 ≠ 0),
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : p < 4 * 32),
          Nat.mod_eq_of_lt (by omega : p < 4 * 32), htrInit p hhi,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : p < 8 * 32)]
        exact ⟨by omega, by rw [htcInit]; exact hhi, rfl⟩ }
  have hsw := pageSwapTailSlotsProg_framedTriple (L := tickTestPgL) (s := sInit)
    hwfInit valid_tickTestPgL (hfrInit.symm ▸ inFrontier_tickTestPgL)
    (hpsInit.trans hpgB.symm) (p₁ := 0) (p₂ := 1) (by decide) (by decide)
    (by rw [hpgB]; simp [(htoInit 0 (by decide)).2])
    (by rw [hpgB]; simp [(htoInit 1 (by decide)).2])
  rw [hw12] at hsw
  obtain ⟨_, hwf0, hfr0_eq, hu0, har0⟩ := hsw.post
  have hfr0 : s₀.frontier = 700 := hfr0_eq.trans hfrInit
  have hs0_st : extractPagePair tickTestPgL s₀.mem =
      ((extractPagePair tickTestPgL sInit.mem).swapTailSlots 0 1).1 :=
    congrArg PageUnpermState.st hu0
  have htiInit : (extractPagePair tickTestPgL sInit.mem).totalItems = 88 := by
    simp [PagePairState.totalItems, PagePairState.virtLen, hfpInit, htcInit, hpsInit]
  obtain ⟨hv0_raw, hps1, hfp1, htc1, _, _, _, _, hjob1, _, _, htp_f, _⟩ :=
    PagePairState.swapTailSlots_spec.{0} hvInit (p₁ := 0) (p₂ := 1)
      (by simp [PagePairState.totalPages, hfpInit]) (by omega)
      (by simp [PagePairState.totalPages, hfpInit]) (by omega)
  have hps0 : (extractPagePair tickTestPgL s₀.mem).pageSize = 32 := hs0_st ▸ hps1.trans hpsInit
  have hfp0 : ∀ s, (extractPagePair tickTestPgL s₀.mem).fullPages s = 0 := hs0_st ▸ hfp1 ▸ hfpInit
  have htc0 : (extractPagePair tickTestPgL s₀.mem).tailCount = fun s => if s then 0 else 88 :=
    hs0_st ▸ htc1 ▸ htcInit
  have hjob0 : (extractPagePair tickTestPgL s₀.mem).job = .idle := hs0_st ▸ hjob1.trans hjobInit
  have hd0 : PagePairState.DriftInv (extractPagePair tickTestPgL s₀.mem) 0 :=
    { valid := hs0_st.symm ▸ hv0_raw
      pageSize_ge := by omega
      jobValid := by simp [PagePairState.JobValid, hjob0]
      slack_le := by decide
      pot_bound := by simp [hjob0, PagePairState.phi, PagePairState.dev, hps0, hfp0, htc0]
      side_bound := by simp [PagePairState.ActiveSideBound, hjob0] }
  have hti0 : (extractPagePair tickTestPgL s₀.mem).totalItems ≤ tickTestPgL.nCap := by
    change (extractPagePair tickTestPgL s₀.mem).totalItems ≤ 128
    simp only [PagePairState.totalItems, PagePairState.virtLen, hfp0, htc0, hps0]
    decide
  have htb := pageRunTicksBatchProg_framedTriple (L := tickTestPgL) (s := s₀)
    hwf0 valid_tickTestPgL (hfr0.symm ▸ inFrontier_tickTestPgL) hd0 hps0 hti0 2
  rw [hw12] at htb
  obtain ⟨_, _, _, hu1, har1⟩ := htb.post
  obtain ⟨r, C, c, fr, src, out, x, y, hnw, _, hxmem, hxfr, hsrc, _, hy, hms_y, _⟩ :=
    runNativeBounded realizesBounded_pageRunTicksBatch (w := 12) (fr := 700)
      (d := (tickTestPgL, 2)) (xMem := s₀.mem) (hfr0 ▸ hwf0.frontier_fits)
      hwf0.mem_fits fits_runTicks_tickTestPgL
      ⟨valid_tickTestPgL, hfr0.symm ▸ inFrontier_tickTestPgL⟩
      ((show s₀ = ⟨s₀.mem, 700⟩ from Memory.State.ext rfl hfr0) ▸ htb.validHistory)
  have hms : memoryState fr x = s₀ := Memory.State.ext hxmem (hxfr.trans hfr0.symm)
  have hys1 : memoryState fr y = s₁ := hms_y.trans (congrArg (fun st =>
    (Memory.spec 12).clientState st (pageRunTicksBatchProg (tickTestPgL, 2))) hms)
  have htp0 : (extractPagePair tickTestPgL s₀.mem).tailPhys false 0 = 1 := by
    rw [hs0_st, htp_f false 0 (by rw [htcInit]; decide)]
    simp [PagePairState.tailPhys, PagePairState.ringSlot, PagePairState.totalPages,
      hfpInit, hthInit, hpsInit, denseOfCirc, htrInit 0 (by decide)]
  have hres : res.1.job = .promote false 1 ∧ res.2 = [⟨1, 0⟩] := by
    dsimp only [res, iterSwaps, PagePairState.tick, PagePairState.tickOne]
    rw [hjob0]
    dsimp only
    rw [PagePairState.maybeStartJob_of_idle hjob0,
      show (extractPagePair tickTestPgL s₀.mem).startSideJob false = some (.promote false 0) by
        simp [PagePairState.startSideJob, htc0, hps0]]
    dsimp only
    rw [show ({ extractPagePair tickTestPgL s₀.mem with job := .promote false 0 } :
        PagePairState).tailPhys false 0 = 1 from htp0]
    simp only [PagePairState.totalPages, hfp0, hps0, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    rw [PagePairState.swapTailSlots_of_ne _ (by decide)]
    dsimp only
    rw [ite_eq_left (by decide : 0 < 32), PagePairState.maybeStartJob_of_ne_idle (by simp)]
    exact ⟨rfl, rfl⟩
  have hsw_list : ((extractPageUnperm tickTestPgL sInit.mem).st.swapTailSlots 0 1).2 = [⟨0, 1⟩] :=
    congrArg Prod.snd (PagePairState.swapTailSlots_of_ne _ (by decide))
  have harInit : ∀ p < tickTestPgL.nCap,
      arenaPairAt tickTestPgL sInit.mem p = arenaPairAt tickTestPgL promoteSeedMem p :=
    fun _ hp => arenaPairAt_congr valid_tickTestPgL.hw_pos (fun _ ha =>
      hi.modifies.2 _ (inFrontier_tickTestPgL.mem_owned_lt (Or.inr ha)) fun hm =>
        Set.disjoint_left.mp valid_tickTestPgL.disjoint_item_meta ha (Or.inr hm)) hp
  have hs0_pair0 :
      arenaPairAt tickTestPgL s₀.mem 0 = arenaPairAt tickTestPgL promoteSeedMem 1 := by
    rw [har0 0 (by decide), hsw_list]
    simp [PhysSwap.apply, harInit 1 (by decide)]
  have hs1_pair0 :
      arenaPairAt tickTestPgL s₁.mem 0 = arenaPairAt tickTestPgL promoteSeedMem 0 := by
    rw [har1 0 (by decide), show
      (iterSwaps PagePairState.tick 2 (extractPageUnperm tickTestPgL s₀.mem).st).2 = [⟨1, 0⟩] from
        hres.2,
      applySwaps_cons, applySwaps_nil, PhysSwap.apply]
    rw [ite_eq_right (by decide), Function.update_self, har0 1 (by decide), hsw_list]
    simp [PhysSwap.apply, harInit 0 (by decide)]
  have hseed_pairs : arenaPairAt tickTestPgL promoteSeedMem 1 ≠ (0, 0) ∧
      arenaPairAt tickTestPgL promoteSeedMem 0 ≠ (0, 0) ∧
      arenaPairAt tickTestPgL promoteSeedMem 0 ≠ arenaPairAt tickTestPgL promoteSeedMem 1 := by
    decide
  have hs1_eq : extractPagePair tickTestPgL s₁.mem = res.1 := congrArg PageUnpermState.st hu1
  have hs1_job : (extractPagePair tickTestPgL s₁.mem).job = .promote false 1 := hs1_eq ▸ hres.1
  have hu1' : extractPageUnperm tickTestPgL s₁.mem = ⟨res.1, 0, 0, 0⟩ := by
    have hcl (k : ℕ) (hk : k < 14) (hz : promoteSeedMem k = 0) : sInit.mem k = 0 :=
      (hhdr k hk).trans hz
    rw [hu1,
      show (extractPageUnperm tickTestPgL s₀.mem).cleanPhase = 0 from
        (congrArg PageUnpermState.cleanPhase hu0).trans (hcl 0 (by decide) (by decide)),
      show (extractPageUnperm tickTestPgL s₀.mem).cleanVp = 0 from
        (congrArg PageUnpermState.cleanVp hu0).trans (hcl 1 (by decide) (by decide)),
      show (extractPageUnperm tickTestPgL s₀.mem).cleanOff = 0 from
        (congrArg PageUnpermState.cleanOff hu0).trans (hcl 12 (by decide) (by decide))]
    rfl
  refine ⟨hu1', hs1_job, hres.2, hs0_pair0 ▸ hseed_pairs.1, hs1_pair0 ▸ hseed_pairs.2.1,
    by rw [hs1_pair0, hs0_pair0]; exact hseed_pairs.2.2,
    har1, r, C, c, fr, src, out, x, y, hnw, hxmem, hxfr, hsrc, hy, hys1, fun heq => ?_⟩
  have hjob_eq := congrArg (fun d : Data r => (extractPagePair tickTestPgL d.mem).job) heq
  rw [show y.mem = s₁.mem from congrArg Memory.State.mem hys1, hxmem, hs1_job, hjob0] at hjob_eq
  exact PageJob.noConfusion hjob_eq

end CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPageArenaTick
