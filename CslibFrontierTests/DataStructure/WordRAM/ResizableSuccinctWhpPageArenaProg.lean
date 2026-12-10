/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaProg
import CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPageArenaBase

/-!
# Concrete Round-Trip and Native Word-RAM Tests for `PageArenaProg`

Reuses `testPgL`, `valid_testPgL`, `inFrontier_testPgL`, `fits_testPgL`, `oneItemMem`,
`wellFormed_oneItemMem`, and `inv_oneItemMem` from `ResizableSuccinctWhpPageArenaBase` via plain
`import` to verify:
1. `appendSlot` + `popBackSlot` round-trip via `pageAppendBoundedProg_framedTriple` and
   `pagePopBackBoundedProg_framedTriple`, checking `virtLen`, `totalItems`, and virtual
   readback.
2. Genuine non-no-op native `ExecBounded 12` + `¬Code.ReadsWidth` + `y ≠ x` +
   `memoryState fr y = s₁` execution of `pageAppendBoundedProg (testPgL, (0, (42, 7)))`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPageArenaProg

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
open CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpTestSupport
open CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPageArenaBase

private theorem fits_append_testPgL (i : Fin 15) :
    Fits 12 (WordEncoding.encode (α := PageArenaLayout × (ℕ × (ℕ × ℕ)))
      (testPgL, (0, (42, 7))) i) := by
  fin_cases i
  · exact fits_testPgL ⟨0, by decide⟩
  · exact fits_testPgL ⟨1, by decide⟩
  · exact fits_testPgL ⟨2, by decide⟩
  · exact fits_testPgL ⟨3, by decide⟩
  · exact fits_testPgL ⟨4, by decide⟩
  · exact fits_testPgL ⟨5, by decide⟩
  · exact fits_testPgL ⟨6, by decide⟩
  · exact fits_testPgL ⟨7, by decide⟩
  · exact fits_testPgL ⟨8, by decide⟩
  · exact fits_testPgL ⟨9, by decide⟩
  · exact fits_testPgL ⟨10, by decide⟩
  · exact fits_testPgL ⟨11, by decide⟩
  · exact by decide
  · exact by decide
  · exact by decide

private theorem oneItemMem_pageHyps :
    (extractPagePair testPgL oneItemMem).pageSize = testPgL.pgB ∧
    (extractPagePair testPgL oneItemMem).totalItems = 1 ∧
    (extractPagePair testPgL oneItemMem).virtLen false = 1 ∧
    (extractPageUnperm testPgL oneItemMem).cleanPhase = 0 := by
  refine ⟨rfl, ?_, ?_, rfl⟩ <;>
    dsimp only [PagePairState.totalItems, PagePairState.virtLen, PagePairState.totalPages,
      extractPagePair, oneItemMem] <;>
    decide

private theorem append_oneItemMem_readback
    (s₁ : Memory.State) (hu1 : extractPageUnperm testPgL s₁.mem =
      ((extractPageUnperm testPgL oneItemMem).appendSlot false).1)
    (har1 : ∀ d < testPgL.nCap, arenaPairAt testPgL s₁.mem d =
      applySwaps ((extractPageUnperm testPgL oneItemMem).appendSlot false).2
        (fun p => if p = (extractPageUnperm testPgL oneItemMem).st.totalItems then (42, 7)
          else arenaPairAt testPgL oneItemMem p) d) :
    (extractPageUnperm testPgL s₁.mem).virtAt (arenaPairAt testPgL s₁.mem) false 1 = (42, 7) := by
  obtain ⟨_, hti, hvl, hph⟩ := oneItemMem_pageHyps
  set u₀ := extractPageUnperm testPgL oneItemMem
  obtain ⟨hi1, _, _, _, _, hvl1, _, hti1, _, _, hvirt1⟩ :=
    PageUnpermState.appendSlot_spec.{0} inv_oneItemMem (side := false)
      (fun h => absurd (hph ▸ h) (by decide)) (by
        rw [hph]
        decide)
  have hi1' : (u₀.appendSlot false).1.InvWithSlack 0 := by
    change (u₀.appendSlot false).1.InvWithSlack (if u₀.cleanPhase = 0 then 0 else 24) at hi1
    rw [ite_eq_left hph] at hi1
    exact hi1
  have hidx : 1 < (u₀.appendSlot false).1.st.virtLen false := by
    rw [hvl1]
    change 1 < (extractPagePair testPgL oneItemMem).virtLen false + 1
    omega
  have htp_lt : (u₀.appendSlot false).1.toPhys false 1 < testPgL.nCap := by
    have h1 := hi1'.toPhys_lt hidx
    rw [hti1] at h1
    change (u₀.appendSlot false).1.toPhys false 1 <
        (extractPagePair testPgL oneItemMem).totalItems + 1 at h1
    have : testPgL.nCap = 64 := rfl
    omega
  rw [hu1]
  change arenaPairAt testPgL s₁.mem ((u₀.appendSlot false).1.toPhys false 1) = (42, 7)
  rw [har1 _ htp_lt]
  change (u₀.appendSlot false).1.virtAt
      (applySwaps (u₀.appendSlot false).2
        (fun p => if p = u₀.st.totalItems then (42, 7) else arenaPairAt testPgL oneItemMem p))
      false 1 = (42, 7)
  rw [hvirt1 _ false 1 hidx,
    ite_eq_left (⟨rfl, by
      change 1 = (extractPagePair testPgL oneItemMem).virtLen false
      omega⟩ : false = false ∧ 1 = u₀.st.virtLen false),
    ite_eq_left (by
      change 1 = (extractPagePair testPgL oneItemMem).totalItems
      exact hti.symm)]

private theorem append_oneItemMem_post :
    let s₁ := (Memory.spec 12).clientState ⟨oneItemMem, 600⟩
      (pageAppendBoundedProg (testPgL, (0, (42, 7))))
    Memory.WellFormed 12 s₁ ∧ s₁.frontier = 600 ∧
    (extractPageUnperm testPgL s₁.mem).Valid ∧
    (extractPageUnperm testPgL s₁.mem).cleanPhase = 0 ∧
    (extractPagePair testPgL s₁.mem).pageSize = testPgL.pgB ∧
    (extractPageUnperm testPgL s₁.mem).st.totalItems = 2 ∧
    (extractPageUnperm testPgL s₁.mem).st.virtLen false = 2 ∧
    (extractPageUnperm testPgL s₁.mem).virtAt (arenaPairAt testPgL s₁.mem) false 1 = (42, 7) ∧
    (Memory.spec 12).ValidHistory ⟨oneItemMem, 600⟩
      ((Memory.spec 12).clientHistory ⟨oneItemMem, 600⟩
        (pageAppendBoundedProg (testPgL, (0, (42, 7))))) := by
  intro s₁
  obtain ⟨hps, hti, _, hph⟩ := oneItemMem_pageHyps
  set u₀ := extractPageUnperm testPgL oneItemMem
  have hap := pageAppendBoundedProg_framedTriple (L := testPgL) (s := ⟨oneItemMem, 600⟩)
    wellFormed_oneItemMem valid_testPgL inFrontier_testPgL inv_oneItemMem hps
    (by
      rw [hti]
      decide)
    false (fun h => absurd (hph ▸ h) (by decide)) (by
      rw [hph]
      decide)
    (q := 42) (v := 7) (by decide) (by decide)
  obtain ⟨_, hwf1, hfr1, hu1, har1⟩ := hap.post
  have hs₁ : (Memory.spec testPgL.w).clientState ⟨oneItemMem, 600⟩
      (pageAppendBoundedProg (testPgL, (if false then 1 else 0, (42, 7)))) = s₁ := rfl
  rw [hs₁] at hwf1 hfr1 hu1 har1
  obtain ⟨hi1, _, _, _, hps1, hvl1, _, hti1, _, _, _⟩ :=
    PageUnpermState.appendSlot_spec.{0} inv_oneItemMem (side := false)
      (fun h => absurd (hph ▸ h) (by decide)) (by
        rw [hph]
        decide)
  have hi1' : (u₀.appendSlot false).1.InvWithSlack 0 := by
    change (u₀.appendSlot false).1.InvWithSlack (if u₀.cleanPhase = 0 then 0 else 24) at hi1
    rw [ite_eq_left hph] at hi1
    exact hi1
  have hph1 : (extractPageUnperm testPgL s₁.mem).cleanPhase = 0 := by
    rw [hu1, PageUnpermState.appendSlot_def]
    dsimp only
    rw [ite_eq_left hph]
  have hps1' : (extractPagePair testPgL s₁.mem).pageSize = testPgL.pgB := by
    rw [show extractPagePair testPgL s₁.mem = (u₀.appendSlot false).1.st from
      congrArg PageUnpermState.st hu1, hps1]
    exact hps
  have htot1 : (extractPageUnperm testPgL s₁.mem).st.totalItems = 2 := by
    rw [hu1, hti1]
    change (extractPagePair testPgL oneItemMem).totalItems + 1 = 2
    omega
  have hvl1' : (extractPageUnperm testPgL s₁.mem).st.virtLen false = 2 := by
    rw [hu1, hvl1]
    change (extractPagePair testPgL oneItemMem).virtLen false + 1 = 2
    omega
  have hr1_42 := append_oneItemMem_readback s₁ hu1 har1
  exact ⟨hwf1, hfr1, hu1 ▸ hi1', hph1, hps1', htot1, hvl1', hr1_42, hap.validHistory⟩

theorem append_popBack_roundTrip :
    let s₁ := (Memory.spec 12).clientState ⟨oneItemMem, 600⟩
      (pageAppendBoundedProg (testPgL, (0, (42, 7))))
    let s₂ := (Memory.spec 12).clientState s₁ (pagePopBackBoundedProg (testPgL, 0))
    Memory.WellFormed 12 s₁ ∧ Memory.WellFormed 12 s₂ ∧
    s₁.frontier = 600 ∧ s₂.frontier = 600 ∧
    (extractPageUnperm testPgL s₁.mem).st.totalItems = 2 ∧
    (extractPageUnperm testPgL s₁.mem).virtAt (arenaPairAt testPgL s₁.mem) false 1 = (42, 7) ∧
    (extractPageUnperm testPgL s₂.mem).st.totalItems = 1 ∧
    (extractPageUnperm testPgL s₂.mem).st.virtLen false = 1 := by
  intro s₁ s₂
  obtain ⟨hwf1, hfr1, hi1, hph1, hps1, htot1, hvl1, hr1_42, _⟩ := append_oneItemMem_post
  have hpop := pagePopBackBoundedProg_framedTriple (L := testPgL) (s := s₁)
    hwf1 valid_testPgL (hfr1.symm ▸ inFrontier_testPgL) hi1 hps1
    (by
      change (extractPageUnperm testPgL s₁.mem).st.totalItems ≤ testPgL.nCap
      rw [htot1]
      decide)
    false (by
      rw [hph1]
      decide)
    (by
      change 0 < (extractPageUnperm testPgL s₁.mem).st.virtLen false
      rw [hvl1]
      decide)
  obtain ⟨_, hwf2, hfr2, hu2, _⟩ := hpop.post
  have hs₂ : (Memory.spec testPgL.w).clientState s₁
      (pagePopBackBoundedProg (testPgL, if false then 1 else 0)) = s₂ := rfl
  rw [hs₂] at hwf2 hfr2 hu2
  obtain ⟨_, _, _, _, _, hvl2, _, hti2, _, _, _⟩ :=
    PageUnpermState.popBackSlot_spec.{0} hi1 (side := false) (by
      change 0 < (extractPageUnperm testPgL s₁.mem).st.virtLen false
      rw [hvl1]
      decide) (by
      rw [hph1]
      decide)
  refine ⟨hwf1, hwf2, hfr1, hfr2.trans hfr1, htot1, hr1_42, ?_, ?_⟩
  · rw [hu2, hti2, htot1]
  · rw [hu2, hvl2, hvl1]

theorem append_oneItemMem_native :
    let s₁ := (Memory.spec 12).clientState ⟨oneItemMem, 600⟩
      (pageAppendBoundedProg (testPgL, (0, (42, 7))))
    (extractPageUnperm testPgL s₁.mem).st.totalItems = 2 ∧
    (extractPageUnperm testPgL s₁.mem).virtAt (arenaPairAt testPgL s₁.mem) false 1 = (42, 7) ∧
    ∃ (r C : ℕ) (c : Code .exact r) (fr : Fin r) (src : Fin 15 → Fin r)
      (_out : Fin 0 → Fin r) (x y : Data r),
      ¬c.ReadsWidth ∧ y ≠ x ∧ x.mem = oneItemMem ∧ x.regs fr = 600 ∧
      x.regs ∘ src = WordEncoding.encode (α := PageArenaLayout × (ℕ × (ℕ × ℕ)))
        (testPgL, (0, (42, 7))) ∧
      ExecBounded 12 (y.regs fr) c x y
        (C * (memoryCost (pageAppendBoundedProg (testPgL, (0, (42, 7))))
          (memoryState fr x) + 1)) ∧
      memoryState fr y = s₁ := by
  intro s₁
  obtain ⟨_, _, _, _, _, htot, _, hr42, hvh⟩ := append_oneItemMem_post
  obtain ⟨r, C, c, fr, src, out, x, y, hnw, _, hxmem, hxfr, hsrc, _, hy, hms_y, _⟩ :=
    runNativeBounded realizesBounded_pageAppendBounded (w := 12) (fr := 600)
      (d := (testPgL, (0, (42, 7)))) (xMem := oneItemMem) wellFormed_oneItemMem.frontier_fits
      wellFormed_oneItemMem.mem_fits fits_append_testPgL ⟨valid_testPgL, inFrontier_testPgL⟩ hvh
  have hms : memoryState fr x = ⟨oneItemMem, 600⟩ := Memory.State.ext hxmem hxfr
  rw [hms] at hms_y
  have hne : y ≠ x := fun heq => by
    have hm : s₁.mem = oneItemMem :=
      (congrArg Memory.State.mem hms_y).symm.trans (congrArg Memory.State.mem (heq ▸ hms))
    have h1 : (extractPageUnperm testPgL oneItemMem).st.totalItems = 1 := oneItemMem_pageHyps.2.1
    rw [← hm] at h1
    exact absurd (h1.symm.trans htot) (by decide)
  exact ⟨htot, hr42, r, C, c, fr, src, out, x, y, hnw, hne, hxmem, hxfr, hsrc, hy, hms_y⟩

end CslibFrontierTests.DataStructure.WordRAM.ResizableSuccinctWhpPageArenaProg
