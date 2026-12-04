/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.SmallRegime
import CslibFrontier.Computability.WordRAM.Realization.LoopFrame
import CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport

/-!
# Concrete Behavioral and Native Word-RAM Tests for `KickTree/SmallRegime`

Exercises the small-capacity deterministic flat bit-packed dictionary
(`CslibFrontier/DataStructure/Dictionary/WordRAM/KickTree/SmallRegime.lean`) on a concrete
`w = 64, U = 16, V = 64, k = 1, nMax = 4 < 2 ^ 3` instance at `base = 1` (with sentinel cell
`mem 0 = 777` outside the table footprint):

1. **Initialization, Envelope, & Space Bound (`test_smallParams_layout_and_init`)**: non-vacuous
   witnesses for `kickEnv_smallParams`, `totalSpace_smallParams_le_kickTreeWords`, and
   `smallDictRep_init`.
2. **End-to-End Dynamic Lifecycle (`test_smallOp_lifecycle`)**: chains 9 concrete operations via
   `smallOpProg_spec`: query miss, fresh insert of value `0`, query hit returning `some 0`, two
   more fresh inserts, in-place value overwrite, missing-key delete, mid-array swap-compaction
   delete, and last-slot delete, while preserving sentinel cell `mem 0 = 777`.
3. **Native Compiled Word-RAM Execution (`test_native_smallOp_execWithin`)**: instantiates
   `realizes_smallOpGen` via `exists_emitted_not_readsWidth` (using `encSmallOpInput_fits` and
   `fits_encode_mkKickRuntimeParams`), checks `¬c.ReadsWidth`, binds input registers and
   `clientState` semantics for `insert 3 0` with pre/post sentinel preservation (`x.mem 0 = 777`,
   `y.mem 0 = 777`) and `[.halt]`-rejection (`x.mem 1 = 0`, `0 < y.mem 1`, hence `y ≠ x`), then
   chains `query 3` onto the exact post-insert memory state (`xQ.mem = y.mem`,
   `memoryState frontier xQ = memoryState frontier y`), checking `clientState`, `z.mem 0 = 777`,
   and `WordEncoding.encode (some 0)` in the output registers.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.KickTreeSmallRegime

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.WordRAM.KickTree
open CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport

/-- Concrete small-regime configuration (`U = 16, V = 64, w = 64, k = 1, nMax = 4 < 2 ^ 3`). -/
@[expose] def testSmallParams : KickTreeParams :=
  smallParams 16 64 64 1 4

/-- Initial memory placing sentinel `777` at address `0` and zeroes across `[1, ∞)`. -/
@[expose] def initMem : ℕ → ℕ := fun a => if a = 0 then 777 else 0

/-- Initial machine state with `[1, 1 + totalSpace testSmallParams)` allocated and zeroed. -/
@[expose] def initState : Memory.State := ⟨initMem, 1 + totalSpace testSmallParams⟩

/-- Non-vacuous witnesses for `kickEnv_smallParams`, `totalSpace_smallParams_le_kickTreeWords`
(`nMax = 4 < 2 ^ 3`), and `smallDictRep_init`. -/
theorem test_smallParams_layout_and_init :
    KickEnv testSmallParams 64 1 ∧
      totalSpace testSmallParams ≤ kickTreeWords (3 + 7) 15 16 64 64 1 4 ∧
      SmallDictRep 16 64 64 1 4 1 (Dictionary.empty 16) initMem := by
  refine ⟨kickEnv_smallParams (by decide) (by decide) (by decide) (by decide),
    totalSpace_smallParams_le_kickTreeWords (bMin := 3) (by decide),
    smallDictRep_init (by decide) fun a ha _ => ?_⟩
  dsimp only [initMem]
  rw [ite_eq_right (by omega)]

private theorem initState_wellFormed : Memory.WellFormed 64 initState := by
  refine ⟨by decide, fun a => ?_⟩
  dsimp only [initState, initMem]
  split_ifs <;> decide

/-- Run one concrete `smallOpGenProg` operation on `s` at `base = 1` and return the post-state. -/
@[expose] def execSmallOp (s : Memory.State) (o : Dynamic.Op 16) : Memory.State :=
  (Memory.spec 0).clientState s (smallOpGenProg (mkSmallOpInput 1 testSmallParams o))

/-- Run one concrete `smallOpGenProg` operation on `s` at `base = 1` and return the result. -/
@[expose] def resSmallOp (s : Memory.State) (o : Dynamic.Op 16) : Option ℕ :=
  (Memory.spec 0).clientResult s (smallOpGenProg (mkSmallOpInput 1 testSmallParams o))

private theorem step_smallOp {dict dict' : Dictionary.State 16} {s : Memory.State}
    (o : Dynamic.Op 16) (hstep : (Dynamic.step dict o).1 = dict')
    (hwf : Memory.WellFormed 64 s) (hfr : s.frontier = 1 + totalSpace testSmallParams)
    (hsent : s.mem 0 = 777) (hrep : SmallDictRep 16 64 64 1 4 1 dict s.mem)
    (hval : (Dynamic.spec 16 64 4).valid dict o) :
    Memory.WellFormed 64 (execSmallOp s o) ∧
      (execSmallOp s o).frontier = 1 + totalSpace testSmallParams ∧
      (execSmallOp s o).mem 0 = 777 ∧
      SmallDictRep 16 64 64 1 4 1 dict' (execSmallOp s o).mem ∧
      resSmallOp s o =
        match o with
        | .query u => dict u
        | .insert _ _ => none
        | .delete _ => none := by
  have ha : 1 + totalSpace testSmallParams ≤ s.frontier := hfr.ge
  obtain ⟨_, hft⟩ := smallOpProg_spec (U := 16) (V := 64) (w := 64) (k := 1) (nMax := 4) (base := 1)
    o (by decide) (by decide) (by decide) hwf ha hrep hval
  obtain ⟨_, _, hmod, hfr', hrep', hres⟩ := framedTriple_iff_realization.mp hft
  have hwf' : Memory.WellFormed 64 (execSmallOp s o) :=
    (framedTriple_iff_realization.mp (hft.wellFormed hwf)).2.2.2.2
  have h0_lt : 0 < s.frontier := by
    rw [hfr]
    omega
  have h0_out : (0 : ℕ) ∉ Set.Ico 1 (1 + totalSpace testSmallParams) := by
    simp only [Set.mem_Ico]
    omega
  refine ⟨hwf', hfr'.trans hfr, (hmod.mem_eq_of_not_mem h0_lt h0_out).trans hsent,
    hstep ▸ hrep', ?_⟩
  cases o <;> exact hres

/-- Concrete 9-step behavioral lifecycle covering query miss, fresh insert of value `0`, query hit
on value `0`, two additional inserts, in-place value overwrite, missing-key delete, mid-array
swap-compaction delete, last-slot delete, and sentinel framing (`mem 0 = 777`). -/
theorem test_smallOp_lifecycle :
    let k3 : Fin 16 := ⟨3, by decide⟩
    let k5 : Fin 16 := ⟨5, by decide⟩
    let k7 : Fin 16 := ⟨7, by decide⟩
    let k11 : Fin 16 := ⟨11, by decide⟩
    let s1 := execSmallOp initState (.query k3)
    let s2 := execSmallOp s1 (.insert k3 0)
    let s3 := execSmallOp s2 (.query k3)
    let s4 := execSmallOp s3 (.insert k7 42)
    let s5 := execSmallOp s4 (.insert k11 19)
    let s6 := execSmallOp s5 (.insert k7 59)
    let s7 := execSmallOp s6 (.delete k5)
    let s8 := execSmallOp s7 (.delete k3)
    let s9 := execSmallOp s8 (.delete k7)
    resSmallOp initState (.query k3) = none ∧
      resSmallOp s2 (.query k3) = some 0 ∧
      resSmallOp s6 (.query k7) = some 59 ∧
      resSmallOp s8 (.query k3) = none ∧
      resSmallOp s8 (.query k11) = some 19 ∧
      resSmallOp s8 (.query k7) = some 59 ∧
      resSmallOp s9 (.query k7) = none ∧
      resSmallOp s9 (.query k11) = some 19 ∧
      s9.mem 0 = 777 := by
  intro k3 k5 k7 k11 s1 s2 s3 s4 s5 s6 s7 s8 s9
  let d0 : Dictionary.State 16 := Dictionary.empty 16
  let d1 : Dictionary.State 16 := Function.update d0 k3 (some 0)
  let d2 : Dictionary.State 16 := Function.update d1 k7 (some 42)
  let d3 : Dictionary.State 16 := Function.update d2 k11 (some 19)
  let d4 : Dictionary.State 16 := Function.update d3 k7 (some 59)
  let d5 : Dictionary.State 16 := Function.update d4 k5 none
  let d6 : Dictionary.State 16 := Function.update d5 k3 none
  let d7 : Dictionary.State 16 := Function.update d6 k7 none
  have hrep0 := test_smallParams_layout_and_init.2.2
  have hdom0 : (Dictionary.dom d0).card = 0 := by decide
  have hd0 := step_smallOp (dict' := d0) (.query k3) rfl initState_wellFormed rfl rfl hrep0 trivial
  have hd1 := step_smallOp (dict' := d1) (.insert k3 0) rfl hd0.1 hd0.2.1 hd0.2.2.1 hd0.2.2.2.1
    ⟨Or.inl (by omega), by decide⟩
  have hd2 := step_smallOp (dict' := d1) (.query k3) rfl hd1.1 hd1.2.1 hd1.2.2.1 hd1.2.2.2.1
    trivial
  have hcard1 : (Dictionary.dom d1).card ≤ 1 := by
    rw [Dictionary.dom_insert]
    exact (Finset.card_insert_le _ _).trans (by omega)
  have hd3 := step_smallOp (dict' := d2) (.insert k7 42) rfl hd2.1 hd2.2.1 hd2.2.2.1 hd2.2.2.2.1
    ⟨Or.inl (by omega), by decide⟩
  have hcard2 : (Dictionary.dom d2).card ≤ 2 := by
    rw [Dictionary.dom_insert]
    exact (Finset.card_insert_le _ _).trans (by omega)
  have hd4 := step_smallOp (dict' := d3) (.insert k11 19) rfl hd3.1 hd3.2.1 hd3.2.2.1 hd3.2.2.2.1
    ⟨Or.inl (by omega), by decide⟩
  have hk7_some : (d3 k7).isSome := by
    simp [d3, d2, k7, k11]
  have hd5 := step_smallOp (dict' := d4) (.insert k7 59) rfl hd4.1 hd4.2.1 hd4.2.2.1 hd4.2.2.2.1
    ⟨Or.inr hk7_some, by decide⟩
  have hd6 := step_smallOp (dict' := d5) (.delete k5) rfl hd5.1 hd5.2.1 hd5.2.2.1 hd5.2.2.2.1
    trivial
  have hd7 := step_smallOp (dict' := d6) (.delete k3) rfl hd6.1 hd6.2.1 hd6.2.2.1 hd6.2.2.2.1
    trivial
  have hd8 := step_smallOp (dict' := d7) (.delete k7) rfl hd7.1 hd7.2.1 hd7.2.2.1 hd7.2.2.2.1
    trivial
  have hq6 := (step_smallOp (dict' := d4) (.query k7) rfl
    hd5.1 hd5.2.1 hd5.2.2.1 hd5.2.2.2.1 trivial).2.2.2.2
  have hq8_3 := (step_smallOp (dict' := d6) (.query k3) rfl
    hd7.1 hd7.2.1 hd7.2.2.1 hd7.2.2.2.1 trivial).2.2.2.2
  have hq8_11 := (step_smallOp (dict' := d6) (.query k11) rfl
    hd7.1 hd7.2.1 hd7.2.2.1 hd7.2.2.2.1 trivial).2.2.2.2
  have hq8_7 := (step_smallOp (dict' := d6) (.query k7) rfl
    hd7.1 hd7.2.1 hd7.2.2.1 hd7.2.2.2.1 trivial).2.2.2.2
  have hq9_7 := (step_smallOp (dict' := d7) (.query k7) rfl
    hd8.1 hd8.2.1 hd8.2.2.1 hd8.2.2.2.1 trivial).2.2.2.2
  have hq9_11 := (step_smallOp (dict' := d7) (.query k11) rfl
    hd8.1 hd8.2.1 hd8.2.2.1 hd8.2.2.2.1 trivial).2.2.2.2
  have hd1_k3 : d1 k3 = some 0 := by simp [d1]
  have hd4_k7 : d4 k7 = some 59 := by simp [d4]
  have hd6_k3 : d6 k3 = none := by simp [d6]
  have hd6_k11 : d6 k11 = some 19 := by simp [d6, d5, d4, d3, k3, k5, k7, k11]
  have hd6_k7 : d6 k7 = some 59 := by simp [d6, d5, d4, k3, k5, k7]
  have hd7_k7 : d7 k7 = none := by simp [d7]
  have hd7_k11 : d7 k11 = some 19 := by simp [d7, d6, d5, d4, d3, k3, k5, k7, k11]
  refine ⟨hd0.2.2.2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hd8.2.2.1⟩
  · rw [hd2.2.2.2.2]
    exact hd1_k3
  · rw [hq6]
    exact hd4_k7
  · rw [hq8_3]
    exact hd6_k3
  · rw [hq8_11]
    exact hd6_k11
  · rw [hq8_7]
    exact hd6_k7
  · rw [hq9_7]
    exact hd7_k7
  · rw [hq9_11]
    exact hd7_k11

private theorem smallOp_native_step {r C : ℕ} {frontier : Fin r} {src : Fin 16 → Fin r}
    {res : Fin 2 → Fin r} {c : Code .exact r}
    (hfr_ge : 16 ≤ frontier.val) (hsrc : ∀ i : Fin 16, (src i).val = i.val)
    (hrun : ∀ (w : ℕ) (d : SmallOpInput) (x : Data r), x.Bounded w →
      x.regs ∘ src = WordEncoding.encode d → SmallOpSafe w d (memoryState frontier x) →
      (Memory.spec w).ValidHistory (memoryState frontier x)
        ((Memory.spec w).clientHistory (memoryState frontier x) (smallOpGenProg d)) →
      ∃ y, ExecWithin w c x y
          (C * (memoryCost (smallOpGenProg d) (memoryState frontier x) + 0 + 1)) ∧
        memoryState frontier y =
          (Memory.spec w).clientState (memoryState frontier x) (smallOpGenProg d) ∧
        ∀ i : Fin 2, y.regs (res i) =
          WordEncoding.encode
            ((Memory.spec w).clientResult (memoryState frontier x) (smallOpGenProg d)) i)
    {dict : Dictionary.State 16} {s : Memory.State} (o : Dynamic.Op 16)
    (hwf : Memory.WellFormed 64 s) (hfr : s.frontier = 1 + totalSpace testSmallParams)
    (hrep : SmallDictRep 16 64 64 1 4 1 dict s.mem)
    (hval : (Dynamic.spec 16 64 4).valid dict o) :
    let d := mkSmallOpInput 1 testSmallParams o
    ∃ x y : Data r,
      x.regs ∘ src = WordEncoding.encode d ∧
      x.mem = s.mem ∧
      memoryState frontier x = s ∧
      ExecWithin 64 c x y (C * (memoryCost (smallOpGenProg d) (memoryState frontier x) + 1)) ∧
      memoryCost (smallOpGenProg d) (memoryState frontier x) ≤ 6 * 4 + 48 ∧
      memoryState frontier y =
        (Memory.spec 64).clientState (memoryState frontier x) (smallOpGenProg d) ∧
      memoryState frontier y = execSmallOp s o ∧
      (∀ i : Fin 2, y.regs (res i) = WordEncoding.encode (resSmallOp s o) i) := by
  intro d
  let x : Data r := {
    regs := fun reg =>
      if h : reg.val < 16 then WordEncoding.encode d ⟨reg.val, h⟩
      else if reg = frontier then s.frontier else 0
    mem := s.mem
  }
  have hxf : x.regs frontier = s.frontier := by
    dsimp only [x]
    rw [dite_eq_right (by omega), ite_eq_left rfl]
  have hms : memoryState frontier x = s := Memory.State.ext rfl hxf
  have hfit_rp :
      ∀ i : Fin 12, Fits 64 (WordEncoding.encode (mkKickRuntimeParams testSmallParams) i) :=
    fits_encode_mkKickRuntimeParams testSmallParams test_smallParams_layout_and_init.1
      (by decide) (by decide)
  have hfit_base : Fits 64 d.base := by
    change Fits 64 1
    decide
  have hfit_tag : Fits 64 d.tag := by
    cases o with
    | query _ =>
      change Fits 64 0
      decide
    | insert _ _ =>
      change Fits 64 1
      decide
    | delete _ =>
      change Fits 64 2
      decide
  have hfit_u : Fits 64 d.uVal := by
    cases o with
    | query u | insert u _ | delete u =>
      exact lt_trans u.isLt (by decide)
  have hfit_v : Fits 64 d.vVal := by
    cases o with
    | query _ =>
      change Fits 64 0
      decide
    | delete _ =>
      change Fits 64 0
      decide
    | insert _ v => exact lt_trans hval.2 (by decide)
  have hfit_d : ∀ i : Fin 16, Fits 64 (WordEncoding.encode d i) :=
    encSmallOpInput_fits hfit_base hfit_tag hfit_u hfit_v hfit_rp
  have hxb : x.Bounded 64 := ⟨fun reg => by
    dsimp only [x]
    split_ifs with h1 h2
    · exact hfit_d ⟨reg.val, h1⟩
    · exact hwf.frontier_fits
    · decide, hwf.mem_fits⟩
  have hin : x.regs ∘ src = WordEncoding.encode d := by
    funext i
    dsimp only [x, Function.comp_apply]
    have hi : (src i).val < 16 := by
      rw [hsrc]
      exact i.isLt
    rw [dite_eq_left hi]
    exact congrArg (WordEncoding.encode d) (Fin.ext (hsrc i))
  obtain ⟨hsafe, hft⟩ := smallOpProg_spec (U := 16) (V := 64) (w := 64) (k := 1) (nMax := 4)
    (base := 1) o (by decide) (by decide) (by decide) hwf hfr.ge hrep hval
  obtain ⟨hvh, hcost, _, _, _, _⟩ := framedTriple_iff_realization.mp hft
  obtain ⟨y, hex, hm, hout⟩ := hrun 64 d x hxb hin (hms.symm ▸ hsafe) (hms.symm ▸ hvh)
  refine ⟨x, y, hin, rfl, hms, by simpa only [Nat.add_zero] using hex, hms.symm ▸ hcost, hm, ?_, ?_⟩
  · rw [hm, clientState_width, hms]
    rfl
  · intro i
    rw [hout i, clientResult_width, hms]
    rfl

/-- Non-vacuous native compiled Word-RAM `ExecWithin 64` witness for `realizes_smallOpGen`:
verifies `¬c.ReadsWidth`, binds input registers for `insert 3 0` (`x.regs ∘ src = encode dIns`)
with pre-state sentinel `x.mem 0 = 777` and empty table `x.mem 1 = 0`, executes `c` to `y` matching
`clientState` with `0 < y.mem 1` (`y ≠ x`, rejecting `[.halt]`) and preserved sentinel
`y.mem 0 = 777`, then loads `query 3` (`xQ.regs ∘ src = encode dQry`) onto the post-insert memory
state (`xQ.mem = y.mem`, `memoryState frontier xQ = memoryState frontier y`) and executes the same
`c` to `z` matching `clientState`, preserving `z.mem 0 = 777`, and writing
`WordEncoding.encode (some 0)` to `res`. -/
theorem test_native_smallOp_execWithin :
    ∃ (r C : ℕ) (frontier : Fin r) (src : Fin 16 → Fin r) (res : Fin 2 → Fin r)
      (c : Code .exact r) (x y xQ z : Data r),
      let k3 : Fin 16 := ⟨3, by decide⟩
      let dIns := mkSmallOpInput 1 testSmallParams (.insert k3 0)
      let dQry := mkSmallOpInput 1 testSmallParams (.query k3)
      ¬c.ReadsWidth ∧
      x.regs ∘ src = WordEncoding.encode dIns ∧
      x.mem 0 = 777 ∧ x.mem 1 = 0 ∧
      ExecWithin 64 c x y (C * (memoryCost (smallOpGenProg dIns) (memoryState frontier x) + 1)) ∧
      memoryCost (smallOpGenProg dIns) (memoryState frontier x) ≤ 6 * 4 + 48 ∧
      memoryState frontier y = (Memory.spec 64).clientState (memoryState frontier x)
        (smallOpGenProg dIns) ∧
      0 < y.mem 1 ∧ y ≠ x ∧ y.mem 0 = 777 ∧
      xQ.regs ∘ src = WordEncoding.encode dQry ∧
      xQ.mem = y.mem ∧ memoryState frontier xQ = memoryState frontier y ∧
      ExecWithin 64 c xQ z
        (C * (memoryCost (smallOpGenProg dQry) (memoryState frontier xQ) + 1)) ∧
      memoryState frontier z = (Memory.spec 64).clientState (memoryState frontier xQ)
        (smallOpGenProg dQry) ∧
      z.mem 0 = 777 ∧
      (∀ i : Fin 2, z.regs (res i) = WordEncoding.encode (some (0 : ℕ)) i) := by
  obtain ⟨r, C, frontier, src, res, c, hnw, hfr_ge_all, hsrc, -, hrun⟩ :=
    exists_emitted_not_readsWidth realizes_smallOpGen
  have hfr_ge : 16 ≤ frontier.val := Nat.le_trans (Nat.le_add_right _ _) hfr_ge_all
  let k3 : Fin 16 := ⟨3, by decide⟩
  let d1 : Dictionary.State 16 := Function.update (Dictionary.empty 16) k3 (some 0)
  have hval_ins : (Dynamic.spec 16 64 4).valid (Dictionary.empty 16) (.insert k3 0) :=
    ⟨Or.inl (by decide), by decide⟩
  obtain ⟨x, y, hx_in, hx_mem, _, hex_ins, hcost_ins, hy_cs, hy_st, _⟩ :=
    smallOp_native_step hfr_ge hsrc hrun (.insert k3 0) initState_wellFormed rfl
      test_smallParams_layout_and_init.2.2 hval_ins
  have hd1 := step_smallOp (dict' := d1) (.insert k3 0) rfl initState_wellFormed rfl rfl
    test_smallParams_layout_and_init.2.2 hval_ins
  have hy_mem : y.mem = (execSmallOp initState (.insert k3 0)).mem :=
    congrArg Memory.State.mem hy_st
  have hd1_k3 : d1 k3 = some 0 := by simp [d1]
  have hy_pos : 0 < y.mem 1 := by
    rw [hy_mem]
    obtain ⟨i, hi, _, _⟩ := (hd1.2.2.2.1.lookup_iff k3 0).mp hd1_k3
    omega
  have hy_ne : y ≠ x := fun heq => by
    have h1 := congrArg (fun d : Data r => d.mem 1) heq
    rw [hx_mem] at h1
    change y.mem 1 = 0 at h1
    omega
  have hy_sent : y.mem 0 = 777 := by
    rw [hy_mem]
    exact hd1.2.2.1
  obtain ⟨xQ, z, hxQ_in, hxQ_mem, hxQ_st, hex_qry, _, hz_cs, hz_st, hz_out⟩ :=
    smallOp_native_step hfr_ge hsrc hrun (.query k3) (hy_st ▸ hd1.1)
      ((congrArg Memory.State.frontier hy_st).trans hd1.2.1) (hy_mem.symm ▸ hd1.2.2.2.1) trivial
  have hq := step_smallOp (dict' := d1) (.query k3) rfl
    hd1.1 hd1.2.1 hd1.2.2.1 hd1.2.2.2.1 trivial
  have hz_mem : z.mem = (execSmallOp (memoryState frontier y) (.query k3)).mem :=
    congrArg Memory.State.mem hz_st
  have hz_sent : z.mem 0 = 777 := by
    rw [hz_mem, hy_st]
    exact hq.2.2.1
  have hq_res : resSmallOp (memoryState frontier y) (.query k3) = some 0 := by
    rw [hy_st, hq.2.2.2.2]
    exact hd1_k3
  rw [hq_res] at hz_out
  exact ⟨r, C, frontier, src, res, c, x, y, xQ, z, hnw, hx_in, congrFun hx_mem 0,
    congrFun hx_mem 1, hex_ins, hcost_ins, hy_cs, hy_pos, hy_ne, hy_sent, hxQ_in, hxQ_mem, hxQ_st,
    hex_qry, hz_cs, hz_sent, hz_out⟩

end CslibFrontierTests.DataStructure.WordRAM.KickTreeSmallRegime
