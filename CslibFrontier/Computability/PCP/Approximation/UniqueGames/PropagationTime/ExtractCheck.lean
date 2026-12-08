/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.Approximation.UniqueGames.PropagationTime.Layout
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Tactic.UpdateSimp

/-!
# Phase 4 symbolic execution: solution extraction, edge checking, and output header

This internal module defines and certifies `extractCode` (writing `labelling (List.finRange L) g`
into `outBaseAddr g + 2 .. outBaseAddr g + 2 + slots g`), `checkCode` (testing every input edge
against the extracted labelling), and `finishCode` (writing the length-prefixed `encodeSolution`
header and decision register `Reg.ok`).

## Main definitions

* `Cslib.Complexity.UniqueGames.Propagation.extractCode`: labelling extraction loop.
* `Cslib.Complexity.UniqueGames.Propagation.checkCode`: edge-constraint verification loop.
* `Cslib.Complexity.UniqueGames.Propagation.finishCode`: output-header finalization block.

## Main results

* `Cslib.Complexity.UniqueGames.Propagation.extractCode_spec`: `ExecWithin` specification for
  `extractCode` in `slots g * 12 + 3` instructions.
* `Cslib.Complexity.UniqueGames.Propagation.checkCode_spec`: `ExecWithin` specification for
  `checkCode` matching `check g (labelling (List.finRange L) g)` in `|g.edges| * 19 + 4`
  instructions.
* `Cslib.Complexity.UniqueGames.Propagation.finishCode_spec`: `ExecWithin` specification for
  `finishCode` establishing `outputList = encodeSolution (slots g) (solve (List.finRange L) g)` and
  `Reg.ok = (solve (List.finRange L) g).isSome.toNat`.
-/

public section

namespace Cslib.Complexity.UniqueGames.Propagation

open Cslib.PCP Cslib.PCP.Encoded Cslib.WordRAM Cslib.WordRAM.Block Reg

private def extractBody : Code .standard 34 := ram[
  rTmp1 ← rVisBase + rOuterIdx;
  rTmp1 ← *rTmp1;
  if rTmp1 = rOne then [
    rTmp2 ← rOuterIdx * rL;
    rTmp2 ← rTabBase + rTmp2;
    rTmp2 ← *rTmp2
  ] else [
    rTmp2 ← rZero ];
  rTmp3 ← outBase + rTwo;
  rTmp3 ← rTmp3 + rOuterIdx;
  *rTmp3 ← rTmp2;
  rOuterIdx ← rOuterIdx + rOne ]

/-- Extract `labelling (List.finRange L) g` into `outBase + 2 .. outBase + 2 + slots g`. -/
def extractCode : Code .standard 34 := ram[
  rOuterIdx ← rZero;
  ⟪.loop (.lt rOuterIdx rN) extractBody⟫ ]

private def checkBody : Code .standard 34 := ram[
  rTmp1 ← rOuterIdx * rStride;
  rEdgeIdx ← rEdgeBase + rTmp1;
  rSrc ← *rEdgeIdx;
  rTmp1 ← rEdgeIdx + rOne;
  rDst ← *rTmp1;
  rTmp2 ← outBase + rTwo;
  rTmp3 ← rTmp2 + rSrc;
  rTmp3 ← *rTmp3;
  rTmp4 ← rTmp2 + rDst;
  rTmp4 ← *rTmp4;
  rTmp5 ← rTmp3 + rTwo;
  rTmp5 ← rEdgeIdx + rTmp5;
  rTmp5 ← *rTmp5;
  if rTmp5 = rTmp4 then [ rOuterIdx ← rOuterIdx ] else [ ok ← rZero ];
  rOuterIdx ← rOuterIdx + rOne ]

private def checkInit : Code .standard 34 := ram[
  ok ← rOne;
  rOuterIdx ← rZero ]

/-- Verify that every input edge is satisfied by the extracted labelling, setting `Reg.ok`. -/
def checkCode : Code .standard 34 := ram[
  ⟪checkInit⟫;
  ⟪.loop (.lt rOuterIdx rE) checkBody⟫ ]

/-- Write the length-prefixed `encodeSolution` header at `Reg.outBase` from `Reg.ok`. -/
def finishCode : Code .standard 34 := ram[
  rTmp1 ← outBase + rOne;
  if ok = rOne then [
    rTmp2 ← rN + rOne;
    *outBase ← rTmp2;
    *rTmp1 ← rOne
  ] else [
    *outBase ← rOne;
    *rTmp1 ← rZero ] ]

/-- Specification for `extractCode`. -/
theorem extractCode_spec {L w : ℕ} [NeZero L] (g : Graph (Fin L → Fin L)) (x : Data 34)
    (hT : TableStateAt g (run (List.finRange L) g) x) (hw : Fits w (wordBound g)) :
    ∃ y, ExecWithin w extractCode x y (slots g * 12 + 3) ∧
      ConstRegs g y ∧ InputAt g y.mem ∧
      HoldsList (outBaseAddr g + 2)
        ((List.range (slots g)).map fun v => (labelling (List.finRange L) g v).val) y.mem := by
  have hC := hT.consts
  have htop := fits_top hw le_rfl
  let labVal (v : ℕ) : ℕ := (labelling (List.finRange L) g v).val
  let P (k : ℕ) (z : Data 34) : Prop :=
    (∀ v < k, z.mem (outBaseAddr g + 2 + v) = labVal v) ∧
    ∀ addr, ¬ (outBaseAddr g + 2 ≤ addr ∧ addr < outBaseAddr g + 2 + k) → z.mem addr = x.mem addr
  refine WP.exists_execWithin ?_
  wram_exec * [extractCode]
  refine WP.loop_count (N := slots g) (T := 10) P (by decide) (by wram_simp [hC.regN])
    (by wram_simp [Nat.zero_le])
    ⟨fun _ h => by wram_simp at h, fun _ _ => rfl⟩ (fun v hv regs m hidx ⟨hzOut, hzFr⟩ => ?_)
    (fun regs m _ ⟨hyOut, hyFr⟩ => ?_)
  · wram_simp at hidx hzOut hzFr
    cases hgv : (run (List.finRange L) g).get v with
    | none =>
      have hvis0 : m (visBase g + v) = 0 := (hzFr _ (by wram_omega)).trans (hT.vis_none v hv hgv)
      have h0 : 0 = labVal v := by
        simp only [labVal, labelling, hgv, Option.elim_none, default, Fin.val_zero]
      wram_exec * [extractBody, hidx, hvis0]
      wram_simp [P, Data.write_mem, Data.havoc_mem]
      exact prefix_write_step hzOut hzFr (congrArg _ h0)
    | some fn =>
      obtain ⟨hvis1, htab_fn⟩ := hT.vis_some v hv fn hgv
      have hvis1' : m (visBase g + v) = 1 := (hzFr _ (by wram_omega)).trans hvis1
      have hv_cb := tabRow_hi_le_candBase (g := g) hv
      have hf0_mem : m (tabBase g + v * L) = (fn default).val := by
        have hdef : (⟨0, NeZero.pos L⟩ : Fin L) = default := rfl
        rw [hzFr _ (by wram_omega)]
        simpa only [Nat.add_zero, hdef] using htab_fn 0 (NeZero.pos L)
      have hfn : (fn default).val = labVal v := by
        simp only [labVal, labelling, hgv, Option.elim_some]
      wram_exec * [extractBody, hidx, hvis1', hf0_mem]
      wram_simp [P, Data.write_mem, Data.havoc_mem]
      exact prefix_write_step hzOut hzFr (congrArg _ hfn)
  · wram_simp at hyOut hyFr ⊢
    refine ⟨by omega, by wram_simp [hC],
      hT.inp.frame (fun a ha => hyFr a (by wram_omega)), fun i => ?_⟩
    simpa only [Block.read, labVal, Fin.getElem_fin, List.getElem_map, List.getElem_range] using
      hyOut i.val (by simpa only [List.length_map, List.length_range] using i.isLt)

/-- Specification for `checkCode`. -/
theorem checkCode_spec {L w : ℕ} [NeZero L] (g : Graph (Fin L → Fin L)) (x : Data 34)
    (hc : ConstRegs g x) (hinp : InputAt g x.mem)
    (hout : HoldsList (outBaseAddr g + 2)
      ((List.range (slots g)).map fun v => (labelling (List.finRange L) g v).val) x.mem)
    (hw : Fits w (wordBound g)) :
    ∃ y, ExecWithin w checkCode x y (g.edges.length * 19 + 4) ∧
      ConstRegs g y ∧
      y.regs ok = (check g (labelling (List.finRange L) g)).toNat ∧
      y.mem = x.mem := by
  have htop := fits_top hw le_rfl
  set σ := labelling (List.finRange L) g
  let P (k : ℕ) (z : Data 34) : Prop :=
    z.regs ok = ((g.edges.take k).all fun e => decide (e.constraint (σ e.src) = σ e.dst)).toNat ∧
    z.mem = x.mem
  refine WP.exists_execWithin ?_
  wram_exec * [checkCode, checkInit]
  refine WP.loop_count (N := g.edges.length) (T := 17) P (by decide) (by wram_simp [hc.regE])
    (by wram_simp [Nat.zero_le])
    ⟨by wram_simp [List.take_zero, List.all_nil, Bool.toNat_true], rfl⟩
    (fun j hj regs m hidx ⟨hzOk, hzMem⟩ => ?_)
    (fun regs m _ ⟨hyOk, hyMem⟩ => ?_)
  · wram_simp at hidx hzOk hzMem
    set e := g.edges[j]
    have hs_lt : e.src < slots g := src_lt_slots (List.getElem_mem hj)
    have hd_lt : e.dst < slots g := dst_lt_slots (List.getElem_mem hj)
    have hed := edge_end_le_headBase hj
    have hsrc_ltL := (σ e.src).isLt
    have hsrc_mem : m (4 + j * (L + 2)) = e.src := hzMem ▸ hinp.edge_src j hj
    have hdst_mem : m (4 + j * (L + 2) + 1) = e.dst := hzMem ▸ hinp.edge_dst j hj
    have hlv (u : ℕ) (hu : u < slots g) : m (outBaseAddr g + 2 + u) = (σ u).val := by
      rw [hzMem, hout.get u (by simpa only [List.length_map, List.length_range] using hu)]
      simp only [List.getElem_map, List.getElem_range]
    have hc_mem : m (4 + j * (L + 2) + ((σ e.src).val + 2)) =
        (e.constraint (σ e.src)).val := by
      rw [hzMem]
      simpa only [Fin.eta] using hinp.edge_val j hj (σ e.src).val hsrc_ltL
    have hall_next : ((g.edges.take (j + 1)).all fun d =>
          decide (d.constraint (σ d.src) = σ d.dst)) =
        (((g.edges.take j).all fun d => decide (d.constraint (σ d.src) = σ d.dst)) &&
          decide (e.constraint (σ e.src) = σ e.dst)) := by
      rw [List.take_succ_eq_append_getElem hj, List.all_append, List.all_cons, List.all_nil,
        Bool.and_true]
    by_cases heq_v : (e.constraint (σ e.src)).val = (σ e.dst).val
    · wram_exec * [checkBody, hidx, hsrc_mem, hdst_mem, hlv e.src hs_lt, hlv e.dst hd_lt, hc_mem,
        heq_v]
      refine ⟨by wram_simp, ?_, by wram_simp [hzMem]⟩
      wram_simp [hzOk]
      rw [hall_next, decide_eq_true (Fin.ext heq_v), Bool.and_true]
    · wram_exec * [checkBody, hidx, hsrc_mem, hdst_mem, hlv e.src hs_lt, hlv e.dst hd_lt, hc_mem,
        heq_v]
      refine ⟨by wram_simp, ?_, by wram_simp [hzMem]⟩
      wram_simp
      rw [hall_next, decide_eq_false (fun h => heq_v (congrArg Fin.val h)),
        Bool.and_false, Bool.toNat_false]
  · wram_simp at hyOk hyMem ⊢
    exact ⟨by omega, by wram_simp [hc],
      by simpa only [check, List.take_length] using hyOk, hyMem⟩

/-- Specification for `finishCode`. -/
theorem finishCode_spec {L w : ℕ} [NeZero L] (g : Graph (Fin L → Fin L)) (x : Data 34)
    (hc : ConstRegs g x)
    (hok : x.regs ok = (check g (labelling (List.finRange L) g)).toNat)
    (hout : HoldsList (outBaseAddr g + 2)
      ((List.range (slots g)).map fun v => (labelling (List.finRange L) g v).val) x.mem)
    (hw : Fits w (wordBound g)) :
    ∃ y, ExecWithin w finishCode x y 6 ∧
      y.regs outBase = outBaseAddr g ∧
      y.regs ok = (solve (List.finRange L) g).isSome.toNat ∧
      outputList y.mem (y.regs outBase) =
        encodeSolution (slots g) (solve (List.finRange L) g) ∧
      Fits w (y.regs outBase + (encodeSolution (slots g) (solve (List.finRange L) g)).length) := by
  have htop := fits_top hw le_rfl
  cases hchk : check g (labelling (List.finRange L) g) with
  | true =>
    have hok1 : x.regs ok = 1 := by simp only [hok, hchk, Bool.toNat_true]
    have hsolve : solve (List.finRange L) g = some (labelling (List.finRange L) g) := by
      simp only [solve, hchk, ↓reduceIte]
    wram_exec * [finishCode]
    refine ⟨by wram_simp [hc.outB], ?_, ?_, ?_⟩
    · wram_simp [hok1, hsolve, Option.isSome_some, Bool.toNat_true]
    · wram_simp [hc.outB]
      rw [hsolve, outputList_eq_iff]
      refine ⟨?_, holdsList_cons_iff.mpr ⟨Function.update_self .., hout.frame fun a _ _ => ?_⟩⟩
      · update_simp
        simp only [encodeSolution, List.length_cons, List.length_map, List.length_range]
      · update_simp
    · wram_simp [hc.outB]
      exact hsolve ▸ fits_top hw (by
        simp only [encodeSolution, List.length_cons, List.length_map, List.length_range]
        wram_omega)
  | false =>
    have hok0 : x.regs ok = 0 := by simp only [hok, hchk, Bool.toNat_false]
    have hsolve : solve (List.finRange L) g = none := by
      simp only [solve, hchk, Bool.false_eq_true, ↓reduceIte]
    wram_exec * [finishCode]
    refine ⟨by wram_simp [hc.outB], ?_, ?_, ?_⟩
    · wram_simp [hok0, hsolve, Option.isSome_none, Bool.toNat_false]
    · wram_simp [hc.outB]
      rw [hsolve, outputList_eq_iff]
      refine ⟨?_, holdsList_cons_iff.mpr ⟨Function.update_self .., holdsList_nil _ _⟩⟩
      update_simp
    · wram_simp [hc.outB]
      refine hsolve ▸ fits_top hw (by
        simp only [encodeSolution, List.length_singleton]
        wram_omega)

end Cslib.Complexity.UniqueGames.Propagation
