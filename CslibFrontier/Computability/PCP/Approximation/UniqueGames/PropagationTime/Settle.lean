/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.Approximation.UniqueGames.PropagationTime.Layout
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec.ListLoop
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# Component settlement (`settleCode`)

This internal module defines and certifies `settleCode`, which selects the first surviving
candidate guess in `[candBase g, candBase g + L)` (defaulting to `0`) and freezes the table row of
every slot recorded in `[compBase g, compBase g + S.comp.length)` to its constant forced label.

## Main definitions

* `Cslib.Complexity.UniqueGames.Propagation.freezePass`: per-slot instruction budget `5 * L + 22`
  charged during settlement.
* `Cslib.Complexity.UniqueGames.Propagation.settleCode`: Word-RAM component settlement subroutine.

## Main results

* `Cslib.Complexity.UniqueGames.Propagation.settleCode_spec`: `ExecWithin` specification matching
  `settle (List.finRange L) S` in `(11 * L + 10) + freezePass L * S.comp.length` instructions.
-/

public section

namespace Cslib.Complexity.UniqueGames.Propagation

open Cslib.PCP Cslib.PCP.Encoded Cslib.WordRAM Cslib.WordRAM.Block Reg

/-- Per-slot instruction budget charged by `freezeCompBody` during `settleCode`. -/
abbrev freezePass (L : ℕ) : ℕ := 5 * L + 22

private def pickChosenBody : Code .standard 34 := ram[
  if rTmp3 = rZero then [
    rTmp1 ← rCandBase + rLabIdx;
    rTmp2 ← *rTmp1;
    if rTmp2 = rOne then [ rChosen ← rLabIdx; rTmp3 ← rOne ] else [ rLabIdx ← rLabIdx ]
  ] else [ rLabIdx ← rLabIdx ];
  rLabIdx ← rLabIdx + rOne ]

private def freezeSlotBody : Code .standard 34 := ram[
  rTmp4 ← rTmp2 + rLabIdx;
  *rTmp4 ← rTmp3;
  rLabIdx ← rLabIdx + rOne ]

private def freezeLoadV : Code .standard 34 := ram[
  rTmp1 ← rCompLen - rOne;
  rTmp1 ← rTmp1 - rRem;
  rTmp1 ← rCompBase + rTmp1;
  rSrc ← *rTmp1;
  rTmp1 ← rVisBase + rSrc;
  rTmp1 ← *rTmp1 ]

private def freezePrep : Code .standard 34 := ram[
  rTmp2 ← rSrc * rL;
  rTmp2 ← rTabBase + rTmp2;
  rTmp3 ← rTmp2 + rChosen;
  rTmp3 ← *rTmp3;
  rLabIdx ← rZero ]

private def freezeCompBody : Code .standard 34 := ram[
  ⟪freezeLoadV⟫;
  if rTmp1 = rOne then [
    ⟪freezePrep⟫;
    ⟪.loop (.lt rLabIdx rL) freezeSlotBody⟫
  ] else [ rRem ← rRem ];
  rRem ← rRem + rOne ]

private def settlePickInit : Code .standard 34 := ram[
  rChosen ← rZero;
  rTmp3 ← rZero;
  rLabIdx ← rZero ]

/-- Pick the first surviving candidate guess and freeze all slots of the current component. -/
def settleCode : Code .standard 34 := ram[
  ⟪settlePickInit⟫;
  ⟪.loop (.lt rLabIdx rL) pickChosenBody⟫;
  rRem ← rZero;
  ⟪.loop (.lt rRem rCompLen) freezeCompBody⟫;
  rCompLen ← rZero ]

/-- Freezing slot `v` to the guess `c` in memory: if the slot holds `f`, row `v` now holds the
constant `f c`, and memory below `candBase g` outside row `v` is unchanged. -/
private theorem TableStateAt.freeze_slot {L : ℕ} {g : Graph (Fin L → Fin L)} {S : State (Fin L)}
    {x y : Data 34} {v : ℕ} (c : Fin L) (h : TableStateAt g S x) (hv : v < slots g)
    (hc : ConstRegs g y)
    (hrow : ∀ f, S.get v = some f → ∀ a < L, y.mem (tabBase g + v * L + a) = (f c).val)
    (hfr : ∀ a < candBase g, ¬(tabBase g + v * L ≤ a ∧ a < tabBase g + v * L + L) →
      y.mem a = x.mem a) :
    TableStateAt g { S with table := S.table.set v (freeze c (S.get v)) } y := by
  have hvis : y.mem (visBase g + v) = x.mem (visBase g + v) := hfr _ (by wram_omega) (by wram_omega)
  refine h.set_slot hv hc rfl (fun hn => ?_) (fun _ hf => ?_) fun a ha hrow _ => hfr a ha hrow <;>
    rw [hvis]
  · rw [freeze, Option.map_eq_none_iff] at hn
    exact h.vis_none v hv hn
  · rw [freeze, Option.map_eq_some_iff] at hf
    obtain ⟨f₀, hf₀, rfl⟩ := hf
    exact ⟨(h.vis_some v hv f₀ hf₀).1, hrow f₀ hf₀⟩

/-- Specification for `settleCode`. -/
theorem settleCode_spec {L w : ℕ} [NeZero L] (g : Graph (Fin L → Fin L))
    (S : State (Fin L)) (x : Data 34) (hS : StateAt g S x) (hw : Fits w (wordBound g)) :
    ∃ y, ExecWithin w settleCode x y ((11 * L + 10) + freezePass L * S.comp.length) ∧
      TableStateAt g (settle (List.finRange L) S) y ∧
      y.regs rOuterIdx = x.regs rOuterIdx := by
  have hC := hS.consts
  have hf (t : ℕ) (ht : t ≤ outBaseAddr g + slots g + 2) : Fits w t := fits_top hw ht
  set chosen : Fin L := ((List.finRange L).find? S.cand).getD default
  apply WP.exists_execWithin
  wram_exec [settleCode, settlePickInit, hC.zero]
  -- `rTmp3` flags whether a candidate was met among the guesses scanned, and `rChosen` holds it.
  wram_fold (fun rest z => z.regs rLabIdx + rest.length = L ∧ z.mem = x.mem ∧
      match ((List.finRange L).take (z.regs rLabIdx)).find? S.cand with
      | none => z.regs rTmp3 = 0 ∧ z.regs rChosen = 0
      | some c => z.regs rTmp3 = 1 ∧ z.regs rChosen = c.val)
    over (List.replicate L ()) cost (fun _ => 9)
  case init => wram_simp; simp
  case exit => rintro v m ⟨hk, -⟩; rw [hC.regL]; omega
  case step =>
    rintro _ as v m ⟨hk, rfl, hpick⟩
    have hk' : v rLabIdx < L := by omega
    refine ⟨by rw [hC.regL]; exact hk', ?_⟩
    have hnext := List.take_succ_finRange hk'
    cases ho : ((List.finRange L).take (v rLabIdx)).find? S.cand with
    | some c =>
      simp only [ho] at hpick
      wram_exec [pickChosenBody, hC.zero, hC.one, hpick.1, hf]
      wram_simp [hpick]
      simp [hnext, List.find?_append, ho]; omega
    | none =>
      simp only [ho] at hpick
      have hcell := hS.cand_mem _ hk'
      cases hck : S.cand ⟨v rLabIdx, hk'⟩ <;> rw [hck] at hcell <;>
        wram_exec [pickChosenBody, hC.zero, hC.one, hC.candB, hpick.1, hcell, hf] <;>
        wram_simp [hpick] <;> simp [hnext, List.find?_append, ho, hck] <;> omega
  case post =>
    rintro v m ⟨hk, rfl, hpick⟩
    rw [hk, List.take_of_length_le (by simp)] at hpick
    have hch : v rChosen = chosen.val := by
      cases h : (List.finRange L).find? S.cand <;> simp only [h] at hpick <;>
        simp [chosen, h, hpick.2]
    wram_exec [hC.zero]
    -- Freeze the slots of the component in order, from the table left by the earlier ones.
    wram_fold (fun rest z => ∃ t, S.comp.drop (z.regs rRem) = rest ∧
        TableStateAt g { S with table := t } z ∧
        rest.foldl (fun t v => t.set v (freeze chosen (t.getD v none))) t =
          (settle (List.finRange L) S).table ∧
        HoldsList (compBase g) S.comp.reverse z.mem)
      over S.comp cost (fun _ => 5 * L + 20)
    case init =>
      refine ⟨S.table, by wram_simp [List.drop_zero],
        hS.toTableStateAt.of_eq (by regs_frame) (by wram_simp), rfl, ?_⟩
      wram_simp
      exact hS.comp_mem
    case exit =>
      rintro v' m ⟨t, hdrop, -⟩
      rw [List.drop_eq_nil_iff, ← hS.comp_len] at hdrop
      omega
    case step =>
      rintro a as v' m ⟨t, hdrop, hT, hfold, hcm⟩
      have hk : v' rRem < S.comp.length := by
        by_contra h; rw [List.drop_eq_nil_of_le (by omega)] at hdrop; cases hdrop
      rw [List.drop_eq_getElem_cons hk, List.cons_eq_cons] at hdrop
      obtain ⟨rfl, hdrop⟩ := hdrop
      rw [List.foldl_cons] at hfold
      have hv := hS.comp_lt _ (List.getElem_mem hk)
      have hcomp := hS.comp_le
      have hrd : m (compBase g + (S.comp.length - 1 - v' rRem)) = S.comp[v' rRem] := by
        rw [hcm.get _ (by simp; omega), List.getElem_reverse]
        congr 1
        omega
      refine ⟨by rw [hS.comp_len]; exact hk, ?_⟩
      cases hgv : t.getD S.comp[v' rRem] none with
      | none =>
        have hvis := hT.vis_none _ hv hgv
        rw [Data.havoc_mem] at hvis
        wram_exec [freezeCompBody, freezeLoadV, hC.one, hC.compB, hC.visB, hS.comp_len, hrd,
          hvis, hf]
        exact ⟨_, by wram_simp [hdrop], hT.freeze_slot chosen hv (by regs_frame)
          (fun f hf => by cases hgv.symm.trans hf) (fun a _ _ => by wram_simp), hfold,
          by wram_simp; exact hcm⟩
      | some fn =>
        obtain ⟨hvis, hrow⟩ := hT.vis_some _ hv fn hgv
        have hrc := hrow chosen chosen.isLt
        simp only [Data.havoc_mem, Fin.eta] at hvis hrc
        have hcb := tabRow_hi_le_candBase (g := g) hv
        wram_exec [freezeCompBody, freezeLoadV, freezePrep, hC.one, hC.zero, hC.regL, hC.tabB,
          hC.compB, hC.visB, hS.comp_len, hrd, hvis, hch, hrc, hf]
        wram_fold (fun rest z => z.regs rLabIdx + rest.length = L ∧
            (∀ i < z.regs rLabIdx,
              z.mem (tabBase g + S.comp[v' rRem] * L + i) = (fn chosen).val) ∧
            ∀ a, ¬(tabBase g + S.comp[v' rRem] * L ≤ a ∧
              a < tabBase g + S.comp[v' rRem] * L + z.regs rLabIdx) → z.mem a = m a)
          over (List.replicate L ()) cost (fun _ => 3)
        case init => wram_simp; simp
        case exit => rintro v'' m' ⟨hk', -⟩; rw [hC.regL]; omega
        case step =>
          rintro _ as' v'' m' ⟨hk', hpre, hfr⟩
          refine ⟨by rw [hC.regL]; omega, ?_⟩
          wram_exec [freezeSlotBody, hC.one, hf]
          exact ⟨by wram_simp; omega, prefix_write_step (e := fun _ => (fn chosen).val) hpre hfr
            (by wram_simp)⟩
        case post =>
          rintro v'' m' ⟨hk', hpre, hfr⟩
          wram_exec [hC.one, hf]
          refine ⟨by simp; omega, _, by wram_simp [hdrop],
            hT.freeze_slot chosen hv (by regs_frame) (fun f hf' a ha => ?_) (fun a _ ha => ?_),
            hfold, ?_⟩ <;> wram_simp
          · obtain rfl : f = fn := Option.some_inj.mp (hf'.symm.trans hgv)
            exact hpre a (by omega)
          · exact hfr a (hk' ▸ ha)
          · exact hcm.frame fun a h1 h2 => hfr a (by wram_omega)
    case post =>
      rintro v' m ⟨t, -, hT, rfl, -⟩
      wram_exec [hC.zero]
      refine ⟨by simp [freezePass]; linarith,
        hT.frame (by regs_frame) rfl _ le_rfl fun _ _ => by wram_simp, by wram_simp⟩

end Cslib.Complexity.UniqueGames.Propagation
