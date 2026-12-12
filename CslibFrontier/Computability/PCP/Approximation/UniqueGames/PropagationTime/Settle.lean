/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.Approximation.UniqueGames.PropagationTime.Layout
import CslibFrontier.Computability.WordRAM.SymbolicExec.ListLoop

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

private theorem drop_cons {α : Type*} {l as : List α} {a : α} {k : ℕ}
    (h : l.drop k = a :: as) : ∃ hk : k < l.length, l[k] = a ∧ l.drop (k + 1) = as := by
  have hk : k < l.length :=
    Nat.lt_of_not_le fun hle => List.cons_ne_nil a as (h.symm.trans (List.drop_eq_nil_of_le hle))
  exact ⟨hk, List.cons_eq_cons.mp ((List.drop_eq_getElem_cons hk).symm.trans h)⟩

private theorem pickChosenLoop_spec {L w : ℕ} [NeZero L] (g : Graph (Fin L → Fin L))
    (cand : Fin L → Bool) (x : Data 34) (hC : ConstRegs g x)
    (hcand : ∀ a (ha : a < L), x.mem (candBase g + a) = (cand ⟨a, ha⟩).toNat)
    (hch0 : x.regs rChosen = 0) (ht3 : x.regs rTmp3 = 0) (hlab0 : x.regs rLabIdx = 0)
    (hw : Fits w (wordBound g)) :
    ∃ y, ExecWithin w (.loop (.lt rLabIdx rL) pickChosenBody) x y (11 * L + 2) ∧
      y.regs rChosen = (((List.finRange L).find? cand).getD default).val ∧
      y.mem = x.mem := by
  have htop := fits_top hw le_rfl
  set chosen : Fin L := ((List.finRange L).find? cand).getD default
  apply WP.exists_execWithin
  -- `rTmp3` flags whether a candidate was met among the guesses scanned, and `rChosen` holds it.
  wram_fold (fun rest z => (List.finRange L).drop (z.regs rLabIdx) = rest ∧ z.mem = x.mem ∧
      (z.regs rTmp3 = 0 ∧ z.regs rChosen = 0 ∧ (rest.find? cand).getD default = chosen ∨
       z.regs rTmp3 = 1 ∧ z.regs rChosen = chosen.val))
    over (List.finRange L) cost (fun _ => 9)
  case init => exact ⟨by simp [hlab0], rfl, Or.inl ⟨ht3, hch0, rfl⟩⟩
  case exit => exact fun _ _ ⟨hd, _⟩ =>
    Nat.not_lt_of_ge (by simpa [hC.regL] using List.drop_eq_nil_iff.mp hd)
  case step =>
    rintro a as v m ⟨hd, rfl, hpick⟩
    obtain ⟨hk, rfl, hd'⟩ := drop_cons hd
    rw [List.length_finRange] at hk
    refine ⟨hC.regL ▸ hk, ?_⟩
    rcases hpick with ⟨hf0, hc0, hfind⟩ | ⟨hf1, hc1⟩
    · cases hck : cand ⟨v rLabIdx, hk⟩ <;>
        simp only [List.getElem_finRange, Fin.cast_mk, hck, List.find?_cons,
          Option.getD_some] at hfind <;>
        wram_exec * [pickChosenBody, hf0, hcand _ hk, hck] <;>
        wram_simp [hd', hf0, hc0]
      · exact Or.inl hfind
      · exact Or.inr (congrArg Fin.val hfind)
    · wram_exec * [pickChosenBody, hf1]
      wram_simp [hd', hf1, hc1, or_true]
  case post =>
    rintro v m ⟨-, rfl, hpick⟩
    exact ⟨by simp [Nat.mul_comm],
      hpick.elim (fun ⟨_, hc0, hf⟩ => by simp [← hf, hc0]) (·.2), rfl⟩

/-- Specification for `settleCode`. -/
theorem settleCode_spec {L w : ℕ} [NeZero L] (g : Graph (Fin L → Fin L))
    (S : State (Fin L)) (x : Data 34) (hS : StateAt g S x) (hw : Fits w (wordBound g)) :
    ∃ y, ExecWithin w settleCode x y ((11 * L + 10) + freezePass L * S.comp.length) ∧
      TableStateAt g (settle (List.finRange L) S) y ∧
      y.regs rOuterIdx = x.regs rOuterIdx := by
  have hC := hS.consts
  have htop := fits_top hw le_rfl
  wram_exec * [settleCode, settlePickInit]
  wram_call (pickChosenLoop_spec (w := w) g S.cand _ (hcand := hS.cand_mem) ..) framed
    with v m ⟨hch, hm⟩
  set chosen : Fin L := ((List.finRange L).find? S.cand).getD default
  wram_exec * []
  -- Freeze the slots of the component in order, from the table left by the earlier ones.
  wram_fold (fun rest z => ∃ t, S.comp.drop (z.regs rRem) = rest ∧
      TableStateAt g { S with table := t } z ∧
      rest.foldl (fun t v => t.set v (freeze chosen (t.getD v none))) t =
        (settle (List.finRange L) S).table ∧
      HoldsList (compBase g) S.comp.reverse z.mem)
    over S.comp cost (fun _ => 5 * L + 20)
  case init => exact ⟨S.table, by wram_simp [List.drop_zero],
    hS.toTableStateAt.of_eq (by regs_frame) (by wram_simp [hm]), rfl,
    by wram_simp [hm, hS.comp_mem]⟩
  case exit => exact fun _ _ ⟨_, hdrop, _⟩ =>
    Nat.not_lt_of_ge (hS.comp_len ▸ List.drop_eq_nil_iff.mp hdrop)
  case step =>
    rintro a as v' m' ⟨t, hdrop, hT, hfold, hcm⟩
    obtain ⟨hk, ha, hdrop'⟩ := drop_cons hdrop
    rw [List.foldl_cons] at hfold
    have hv : a < slots g := hS.comp_lt _ (ha ▸ List.getElem_mem hk)
    have hcomp := hS.comp_le
    have hrd : m' (compBase g + (S.comp.length - 1 - v' rRem)) = a := by
      rw [hcm.get _ (by simp; omega), List.getElem_reverse, ← ha]
      exact getElem_congr_idx (by omega)
    refine ⟨hS.comp_len ▸ hk, ?_⟩
    cases hgv : t.getD a none with
    | none =>
      wram_exec * [freezeCompBody, freezeLoadV, hrd, Data.havoc_mem .. ▸ hT.vis_none _ hv hgv]
      exact ⟨_, by wram_simp [hdrop'], hT.freeze_slot chosen hv (by regs_frame)
        (fun f hf => by cases hgv.symm.trans hf) (fun _ _ _ => by wram_simp), hfold,
        by wram_simp [hcm]⟩
    | some fn =>
      obtain ⟨hvis, hrow⟩ := hT.vis_some _ hv fn hgv
      have hrc : m' (tabBase g + a * L + chosen.val) = (fn chosen).val := by
        simpa only [Data.havoc_mem] using hrow chosen chosen.isLt
      have hcb := tabRow_hi_le_candBase (g := g) hv
      wram_exec * [freezeCompBody, freezeLoadV, freezePrep, hrd, Data.havoc_mem .. ▸ hvis, hch, hrc]
      wram_call (guessLoop_fill (L := L) (w := w) (T := 3) (d := tabBase g + a * L)
        (fun _ => (fn chosen).val) (hL := by wram_simp [hC.regL]) (step := fun _ _ hk _ => by
          wram_exec * [freezeSlotBody]
          wram_simp) ..) framed with v'' m'' ⟨hrow, hfr⟩
      wram_exec * []
      exact ⟨_, by wram_simp [hdrop'],
        hT.freeze_slot chosen hv (by wram_simp [hC])
          (fun f hf' i hi => Option.some_inj.mp (hgv.symm.trans hf') ▸ by wram_simp [hrow i hi])
          (fun i _ hi => by wram_simp [hfr i hi]),
        hfold, by wram_simp [hcm.frame fun i _ _ => hfr i (by wram_omega)]⟩
  case post =>
    rintro v' m' ⟨t, -, hT, rfl, -⟩
    wram_exec * []
    exact ⟨by simp [freezePass]; linarith,
      hT.frame (by regs_frame) rfl _ le_rfl fun _ _ => by wram_simp, by wram_simp⟩

end Cslib.Complexity.UniqueGames.Propagation
