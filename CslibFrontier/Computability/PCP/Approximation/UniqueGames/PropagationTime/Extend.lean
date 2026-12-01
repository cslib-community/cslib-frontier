/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.Approximation.UniqueGames.PropagationTime.Layout
import all CslibFrontier.Computability.PCP.Approximation.UniqueGames.Propagation
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# Forward/backward constraint composition and preimage inversion (`extendCode`)

This internal module defines and certifies `extendCode`, handling forward composition (`src → dst`),
first-preimage table construction in `[invBase g, invBase g + L)`, backward composition
(`dst → src`), and stack pushing when exactly one endpoint of an incident edge is visited.

## Main definitions

* `Cslib.Complexity.UniqueGames.Propagation.extendCode`: Word-RAM forward/backward edge propagation
  subroutine.

## Main results

* `Cslib.Complexity.UniqueGames.Propagation.extendCode_spec`: `ExecWithin` specification matching
  `extend (List.finRange L) S g.edges[j]` in `28 * L + 30` instructions.
-/

public section

namespace Cslib.Complexity.UniqueGames.Propagation

open Cslib.PCP Cslib.PCP.Encoded Cslib.WordRAM Cslib.WordRAM.Block Reg

private def extendFwdBody : Code .standard 34 := ram[
  rTmp4 ← rTmp2 + rLabIdx;
  rTmp4 ← *rTmp4;
  rTmp4 ← rTmp4 + rTwo;
  rTmp4 ← rEdgeIdx + rTmp4;
  rTmp4 ← *rTmp4;
  rTmp5 ← rTmp3 + rLabIdx;
  *rTmp5 ← rTmp4;
  rLabIdx ← rLabIdx + rOne ]

private def invInitBody : Code .standard 34 := ram[
  rTmp4 ← rInvBase + rLabIdx;
  *rTmp4 ← rL;
  rLabIdx ← rLabIdx + rOne ]

private def invFillBody : Code .standard 34 := ram[
  rTmp4 ← rLabIdx + rTwo;
  rTmp4 ← rEdgeIdx + rTmp4;
  rTmp4 ← *rTmp4;
  rTmp5 ← rInvBase + rTmp4;
  rTmp4 ← *rTmp5;
  if rTmp4 = rL then [ *rTmp5 ← rLabIdx ] else [ rLabIdx ← rLabIdx ];
  rLabIdx ← rLabIdx + rOne ]

private def invLoopsCode : Code .standard 34 := ram[
  rLabIdx ← rZero;
  ⟪.loop (.lt rLabIdx rL) invInitBody⟫;
  rLabIdx ← rZero;
  ⟪.loop (.lt rLabIdx rL) invFillBody⟫ ]

private def extendBwdBody : Code .standard 34 := ram[
  rTmp4 ← rTmp2 + rLabIdx;
  rTmp4 ← *rTmp4;
  rTmp5 ← rInvBase + rTmp4;
  rTmp5 ← *rTmp5;
  if rTmp5 = rL then [ rTmp5 ← rTmp4 ] else [ rTmp5 ← rTmp5 ];
  rTmp4 ← rTmp3 + rLabIdx;
  *rTmp4 ← rTmp5;
  rLabIdx ← rLabIdx + rOne ]

private def extendPush (slotReg : Fin 34) : Code .standard 34 := ram[
  rTmp4 ← rVisBase + slotReg;
  *rTmp4 ← rOne;
  rTmp4 ← rStackBase + rStackLen;
  *rTmp4 ← slotReg;
  rStackLen ← rStackLen + rOne ]

/-- Forward or backward propagation along the current edge when exactly one endpoint is visited. -/
def extendCode : Code .standard 34 := ram[
  ⟪edgeVisLoad⟫;
  if rTmp1 = rOne then [
    if rTmp2 = rZero then [
      ⟪extendPrep rSrc rDst⟫;
      ⟪.loop (.lt rLabIdx rL) extendFwdBody⟫;
      ⟪extendPush rDst⟫
    ] else [ rLabIdx ← rLabIdx ]
  ] else [
    if rTmp2 = rOne then [
      ⟪invLoopsCode⟫;
      ⟪extendPrep rDst rSrc⟫;
      ⟪.loop (.lt rLabIdx rL) extendBwdBody⟫;
      ⟪extendPush rSrc⟫
    ] else [ rLabIdx ← rLabIdx ] ] ]

private theorem extendFwdLoop_spec {L w : ℕ} (g : Graph (Fin L → Fin L)) (x : Data 34)
    (j : ℕ) (hj : j < g.edges.length) (e : Edge (Fin L → Fin L))
    (he : e = g.edges[j]) (f : Fin L → Fin L)
    (hC : ConstRegs g x) (hinp : InputAt g x.mem)
    (heptr : x.regs rEdgeIdx = 4 + j * (L + 2))
    (hsrc_lt : e.src < slots g) (hdst_lt : e.dst < slots g)
    (hsd : e.src ≠ e.dst)
    (ht2 : x.regs rTmp2 = tabBase g + e.src * L)
    (ht3 : x.regs rTmp3 = tabBase g + e.dst * L)
    (hlab : x.regs rLabIdx = 0)
    (hf_mem : ∀ a (ha : a < L), x.mem (tabBase g + e.src * L + a) = (f ⟨a, ha⟩).val)
    (hw : Fits w (wordBound g)) :
    ∃ y, ExecWithin w (.loop (.lt rLabIdx rL) extendFwdBody) x y (L * 10 + 2) ∧
      (∀ a (ha : a < L), y.mem (tabBase g + e.dst * L + a) =
        (e.constraint (f ⟨a, ha⟩)).val) ∧
      ∀ addr, ¬ (tabBase g + e.dst * L ≤ addr ∧
          addr < tabBase g + e.dst * L + L) → y.mem addr = x.mem addr := by
  subst he
  have hed := edge_end_le_headBase hj
  have hcb_src := tabRow_hi_le_candBase (g := g) hsrc_lt
  have hcb_dst := tabRow_hi_le_candBase (g := g) hdst_lt
  have hf (t : ℕ) (ht : t ≤ outBaseAddr g + slots g + 2) : Fits w t := fits_top hw ht
  refine guessLoop_fill (T := 8) (d := tabBase g + g.edges[j].dst * L) (body := extendFwdBody)
    (fun a => (g.edges[j].constraint (f a)).val) hC.regL hlab (by decide) (by decide)
    fun v m hk hfr => ?_
  have hfk := (f ⟨_, hk⟩).isLt
  have hfa : m (tabBase g + g.edges[j].src * L + v rLabIdx) = (f ⟨_, hk⟩).val :=
    (hfr _ fun ⟨h1, h2⟩ => not_in_tabRow (g := g) hsd hk ⟨h1, by omega⟩).trans (hf_mem _ hk)
  have hcfa : m (4 + j * (L + 2) + ((f ⟨_, hk⟩).val + 2)) =
      (g.edges[j].constraint (f ⟨_, hk⟩)).val :=
    (hfr _ (by wram_omega)).trans (hinp.edge_val j hj _ hfk)
  wram_exec [extendFwdBody, hC.one, hC.two, ht2, ht3, heptr, hfa, hcfa, hf]
  wram_simp

private theorem invLoops_spec {L w : ℕ} (g : Graph (Fin L → Fin L)) (x : Data 34)
    (j : ℕ) (hj : j < g.edges.length) (e : Edge (Fin L → Fin L))
    (he : e = g.edges[j])
    (hC : ConstRegs g x) (hinp : InputAt g x.mem)
    (heptr : x.regs rEdgeIdx = 4 + j * (L + 2))
    (hw : Fits w (wordBound g)) :
    ∃ y, ExecWithin w invLoopsCode x y (16 * L + 6) ∧
      (∀ b (hb : b < L),
        (if y.mem (invBase g + b) = L then b else y.mem (invBase g + b)) =
          (preimage (List.finRange L) e.constraint ⟨b, hb⟩).val) ∧
      ∀ addr, ¬ (invBase g ≤ addr ∧ addr < invBase g + L) → y.mem addr = x.mem addr := by
  subst he
  have hed := edge_end_le_headBase hj
  have hf (t : ℕ) (ht : t ≤ outBaseAddr g + slots g + 2) : Fits w t := fits_top hw ht
  apply WP.exists_execWithin
  wram_exec [invLoopsCode, hC.zero]
  wram_call (guessLoop_fill (w := w) (T := 3) (d := invBase g) (body := invInitBody)
    (fun (_ : Fin L) => L) (hL := by wram_simp [hC.regL]) (step := fun v m hk _ => by
      wram_exec [invInitBody, hC.one, hC.regL, hC.invB, hf]; wram_simp) ..) framed
    with v m ⟨hinit, hfr1⟩
  let invAt (k b : ℕ) (hb : b < L) : ℕ :=
    (((List.finRange L).take k).find? fun a => decide (g.edges[j].constraint a = ⟨b, hb⟩)).elim
      L Fin.val
  wram_exec [hC.zero]
  -- `invBase g + b` holds the first guess below `rLabIdx` sent to `b`, or `L` if there is none.
  wram_fold (fun rest z => z.regs rLabIdx + rest.length = L ∧
      (∀ b (hb : b < L), z.mem (invBase g + b) = invAt (z.regs rLabIdx) b hb) ∧
      ∀ a, ¬(invBase g ≤ a ∧ a < invBase g + L) → z.mem a = x.mem a)
    over (List.replicate L ()) cost (fun _ => 9)
  case init => wram_simp; exact ⟨by simp, fun b hb => by simp [invAt, hinit b hb], hfr1⟩
  case exit => rintro v' m' ⟨hk, -⟩; rw [hC.regL]; omega
  case step =>
    rintro _ as v' m' ⟨hk, hinv, hfr⟩
    have hk' : v' rLabIdx < L := by omega
    refine ⟨by rw [hC.regL]; exact hk', ?_⟩
    have hbk := (g.edges[j].constraint ⟨_, hk'⟩).isLt
    have hcm : m' (4 + j * (L + 2) + (v' rLabIdx + 2)) = (g.edges[j].constraint ⟨_, hk'⟩).val :=
      (hfr _ (by wram_omega)).trans (hinp.edge_val j hj _ hk')
    have hnext (b : ℕ) (hb : b < L) : invAt (v' rLabIdx + 1) b hb =
        if b = (g.edges[j].constraint ⟨_, hk'⟩).val ∧ invAt (v' rLabIdx) b hb = L then v' rLabIdx
        else invAt (v' rLabIdx) b hb := by
      simp only [invAt, List.take_succ_finRange hk', List.find?_append]
      cases ((List.finRange L).take (v' rLabIdx)).find?
          (fun a => decide (g.edges[j].constraint a = ⟨b, hb⟩)) with
      | none => simp [Fin.ext_iff, eq_comm]; split <;> rfl
      | some a => simp [Fin.ext_iff, eq_comm, a.isLt.ne']
    wram_exec [invFillBody, hC.one, hC.two, hC.regL, hC.invB, heptr, hcm, hinv, hf]
    all_goals wram_simp
    · refine ⟨by omega, fun b hb => ?_, fun a ha => ?_⟩ <;>
        simp only [Data.write_mem, Data.set_mem, Data.havoc_mem]
      · rcases eq_or_ne b (g.edges[j].constraint ⟨_, hk'⟩).val with rfl | hne
        · simp [hnext, hc]
        · rw [Function.update_of_ne (by omega), hinv b hb, hnext]; simp [hne]
      · rw [Function.update_of_ne (by omega)]; exact hfr a ha
    · refine ⟨by omega, fun b hb => ?_, hfr⟩
      rw [hinv b hb, hnext]
      rcases eq_or_ne b (g.edges[j].constraint ⟨_, hk'⟩).val with rfl | hne
      · simp [hc]
      · simp [hne]
  case post =>
    rintro v' m' ⟨hk, hinv, hfr⟩
    refine ⟨by simp; omega, fun b hb => ?_, hfr⟩
    rw [hinv b hb, hk]
    simp only [invAt, List.take_of_length_le (List.length_finRange.le), preimage]
    cases (List.finRange L).find? (fun a => decide (g.edges[j].constraint a = ⟨b, hb⟩)) <;>
      simp [(Fin.isLt _).ne]

private theorem extendBwdLoop_spec {L w : ℕ} (g : Graph (Fin L → Fin L)) (x : Data 34)
    (j : ℕ) (hj : j < g.edges.length) (e : Edge (Fin L → Fin L))
    (he : e = g.edges[j]) (h : Fin L → Fin L)
    (hC : ConstRegs g x)
    (hsrc_lt : e.src < slots g) (hdst_lt : e.dst < slots g)
    (hsd : e.src ≠ e.dst)
    (ht2 : x.regs rTmp2 = tabBase g + e.dst * L)
    (ht3 : x.regs rTmp3 = tabBase g + e.src * L)
    (hlab : x.regs rLabIdx = 0)
    (hh_mem : ∀ a (ha : a < L), x.mem (tabBase g + e.dst * L + a) = (h ⟨a, ha⟩).val)
    (hinv_mem : ∀ b (hb : b < L),
      (if x.mem (invBase g + b) = L then b else x.mem (invBase g + b)) =
        (preimage (List.finRange L) e.constraint ⟨b, hb⟩).val)
    (hw : Fits w (wordBound g)) :
    ∃ y, ExecWithin w (.loop (.lt rLabIdx rL) extendBwdBody) x y (L * 12 + 2) ∧
      (∀ a (ha : a < L), y.mem (tabBase g + e.src * L + a) =
        (preimage (List.finRange L) e.constraint (h ⟨a, ha⟩)).val) ∧
      ∀ addr, ¬ (tabBase g + e.src * L ≤ addr ∧
          addr < tabBase g + e.src * L + L) → y.mem addr = x.mem addr := by
  subst he
  have hcb_src := tabRow_hi_le_candBase (g := g) hsrc_lt
  have hcb_dst := tabRow_hi_le_candBase (g := g) hdst_lt
  have hf (t : ℕ) (ht : t ≤ outBaseAddr g + slots g + 2) : Fits w t := fits_top hw ht
  refine guessLoop_fill (T := 10) (d := tabBase g + g.edges[j].src * L) (body := extendBwdBody)
    (fun a => (preimage (List.finRange L) g.edges[j].constraint (h a)).val) hC.regL hlab
    (by decide) (by decide) fun v m hk hfr => ?_
  have hhk := (h ⟨_, hk⟩).isLt
  have hha : m (tabBase g + g.edges[j].dst * L + v rLabIdx) = (h ⟨_, hk⟩).val :=
    (hfr _ fun ⟨h1, h2⟩ => not_in_tabRow (g := g) (Ne.symm hsd) hk ⟨h1, by omega⟩).trans
      (hh_mem _ hk)
  have hiv : m (invBase g + (h ⟨_, hk⟩).val) = x.mem (invBase g + (h ⟨_, hk⟩).val) :=
    hfr _ (by wram_omega)
  have hb : (if x.mem (invBase g + (h ⟨_, hk⟩).val) = L then (h ⟨_, hk⟩).val
      else x.mem (invBase g + (h ⟨_, hk⟩).val)) =
      (preimage (List.finRange L) g.edges[j].constraint (h ⟨_, hk⟩)).val := by
    simpa only [Fin.eta] using hinv_mem _ hhk
  wram_exec [extendBwdBody, hC.one, hC.regL, hC.invB, ht2, ht3, hha, hiv, hf]
  all_goals wram_simp; rw [← hb]; simp [hc]

/-- Specification for `extendCode`. -/
theorem extendCode_spec {L w : ℕ} (g : Graph (Fin L → Fin L)) (S : State (Fin L))
    (x : Data 34) (j : ℕ) (hj : j < g.edges.length)
    (hS : StateAt g S x)
    (heptr : x.regs rEdgeIdx = 4 + j * (L + 2))
    (hsrc_reg : x.regs rSrc = g.edges[j].src)
    (hdst_reg : x.regs rDst = g.edges[j].dst)
    (hw : Fits w (wordBound g)) :
    ∃ y, ExecWithin w extendCode x y (28 * L + 30) ∧
      StateAt g (extend (List.finRange L) S g.edges[j]) y ∧
      y.regs rEdgeIdx = 4 + j * (L + 2) ∧
      y.regs rSrc = g.edges[j].src ∧ y.regs rDst = g.edges[j].dst ∧
      y.regs rCurNode = x.regs rCurNode ∧ y.regs rRem = x.regs rRem ∧
      y.regs rOuterIdx = x.regs rOuterIdx ∧
      ∀ a < visBase g, y.mem a = x.mem a := by
  set e := g.edges[j] with he_def
  have hC := hS.consts
  have hinp := hS.inp
  have hs_lt : e.src < slots g := src_lt_slots (List.getElem_mem hj)
  have hd_lt : e.dst < slots g := dst_lt_slots (List.getElem_mem hj)
  have hcb_s := tabRow_hi_le_candBase (g := g) hs_lt
  have hcb_d := tabRow_hi_le_candBase (g := g) hd_lt
  have hstk : S.stack.length ≤ slots g := by
    have hpot : S.potential ≤ slots g := hS.pot_le
    unfold State.potential at hpot; omega
  obtain ⟨_, _, _, _, _, _, _, _⟩ : Fits w (e.src * L) ∧ Fits w (e.dst * L) ∧
      Fits w (visBase g + e.src) ∧ Fits w (visBase g + e.dst) ∧ Fits w (tabBase g + e.src * L) ∧
      Fits w (tabBase g + e.dst * L) ∧ Fits w (stackBase g + S.stack.length) ∧
      Fits w (S.stack.length + 1) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact fits_top hw (by wram_omega)
  -- Push the unvisited slot `v` whose row `fn` memory `m` holds, over the memory `mb` that differs
  -- from that of `x` only in the inversion scratch array.
  have mkPush {y : Data 34} {mb m : ℕ → ℕ} {v : ℕ} {fn : Fin L → Fin L}
      (hmb : ∀ a, ¬(invBase g ≤ a ∧ a < invBase g + L) → mb a = x.mem a)
      (hv : v < slots g) (hn : S.get v = none)
      (hrow : ∀ a (ha : a < L), m (tabBase g + v * L + a) = (fn ⟨a, ha⟩).val)
      (hfr : ∀ a, ¬ (tabBase g + v * L ≤ a ∧ a < tabBase g + v * L + L) → m a = mb a)
      (hcy : ConstRegs g y) (hsl : y.regs rStackLen = S.stack.length + 1)
      (hcl : y.regs rCompLen = S.comp.length)
      (hym : y.mem = Function.update (Function.update m (visBase g + v) 1)
        (stackBase g + S.stack.length) v) :
      StateAt g (push S v fn) y ∧ ∀ a < visBase g, y.mem a = x.mem a := by
    have := tabRow_hi_le_candBase (g := g) hv
    have hSb : StateAt g S { x with mem := mb } :=
      hS.frame_inv (by regs_frame) hS.stack_len hS.comp_len hmb
    have hstk : HoldsList (stackBase g) (S.stack.reverse ++ [v]) y.mem := by
      simpa only [hym, List.length_reverse] using
        (hSb.stack_mem.frame fun a ha1 ha2 => by
          rw [Function.update_of_ne (by wram_omega), hfr _ (by wram_omega)]).append_one v
    refine ⟨hSb.push_slot hcy hv hn (fun a ha => ?_) ?_ hstk hsl hcl fun a hnr hnv hns => ?_,
      fun a ha => ?_⟩ <;> rw [hym]
    · rw [Function.update_of_ne (by wram_omega), Function.update_of_ne (by wram_omega)]
      exact hrow a ha
    · rw [Function.update_of_ne (by wram_omega), Function.update_self]
    · rw [Function.update_of_ne hns, Function.update_of_ne hnv, hfr a hnr]
    · rw [Function.update_of_ne (by wram_omega), Function.update_of_ne (by omega),
        hfr _ (by wram_omega), hmb _ (by wram_omega)]
  apply WP.exists_execWithin
  wram_exec [extendCode, edgeVisLoad, extendPrep, extendPush, hC.visB, hC.one, hC.zero, hC.regL,
    hC.tabB, hsrc_reg, hdst_reg]
  case pos.pos =>
    rename_i hvs
    obtain ⟨f, hgs⟩ : ∃ f, S.get e.src = some f := Option.ne_none_iff_exists'.mp fun hn => by
      simp [hS.vis_none _ hs_lt hn] at hvs
    have hgd : S.get e.dst = none := Option.eq_none_iff_forall_ne_some.mpr fun h hh => by
      simp [(hS.vis_some _ hd_lt h hh).1] at hc
    have hsd : e.src ≠ e.dst := fun h0 => by rw [h0, hgd] at hgs; cases hgs
    have htab_s := (hS.vis_some _ hs_lt f hgs).2
    wram_call (extendFwdLoop_spec (w := w) g _ j hj e he_def f ..) framed with v m ⟨hrow, hfr⟩
    wram_exec [extendPush, hC.one, hC.visB, hC.stackB, hS.stack_len, hdst_reg]
    simp only [extend, hgs, hgd]
    wram_simp [heptr, hsrc_reg, hdst_reg]
    exact mkPush (fun _ _ => rfl) hd_lt hgd hrow hfr (by wram_simp [hC])
      (by wram_simp [hS.stack_len]) (by wram_simp [hS.comp_len]) (by wram_simp)
  case neg.pos =>
    rename_i hvs
    obtain ⟨h, hgd⟩ : ∃ h, S.get e.dst = some h := Option.ne_none_iff_exists'.mp fun hn => by
      simp [hS.vis_none _ hd_lt hn] at hc
    have hgs : S.get e.src = none := Option.eq_none_iff_forall_ne_some.mpr fun f hf =>
      hvs (hS.vis_some _ hs_lt f hf).1
    have hsd : e.src ≠ e.dst := fun h0 => by rw [h0, hgd] at hgs; cases hgs
    have htab_d := (hS.vis_some _ hd_lt h hgd).2
    wram_call (invLoops_spec (w := w) g _ j hj e he_def ..) framed with v m ⟨hinv, hfr⟩
    wram_exec [extendPrep, hC.zero, hC.regL, hC.tabB, hsrc_reg, hdst_reg]
    wram_call (extendBwdLoop_spec (w := w) g _ j hj e he_def h (hC := by wram_simp [hC])
      (hh_mem := fun a ha => by wram_simp; exact (hfr _ (by wram_omega)).trans (htab_d a ha)) ..)
      framed with v' m' ⟨hrow, hfr'⟩
    wram_exec [extendPush, hC.one, hC.visB, hC.stackB, hS.stack_len, hsrc_reg]
    simp only [extend, hgs, hgd]
    wram_simp [heptr, hsrc_reg, hdst_reg]
    exact mkPush hfr hs_lt hgs hrow hfr' (by wram_simp [hC]) (by wram_simp [hS.stack_len])
      (by wram_simp [hS.comp_len]) (by wram_simp)
  -- Otherwise no endpoint or both are visited, and nothing changes.
  all_goals
    have hext : extend (List.finRange L) S e = S := by
      rcases hgs : S.get e.src with _ | f <;> rcases hgd : S.get e.dst with _ | h <;>
        simp only [extend, hgs, hgd]
      · have := hS.vis_none _ hs_lt hgs; have := (hS.vis_some _ hd_lt h hgd).1; omega
      · have := hS.vis_none _ hd_lt hgd; have := (hS.vis_some _ hs_lt f hgs).1; omega
    wram_simp [hext, heptr, hsrc_reg, hdst_reg]
    exact ⟨hS.of_eq (by wram_simp [hC]) (by wram_simp [hS.stack_len])
      (by wram_simp [hS.comp_len]) (by wram_simp), fun _ _ => trivial⟩

end Cslib.Complexity.UniqueGames.Propagation
