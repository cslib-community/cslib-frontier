/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.Approximation.UniqueGames.PropagationTime.Layout
import all CslibFrontier.Computability.PCP.Approximation.UniqueGames.Propagation
import CslibFrontier.Computability.WordRAM.CountingLoop

/-!
# Seed initialization (`startCode`) and candidate pruning (`pruneCode`)

This internal module defines and certifies `startCode` (initializing an unvisited seed's identity
row, candidate array, visited flag, and singleton stack) and `pruneCode` (zeroing candidate bits
that violate an edge whose endpoints are both visited).

## Main definitions

* `Cslib.Complexity.UniqueGames.Propagation.startCode`: Word-RAM component seed initialization.
* `Cslib.Complexity.UniqueGames.Propagation.pruneCode`: Word-RAM candidate-pruning pass on a
  both-visited edge.

## Main results

* `Cslib.Complexity.UniqueGames.Propagation.startCode_spec`: `ExecWithin` specification matching
  `start S s` in `7 * L + 12` instructions.
* `Cslib.Complexity.UniqueGames.Propagation.pruneCode_spec`: `ExecWithin` specification matching
  `prune S g.edges[j]` in `16 * L + 16` instructions.
-/

public section

namespace Cslib.Complexity.UniqueGames.Propagation

open Cslib.PCP Cslib.PCP.Encoded Cslib.WordRAM Cslib.WordRAM.Block Reg

private def startBody : Code .standard 34 := ram[
  rTmp1 ← rTmp2 + rLabIdx;
  *rTmp1 ← rLabIdx;
  rTmp1 ← rCandBase + rLabIdx;
  *rTmp1 ← rOne;
  rLabIdx ← rLabIdx + rOne ]

private def startPre : Code .standard 34 := ram[
  rTmp2 ← rSrc * rL;
  rTmp2 ← rTabBase + rTmp2;
  rLabIdx ← rZero ]

private def startPost : Code .standard 34 := ram[
  rTmp1 ← rVisBase + rSrc;
  *rTmp1 ← rOne;
  *rStackBase ← rSrc;
  rStackLen ← rOne;
  rCompLen ← rZero ]

/-- Initialize seed `rSrc`: identity table row, all-1 candidate array, `vis = 1`, singleton
stack. -/
def startCode : Code .standard 34 := ram[
  ⟪startPre⟫;
  ⟪.loop (.lt rLabIdx rL) startBody⟫;
  ⟪startPost⟫ ]

private def pruneBody : Code .standard 34 := ram[
  rTmp1 ← rCandBase + rLabIdx;
  rTmp4 ← *rTmp1;
  if rTmp4 = rOne then [
    rTmp4 ← rTmp2 + rLabIdx;
    rTmp4 ← *rTmp4;
    rTmp4 ← rTmp4 + rTwo;
    rTmp4 ← rEdgeIdx + rTmp4;
    rTmp4 ← *rTmp4;
    rTmp5 ← rTmp3 + rLabIdx;
    rTmp5 ← *rTmp5;
    if rTmp4 = rTmp5 then [ rLabIdx ← rLabIdx ] else [ *rTmp1 ← rZero ]
  ] else [ rLabIdx ← rLabIdx ];
  rLabIdx ← rLabIdx + rOne ]

/-- Prune surviving candidate guesses that violate the current edge when both endpoints are
visited. -/
def pruneCode : Code .standard 34 := ram[
  ⟪edgeVisLoad⟫;
  if rTmp1 = rOne then [
    if rTmp2 = rOne then [
      ⟪extendPrep rSrc rDst⟫;
      ⟪.loop (.lt rLabIdx rL) pruneBody⟫
    ] else [ rLabIdx ← rLabIdx ]
  ] else [ rLabIdx ← rLabIdx ] ]

/-- Specification for `startCode`. -/
theorem startCode_spec {L w : ℕ} (g : Graph (Fin L → Fin L)) (S : State (Fin L))
    (x : Data 34) (s : ℕ) (hT : TableStateAt g S x) (hs_reg : x.regs rSrc = s)
    (hs : s < slots g) (hw : Fits w (wordBound g)) :
    ∃ y, ExecWithin w startCode x y (7 * L + 12) ∧
      StateAt g (start S s) y ∧ y.regs rOuterIdx = x.regs rOuterIdx := by
  have hcb := tabRow_hi_le_candBase (g := g) hs
  have : Fits w (s * L) := fits_top hw (by wram_omega)
  have : Fits w (tabBase g + s * L) := fits_top hw (by wram_omega)
  obtain ⟨x1, hx1, hc1, hs1, htmp1, hlab1, hidx1, hm1⟩ :
      ∃ x1, ExecWithin w startPre x x1 3 ∧
        ConstRegs g x1 ∧ x1.regs rSrc = s ∧ x1.regs rTmp2 = tabBase g + s * L ∧
        x1.regs rLabIdx = 0 ∧ x1.regs rOuterIdx = x.regs rOuterIdx ∧ x1.mem = x.mem := by
    wram_exec [startPre, hT.consts.zero, hT.consts.regL, hT.consts.tabB, hs_reg]
    exact ⟨by wram_simp [hT.consts], by wram_simp [hs_reg], by wram_simp, by wram_simp,
      by wram_simp, by wram_simp⟩
  let P (k : ℕ) (z : Data 34) : Prop :=
    ConstRegs g z ∧ z.regs rSrc = s ∧ z.regs rTmp2 = tabBase g + s * L ∧
    z.regs rOuterIdx = x.regs rOuterIdx ∧
    (∀ a < k, z.mem (tabBase g + s * L + a) = a) ∧
    (∀ a < k, z.mem (candBase g + a) = 1) ∧
    ∀ addr, ¬ (tabBase g + s * L ≤ addr ∧ addr < tabBase g + s * L + k) →
      ¬ (candBase g ≤ addr ∧ addr < candBase g + k) → z.mem addr = x.mem addr
  obtain ⟨x2, hx2, ⟨hc2, hs2, _, hidx2, htab2, hcand2, hfr2⟩, _⟩ :=
    ExecWithin.loop_count (w := w) (index := rLabIdx) (limit := rL) (body := startBody)
      (N := L) (T := 5) P (fun _ hz => hz.1.regL)
      (fun z ⟨hzC, hzS, hzT2, hzIdx, hzTab, hzCand, hzFr⟩ hk => by
        set k := z.regs rLabIdx
        have hk_reg : z.regs rLabIdx = k := rfl
        have : Fits w (tabBase g + s * L + k) := fits_top hw (by wram_omega)
        have : Fits w (candBase g + k) := fits_top hw (by wram_omega)
        have : Fits w (k + 1) := fits_top hw (by wram_omega)
        wram_exec [startBody, hzC.one, hzC.candB, hzT2, hk_reg]
        refine ⟨⟨by wram_simp [hzC], by wram_simp [hzS], by wram_simp [hzT2],
          by wram_simp [hzIdx], ?_, ?_, ?_⟩, by wram_simp⟩
        · intro a ha
          simp only [Data.write_mem, Data.set_mem,
            Function.update_of_ne (by omega : tabBase g + s * L + a ≠ candBase g + k)]
          by_cases hak : a = k
          · subst hak; exact Function.update_self _ _ _
          · rw [Function.update_of_ne (by omega)]
            exact hzTab a (by omega)
        · intro a ha
          simp only [Data.write_mem, Data.set_mem]
          by_cases hak : a = k
          · subst hak; exact Function.update_self _ _ _
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hzCand a (by omega)
        · intro addr h1 h2
          simp only [Data.write_mem, Data.set_mem,
            Function.update_of_ne (by omega : addr ≠ candBase g + k),
            Function.update_of_ne (by omega : addr ≠ tabBase g + s * L + k)]
          exact hzFr addr (by omega) (by omega))
      (hlab1.symm ▸ Nat.zero_le L)
      (hlab1.symm ▸ ⟨hc1, hs1, htmp1, hidx1, fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ h => absurd h (Nat.not_lt_zero _), fun addr _ _ => congrFun hm1 addr⟩)
  rw [hlab1, Nat.sub_zero] at hx2
  have : Fits w (visBase g + s) := fits_top hw (by wram_omega)
  obtain ⟨y, hx3, hc3, hstk3, hcmp3, hidx3, hym⟩ :
      ∃ y, ExecWithin w startPost x2 y 5 ∧
        ConstRegs g y ∧ y.regs rStackLen = 1 ∧ y.regs rCompLen = 0 ∧
        y.regs rOuterIdx = x.regs rOuterIdx ∧
        y.mem = Function.update (Function.update x2.mem (visBase g + s) 1) (stackBase g) s := by
    wram_exec [startPost, hc2.zero, hc2.one, hc2.visB, hc2.stackB, hs2]
    exact ⟨by wram_simp [hc2], by wram_simp, by wram_simp, by wram_simp [hidx2], by wram_simp⟩
  refine ⟨y, (hx1.seq (hx2.seq hx3)).mono (by omega), ?_, hidx3⟩
  refine ⟨hT.set_slot hs hc3 rfl nofun (fun _ h => by
      cases h
      refine ⟨by rw [hym, Function.update_of_ne (by wram_omega), Function.update_self],
        fun a ha => ?_⟩
      rw [hym, Function.update_of_ne (by wram_omega), Function.update_of_ne (by wram_omega)]
      exact htab2 a ha)
      fun a ha hrow hvis => by
        rw [hym, Function.update_of_ne (by wram_omega), Function.update_of_ne hvis]
        exact hfr2 a hrow (by omega),
    potential_start hT.len_table (hT.len_table ▸ hs),
    fun a ha => by
      rw [hym, Function.update_of_ne (by wram_omega),
        Function.update_of_ne (by wram_omega)]
      exact hcand2 a ha,
    hstk3, fun u hu => (List.mem_singleton.mp hu) ▸ hs,
    by simp only [start, List.reverse_singleton, holdsList_cons_iff, holdsList_nil, and_true, hym,
      Function.update_self],
    hcmp3, Nat.zero_le _, fun _ h => by simp only [start, List.not_mem_nil] at h, holdsList_nil _ _⟩

/-- Specification for `pruneCode`. -/
theorem pruneCode_spec {L w : ℕ} (g : Graph (Fin L → Fin L)) (S : State (Fin L))
    (x : Data 34) (j : ℕ) (hj : j < g.edges.length)
    (hS : StateAt g S x)
    (heptr : x.regs rEdgeIdx = 4 + j * (L + 2))
    (hsrc_reg : x.regs rSrc = g.edges[j].src)
    (hdst_reg : x.regs rDst = g.edges[j].dst)
    (hw : Fits w (wordBound g)) :
    ∃ y, ExecWithin w pruneCode x y (16 * L + 16) ∧
      StateAt g (prune S g.edges[j]) y ∧
      y.regs rCurNode = x.regs rCurNode ∧ y.regs rRem = x.regs rRem ∧
      y.regs rOuterIdx = x.regs rOuterIdx ∧
      ∀ a < visBase g, y.mem a = x.mem a := by
  set e := g.edges[j] with he_def
  have hC := hS.consts
  have hs_lt : e.src < slots g := src_lt_slots (List.getElem_mem hj)
  have hd_lt : e.dst < slots g := dst_lt_slots (List.getElem_mem hj)
  have hcb_s := tabRow_hi_le_candBase (g := g) hs_lt
  have hcb_d := tabRow_hi_le_candBase (g := g) hd_lt
  have hed := edge_end_le_headBase hj
  have hf (t : ℕ) (ht : t ≤ outBaseAddr g + slots g + 2) : Fits w t := fits_top hw ht
  obtain ⟨_, _, _, _, _, _⟩ : Fits w (e.src * L) ∧ Fits w (e.dst * L) ∧
      Fits w (visBase g + e.src) ∧ Fits w (visBase g + e.dst) ∧ Fits w (tabBase g + e.src * L) ∧
      Fits w (tabBase g + e.dst * L) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact fits_top hw (by wram_omega)
  apply WP.exists_execWithin
  wram_exec [pruneCode, edgeVisLoad, extendPrep, hC.visB, hC.one, hC.zero, hC.regL, hC.tabB,
    hsrc_reg, hdst_reg]
  case pos.pos =>
    rename_i hvs
    obtain ⟨f, hgs⟩ := Option.ne_none_iff_exists'.mp fun hn => by
      simp [hS.vis_none _ hs_lt hn] at hvs
    obtain ⟨h, hgd⟩ := Option.ne_none_iff_exists'.mp fun hn => by
      simp [hS.vis_none _ hd_lt hn] at hc
    have htab_s := (hS.vis_some _ hs_lt f hgs).2
    have htab_d := (hS.vis_some _ hd_lt h hgd).2
    -- Each surviving guess `a` stays a candidate exactly when the edge maps `f a` to `h a`.
    wram_call (guessLoop_fill (w := w) (T := 14) (body := pruneBody) (d := candBase g)
      (fun a => (S.cand a && decide (e.constraint (f a) = h a)).toNat)
      (hL := by wram_simp [hC.regL]) (step := fun v m hk hfr => by
        have hck : m (candBase g + v rLabIdx) = (S.cand ⟨_, hk⟩).toNat :=
          (hfr _ (by omega)).trans (hS.cand_mem _ hk)
        have hfk := (f ⟨_, hk⟩).isLt
        have hfa : m (tabBase g + e.src * L + v rLabIdx) = (f ⟨_, hk⟩).val :=
          (hfr _ (by omega)).trans (htab_s _ hk)
        have hha : m (tabBase g + e.dst * L + v rLabIdx) = (h ⟨_, hk⟩).val :=
          (hfr _ (by omega)).trans (htab_d _ hk)
        have hcfa : m (4 + j * (L + 2) + ((f ⟨_, hk⟩).val + 2)) =
            (e.constraint (f ⟨_, hk⟩)).val :=
          (hfr _ (by wram_omega)).trans (hS.inp.edge_val j hj _ hfk)
        wram_exec [pruneBody, hC.zero, hC.one, hC.two, hC.candB, heptr, hck, hfa, hha, hcfa, hf]
        all_goals wram_simp (disch := assumption)
        · rename_i hcand
          exact (Function.update_eq_self_iff.mpr (by
            rw [hck]; simp [Bool.toNat_eq_one.mp hcand, Fin.ext hc])).symm
        · rename_i hcand
          simp [Bool.toNat_eq_one.mp hcand, Fin.ext_iff, hc]
        · exact (Function.update_eq_self_iff.mpr (by
            rw [hck]; simp [show S.cand _ = false by simpa using hc])).symm) ..) framed
      with v m ⟨hcand, hfr⟩
    have hpr : prune S e =
        { S with cand := fun a => S.cand a && decide (e.constraint (f a) = h a) } := by
      simp only [prune, hgs, hgd]
    refine ⟨by omega, hpr ▸ ⟨hS.toTableStateAt.frame (by wram_simp [hC]) rfl (candBase g)
        (by wram_omega) fun a _ => ?_, hpr ▸ (step_prune S e).potential_le.trans hS.pot_le,
      fun a ha => by wram_simp; exact hcand a ha, by wram_simp [hS.stack_len], hS.stack_lt,
      hS.stack_mem.frame fun a _ _ => ?_, by wram_simp [hS.comp_len], hS.comp_le, hS.comp_lt,
      hS.comp_mem.frame fun a _ _ => ?_⟩, fun a _ => hfr a (by wram_omega)⟩ <;>
      wram_simp <;> exact hfr a (by wram_omega)
  all_goals
    have hpr : prune S e = S := by
      rcases hgs : S.get e.src with _ | f <;> rcases hgd : S.get e.dst with _ | h <;>
        simp only [prune, hgs, hgd]
      first
        | exact absurd (hS.vis_some _ hs_lt f hgs).1 ‹_›
        | exact absurd (hS.vis_some _ hd_lt h hgd).1 ‹_›
    wram_simp [hpr]
    exact ⟨hS.of_eq (by wram_simp [hC]) (by wram_simp [hS.stack_len]) (by wram_simp [hS.comp_len])
      (by wram_simp), fun _ _ => trivial⟩

end Cslib.Complexity.UniqueGames.Propagation
