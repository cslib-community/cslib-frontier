/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.Approximation.UniqueGames.PropagationTime.Layout
import CslibFrontier.Tactic.UpdateSimp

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
  have hC := hT.consts
  have hcb := tabRow_hi_le_candBase (g := g) hs
  have htop := fits_top hw le_rfl
  let P (k : ℕ) (z : Data 34) : Prop :=
    (∀ a < k, z.mem (tabBase g + s * L + a) = a) ∧
    (∀ a < k, z.mem (candBase g + a) = 1) ∧
    ∀ addr, ¬ (tabBase g + s * L ≤ addr ∧ addr < tabBase g + s * L + k) →
      ¬ (candBase g ≤ addr ∧ addr < candBase g + k) → z.mem addr = x.mem addr
  refine WP.exists_execWithin ?_
  wram_exec * [startCode, startPre]
  refine WP.loop_count (N := L) (T := 5) P (by decide) (by wram_simp [hC.regL])
    (by wram_simp [Nat.zero_le])
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ => rfl⟩
    (fun k hk regs m hidx ⟨hzTab, hzCand, hzFr⟩ => ?_)
    (fun regs m _ ⟨htab2, hcand2, hfr2⟩ => ?_)
  · wram_simp at hidx hzTab hzCand hzFr
    wram_exec * [startBody, hidx]
    refine ⟨by wram_simp, ?_, ?_, ?_⟩
    · intro a ha
      simp only [Data.set_mem, Data.write_mem, Data.havoc_mem]
      by_cases hak : a = k
      · subst hak
        update_simp
      · update_simp
        exact hzTab a (by omega)
    · intro a ha
      simp only [Data.set_mem, Data.write_mem, Data.havoc_mem]
      by_cases hak : a = k
      · subst hak
        update_simp
      · update_simp
        exact hzCand a (by omega)
    · intro addr h1 h2
      simp only [Data.set_mem, Data.write_mem, Data.havoc_mem]
      update_simp
      exact hzFr addr (by omega) (by omega)
  · wram_simp at htab2 hcand2 hfr2
    wram_exec * [startPost]
    refine ⟨?_, by wram_simp⟩
    refine ⟨hT.set_slot hs (by wram_simp [hC]) rfl nofun (fun _ h => by
        cases h
        refine ⟨?_, fun a ha => ?_⟩
        · simp only [Data.set_mem, Data.write_mem, Data.havoc_mem]
          update_simp
        · simp only [Data.set_mem, Data.write_mem, Data.havoc_mem]
          update_simp
          exact htab2 a ha)
        (fun a ha hrow hvis => by
          simp only [Data.set_mem, Data.write_mem, Data.havoc_mem]
          update_simp
          exact hfr2 a hrow (by omega)),
      hT.len_table ▸ potential_start (hT.len_table ▸ hs),
      fun a ha => by
        simp only [Data.set_mem, Data.write_mem, Data.havoc_mem]
        update_simp
        exact hcand2 a ha,
      by wram_simp [start, List.length_singleton], fun u hu => (List.mem_singleton.mp hu) ▸ hs,
      by simp only [start, List.reverse_singleton, holdsList_cons_iff, holdsList_nil, and_true,
           Data.set_mem, Data.write_mem, Data.havoc_mem]
         update_simp,
      by wram_simp [start, List.length_nil], Nat.zero_le _,
      fun _ h => by simp only [start, List.not_mem_nil] at h, holdsList_nil _ _⟩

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
  have htop := fits_top hw le_rfl
  apply WP.exists_execWithin
  wram_exec * [pruneCode, edgeVisLoad, extendPrep]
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
        wram_exec * [pruneBody, hck, hfa, hha, hcfa]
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
        (by wram_omega) fun a _ => ?_, hpr ▸ (potential_prune S e).le.trans hS.pot_le,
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
