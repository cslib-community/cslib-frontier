/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpEpochTickProg.Internal.Common
import CslibFrontier.Computability.WordRAM.Realization.WordEncoding.Map
import CslibFrontier.Tactic.Realize

/-!
# Stage 3 of `epochTick`

Implements and verifies `epochTickStage3GenProg`, which scans active slots of `buf oldEp`,
deletes them from the buffer trie, marks their coordinates clean (`locState := 1`), and
transitions `rebStage` to `4`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.EpochTickInternal

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind)
open Cslib.DataStructure.WordRAM
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.Succinct
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

attribute [local simp] clientResult_pure_whp clientState_pure_whp

private theorem bufDelete_allocs (cTab bChar : ℕ) (tr : BufTrie) (rKey : ℕ) :
    (bufDelete cTab bChar tr rKey).nodeAlloc = tr.nodeAlloc ∧
    (bufDelete cTab bChar tr rKey).itemAlloc = tr.itemAlloc := by
  dsimp only [bufDelete]
  cases bufWalk bChar tr.trieChild rKey cTab 0 0 with
  | none => exact ⟨rfl, rfl⟩
  | some _ => dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩

private theorem stage3_oldBuf_info {c U V w n_max base : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {dict : State U}
    (henv : WhpLargeEnv c U V w n_max w base) (hcore : CoreFastInv c U V n_max θ fs dict)
    (hs3 : fs.rebStage = 3) :
    (mkWhpParams c U V w n_max).1 = mkWhpCoreParams c U V w n_max ∧
    (fs.oldEp = 0 ∨ fs.oldEp = 1) ∧
    (fs.buf fs.oldEp).itemAlloc < n_max ∧
    ∃ oldMap, ValidBufTrie (cTabWhp c) (bCharWhp n_max) (fs.buf fs.oldEp) oldMap ∧
      BufMapRel (numBucketsWhp n_max) (2 + fs.oldEp) fs.bktCount fs.locState
        (fs.rKeyAt c U n_max θ) oldMap := by
  have hth := henv.2.2.2.1
  have hbo := hcore.bufOld_valid
  rw [ite_eq_left (by omega : fs.rebStage ≤ 3)] at hbo
  obtain ⟨hia_o, _, oldMap, hv_o, hrel_o⟩ := hbo
  have hrc_lt := two_mul_rIndepWhp_lt_qEpochWhp hth
  have hq_lt := (large_bounds_lt_n_max hth).2.2.2.2.2.2.1
  exact ⟨by simp [mkWhpParams, Nat.not_lt.mpr hth],
    by rcases hcore.curEp_or with h | h <;> simp [FastState.oldEp, h],
    by omega, oldMap, hv_o, hrel_o⟩

private theorem stage3_checkSlot_bounds {c U V n_max b₀ loc₀ : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {dict : State U}
    {oldMap : ℕ → Option (ℕ × ℕ)} (hcore : CoreFastInv c U V n_max θ fs dict)
    (hv_o : ValidBufTrie (cTabWhp c) (bCharWhp n_max) (fs.buf fs.oldEp) oldMap)
    (hrel_o : BufMapRel (numBucketsWhp n_max) (2 + fs.oldEp) fs.bktCount fs.locState
      (fs.rKeyAt c U n_max θ) oldMap)
    (hchk : bufCheckSlot (fs.buf fs.oldEp) fs.stageCursor = some (b₀, loc₀)) :
    b₀ < numBucketsWhp n_max ∧ loc₀ < totalLocalCoordsWhp n_max ∧
    (capFrontWhp n_max ≤ loc₀ →
      fs.backPtr b₀ (loc₀ - capFrontWhp n_max) < poolSizeWhp n_max) := by
  obtain ⟨_, k, _, _, hmk⟩ := hv_o.checkSlot_some hchk
  obtain ⟨hb₀, hloc_b, _, _⟩ := (hrel_o.2 k b₀ loc₀).mp hmk
  exact ⟨hb₀, hloc_b.trans_le (hcore.bktCount_le b₀ hb₀),
    fun hcf => (hcore.backPtr_valid b₀ hb₀ _ (by omega)).1⟩

private theorem realizes_pureConst (k : ℕ) :
    Realizes .exact (fun _ : Unit => (pure k : Memory.Prog ℕ))
      (WordEncoding.encode (α := Unit)) (WordEncoding.encode (α := ℕ))
      (fun w _ _ => Fits w k) (fun _ _ => 0) :=
  Realizes.pure₀ _ _ _ (fun _ _ => k) (P := fun _ => True) (bound := fun _ => k)
    (fun w _ => Fits w k) (fun _ _ => rfl) (fun _ => GlueComputable.const k fun _ _ => le_rfl)
    (fun _ _ _ _ h => h) |>.consequence (fun _ _ _ _ _ h => ⟨trivial, h⟩) (fun _ _ => le_rfl)

private theorem realizes_pureSucc :
    Realizes .exact (fun x : ℕ => (pure (x + 1) : Memory.Prog ℕ))
      (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w x _ => Fits w (x + 1)) (fun _ _ => 0) := by
  realize
  exact h

private theorem realizes_readStageCursor :
    Realizes .exact (fun base : ℕ => readHdrProg (base, hdrStageCursor))
      (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w base _ => Fits w (base + hdrStageCursor)) (fun _ _ => 0) := by
  have hrh := realizes_readHdr
  realize
  all_goals first
    | exact h.of_le (Nat.le_add_left _ _)
    | exact h

private theorem realizes_writeRebStage4 :
    Realizes .exact (fun base : ℕ => do let z4 ← pure 4; writeHdrProg ((base, hdrRebStage), z4))
      (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := Unit))
      (fun w base _ => Fits w 4 ∧ Fits w (base + hdrRebStage)) (fun _ _ => 0) := by
  have hwh := realizes_writeHdr
  realize
  all_goals first
    | exact h.1
    | exact h.2

/-- Stage 3 `some (b, loc)` helper: delete `rKeyAt b loc` from `buf oldEp` and set
`locState b loc := 1` (`d = (((wp, base), oldEp), (b, loc))`). -/
@[irreducible] private def stage3ClearActiveProg :
    ((WhpParams × ℕ) × ℕ) × (ℕ × ℕ) → Memory.Prog Unit
  | (((wp, base), oldEp), (b, loc)) => do
    let rKey ← rKeyAtGenProg (((wp, base), b), loc)
    bufDeleteGenProg (((wp.1, base), oldEp), rKey)
    let z1 ← pure 1
    writeFastLocGenProg ((((wp.1, base), b), loc), z1)

private theorem realizes_stage3ClearActive :
    Realizes .exact stage3ClearActiveProg
      (WordEncoding.encode (α := ((WhpParams × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w (((wp, base), oldEp), (b, loc)) s =>
        ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max) (fs : FastState)
            (oldMap : ℕ → Option (ℕ × ℕ)),
          WhpLargeEnv c U V w₀ n_max w base ∧
          wp = mkWhpParams c U V w₀ n_max ∧
          SeedWhpMemRep base c U w₀ n_max θ s.mem ∧
          FastMemRep base c U V w₀ n_max fs s.mem ∧
          (oldEp = 0 ∨ oldEp = 1) ∧
          ValidBufTrie (cTabWhp c) (bCharWhp n_max) (fs.buf oldEp) oldMap ∧
          (∀ p, fs.quotArr p < 2 ^ quotBitsWhp U n_max) ∧
          b < numBucketsWhp n_max ∧
          loc < totalLocalCoordsWhp n_max ∧
          (capFrontWhp n_max ≤ loc → fs.backPtr b (loc - capFrontWhp n_max) < poolSizeWhp n_max))
      (fun _ _ => 0) := by
  let wP : WordEncoding.Map (Prod.fst : ((WhpParams × ℕ) × ℕ) × (ℕ × ℕ) → _) := .fst
  let wBL : WordEncoding.Map (Prod.snd : ((WhpParams × ℕ) × ℕ) × (ℕ × ℕ) → _) := .snd
  let wD : WordEncoding.Map (Prod.fst : (((WhpParams × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ → _) := .fst
  let wD2 : WordEncoding.Map (Prod.fst : ((((WhpParams × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ → _) := .fst
  let wWB := WordEncoding.Map.fst.comp wP
  let wWB1 := wWB.comp wD
  let wCp1 := WordEncoding.Map.fst.comp (WordEncoding.Map.fst.comp wWB1)
  let wBase1 := WordEncoding.Map.snd.comp wWB1
  let h1 := ((wWB.pair (WordEncoding.Map.fst.comp wBL)).pair
    (WordEncoding.Map.snd.comp wBL)).realizes realizes_rKeyAtGen
  let h2 := (((wCp1.pair wBase1).pair ((WordEncoding.Map.snd.comp wP).comp wD)).pair .snd).realizes
    realizes_bufDeleteGen
  let wU : WordEncoding.Map (fun _ : (((WhpParams × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ => ()) :=
    ⟨Fin.elim0, fun _ i => Fin.elim0 i⟩
  let h3 := (wU.realizes (realizes_pureConst 1)).bind₀
    (((((wCp1.comp wD2).pair (wBase1.comp wD2)).pair
      (((WordEncoding.Map.fst.comp wBL).comp wD).comp wD2)).pair
      (((WordEncoding.Map.snd.comp wBL).comp wD).comp wD2)).pair .snd
      |>.realizes realizes_writeFastLocGen)
  refine ((h1.bind₀ (h2.seq₀ h3)).congr fun ⟨⟨⟨wp, base⟩, oldEp⟩, ⟨b, loc⟩⟩ => by
    unfold stage3ClearActiveProg
    rfl).consequence_valid ?_
  intro w ⟨⟨⟨wp, base⟩, oldEp⟩, ⟨b, loc⟩⟩ s _ _ _ h
  obtain ⟨c, U, V, w₀, n_max, θ, fs, oldMap, henv, rfl, hseed, hrep, hold_or, hv_o,
    hq_all, hb, hloc, hbp⟩ := h
  have hw_eq := henv.2.2.1
  subst hw_eq
  have hth := henv.2.2.2.1
  have hcp_eq : (mkWhpParams c U V w n_max).1 = mkWhpCoreParams c U V w n_max := by
    simp [mkWhpParams, Nat.not_lt.mpr hth]
  obtain ⟨hrk_st, hrk_res, _, _⟩ := rKeyAtGenProg_spec henv hseed hrep hb hloc hbp (s := s)
  refine ⟨⟨c, U, V, w, n_max, θ, fs, henv, rfl, hseed, hrep, fun p _ => hq_all p, hb, hloc, hbp⟩,
    ?_, ?_⟩
  · dsimp only
    rw [hcp_eq, hrk_st]
    exact ⟨c, U, V, w, n_max, fs.buf oldEp, oldMap, henv, rfl, hold_or, hrep.buf_rep hold_or, hv_o⟩
  · dsimp only
    rw [hcp_eq]
    exact ⟨henv.fits_const (by decide), ⟨c, U, V, w, n_max, henv, rfl⟩,
      by rw [wp_large_M hth]; exact hb, by rw [wp_large_totalLoc hth]; exact hloc⟩

private theorem stage3ClearActiveProg_fastStep {c U V w n_max base oldEp b loc : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {oldMap : ℕ → Option (ℕ × ℕ)} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hold_or : oldEp = 0 ∨ oldEp = 1)
    (hv_o : ValidBufTrie (cTabWhp c) (bCharWhp n_max) (fs.buf oldEp) oldMap)
    (hb : b < numBucketsWhp n_max)
    (hloc : loc < totalLocalCoordsWhp n_max)
    (hbp : capFrontWhp n_max ≤ loc → fs.backPtr b (loc - capFrontWhp n_max) < poolSizeWhp n_max)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem) :
    let prog := stage3ClearActiveProg (((mkWhpParams c U V w n_max, base), oldEp), (b, loc))
    let s' := (Memory.spec 0).clientState s prog
    let rKey := fs.rKeyAt c U n_max θ b loc
    let tr' := bufDelete (cTabWhp c) (bCharWhp n_max) (fs.buf oldEp) rKey
    memoryCost prog s ≤ 2 * cTabWhp c + hashEvalCostWhp c + 17 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    FastStateStep base c U V w n_max θ
      { fs with
        buf := Function.update fs.buf oldEp tr'
        locState := Function.update fs.locState b
          (Function.update (fs.locState b) loc 1) } s s' := by
  have hth := henv.2.2.2.1
  have hwp1 : (mkWhpParams c U V w n_max).1 = mkWhpCoreParams c U V w n_max := by
    simp [mkWhpParams, Nat.not_lt.mpr hth]
  set cp := mkWhpCoreParams c U V w n_max
  obtain ⟨hrk_st, hrk_res, hrk_mc, hrk_vp⟩ :=
    rKeyAtGenProg_spec henv hseed hrep hb hloc hbp (s := s)
  set rKey := fs.rKeyAt c U n_max θ b loc
  obtain ⟨hbd_mc, hbd_vp, hbd_step⟩ :=
    bufDeleteGenProg_fastStep henv hold_or hseed hrep hv_o (rKey := rKey) (s := s)
  set s1 := (Memory.spec 0).clientState s (bufDeleteGenProg (((cp, base), oldEp), rKey))
  set tr' := bufDelete (cTabWhp c) (bCharWhp n_max) (fs.buf oldEp) rKey
  set fs1 : FastState := { fs with buf := Function.update fs.buf oldEp tr' }
  obtain ⟨hwl_mc, hwl_vp, hwl_step⟩ :=
    writeFastLocGenProg_fastStep (fs := fs1) henv hb hloc (by decide : 1 < 4)
      hbd_step.2.1 hbd_step.2.2.1 (s := s1)
  dsimp only
  unfold stage3ClearActiveProg; dsimp only
  rw [show (mkWhpParams c U V w n_max).1 = cp from hwp1]
  simp only [pure_bind]
  have hs'_eq : (Memory.spec 0).clientState s
      (rKeyAtGenProg (((mkWhpParams c U V w n_max, base), b), loc) >>= fun rk =>
        bufDeleteGenProg (((cp, base), oldEp), rk) >>= fun _ =>
        writeFastLocGenProg ((((cp, base), b), loc), 1)) =
      (Memory.spec 0).clientState s1 (writeFastLocGenProg ((((cp, base), b), loc), 1)) := by
    rw [clientState_bind, hrk_st, hrk_res, clientState_bind]
  rw [hs'_eq]
  refine ⟨?_, ?_, hbd_step.trans hwl_step⟩
  · simp only [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]
    rw [hrk_st, hrk_res]
    dsimp only [s1, cp, rKey] at hrk_mc hbd_mc hwl_mc ⊢; omega
  · refine validProg_bind hrk_vp ?_; rw [hrk_st, hrk_res]
    exact validProg_bind hbd_vp hwl_vp

/-- Advance Stage 3 cursor and transition to Stage 4 if `ia ≤ nextCur`
(`d = ((base, ia), nextCur)`). -/
@[irreducible] private def stage3AdvanceProg : (ℕ × ℕ) × ℕ → Memory.Prog Unit
  | ((base, ia), nextCur) => do
    let z4 ← pure 4
    writeHdrProg ((base, hdrStageCursor), nextCur)
    if ia ≤ nextCur then
      writeHdrProg ((base, hdrRebStage), z4)
    else
      pure ()

private theorem realizes_stage3Advance :
    Realizes .exact stage3AdvanceProg
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w ((base, _), _) _ => 3 ≤ w ∧ Fits w (base + 32))
      (fun _ _ => 0) := by
  unfold stage3AdvanceProg
  have hwh := realizes_writeHdr
  realize
  all_goals (
    rcases d with ⟨⟨base, ia⟩, nextCur⟩
    obtain ⟨h3w, hfit32⟩ := h
    have h8 : 8 ≤ 2 ^ w := (by decide : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right two_pos h3w)
    first
    | (change 4 < 2 ^ w; omega)
    | exact hfit32.of_le (by dsimp [hdrStageCursor, hdrRebStage]; omega)
  )

private theorem stage3AdvanceProg_fastStep {c U V w n_max base ia nextCur : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hcur_fit : Fits w nextCur)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem) :
    let prog := stage3AdvanceProg ((base, ia), nextCur)
    let s' := (Memory.spec 0).clientState s prog
    let fs1 : FastState := { fs with stageCursor := nextCur }
    let fsOut : FastState := if ia ≤ nextCur then { fs1 with rebStage := 4 } else fs1
    memoryCost prog s ≤ 2 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    FastStateStep base c U V w n_max θ fsOut s s' := by
  have h1 := writeHdrStep (fs := fs) henv (by dsimp [hdrStageCursor]; decide) hcur_fit
    (fun h6 => by dsimp [hdrStageCursor] at h6; omega) hseed hrep
    (hdrOff := hdrStageCursor) (val := nextCur)
  dsimp only
  unfold stage3AdvanceProg; simp only [pure_bind]
  by_cases hdone : ia ≤ nextCur
  · rw [ite_eq_left hdone, ite_eq_left hdone]
    have h2 := thenWriteHdr (hdrOff := hdrRebStage) (val := 4) henv
      (by dsimp [hdrRebStage]; decide) (henv.fits_const (by decide))
      (fun h6 => by dsimp [hdrRebStage] at h6; omega) h1
    exact ⟨h2.1, h2.2.1, h2.2.2⟩
  · rw [ite_eq_right hdone, ite_eq_right hdone]
    refine ⟨?_, ?_, ?_⟩
    · simp only [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, memoryCost_pure]
      have := h1.1; omega
    · exact validProg_bind h1.2.1 (validProg_pure _)
    · rw [clientState_bind, clientState_pure_whp]; exact h1.2.2

/-- Execute Stage 3 of `epochTick` (`d = (wp, base)`). -/
@[irreducible] def epochTickStage3GenProg :
    WhpParams × ℕ → Memory.Prog Unit
  | (wp, base) => do
    let oldEp ← readOldEpProg base
    let allocs ← readBufAllocsProg (base, oldEp)
    let sc ← readHdrProg (base, hdrStageCursor)
    if sc < allocs.2 then
      let cs ← bufCheckSlotGenProg (((wp.1, base), oldEp), sc)
      let z1 ← pure 1
      let nextCur ← pure (sc + 1)
      if cs.1 = z1 then
        stage3ClearActiveProg (((wp, base), oldEp), cs.2)
        stage3AdvanceProg ((base, allocs.2), nextCur)
      else
        stage3AdvanceProg ((base, allocs.2), nextCur)
    else
      let z4 ← pure 4
      writeHdrProg ((base, hdrRebStage), z4)

private abbrev Stage3SlotEnv := ((((WhpParams × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ)

private def stage3SlotBranchProg : Stage3SlotEnv → Memory.Prog Unit
  | ((((wp, base), oldEp), allocs), sc) => do
    let cs ← bufCheckSlotGenProg (((wp.1, base), oldEp), sc)
    let z1 ← pure 1
    let nextCur ← pure (sc + 1)
    if cs.1 = z1 then
      stage3ClearActiveProg (((wp, base), oldEp), cs.2)
      stage3AdvanceProg ((base, allocs.2), nextCur)
    else
      stage3AdvanceProg ((base, allocs.2), nextCur)

private theorem realizes_stage3SlotBranch :
    Realizes .exact stage3SlotBranchProg
      (WordEncoding.encode (α := Stage3SlotEnv)) (WordEncoding.encode (α := Unit))
      (fun w d s =>
        ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max) (fs : FastState) (dict : State U),
          WhpLargeEnv c U V w₀ n_max w d.1.1.1.2 ∧
          d.1.1.1.1 = mkWhpParams c U V w₀ n_max ∧
          SeedWhpMemRep d.1.1.1.2 c U w₀ n_max θ s.mem ∧
          FastMemRep d.1.1.1.2 c U V w₀ n_max fs s.mem ∧
          CoreFastInv c U V n_max θ fs dict ∧ fs.rebStage = 3 ∧ d.1.1.2 = fs.oldEp ∧
          d.1.2 = ((fs.buf fs.oldEp).nodeAlloc, (fs.buf fs.oldEp).itemAlloc) ∧
          d.2 = fs.stageCursor ∧ d.2 < d.1.2.2)
      (fun _ _ => 0) := by
  let wA0 : WordEncoding.Map (Prod.fst : Stage3SlotEnv → _) := .fst
  let wO0 := WordEncoding.Map.fst.comp wA0
  let wWB0 := WordEncoding.Map.fst.comp wO0
  let wCp0 := WordEncoding.Map.fst.comp (WordEncoding.Map.fst.comp wWB0)
  let wBase0 := WordEncoding.Map.snd.comp wWB0
  let hCs := (((wCp0.pair wBase0).pair (WordEncoding.Map.snd.comp wO0)).pair .snd).realizes
    realizes_bufCheckSlotGen
  let S1 := Stage3SlotEnv × (ℕ × (ℕ × ℕ))
  let hZ1 := (⟨Fin.elim0, fun _ i => Fin.elim0 i⟩ : WordEncoding.Map (fun _ : S1 => ())).realizes
    (realizes_pureConst 1)
  let hNext := ((WordEncoding.Map.snd : WordEncoding.Map (Prod.snd : Stage3SlotEnv → ℕ)).comp
    (WordEncoding.Map.fst.comp
      (WordEncoding.Map.fst : WordEncoding.Map (Prod.fst : S1 × ℕ → S1)))).realizes
    realizes_pureSucc
  let wS2 : WordEncoding.Map (Prod.fst : (S1 × ℕ) × ℕ → S1 × ℕ) := .fst
  let wS1 := WordEncoding.Map.fst.comp wS2
  let wS0 := WordEncoding.Map.fst.comp wS1
  let wCs := WordEncoding.Map.snd.comp wS1
  let wCs1 := WordEncoding.Map.fst.comp wCs
  let wZ1' := WordEncoding.Map.snd.comp wS2
  let hAdv := (((wBase0.comp wS0).pair
    (WordEncoding.Map.snd.comp ((WordEncoding.Map.snd.comp wA0).comp wS0))).pair .snd).realizes
    realizes_stage3Advance
  let hBr := Realizes.branch₀ (Cond.eq (wCs1.ix 0) (wZ1'.ix 0))
    ((((wO0.comp wS0).pair (WordEncoding.Map.snd.comp wCs)).realizes
      realizes_stage3ClearActive).seq₀ hAdv) hAdv
  have hcond : ∀ (d : Stage3SlotEnv) x y z,
      Realization.test (Cond.eq (wCs1.ix 0) (wZ1'.ix 0))
        (WordEncoding.encode (α := (S1 × ℕ) × ℕ) (((d, x), y), z)) ↔ x.1 = y := fun _ _ _ _ => by
    simp only [Realization.test, Cond.Holds, ← wCs1.hw, ← wZ1'.hw]
    rfl
  refine ((hCs.bind₀ (hZ1.bind₀ (hNext.bind₀ hBr))).congr fun ⟨⟨⟨⟨wp, base⟩, oldEp⟩, allocs⟩, sc⟩ =>
    by
      simp only [stage3SlotBranchProg, PFunctor.FreeM.bind_eq_bind]
      refine congrArg (Bind.bind _) (funext fun x => congrArg (Bind.bind _) (funext fun y =>
        congrArg (Bind.bind _) (funext fun z => if_congr (hcond _ x y z) rfl rfl))))
    |>.consequence_valid fun w ⟨⟨⟨⟨wp, base⟩, oldEp⟩, allocs⟩, sc⟩ s _ _ _ h => ?_
  dsimp only at h ⊢
  obtain ⟨c, U, V, w₀, n_max, θ, fs, dict, henv, rfl, hseed, hrep, hcore, hs3,
    rfl, rfl, rfl, hlt⟩ := h
  obtain rfl := henv.2.2.1
  obtain ⟨hcp_eq, hold_or, hia_lt, oldMap, hv_o, hrel_o⟩ := stage3_oldBuf_info henv hcore hs3
  have h32_sp := headerWords_le_largeSpaceWhp c U V w n_max
  obtain ⟨hcs_st, hcs_res, _, _⟩ := bufCheckSlotGenProg_spec henv hold_or (hrep.buf_rep hold_or)
    hv_o (id := fs.stageCursor) (s := s)
  refine ⟨hcp_eq.symm ▸ ⟨c, U, V, w, n_max, fs.buf fs.oldEp, oldMap, henv, rfl, hold_or,
      hrep.buf_rep hold_or, hv_o⟩,
    henv.fits_const (by decide), henv.fits_of_le_n_max (by omega), ?_⟩
  simp only [hcond, clientResult_pure_whp, hcp_eq, hcs_st, hcs_res]
  split_ifs with hhit
  · cases hchk : bufCheckSlot (fs.buf fs.oldEp) fs.stageCursor with
    | none => exact absurd (hchk ▸ hhit) (by decide)
    | some p =>
      obtain ⟨hb₀, hloc₀, hbp₀⟩ := stage3_checkSlot_bounds hcore hv_o hrel_o hchk
      exact ⟨⟨c, U, V, w, n_max, θ, fs, oldMap, henv, rfl, hseed, hrep, hold_or, hv_o,
        fun idx => (hcore.qv_global idx).1, hb₀, hloc₀, hbp₀⟩,
        henv.three_le_w, henv.fits_largeSpace.of_le (by omega)⟩
  · exact ⟨henv.three_le_w, henv.fits_largeSpace.of_le (by omega)⟩

/-- `Realizes .exact` certificate for `epochTickStage3GenProg`. -/
theorem realizes_epochTickStage3Gen :
    Realizes .exact epochTickStage3GenProg
      (WordEncoding.encode (α := WhpParams × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w (wp, base) s =>
        ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max) (fs : FastState) (dict : State U),
          WhpLargeEnv c U V w₀ n_max w base ∧
          wp = mkWhpParams c U V w₀ n_max ∧
          SeedWhpMemRep base c U w₀ n_max θ s.mem ∧
          FastMemRep base c U V w₀ n_max fs s.mem ∧
          CoreFastInv c U V n_max θ fs dict ∧
          fs.rebStage = 3)
      (fun _ _ => 0) := by
  let D0 := WhpParams × ℕ
  let wBase0 : WordEncoding.Map (Prod.snd : D0 → ℕ) := .snd
  let h1 := wBase0.realizes realizes_readOldEp
  let D1 := D0 × ℕ
  let wBase1 := wBase0.comp (WordEncoding.Map.fst : WordEncoding.Map (Prod.fst : D1 → D0))
  let h2 := (wBase1.pair .snd).realizes realizes_readBufAllocs
  let D2 := D1 × (ℕ × ℕ)
  let wBase2 := wBase1.comp (WordEncoding.Map.fst : WordEncoding.Map (Prod.fst : D2 → D1))
  let h3 := wBase2.realizes realizes_readStageCursor
  let D3 := Stage3SlotEnv
  let wD2_3 : WordEncoding.Map (Prod.fst : D3 → D2) := .fst
  let wSc3 : WordEncoding.Map (Prod.snd : D3 → ℕ) := .snd
  let wIa3 := WordEncoding.Map.snd.comp (WordEncoding.Map.snd.comp wD2_3)
  let hBr := Realizes.branch₀ (Cond.lt (wSc3.ix 0) (wIa3.ix 0))
    realizes_stage3SlotBranch ((wBase2.comp wD2_3).realizes realizes_writeRebStage4)
  have hcond : ∀ d : D3,
      Realization.test (Cond.lt (wSc3.ix 0) (wIa3.ix 0)) (WordEncoding.encode (α := D3) d) ↔
        d.2 < d.1.2.2 := fun _ => by
    simp only [Realization.test, Cond.Holds, ← wSc3.hw, ← wIa3.hw]
    rfl
  refine ((h1.bind₀ (h2.bind₀ (h3.bind₀ hBr))).congr fun ⟨wp, base⟩ => ?_).consequence_valid ?_
  · simp only [epochTickStage3GenProg, PFunctor.FreeM.bind_eq_bind]
    refine congrArg (Bind.bind _) (funext fun oldEp => congrArg (Bind.bind _) (funext fun allocs =>
      congrArg (Bind.bind _) (funext fun sc =>
        if_congr (hcond ((((wp, base), oldEp), allocs), sc)) rfl rfl)))
  · intro w ⟨wp, base⟩ s _ _ _ h
    obtain ⟨c, U, V, w₀, n_max, θ, fs, dict, henv, rfl, hseed, hrep, hcore, hs3⟩ := h
    have hw_eq := henv.2.2.1; subst hw_eq
    have hold_or : fs.oldEp = 0 ∨ fs.oldEp = 1 := by
      rcases hcore.curEp_or with h01 | h01 <;> simp [FastState.oldEp, h01]
    have hr := stageCursorReads_spec henv hcore.curEp_or hold_or hrep (s := s)
    dsimp only
    refine ⟨⟨henv.two_le_w, henv.fits_hdr_addr (by dsimp [hdrCurEp]; omega)⟩,
      ⟨henv.2.1, henv.fits_largeSpace.of_le (by
        have := headerWords_le_largeSpaceWhp c U V w n_max; omega)⟩,
      henv.fits_hdr_addr (by dsimp [hdrStageCursor]; omega), ?_⟩
    rw [hr.ro_st, hr.ro_res, hr.ra_st, hr.ra_res, hr.sc_st, hr.sc_res]
    split_ifs with hlt
    · simp only [Realization.test, Cond.Holds, ← wSc3.hw, ← wIa3.hw] at hlt
      exact ⟨c, U, V, w, n_max, θ, fs, dict, henv, rfl, hseed, hrep, hcore, hs3,
        rfl, rfl, rfl, hlt⟩
    · exact ⟨henv.fits_const (by decide), henv.fits_hdr_addr (by dsimp [hdrRebStage]; omega)⟩

/-- `FastStateStep` specification for `epochTickStage3GenProg`. -/
theorem epochTickStage3GenProg_fastStep {c U V w n_max base : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {dict : State U} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hcore : CoreFastInv c U V n_max θ fs dict)
    (hs3 : fs.rebStage = 3)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem) :
    let prog := epochTickStage3GenProg (mkWhpParams c U V w n_max, base)
    let s' := (Memory.spec 0).clientState s prog
    memoryCost prog s ≤ 2 * cTabWhp c + hashEvalCostWhp c + 40 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    FastStateStep base c U V w n_max θ (epochTickStage3 c U n_max θ fs) s s' := by
  obtain ⟨hwp1, hold_or, hia_lt, oldMap, hv_o, hrel_o⟩ := stage3_oldBuf_info henv hcore hs3
  dsimp only
  unfold epochTickStage3GenProg
  dsimp only
  rw [hwp1]
  simp only [pure_bind]
  set oldTr := fs.buf fs.oldEp
  refine stageSlotCheckDispatch_fastStep henv hcore.curEp_or hv_o hrep ?_ ?_ ?_
  · intro ⟨b₀, loc₀⟩ hlt hchk
    obtain ⟨hb₀, hloc₀, hbp₀⟩ := stage3_checkSlot_bounds hcore hv_o hrel_o hchk
    obtain ⟨hca_mc, hca_vp, hca_step⟩ :=
      stage3ClearActiveProg_fastStep henv hold_or hv_o hb₀ hloc₀ hbp₀ hseed hrep (s := s)
    set rKey := fs.rKeyAt c U n_max θ b₀ loc₀
    set tr' := bufDelete (cTabWhp c) (bCharWhp n_max) oldTr rKey
    set fs_ca : FastState :=
      { fs with
        buf := Function.update fs.buf fs.oldEp tr'
        locState := Function.update fs.locState b₀ (Function.update (fs.locState b₀) loc₀ 1) }
    have hia_upd :
        (Function.update fs.buf fs.oldEp tr' fs.oldEp).itemAlloc = oldTr.itemAlloc := by
      rw [Function.update_self]
      exact (bufDelete_allocs (cTabWhp c) (bCharWhp n_max) oldTr rKey).2
    obtain ⟨had_mc, had_vp, had_step⟩ := stage3AdvanceProg_fastStep (fs := fs_ca) henv
      (henv.fits_of_le_n_max (by exact Nat.succ_le_of_lt (hlt.trans hia_lt))) hca_step.2.1
      hca_step.2.2.1 (ia := oldTr.itemAlloc) (nextCur := fs.stageCursor + 1)
      (s := (Memory.spec 0).clientState s
        (stage3ClearActiveProg (((mkWhpParams c U V w n_max, base), fs.oldEp), (b₀, loc₀))))
    rw [epochTickStage3, ite_eq_left hlt, hchk]; dsimp only; rw [hia_upd]
    exact ⟨_, _, fs_ca, by simp [oldTr], hca_vp, hca_step, had_vp,
      had_step, by omega⟩
  · intro hlt hchk
    obtain ⟨had_mc, had_vp, had_step⟩ := stage3AdvanceProg_fastStep (fs := fs) henv
      (henv.fits_of_le_n_max (Nat.succ_le_of_lt (hlt.trans hia_lt)))
      hseed hrep (ia := oldTr.itemAlloc)
      (nextCur := fs.stageCursor + 1) (s := s)
    rw [epochTickStage3, ite_eq_left hlt, hchk]
    simpa [zero_ne_one] using ⟨by dsimp only [oldTr] at had_mc; omega, had_vp, had_step⟩
  · intro hge
    obtain ⟨hw_mc, hw_vp, hw_step⟩ := writeHdrStep (fs := fs) henv
      (by dsimp [hdrRebStage]; decide) (henv.fits_const (by decide))
      (fun h6 => by dsimp [hdrRebStage] at h6; omega) hseed hrep
      (hdrOff := hdrRebStage) (val := 4) (s := s)
    rw [epochTickStage3, ite_eq_right hge]
    exact ⟨by omega, hw_vp, hw_step⟩

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.EpochTickInternal

end
