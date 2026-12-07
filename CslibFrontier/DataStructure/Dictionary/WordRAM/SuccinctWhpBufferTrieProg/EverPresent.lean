/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSwarProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Rt
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Helpers
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Walk
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Frame
import CslibFrontier.Tactic.Realize

/-!
# Parameter-Free `bufEverPresentGenProg` Subroutine

Certified `O_c(1)` `bufEverPresent` query checking whether `rKey` has ever been inserted into
the epoch character-trie buffer `ep`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.bufEverPresentGenProg`

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.bufEverPresentGenProg_spec`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_bufEverPresentGen`
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Finset
open scoped BigOperators
open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.Dynamic (logLogFactor one_le_logLogFactor)
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

attribute [local simp] clientResult_pure_whp clientState_pure_whp

/-- `BufRt` leaf helper for `bufEverPresent`. -/
private def bufEverLeafRtProg (d : BufRt × ℕ) : Memory.Prog ℕ := do
  let rt := d.1
  let idx ← pure (4 * d.2 + 2)
  let id1 ← readPackedGenProg (((brBase rt, brOffMeta rt), (brGBits rt, brW rt)), idx)
  if id1 = 0 then pure 0 else pure 1

private theorem realizes_bufEverLeafRt :
    Realizes .exact bufEverLeafRtProg
      (WordEncoding.encode (α := BufRt × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => BufRtEnvGen w d.1 ∧ d.2 < brMaxNodes d.1)
      (fun _ _ => 0) := by
  unfold bufEverLeafRtProg
  have hrp := realizes_readPackedGen
  realize
  all_goals
    rcases d with ⟨rt, leaf⟩
    obtain ⟨⟨c, U, V, w₀, n_max, base, ep, henv, hep, rfl⟩, hleaf⟩ := h
    dsimp only [mkBufRt, brMaxNodes] at hleaf
    first
    | exact henv.fits_const (by decide)
    | exact (rt_meta_slot_safe henv hep (by omega)).1
    | exact (rt_meta_slot_safe henv hep (by omega)).2

/-- Parameter-free `bufEverPresent` (`d = (((cp, base), ep), rKey)`), returning `1` or `0`. -/
@[irreducible] def bufEverPresentGenProg : ((WhpCoreParams × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (cp_base_ep, rKey) => do
    let rt ← mkBufRtGenProg cp_base_ep
    let one_v ← pure 1
    let zero_v ← pure 0
    let wres ← bufWalkLoopGenProg ((rt, (one_v, (zero_v, rKey))), brCTab rt)
    let (alive, leafRest) := wres
    if alive = 0 then
      pure 0
    else
      bufEverLeafRtProg (rt, leafRest.1)

theorem bufEverPresentGenProg_spec {c U V w n_max base ep rKey : ℕ}
    {tr : BufTrie} {mapFn : ℕ → Option (ℕ × ℕ)} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base) (hep : ep = 0 ∨ ep = 1)
    (hrep : BufTrieMemRep base c U V w n_max ep tr s.mem)
    (hv : ValidBufTrie (cTabWhp c) (bCharWhp n_max) tr mapFn) :
    let prog := bufEverPresentGenProg (((mkWhpCoreParams c U V w n_max, base), ep), rKey)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog =
      (if bufEverPresent (cTabWhp c) (bCharWhp n_max) tr rKey then 1 else 0) ∧
    memoryCost prog s ≤ 2 * cTabWhp c + 2 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  have hw := henv.2.1
  obtain ⟨hnone, hsome⟩ :=
    bufWalkLoop_root_bind_spec (rKey := rKey) 0 bufEverLeafRtProg henv hep hrep hv
  have hm_seg := (rt_seg_le c U V w n_max base ep hep).meta_le
  obtain ⟨hna_max, -, -, -, -, -, hlf, -⟩ := bufTrieMemRep_iff_rt.mp hrep
  unfold bufEverPresentGenProg bufEverPresent
  simp only [pure_bind]
  rcases hwk : bufWalk (bCharWhp n_max) tr.trieChild rKey (cTabWhp c) 0 0 with _ | leaf
  · obtain ⟨hst, hres, hmc, hvp⟩ := hnone hwk
    exact ⟨hst, hres, hmc.trans_le (Nat.le_add_right _ _), hvp⟩
  -- The walk hands over to the leaf program at the unchanged state.
  obtain ⟨hlf_lt, hst, hres, hmc, hvp⟩ := hsome leaf hwk
  unfold bufEverLeafRtProg at hst hres hmc hvp
  simp only [pure_bind] at hst hres hmc hvp
  exact (CostBoundedStep.of_run hst hres hmc hvp ((CostBoundedStep.readPackedGen hw
    (show 4 * leaf + 2 < 6 * maxTrieNodesWhp c n_max by omega) hm_seg (hlf leaf hlf_lt).1).bind
    (.ite (.pure s 0) (.pure s 1)))).toSpec
    (by by_cases hli : tr.nodeLeafItem leaf = 0 <;> simp [hli])

theorem realizes_bufEverPresentGen :
    Realizes .exact bufEverPresentGenProg
      (WordEncoding.encode (α := ((WhpCoreParams × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      BufReadGenPre
      (fun _ _ => 0) :=
  (realizes_bufWalkLoop_root_bind (dflt := 0) (fun _ _ => Nat.two_pow_pos _)
    realizes_bufEverLeafRt fun henv hep hrep _ hlf =>
      ⟨⟨_, _, _, _, _, _, _, henv, hep, rfl⟩, hlf.trans_le hrep.1⟩).congr fun ⟨_, _⟩ => by
    unfold bufEverPresentGenProg
    simp only [pure_bind]

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
