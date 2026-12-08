/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Basic
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.Computability.WordRAM.Realization.WordEncoding.Equiv
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArray
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.BitstreamSample
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
public import CslibFrontier.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise.Horner
public import CslibFrontier.DataStructure.Memory.TripleFrame
public import CslibFrontier.Probability.KWiseIndependent.Trinomial
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.Loop
import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg
import CslibFrontier.Tactic.Realize

/-!
# Bitstream-Backed Trinomial Evaluator on the Word RAM

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024], Section 5.1,
`arXiv:2310.20536v1`). Connects the arbitrary-offset bitstream view (`Bitstream`), the bit-packed
Four-Russians `clmul` table (`ClmulTabProg`), and the shared parameterized trinomial-field Horner
engine (`RuntimeReducedKWise.Horner`) to `trinomialPolyHash`:

1. **Bitstream trinomial seed extraction (`trinomialBitsEquiv`, `extractTrinomialSeed`)**:
   identifies a `k_deg * (2 * 3 ^ t_step)`-bit bitstream slice with
   `Fin k_deg → Fin (2 ^ (2 * 3 ^ t_step))`, proving exact agreement with `extractBits` and
   word-range framing.
2. **Word-RAM trinomial evaluator (`evalTrinomialGenProg`)**: instantiates the shared Horner step
   engine (`hornerStepProg`, `hornerLoopProg_framedTriple`, `realizes_hornerLoopProg`) with
   `BitPackedArray` scratch/table accessors and `Bitstream.readBitsAtGenProg` seed-limb reads,
   producing `Memory.FramedTriple` (`evalTrinomialGenProg_framedTriple`) and parameter-free
   `Realizes .exact` (`realizes_evalTrinomialGen`) certificates.

## Main definitions

* `TrinomialEvalParams`, `encTrinomialEvalParams`, `TrinomialParamsValid`, `triScratchSet`,
  `triStreamSet`, `triClmulSet`: minimal 10-word runtime parameter bundle, structured validity
  invariant, and scratch/stream/table footprints.
* `trinomialBitsEquiv`, `extractTrinomialSeed`: bitstream-to-polynomial-seed bijection and
  limb-packed extractor.
* `evalTrinomialGenProg`, `EvalTrinomialPre`, `trinomialEvalCost`: parameter-free evaluator, entry
  domain, and `O(kDeg * halfLimbs ^ 2)` operation bound.

## Main results

* `triScratch_disjoint_stream`, `triScratch_disjoint_clmul`,
  `TrinomialParamsValid.clmulTabRep_of_modifies`: footprint disjointness and disjoint-write `clmul`
  table invariance.
* `extractTrinomialSeed_eq_trinomialBitsEquiv`, `extractTrinomialSeed_congr`,
  `extractTrinomialSeed_of_modifies`: seed extraction laws.
* `evalTrinomialGenProg_framedTriple`, `realizes_evalTrinomialGen`: exact trinomial evaluation and
  parameter-free `Realizes .exact` certification.

## References

* [LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialEvalProg

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.WordRAM.FourRussians
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.BitstreamSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise
open Cslib.Probability

/-! ## Section 1: Parameter record and validity for `evalTrinomialGenProg` -/

/-- Minimal 10-word runtime parameters for bitstream-backed `trinomialPolyHash` evaluation.
Drops redundant `maskC` (`= 2 ^ cEff - 1`), computed on demand via `(1 <<< cEff) - 1` since
`0 < cEff ≤ bTri` and `2 * bTri < w` ensure `cEff < w`. -/
structure TrinomialEvalParams where
  /-- Machine word width `w`. -/
  w : ℕ
  /-- Base word address of the bitstream. -/
  streamBase : ℕ
  /-- Starting bit offset of the `kDeg * (2 * 3 ^ t_step)`-bit seed in `streamBase`. -/
  seedBitOff : ℕ
  /-- Base word address of the bit-packed Four-Russians `clmul` table. -/
  clmulBase : ℕ
  /-- Four-Russians chunk bit-width `bTri` (`2 * bTri < w`). -/
  bTri : ℕ
  /-- Base word address of the `6 * halfLimbs`-limb scratch array (`cEff`-bit packed). -/
  scratchBase : ℕ
  /-- Effective limb width `cEff ≤ bTri`. -/
  cEff : ℕ
  /-- Half-field limb count `L₀` (`2 * L₀ * cEff = 2 * 3 ^ t_step`). -/
  halfLimbs : ℕ
  /-- Polynomial degree bound `kDeg`. -/
  kDeg : ℕ
  /-- Output bit-width `sOut < w`. -/
  sOut : ℕ
  deriving DecidableEq

/-- Faithful 10-word register encoding of `TrinomialEvalParams`. -/
word_enc_structure encTrinomialEvalParams : TrinomialEvalParams where
  w : wordWords, streamBase : wordWords, seedBitOff : wordWords,
  clmulBase : wordWords, bTri : wordWords, scratchBase : wordWords,
  cEff : wordWords, halfLimbs : wordWords, kDeg : wordWords, sOut : wordWords

instance : WordEncoding TrinomialEvalParams := ⟨10, encTrinomialEvalParams⟩

/-- Well-formed parameter bundle for `TrinomialEvalParams` against state `s`. -/
structure TrinomialParamsValid (w totalBits t_step : ℕ)
    (tp : TrinomialEvalParams) (s : Memory.State) : Prop where
  w_eq : tp.w = w
  w_pos : 0 < w
  cEff_pos : 0 < tp.cEff
  cEff_le_bTri : tp.cEff ≤ tp.bTri
  two_bTri_lt_w : 2 * tp.bTri < w
  halfLimbs_pos : 0 < tp.halfLimbs
  halfLimbs_mul_cEff : tp.halfLimbs * tp.cEff = 3 ^ t_step
  fits_six_halfLimbs : Fits w (6 * tp.halfLimbs)
  fits_kDeg : Fits w tp.kDeg
  sOut_lt_w : tp.sOut < w
  seed_end_le : tp.seedBitOff + tp.kDeg * (2 * 3 ^ t_step) ≤ totalBits
  fits_totalBits : Fits w totalBits
  stream_le_frontier : tp.streamBase + packedWords totalBits 1 w ≤ s.frontier
  fits_stream_end : Fits w (tp.streamBase + packedWords totalBits 1 w)
  clmul_le_frontier : tp.clmulBase + packedWords (2 ^ (2 * tp.bTri)) (2 * tp.bTri) w ≤ s.frontier
  fits_clmul_end : Fits w (tp.clmulBase + packedWords (2 ^ (2 * tp.bTri)) (2 * tp.bTri) w)
  scratch_le_frontier : tp.scratchBase + packedWords (6 * tp.halfLimbs) tp.cEff w ≤ s.frontier
  fits_scratch_end : Fits w (tp.scratchBase + packedWords (6 * tp.halfLimbs) tp.cEff w)
  stream_disjoint_scratch :
    tp.streamBase + packedWords totalBits 1 w ≤ tp.scratchBase ∨
    tp.scratchBase + packedWords (6 * tp.halfLimbs) tp.cEff w ≤ tp.streamBase
  clmul_disjoint_scratch :
    tp.clmulBase + packedWords (2 ^ (2 * tp.bTri)) (2 * tp.bTri) w ≤ tp.scratchBase ∨
    tp.scratchBase + packedWords (6 * tp.halfLimbs) tp.cEff w ≤ tp.clmulBase

/-- Word range of the trinomial evaluator scratch array. -/
abbrev triScratchSet (w : ℕ) (tp : TrinomialEvalParams) : Set ℕ :=
  Set.Ico tp.scratchBase (tp.scratchBase + packedWords (6 * tp.halfLimbs) tp.cEff w)

/-- Seed-stream word range read by `evalTrinomialGenProg` and `idCompressorGenProg`. -/
abbrev triStreamSet (w totalBits : ℕ) (tp : TrinomialEvalParams) : Set ℕ :=
  Set.Ico tp.streamBase (tp.streamBase + packedWords totalBits 1 w)

/-- Four-Russians `clmul` table word range read by `evalTrinomialGenProg` and
`idCompressorGenProg`. -/
abbrev triClmulSet (w : ℕ) (tp : TrinomialEvalParams) : Set ℕ :=
  Set.Ico tp.clmulBase (tp.clmulBase + packedWords (2 ^ (2 * tp.bTri)) (2 * tp.bTri) w)

/-- Trinomial evaluator scratch writes are disjoint from the seed-stream slice. -/
theorem triScratch_disjoint_stream {w totalBits t_step : ℕ} {tp : TrinomialEvalParams}
    {s : Memory.State} (h : TrinomialParamsValid w totalBits t_step tp s) :
    Disjoint (triScratchSet w tp) (triStreamSet w totalBits tp) :=
  Set.Ico_disjoint_Ico.mpr (by
    have := h.stream_disjoint_scratch
    omega)

/-- Trinomial evaluator scratch writes are disjoint from the Four-Russians `clmul` table slice. -/
theorem triScratch_disjoint_clmul {w totalBits t_step : ℕ} {tp : TrinomialEvalParams}
    {s : Memory.State} (h : TrinomialParamsValid w totalBits t_step tp s) :
    Disjoint (triScratchSet w tp) (triClmulSet w tp) :=
  Set.Ico_disjoint_Ico.mpr (by
    have := h.clmul_disjoint_scratch
    omega)

namespace TrinomialParamsValid

theorem cEff_lt_w {w totalBits t_step : ℕ} {tp : TrinomialEvalParams} {s : Memory.State}
    (h : TrinomialParamsValid w totalBits t_step tp s) : tp.cEff < w := by
  have := h.cEff_pos; have := h.cEff_le_bTri; have := h.two_bTri_lt_w; omega

theorem two_mul_halfLimbs_mul_cEff {w totalBits t_step : ℕ} {tp : TrinomialEvalParams}
    {s : Memory.State} (h : TrinomialParamsValid w totalBits t_step tp s) :
    2 * tp.halfLimbs * tp.cEff = 2 * 3 ^ t_step := by
  rw [Nat.mul_assoc, h.halfLimbs_mul_cEff]

theorem with_frontier {w totalBits t_step : ℕ} {tp : TrinomialEvalParams} {s s' : Memory.State}
    (h : TrinomialParamsValid w totalBits t_step tp s) (hfr : s.frontier ≤ s'.frontier) :
    TrinomialParamsValid w totalBits t_step tp s' :=
  { h with
    stream_le_frontier := h.stream_le_frontier.trans hfr
    clmul_le_frontier := h.clmul_le_frontier.trans hfr
    scratch_le_frontier := h.scratch_le_frontier.trans hfr }

/-- Preserve `ClmulTabRep` across `Memory.Modifies S` when `S` is disjoint from `triClmulSet`. -/
theorem clmulTabRep_of_modifies {w totalBits t_step : ℕ} {tp : TrinomialEvalParams}
    {s s' : Memory.State} {S : Set ℕ} (h : TrinomialParamsValid w totalBits t_step tp s)
    (htab : ClmulTabRep tp.clmulBase tp.bTri w s.mem)
    (hmod : Memory.Modifies S s s') (hdisj : Disjoint S (triClmulSet w tp)) :
    ClmulTabRep tp.clmulBase tp.bTri w s'.mem :=
  htab.congr h.w_pos fun a hlo hhi =>
    Block.mem_eq_of_modifies_disjoint
      (b := ⟨tp.clmulBase, packedWords (2 ^ (2 * tp.bTri)) (2 * tp.bTri) w⟩)
      h.clmul_le_frontier hmod hdisj a ⟨hlo, hhi⟩

end TrinomialParamsValid

/-! ## Section 2: Bitstream trinomial seed extraction -/

/-- Bijection `(Fin (k_deg * (2 * 3 ^ t_step)) → Fin 2) ≃ (Fin k_deg → Fin (2 ^ (2 * 3 ^ t_step)))`
matching `extractTrinomialSeed` on `extractBits`. -/
@[expose] def trinomialBitsEquiv (k_deg t_step : ℕ) :
    (Fin (k_deg * (2 * 3 ^ t_step)) → Fin 2) ≃ (Fin k_deg → Fin (2 ^ (2 * 3 ^ t_step))) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl (Fin 2))).trans
    ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => finFunctionFinEquiv))

/-- Extract `k_deg` degree-`< 2 * 3 ^ t_step` field elements as `2 * L₀` packed `c_eff`-bit limbs
from `[seedBitOff, seedBitOff + k_deg * (2 * 3 ^ t_step))`. -/
@[expose] def extractTrinomialSeed (streamBase seedBitOff c_eff L₀ k_deg t_step w : ℕ)
    (hdeg : 2 * L₀ * c_eff = 2 * 3 ^ t_step) (mem : ℕ → ℕ) :
    Fin k_deg → Fin (2 ^ (2 * 3 ^ t_step)) :=
  fun j =>
    let raw := packLimbs c_eff (2 * L₀) fun m =>
      readBitsAt streamBase (seedBitOff + (j.val * (2 * L₀) + m) * c_eff) c_eff w mem
    ⟨raw, hdeg ▸ packLimbs_lt c_eff (2 * L₀) _⟩

private theorem finFunctionFinEquiv_cast {A B : ℕ} (h : A = B) (f : Fin A → Fin 2) :
    (finFunctionFinEquiv f).val = (finFunctionFinEquiv (f ∘ finCongr h.symm)).val := by
  subst h; rfl

/-- Exact agreement between `extractTrinomialSeed` and `trinomialBitsEquiv ∘ extractBits`. -/
theorem extractTrinomialSeed_eq_trinomialBitsEquiv
    {streamBase seedBitOff c_eff L₀ k_deg t_step w : ℕ}
    (hc : c_eff ≤ w) (hdeg : 2 * L₀ * c_eff = 2 * 3 ^ t_step) (mem : ℕ → ℕ) :
    extractTrinomialSeed streamBase seedBitOff c_eff L₀ k_deg t_step w hdeg mem =
      trinomialBitsEquiv k_deg t_step
        (extractBits streamBase seedBitOff (k_deg * (2 * 3 ^ t_step)) w mem) := by
  funext j
  apply Fin.ext
  simp only [extractTrinomialSeed, trinomialBitsEquiv, Equiv.trans_apply,
    Equiv.piCongrRight_apply, Equiv.curry_apply]
  have h1 : (fun m => readBitsAt streamBase (seedBitOff + (j.val * (2 * L₀) + m) * c_eff)
      c_eff w mem) = (fun m => readBitsAt streamBase
      ((seedBitOff + j.val * (2 * 3 ^ t_step)) + m * c_eff) c_eff w mem) := by
    funext m; congr 1
    have hmul : (j.val * (2 * L₀) + m) * c_eff = j.val * (2 * L₀ * c_eff) + m * c_eff := by ring
    rw [hmul, hdeg, Nat.add_assoc]
  rw [h1, packLimbs_extractBits_eq hc, finFunctionFinEquiv_cast hdeg]
  refine congrArg (fun f => (finFunctionFinEquiv f).val) (funext fun _ => Fin.ext ?_)
  dsimp only [Function.comp_apply, Function.curry, Equiv.arrowCongr, Equiv.coe_fn_mk,
    Equiv.refl_apply, Equiv.symm_symm, extractBits]
  congr 1; simp only [finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val]; ring

/-- Word-range congruence for `extractTrinomialSeed` on `[streamBase, +packedWords totalBits 1 w)`.
-/
theorem extractTrinomialSeed_congr {streamBase seedBitOff c_eff L₀ k_deg t_step w totalBits : ℕ}
    {hdeg : 2 * L₀ * c_eff = 2 * 3 ^ t_step} {mem mem' : ℕ → ℕ}
    (hw : 0 < w) (hbound : seedBitOff + k_deg * (2 * 3 ^ t_step) ≤ totalBits)
    (heq : ∀ a, streamBase ≤ a → a < streamBase + packedWords totalBits 1 w → mem' a = mem a) :
    extractTrinomialSeed streamBase seedBitOff c_eff L₀ k_deg t_step w hdeg mem' =
      extractTrinomialSeed streamBase seedBitOff c_eff L₀ k_deg t_step w hdeg mem := by
  funext j; apply Fin.ext; dsimp only [extractTrinomialSeed]
  refine packLimbs_congr fun m hm => ?_
  rcases Nat.eq_zero_or_pos c_eff with rfl | hc_pos
  · simp [readBitsAt, readBitSlice]
  · have h1 : (j.val * (2 * L₀) + m + 1) * c_eff ≤ k_deg * (2 * 3 ^ t_step) := by
      calc (j.val * (2 * L₀) + m + 1) * c_eff
          ≤ (j.val * (2 * L₀) + 2 * L₀) * c_eff := Nat.mul_le_mul_right c_eff (by omega)
        _ = (j.val + 1) * (2 * L₀ * c_eff) := by ring
        _ ≤ k_deg * (2 * L₀ * c_eff) := Nat.mul_le_mul_right _ j.isLt
        _ = k_deg * (2 * 3 ^ t_step) := by rw [hdeg]
    rw [Nat.succ_mul] at h1
    exact readBitsAt_congr hw (by omega) heq

/-- Preserve `extractTrinomialSeed` across `Memory.Modifies S` when `S` is disjoint from
`triStreamSet`. -/
theorem extractTrinomialSeed_of_modifies {w totalBits t_step : ℕ} {tp : TrinomialEvalParams}
    {s s' : Memory.State} {S : Set ℕ} (h : TrinomialParamsValid w totalBits t_step tp s)
    (hdeg : 2 * tp.halfLimbs * tp.cEff = 2 * 3 ^ t_step)
    (hmod : Memory.Modifies S s s') (hdisj : Disjoint S (triStreamSet w totalBits tp)) :
    extractTrinomialSeed tp.streamBase tp.seedBitOff tp.cEff tp.halfLimbs tp.kDeg t_step w hdeg
        s'.mem =
      extractTrinomialSeed tp.streamBase tp.seedBitOff tp.cEff tp.halfLimbs tp.kDeg t_step w hdeg
        s.mem :=
  extractTrinomialSeed_congr h.w_pos h.seed_end_le fun a hlo hhi =>
    Block.mem_eq_of_modifies_disjoint (b := ⟨tp.streamBase, packedWords totalBits 1 w⟩)
      h.stream_le_frontier hmod hdisj a ⟨hlo, hhi⟩

/-! ## Section 3: Scratch clearing, shared Horner instantiation, and `evalTrinomialGenProg` -/

private def clearScratchLimbStepProg : (TrinomialEvalParams × ℕ) × ℕ → Memory.Prog ℕ
  | ((tp, off), pos) => do
    writePackedGenProg ((((tp.scratchBase, 0), (tp.cEff, tp.w)), off + pos), 0)
    pure (pos + 1)

private def ClearScratchLimbPre (w : ℕ) : (TrinomialEvalParams × ℕ) × ℕ → Memory.State → Prop
  | ((tp, off), pos), s =>
    tp.w = w ∧ 0 < w ∧ tp.cEff ≤ w ∧ off + pos < 6 * tp.halfLimbs ∧
    Fits w (6 * tp.halfLimbs) ∧
    tp.scratchBase + packedWords (6 * tp.halfLimbs) tp.cEff w ≤ s.frontier ∧
    Fits w (tp.scratchBase + packedWords (6 * tp.halfLimbs) tp.cEff w)

private theorem realizes_clearScratchLimbStep :
    Realizes .exact clearScratchLimbStepProg
      (WordEncoding.encode (α := (TrinomialEvalParams × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ)) ClearScratchLimbPre (fun _ _ => 0) := by
  realize [realizes_writePackedGen]
  all_goals (
    rcases d with ⟨⟨tp, off⟩, pos⟩
    obtain ⟨hw_eq, hw_pos, hc_le, hlt, hfit6, hfr, hfit_sc⟩ := h
    subst hw_eq
    have hfit_sc0 : Fits tp.w (tp.scratchBase + 0 + packedWords (6 * tp.halfLimbs) tp.cEff tp.w) :=
      by simpa only [Nat.add_zero] using hfit_sc)
  all_goals first
    | exact ⟨6 * tp.halfLimbs, rfl, hw_pos, hc_le, hlt, hfit_sc0⟩
    | exact hfit6.of_le (by omega)
    | exact hfit6.of_le hlt.le

private def clearScratchLoopProg : ((TrinomialEvalParams × ℕ) × ℕ) × ℕ → Memory.Prog ℕ :=
  fun ((env, st₀), fuel) => iterate clearScratchLimbStepProg env fuel st₀

private theorem realizes_clearScratchLoop :
    Realizes .exact clearScratchLoopProg
      (WordEncoding.encode (α := ((TrinomialEvalParams × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w ((env, st₀), fuel) s =>
        iterationSafe clearScratchLimbStepProg ClearScratchLimbPre w env fuel st₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ (WordEncoding.encode (α := TrinomialEvalParams × ℕ))
    (WordEncoding.encode (α := ℕ)) realizes_clearScratchLimbStep fun ⟨⟨_, _⟩, _⟩ _ => by
      dsimp only [clearScratchLimbStepProg]
      rw [memoryCost_bind', memoryCost_writePackedGen]
      omega

private theorem triScratchPackedPre_simp {w sc c L idx : ℕ} (hw : 0 < w) (hc : c ≤ w)
    (hidx : idx < 6 * L) (hfit : Fits w (sc + packedWords (6 * L) c w)) :
    ∃ N, w = w ∧ 0 < w ∧ c ≤ w ∧ idx < N ∧ Fits w (sc + packedWords N c w) :=
  ⟨6 * L, rfl, hw, hc, hidx, hfit⟩

private theorem clearScratchRange_core {w off cnt : ℕ} {tp : TrinomialEvalParams}
    {s₀ : Memory.State} (safe : ℕ → (TrinomialEvalParams × ℕ) × ℕ → Memory.State → Prop)
    (hw_eq : tp.w = w) (hw_pos : 0 < w) (hc_le : tp.cEff ≤ w) (hwf₀ : Memory.WellFormed w s₀)
    (hcnt : off + cnt ≤ 6 * tp.halfLimbs) (hfit6 : Fits w (6 * tp.halfLimbs))
    (hfr : tp.scratchBase + packedWords (6 * tp.halfLimbs) tp.cEff w ≤ s₀.frontier)
    (hfit_sc : Fits w (tp.scratchBase + packedWords (6 * tp.halfLimbs) tp.cEff w))
    (hsafe : ∀ k < cnt, ∀ t, ClearScratchLimbPre w ((tp, off), k) t → safe w ((tp, off), k) t) :
    iterationSafe clearScratchLimbStepProg safe w (tp, off) cnt 0 s₀ ∧
    Memory.FramedTriple w s₀ (clearScratchLoopProg (((tp, off), 0), cnt)) (4 * cnt)
      (triScratchSet w tp) fun r t =>
        r = cnt ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
        (∀ j < cnt, readPacked tp.scratchBase tp.cEff w t.mem (off + j) = 0) ∧
        ∀ j, j < off → readPacked tp.scratchBase tp.cEff w t.mem j =
          readPacked tp.scratchBase tp.cEff w s₀.mem j := by
  unfold clearScratchLoopProg; dsimp only
  refine Memory.FramedTriple.iterate
    (fun k st t => st = k ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      (∀ j < k, readPacked tp.scratchBase tp.cEff w t.mem (off + j) = 0) ∧
      ∀ j, j < off → readPacked tp.scratchBase tp.cEff w t.mem j =
        readPacked tp.scratchBase tp.cEff w s₀.mem j)
    ⟨rfl, rfl, hwf₀, fun _ hj => by omega, fun _ _ => rfl⟩
    (fun k hk st t ⟨hst, hfr_t, hwf_t, hz_t, hkeep_t⟩ _ => ?_)
    (fun _ _ h _ => h)
  subst st
  refine ⟨hsafe k hk t ⟨hw_eq, hw_pos, hc_le, by omega, hfit6, hfr_t ▸ hfr, hfit_sc⟩, ?_⟩
  have hW := framedTriple_writePackedGen (N := 6 * tp.halfLimbs) (base := tp.scratchBase)
    (offset := 0) (k := tp.cEff) (idx := off + k) (val := 0) (S := triScratchSet w tp)
    hw_pos hc_le (by omega) hwf_t (by simpa only [Nat.add_zero, hfr_t] using hfr)
    (by simpa only [Nat.add_zero] using Set.Subset.rfl)
  unfold clearScratchLimbStepProg; dsimp only; rw [hw_eq]
  refine (hW.call (c₂ := 0) subset_rfl fun _ _ hr₁ _ => ?_).mono (by omega) fun _ _ h => h
  rw [hr₁.2]
  refine Memory.FramedTriple.pure ⟨rfl, hfr_t,
    ⟨hwf_t.frontier_fits, writePacked_lt_two_pow hc_le hwf_t.mem_fits (off + k) 0⟩,
    fun j hj => ?_, fun j hj => ?_⟩
  · simp only [Nat.add_zero]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj' | rfl
    · rw [readPacked_writePacked_of_ne hw_pos _ (by omega), hz_t j hj']
    · rw [readPacked_writePacked_self _ _ _ _ _ (Nat.two_pow_pos _)]
  · simp only [Nat.add_zero]; rw [readPacked_writePacked_of_ne hw_pos _ (by omega), hkeep_t j hj]

private abbrev triHornerEnv (tp : TrinomialEvalParams) (maskC zVal : ℕ) : HornerEnv :=
  ⟨tp.cEff, maskC, tp.bTri, tp.halfLimbs, tp.kDeg, zVal,
   tp.w, tp.streamBase, tp.seedBitOff, tp.clmulBase, tp.scratchBase, 0, 0⟩

private abbrev triTpOfHorner (env : HornerEnv) : TrinomialEvalParams :=
  ⟨env.aux0, env.aux1, env.aux2, env.aux3, env.bShift, env.aux4, env.c, env.L0, env.k, 0⟩

private def triReadAcc (x : HornerEnv × ℕ) : Memory.Prog ℕ :=
  readPackedGenProg (((x.1.aux4, 0), (x.1.c, x.1.aux0)), x.2)

private def triWriteAcc (x : (HornerEnv × ℕ) × ℕ) : Memory.Prog Unit :=
  writePackedGenProg ((((x.1.1.aux4, 0), (x.1.1.c, x.1.1.aux0)), x.1.2), x.2)

private def triReadProd (x : HornerEnv × ℕ) : Memory.Prog ℕ :=
  readPackedGenProg (((x.1.aux4, 0), (x.1.c, x.1.aux0)), 2 * x.1.L0 + x.2)

private def triWriteProd (x : (HornerEnv × ℕ) × ℕ) : Memory.Prog Unit :=
  writePackedGenProg ((((x.1.1.aux4, 0), (x.1.1.c, x.1.1.aux0)), 2 * x.1.1.L0 + x.1.2), x.2)

private def triReadClmul (x : HornerEnv × ℕ) : Memory.Prog ℕ :=
  StorageBackend.bitPacked.lookupProg (clmulLayout x.1.aux3 x.1.bShift x.1.aux0, x.2)

private def triReadSeedLimb (x : (HornerEnv × ℕ) × ℕ) : Memory.Prog ℕ :=
  readBitsAtGenProg
    ⟨x.1.1.aux1, x.1.1.aux2 + (x.1.2 * (2 * x.1.1.L0) + x.2) * x.1.1.c, x.1.1.c, x.1.1.aux0⟩

private def triZeroProd (env : HornerEnv) : Memory.Prog Unit := do
  let _ ← readPackedGenProg (((env.aux4, 0), (env.c, env.aux0)), 0)
  let _ ← clearScratchLoopProg (((triTpOfHorner env, 2 * env.L0), 0), 4 * env.L0)
  pure ()

private def triHornerOps : HornerOps where
  readAcc := triReadAcc
  writeAcc := triWriteAcc
  readProd := triReadProd
  writeProd := triWriteProd
  readClmul := triReadClmul
  readSeedLimb := triReadSeedLimb
  zeroProd := triZeroProd
  readAcc_cost := fun _ _ => by
    unfold triReadAcc
    rw [memoryCost_readPackedGen]
    omega
  readClmul_cost := fun _ _ => by
    unfold triReadClmul
    rw [StorageBackend.bitPacked_lookupProg, memoryCost_readPackedGen]
    omega
  readSeedLimb_cost := fun _ _ => by
    unfold triReadSeedLimb
    rw [memoryCost_readBitsAtGenProg]
    omega
  zeroProd_cost := fun _ _ => by
    unfold triZeroProd
    rw [memoryCost_bind', memoryCost_readPackedGen]
    omega

private def triSra (w : ℕ) : HornerEnv × ℕ → Memory.State → Prop
  | (env, m), s =>
    env.aux0 = w ∧ 0 < w ∧ env.c ≤ w ∧ m < 6 * env.L0 ∧ Fits w (6 * env.L0) ∧
    env.aux4 + packedWords (6 * env.L0) env.c w ≤ s.frontier ∧
    Fits w (env.aux4 + packedWords (6 * env.L0) env.c w)

private def triSwa (w : ℕ) : (HornerEnv × ℕ) × ℕ → Memory.State → Prop
  | ((env, m), v), s =>
    env.aux0 = w ∧ 0 < w ∧ env.c ≤ w ∧ m < 6 * env.L0 ∧ Fits w (6 * env.L0) ∧ Fits w v ∧
    env.aux4 + packedWords (6 * env.L0) env.c w ≤ s.frontier ∧
    Fits w (env.aux4 + packedWords (6 * env.L0) env.c w)

private def triSrp (w : ℕ) : HornerEnv × ℕ → Memory.State → Prop
  | (env, d), s =>
    env.aux0 = w ∧ 0 < w ∧ env.c ≤ w ∧ 2 * env.L0 + d < 6 * env.L0 ∧ Fits w (6 * env.L0) ∧
    env.aux4 + packedWords (6 * env.L0) env.c w ≤ s.frontier ∧
    Fits w (env.aux4 + packedWords (6 * env.L0) env.c w)

private def triSwp (w : ℕ) : (HornerEnv × ℕ) × ℕ → Memory.State → Prop
  | ((env, d), v), s =>
    env.aux0 = w ∧ 0 < w ∧ env.c ≤ w ∧ 2 * env.L0 + d < 6 * env.L0 ∧ Fits w (6 * env.L0) ∧
    Fits w v ∧ env.aux4 + packedWords (6 * env.L0) env.c w ≤ s.frontier ∧
    Fits w (env.aux4 + packedWords (6 * env.L0) env.c w)

private def triSrc (w : ℕ) : HornerEnv × ℕ → Memory.State → Prop
  | (env, idx), s =>
    env.aux0 = w ∧ 0 < w ∧ 2 * env.bShift ≤ w ∧ idx < 2 ^ (2 * env.bShift) ∧
    Fits w (2 * env.bShift) ∧ Fits w (2 ^ (2 * env.bShift)) ∧
    env.aux3 + packedWords (2 ^ (2 * env.bShift)) (2 * env.bShift) w ≤ s.frontier ∧
    Fits w (env.aux3 + packedWords (2 ^ (2 * env.bShift)) (2 * env.bShift) w)

private def triSrs (w : ℕ) : (HornerEnv × ℕ) × ℕ → Memory.State → Prop
  | ((env, coeffIdx), m), s => ∃ totalBits,
    env.aux0 = w ∧ 0 < w ∧ 0 < env.c ∧ env.c ≤ w ∧ Fits w (2 * env.L0) ∧
    Fits w totalBits ∧ Fits w (env.aux1 + packedWords totalBits 1 w) ∧
    env.aux2 + (coeffIdx * (2 * env.L0) + m) * env.c < totalBits ∧
    env.aux1 + packedWords totalBits 1 w ≤ s.frontier

private def triSz (w : ℕ) : HornerEnv → Memory.State → Prop
  | env, s =>
    env.aux0 = w ∧ 0 < w ∧ env.c ≤ w ∧ 0 < 6 * env.L0 ∧ Fits w (6 * env.L0) ∧
    env.aux4 + packedWords (6 * env.L0) env.c w ≤ s.frontier ∧
    Fits w (env.aux4 + packedWords (6 * env.L0) env.c w)

private theorem realizes_triReadAcc :
    Realizes .exact triReadAcc (WordEncoding.encode (α := HornerEnv × ℕ))
      (WordEncoding.encode (α := ℕ)) triSra (fun _ _ => 0) := by
  realize [realizes_readPackedGen]
  rcases d with ⟨env, m⟩
  obtain ⟨hw, hw_pos, hc_le, hm, _, _, hfit⟩ := h; subst hw
  exact ⟨6 * env.L0, rfl, hw_pos, hc_le, hm, by simpa only [Nat.add_zero] using hfit⟩

private theorem realizes_triWriteAcc :
    Realizes .exact triWriteAcc (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit)) triSwa (fun _ _ => 0) := by
  realize [realizes_writePackedGen]
  rcases d with ⟨⟨env, m⟩, v⟩
  obtain ⟨hw, hw_pos, hc_le, hm, _, _, _, hfit⟩ := h; subst hw
  exact ⟨6 * env.L0, rfl, hw_pos, hc_le, hm, by simpa only [Nat.add_zero] using hfit⟩

private theorem realizes_triReadProd :
    Realizes .exact triReadProd (WordEncoding.encode (α := HornerEnv × ℕ))
      (WordEncoding.encode (α := ℕ)) triSrp (fun _ _ => 0) := by
  realize [realizes_readPackedGen]
  all_goals (
    rcases d with ⟨env, dd⟩
    obtain ⟨hw, hw_pos, hc_le, hd, hfit6, hfr, hfit⟩ := h; subst hw)
  all_goals first
    | exact ⟨6 * env.L0, rfl, hw_pos, hc_le, hd, by simpa only [Nat.add_zero] using hfit⟩
    | wram_omega [hfit6]

private theorem realizes_triWriteProd :
    Realizes .exact triWriteProd (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit)) triSwp (fun _ _ => 0) := by
  realize [realizes_writePackedGen]
  all_goals (rcases d with ⟨⟨env, dd⟩, v⟩
             obtain ⟨hw, hw_pos, hc_le, hd, hfit6, _, hfr, hfit⟩ := h; subst hw)
  all_goals first
    | exact ⟨6 * env.L0, rfl, hw_pos, hc_le, hd, by simpa only [Nat.add_zero] using hfit⟩
    | wram_omega [hfit6]

private theorem realizes_triReadClmul :
    Realizes .exact triReadClmul (WordEncoding.encode (α := HornerEnv × ℕ))
      (WordEncoding.encode (α := ℕ)) triSrc (fun _ _ => 0) := by
  refine RealizesBounded.toRealizes ?_
  have hsh : ∀ x : HornerEnv × ℕ, triReadClmul x =
      (do
        let twoB ← pure (2 * x.1.bShift)
        let numEntries ← pure (1 <<< twoB)
        StorageBackend.bitPacked.lookupProg
          (⟨x.1.aux3, numEntries, twoB, x.1.aux0⟩, x.2)) := by
    intro x
    simp only [triReadClmul, clmulLayout, pure_bind, Nat.shiftLeft_eq, one_mul]
  rw [funext hsh]
  realize [StorageBackend.bitPacked.realizes_lookup]
  all_goals (
    rcases d with ⟨env, idx⟩
    obtain ⟨hw, hw_pos, h2b, hidx, hfit2b, hfit_num, hfr, _⟩ := h
    subst hw
    dsimp only [Fits] at hfit2b hfit_num ⊢
    try simp only [Nat.shiftLeft_eq, one_mul, StorageBackend.bitPacked_ok])
  all_goals first
    | exact hfit2b
    | exact hfit_num
    | exact hidx
    | exact ⟨hw_pos, h2b, hfr⟩

private theorem realizes_triReadSeedLimb :
    Realizes .exact triReadSeedLimb (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ)) triSrs (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen]
  all_goals (rcases d with ⟨⟨env, cIdx⟩, m⟩
             obtain ⟨totalBits, hw, hw_pos, hc_pos, hc_le, hfit2, hfit_tb, hfit_st, hlt, hfr⟩ := h
             subst hw)
  all_goals first
    | exact hfit2
    | exact ⟨totalBits, rfl, hw_pos, hc_le, hlt, hfr⟩
    | wram_omega [hfit_tb, Nat.le_mul_of_pos_right (cIdx * (2 * env.L0) + m) hc_pos]

private theorem realizes_triZeroProd :
    Realizes .exact triZeroProd (WordEncoding.encode (α := HornerEnv))
      (WordEncoding.encode (α := Unit)) triSz (fun _ _ => 0) := by
  realize [realizes_readPackedGen, realizes_clearScratchLoop]
  all_goals (obtain ⟨hw, hw_pos, hc_le, hpos, hfit6, hfr, hfit⟩ := h; subst hw)
  all_goals first
    | exact ⟨6 * d.L0, rfl, hw_pos, hc_le, hpos, by simpa only [Nat.add_zero] using hfit⟩
    | (unfold readPackedGenProg
       rw [clientState_readPackedProg]
       exact (clearScratchRange_core (w := d.aux0) (off := 2 * d.L0)
         (cnt := 4 * d.L0) (tp := triTpOfHorner d) (s₀ := s) ClearScratchLimbPre rfl hw_pos hc_le
         hmem (by dsimp only; omega) hfit6 hfr hfit fun _ _ _ hp => hp).1)
    | wram_omega [hfit6]

private def triHornerInv (w totalBits t_step : ℕ) (tp : TrinomialEvalParams)
    (s₀ t : Memory.State) : Prop :=
  TrinomialParamsValid w totalBits t_step tp t ∧ Memory.WellFormed w t ∧
  t.frontier = s₀.frontier ∧ ClmulTabRep tp.clmulBase tp.bTri w t.mem ∧
  Memory.Modifies (triScratchSet w tp) s₀ t

private theorem triHornerInv_step {w totalBits t_step : ℕ} {tp : TrinomialEvalParams}
    {s₀ t t' : Memory.State} (ht : triHornerInv w totalBits t_step tp s₀ t)
    (hfr' : t'.frontier = t.frontier) (hwf' : Memory.WellFormed w t')
    (hmod' : Memory.Modifies (triScratchSet w tp) t t') :
    triHornerInv w totalBits t_step tp s₀ t' :=
  ⟨ht.1.with_frontier hfr'.symm.le, hwf', hfr'.trans ht.2.2.1,
    ht.1.clmulTabRep_of_modifies ht.2.2.2.1 hmod' (triScratch_disjoint_clmul ht.1),
    ht.2.2.2.2.trans hmod'⟩

private theorem triWriteScratch_ft {w totalBits t_step idx val : ℕ} {tp : TrinomialEvalParams}
    {s₀ t : Memory.State} (ht : triHornerInv w totalBits t_step tp s₀ t)
    (hidx : idx < 6 * tp.halfLimbs) (hv : val < 2 ^ tp.cEff) :
    Memory.FramedTriple w t (writePackedGenProg ((((tp.scratchBase, 0), tp.cEff, w), idx), val))
      4 (triScratchSet w tp) fun _ t' =>
      triHornerInv w totalBits t_step tp s₀ t' ∧ t'.frontier = t.frontier ∧
      ∀ k, readPacked tp.scratchBase tp.cEff w t'.mem k =
        if k = idx then val else readPacked tp.scratchBase tp.cEff w t.mem k := by
  have hW := framedTriple_writePackedGen (N := 6 * tp.halfLimbs) (base := tp.scratchBase)
    (offset := 0) (k := tp.cEff) (idx := idx) (val := val) (S := triScratchSet w tp)
    ht.1.w_pos ht.1.cEff_lt_w.le hidx ht.2.1
    (by simpa only [Nat.add_zero] using ht.1.scratch_le_frontier)
    (by simpa only [Nat.add_zero] using Set.Subset.rfl)
  rw [← bind_pure (writePackedGenProg ((((tp.scratchBase, 0), tp.cEff, w), idx), val))]
  refine hW.call (c₂ := 0) subset_rfl fun _ t' ⟨_, ht'⟩ hmod' => ?_
  simp only [Nat.add_zero] at ht'
  have hwf' : Memory.WellFormed w t' := by
    rw [ht']
    exact ⟨ht.2.1.frontier_fits, writePacked_lt_two_pow ht.1.cEff_lt_w.le ht.2.1.mem_fits idx val⟩
  have hfr' : t'.frontier = t.frontier := by rw [ht']
  refine Memory.FramedTriple.pure ⟨triHornerInv_step ht hfr' hwf' hmod', hfr', fun k => ?_⟩
  rw [ht']
  rcases eq_or_ne k idx with rfl | hne
  · simp only [↓reduceIte, readPacked_writePacked_self _ _ _ _ _ hv]
  · simp only [hne, ↓reduceIte, readPacked_writePacked_of_ne ht.1.w_pos t.mem hne val]

private theorem triWriteAcc_ft {w totalBits t_step zVal m val : ℕ} {tp : TrinomialEvalParams}
    {s₀ t : Memory.State} (ht : triHornerInv w totalBits t_step tp s₀ t)
    (hm : m < 2 * tp.halfLimbs) (hv : val < 2 ^ tp.cEff) :
    Memory.FramedTriple w t
      (triHornerOps.writeAcc ((triHornerEnv tp (2 ^ tp.cEff - 1) zVal, m), val)) 4
      (triScratchSet w tp) fun _ t' =>
        triHornerInv w totalBits t_step tp s₀ t' ∧ t'.frontier = t.frontier ∧
        (∀ d < 4 * tp.halfLimbs, readPacked tp.scratchBase tp.cEff w t'.mem
          (2 * tp.halfLimbs + d) = readPacked tp.scratchBase tp.cEff w t.mem
          (2 * tp.halfLimbs + d)) ∧
        ∀ i < 2 * tp.halfLimbs, readPacked tp.scratchBase tp.cEff w t'.mem i =
          if i = m then val else readPacked tp.scratchBase tp.cEff w t.mem i := by
  unfold triHornerOps triWriteAcc
  dsimp only [triHornerEnv]
  rw [ht.1.w_eq]
  refine (triWriteScratch_ft ht (by omega) hv).mono le_rfl fun _ t' ⟨ht', hfr', hk⟩ =>
    ⟨ht', hfr', fun d hd => ?_, fun i _ => hk i⟩
  simpa only [show 2 * tp.halfLimbs + d ≠ m by omega, ↓reduceIte] using hk (2 * tp.halfLimbs + d)

private theorem triWriteProd_ft {w totalBits t_step zVal d val : ℕ} {tp : TrinomialEvalParams}
    {s₀ t : Memory.State} (ht : triHornerInv w totalBits t_step tp s₀ t)
    (hd : d < 4 * tp.halfLimbs) (hv : val < 2 ^ tp.cEff) :
    Memory.FramedTriple w t
      (triHornerOps.writeProd ((triHornerEnv tp (2 ^ tp.cEff - 1) zVal, d), val)) 4
      (triScratchSet w tp) fun _ t' =>
        triHornerInv w totalBits t_step tp s₀ t' ∧ t'.frontier = t.frontier ∧
        (∀ i < 2 * tp.halfLimbs, readPacked tp.scratchBase tp.cEff w t'.mem i =
          readPacked tp.scratchBase tp.cEff w t.mem i) ∧
        ∀ j < 4 * tp.halfLimbs, readPacked tp.scratchBase tp.cEff w t'.mem
          (2 * tp.halfLimbs + j) = if j = d then val else
            readPacked tp.scratchBase tp.cEff w t.mem (2 * tp.halfLimbs + j) := by
  unfold triHornerOps triWriteProd
  dsimp only [triHornerEnv]
  rw [ht.1.w_eq]
  refine (triWriteScratch_ft ht (by omega) hv).mono le_rfl fun _ t' ⟨ht', hfr', hk⟩ =>
    ⟨ht', hfr', fun i hi => ?_, fun j _ => ?_⟩
  · simpa only [show i ≠ 2 * tp.halfLimbs + d by omega, ↓reduceIte] using hk i
  · simpa only [Nat.add_left_cancel_iff] using hk (2 * tp.halfLimbs + j)

private theorem triZeroProd_ft {w totalBits t_step zVal : ℕ} {tp : TrinomialEvalParams}
    {s₀ t : Memory.State} (ht : triHornerInv w totalBits t_step tp s₀ t) :
    Memory.FramedTriple w t (triHornerOps.zeroProd (triHornerEnv tp (2 ^ tp.cEff - 1) zVal))
      (2 + 4 * (4 * tp.halfLimbs)) (triScratchSet w tp) fun _ t' =>
      triHornerInv w totalBits t_step tp s₀ t' ∧ t'.frontier = t.frontier ∧
      (∀ i < 2 * tp.halfLimbs, readPacked tp.scratchBase tp.cEff w t'.mem i =
        readPacked tp.scratchBase tp.cEff w t.mem i) ∧
      ∀ d < 4 * tp.halfLimbs,
        readPacked tp.scratchBase tp.cEff w t'.mem (2 * tp.halfLimbs + d) = 0 := by
  have hR0 := framedTriple_readPackedGen (N := 6 * tp.halfLimbs) (base := tp.scratchBase)
    (offset := 0) (k := tp.cEff) (idx := 0) ht.1.w_pos
    (by
      have := ht.1.halfLimbs_pos
      omega)
    (by simpa only [Nat.add_zero] using ht.1.scratch_le_frontier)
  unfold triHornerOps triZeroProd
  dsimp only [triHornerEnv, triTpOfHorner]
  rw [ht.1.w_eq]
  refine hR0.call_eq (c₂ := 4 * (4 * tp.halfLimbs)) (Set.empty_subset _) ?_
  have hClr' := (clearScratchRange_core (tp := { tp with w := w, sOut := 0 })
    (off := 2 * tp.halfLimbs) (cnt := 4 * tp.halfLimbs) (fun _ _ _ => True) rfl ht.1.w_pos
    ht.1.cEff_lt_w.le ht.2.1 (by
      dsimp only
      omega)
    ht.1.fits_six_halfLimbs ht.1.scratch_le_frontier ht.1.fits_scratch_end
    fun _ _ _ _ => trivial).2
  change Memory.FramedTriple w t (do
    let _ ← clearScratchLoopProg
      ((({ tp with w := w, sOut := 0 }, 2 * tp.halfLimbs), 0), 4 * tp.halfLimbs)
    pure ()) (4 * (4 * tp.halfLimbs)) (triScratchSet w tp) _
  dsimp only [clearScratchLoopProg] at hClr' ⊢
  refine hClr'.call (c₂ := 0) subset_rfl fun _ t' ⟨_, hfr', hwf', hz', hkeep'⟩ hmod' => ?_
  exact Memory.FramedTriple.pure ⟨triHornerInv_step ht hfr' hwf' hmod', hfr', hkeep', hz'⟩

private theorem triSeedBitPos_lt {w totalBits t_step coeffIdx m : ℕ} {tp : TrinomialEvalParams}
    {s : Memory.State} (hvp : TrinomialParamsValid w totalBits t_step tp s)
    (hci : coeffIdx < tp.kDeg) (hm : m < 2 * tp.halfLimbs) :
    tp.seedBitOff + (coeffIdx * (2 * tp.halfLimbs) + m) * tp.cEff < totalBits := by
  have hdeg := hvp.two_mul_halfLimbs_mul_cEff
  have h1 : (coeffIdx * (2 * tp.halfLimbs) + m + 1) * tp.cEff ≤ tp.kDeg * (2 * 3 ^ t_step) := by
    calc (coeffIdx * (2 * tp.halfLimbs) + m + 1) * tp.cEff
        ≤ (coeffIdx * (2 * tp.halfLimbs) + 2 * tp.halfLimbs) * tp.cEff :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (coeffIdx + 1) * (2 * tp.halfLimbs * tp.cEff) := by ring
      _ ≤ tp.kDeg * (2 * tp.halfLimbs * tp.cEff) := Nat.mul_le_mul_right _ hci
      _ = tp.kDeg * (2 * 3 ^ t_step) := by rw [hdeg]
  have hc_pos := hvp.cEff_pos; have hseed := hvp.seed_end_le
  rw [Nat.succ_mul] at h1; omega

private theorem triReadClmul_ft {w totalBits t_step zVal u v : ℕ} {tp : TrinomialEvalParams}
    {s₀ t : Memory.State} (ht : triHornerInv w totalBits t_step tp s₀ t)
    (hu : u < 2 ^ tp.cEff) (hv : v < 2 ^ tp.cEff) :
    Memory.FramedTriple w t
      (triHornerOps.readClmul (triHornerEnv tp (2 ^ tp.cEff - 1) zVal, (u <<< tp.bTri) + v)) 2
      ∅ fun r t' => r = clmul u v ∧ t' = t := by
  obtain ⟨hvp, _, _, htab, _⟩ := ht
  obtain ⟨htab_lt, _⟩ := clmul_limb_bounds hvp.cEff_le_bTri hu hv
  unfold triHornerOps triReadClmul; dsimp only [triHornerEnv]; rw [hvp.w_eq]
  have hok : (clmulLayout tp.clmulBase tp.bTri w).Ok StorageBackend.bitPacked.toStorageOps
      t.frontier := by
    simp only [StorageBackend.bitPacked_ok, clmulLayout]
    exact ⟨hvp.w_pos, hvp.two_bTri_lt_w.le, hvp.clmul_le_frontier⟩
  have hR := StorageBackend.bitPacked.triple_lookup hok htab_lt
  refine hR.mono StorageBackend.bitPacked_lookupCost.le fun r t' ⟨hr, ht'⟩ => ⟨?_, ht'⟩
  have hu_b := hu.trans_le (Nat.pow_le_pow_right two_pos hvp.cEff_le_bTri)
  have hv_b := hv.trans_le (Nat.pow_le_pow_right two_pos hvp.cEff_le_bTri)
  have hhi : ((u <<< tp.bTri) + v) >>> tp.bTri = u := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, mul_comm u,
      Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hv_b, Nat.add_zero]
  have hlo : ((u <<< tp.bTri) + v) &&& (2 ^ tp.bTri - 1) = v := by
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, Nat.add_comm,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv_b]
  rw [hr, htab _ htab_lt]
  dsimp only [clmulSpec]
  rw [hhi, hlo]

private theorem triReadSeed_ft {w totalBits t_step zVal m : ℕ} {tp : TrinomialEvalParams}
    {s₀ t : Memory.State} (hvp₀ : TrinomialParamsValid w totalBits t_step tp s₀)
    (coeffIdx : Fin tp.kDeg) (ht : triHornerInv w totalBits t_step tp s₀ t)
    (hm : m < 2 * tp.halfLimbs) :
    Memory.FramedTriple w t
      (triHornerOps.readSeedLimb ((triHornerEnv tp (2 ^ tp.cEff - 1) zVal, coeffIdx.val), m)) 2
      ∅ fun r t' =>
        r = getLimb tp.cEff (extractTrinomialSeed tp.streamBase tp.seedBitOff tp.cEff
          tp.halfLimbs tp.kDeg t_step w hvp₀.two_mul_halfLimbs_mul_cEff s₀.mem coeffIdx).val m ∧
        t' = t := by
  obtain ⟨hvp, _, _, _, hmod⟩ := ht
  have hbp := triSeedBitPos_lt hvp coeffIdx.isLt hm
  unfold triHornerOps triReadSeedLimb; dsimp only [triHornerEnv]; rw [hvp.w_eq]
  have hR := readBitsAtGenProg_framedTriple
    (a := ⟨tp.streamBase, tp.seedBitOff + (coeffIdx.val * (2 * tp.halfLimbs) + m) * tp.cEff,
      tp.cEff, w⟩) rfl hvp.w_pos hbp hvp.stream_le_frontier
  refine hR.mono le_rfl fun r t' ⟨hr, ht'⟩ => ⟨?_, ht'⟩
  have hθ := congrArg Fin.val (congrFun
    (extractTrinomialSeed_of_modifies hvp₀ hvp₀.two_mul_halfLimbs_mul_cEff hmod
      (triScratch_disjoint_stream hvp₀)) coeffIdx)
  rw [hr, ← hθ]
  dsimp only [extractTrinomialSeed]
  exact (getLimb_packLimbs_of_lt tp.cEff (f := fun m' =>
    readBitsAt tp.streamBase (tp.seedBitOff + (coeffIdx.val * (2 * tp.halfLimbs) + m') * tp.cEff)
      tp.cEff w t.mem) hm (readBitsAt_lt _ _ tp.cEff _ _)).symm

private def triContract {w totalBits t_step zVal : ℕ} {tp : TrinomialEvalParams}
    {s₀ : Memory.State} (hvp₀ : TrinomialParamsValid w totalBits t_step tp s₀)
    (hz_fit : Fits w zVal) (hz_deg : zVal < 2 ^ (2 * 3 ^ t_step)) :
    HornerContract triHornerOps w t_step (triScratchSet w tp)
      (triHornerEnv tp (2 ^ tp.cEff - 1) zVal) where
  accAt := fun mem m => readPacked tp.scratchBase tp.cEff w mem m
  prodAt := fun mem d => readPacked tp.scratchBase tp.cEff w mem (2 * tp.halfLimbs + d)
  Inv := triHornerInv w totalBits t_step tp s₀
  θ := extractTrinomialSeed tp.streamBase tp.seedBitOff tp.cEff tp.halfLimbs tp.kDeg t_step w
    hvp₀.two_mul_halfLimbs_mul_cEff s₀.mem
  costs := ⟨2, 4, 2, 4, 2, 2, 2 + 4 * (4 * tp.halfLimbs)⟩
  hw_pos := hvp₀.w_pos
  hc_pos := hvp₀.cEff_pos
  hc_le_b := hvp₀.cEff_le_bTri
  h2b_lt_w := hvp₀.two_bTri_lt_w
  hmc := rfl
  hL0_pos := hvp₀.halfLimbs_pos
  hmul := hvp₀.halfLimbs_mul_cEff
  hr_fit := hz_fit
  hr_deg := hz_deg
  readAcc_ft := fun ⟨hvp, _, _, _, _⟩ hm => by
    unfold triHornerOps triReadAcc; dsimp only [triHornerEnv] at hm ⊢; rw [hvp.w_eq]
    exact (framedTriple_readPackedGen (N := 6 * tp.halfLimbs) (base := tp.scratchBase)
      (offset := 0) (k := tp.cEff) hvp.w_pos (by omega)
      (by simpa only [Nat.add_zero] using hvp.scratch_le_frontier)).mono le_rfl
      fun r t' ⟨hr, ht'⟩ => ⟨hr, ht'⟩
  writeAcc_ft := fun ht hm hv => triWriteAcc_ft ht hm hv
  readProd_ft := fun ⟨hvp, _, _, _, _⟩ hd => by
    unfold triHornerOps triReadProd; dsimp only [triHornerEnv] at hd ⊢; rw [hvp.w_eq]
    exact (framedTriple_readPackedGen (N := 6 * tp.halfLimbs) (base := tp.scratchBase)
      (offset := 0) (k := tp.cEff) hvp.w_pos (by omega)
      (by simpa only [Nat.add_zero] using hvp.scratch_le_frontier)).mono le_rfl
      fun r t' ⟨hr, ht'⟩ => ⟨hr, ht'⟩
  writeProd_ft := fun ht hd hv => triWriteProd_ft ht hd hv
  readClmul_ft := fun ht hu hv => by
    dsimp only [triHornerEnv] at hu hv ⊢
    exact triReadClmul_ft ht hu hv
  readSeed_ft := fun {_} coeffIdx {m} ht hm => by
    dsimp only [triHornerEnv] at coeffIdx hm ⊢
    exact triReadSeed_ft hvp₀ ⟨coeffIdx.val, coeffIdx.isLt⟩ ht hm
  zeroProd_ft := fun ht => triZeroProd_ft ht

private theorem triSafeBridge {w totalBits t_step zVal : ℕ} {tp : TrinomialEvalParams}
    {s₀ : Memory.State} (hvp₀ : TrinomialParamsValid w totalBits t_step tp s₀)
    (hz_fit : Fits w zVal) (hz_deg : zVal < 2 ^ (2 * 3 ^ t_step)) :
    HornerSafeBridge triHornerOps w t_step (triScratchSet w tp)
      (triHornerEnv tp (2 ^ tp.cEff - 1) zVal) (triContract hvp₀ hz_fit hz_deg)
      triSra triSwa triSrp triSwp triSrc triSrs triSz where
  hfit4 := by dsimp only [triHornerEnv]; exact hvp₀.fits_six_halfLimbs.of_le (by omega)
  hfitK := by dsimp only [triHornerEnv]; exact hvp₀.fits_kDeg
  ra := fun _ m ⟨hvp, _, _, _, _⟩ hm => by
    change m < 2 * tp.halfLimbs at hm
    exact ⟨hvp.w_eq, hvp.w_pos, hvp.cEff_lt_w.le, (by omega : m < 6 * tp.halfLimbs),
      hvp.fits_six_halfLimbs, hvp.scratch_le_frontier, hvp.fits_scratch_end⟩
  wa := fun _ m v ⟨hvp, _, _, _, _⟩ hm hv => by
    change m < 2 * tp.halfLimbs at hm; change v < 2 ^ tp.cEff at hv
    exact ⟨hvp.w_eq, hvp.w_pos, hvp.cEff_lt_w.le, (by omega : m < 6 * tp.halfLimbs),
      hvp.fits_six_halfLimbs, hv.trans (Nat.pow_lt_pow_right Nat.one_lt_two hvp.cEff_lt_w),
      hvp.scratch_le_frontier, hvp.fits_scratch_end⟩
  rp := fun _ d ⟨hvp, _, _, _, _⟩ hd => by
    change d < 4 * tp.halfLimbs at hd
    exact ⟨hvp.w_eq, hvp.w_pos, hvp.cEff_lt_w.le,
      (by omega : 2 * tp.halfLimbs + d < 6 * tp.halfLimbs), hvp.fits_six_halfLimbs,
      hvp.scratch_le_frontier, hvp.fits_scratch_end⟩
  wp := fun _ d v ⟨hvp, _, _, _, _⟩ hd hv => by
    change d < 4 * tp.halfLimbs at hd; change v < 2 ^ tp.cEff at hv
    exact ⟨hvp.w_eq, hvp.w_pos, hvp.cEff_lt_w.le,
      (by omega : 2 * tp.halfLimbs + d < 6 * tp.halfLimbs), hvp.fits_six_halfLimbs,
      hv.trans (Nat.pow_lt_pow_right Nat.one_lt_two hvp.cEff_lt_w),
      hvp.scratch_le_frontier, hvp.fits_scratch_end⟩
  rc := fun _ u v ⟨hvp, _, _, _, _⟩ hu hv => by
    change u < 2 ^ tp.cEff at hu; change v < 2 ^ tp.cEff at hv
    exact ⟨hvp.w_eq, hvp.w_pos, hvp.two_bTri_lt_w.le,
      (clmul_limb_bounds hvp.cEff_le_bTri hu hv).1,
      hvp.two_bTri_lt_w.trans Nat.lt_two_pow_self,
      Nat.pow_lt_pow_right Nat.one_lt_two hvp.two_bTri_lt_w,
      hvp.clmul_le_frontier, hvp.fits_clmul_end⟩
  rs := fun _ cIdx m ⟨hvp, _, _, _, _⟩ hc hm => by
    change cIdx < tp.kDeg at hc; change m < 2 * tp.halfLimbs at hm
    exact ⟨totalBits, hvp.w_eq, hvp.w_pos, hvp.cEff_pos, hvp.cEff_lt_w.le,
      (hvp.fits_six_halfLimbs.of_le (by omega) : Fits w (2 * tp.halfLimbs)),
      hvp.fits_totalBits, hvp.fits_stream_end, triSeedBitPos_lt hvp hc hm,
      hvp.stream_le_frontier⟩
  zp := fun _ ⟨hvp, _, _, _, _⟩ => by
    dsimp only [triSz, triHornerEnv]
    exact ⟨hvp.w_eq, hvp.w_pos, hvp.cEff_lt_w.le, by have := hvp.halfLimbs_pos; omega,
      hvp.fits_six_halfLimbs, hvp.scratch_le_frontier, hvp.fits_scratch_end⟩

private def triHornerLoopProg : (HornerEnv × ℕ) × ℕ → Memory.Prog ℕ :=
  fun ((env, st₀), fuel) => iterate (hornerStepProg triHornerOps) env fuel st₀

private theorem realizes_triHornerLoop :
    Realizes .exact triHornerLoopProg (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w ((env, st₀), fuel) s =>
        iterationSafe (hornerStepProg triHornerOps)
          (SharedHornerPre triHornerOps triSra triSwa triSrp triSwp triSrc triSrs triSz)
          w env fuel st₀ s)
      (fun _ _ => 0) :=
  realizes_hornerLoopProg triHornerOps realizes_triZeroProd realizes_triReadAcc
    realizes_triWriteAcc realizes_triReadProd realizes_triWriteProd realizes_triReadClmul
    realizes_triReadSeedLimb

private theorem triHornerStep_cost_le (L : ℕ) :
    2 + 4 * (4 * L) + (2 + (2 + 2 * (2 + 4)) * (2 * L)) * (2 * L) +
      (2 + 3 * 2 + 4) * (2 * L) ≤ 2 + 30 * (2 * L) + 14 * (2 * L) ^ 2 := by
  have heq : 2 + 4 * (4 * L) + (2 + (2 + 2 * (2 + 4)) * (2 * L)) * (2 * L) +
      (2 + 3 * 2 + 4) * (2 * L) = 2 + 22 * (2 * L) + 14 * (2 * L) ^ 2 := by ring
  omega

private theorem triHornerLoop_core {w totalBits t_step U : ℕ} {tp : TrinomialEvalParams}
    {z : Fin U} {s₀ : Memory.State}
    (hvp : TrinomialParamsValid w totalBits t_step tp s₀) (hwf₀ : Memory.WellFormed w s₀)
    (htab₀ : ClmulTabRep tp.clmulBase tp.bTri w s₀.mem)
    (hz_fit : Fits w z.val) (hz_deg : z.val < 2 ^ (2 * 3 ^ t_step))
    (hz₀ : ∀ m < 2 * tp.halfLimbs, readPacked tp.scratchBase tp.cEff w s₀.mem m = 0) :
    let env := triHornerEnv tp (2 ^ tp.cEff - 1) z.val
    let θ := extractTrinomialSeed tp.streamBase tp.seedBitOff tp.cEff tp.halfLimbs tp.kDeg
      t_step w hvp.two_mul_halfLimbs_mul_cEff s₀.mem
    iterationSafe (hornerStepProg triHornerOps)
      (SharedHornerPre triHornerOps triSra triSwa triSrp triSwp triSrc triSrs triSz)
      w env tp.kDeg 0 s₀ ∧
    Memory.FramedTriple w s₀ (triHornerLoopProg ((env, 0), tp.kDeg))
      ((2 + 30 * (2 * tp.halfLimbs) + 14 * (2 * tp.halfLimbs) ^ 2) * tp.kDeg)
      (triScratchSet w tp) fun _ t =>
        t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
        ∀ m < 2 * tp.halfLimbs, readPacked tp.scratchBase tp.cEff w t.mem m =
          getLimb tp.cEff (trinomialPolyEval t_step tp.kDeg U θ z).val m := by
  let C := triContract hvp hz_fit hz_deg
  let B := triSafeBridge hvp hz_fit hz_deg
  obtain ⟨hsafe, hft⟩ := hornerLoopProg_framedTriple C
    (SharedHornerPre triHornerOps triSra triSwa triSrp triSwp triSrc triSrs triSz)
    rfl ⟨hvp, hwf₀, rfl, htab₀, Memory.Modifies.refl _ s₀⟩ hz₀
    fun j hj t accVal ht _ hacc_deg hacc_t => by
      unfold SharedHornerPre
      exact ⟨t_step, triScratchSet w tp, C, B, accVal, hacc_deg, ht, hj, hacc_t⟩
  refine ⟨hsafe, hft.mono (Nat.mul_le_mul_right _ (triHornerStep_cost_le tp.halfLimbs))
    fun _ t ⟨⟨_, hwf_t, _, _, _⟩, hfr_t, hacc_t⟩ => ⟨hfr_t, hwf_t, hacc_t⟩⟩

private def triPackOutStepProg : TrinomialEvalParams × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (tp, (m, accOut)) => do
    let limb ← readPackedGenProg (((tp.scratchBase, 0), (tp.cEff, tp.w)), m)
    let bitStart := m * tp.cEff
    if bitStart < tp.sOut then do
      let rem ← pure (tp.sOut - bitStart)
      let take ← if tp.cEff < rem then pure tp.cEff else pure rem
      let twoPow ← pure (1 <<< take)
      let mask ← pure (twoPow - 1)
      pure (m + 1, accOut ^^^ ((limb &&& mask) <<< bitStart))
    else
      pure (m + 1, accOut)

private def TriPackOutPre (w : ℕ) : TrinomialEvalParams × (ℕ × ℕ) → Memory.State → Prop
  | (tp, (m, accOut)), s =>
    tp.w = w ∧ 0 < w ∧ tp.cEff < w ∧ tp.sOut < w ∧
    m < 2 * tp.halfLimbs ∧ Fits w (6 * tp.halfLimbs) ∧ Fits w (2 * tp.halfLimbs * tp.cEff) ∧
    accOut < 2 ^ tp.sOut ∧
    tp.scratchBase + packedWords (6 * tp.halfLimbs) tp.cEff w ≤ s.frontier ∧
    Fits w (tp.scratchBase + packedWords (6 * tp.halfLimbs) tp.cEff w)

private theorem realizes_triPackOutStep :
    Realizes .exact triPackOutStepProg
      (WordEncoding.encode (α := TrinomialEvalParams × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ)) TriPackOutPre (fun _ _ => 0) := by
  realize [realizes_readPackedGen]
  all_goals (
    rcases d with ⟨tp, ⟨m, accOut⟩⟩
    obtain ⟨hw_eq, hw_pos, hc_lt, hs_lt, hm_lt, hfit6, hfit_deg, hacc_lt, hfr_sc, hfit_sc⟩ := h
    subst hw_eq; dsimp only at *
    have hpows : 2 ^ tp.sOut < 2 ^ tp.w := Nat.pow_lt_pow_right Nat.one_lt_two hs_lt
    have hmc_le : m * tp.cEff ≤ 2 * tp.halfLimbs * tp.cEff := Nat.mul_le_mul_right _ hm_lt.le
    have hsh_lt : ∀ {x k : ℕ}, k + m * tp.cEff ≤ tp.sOut →
        (x &&& (2 ^ k - 1)) * 2 ^ (m * tp.cEff) < 2 ^ tp.sOut := by
      intro x k hk
      refine (Nat.mul_lt_mul_of_pos_right
        (Nat.and_lt_two_pow x (Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos))
        (Nat.two_pow_pos _)).trans_le ?_
      rw [← pow_add]; exact Nat.pow_le_pow_right two_pos hk)
  all_goals first
    | exact hfit6.of_le (by omega) | exact hfit_deg.of_le hmc_le
    | (rw [Nat.shiftLeft_eq, one_mul]
       exact (Nat.pow_le_pow_right two_pos (by omega)).trans_lt hpows)
    | (rw [Nat.shiftLeft_eq, one_mul]; exact Nat.one_le_two_pow)
    | (dsimp only [Fits]; simp only [Nat.shiftLeft_eq, one_mul]
       first
         | exact (hsh_lt (by omega)).trans hpows
         | exact (Nat.xor_lt_two_pow hacc_lt (hsh_lt (by omega))).trans hpows)
    | (refine triScratchPackedPre_simp hw_pos hc_lt.le ?_ hfit_sc; omega)
    | omega

private def triPackOutLoopProg : (TrinomialEvalParams × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ) :=
  fun ((env, st₀), fuel) => iterate triPackOutStepProg env fuel st₀

private theorem realizes_triPackOutLoop :
    Realizes .exact triPackOutLoopProg
      (WordEncoding.encode (α := (TrinomialEvalParams × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w ((env, st₀), fuel) s =>
        iterationSafe triPackOutStepProg TriPackOutPre w env fuel st₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ (WordEncoding.encode (α := TrinomialEvalParams))
    (WordEncoding.encode (α := ℕ × ℕ)) realizes_triPackOutStep fun ⟨_, _⟩ _ => by
      dsimp only [triPackOutStepProg]
      rw [memoryCost_bind', memoryCost_readPackedGen]
      omega

private theorem triPackOutStep_next_eq (c sOut m : ℕ) (f : ℕ → ℕ) :
    packLimbs c (m + 1) f &&& (2 ^ sOut - 1) =
      if m * c < sOut then
        (packLimbs c m f &&& (2 ^ sOut - 1)) ^^^
          ((f m &&& (2 ^ min c (sOut - m * c) - 1)) <<< (m * c))
      else packLimbs c m f &&& (2 ^ sOut - 1) := by
  rw [packLimbs_and_mask_succ]; dsimp only [reducedOutMask, reducedOutShift]
  split_ifs with hbs
  · rfl
  · rw [Nat.sub_eq_zero_of_le (not_lt.mp hbs), Nat.min_zero, pow_zero, Nat.sub_self,
      Nat.and_zero, Nat.zero_shiftLeft, Nat.xor_zero]

private theorem triPackOutLoop_core {w evalVal : ℕ} {tp : TrinomialEvalParams} {s₀ : Memory.State}
    (safe : ℕ → TrinomialEvalParams × (ℕ × ℕ) → Memory.State → Prop)
    (hw_eq : tp.w = w) (hw_pos : 0 < w) (hc_pos : 0 < tp.cEff) (hc_lt : tp.cEff < w)
    (hs_lt : tp.sOut < w) (hfit6 : Fits w (6 * tp.halfLimbs))
    (hfit_deg : Fits w (2 * tp.halfLimbs * tp.cEff))
    (hfr_sc : tp.scratchBase + packedWords (6 * tp.halfLimbs) tp.cEff w ≤ s₀.frontier)
    (hfit_sc : Fits w (tp.scratchBase + packedWords (6 * tp.halfLimbs) tp.cEff w))
    (heval_lt : evalVal < 2 ^ (2 * tp.halfLimbs * tp.cEff))
    (heval : ∀ m < 2 * tp.halfLimbs, readPacked tp.scratchBase tp.cEff w s₀.mem m =
      getLimb tp.cEff evalVal m)
    (hsafe : ∀ m < 2 * tp.halfLimbs, ∀ st,
      TriPackOutPre w (tp, st) s₀ → safe w (tp, st) s₀) :
    iterationSafe triPackOutStepProg safe w tp (2 * tp.halfLimbs) (0, 0) s₀ ∧
    Memory.FramedTriple w s₀ (triPackOutLoopProg ((tp, (0, 0)), 2 * tp.halfLimbs))
      (2 * (2 * tp.halfLimbs)) ∅ fun r t => r.2 = evalVal &&& (2 ^ tp.sOut - 1) ∧ t = s₀ := by
  let f := fun m => readPacked tp.scratchBase tp.cEff w s₀.mem m
  unfold triPackOutLoopProg; dsimp only
  refine Memory.FramedTriple.iterate
    (fun m st t => st = (m, packLimbs tp.cEff m f &&& (2 ^ tp.sOut - 1)) ∧ t = s₀)
    ⟨by simp [packLimbs], rfl⟩
    (fun m hm st t ⟨hst, ht⟩ _ => by
      subst st t
      have hcur_lt : packLimbs tp.cEff m f &&& (2 ^ tp.sOut - 1) < 2 ^ tp.sOut := by
        rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
      refine ⟨hsafe m hm _ ⟨hw_eq, hw_pos, hc_lt, hs_lt, hm, hfit6, hfit_deg, hcur_lt,
        hfr_sc, hfit_sc⟩, ?_⟩
      have hR := framedTriple_readPackedGen (N := 6 * tp.halfLimbs) (base := tp.scratchBase)
        (offset := 0) (k := tp.cEff) (idx := m) hw_pos (by omega)
        (by simpa only [Nat.add_zero] using hfr_sc)
      unfold triPackOutStepProg; dsimp only; rw [hw_eq]
      refine hR.call_eq (c₂ := 0) subset_rfl ?_; rw [Nat.add_zero]
      have hnext := triPackOutStep_next_eq tp.cEff tp.sOut m f; dsimp only [f] at *
      split_ifs with hbs
      · simp only [hbs, ↓reduceIte, Nat.shiftLeft_eq] at hnext
        simp +zetaDelta only [pure_bind, Nat.shiftLeft_eq, one_mul, Nat.add_zero]
        split_ifs with htk
        · rw [Nat.min_eq_left htk.le] at hnext; rw [← hnext]
          exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
        · rw [Nat.min_eq_right (not_lt.mp htk)] at hnext; rw [← hnext]
          exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
      · simp only [hbs, ↓reduceIte] at hnext; rw [← hnext]
        exact Memory.FramedTriple.pure ⟨rfl, rfl⟩)
    (fun r t ⟨hr, ht⟩ _ => by
      subst ht; rw [hr, packLimbs_congr heval, packLimbs_getLimb hc_pos (2 * tp.halfLimbs) heval_lt]
      exact ⟨rfl, rfl⟩)

/-- Worst-case `Memory.Op` budget of `evalTrinomialGenProg` for `halfLimbs` limbs and degree
`< kDeg`. -/
abbrev trinomialEvalCost (halfLimbs kDeg : ℕ) : ℕ :=
  6 * (2 * halfLimbs) + (2 + 30 * (2 * halfLimbs) + 14 * (2 * halfLimbs) ^ 2) * kDeg

/-- Bitstream-backed Word-RAM evaluator for `trinomialPolyHash` taking `(tp, zVal)`. -/
def evalTrinomialGenProg : TrinomialEvalParams × ℕ → Memory.Prog ℕ
  | (tp, zVal) => do
    let twoPowC ← pure (1 <<< tp.cEff)
    let maskC ← pure (twoPowC - 1)
    let _ ← clearScratchLoopProg (((tp, 0), 0), 2 * tp.halfLimbs)
    let _ ← triHornerLoopProg ((triHornerEnv tp maskC zVal, 0), tp.kDeg)
    let out ← triPackOutLoopProg ((tp, (0, 0)), 2 * tp.halfLimbs)
    pure out.2

/-- Safety domain for `evalTrinomialGenProg`. -/
@[expose] def EvalTrinomialPre (w : ℕ) : TrinomialEvalParams × ℕ → Memory.State → Prop
  | (tp, zVal), s =>
    ∃ totalBits t_step,
      TrinomialParamsValid w totalBits t_step tp s ∧
      ClmulTabRep tp.clmulBase tp.bTri w s.mem ∧
      Fits w zVal ∧ zVal < 2 ^ (2 * 3 ^ t_step) ∧ Fits w (2 * 3 ^ t_step)

/-- `Memory.FramedTriple` specification of `evalTrinomialGenProg`: evaluates
`(trinomialPolyHash t_step tp.kDeg U tp.sOut θ z).val` in at most
`trinomialEvalCost tp.halfLimbs tp.kDeg` operations, confining all memory updates to
`triScratchSet w tp`, preserving `s₀.frontier` and `Memory.WellFormed w`. -/
theorem evalTrinomialGenProg_framedTriple {w totalBits t_step U : ℕ} {tp : TrinomialEvalParams}
    {z : Fin U} {s₀ : Memory.State}
    (hvp : TrinomialParamsValid w totalBits t_step tp s₀) (hwf₀ : Memory.WellFormed w s₀)
    (htab₀ : ClmulTabRep tp.clmulBase tp.bTri w s₀.mem) (hz_fit : Fits w z.val)
    (hz_deg : z.val < 2 ^ (2 * 3 ^ t_step)) (hfit_deg : Fits w (2 * 3 ^ t_step)) :
    let θ := extractTrinomialSeed tp.streamBase tp.seedBitOff tp.cEff tp.halfLimbs tp.kDeg
      t_step w hvp.two_mul_halfLimbs_mul_cEff s₀.mem
    Memory.FramedTriple w s₀ (evalTrinomialGenProg (tp, z.val))
      (trinomialEvalCost tp.halfLimbs tp.kDeg) (triScratchSet w tp) fun r t =>
        r = (trinomialPolyHash t_step tp.kDeg U tp.sOut θ z).val ∧
        t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  intro θ
  have hw_pos := hvp.w_pos; have hc_lt := hvp.cEff_lt_w
  have hClr := (clearScratchRange_core (off := 0) (cnt := 2 * tp.halfLimbs)
    (fun _ _ _ => True) hvp.w_eq hw_pos hc_lt.le hwf₀ (by omega) hvp.fits_six_halfLimbs
    hvp.scratch_le_frontier hvp.fits_scratch_end fun _ _ _ _ => trivial).2
  unfold evalTrinomialGenProg; dsimp only; simp only [pure_bind, Nat.shiftLeft_eq, one_mul]
  refine (hClr.call (c₂ := (2 + 30 * (2 * tp.halfLimbs) + 14 * (2 * tp.halfLimbs) ^ 2) * tp.kDeg +
      2 * (2 * tp.halfLimbs)) subset_rfl
    fun _ s₁ ⟨_, hfr₁, hwf₁, hz₁, _⟩ hmod₁ => ?_).mono
      (by unfold trinomialEvalCost; omega) fun _ _ h => h
  have hvp₁ := hvp.with_frontier hfr₁.symm.le
  have htab₁ := hvp.clmulTabRep_of_modifies htab₀ hmod₁ (triScratch_disjoint_clmul hvp)
  have hθ₁ := extractTrinomialSeed_of_modifies hvp hvp.two_mul_halfLimbs_mul_cEff hmod₁
    (triScratch_disjoint_stream hvp)
  have hHor := (triHornerLoop_core (z := z) hvp₁ hwf₁ htab₁ hz_fit hz_deg
    (fun m hm => by simpa only [Nat.zero_add] using hz₁ m hm)).2
  refine hHor.call (c₂ := 2 * (2 * tp.halfLimbs)) subset_rfl
    fun _ s₂ ⟨hfr₂, hwf₂, heval₂⟩ _ => ?_
  have hvp₂ := hvp₁.with_frontier hfr₂.symm.le
  have heval_lt : (trinomialPolyEval t_step tp.kDeg U θ z).val < 2 ^ (2 * tp.halfLimbs * tp.cEff) :=
    hvp.two_mul_halfLimbs_mul_cEff.symm ▸ (trinomialPolyEval t_step tp.kDeg U θ z).isLt
  have hPack := (triPackOutLoop_core (s₀ := s₂) (fun _ _ _ => True) hvp₂.w_eq hw_pos hvp.cEff_pos
    hc_lt hvp.sOut_lt_w hvp.fits_six_halfLimbs (hvp.two_mul_halfLimbs_mul_cEff ▸ hfit_deg)
    hvp₂.scratch_le_frontier hvp₂.fits_scratch_end heval_lt
    (fun m hm => by rw [heval₂ m hm, hθ₁]) fun _ _ _ _ => trivial).2
  refine hPack.call (S₁ := ∅) (c₂ := 0) (Set.empty_subset _) fun out _ ⟨hout, ht⟩ _ => ?_
  subst ht
  refine Memory.FramedTriple.pure ⟨?_, hfr₂.trans hfr₁, hwf₂⟩
  rw [hout, val_trinomialPolyHash]

/-- Uniform parameter-free (`¬ReadsWidth`) `Realizes .exact` certificate for
`evalTrinomialGenProg`. -/
theorem realizes_evalTrinomialGen :
    Realizes .exact evalTrinomialGenProg
      (WordEncoding.encode (α := TrinomialEvalParams × ℕ))
      (WordEncoding.encode (α := ℕ)) EvalTrinomialPre (fun _ _ => 0) := by
  realize [realizes_clearScratchLoop, realizes_triHornerLoop, realizes_triPackOutLoop]
  all_goals (
    rcases d with ⟨tp, zVal⟩
    obtain ⟨totalBits, t_step, hvp, htab, hz_fit, hz_deg, hfit_deg⟩ := h
    have hw_pos := hvp.w_pos; have hc_lt := hvp.cEff_lt_w
    have hclr := clearScratchRange_core (off := 0) (cnt := 2 * tp.halfLimbs) ClearScratchLimbPre
      hvp.w_eq hw_pos hc_lt.le hmem (by omega) hvp.fits_six_halfLimbs hvp.scratch_le_frontier
      hvp.fits_scratch_end fun _ _ _ hpre => hpre
    obtain ⟨_, _, hmod₁, ⟨_, hfr₁, hwf₁, hz₁, _⟩⟩ := framedTriple_iff_realization.mp hclr.2
    have hvp₁ := hvp.with_frontier hfr₁.symm.le
    have htab₁ := hvp.clmulTabRep_of_modifies htab hmod₁ (triScratch_disjoint_clmul hvp)
    have hpowc : Fits w (2 ^ tp.cEff) := Nat.pow_lt_pow_right Nat.one_lt_two hc_lt)
  all_goals try rw [Nat.shiftLeft_eq, one_mul]
  all_goals first
    | exact hpowc | exact Nat.one_le_two_pow
    | exact hvp.fits_six_halfLimbs.of_le (Nat.mul_le_mul_right tp.halfLimbs (show 2 ≤ 6 by decide))
    | exact hclr.1
    | exact (triHornerLoop_core (z := (⟨zVal, Nat.lt_succ_self zVal⟩ : Fin (zVal + 1)))
        hvp₁ hwf₁ htab₁ hz_fit hz_deg
        (fun m hm => by simpa only [Nat.zero_add] using hz₁ m hm)).1
    | (have hhor := triHornerLoop_core (z := (⟨zVal, Nat.lt_succ_self zVal⟩ : Fin (zVal + 1)))
         hvp₁ hwf₁ htab₁ hz_fit hz_deg
         (fun m hm => by simpa only [Nat.zero_add] using hz₁ m hm)
       obtain ⟨_, _, _, ⟨hfr₂, _, heval₂⟩⟩ := framedTriple_iff_realization.mp hhor.2
       have hvp₂ := hvp₁.with_frontier hfr₂.symm.le
       let θ₁ := extractTrinomialSeed tp.streamBase tp.seedBitOff tp.cEff tp.halfLimbs tp.kDeg
         t_step w hvp₁.two_mul_halfLimbs_mul_cEff ((Memory.spec 0).clientState s
           (clearScratchLoopProg (((tp, 0), 0), 2 * tp.halfLimbs))).mem
       have heval_lt : (trinomialPolyEval t_step tp.kDeg (zVal + 1) θ₁
           ⟨zVal, Nat.lt_succ_self zVal⟩).val < 2 ^ (2 * tp.halfLimbs * tp.cEff) := by
         rw [hvp.two_mul_halfLimbs_mul_cEff]; exact (trinomialPolyEval _ _ _ _ _).isLt
       exact (triPackOutLoop_core (s₀ := _) TriPackOutPre hvp₂.w_eq hw_pos hvp.cEff_pos hc_lt
         hvp₂.sOut_lt_w hvp₂.fits_six_halfLimbs
         (by rw [hvp₂.two_mul_halfLimbs_mul_cEff]; exact hfit_deg)
         hvp₂.scratch_le_frontier hvp₂.fits_scratch_end heval_lt heval₂
         fun _ _ _ hpre => hpre).1)

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialEvalProg
