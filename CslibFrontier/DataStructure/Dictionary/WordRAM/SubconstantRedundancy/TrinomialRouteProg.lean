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
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.TreeRouting
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArray
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DoubleTabEvalProg
public import CslibFrontier.DataStructure.Memory.TripleFrame
public import CslibFrontier.Probability.KWiseIndependent.Trinomial
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.Loop
import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask
import CslibFrontier.Tactic.Realize

/-!
# Bitstream-Backed Trinomial Evaluator and Tree-Coordinate Routing on the Word RAM

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024], Section 5.1,
`arXiv:2310.20536v1`). Connects the arbitrary-offset bitstream view (`BitstreamSample`), the
bit-packed Four-Russians `clmul` table (`ClmulTabProg`), and the bitstream double-tabulation
evaluator (`DoubleTabEvalProg`) to `trinomialPolyHash`, regime-switched `TreeSchedule.routerRound`,
and the bidirectional `TreeRouting` coordinate pipeline:

1. **Bitstream trinomial seed extraction (`trinomialBitsEquiv`, `extractTrinomialSeed`)**:
   identifies a `k_deg * (2 * 3 ^ t_step)`-bit bitstream slice with
   `Fin k_deg → Fin (2 ^ (2 * 3 ^ t_step))`, proving exact agreement with `extractBits` and
   word-range framing.
2. **Word-RAM trinomial evaluator (`evalTrinomialGenProg`)**: evaluates `trinomialPolyHash` via
   Horner's rule over Four-Russians limb multiplication and 4-block trinomial reduction in a
   preallocated `6 * halfLimbs` scratch block of `cEff`-bit packed limbs, certified with
   `Memory.FramedTriple` (`evalTrinomialGenProg_framedTriple`) and `Realizes .exact`
   (`realizes_evalTrinomialGen`).
3. **Regime-switched router and tree-coordinate routing**: compiles `routerRoundGenProg`,
   `idCompressorGenProg`, `primZeroToCoordOneGenProg`, `coordOneToPrimZeroGenProg`,
   `stepCoordFwdGenProg`, and `stepCoordInvGenProg` with `Memory.FramedTriple` and `Realizes .exact`
   certificates, plus `sampleNodeSeed_law` for uniform node-seed sampling via `BitstreamSample`.

## Main definitions

* `TrinomialEvalParams`, `TrinomialParamsValid`, `evalTrinomialGenProg`, `EvalTrinomialPre`:
  10-word parameter bundle, structured validity invariant, and parameter-free evaluator.
* `extractRouterSeed`, `extractIdSeed`, `extractNodeSeed`, `routerSeedBitsEquiv`,
  `idSeedBitsEquiv`, `nodeSeedBitsEquiv`: bitstream node-seed extraction and equivalences.
* `RouterEvalParams`, `PrimZeroOneParams`, `StepCoordParams`, `setRouterBitOff`: runtime routing
  parameters.
* `routerRoundGenProg`, `idCompressorGenProg`, `primZeroToCoordOneGenProg`,
  `coordOneToPrimZeroGenProg`, `stepCoordFwdGenProg`, `stepCoordInvGenProg`: Word-RAM routing
  programs.

## Main results

* `extractTrinomialSeed_eq_trinomialBitsEquiv`, `extractTrinomialSeed_congr`,
  `extractRouterSeed_eq_equiv`, `extractIdSeed_eq_equiv`, `extractNodeSeed_eq_equiv`: seed
  extraction laws.
* `evalTrinomialGenProg_framedTriple`, `realizes_evalTrinomialGen`: exact trinomial evaluation and
  `O(k_deg * L₀ ^ 2)` cost certification.
* `routerRoundGenProg_framedTriple`, `idCompressorGenProg_framedTriple`,
  `primZeroToCoordOneGenProg_framedTriple`, `coordOneToPrimZeroGenProg_framedTriple`,
  `stepCoordFwdGenProg_framedTriple`, `stepCoordInvGenProg_framedTriple`, and their
  `realizes_*` certificates.
* `sampleNodeSeed_law`: uniform distribution of `extractNodeSeed` under `sampleBitsLoop`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.BitstreamSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DoubleTabEvalProg
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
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

/-- Tuple equivalence for `TrinomialEvalParams`. -/
@[expose] def TrinomialEvalParams.equiv :
    TrinomialEvalParams ≃ (((((((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) where
  toFun p :=
    (((((((((p.w, p.streamBase), p.seedBitOff), p.clmulBase), p.bTri), p.scratchBase), p.cEff),
      p.halfLimbs), p.kDeg), p.sOut)
  invFun := fun (((((((((w, st), off), cb), bt), sb), ce), hl), kd), so) =>
    ⟨w, st, off, cb, bt, sb, ce, hl, kd, so⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding TrinomialEvalParams := .ofEquiv TrinomialEvalParams.equiv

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

namespace TrinomialParamsValid

theorem cEff_lt_w {w totalBits t_step : ℕ} {tp : TrinomialEvalParams} {s : Memory.State}
    (h : TrinomialParamsValid w totalBits t_step tp s) : tp.cEff < w := by
  have := h.cEff_pos
  have := h.cEff_le_bTri
  have := h.two_bTri_lt_w
  omega

theorem two_mul_halfLimbs_mul_cEff {w totalBits t_step : ℕ} {tp : TrinomialEvalParams}
    {s : Memory.State} (h : TrinomialParamsValid w totalBits t_step tp s) :
    2 * tp.halfLimbs * tp.cEff = 2 * 3 ^ t_step := by
  rw [Nat.mul_assoc, h.halfLimbs_mul_cEff]

theorem with_frontier {w totalBits t_step : ℕ} {tp : TrinomialEvalParams} {s s' : Memory.State}
    (h : TrinomialParamsValid w totalBits t_step tp s) (hfr : s'.frontier = s.frontier) :
    TrinomialParamsValid w totalBits t_step tp s' :=
  { h with
    stream_le_frontier := hfr ▸ h.stream_le_frontier
    clmul_le_frontier := hfr ▸ h.clmul_le_frontier
    scratch_le_frontier := hfr ▸ h.scratch_le_frontier }

theorem clmulTabRep_of_modifies {w totalBits t_step : ℕ} {tp : TrinomialEvalParams}
    {s s' : Memory.State} (h : TrinomialParamsValid w totalBits t_step tp s)
    (htab : ClmulTabRep tp.clmulBase tp.bTri w s.mem)
    (hmod : Memory.Modifies (triScratchSet w tp) s s') :
    ClmulTabRep tp.clmulBase tp.bTri w s'.mem :=
  htab.congr h.w_pos fun a h1 h2 =>
    hmod.2 a (lt_of_lt_of_le h2 h.clmul_le_frontier)
      (by rcases h.clmul_disjoint_scratch with hdisj | hdisj <;>
        simp only [triScratchSet, Set.mem_Ico] <;> omega)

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
    (finFunctionFinEquiv f).val =
      (finFunctionFinEquiv (f ∘ finCongr h.symm)).val := by
  subst h
  rfl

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
    funext m
    congr 1
    have hmul : (j.val * (2 * L₀) + m) * c_eff = j.val * (2 * L₀ * c_eff) + m * c_eff := by ring
    rw [hmul, hdeg, Nat.add_assoc]
  rw [h1, packLimbs_extractBits_eq hc, finFunctionFinEquiv_cast hdeg]
  refine congrArg (fun f => (finFunctionFinEquiv f).val) (funext fun r => Fin.ext ?_)
  dsimp only [Function.comp_apply, Function.curry, Equiv.arrowCongr, Equiv.coe_fn_mk,
    Equiv.refl_apply, Equiv.symm_symm, extractBits]
  congr 1
  simp only [finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val]
  ring

theorem extractTrinomialSeed_congr {streamBase seedBitOff c_eff L₀ k_deg t_step w totalBits : ℕ}
    {hdeg : 2 * L₀ * c_eff = 2 * 3 ^ t_step} {mem mem' : ℕ → ℕ}
    (hw : 0 < w) (hbound : seedBitOff + k_deg * (2 * 3 ^ t_step) ≤ totalBits)
    (heq : ∀ a, streamBase ≤ a → a < streamBase + packedWords totalBits 1 w → mem' a = mem a) :
    extractTrinomialSeed streamBase seedBitOff c_eff L₀ k_deg t_step w hdeg mem' =
      extractTrinomialSeed streamBase seedBitOff c_eff L₀ k_deg t_step w hdeg mem := by
  funext j
  apply Fin.ext
  dsimp only [extractTrinomialSeed]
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

theorem extractTrinomialSeed_of_modifies {w totalBits t_step : ℕ} {tp : TrinomialEvalParams}
    {s s' : Memory.State} (h : TrinomialParamsValid w totalBits t_step tp s)
    (hdeg : 2 * tp.halfLimbs * tp.cEff = 2 * 3 ^ t_step)
    (hmod : Memory.Modifies (triScratchSet w tp) s s') :
    extractTrinomialSeed tp.streamBase tp.seedBitOff tp.cEff tp.halfLimbs tp.kDeg t_step w hdeg
        s'.mem =
      extractTrinomialSeed tp.streamBase tp.seedBitOff tp.cEff tp.halfLimbs tp.kDeg t_step w hdeg
        s.mem :=
  extractTrinomialSeed_congr h.w_pos h.seed_end_le fun a h1 h2 =>
    hmod.2 a (lt_of_lt_of_le h2 h.stream_le_frontier)
      (by rcases h.stream_disjoint_scratch with hdisj | hdisj <;>
        simp only [triScratchSet, Set.mem_Ico] <;> omega)

/-! ## Section 3: Word-RAM trinomial evaluator (`evalTrinomialGenProg`) -/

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
      (WordEncoding.encode (α := ℕ))
      ClearScratchLimbPre (fun _ _ => 0) := by
  realize [realizes_writePackedGen]
  all_goals (
    rcases d with ⟨⟨tp, off⟩, pos⟩
    obtain ⟨hw_eq, hw_pos, hc_le, hlt, hfit6, hfr, hfit_sc⟩ := h
    subst hw_eq
    have hfit_sc0 :
        Fits tp.w (tp.scratchBase + 0 + packedWords (6 * tp.halfLimbs) tp.cEff tp.w) := by
      simpa only [Nat.add_zero] using hfit_sc)
  all_goals first
    | exact ⟨6 * tp.halfLimbs, rfl, hw_pos, hc_le, hlt, hfit_sc0⟩
    | exact hfit6.of_le (by omega)
    | exact hfit6.of_le hlt.le

private def clearScratchLoopProg : ((TrinomialEvalParams × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | ((env, st₀), fuel) => iterate clearScratchLimbStepProg env fuel st₀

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
      rw [memoryCost_bind']
      unfold writePackedGenProg
      rw [memoryCost_writePackedProg]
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
  unfold clearScratchLoopProg
  dsimp only
  refine Memory.FramedTriple.iterate
    (fun k st t =>
      st = k ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      (∀ j < k, readPacked tp.scratchBase tp.cEff w t.mem (off + j) = 0) ∧
      ∀ j, j < off → readPacked tp.scratchBase tp.cEff w t.mem j =
        readPacked tp.scratchBase tp.cEff w s₀.mem j)
    ⟨rfl, rfl, hwf₀, fun _ hj => by omega, fun _ _ => rfl⟩
    (fun k hk st t ⟨hst, hfr_t, hwf_t, hz_t, hkeep_t⟩ _ => ?_)
    (fun r t ⟨hr, hfr_t, hwf_t, hz_t, hkeep_t⟩ _ => ⟨hr, hfr_t, hwf_t, hz_t, hkeep_t⟩)
  subst st
  have hpre : ClearScratchLimbPre w ((tp, off), k) t :=
    ⟨hw_eq, hw_pos, hc_le, by omega, hfit6, hfr_t ▸ hfr, hfit_sc⟩
  refine ⟨hsafe k hk t hpre, ?_⟩
  have hW := framedTriple_writePackedGen (N := 6 * tp.halfLimbs) (base := tp.scratchBase)
    (offset := 0) (k := tp.cEff) (idx := off + k) (val := 0) (S := triScratchSet w tp)
    hw_pos hc_le (by omega) hwf_t (by simpa only [Nat.add_zero, hfr_t] using hfr)
    (by simpa only [Nat.add_zero] using Set.Subset.rfl)
  unfold clearScratchLimbStepProg
  dsimp only
  rw [hw_eq]
  refine (hW.call (c₂ := 0) subset_rfl fun _ t₁ hr₁ _ => ?_).mono (by omega) fun _ _ h => h
  rw [hr₁.2]
  refine Memory.FramedTriple.pure ⟨rfl, hfr_t,
    ⟨hwf_t.frontier_fits, writePacked_lt_two_pow hc_le hwf_t.mem_fits (off + k) 0⟩,
    fun j hj => ?_, fun j hj => ?_⟩
  · simp only [Nat.add_zero]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj' | rfl
    · rw [readPacked_writePacked_of_ne hw_pos _ (by omega), hz_t j hj']
    · rw [readPacked_writePacked_self _ _ _ _ _ (Nat.two_pow_pos _)]
  · simp only [Nat.add_zero]
    rw [readPacked_writePacked_of_ne hw_pos _ (by omega), hkeep_t j hj]

private def triInnerClmulStepProg :
    ((TrinomialEvalParams × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (((tp, maskC), (i, uLimb)), (m, curZ)) => do
    let vLimb := curZ &&& maskC
    let tabIdx := (uLimb <<< tp.bTri) + vLimb
    let twoB := 2 * tp.bTri
    let cl ← readPackedGenProg (((tp.clmulBase, 0), (twoB, tp.w)), tabIdx)
    let lo := cl &&& maskC
    let hi := cl >>> tp.cEff
    let baseProd := 2 * tp.halfLimbs + i + m
    let old0 ← readPackedGenProg (((tp.scratchBase, 0), (tp.cEff, tp.w)), baseProd)
    writePackedGenProg ((((tp.scratchBase, 0), (tp.cEff, tp.w)), baseProd), old0 ^^^ lo)
    let old1 ← readPackedGenProg (((tp.scratchBase, 0), (tp.cEff, tp.w)), baseProd + 1)
    writePackedGenProg ((((tp.scratchBase, 0), (tp.cEff, tp.w)), baseProd + 1), old1 ^^^ hi)
    pure (m + 1, curZ >>> tp.cEff)

private def TriInnerClmulPre (w : ℕ) :
    ((TrinomialEvalParams × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.State → Prop
  | (((tp, maskC), (i, uLimb)), (m, curZ)), s =>
    tp.w = w ∧ 0 < w ∧ 0 < tp.cEff ∧ tp.cEff ≤ tp.bTri ∧ 2 * tp.bTri < w ∧
    maskC = 2 ^ tp.cEff - 1 ∧
    i < 2 * tp.halfLimbs ∧ m < 2 * tp.halfLimbs ∧ uLimb < 2 ^ tp.cEff ∧ Fits w curZ ∧
    Fits w (6 * tp.halfLimbs) ∧
    tp.clmulBase + packedWords (2 ^ (2 * tp.bTri)) (2 * tp.bTri) w ≤ s.frontier ∧
    Fits w (tp.clmulBase + packedWords (2 ^ (2 * tp.bTri)) (2 * tp.bTri) w) ∧
    tp.scratchBase + packedWords (6 * tp.halfLimbs) tp.cEff w ≤ s.frontier ∧
    Fits w (tp.scratchBase + packedWords (6 * tp.halfLimbs) tp.cEff w)

private theorem triInnerClmulStep_bounds {w maskC i uLimb m curZ : ℕ}
    {tp : TrinomialEvalParams} {s : Memory.State}
    (h : TriInnerClmulPre w (((tp, maskC), (i, uLimb)), (m, curZ)) s) :
    w = tp.w ∧ 0 < w ∧ tp.cEff < w ∧ 2 * tp.bTri ≤ w ∧
    ((uLimb <<< tp.bTri) + (curZ &&& maskC)) < 2 ^ (2 * tp.bTri) ∧
    Fits w ((uLimb <<< tp.bTri) + (curZ &&& maskC)) ∧
    2 * tp.halfLimbs + i + m + 1 < 6 * tp.halfLimbs ∧
    Fits w (2 * tp.halfLimbs + i + m + 1) ∧ Fits w (m + 1) ∧
    Fits w (curZ >>> tp.cEff) ∧
    Fits w (tp.clmulBase + 0 + packedWords (2 ^ (2 * tp.bTri)) (2 * tp.bTri) w) ∧
    Fits w (tp.scratchBase + 0 + packedWords (6 * tp.halfLimbs) tp.cEff w) := by
  obtain ⟨hw, hw_pos, _, hc_le, h2b_lt, hmc, hi, hm, hu, hcz, hfit6,
    _, hfit_c, _, hfit_sc⟩ := h
  subst hmc
  have hu_b : uLimb < 2 ^ tp.bTri := hu.trans_le (Nat.pow_le_pow_right two_pos hc_le)
  have hv_b : (curZ &&& (2 ^ tp.cEff - 1)) < 2 ^ tp.bTri :=
    (Nat.and_two_pow_sub_one_lt curZ tp.cEff).trans_le (Nat.pow_le_pow_right two_pos hc_le)
  have htab : (uLimb <<< tp.bTri) + (curZ &&& (2 ^ tp.cEff - 1)) < 2 ^ (2 * tp.bTri) := by
    rw [Nat.shiftLeft_eq, Nat.two_mul, pow_add, Nat.mul_comm (2 ^ tp.bTri)]
    simpa only [Nat.mul_comm (2 ^ tp.bTri)] using Nat.mul_add_lt_mul_of_lt_of_lt hu_b hv_b
  have htab_fit : Fits w ((uLimb <<< tp.bTri) + (curZ &&& (2 ^ tp.cEff - 1))) :=
    htab.trans (Nat.pow_lt_pow_right Nat.one_lt_two h2b_lt)
  refine ⟨hw.symm, hw_pos, by omega, by omega, htab, htab_fit, by omega,
    hfit6.of_le (by omega), hfit6.of_le (by omega),
    hcz.of_le (Nat.shiftRight_le _ _), by simpa only [Nat.add_zero] using hfit_c,
    by simpa only [Nat.add_zero] using hfit_sc⟩

private theorem realizes_triInnerClmulStep :
    Realizes .exact triInnerClmulStepProg
      (WordEncoding.encode (α := ((TrinomialEvalParams × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      TriInnerClmulPre (fun _ _ => 0) := by
  realize [realizes_readPackedGen, realizes_writePackedGen]
  all_goals (
    rcases d with ⟨⟨⟨tp, maskC⟩, ⟨i, uLimb⟩⟩, ⟨m, curZ⟩⟩
    obtain ⟨_, _, hc_lt, hc2_w, htab, htab_fit, hbp1, hfit_bp1, hfm1, hcz_sh, hfc0, hfsc0⟩ :=
      triInnerClmulStep_bounds h
    obtain ⟨hw_eq, hw_pos, hc_pos, hc2_le, h2b_lt, hmc_eq, hi, hm, hu, hcz, hfit6,
      hfr_c, hfit_c, hfr_sc, hfit_sc⟩ := h
    subst hw_eq hmc_eq
    dsimp only at *
    have hpowb1 : Fits tp.w (2 ^ tp.bTri) := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
    have hpowb : Fits tp.w (2 ^ (2 * tp.bTri)) := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
    have hpowc : Fits tp.w (2 ^ tp.cEff) := Nat.pow_lt_pow_right Nat.one_lt_two hc_lt)
  all_goals first
    | exact h2b_lt.trans Nat.lt_two_pow_self
    | exact hfit6.of_le (by omega)
    | exact htab_fit
    | exact ⟨2 ^ (2 * tp.bTri), rfl, hw_pos, hc2_w, htab, hfc0⟩
    | (try dsimp only [readPackedGenProg]
       simp only [clientResult_readPackedProg, Nat.add_zero]
       first
         | exact hpowb.of_le (le_of_lt (Nat.xor_lt_two_pow
             ((readPacked_lt _ tp.cEff _ _ _).trans_le
               (Nat.pow_le_pow_right two_pos (by omega)))
             ((Nat.and_two_pow_sub_one_lt _ tp.cEff).trans_le
               (Nat.pow_le_pow_right two_pos (by omega)))))
         | exact hpowb.of_le (le_of_lt (Nat.xor_lt_two_pow
             ((readPacked_lt _ tp.cEff _ _ _).trans_le
               (Nat.pow_le_pow_right two_pos (by omega)))
             ((Nat.shiftRight_le _ _).trans_lt (readPacked_lt _ (2 * tp.bTri) _ _ _)))))
    | (refine triScratchPackedPre_simp hw_pos hc_lt.le ?_ hfit_sc
       omega)

private def triInnerClmulLoopProg :
    (((TrinomialEvalParams × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((env, st₀), fuel) => iterate triInnerClmulStepProg env fuel st₀

private theorem realizes_triInnerClmulLoop :
    Realizes .exact triInnerClmulLoopProg
      (WordEncoding.encode (α := (((TrinomialEvalParams × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w ((env, st₀), fuel) s =>
        iterationSafe triInnerClmulStepProg TriInnerClmulPre w env fuel st₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ (WordEncoding.encode (α := (TrinomialEvalParams × ℕ) × (ℕ × ℕ)))
    (WordEncoding.encode (α := ℕ × ℕ)) realizes_triInnerClmulStep fun ⟨⟨_, _⟩, _⟩ _ => by
      dsimp only [triInnerClmulStepProg]
      rw [memoryCost_bind']
      unfold readPackedGenProg
      rw [memoryCost_readPackedProg]
      omega

private theorem clmul_limb_bounds {b c u v : ℕ} (hc_le : c ≤ b)
    (hu : u < 2 ^ c) (hv : v < 2 ^ c) :
    (u <<< b) + v < 2 ^ (2 * b) ∧ clmul u v < 2 ^ (2 * c) ∧
    ((u <<< b) + v) >>> b = u ∧ ((u <<< b) + v) &&& (2 ^ b - 1) = v := by
  have hub : u < 2 ^ b := hu.trans_le (Nat.pow_le_pow_right two_pos hc_le)
  have hvb : v < 2 ^ b := hv.trans_le (Nat.pow_le_pow_right two_pos hc_le)
  have hidx : (u <<< b) + v < 2 ^ (2 * b) := by
    rw [Nat.shiftLeft_eq, Nat.two_mul, pow_add, Nat.mul_comm (2 ^ b)]
    simpa only [Nat.mul_comm (2 ^ b)] using Nat.mul_add_lt_mul_of_lt_of_lt hub hvb
  have hcl : clmul u v < 2 ^ (2 * c) :=
    clmul_lt_two_pow_two_mul hu hv
  have hdiv : ((u <<< b) + v) >>> b = u := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mul_comm u,
      Nat.mul_add_div (Nat.two_pow_pos b), Nat.div_eq_of_lt hvb, Nat.add_zero]
  have hmod : ((u <<< b) + v) &&& (2 ^ b - 1) = v := by
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, Nat.mul_comm u,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hvb]
  exact ⟨hidx, hcl, hdiv, hmod⟩

private theorem readPacked_writePacked_pair_diff {base k w : ℕ} {mem : ℕ → ℕ}
    {i j val0 val1 : ℕ} (hw : 0 < w) (hi0 : i ≠ j) (hi1 : i + 1 ≠ j) :
    readPacked base k w
      (writePacked base k w (writePacked base k w mem i val0) (i + 1) val1) j =
      readPacked base k w mem j := by
  rw [readPacked_writePacked_of_ne hw _ hi1.symm, readPacked_writePacked_of_ne hw _ hi0.symm]

private theorem triInnerClmulStep_packLimbs_update {w c base N i k cl : ℕ} {mem : ℕ → ℕ}
    (hw : 0 < w) (_hc : c ≤ w) (hk : 2 * N + i + k + 1 < 6 * N)
    (hcl : cl < 2 ^ (2 * c)) :
    let old0 := readPacked base c w mem (2 * N + i + k)
    let mem₁ := writePacked base c w mem (2 * N + i + k) (old0 ^^^ (cl &&& (2 ^ c - 1)))
    let old1 := readPacked base c w mem₁ (2 * N + i + k + 1)
    let mem₂ := writePacked base c w mem₁ (2 * N + i + k + 1) (old1 ^^^ (cl >>> c))
    packLimbs c (4 * N) (fun d => readPacked base c w mem₂ (2 * N + d)) =
      packLimbs c (4 * N) (fun d => readPacked base c w mem (2 * N + d)) ^^^
        (cl <<< ((i + k) * c)) := by
  intro old0 mem₁ old1 mem₂
  let f := fun d => readPacked base c w mem (2 * N + d)
  have hlo : cl &&& (2 ^ c - 1) < 2 ^ c := Nat.and_two_pow_sub_one_lt cl c
  have hhi : cl >>> c < 2 ^ c := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (by rwa [← pow_add, ← two_mul])
  have hold1 : old1 = f (i + k + 1) := by
    dsimp only [old1, mem₁, f]
    rw [readPacked_writePacked_of_ne hw _ (by omega),
      show 2 * N + (i + k + 1) = 2 * N + i + k + 1 by ring]
  have hcongr : packLimbs c (4 * N) (fun d => readPacked base c w mem₂ (2 * N + d)) =
      packLimbs c (4 * N) (Function.update
        (Function.update f (i + k) (f (i + k) ^^^ (cl &&& (2 ^ c - 1))))
        (i + k + 1) (f (i + k + 1) ^^^ (cl >>> c))) := by
    refine packLimbs_congr fun d hd => ?_
    rcases eq_or_ne d (i + k + 1) with rfl | hne1
    · rw [Function.update_self, ← hold1]
      dsimp only [mem₂]
      rw [show 2 * N + (i + k + 1) = 2 * N + i + k + 1 by ring,
        readPacked_writePacked_self _ _ _ _ _ (Nat.xor_lt_two_pow
          (hold1 ▸ readPacked_lt base c w mem (2 * N + (i + k + 1))) hhi)]
    · rw [Function.update_of_ne hne1]
      rcases eq_or_ne d (i + k) with rfl | hne0
      · rw [Function.update_self]
        dsimp only [mem₂, mem₁, f, old0]
        rw [show 2 * N + (i + k) = 2 * N + i + k by ring,
          readPacked_writePacked_of_ne hw _ (by omega),
          readPacked_writePacked_self _ _ _ _ _ (Nat.xor_lt_two_pow
            (readPacked_lt base c w mem (2 * N + i + k)) hlo)]
      · rw [Function.update_of_ne hne0]
        exact readPacked_writePacked_pair_diff hw (by omega) (by omega)
  rw [hcongr, packLimbs_update_pair f (by omega) hcl]

private theorem triInnerClmulStep_writePair_ft {w c i k cl : ℕ} {tp : TrinomialEvalParams}
    {s : Memory.State} (hw_eq : tp.w = w) (hw_pos : 0 < w) (hc : c = tp.cEff)
    (hc_le : tp.cEff ≤ w) (hi : 2 * tp.halfLimbs + i + k + 1 < 6 * tp.halfLimbs)
    (hcl : cl < 2 ^ (2 * tp.cEff)) (hwf : Memory.WellFormed w s)
    (hfr_sc : tp.scratchBase + packedWords (6 * tp.halfLimbs) tp.cEff w ≤ s.frontier) :
    Memory.FramedTriple w s
      (do
        let lo := cl &&& (2 ^ tp.cEff - 1)
        let hiVal := cl >>> tp.cEff
        let baseProd := 2 * tp.halfLimbs + i + k
        let old0 ← readPackedGenProg (((tp.scratchBase, 0), (c, tp.w)), baseProd)
        writePackedGenProg ((((tp.scratchBase, 0), (c, tp.w)), baseProd), old0 ^^^ lo)
        let old1 ← readPackedGenProg (((tp.scratchBase, 0), (c, tp.w)), baseProd + 1)
        writePackedGenProg ((((tp.scratchBase, 0), (c, tp.w)), baseProd + 1), old1 ^^^ hiVal))
      12 (triScratchSet w tp) fun _ t' =>
        t'.frontier = s.frontier ∧ Memory.WellFormed w t' ∧
        (∀ a < 2 * tp.halfLimbs, readPacked tp.scratchBase tp.cEff w t'.mem a =
          readPacked tp.scratchBase tp.cEff w s.mem a) ∧
        packLimbs tp.cEff (4 * tp.halfLimbs)
          (fun d => readPacked tp.scratchBase tp.cEff w t'.mem (2 * tp.halfLimbs + d)) =
          packLimbs tp.cEff (4 * tp.halfLimbs)
            (fun d => readPacked tp.scratchBase tp.cEff w s.mem (2 * tp.halfLimbs + d)) ^^^
            (cl <<< ((i + k) * tp.cEff)) := by
  subst hc
  rw [hw_eq]
  have hR0 := framedTriple_readPackedGen (N := 6 * tp.halfLimbs) (base := tp.scratchBase)
    (offset := 0) (k := tp.cEff) (idx := 2 * tp.halfLimbs + i + k) hw_pos (by omega)
    (by simpa only [Nat.add_zero] using hfr_sc)
  refine hR0.call_eq (c₂ := 10) (Set.empty_subset _) ?_
  rw [Nat.add_zero]
  set old0 := readPacked tp.scratchBase tp.cEff w s.mem (2 * tp.halfLimbs + i + k)
  have hW0 := framedTriple_writePackedGen (N := 6 * tp.halfLimbs) (base := tp.scratchBase)
    (offset := 0) (k := tp.cEff) (idx := 2 * tp.halfLimbs + i + k)
    (val := old0 ^^^ (cl &&& (2 ^ tp.cEff - 1))) (S := triScratchSet w tp) hw_pos hc_le
    (by omega) hwf (by simpa only [Nat.add_zero] using hfr_sc)
    (by simpa only [Nat.add_zero] using Set.Subset.rfl)
  refine hW0.call_eq (c₂ := 6) subset_rfl ?_
  rw [Nat.add_zero]
  set t₁ : Memory.State := ⟨writePacked tp.scratchBase tp.cEff w s.mem (2 * tp.halfLimbs + i + k)
    (old0 ^^^ (cl &&& (2 ^ tp.cEff - 1))), s.frontier⟩
  have hwf₁ : Memory.WellFormed w t₁ :=
    ⟨hwf.frontier_fits, writePacked_lt_two_pow hc_le hwf.mem_fits _ _⟩
  have hR1 := framedTriple_readPackedGen (s := t₁) (N := 6 * tp.halfLimbs) (base := tp.scratchBase)
    (offset := 0) (k := tp.cEff) (idx := 2 * tp.halfLimbs + i + k + 1) hw_pos (by omega)
    (by simpa only [Nat.add_zero] using hfr_sc)
  refine hR1.call_eq (c₂ := 4) (Set.empty_subset _) ?_
  simp only [Nat.add_zero]
  set old1 := readPacked tp.scratchBase tp.cEff w t₁.mem (2 * tp.halfLimbs + i + k + 1)
  have hW1 := framedTriple_writePackedGen (N := 6 * tp.halfLimbs) (base := tp.scratchBase)
    (offset := 0) (k := tp.cEff) (idx := 2 * tp.halfLimbs + i + k + 1)
    (val := old1 ^^^ (cl >>> tp.cEff)) (S := triScratchSet w tp) hw_pos hc_le (by omega) hwf₁
    (by simpa only [Nat.add_zero] using hfr_sc) (by simpa only [Nat.add_zero] using Set.Subset.rfl)
  refine hW1.mono le_rfl fun _ t' ⟨_, ht'⟩ => ?_
  subst ht'
  exact ⟨rfl, ⟨hwf₁.frontier_fits, writePacked_lt_two_pow hc_le hwf₁.mem_fits _ _⟩,
    fun a ha => readPacked_writePacked_pair_diff hw_pos (by omega) (by omega),
    triInnerClmulStep_packLimbs_update hw_pos hc_le hi hcl⟩

private theorem triInnerClmulStep_core {w i uLimb k zVal prevP : ℕ}
    {tp : TrinomialEvalParams} {s₀ t : Memory.State}
    (hw_eq : tp.w = w) (hw_pos : 0 < w) (hc_le : tp.cEff ≤ tp.bTri) (h2b_lt : 2 * tp.bTri < w)
    (hi : i < 2 * tp.halfLimbs) (hk : k < 2 * tp.halfLimbs) (hu : uLimb < 2 ^ tp.cEff)
    (htab : ClmulTabRep tp.clmulBase tp.bTri w t.mem)
    (hfr_c : tp.clmulBase + packedWords (2 ^ (2 * tp.bTri)) (2 * tp.bTri) w ≤ t.frontier)
    (hfr_sc : tp.scratchBase + packedWords (6 * tp.halfLimbs) tp.cEff w ≤ t.frontier)
    (hwf_t : Memory.WellFormed w t) (hfr_t : t.frontier = s₀.frontier)
    (hacc_t : ∀ a < 2 * tp.halfLimbs, readPacked tp.scratchBase tp.cEff w t.mem a =
      readPacked tp.scratchBase tp.cEff w s₀.mem a)
    (hprod_t : packLimbs tp.cEff (4 * tp.halfLimbs)
      (fun d => readPacked tp.scratchBase tp.cEff w t.mem (2 * tp.halfLimbs + d)) =
      prevP ^^^ (clmul uLimb (truncLimbs tp.cEff k zVal) <<< (i * tp.cEff))) :
    Memory.FramedTriple w t
      (triInnerClmulStepProg (((tp, 2 ^ tp.cEff - 1), (i, uLimb)), (k, zVal >>> (k * tp.cEff))))
      14 (triScratchSet w tp) fun r t' =>
        r = (k + 1, zVal >>> ((k + 1) * tp.cEff)) ∧
        t'.frontier = s₀.frontier ∧ Memory.WellFormed w t' ∧
        (∀ a < 2 * tp.halfLimbs, readPacked tp.scratchBase tp.cEff w t'.mem a =
          readPacked tp.scratchBase tp.cEff w s₀.mem a) ∧
        packLimbs tp.cEff (4 * tp.halfLimbs)
          (fun d => readPacked tp.scratchBase tp.cEff w t'.mem (2 * tp.halfLimbs + d)) =
          prevP ^^^ (clmul uLimb (truncLimbs tp.cEff (k + 1) zVal) <<< (i * tp.cEff)) := by
  have hv_lt : (zVal >>> (k * tp.cEff)) &&& (2 ^ tp.cEff - 1) < 2 ^ tp.cEff :=
    Nat.and_two_pow_sub_one_lt _ _
  obtain ⟨hidx, hcl, hdiv, hmod⟩ := clmul_limb_bounds hc_le hu hv_lt
  set tabIdx := (uLimb <<< tp.bTri) + ((zVal >>> (k * tp.cEff)) &&& (2 ^ tp.cEff - 1))
  have hRcl := framedTriple_readPackedGen (N := 2 ^ (2 * tp.bTri)) (base := tp.clmulBase)
    (offset := 0) (k := 2 * tp.bTri) (idx := tabIdx) hw_pos hidx
    (by simpa only [Nat.add_zero] using hfr_c)
  unfold triInnerClmulStepProg
  dsimp only
  rw [hw_eq]
  refine hRcl.call_eq (c₂ := 12) (Set.empty_subset _) ?_
  rw [Nat.add_zero, htab tabIdx hidx, hdiv, hmod]
  have hwp := triInnerClmulStep_writePair_ft (w := w) (i := i) (k := k)
    (cl := clmul uLimb ((zVal >>> (k * tp.cEff)) &&& (2 ^ tp.cEff - 1)))
    hw_eq hw_pos rfl (by omega) (by omega) hcl hwf_t hfr_sc
  rw [hw_eq] at hwp
  refine hwp.call (c₂ := 0) subset_rfl fun _ t' ⟨hfr', hwf', hacc', hprod'⟩ _ => ?_
  refine Memory.FramedTriple.pure ⟨Prod.ext rfl ?_, hfr'.trans hfr_t, hwf',
    fun a ha => (hacc' a ha).trans (hacc_t a ha), ?_⟩
  · rw [Nat.add_mul, Nat.one_mul, Nat.shiftRight_add]
  · rw [hprod', hprod_t, Nat.xor_assoc]
    exact congrArg (prevP ^^^ ·) (clmul_truncLimbs_right_succ _ _ _ _ _).symm

private theorem triInnerClmulLoop_core {w i uLimb zVal prevP : ℕ}
    {tp : TrinomialEvalParams} {s₀ : Memory.State}
    (safe : ℕ → ((TrinomialEvalParams × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.State → Prop)
    (hw_eq : tp.w = w) (hw_pos : 0 < w) (hc_pos : 0 < tp.cEff) (hc_le : tp.cEff ≤ tp.bTri)
    (h2b_lt : 2 * tp.bTri < w) (hi : i < 2 * tp.halfLimbs) (hu : uLimb < 2 ^ tp.cEff)
    (hz_fit : Fits w zVal) (hz_lt : zVal < 2 ^ (2 * tp.halfLimbs * tp.cEff))
    (htab₀ : ClmulTabRep tp.clmulBase tp.bTri w s₀.mem) (hwf₀ : Memory.WellFormed w s₀)
    (hfit6 : Fits w (6 * tp.halfLimbs))
    (hfr_c : tp.clmulBase + packedWords (2 ^ (2 * tp.bTri)) (2 * tp.bTri) w ≤ s₀.frontier)
    (hfit_c : Fits w (tp.clmulBase + packedWords (2 ^ (2 * tp.bTri)) (2 * tp.bTri) w))
    (hfr_sc : tp.scratchBase + packedWords (6 * tp.halfLimbs) tp.cEff w ≤ s₀.frontier)
    (hfit_sc : Fits w (tp.scratchBase + packedWords (6 * tp.halfLimbs) tp.cEff w))
    (hdisj : tp.clmulBase + packedWords (2 ^ (2 * tp.bTri)) (2 * tp.bTri) w ≤ tp.scratchBase ∨
      tp.scratchBase + packedWords (6 * tp.halfLimbs) tp.cEff w ≤ tp.clmulBase)
    (hprod₀ : packLimbs tp.cEff (4 * tp.halfLimbs)
      (fun d => readPacked tp.scratchBase tp.cEff w s₀.mem (2 * tp.halfLimbs + d)) = prevP)
    (hsafe : ∀ k < 2 * tp.halfLimbs, ∀ st t,
      TriInnerClmulPre w (((tp, 2 ^ tp.cEff - 1), (i, uLimb)), st) t →
      safe w (((tp, 2 ^ tp.cEff - 1), (i, uLimb)), st) t) :
    iterationSafe triInnerClmulStepProg safe w ((tp, 2 ^ tp.cEff - 1), (i, uLimb))
      (2 * tp.halfLimbs) (0, zVal) s₀ ∧
    Memory.FramedTriple w s₀
      (triInnerClmulLoopProg ((((tp, 2 ^ tp.cEff - 1), (i, uLimb)), (0, zVal)), 2 * tp.halfLimbs))
      (14 * (2 * tp.halfLimbs)) (triScratchSet w tp) fun _ t =>
        t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
        (∀ a < 2 * tp.halfLimbs, readPacked tp.scratchBase tp.cEff w t.mem a =
          readPacked tp.scratchBase tp.cEff w s₀.mem a) ∧
        packLimbs tp.cEff (4 * tp.halfLimbs)
          (fun d => readPacked tp.scratchBase tp.cEff w t.mem (2 * tp.halfLimbs + d)) =
          prevP ^^^ (clmul uLimb zVal <<< (i * tp.cEff)) := by
  unfold triInnerClmulLoopProg
  dsimp only
  refine Memory.FramedTriple.iterate
    (fun k st t =>
      st = (k, zVal >>> (k * tp.cEff)) ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      (∀ a < 2 * tp.halfLimbs, readPacked tp.scratchBase tp.cEff w t.mem a =
        readPacked tp.scratchBase tp.cEff w s₀.mem a) ∧
      packLimbs tp.cEff (4 * tp.halfLimbs)
        (fun d => readPacked tp.scratchBase tp.cEff w t.mem (2 * tp.halfLimbs + d)) =
        prevP ^^^ (clmul uLimb (truncLimbs tp.cEff k zVal) <<< (i * tp.cEff)))
    ⟨by simp, rfl, hwf₀, fun _ _ => rfl, by simp [hprod₀]⟩
    (fun k hk st t ⟨hst, hfr_t, hwf_t, hacc_t, hprod_t⟩ hmod => by
      subst hst
      have htab_t : ClmulTabRep tp.clmulBase tp.bTri w t.mem :=
        htab₀.congr hw_pos fun a h1 h2 =>
          hmod.2 a (lt_of_lt_of_le h2 hfr_c) (by
            rcases hdisj with hd | hd <;> simp only [triScratchSet, Set.mem_Ico] <;> omega)
      have hpre : TriInnerClmulPre w (((tp, 2 ^ tp.cEff - 1), (i, uLimb)),
          (k, zVal >>> (k * tp.cEff))) t :=
        ⟨hw_eq, hw_pos, hc_pos, hc_le, h2b_lt, rfl, hi, hk, hu,
          hz_fit.of_le (Nat.shiftRight_le _ _), hfit6, hfr_t ▸ hfr_c, hfit_c,
          hfr_t ▸ hfr_sc, hfit_sc⟩
      refine ⟨hsafe k hk _ t hpre, triInnerClmulStep_core hw_eq hw_pos hc_le h2b_lt hi hk hu
        htab_t (hfr_t ▸ hfr_c) (hfr_t ▸ hfr_sc) hwf_t hfr_t hacc_t hprod_t⟩)
    (fun _ t ⟨_, hfr_t, hwf_t, hacc_t, hprod_t⟩ _ =>
      ⟨hfr_t, hwf_t, hacc_t, by rwa [truncLimbs_of_lt hz_lt] at hprod_t⟩)

private def triOuterClmulStepProg : ((TrinomialEvalParams × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (((tp, maskC), zVal), i) => do
    let uLimb ← readPackedGenProg (((tp.scratchBase, 0), (tp.cEff, tp.w)), i)
    let _ ← triInnerClmulLoopProg ((((tp, maskC), (i, uLimb)), (0, zVal)), 2 * tp.halfLimbs)
    pure (i + 1)

private def TriOuterClmulPre (w : ℕ) : ((TrinomialEvalParams × ℕ) × ℕ) × ℕ → Memory.State → Prop
  | (((tp, maskC), zVal), i), s =>
    tp.w = w ∧ 0 < w ∧ 0 < tp.cEff ∧ tp.cEff ≤ tp.bTri ∧ 2 * tp.bTri < w ∧
    maskC = 2 ^ tp.cEff - 1 ∧ i < 2 * tp.halfLimbs ∧ Fits w zVal ∧
    zVal < 2 ^ (2 * tp.halfLimbs * tp.cEff) ∧ Fits w (6 * tp.halfLimbs) ∧
    ClmulTabRep tp.clmulBase tp.bTri w s.mem ∧
    tp.clmulBase + packedWords (2 ^ (2 * tp.bTri)) (2 * tp.bTri) w ≤ s.frontier ∧
    Fits w (tp.clmulBase + packedWords (2 ^ (2 * tp.bTri)) (2 * tp.bTri) w) ∧
    tp.scratchBase + packedWords (6 * tp.halfLimbs) tp.cEff w ≤ s.frontier ∧
    Fits w (tp.scratchBase + packedWords (6 * tp.halfLimbs) tp.cEff w) ∧
    (tp.clmulBase + packedWords (2 ^ (2 * tp.bTri)) (2 * tp.bTri) w ≤ tp.scratchBase ∨
      tp.scratchBase + packedWords (6 * tp.halfLimbs) tp.cEff w ≤ tp.clmulBase)

private theorem realizes_triOuterClmulStep :
    Realizes .exact triOuterClmulStepProg
      (WordEncoding.encode (α := ((TrinomialEvalParams × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      TriOuterClmulPre (fun _ _ => 0) := by
  realize [realizes_readPackedGen, realizes_triInnerClmulLoop]
  all_goals (
    rcases d with ⟨⟨⟨tp, maskC⟩, zVal⟩, i⟩
    obtain ⟨hw_eq, hw_pos, hc_pos, hc_le, h2b_lt, hmc, hi, hz_fit, hz_lt, hfit6,
      htab, hfr_c, hfit_c, hfr_sc, hfit_sc, hdisj⟩ := h
    subst hw_eq hmc
    have hc_lt : tp.cEff < tp.w := by omega
    have hfi1 : Fits tp.w (i + 1) := hfit6.of_le (by omega)
    have hfit_sc0 :
        Fits tp.w (tp.scratchBase + 0 + packedWords (6 * tp.halfLimbs) tp.cEff tp.w) := by
      simpa only [Nat.add_zero] using hfit_sc)
  all_goals first
    | exact ⟨6 * tp.halfLimbs, rfl, hw_pos, hc_lt.le, by omega, hfit_sc0⟩
    | exact hfit6.of_le (Nat.mul_le_mul_right tp.halfLimbs (show 2 ≤ 6 by decide))
    | exact hfi1
    | (dsimp only [readPackedGenProg]
       rw [clientResult_readPackedProg, Nat.add_zero, clientState_readPackedProg]
       exact (triInnerClmulLoop_core TriInnerClmulPre rfl hw_pos hc_pos hc_le h2b_lt hi
         (readPacked_lt _ _ _ _ _) hz_fit hz_lt htab hmem hfit6 hfr_c hfit_c hfr_sc hfit_sc
         hdisj rfl fun _ _ _ _ hpre => hpre).1)

private def triOuterClmulLoopProg :
    (((TrinomialEvalParams × ℕ) × ℕ) × ℕ) × ℕ → Memory.Prog ℕ :=
  fun ((env, st₀), fuel) => iterate triOuterClmulStepProg env fuel st₀

private theorem realizes_triOuterClmulLoop :
    Realizes .exact triOuterClmulLoopProg
      (WordEncoding.encode (α := (((TrinomialEvalParams × ℕ) × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w ((env, st₀), fuel) s =>
        iterationSafe triOuterClmulStepProg TriOuterClmulPre w env fuel st₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ (WordEncoding.encode (α := (TrinomialEvalParams × ℕ) × ℕ))
    (WordEncoding.encode (α := ℕ)) realizes_triOuterClmulStep fun ⟨⟨_, _⟩, _⟩ _ => by
      dsimp only [triOuterClmulStepProg]
      rw [memoryCost_bind']
      unfold readPackedGenProg
      rw [memoryCost_readPackedProg]
      omega

private theorem packLimbs_zero_fn (c n : ℕ) : packLimbs c n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [packLimbs, ih]

private theorem triOuterClmulStep_core {w zVal accVal i : ℕ} {tp : TrinomialEvalParams}
    {s₀ t : Memory.State} (hw_eq : tp.w = w) (hw_pos : 0 < w) (hc_pos : 0 < tp.cEff)
    (hc_le : tp.cEff ≤ tp.bTri) (h2b_lt : 2 * tp.bTri < w) (hz_fit : Fits w zVal)
    (hz_lt : zVal < 2 ^ (2 * tp.halfLimbs * tp.cEff)) (hi : i < 2 * tp.halfLimbs)
    (htab_t : ClmulTabRep tp.clmulBase tp.bTri w t.mem) (hwf_t : Memory.WellFormed w t)
    (hfit6 : Fits w (6 * tp.halfLimbs))
    (hfr_c : tp.clmulBase + packedWords (2 ^ (2 * tp.bTri)) (2 * tp.bTri) w ≤ t.frontier)
    (hfit_c : Fits w (tp.clmulBase + packedWords (2 ^ (2 * tp.bTri)) (2 * tp.bTri) w))
    (hfr_sc : tp.scratchBase + packedWords (6 * tp.halfLimbs) tp.cEff w ≤ t.frontier)
    (hfit_sc : Fits w (tp.scratchBase + packedWords (6 * tp.halfLimbs) tp.cEff w))
    (hdisj : tp.clmulBase + packedWords (2 ^ (2 * tp.bTri)) (2 * tp.bTri) w ≤ tp.scratchBase ∨
      tp.scratchBase + packedWords (6 * tp.halfLimbs) tp.cEff w ≤ tp.clmulBase)
    (hfr_t : t.frontier = s₀.frontier)
    (hacc_t : ∀ a < 2 * tp.halfLimbs, readPacked tp.scratchBase tp.cEff w t.mem a =
      getLimb tp.cEff accVal a)
    (hprod_t : packLimbs tp.cEff (4 * tp.halfLimbs)
      (fun d => readPacked tp.scratchBase tp.cEff w t.mem (2 * tp.halfLimbs + d)) =
      clmul (truncLimbs tp.cEff i accVal) zVal) :
    Memory.FramedTriple w t (triOuterClmulStepProg (((tp, 2 ^ tp.cEff - 1), zVal), i))
      (2 + 14 * (2 * tp.halfLimbs)) (triScratchSet w tp) fun r t' =>
        r = i + 1 ∧ t'.frontier = s₀.frontier ∧ Memory.WellFormed w t' ∧
        (∀ a < 2 * tp.halfLimbs, readPacked tp.scratchBase tp.cEff w t'.mem a =
          getLimb tp.cEff accVal a) ∧
        packLimbs tp.cEff (4 * tp.halfLimbs)
          (fun d => readPacked tp.scratchBase tp.cEff w t'.mem (2 * tp.halfLimbs + d)) =
          clmul (truncLimbs tp.cEff (i + 1) accVal) zVal := by
  have hR := framedTriple_readPackedGen (N := 6 * tp.halfLimbs) (base := tp.scratchBase)
    (offset := 0) (k := tp.cEff) (idx := i) hw_pos (by omega)
    (by simpa only [Nat.add_zero] using hfr_sc)
  have hIn := (triInnerClmulLoop_core (prevP := clmul (truncLimbs tp.cEff i accVal) zVal)
    (fun _ _ _ => True) hw_eq hw_pos hc_pos hc_le h2b_lt hi (getLimb_lt tp.cEff accVal i)
    hz_fit hz_lt htab_t hwf_t hfit6 hfr_c hfit_c hfr_sc hfit_sc hdisj hprod_t
    fun _ _ _ _ _ => trivial).2
  unfold triOuterClmulStepProg
  dsimp only
  rw [hw_eq]
  refine hR.call_eq (c₂ := 14 * (2 * tp.halfLimbs)) (Set.empty_subset _) ?_
  rw [Nat.add_zero, hacc_t i hi]
  refine hIn.call (c₂ := 0) subset_rfl fun _ t₁ ⟨hfr₁, hwf₁, hacc₁, hprod₁⟩ _ => ?_
  refine Memory.FramedTriple.pure ⟨rfl, hfr₁.trans hfr_t, hwf₁,
    fun a ha => (hacc₁ a ha).trans (hacc_t a ha), ?_⟩
  rwa [clmul_truncLimbs_left_succ]

private theorem triOuterClmulLoop_core {w zVal accVal : ℕ} {tp : TrinomialEvalParams}
    {s₀ : Memory.State}
    (safe : ℕ → ((TrinomialEvalParams × ℕ) × ℕ) × ℕ → Memory.State → Prop)
    (hw_eq : tp.w = w) (hw_pos : 0 < w) (hc_pos : 0 < tp.cEff) (hc_le : tp.cEff ≤ tp.bTri)
    (h2b_lt : 2 * tp.bTri < w) (hz_fit : Fits w zVal)
    (hz_lt : zVal < 2 ^ (2 * tp.halfLimbs * tp.cEff))
    (hacc_lt : accVal < 2 ^ (2 * tp.halfLimbs * tp.cEff))
    (htab₀ : ClmulTabRep tp.clmulBase tp.bTri w s₀.mem) (hwf₀ : Memory.WellFormed w s₀)
    (hfit6 : Fits w (6 * tp.halfLimbs))
    (hfr_c : tp.clmulBase + packedWords (2 ^ (2 * tp.bTri)) (2 * tp.bTri) w ≤ s₀.frontier)
    (hfit_c : Fits w (tp.clmulBase + packedWords (2 ^ (2 * tp.bTri)) (2 * tp.bTri) w))
    (hfr_sc : tp.scratchBase + packedWords (6 * tp.halfLimbs) tp.cEff w ≤ s₀.frontier)
    (hfit_sc : Fits w (tp.scratchBase + packedWords (6 * tp.halfLimbs) tp.cEff w))
    (hdisj : tp.clmulBase + packedWords (2 ^ (2 * tp.bTri)) (2 * tp.bTri) w ≤ tp.scratchBase ∨
      tp.scratchBase + packedWords (6 * tp.halfLimbs) tp.cEff w ≤ tp.clmulBase)
    (hacc₀ : ∀ m < 2 * tp.halfLimbs, readPacked tp.scratchBase tp.cEff w s₀.mem m =
      getLimb tp.cEff accVal m)
    (hzero₀ : ∀ d < 4 * tp.halfLimbs, readPacked tp.scratchBase tp.cEff w s₀.mem
      (2 * tp.halfLimbs + d) = 0)
    (hsafe : ∀ i < 2 * tp.halfLimbs, ∀ t,
      TriOuterClmulPre w (((tp, 2 ^ tp.cEff - 1), zVal), i) t →
      safe w (((tp, 2 ^ tp.cEff - 1), zVal), i) t) :
    iterationSafe triOuterClmulStepProg safe w ((tp, 2 ^ tp.cEff - 1), zVal)
      (2 * tp.halfLimbs) 0 s₀ ∧
    Memory.FramedTriple w s₀
      (triOuterClmulLoopProg ((((tp, 2 ^ tp.cEff - 1), zVal), 0), 2 * tp.halfLimbs))
      ((2 + 14 * (2 * tp.halfLimbs)) * (2 * tp.halfLimbs)) (triScratchSet w tp) fun _ t =>
        t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
        ∀ d < 4 * tp.halfLimbs, readPacked tp.scratchBase tp.cEff w t.mem (2 * tp.halfLimbs + d) =
          getLimb tp.cEff (clmul accVal zVal) d := by
  unfold triOuterClmulLoopProg
  dsimp only
  refine Memory.FramedTriple.iterate
    (fun i st t =>
      st = i ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      (∀ a < 2 * tp.halfLimbs,
        readPacked tp.scratchBase tp.cEff w t.mem a = getLimb tp.cEff accVal a) ∧
      packLimbs tp.cEff (4 * tp.halfLimbs)
        (fun d => readPacked tp.scratchBase tp.cEff w t.mem (2 * tp.halfLimbs + d)) =
        clmul (truncLimbs tp.cEff i accVal) zVal)
    ⟨rfl, rfl, hwf₀, hacc₀, by
      rw [packLimbs_congr fun d hd => hzero₀ d hd, packLimbs_zero_fn]
      simp⟩
    (fun i hi st t ⟨hst, hfr_t, hwf_t, hacc_t, hprod_t⟩ hmod => by
      subst st
      have htab_t : ClmulTabRep tp.clmulBase tp.bTri w t.mem :=
        htab₀.congr hw_pos fun a h1 h2 =>
          hmod.2 a (lt_of_lt_of_le h2 hfr_c) (by
            rcases hdisj with hd | hd <;> simp only [triScratchSet, Set.mem_Ico] <;> omega)
      have hpre : TriOuterClmulPre w (((tp, 2 ^ tp.cEff - 1), zVal), i) t :=
        ⟨hw_eq, hw_pos, hc_pos, hc_le, h2b_lt, rfl, hi, hz_fit, hz_lt, hfit6, htab_t,
          hfr_t ▸ hfr_c, hfit_c, hfr_t ▸ hfr_sc, hfit_sc, hdisj⟩
      exact ⟨hsafe i hi t hpre, triOuterClmulStep_core hw_eq hw_pos hc_pos hc_le h2b_lt hz_fit
        hz_lt hi htab_t hwf_t hfit6 (hfr_t ▸ hfr_c) hfit_c (hfr_t ▸ hfr_sc) hfit_sc hdisj hfr_t
        hacc_t hprod_t⟩)
    (fun _ t ⟨_, hfr_t, hwf_t, _, hprod_t⟩ _ => by
      rw [truncLimbs_of_lt hacc_lt] at hprod_t
      refine ⟨hfr_t, hwf_t, fun d hd => ?_⟩
      rw [← hprod_t, getLimb_packLimbs_of_lt _ hd (f := fun d =>
        readPacked tp.scratchBase tp.cEff w t.mem (2 * tp.halfLimbs + d))
        (readPacked_lt _ _ _ _ _)])

private def triReduceAddStepProg : (TrinomialEvalParams × ℕ) × ℕ → Memory.Prog ℕ
  | ((tp, coeffIdx), m) => do
    let seedBitPos := tp.seedBitOff + (coeffIdx * (2 * tp.halfLimbs) + m) * tp.cEff
    let seedLimb ← readBitsAtGenProg ⟨tp.streamBase, seedBitPos, tp.cEff, tp.w⟩
    let L₀ := tp.halfLimbs
    let p0 ← readPackedGenProg (((tp.scratchBase, 0), (tp.cEff, tp.w)), 2 * L₀ + m)
    if m < L₀ then do
      let p3 ← readPackedGenProg (((tp.scratchBase, 0), (tp.cEff, tp.w)), 5 * L₀ + m)
      let p2 ← readPackedGenProg (((tp.scratchBase, 0), (tp.cEff, tp.w)), 4 * L₀ + m)
      writePackedGenProg ((((tp.scratchBase, 0), (tp.cEff, tp.w)), m),
        ((p0 ^^^ p3) ^^^ p2) ^^^ seedLimb)
      pure (m + 1)
    else do
      let p1 ← readPackedGenProg (((tp.scratchBase, 0), (tp.cEff, tp.w)), 3 * L₀ + m)
      writePackedGenProg ((((tp.scratchBase, 0), (tp.cEff, tp.w)), m), (p0 ^^^ p1) ^^^ seedLimb)
      pure (m + 1)

private def TriReduceAddPre (w : ℕ) : (TrinomialEvalParams × ℕ) × ℕ → Memory.State → Prop
  | ((tp, coeffIdx), m), s =>
    ∃ totalBits t_step,
      TrinomialParamsValid w totalBits t_step tp s ∧ coeffIdx < tp.kDeg ∧ m < 2 * tp.halfLimbs

private theorem triReduceAdd_seedBitPos_lt {w totalBits t_step coeffIdx m : ℕ}
    {tp : TrinomialEvalParams} {s : Memory.State}
    (hvp : TrinomialParamsValid w totalBits t_step tp s) (hci : coeffIdx < tp.kDeg)
    (hm : m < 2 * tp.halfLimbs) :
    tp.seedBitOff + (coeffIdx * (2 * tp.halfLimbs) + m) * tp.cEff < totalBits := by
  have hdeg := hvp.two_mul_halfLimbs_mul_cEff
  have h1 : (coeffIdx * (2 * tp.halfLimbs) + m + 1) * tp.cEff ≤ tp.kDeg * (2 * 3 ^ t_step) := by
    calc (coeffIdx * (2 * tp.halfLimbs) + m + 1) * tp.cEff
        ≤ (coeffIdx * (2 * tp.halfLimbs) + 2 * tp.halfLimbs) * tp.cEff :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (coeffIdx + 1) * (2 * tp.halfLimbs * tp.cEff) := by ring
      _ ≤ tp.kDeg * (2 * tp.halfLimbs * tp.cEff) := Nat.mul_le_mul_right _ hci
      _ = tp.kDeg * (2 * 3 ^ t_step) := by rw [hdeg]
  have hc_pos := hvp.cEff_pos
  have hseed := hvp.seed_end_le
  rw [Nat.succ_mul] at h1
  omega

private theorem realizes_triReduceAddStep :
    Realizes .exact triReduceAddStepProg
      (WordEncoding.encode (α := (TrinomialEvalParams × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      TriReduceAddPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_readPackedGen, realizes_writePackedGen]
  all_goals (
    rcases d with ⟨⟨tp, coeffIdx⟩, m⟩
    obtain ⟨totalBits, t_step, hvp, hci, hm⟩ := h
    have hbp := triReduceAdd_seedBitPos_lt hvp hci hm
    have hw_eq := hvp.w_eq
    have hw_pos := hvp.w_pos
    have hc_le_w : tp.cEff ≤ w := hvp.cEff_lt_w.le
    have hpowc : Fits w (2 ^ tp.cEff) := Nat.pow_lt_pow_right Nat.one_lt_two hvp.cEff_lt_w
    have hfit6 := hvp.fits_six_halfLimbs
    have hfit_sc0 : Fits w (tp.scratchBase + 0 + packedWords (6 * tp.halfLimbs) tp.cEff w) := by
      simpa only [Nat.add_zero] using hvp.fits_scratch_end
    have hfit_tb := hvp.fits_totalBits
    have _ := hvp.fits_stream_end
    have _ := hvp.stream_le_frontier
    have hmul_le : coeffIdx * (2 * tp.halfLimbs) + m ≤
        (coeffIdx * (2 * tp.halfLimbs) + m) * tp.cEff := Nat.le_mul_of_pos_right _ hvp.cEff_pos
    subst hw_eq
    dsimp only at *)
  all_goals first
    | exact hfit6.of_le (by omega)
    | exact hfit_tb.of_le (by omega)
    | exact ⟨totalBits, rfl, hw_pos, hc_le_w, hbp, hvp.stream_le_frontier⟩
    | (try dsimp only [readPackedGenProg]
       simp only [clientResult_readPackedProg, clientResult_readBitsAtGenProg, Nat.add_zero]
       refine hpowc.of_le (le_of_lt ?_)
       repeat first
         | exact readPacked_lt _ _ _ _ _
         | exact readBitsAt_lt _ _ _ _ _
         | apply Nat.xor_lt_two_pow)
    | (refine triScratchPackedPre_simp hw_pos hc_le_w ?_ hvp.fits_scratch_end
       omega)

private def triReduceAddLoopProg : ((TrinomialEvalParams × ℕ) × ℕ) × ℕ → Memory.Prog ℕ :=
  fun ((env, st₀), fuel) => iterate triReduceAddStepProg env fuel st₀

private theorem realizes_triReduceAddLoop :
    Realizes .exact triReduceAddLoopProg
      (WordEncoding.encode (α := ((TrinomialEvalParams × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w ((env, st₀), fuel) s =>
        iterationSafe triReduceAddStepProg TriReduceAddPre w env fuel st₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ (WordEncoding.encode (α := TrinomialEvalParams × ℕ))
    (WordEncoding.encode (α := ℕ)) realizes_triReduceAddStep fun ⟨⟨_, _⟩, _⟩ _ => by
      dsimp only [triReduceAddStepProg]
      rw [memoryCost_bind', memoryCost_readBitsAtGenProg]
      omega

private theorem getLimb_reduceTrinomialCode_low_of_mul {t c L₀ P m : ℕ}
    (hmul : L₀ * c = 3 ^ t) (hm : m < L₀) :
    getLimb c (reduceTrinomialCode t P) m =
      (getLimb c P m ^^^ getLimb c P (3 * L₀ + m)) ^^^ getLimb c P (2 * L₀ + m) := by
  have h1 : 3 ^ t = L₀ * c := hmul.symm
  have h2 : 2 * 3 ^ t = (2 * L₀) * c := by
    rw [h1]
    ring
  have h3 : 3 * 3 ^ t = (3 * L₀) * c := by
    rw [h1]
    ring
  dsimp only [reduceTrinomialCode]
  rw [h3, h2, h1, getLimb_xor, getLimb_xor, getLimb_xor, getLimb_and_low (by omega : m < 2 * L₀),
    getLimb_shiftRight_mul, getLimb_and_low hm, getLimb_shiftRight_mul,
    getLimb_shiftLeft_mul_low c _ hm, Nat.xor_zero]

private theorem getLimb_reduceTrinomialCode_high_of_mul {t c L₀ P m : ℕ}
    (hmul : L₀ * c = 3 ^ t) (hm : m < L₀) :
    getLimb c (reduceTrinomialCode t P) (L₀ + m) =
      (getLimb c P (L₀ + m) ^^^ getLimb c P (4 * L₀ + m)) ^^^ getLimb c P (2 * L₀ + m) := by
  have h1 : 3 ^ t = L₀ * c := hmul.symm
  have h2 : 2 * 3 ^ t = (2 * L₀) * c := by
    rw [h1]
    ring
  have h3 : 3 * 3 ^ t = (3 * L₀) * c := by
    rw [h1]
    ring
  dsimp only [reduceTrinomialCode]
  rw [h3, h2, h1, getLimb_xor, getLimb_xor, getLimb_xor,
    getLimb_and_low (by omega : L₀ + m < 2 * L₀), getLimb_shiftRight_mul,
    getLimb_and_high c _ (Nat.le_add_right L₀ m), Nat.xor_zero, getLimb_shiftLeft_mul_add,
    getLimb_and_low hm, getLimb_shiftRight_mul, show 3 * L₀ + (L₀ + m) = 4 * L₀ + m by ring]

private theorem triReduceAddStep_write_ft {w m val PVal newAcc : ℕ}
    {tp : TrinomialEvalParams} {s₀ t : Memory.State}
    (hw_pos : 0 < w) (hc_le : tp.cEff ≤ w) (hm : m < 2 * tp.halfLimbs)
    (hwf : Memory.WellFormed w t) (hfr : t.frontier = s₀.frontier)
    (hfr_sc : tp.scratchBase + packedWords (6 * tp.halfLimbs) tp.cEff w ≤ t.frontier)
    (hprod : ∀ d < 4 * tp.halfLimbs, readPacked tp.scratchBase tp.cEff w t.mem
      (2 * tp.halfLimbs + d) = getLimb tp.cEff PVal d)
    (hacc : ∀ i < m, readPacked tp.scratchBase tp.cEff w t.mem i = getLimb tp.cEff newAcc i)
    (hval : val = getLimb tp.cEff newAcc m) :
    Memory.FramedTriple w t (do
      writePackedGenProg ((((tp.scratchBase, 0), (tp.cEff, w)), m), val)
      pure (m + 1)) 4 (triScratchSet w tp) fun r t' =>
        r = m + 1 ∧ t'.frontier = s₀.frontier ∧ Memory.WellFormed w t' ∧
        (∀ d < 4 * tp.halfLimbs, readPacked tp.scratchBase tp.cEff w t'.mem
          (2 * tp.halfLimbs + d) = getLimb tp.cEff PVal d) ∧
        ∀ i < m + 1, readPacked tp.scratchBase tp.cEff w t'.mem i = getLimb tp.cEff newAcc i := by
  have hW := framedTriple_writePackedGen (N := 6 * tp.halfLimbs) (base := tp.scratchBase)
    (offset := 0) (k := tp.cEff) (idx := m) (val := val) (S := triScratchSet w tp) hw_pos hc_le
    (by omega) hwf (by simpa only [Nat.add_zero] using hfr_sc)
    (by simpa only [Nat.add_zero] using Set.Subset.rfl)
  refine hW.call_eq (c₂ := 0) subset_rfl ?_
  refine Memory.FramedTriple.pure ⟨rfl, hfr,
    ⟨hwf.frontier_fits, writePacked_lt_two_pow hc_le hwf.mem_fits _ _⟩, fun d hd => ?_,
    fun i hi => ?_⟩
  · simp only [Nat.add_zero]
    rw [readPacked_writePacked_of_ne hw_pos _ (by omega), hprod d hd]
  · simp only [Nat.add_zero]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hi' | rfl
    · rw [readPacked_writePacked_of_ne hw_pos _ hi'.ne, hacc i hi']
    · rw [readPacked_writePacked_self _ _ _ _ _ (by
        rw [hval]
        exact getLimb_lt _ _ _), hval]

private theorem getLimb_eq_zero_of_lt_pow {c d P n : ℕ} (hP : P < 2 ^ (n * c)) (hd : n ≤ d) :
    getLimb c P d = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_getLimb, Nat.zero_testBit]
  have hlt : P < 2 ^ (d * c + k) :=
    hP.trans_le (Nat.pow_le_pow_right two_pos (by
      have := Nat.mul_le_mul_right c hd
      omega))
  rw [Nat.testBit_lt_two_pow hlt, Bool.and_false]

private theorem triReduceAddStep_high_limb_eq {t c L₀ P seed m : ℕ}
    (hmul : L₀ * c = 3 ^ t) (hP : P < 2 ^ (4 * L₀ * c)) (hge : ¬m < L₀) (hm : m < 2 * L₀) :
    (getLimb c P m ^^^ getLimb c P (L₀ + m)) ^^^ getLimb c seed m =
      getLimb c (reduceTrinomialCode t P ^^^ seed) m := by
  have hm' : m - L₀ < L₀ := by omega
  have heq := getLimb_reduceTrinomialCode_high_of_mul (P := P) hmul hm'
  have hz4 : getLimb c P (4 * L₀ + (m - L₀)) = 0 :=
    getLimb_eq_zero_of_lt_pow hP (by omega)
  rw [show L₀ + (m - L₀) = m by omega, hz4, Nat.xor_zero,
    show 2 * L₀ + (m - L₀) = L₀ + m by omega] at heq
  rw [getLimb_xor, heq]

private theorem triReduceAddStep_core {w totalBits t_step PVal newAcc m : ℕ}
    {tp : TrinomialEvalParams} {coeffIdx : Fin tp.kDeg} {s₀ t : Memory.State}
    (hvp : TrinomialParamsValid w totalBits t_step tp t) (hwf : Memory.WellFormed w t)
    (hfr : t.frontier = s₀.frontier) (hP_lt : PVal < 2 ^ (4 * tp.halfLimbs * tp.cEff))
    (hnew : newAcc = reduceTrinomialCode t_step PVal ^^^
      (extractTrinomialSeed tp.streamBase tp.seedBitOff tp.cEff tp.halfLimbs tp.kDeg t_step w
        hvp.two_mul_halfLimbs_mul_cEff t.mem coeffIdx).val)
    (hprod : ∀ d < 4 * tp.halfLimbs, readPacked tp.scratchBase tp.cEff w t.mem
      (2 * tp.halfLimbs + d) = getLimb tp.cEff PVal d)
    (hacc : ∀ i < m, readPacked tp.scratchBase tp.cEff w t.mem i = getLimb tp.cEff newAcc i)
    (hm : m < 2 * tp.halfLimbs) :
    Memory.FramedTriple w t (triReduceAddStepProg ((tp, coeffIdx.val), m)) 12 (triScratchSet w tp)
      fun r t' => r = m + 1 ∧ t'.frontier = s₀.frontier ∧ Memory.WellFormed w t' ∧
        (∀ d < 4 * tp.halfLimbs, readPacked tp.scratchBase tp.cEff w t'.mem
          (2 * tp.halfLimbs + d) = getLimb tp.cEff PVal d) ∧
        ∀ i < m + 1, readPacked tp.scratchBase tp.cEff w t'.mem i = getLimb tp.cEff newAcc i := by
  have hw_pos := hvp.w_pos
  have hc_le : tp.cEff ≤ w := hvp.cEff_lt_w.le
  set bp := tp.seedBitOff + (coeffIdx.val * (2 * tp.halfLimbs) + m) * tp.cEff
  have hseed_m : readBitsAt tp.streamBase bp tp.cEff w t.mem =
      getLimb tp.cEff (extractTrinomialSeed tp.streamBase tp.seedBitOff tp.cEff tp.halfLimbs tp.kDeg
        t_step w hvp.two_mul_halfLimbs_mul_cEff t.mem coeffIdx).val m :=
    (getLimb_packLimbs_of_lt tp.cEff hm
      (f := fun m => readBitsAt tp.streamBase
        (tp.seedBitOff + (coeffIdx.val * (2 * tp.halfLimbs) + m) * tp.cEff) tp.cEff w t.mem)
      (readBitsAt_lt _ _ tp.cEff _ _)).symm
  have hRb := readBitsAtGenProg_framedTriple (a := ⟨tp.streamBase, bp, tp.cEff, tp.w⟩)
    hvp.w_eq hw_pos (triReduceAdd_seedBitPos_lt hvp coeffIdx.isLt hm) hvp.stream_le_frontier
  have hRp0 := framedTriple_readPackedGen (N := 6 * tp.halfLimbs) (base := tp.scratchBase)
    (offset := 0) (k := tp.cEff) (idx := 2 * tp.halfLimbs + m) hw_pos (by omega)
    (by simpa only [Nat.add_zero] using hvp.scratch_le_frontier)
  unfold triReduceAddStepProg
  dsimp only
  rw [hvp.w_eq]
  rw [hvp.w_eq] at hRb
  dsimp only [bp] at hRb
  refine hRb.call_eq (c₂ := 10) (Set.empty_subset _) ?_
  refine hRp0.call_eq (c₂ := 8) (Set.empty_subset _) ?_
  split_ifs with hm_low
  · have hRp3 := framedTriple_readPackedGen (N := 6 * tp.halfLimbs) (base := tp.scratchBase)
      (offset := 0) (k := tp.cEff) (idx := 5 * tp.halfLimbs + m) hw_pos (by omega)
      (by simpa only [Nat.add_zero] using hvp.scratch_le_frontier)
    have hRp2 := framedTriple_readPackedGen (N := 6 * tp.halfLimbs) (base := tp.scratchBase)
      (offset := 0) (k := tp.cEff) (idx := 4 * tp.halfLimbs + m) hw_pos (by omega)
      (by simpa only [Nat.add_zero] using hvp.scratch_le_frontier)
    refine hRp3.call_eq (c₂ := 6) (Set.empty_subset _) (hRp2.call_eq (c₂ := 4) (Set.empty_subset _)
      (triReduceAddStep_write_ft hw_pos hc_le hm hwf hfr hvp.scratch_le_frontier
        hprod hacc ?_))
    simp only [Nat.add_zero]
    rw [hprod m (by omega),
      show 5 * tp.halfLimbs + m = 2 * tp.halfLimbs + (3 * tp.halfLimbs + m) by ring,
      hprod _ (by omega),
      show 4 * tp.halfLimbs + m = 2 * tp.halfLimbs + (2 * tp.halfLimbs + m) by ring,
      hprod _ (by omega), hnew, getLimb_xor, getLimb_reduceTrinomialCode_low_of_mul
      hvp.halfLimbs_mul_cEff hm_low, hseed_m]
  · have hRp1 := framedTriple_readPackedGen (N := 6 * tp.halfLimbs) (base := tp.scratchBase)
      (offset := 0) (k := tp.cEff) (idx := 3 * tp.halfLimbs + m) hw_pos (by omega)
      (by simpa only [Nat.add_zero] using hvp.scratch_le_frontier)
    refine (hRp1.call_eq (c₂ := 4) (Set.empty_subset _) ?_).mono (by omega) fun _ _ h => h
    refine triReduceAddStep_write_ft hw_pos hc_le hm hwf hfr hvp.scratch_le_frontier
      hprod hacc ?_
    simp only [Nat.add_zero]
    rw [hprod m (by omega),
      show 3 * tp.halfLimbs + m = 2 * tp.halfLimbs + (tp.halfLimbs + m) by ring,
      hprod _ (by omega), hnew, hseed_m]
    exact triReduceAddStep_high_limb_eq hvp.halfLimbs_mul_cEff hP_lt hm_low hm

private theorem triReduceAddLoop_core {w totalBits t_step PVal : ℕ} {tp : TrinomialEvalParams}
    {coeffIdx : Fin tp.kDeg} {s₀ : Memory.State}
    (safe : ℕ → (TrinomialEvalParams × ℕ) × ℕ → Memory.State → Prop)
    (hvp : TrinomialParamsValid w totalBits t_step tp s₀) (hwf₀ : Memory.WellFormed w s₀)
    (hP_lt : PVal < 2 ^ (4 * tp.halfLimbs * tp.cEff))
    (hprod₀ : ∀ d < 4 * tp.halfLimbs, readPacked tp.scratchBase tp.cEff w s₀.mem
      (2 * tp.halfLimbs + d) = getLimb tp.cEff PVal d)
    (hsafe : ∀ m < 2 * tp.halfLimbs, ∀ t,
      TriReduceAddPre w ((tp, coeffIdx.val), m) t → safe w ((tp, coeffIdx.val), m) t) :
    let θ := extractTrinomialSeed tp.streamBase tp.seedBitOff tp.cEff tp.halfLimbs tp.kDeg
      t_step w hvp.two_mul_halfLimbs_mul_cEff s₀.mem
    let newAcc := reduceTrinomialCode t_step PVal ^^^ (θ coeffIdx).val
    iterationSafe triReduceAddStepProg safe w (tp, coeffIdx.val) (2 * tp.halfLimbs) 0 s₀ ∧
    Memory.FramedTriple w s₀ (triReduceAddLoopProg (((tp, coeffIdx.val), 0), 2 * tp.halfLimbs))
      (12 * (2 * tp.halfLimbs)) (triScratchSet w tp) fun _ t =>
        t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
        ∀ i < 2 * tp.halfLimbs, readPacked tp.scratchBase tp.cEff w t.mem i =
          getLimb tp.cEff newAcc i := by
  intro θ newAcc
  unfold triReduceAddLoopProg
  dsimp only
  exact Memory.FramedTriple.iterate
    (fun m st t => st = m ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      (∀ d < 4 * tp.halfLimbs, readPacked tp.scratchBase tp.cEff w t.mem (2 * tp.halfLimbs + d) =
        getLimb tp.cEff PVal d) ∧
      ∀ i < m, readPacked tp.scratchBase tp.cEff w t.mem i = getLimb tp.cEff newAcc i)
    ⟨rfl, rfl, hwf₀, hprod₀, fun _ hi => by omega⟩
    (fun m hm st t ⟨hst, hfr_t, hwf_t, hprod_t, hacc_t⟩ hmod => by
      subst st
      have hvp_t := hvp.with_frontier hfr_t
      have hθ_t : extractTrinomialSeed tp.streamBase tp.seedBitOff tp.cEff tp.halfLimbs tp.kDeg
          t_step w hvp.two_mul_halfLimbs_mul_cEff t.mem = θ :=
        extractTrinomialSeed_of_modifies hvp hvp.two_mul_halfLimbs_mul_cEff hmod
      exact ⟨hsafe m hm t ⟨totalBits, t_step, hvp_t, coeffIdx.isLt, hm⟩,
        triReduceAddStep_core hvp_t hwf_t hfr_t hP_lt (by rw [hθ_t]) hprod_t hacc_t hm⟩)
    (fun _ t ⟨_, hfr_t, hwf_t, _, hacc_t⟩ _ => ⟨hfr_t, hwf_t, hacc_t⟩)

private def triHornerStepProg : ((TrinomialEvalParams × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (((tp, maskC), zVal), j) => do
    let _ ← readPackedGenProg (((tp.scratchBase, 0), (tp.cEff, tp.w)), 0)
    let _ ← clearScratchLoopProg (((tp, 2 * tp.halfLimbs), 0), 4 * tp.halfLimbs)
    let _ ← triOuterClmulLoopProg ((((tp, maskC), zVal), 0), 2 * tp.halfLimbs)
    let coeffIdx := tp.kDeg - 1 - j
    let _ ← triReduceAddLoopProg (((tp, coeffIdx), 0), 2 * tp.halfLimbs)
    pure (j + 1)

private def TriHornerStepPre (w : ℕ) : ((TrinomialEvalParams × ℕ) × ℕ) × ℕ → Memory.State → Prop
  | (((tp, maskC), zVal), j), s =>
    ∃ totalBits t_step accVal,
      TrinomialParamsValid w totalBits t_step tp s ∧
      ClmulTabRep tp.clmulBase tp.bTri w s.mem ∧
      maskC = 2 ^ tp.cEff - 1 ∧ j < tp.kDeg ∧ Fits w zVal ∧
      zVal < 2 ^ (2 * 3 ^ t_step) ∧ accVal < 2 ^ (2 * 3 ^ t_step) ∧
      ∀ m < 2 * tp.halfLimbs, readPacked tp.scratchBase tp.cEff w s.mem m =
        getLimb tp.cEff accVal m

private theorem realizes_triHornerStep :
    Realizes .exact triHornerStepProg
      (WordEncoding.encode (α := ((TrinomialEvalParams × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      TriHornerStepPre (fun _ _ => 0) := by
  realize [realizes_readPackedGen, realizes_clearScratchLoop, realizes_triOuterClmulLoop,
    realizes_triReduceAddLoop]
  all_goals (
    rcases d with ⟨⟨⟨tp, maskC⟩, zVal⟩, j⟩
    obtain ⟨totalBits, t_step, accVal, hvp, htab, hmc, hj, hz_fit, hz_deg, hacc_deg, hacc⟩ := h
    subst hmc
    have hc_le : tp.cEff ≤ w := hvp.cEff_lt_w.le
    have hfit_sc0 :
        Fits w (tp.scratchBase + 0 + packedWords (6 * tp.halfLimbs) tp.cEff w) := by
      simpa only [Nat.add_zero] using hvp.fits_scratch_end
    have hclr := clearScratchRange_core (w := w) (off := 2 * tp.halfLimbs)
      (cnt := 4 * tp.halfLimbs) (tp := tp) (s₀ := s) ClearScratchLimbPre hvp.w_eq hvp.w_pos
      hc_le hmem (by omega) hvp.fits_six_halfLimbs hvp.scratch_le_frontier hvp.fits_scratch_end
      fun _ _ _ hpre => hpre
    obtain ⟨_, _, hmod₁, ⟨_, hfr₁, hwf₁, hz₁, hkeep₁⟩⟩ :=
      framedTriple_iff_realization.mp hclr.2
    have hvp₁ := hvp.with_frontier hfr₁
    have htab₁ : ClmulTabRep tp.clmulBase tp.bTri w ((Memory.spec 0).clientState s _).mem :=
      hvp.clmulTabRep_of_modifies htab hmod₁
    have hacc₁ : ∀ m < 2 * tp.halfLimbs,
        readPacked tp.scratchBase tp.cEff w ((Memory.spec 0).clientState s _).mem m =
          getLimb tp.cEff accVal m := fun m hm => (hkeep₁ m hm).trans (hacc m hm)
    have hout := triOuterClmulLoop_core (s₀ := (Memory.spec 0).clientState s _)
      TriOuterClmulPre hvp₁.w_eq hvp.w_pos hvp.cEff_pos hvp.cEff_le_bTri hvp.two_bTri_lt_w hz_fit
      (hvp.two_mul_halfLimbs_mul_cEff.symm ▸ hz_deg)
      (hvp.two_mul_halfLimbs_mul_cEff.symm ▸ hacc_deg) htab₁ hwf₁ hvp.fits_six_halfLimbs
      hvp₁.clmul_le_frontier hvp₁.fits_clmul_end hvp₁.scratch_le_frontier hvp₁.fits_scratch_end
      hvp.clmul_disjoint_scratch hacc₁ hz₁ fun _ _ _ hpre => hpre
    obtain ⟨_, _, _, ⟨hfr₂, hwf₂, hprod₂⟩⟩ := framedTriple_iff_realization.mp hout.2
    have hvp₂ := hvp₁.with_frontier hfr₂
    have hP_lt : clmul accVal zVal < 2 ^ (4 * tp.halfLimbs * tp.cEff) := by
      rw [show 4 * tp.halfLimbs * tp.cEff = 2 * (2 * tp.halfLimbs * tp.cEff) by ring]
      exact clmul_lt_two_pow_two_mul (hvp.two_mul_halfLimbs_mul_cEff.symm ▸ hacc_deg)
        (hvp.two_mul_halfLimbs_mul_cEff.symm ▸ hz_deg)
    have hw_eq := hvp.w_eq
    have hw_pos := hvp.w_pos
    have hL0 := hvp.halfLimbs_pos
    have hfit6 := hvp.fits_six_halfLimbs
    have hfj1 : Fits w (j + 1) := hvp.fits_kDeg.of_le (by omega)
    subst hw_eq)
  all_goals first
    | exact ⟨6 * tp.halfLimbs, rfl, hw_pos, hc_le, by omega, hfit_sc0⟩
    | exact hfit6.of_le (Nat.mul_le_mul_right tp.halfLimbs (show 2 ≤ 6 by decide))
    | exact hfit6.of_le (Nat.mul_le_mul_right tp.halfLimbs (show 4 ≤ 6 by decide))
    | exact hfj1
    | exact Nat.zero_lt_of_lt hj
    | exact Nat.le_sub_one_of_lt hj
    | (dsimp only [readPackedGenProg]
       rw [clientState_readPackedProg]
       exact hclr.1)
    | (dsimp only [readPackedGenProg]
       rw [clientState_readPackedProg]
       exact hout.1)
    | (dsimp only [readPackedGenProg]
       rw [clientState_readPackedProg]
       exact (triReduceAddLoop_core (coeffIdx := ⟨tp.kDeg - 1 - j, by omega⟩)
         TriReduceAddPre hvp₂ hwf₂ hP_lt hprod₂ fun _ _ _ hpre => hpre).1)

private def triHornerLoopProg : (((TrinomialEvalParams × ℕ) × ℕ) × ℕ) × ℕ → Memory.Prog ℕ :=
  fun ((env, st₀), fuel) => iterate triHornerStepProg env fuel st₀

private theorem realizes_triHornerLoop :
    Realizes .exact triHornerLoopProg
      (WordEncoding.encode (α := (((TrinomialEvalParams × ℕ) × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w ((env, st₀), fuel) s =>
        iterationSafe triHornerStepProg TriHornerStepPre w env fuel st₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ (WordEncoding.encode (α := (TrinomialEvalParams × ℕ) × ℕ))
    (WordEncoding.encode (α := ℕ)) realizes_triHornerStep fun ⟨⟨_, _⟩, _⟩ _ => by
      dsimp only [triHornerStepProg]
      rw [memoryCost_bind']
      unfold readPackedGenProg
      rw [memoryCost_readPackedProg]
      omega

private theorem triHornerStep_core {w totalBits t_step zVal accVal j : ℕ}
    {tp : TrinomialEvalParams} {s₀ : Memory.State}
    (hvp : TrinomialParamsValid w totalBits t_step tp s₀) (hwf₀ : Memory.WellFormed w s₀)
    (htab₀ : ClmulTabRep tp.clmulBase tp.bTri w s₀.mem) (hj : j < tp.kDeg)
    (hz_fit : Fits w zVal) (hz_lt : zVal < 2 ^ (2 * tp.halfLimbs * tp.cEff))
    (hacc_lt : accVal < 2 ^ (2 * tp.halfLimbs * tp.cEff))
    (hacc₀ : ∀ m < 2 * tp.halfLimbs, readPacked tp.scratchBase tp.cEff w s₀.mem m =
      getLimb tp.cEff accVal m) :
    let θ := extractTrinomialSeed tp.streamBase tp.seedBitOff tp.cEff tp.halfLimbs tp.kDeg
      t_step w hvp.two_mul_halfLimbs_mul_cEff s₀.mem
    let newAcc := reduceTrinomialCode t_step (clmul accVal zVal) ^^^
      (θ ⟨tp.kDeg - 1 - j, by omega⟩).val
    Memory.FramedTriple w s₀ (triHornerStepProg (((tp, 2 ^ tp.cEff - 1), zVal), j))
      (2 + 4 * (4 * tp.halfLimbs) + (2 + 14 * (2 * tp.halfLimbs)) * (2 * tp.halfLimbs) +
        12 * (2 * tp.halfLimbs)) (triScratchSet w tp) fun r t =>
        r = j + 1 ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
        ∀ m < 2 * tp.halfLimbs, readPacked tp.scratchBase tp.cEff w t.mem m =
          getLimb tp.cEff newAcc m := by
  intro θ newAcc
  have hw_pos := hvp.w_pos
  have hL0 := hvp.halfLimbs_pos
  have hc_le : tp.cEff ≤ w := hvp.cEff_lt_w.le
  have hR0 := framedTriple_readPackedGen (N := 6 * tp.halfLimbs) (base := tp.scratchBase)
    (offset := 0) (k := tp.cEff) (idx := 0) hw_pos (by omega)
    (by simpa only [Nat.add_zero] using hvp.scratch_le_frontier)
  have hClr := (clearScratchRange_core (off := 2 * tp.halfLimbs) (cnt := 4 * tp.halfLimbs)
    (fun _ _ _ => True) hvp.w_eq hw_pos hc_le hwf₀ (by omega) hvp.fits_six_halfLimbs
    hvp.scratch_le_frontier hvp.fits_scratch_end fun _ _ _ _ => trivial).2
  unfold triHornerStepProg
  dsimp only
  rw [hvp.w_eq, show 2 + 4 * (4 * tp.halfLimbs) +
      (2 + 14 * (2 * tp.halfLimbs)) * (2 * tp.halfLimbs) + 12 * (2 * tp.halfLimbs) =
    2 + (4 * (4 * tp.halfLimbs) + ((2 + 14 * (2 * tp.halfLimbs)) * (2 * tp.halfLimbs) +
      12 * (2 * tp.halfLimbs))) by ring]
  refine hR0.call_eq (c₂ := 4 * (4 * tp.halfLimbs) +
    ((2 + 14 * (2 * tp.halfLimbs)) * (2 * tp.halfLimbs) + 12 * (2 * tp.halfLimbs)))
    (Set.empty_subset _) ?_
  refine hClr.call (c₂ := (2 + 14 * (2 * tp.halfLimbs)) * (2 * tp.halfLimbs) +
    12 * (2 * tp.halfLimbs)) subset_rfl fun _ s₁ ⟨_, hfr₁, hwf₁, hz₁, hkeep₁⟩ hmod₁ => ?_
  have hvp₁ := hvp.with_frontier hfr₁
  have htab₁ := hvp.clmulTabRep_of_modifies htab₀ hmod₁
  have hacc₁ : ∀ m < 2 * tp.halfLimbs, readPacked tp.scratchBase tp.cEff w s₁.mem m =
      getLimb tp.cEff accVal m := fun m hm => (hkeep₁ m hm).trans (hacc₀ m hm)
  have hOut := (triOuterClmulLoop_core (fun _ _ _ => True) hvp₁.w_eq hw_pos hvp₁.cEff_pos
    hvp₁.cEff_le_bTri hvp₁.two_bTri_lt_w hz_fit hz_lt hacc_lt htab₁
    hwf₁ hvp₁.fits_six_halfLimbs hvp₁.clmul_le_frontier hvp₁.fits_clmul_end
    hvp₁.scratch_le_frontier hvp₁.fits_scratch_end hvp₁.clmul_disjoint_scratch hacc₁ hz₁
    fun _ _ _ _ => trivial).2
  refine hOut.call (c₂ := 12 * (2 * tp.halfLimbs)) subset_rfl
    fun _ s₂ ⟨hfr₂, hwf₂, hprod₂⟩ hmod₂ => ?_
  have hvp₂ := hvp₁.with_frontier hfr₂
  have hθ₂ := (extractTrinomialSeed_of_modifies hvp₁ hvp.two_mul_halfLimbs_mul_cEff hmod₂).trans
    (extractTrinomialSeed_of_modifies hvp hvp.two_mul_halfLimbs_mul_cEff hmod₁)
  have hP_lt : clmul accVal zVal < 2 ^ (4 * tp.halfLimbs * tp.cEff) := by
    rw [show 4 * tp.halfLimbs * tp.cEff = 2 * (2 * tp.halfLimbs * tp.cEff) by ring]
    exact clmul_lt_two_pow_two_mul hacc_lt hz_lt
  have hRed := (triReduceAddLoop_core (fun _ _ _ => True) hvp₂ hwf₂ hP_lt
    (coeffIdx := ⟨tp.kDeg - 1 - j, by omega⟩) hprod₂ fun _ _ _ _ => trivial).2
  refine hRed.call (c₂ := 0) subset_rfl fun _ s₃ ⟨hfr₃, hwf₃, hacc₃⟩ _ => ?_
  refine Memory.FramedTriple.pure ⟨rfl, hfr₃.trans (hfr₂.trans hfr₁), hwf₃, fun m hm => ?_⟩
  rw [hacc₃ m hm, hθ₂]

private theorem triHornerStep_cost_le (L : ℕ) :
    2 + 4 * (4 * L) + (2 + 14 * (2 * L)) * (2 * L) + 12 * (2 * L) ≤
      2 + 30 * (2 * L) + 14 * (2 * L) ^ 2 := by
  have heq : 2 + 4 * (4 * L) + (2 + 14 * (2 * L)) * (2 * L) + 12 * (2 * L) =
      2 + 22 * (2 * L) + 14 * (2 * L) ^ 2 := by
    ring
  omega

private theorem val_equivFin_zero (t : ℕ) : (TrinomialField.equivFin t 0).val = 0 := by
  have h := TrinomialField.val_equivFin_add t 0 0
  rw [add_zero, Nat.xor_self] at h
  exact h

private theorem triHornerLoop_core {w totalBits t_step U : ℕ} {tp : TrinomialEvalParams}
    {z : Fin U} {s₀ : Memory.State}
    (safe : ℕ → ((TrinomialEvalParams × ℕ) × ℕ) × ℕ → Memory.State → Prop)
    (hvp : TrinomialParamsValid w totalBits t_step tp s₀) (hwf₀ : Memory.WellFormed w s₀)
    (htab₀ : ClmulTabRep tp.clmulBase tp.bTri w s₀.mem)
    (hz_fit : Fits w z.val) (hz_lt : z.val < 2 ^ (2 * 3 ^ t_step))
    (hz₀ : ∀ m < 2 * tp.halfLimbs, readPacked tp.scratchBase tp.cEff w s₀.mem m = 0)
    (hsafe : ∀ j < tp.kDeg, ∀ t,
      TriHornerStepPre w (((tp, 2 ^ tp.cEff - 1), z.val), j) t →
      safe w (((tp, 2 ^ tp.cEff - 1), z.val), j) t) :
    let θ := extractTrinomialSeed tp.streamBase tp.seedBitOff tp.cEff tp.halfLimbs tp.kDeg
      t_step w hvp.two_mul_halfLimbs_mul_cEff s₀.mem
    iterationSafe triHornerStepProg safe w ((tp, 2 ^ tp.cEff - 1), z.val) tp.kDeg 0 s₀ ∧
    Memory.FramedTriple w s₀
      (triHornerLoopProg ((((tp, 2 ^ tp.cEff - 1), z.val), 0), tp.kDeg))
      ((2 + 30 * (2 * tp.halfLimbs) + 14 * (2 * tp.halfLimbs) ^ 2) * tp.kDeg)
      (triScratchSet w tp) fun _ t =>
        t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
        ∀ m < 2 * tp.halfLimbs, readPacked tp.scratchBase tp.cEff w t.mem m =
          getLimb tp.cEff (trinomialPolyEval t_step tp.kDeg U θ z).val m := by
  intro θ
  let cField : Fin tp.kDeg → TrinomialField t_step :=
    fun j => (TrinomialField.equivFin t_step).symm (θ j)
  let xField : TrinomialField t_step := AdjoinRoot.mk (trinomial t_step) (polyOfCode z.val)
  unfold triHornerLoopProg
  dsimp only
  refine Memory.FramedTriple.iterate (safe := safe)
    (fun j st t => st = j ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      ∀ m < 2 * tp.halfLimbs, readPacked tp.scratchBase tp.cEff w t.mem m =
        getLimb tp.cEff
          (TrinomialField.equivFin t_step (hornerPrefix t_step tp.kDeg cField xField j)).val m)
    ⟨rfl, rfl, hwf₀, fun m hm => by
      simpa [hornerPrefix, val_equivFin_zero, getLimb_zero] using hz₀ m hm⟩
    (fun j hj st t ⟨hst, hfr_t, hwf_t, hacc_t⟩ hmod => ?_)
    (fun _ t ⟨_, hfr_t, hwf_t, hacc_t⟩ _ => ⟨hfr_t, hwf_t, fun m hm => by
      rw [hacc_t m hm, hornerPrefix_self_eq_polynomialHash]
      rfl⟩)
  subst st
  let acc := hornerPrefix t_step tp.kDeg cField xField j
  let accVal := (TrinomialField.equivFin t_step acc).val
  have hacc_deg : accVal < 2 ^ (2 * 3 ^ t_step) := (TrinomialField.equivFin t_step acc).isLt
  have hvp_t := hvp.with_frontier hfr_t
  have hθ_t := extractTrinomialSeed_of_modifies hvp hvp.two_mul_halfLimbs_mul_cEff hmod
  have hStep := (triHornerStep_core hvp_t hwf_t (hvp.clmulTabRep_of_modifies htab₀ hmod) hj
    hz_fit (hvp.two_mul_halfLimbs_mul_cEff.symm ▸ hz_lt)
    (hvp.two_mul_halfLimbs_mul_cEff.symm ▸ hacc_deg) hacc_t).mono
    (triHornerStep_cost_le tp.halfLimbs) fun _ _ h => h
  refine ⟨hsafe j hj t ⟨totalBits, t_step, accVal, hvp_t,
    hvp.clmulTabRep_of_modifies htab₀ hmod, rfl, hj, hz_fit, hz_lt, hacc_deg, hacc_t⟩,
    hStep.mono le_rfl fun _ t' ⟨hr, hfr', hwf', hacc'⟩ => ⟨hr, hfr'.trans hfr_t, hwf', ?_⟩⟩
  intro m hm
  have hseed : (θ (Fin.mk (tp.kDeg - 1 - j) (by omega))).val =
      (TrinomialField.equivFin t_step (cField (Fin.mk (tp.kDeg - 1 - j) (by omega)))).val :=
    (congrArg Fin.val ((TrinomialField.equivFin t_step).apply_symm_apply _)).symm
  rw [hacc' m hm, hθ_t, hseed, show reduceTrinomialCode t_step (clmul accVal z.val) =
      (TrinomialField.equivFin t_step (acc * xField)).val by
      rw [TrinomialField.val_equivFin_mul, TrinomialField.val_equivFin_mk_polyOfCode t_step hz_lt],
    ← TrinomialField.val_equivFin_add, hornerPrefix_succ_of_lt hj]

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
      (WordEncoding.encode (α := ℕ × ℕ))
      TriPackOutPre (fun _ _ => 0) := by
  realize [realizes_readPackedGen]
  all_goals (
    rcases d with ⟨tp, ⟨m, accOut⟩⟩
    obtain ⟨hw_eq, hw_pos, hc_lt, hs_lt, hm_lt, hfit6, hfit_deg, hacc_lt, hfr_sc, hfit_sc⟩ := h
    subst hw_eq
    dsimp only at *
    have hpows : Fits tp.w (2 ^ tp.sOut) := Nat.pow_lt_pow_right Nat.one_lt_two hs_lt
    have hmc_le : m * tp.cEff ≤ 2 * tp.halfLimbs * tp.cEff :=
      Nat.mul_le_mul_right _ hm_lt.le)
  all_goals first
    | exact hfit6.of_le (by omega)
    | exact hfit_deg.of_le hmc_le
    | (try rw [Nat.shiftLeft_eq, one_mul]
       exact Nat.pow_lt_pow_right Nat.one_lt_two hc_lt)
    | (try rw [Nat.shiftLeft_eq, one_mul]
       exact Nat.pow_lt_pow_right Nat.one_lt_two (lt_of_le_of_lt (Nat.sub_le tp.sOut _) hs_lt))
    | (try rw [Nat.shiftLeft_eq, one_mul]
       exact Nat.one_le_two_pow)
    | (try dsimp only [readPackedGenProg]
       try simp only [clientResult_readPackedProg, Nat.add_zero, Nat.shiftLeft_eq, one_mul]
       first
         | (refine LT.lt.trans ?_ hpows
            refine (Nat.mul_lt_mul_of_pos_right (Nat.and_two_pow_sub_one_lt _ _)
              (Nat.two_pow_pos _)).trans_le ?_
            rw [← pow_add]
            exact Nat.pow_le_pow_right two_pos (by omega))
         | (refine LT.lt.trans (Nat.xor_lt_two_pow hacc_lt ?_) hpows
            refine (Nat.mul_lt_mul_of_pos_right (Nat.and_two_pow_sub_one_lt _ _)
              (Nat.two_pow_pos _)).trans_le ?_
            rw [← pow_add]
            exact Nat.pow_le_pow_right two_pos (by omega)))
    | (refine triScratchPackedPre_simp hw_pos hc_lt.le ?_ hfit_sc
       omega)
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
      rw [memoryCost_bind']
      unfold readPackedGenProg
      rw [memoryCost_readPackedProg]
      omega

private theorem triPackOutStep_next_eq (c sOut m : ℕ) (f : ℕ → ℕ) :
    packLimbs c (m + 1) f &&& (2 ^ sOut - 1) =
      if m * c < sOut then
        (packLimbs c m f &&& (2 ^ sOut - 1)) ^^^
          ((f m &&& (2 ^ min c (sOut - m * c) - 1)) <<< (m * c))
      else packLimbs c m f &&& (2 ^ sOut - 1) := by
  rw [packLimbs_and_mask_succ]
  dsimp only [reducedOutMask, reducedOutShift]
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
      (2 * (2 * tp.halfLimbs)) ∅ fun r t =>
        r.2 = evalVal &&& (2 ^ tp.sOut - 1) ∧ t = s₀ := by
  let f := fun m => readPacked tp.scratchBase tp.cEff w s₀.mem m
  unfold triPackOutLoopProg
  dsimp only
  refine Memory.FramedTriple.iterate
    (fun m st t => st = (m, packLimbs tp.cEff m f &&& (2 ^ tp.sOut - 1)) ∧ t = s₀)
    ⟨by simp [packLimbs], rfl⟩
    (fun m hm st t ⟨hst, ht⟩ _ => by
      subst st
      subst t
      set curAcc := packLimbs tp.cEff m f &&& (2 ^ tp.sOut - 1)
      have hcur_lt : curAcc < 2 ^ tp.sOut := by
        dsimp only [curAcc]
        rw [Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_lt _ (Nat.two_pow_pos _)
      refine ⟨hsafe m hm _ ⟨hw_eq, hw_pos, hc_lt, hs_lt, hm, hfit6, hfit_deg, hcur_lt,
        hfr_sc, hfit_sc⟩, ?_⟩
      have hR := framedTriple_readPackedGen (N := 6 * tp.halfLimbs) (base := tp.scratchBase)
        (offset := 0) (k := tp.cEff) (idx := m) hw_pos (by omega)
        (by simpa only [Nat.add_zero] using hfr_sc)
      unfold triPackOutStepProg
      dsimp only
      rw [hw_eq]
      refine hR.call_eq (c₂ := 0) subset_rfl ?_
      rw [Nat.add_zero]
      have hnext := triPackOutStep_next_eq tp.cEff tp.sOut m f
      dsimp only [f, curAcc] at *
      split_ifs with hbs
      · simp only [hbs, ↓reduceIte, Nat.shiftLeft_eq] at hnext
        simp +zetaDelta only [pure_bind, Nat.shiftLeft_eq, one_mul, Nat.add_zero]
        split_ifs with htk
        · rw [Nat.min_eq_left htk.le] at hnext
          rw [← hnext]
          exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
        · rw [Nat.min_eq_right (not_lt.mp htk)] at hnext
          rw [← hnext]
          exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
      · simp only [hbs, ↓reduceIte] at hnext
        rw [← hnext]
        exact Memory.FramedTriple.pure ⟨rfl, rfl⟩)
    (fun r t ⟨hr, ht⟩ _ => by
      subst ht
      have hpk : packLimbs tp.cEff (2 * tp.halfLimbs) f = evalVal := by
        rw [packLimbs_congr heval, packLimbs_getLimb hc_pos (2 * tp.halfLimbs) heval_lt]
      rw [hr, hpk]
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
    let _ ← triHornerLoopProg ((((tp, maskC), zVal), 0), tp.kDeg)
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
  have hw_pos := hvp.w_pos
  have hc_lt := hvp.cEff_lt_w
  have hClr := (clearScratchRange_core (off := 0) (cnt := 2 * tp.halfLimbs)
    (fun _ _ _ => True) hvp.w_eq hw_pos hc_lt.le hwf₀ (by omega) hvp.fits_six_halfLimbs
    hvp.scratch_le_frontier hvp.fits_scratch_end fun _ _ _ _ => trivial).2
  unfold evalTrinomialGenProg
  dsimp only
  simp only [pure_bind, Nat.shiftLeft_eq, one_mul]
  refine (hClr.call (c₂ := (2 + 30 * (2 * tp.halfLimbs) + 14 * (2 * tp.halfLimbs) ^ 2) * tp.kDeg +
      2 * (2 * tp.halfLimbs)) subset_rfl
    fun _ s₁ ⟨_, hfr₁, hwf₁, hz₁, _⟩ hmod₁ => ?_).mono
    (by
      unfold trinomialEvalCost
      omega)
    fun _ _ h => h
  have hvp₁ := hvp.with_frontier hfr₁
  have htab₁ := hvp.clmulTabRep_of_modifies htab₀ hmod₁
  have hθ₁ := extractTrinomialSeed_of_modifies hvp hvp.two_mul_halfLimbs_mul_cEff hmod₁
  have hHor := (triHornerLoop_core (fun _ _ _ => True) hvp₁ hwf₁ htab₁
    hz_fit hz_deg
    (fun m hm => by simpa only [Nat.zero_add] using hz₁ m hm) fun _ _ _ _ => trivial).2
  refine hHor.call (c₂ := 2 * (2 * tp.halfLimbs)) subset_rfl
    fun _ s₂ ⟨hfr₂, hwf₂, heval₂⟩ hmod₂ => ?_
  have hvp₂ := hvp₁.with_frontier hfr₂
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
      (WordEncoding.encode (α := ℕ))
      EvalTrinomialPre (fun _ _ => 0) := by
  realize [realizes_clearScratchLoop, realizes_triHornerLoop, realizes_triPackOutLoop]
  all_goals (
    rcases d with ⟨tp, zVal⟩
    obtain ⟨totalBits, t_step, hvp, htab, hz_fit, hz_deg, hfit_deg⟩ := h
    have hw_pos := hvp.w_pos
    have hc_lt := hvp.cEff_lt_w
    have hL0 := hvp.halfLimbs_pos
    have hclr := clearScratchRange_core (off := 0) (cnt := 2 * tp.halfLimbs) ClearScratchLimbPre
      hvp.w_eq hw_pos hc_lt.le hmem (by omega) hvp.fits_six_halfLimbs hvp.scratch_le_frontier
      hvp.fits_scratch_end fun _ _ _ hpre => hpre
    obtain ⟨_, _, hmod₁, ⟨_, hfr₁, hwf₁, hz₁, _⟩⟩ := framedTriple_iff_realization.mp hclr.2
    have hvp₁ := hvp.with_frontier hfr₁
    have htab₁ : ClmulTabRep tp.clmulBase tp.bTri w ((Memory.spec 0).clientState s _).mem :=
      hvp.clmulTabRep_of_modifies htab hmod₁
    have hpowc : Fits w (2 ^ tp.cEff) := Nat.pow_lt_pow_right Nat.one_lt_two hc_lt)
  all_goals try rw [Nat.shiftLeft_eq, one_mul]
  all_goals first
    | exact hpowc
    | exact Nat.one_le_two_pow
    | exact hvp.fits_six_halfLimbs.of_le (Nat.mul_le_mul_right tp.halfLimbs (show 2 ≤ 6 by decide))
    | exact hclr.1
    | exact (triHornerLoop_core (z := (⟨zVal, Nat.lt_succ_self zVal⟩ : Fin (zVal + 1)))
        TriHornerStepPre hvp₁ hwf₁ htab₁ hz_fit hz_deg
        (fun m hm => by simpa only [Nat.zero_add] using hz₁ m hm)
        fun _ _ _ hpre => hpre).1
    | (have hhor := triHornerLoop_core (z := (⟨zVal, Nat.lt_succ_self zVal⟩ : Fin (zVal + 1)))
         TriHornerStepPre hvp₁ hwf₁ htab₁ hz_fit hz_deg
         (fun m hm => by simpa only [Nat.zero_add] using hz₁ m hm)
         fun _ _ _ hpre => hpre
       obtain ⟨_, _, _, ⟨hfr₂, _, heval₂⟩⟩ := framedTriple_iff_realization.mp hhor.2
       have hvp₂ := hvp₁.with_frontier hfr₂
       let θ₁ := extractTrinomialSeed tp.streamBase tp.seedBitOff tp.cEff tp.halfLimbs tp.kDeg
         t_step w hvp₁.two_mul_halfLimbs_mul_cEff ((Memory.spec 0).clientState s
           (clearScratchLoopProg (((tp, 0), 0), 2 * tp.halfLimbs))).mem
       have heval_lt : (trinomialPolyEval t_step tp.kDeg (zVal + 1) θ₁
           ⟨zVal, Nat.lt_succ_self zVal⟩).val < 2 ^ (2 * tp.halfLimbs * tp.cEff) := by
         rw [hvp.two_mul_halfLimbs_mul_cEff]
         exact (trinomialPolyEval _ _ _ _ _).isLt
       exact (triPackOutLoop_core (s₀ := _) TriPackOutPre hvp₂.w_eq hw_pos hvp.cEff_pos hc_lt
         hvp₂.sOut_lt_w hvp₂.fits_six_halfLimbs
         (by rw [hvp₂.two_mul_halfLimbs_mul_cEff]; exact hfit_deg)
         hvp₂.scratch_le_frontier hvp₂.fits_scratch_end heval_lt heval₂
         fun _ _ _ hpre => hpre).1)

/-! ## Section 4: Regime-switched router and bidirectional tree-coordinate routing -/

/-- Extract `P.RouterSeed ℓ` from `(streamBase, seedBitOff)` using Four-Russians parameter
`n_clmul`. -/
@[expose] def extractRouterSeed (P : TreeSchedule) (ℓ streamBase seedBitOff n_clmul w : ℕ)
    (mem : ℕ → ℕ) : P.RouterSeed ℓ :=
  if h : P.usesDoubleTabRouter ℓ then
    let c := FeistelPerm.childRouterChars P.epsInv
    let q := FeistelPerm.childRouterRep P.epsInv P.alphaInv
    let b := FeistelPerm.childRouterCharBits c (P.routerRightUniv ℓ)
    .doubleTab h (extractDoubleTabSeed streamBase seedBitOff c (2 * q * c) b
      (P.branchBits ℓ) w mem)
  else
    let t_step := trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ)
    .trinomial h (extractTrinomialSeed streamBase seedBitOff (effChunkBits n_clmul t_step)
      (effHalfLimbs n_clmul t_step) (2 * FeistelPerm.childRouterHalfInd (P.nHigh ℓ)) t_step w
      (two_mul_effHalfLimbs_mul_effChunkBits n_clmul t_step) mem)

/-- Extract `FeistelPerm.IdCompressorSeed (P.idBits ℓ) (P.idCompRightUniv ℓ)` from
`(streamBase, seedBitOff)`. -/
@[expose] def extractIdSeed (P : TreeSchedule) (ℓ streamBase seedBitOff n_clmul w : ℕ)
    (mem : ℕ → ℕ) : FeistelPerm.IdCompressorSeed (P.idBits ℓ) (P.idCompRightUniv ℓ) :=
  let t_step := trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ)
  extractTrinomialSeed streamBase seedBitOff (effChunkBits n_clmul t_step)
    (effHalfLimbs n_clmul t_step) 2 t_step w
    (two_mul_effHalfLimbs_mul_effChunkBits n_clmul t_step) mem

/-- Extract `P.NodeSeed ℓ` from `[nodeBitOff, nodeBitOff + P.nodeHashSeedBits ℓ)` in
`streamBase`. -/
@[expose] def extractNodeSeed (P : TreeSchedule) :
    ∀ (ℓ : ℕ), ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ) → P.NodeSeed ℓ
  | 0, streamBase, nodeBitOff, n_clmul, w, mem =>
    .top (extractRouterSeed P 0 streamBase nodeBitOff n_clmul w mem)
  | j + 1, streamBase, nodeBitOff, n_clmul, w, mem =>
    let idB := FeistelPerm.idCompressorSeedBits (P.idBits (j + 1)) (P.idCompRightUniv (j + 1))
    let idS := extractIdSeed P (j + 1) streamBase nodeBitOff n_clmul w mem
    if hlt : j + 1 < P.depth then
      .inner hlt idS (extractRouterSeed P (j + 1) streamBase (nodeBitOff + idB) n_clmul w mem)
    else
      .leaf hlt idS

private theorem routerSeedBitsEquiv_dt_eq (P : TreeSchedule) {ℓ : ℕ}
    (h : P.usesDoubleTabRouter ℓ) :
    P.routerSeedBits ℓ =
      FeistelPerm.childRouterChars P.epsInv *
        (2 * FeistelPerm.childRouterRep P.epsInv P.alphaInv *
          FeistelPerm.childRouterChars P.epsInv) *
        2 ^ FeistelPerm.childRouterCharBits (FeistelPerm.childRouterChars P.epsInv)
          (P.routerRightUniv ℓ) *
        FeistelPerm.childRouterCharBits (FeistelPerm.childRouterChars P.epsInv)
          (P.routerRightUniv ℓ) +
      (2 * FeistelPerm.childRouterRep P.epsInv P.alphaInv *
          FeistelPerm.childRouterChars P.epsInv) *
        2 ^ FeistelPerm.childRouterCharBits (FeistelPerm.childRouterChars P.epsInv)
          (P.routerRightUniv ℓ) *
        P.branchBits ℓ := by
  have hth : FeistelPerm.childRouterThreshold P.epsInv P.alphaInv ≤ P.nLow ℓ := h
  dsimp only [TreeSchedule.routerSeedBits]
  rw [ite_eq_left hth, FeistelPerm.childRouterSeedBits_eq]
  ring

private theorem routerSeedBitsEquiv_tri_eq (P : TreeSchedule) {ℓ : ℕ}
    (h : ¬P.usesDoubleTabRouter ℓ) :
    P.routerSeedBits ℓ =
      2 * FeistelPerm.childRouterHalfInd (P.nHigh ℓ) *
        (2 * 3 ^ trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ)) := by
  have hth : ¬FeistelPerm.childRouterThreshold P.epsInv P.alphaInv ≤ P.nLow ℓ := h
  dsimp only [TreeSchedule.routerSeedBits, trinomialDeg]
  rw [ite_eq_right hth]

/-- Canonical equivalence `(Fin (P.routerSeedBits ℓ) → Fin 2) ≃ P.RouterSeed ℓ`. -/
@[expose] def routerSeedBitsEquiv (P : TreeSchedule) (ℓ : ℕ) :
    (Fin (P.routerSeedBits ℓ) → Fin 2) ≃ P.RouterSeed ℓ :=
  if h : P.usesDoubleTabRouter ℓ then
    let c := FeistelPerm.childRouterChars P.epsInv
    let q := FeistelPerm.childRouterRep P.epsInv P.alphaInv
    let b := FeistelPerm.childRouterCharBits c (P.routerRightUniv ℓ)
    (Equiv.arrowCongr (finCongr (by
      have hth : FeistelPerm.childRouterThreshold P.epsInv P.alphaInv ≤ P.nLow ℓ := h
      dsimp only [TreeSchedule.routerSeedBits]
      rw [ite_eq_left hth, FeistelPerm.childRouterSeedBits_eq]
      ring)) (Equiv.refl (Fin 2))).trans
      ((doubleTabBitsEquiv c (2 * q * c) b (P.branchBits ℓ)).trans (P.routerSeedDoubleTabEquiv h))
  else
    (Equiv.arrowCongr (finCongr (by
      have hth : ¬FeistelPerm.childRouterThreshold P.epsInv P.alphaInv ≤ P.nLow ℓ := h
      dsimp only [TreeSchedule.routerSeedBits, trinomialDeg]
      rw [ite_eq_right hth])) (Equiv.refl (Fin 2))).trans
      ((trinomialBitsEquiv (2 * FeistelPerm.childRouterHalfInd (P.nHigh ℓ))
          (trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ))).trans
        (P.routerSeedTrinomialEquiv h))

private theorem arrowCongr_finCongr_extractBits {A B : ℕ} (h : A = B)
    (streamBase bitOff w : ℕ) (mem : ℕ → ℕ) :
    (Equiv.arrowCongr (finCongr h) (Equiv.refl (Fin 2)))
        (extractBits streamBase bitOff A w mem) =
      extractBits streamBase bitOff B w mem := by
  subst h
  rfl

theorem extractRouterSeed_eq_equiv (P : TreeSchedule) {ℓ streamBase seedBitOff n_clmul w : ℕ}
    (hcl : clmulChunkBits n_clmul ≤ w)
    (hb_dt : P.usesDoubleTabRouter ℓ →
      FeistelPerm.childRouterCharBits (FeistelPerm.childRouterChars P.epsInv)
        (P.routerRightUniv ℓ) ≤ w ∧ P.branchBits ℓ ≤ w)
    (mem : ℕ → ℕ) :
    extractRouterSeed P ℓ streamBase seedBitOff n_clmul w mem =
      routerSeedBitsEquiv P ℓ (extractBits streamBase seedBitOff (P.routerSeedBits ℓ) w mem) := by
  unfold extractRouterSeed routerSeedBitsEquiv
  split_ifs with h
  · obtain ⟨hb_le, hs_le⟩ := hb_dt h
    let c := FeistelPerm.childRouterChars P.epsInv
    let q := FeistelPerm.childRouterRep P.epsInv P.alphaInv
    let b := FeistelPerm.childRouterCharBits c (P.routerRightUniv ℓ)
    have hdt : extractDoubleTabSeed streamBase seedBitOff c (2 * q * c) b (P.branchBits ℓ) w mem =
        doubleTabBitsEquiv c (2 * q * c) b (P.branchBits ℓ)
          ((Equiv.arrowCongr (finCongr (routerSeedBitsEquiv_dt_eq P h)) (Equiv.refl (Fin 2)))
            (extractBits streamBase seedBitOff (P.routerSeedBits ℓ) w mem)) := by
      rw [arrowCongr_finCongr_extractBits, extractDoubleTabSeed_eq_doubleTabBitsEquiv hb_le hs_le]
    exact (congrArg (TreeSchedule.RouterSeed.doubleTab h) hdt).trans
      (P.routerSeedDoubleTabEquiv_apply h _).symm
  · have hc_le : effChunkBits n_clmul
        (trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ)) ≤ w :=
      (effChunkBits_le_clmulChunkBits _ _).trans hcl
    let t_step := trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ)
    have htri : extractTrinomialSeed streamBase seedBitOff (effChunkBits n_clmul t_step)
          (effHalfLimbs n_clmul t_step) (2 * FeistelPerm.childRouterHalfInd (P.nHigh ℓ)) t_step w
          (two_mul_effHalfLimbs_mul_effChunkBits n_clmul t_step) mem =
        trinomialBitsEquiv (2 * FeistelPerm.childRouterHalfInd (P.nHigh ℓ)) t_step
          ((Equiv.arrowCongr (finCongr (routerSeedBitsEquiv_tri_eq P h)) (Equiv.refl (Fin 2)))
            (extractBits streamBase seedBitOff (P.routerSeedBits ℓ) w mem)) := by
      rw [arrowCongr_finCongr_extractBits, extractTrinomialSeed_eq_trinomialBitsEquiv hc_le]
    exact (congrArg (TreeSchedule.RouterSeed.trinomial h) htri).trans
      (P.routerSeedTrinomialEquiv_apply h _).symm

/-- Canonical equivalence `(Fin (idCompressorSeedBits ...) → Fin 2) ≃ IdCompressorSeed ...`. -/
@[expose] def idSeedBitsEquiv (P : TreeSchedule) (ℓ : ℕ) :
    (Fin (FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ)) → Fin 2) ≃
      FeistelPerm.IdCompressorSeed (P.idBits ℓ) (P.idCompRightUniv ℓ) :=
  (Equiv.arrowCongr (finCongr ((FeistelPerm.idCompressorSeedBits_eq _ _).trans rfl))
    (Equiv.refl (Fin 2))).trans
    (trinomialBitsEquiv 2 (trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ)))

theorem extractIdSeed_eq_equiv (P : TreeSchedule) {ℓ streamBase seedBitOff n_clmul w : ℕ}
    (hcl : clmulChunkBits n_clmul ≤ w) (mem : ℕ → ℕ) :
    extractIdSeed P ℓ streamBase seedBitOff n_clmul w mem =
      idSeedBitsEquiv P ℓ
        (extractBits streamBase seedBitOff
          (FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ)) w mem) := by
  let t_step := trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ)
  have hc_id : effChunkBits n_clmul t_step ≤ w :=
    (effChunkBits_le_clmulChunkBits _ _).trans hcl
  change extractTrinomialSeed streamBase seedBitOff (effChunkBits n_clmul t_step)
      (effHalfLimbs n_clmul t_step) 2 t_step w (two_mul_effHalfLimbs_mul_effChunkBits _ _) mem =
    trinomialBitsEquiv 2 t_step
      ((Equiv.arrowCongr (finCongr ((FeistelPerm.idCompressorSeedBits_eq _ _).trans rfl))
        (Equiv.refl (Fin 2)))
        (extractBits streamBase seedBitOff
          (FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ)) w mem))
  rw [arrowCongr_finCongr_extractBits, extractTrinomialSeed_eq_trinomialBitsEquiv hc_id]
  dsimp only [trinomialDeg]

private theorem nodeHashSeedBits_succ_lt_eq (P : TreeSchedule) {j : ℕ} (hlt : j + 1 < P.depth) :
    P.nodeHashSeedBits (j + 1) =
      FeistelPerm.idCompressorSeedBits (P.idBits (j + 1)) (P.idCompRightUniv (j + 1)) +
        P.routerSeedBits (j + 1) := by
  dsimp only [TreeSchedule.nodeHashSeedBits]
  rw [ite_eq_right (Nat.succ_ne_zero j), ite_eq_left hlt, Nat.add_comm]

/-- Canonical equivalence `(Fin (P.nodeHashSeedBits ℓ) → Fin 2) ≃ P.NodeSeed ℓ`. -/
@[expose] def nodeSeedBitsEquiv (P : TreeSchedule) :
    ∀ ℓ : ℕ, (Fin (P.nodeHashSeedBits ℓ) → Fin 2) ≃ P.NodeSeed ℓ
  | 0 => (routerSeedBitsEquiv P 0).trans P.nodeSeedZeroEquiv
  | j + 1 =>
    let idB := FeistelPerm.idCompressorSeedBits (P.idBits (j + 1)) (P.idCompRightUniv (j + 1))
    if hlt : j + 1 < P.depth then
      (Equiv.arrowCongr (finCongr (by
        dsimp only [TreeSchedule.nodeHashSeedBits]
        rw [ite_eq_right (Nat.succ_ne_zero j), ite_eq_left hlt, Nat.add_comm]))
        (Equiv.refl (Fin 2))).trans
        (((Fin.appendEquiv idB (P.routerSeedBits (j + 1))).symm).trans
          ((Equiv.prodCongr (idSeedBitsEquiv P (j + 1)) (routerSeedBitsEquiv P (j + 1))).trans
            (P.nodeSeedInnerEquiv hlt)))
    else
      (Equiv.arrowCongr (finCongr (by
        dsimp only [TreeSchedule.nodeHashSeedBits]
        rw [ite_eq_right (Nat.succ_ne_zero j), ite_eq_right hlt, Nat.zero_add]))
        (Equiv.refl (Fin 2))).trans
        ((idSeedBitsEquiv P (j + 1)).trans (P.nodeSeedLeafEquiv hlt))

theorem extractNodeSeed_eq_equiv (P : TreeSchedule) {ℓ streamBase nodeBitOff n_clmul w : ℕ}
    (hcl : clmulChunkBits n_clmul ≤ w)
    (hb_dt : ℓ < P.depth → P.usesDoubleTabRouter ℓ →
      FeistelPerm.childRouterCharBits (FeistelPerm.childRouterChars P.epsInv)
        (P.routerRightUniv ℓ) ≤ w ∧ P.branchBits ℓ ≤ w)
    (mem : ℕ → ℕ) :
    extractNodeSeed P ℓ streamBase nodeBitOff n_clmul w mem =
      nodeSeedBitsEquiv P ℓ (extractBits streamBase nodeBitOff (P.nodeHashSeedBits ℓ) w mem) := by
  cases ℓ with
  | zero =>
    have hr := extractRouterSeed_eq_equiv P (streamBase := streamBase) (seedBitOff := nodeBitOff)
      hcl (hb_dt (Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth)) mem
    exact (congrArg TreeSchedule.NodeSeed.top hr).trans (P.nodeSeedZeroEquiv_apply _).symm
  | succ j =>
    dsimp only [extractNodeSeed, nodeSeedBitsEquiv]
    split_ifs with hlt
    · let idB := FeistelPerm.idCompressorSeedBits (P.idBits (j + 1)) (P.idCompRightUniv (j + 1))
      have hsp : (Fin.appendEquiv idB (P.routerSeedBits (j + 1))).symm
            ((Equiv.arrowCongr (finCongr (nodeHashSeedBits_succ_lt_eq P hlt)) (Equiv.refl (Fin 2)))
              (extractBits streamBase nodeBitOff (P.nodeHashSeedBits (j + 1)) w mem)) =
          (extractBits streamBase nodeBitOff idB w mem,
            extractBits streamBase (nodeBitOff + idB) (P.routerSeedBits (j + 1)) w mem) := by
        rw [arrowCongr_finCongr_extractBits, appendEquiv_symm_extractBits]
      have hid := extractIdSeed_eq_equiv P (ℓ := j + 1) (streamBase := streamBase)
        (seedBitOff := nodeBitOff) hcl mem
      have hrt := extractRouterSeed_eq_equiv P (ℓ := j + 1) (streamBase := streamBase)
        (seedBitOff := nodeBitOff + idB) hcl (hb_dt hlt) mem
      have heq_inner := P.nodeSeedInnerEquiv_apply hlt
        (idSeedBitsEquiv P (j + 1) (extractBits streamBase nodeBitOff idB w mem),
          routerSeedBitsEquiv P (j + 1)
            (extractBits streamBase (nodeBitOff + idB) (P.routerSeedBits (j + 1)) w mem))
      have heq_sp := congrArg (fun p => P.nodeSeedInnerEquiv hlt
        (Equiv.prodCongr (idSeedBitsEquiv P (j + 1)) (routerSeedBitsEquiv P (j + 1)) p)) hsp.symm
      exact (congrArg₂ (TreeSchedule.NodeSeed.inner hlt) hid hrt).trans
        (heq_inner.symm.trans heq_sp)
    · let idB := FeistelPerm.idCompressorSeedBits (P.idBits (j + 1)) (P.idCompRightUniv (j + 1))
      have hid := extractIdSeed_eq_equiv P (ℓ := j + 1) (streamBase := streamBase)
        (seedBitOff := nodeBitOff) hcl mem
      have heq_leaf := P.nodeSeedLeafEquiv_apply hlt
        (idSeedBitsEquiv P (j + 1) (extractBits streamBase nodeBitOff idB w mem))
      rw [Equiv.trans_apply, arrowCongr_finCongr_extractBits]
      exact (congrArg (TreeSchedule.NodeSeed.leaf hlt) hid).trans heq_leaf.symm

theorem extractRouterSeed_congr (P : TreeSchedule) {ℓ streamBase seedBitOff n_clmul w totalBits : ℕ}
    {mem mem' : ℕ → ℕ} (hw : 0 < w) (hcl : clmulChunkBits n_clmul ≤ w)
    (hb_dt : P.usesDoubleTabRouter ℓ →
      FeistelPerm.childRouterCharBits (FeistelPerm.childRouterChars P.epsInv)
        (P.routerRightUniv ℓ) ≤ w ∧ P.branchBits ℓ ≤ w)
    (hbd : seedBitOff + P.routerSeedBits ℓ ≤ totalBits)
    (heq : ∀ a, streamBase ≤ a → a < streamBase + packedWords totalBits 1 w → mem' a = mem a) :
    extractRouterSeed P ℓ streamBase seedBitOff n_clmul w mem' =
      extractRouterSeed P ℓ streamBase seedBitOff n_clmul w mem := by
  rw [extractRouterSeed_eq_equiv P hcl hb_dt mem', extractRouterSeed_eq_equiv P hcl hb_dt mem,
    extractBits_congr_mem hw hbd heq]

theorem extractIdSeed_congr (P : TreeSchedule) {ℓ streamBase seedBitOff n_clmul w totalBits : ℕ}
    {mem mem' : ℕ → ℕ} (hw : 0 < w) (hcl : clmulChunkBits n_clmul ≤ w)
    (hbd : seedBitOff + FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ) ≤
      totalBits)
    (heq : ∀ a, streamBase ≤ a → a < streamBase + packedWords totalBits 1 w → mem' a = mem a) :
    extractIdSeed P ℓ streamBase seedBitOff n_clmul w mem' =
      extractIdSeed P ℓ streamBase seedBitOff n_clmul w mem := by
  rw [extractIdSeed_eq_equiv P hcl mem', extractIdSeed_eq_equiv P hcl mem,
    extractBits_congr_mem hw hbd heq]

theorem extractNodeSeed_congr (P : TreeSchedule) {ℓ streamBase nodeBitOff n_clmul w totalBits : ℕ}
    {mem mem' : ℕ → ℕ} (hw : 0 < w) (hcl : clmulChunkBits n_clmul ≤ w)
    (hb_dt : ℓ < P.depth → P.usesDoubleTabRouter ℓ →
      FeistelPerm.childRouterCharBits (FeistelPerm.childRouterChars P.epsInv)
        (P.routerRightUniv ℓ) ≤ w ∧ P.branchBits ℓ ≤ w)
    (hbd : nodeBitOff + P.nodeHashSeedBits ℓ ≤ totalBits)
    (heq : ∀ a, streamBase ≤ a → a < streamBase + packedWords totalBits 1 w → mem' a = mem a) :
    extractNodeSeed P ℓ streamBase nodeBitOff n_clmul w mem' =
      extractNodeSeed P ℓ streamBase nodeBitOff n_clmul w mem := by
  rw [extractNodeSeed_eq_equiv P hcl hb_dt mem', extractNodeSeed_eq_equiv P hcl hb_dt mem,
    extractBits_congr_mem hw hbd heq]

/-- Runtime parameter record for regime-switched `TreeSchedule.routerRound` evaluation. -/
structure RouterEvalParams where
  /-- `1` when `P.usesDoubleTabRouter ℓ` holds, `0` otherwise. -/
  usesDoubleTab : ℕ
  /-- Double-tabulation evaluator parameters (used when `usesDoubleTab = 1`). -/
  dt : DoubleTabEvalParams
  /-- Trinomial evaluator parameters (used when `usesDoubleTab ≠ 1`). -/
  tri : TrinomialEvalParams
  deriving DecidableEq

/-- Tuple equivalence for `RouterEvalParams`. -/
@[expose] def RouterEvalParams.equiv :
    RouterEvalParams ≃ (ℕ × DoubleTabEvalParams) × TrinomialEvalParams where
  toFun p := ((p.usesDoubleTab, p.dt), p.tri)
  invFun := fun ((u, dt), tri) => ⟨u, dt, tri⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding RouterEvalParams := .ofEquiv RouterEvalParams.equiv

/-- Worst-case `Memory.Op` budget of `routerRoundGenProg`. -/
abbrev routerRoundCost (rp : RouterEvalParams) : ℕ :=
  if rp.usesDoubleTab = 1 then
    (2 * rp.dt.c + 2) * rp.dt.d
  else
    trinomialEvalCost rp.tri.halfLimbs rp.tri.kDeg

/-- Scratch footprint of `routerRoundGenProg` (`∅` in the double-tabulation regime). -/
abbrev routerScratchSet (w : ℕ) (rp : RouterEvalParams) : Set ℕ :=
  if rp.usesDoubleTab = 1 then ∅ else triScratchSet w rp.tri

/-- Regime-switched `TreeSchedule.routerRound` evaluator. -/
def routerRoundGenProg : RouterEvalParams × ℕ → Memory.Prog ℕ
  | (rp, zVal) =>
    if rp.usesDoubleTab = 1 then
      evalDoubleTabGenProg (rp.dt, zVal)
    else
      evalTrinomialGenProg (rp.tri, zVal)

/-- Safety domain for `routerRoundGenProg`. -/
@[expose] def RouterRoundPre (w : ℕ) : RouterEvalParams × ℕ → Memory.State → Prop
  | (rp, zVal), s =>
    if rp.usesDoubleTab = 1 then
      EvalDoubleTabPre w (rp.dt, zVal) s
    else
      EvalTrinomialPre w (rp.tri, zVal) s

/-- `Memory.FramedTriple` specification of `routerRoundGenProg` across both regimes. -/
theorem routerRoundGenProg_framedTriple {w totalBits t_step U : ℕ} {rp : RouterEvalParams}
    {z : Fin U} {s₀ : Memory.State}
    (hdt : rp.usesDoubleTab = 1 →
      rp.dt.w = w ∧ 0 < w ∧
      rp.dt.seedBitOff + rp.dt.c * rp.dt.d * 2 ^ rp.dt.b * rp.dt.b +
        rp.dt.d * 2 ^ rp.dt.b * rp.dt.outBits ≤ totalBits ∧
      rp.dt.streamBase + packedWords totalBits 1 w ≤ s₀.frontier)
    (htri : rp.usesDoubleTab ≠ 1 →
      ∃ _hvp : TrinomialParamsValid w totalBits t_step rp.tri s₀,
        ClmulTabRep rp.tri.clmulBase rp.tri.bTri w s₀.mem ∧ Fits w z.val ∧
        z.val < 2 ^ (2 * 3 ^ t_step) ∧ Fits w (2 * 3 ^ t_step))
    (hwf₀ : Memory.WellFormed w s₀) :
    Memory.FramedTriple w s₀ (routerRoundGenProg (rp, z.val)) (routerRoundCost rp)
      (routerScratchSet w rp) fun r t =>
        (∀ _h1 : rp.usesDoubleTab = 1,
          let θ := extractDoubleTabSeed rp.dt.streamBase rp.dt.seedBitOff rp.dt.c rp.dt.d
            rp.dt.b rp.dt.outBits w s₀.mem
          r = (doubleTabHash rp.dt.c rp.dt.d rp.dt.b U rp.dt.outBits θ.1 θ.2 z).val) ∧
        (∀ h0 : rp.usesDoubleTab ≠ 1,
          let hvp := (htri h0).choose
          let θ := extractTrinomialSeed rp.tri.streamBase rp.tri.seedBitOff rp.tri.cEff
            rp.tri.halfLimbs rp.tri.kDeg t_step w hvp.two_mul_halfLimbs_mul_cEff s₀.mem
          r = (trinomialPolyHash t_step rp.tri.kDeg U rp.tri.sOut θ z).val) ∧
        t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  unfold routerRoundGenProg
  dsimp only [routerRoundCost, routerScratchSet]
  split_ifs with h1
  · obtain ⟨hw_eq, hw_pos, hbd, hfr⟩ := hdt h1
    have hft := evalDoubleTabGenProg_framedTriple hw_eq hw_pos hbd hfr (z := z)
    refine hft.mono le_rfl fun r t ⟨hr, ht⟩ => ?_
    subst ht
    exact ⟨fun _ => hr, fun h0 => absurd h1 h0, rfl, hwf₀⟩
  · obtain ⟨hvp, htab, hz_fit, hz_deg, hfit_deg⟩ := htri h1
    have hft := evalTrinomialGenProg_framedTriple hvp hwf₀ htab hz_fit hz_deg hfit_deg (z := z)
    refine hft.mono le_rfl fun r t ⟨hr, hfr, hwf⟩ =>
      ⟨fun h1' => absurd h1' h1, fun _ => hr, hfr, hwf⟩

theorem realizes_routerRoundGen :
    Realizes .exact routerRoundGenProg
      (WordEncoding.encode (α := RouterEvalParams × ℕ))
      (WordEncoding.encode (α := ℕ))
      RouterRoundPre (fun _ _ => 0) := by
  realize [realizes_evalDoubleTabGen, realizes_evalTrinomialGen]
  all_goals (
    rcases d with ⟨rp, zVal⟩
    dsimp only [RouterRoundPre] at h
    have hw_pos : 0 < w := by
      by_cases h1 : rp.usesDoubleTab = 1
      · rw [ite_eq_left h1] at h
        exact Nat.lt_of_le_of_lt (Nat.zero_le _) h.choose_spec.2.1
      · rw [ite_eq_right h1] at h
        exact h.choose_spec.choose_spec.1.w_pos)
  all_goals try exact Nat.one_lt_two_pow hw_pos.ne'
  all_goals (
    try rw [ite_eq_left (by assumption)] at h
    try rw [ite_eq_right (by assumption)] at h
    exact h)

/-- Self-inverse `FeistelPerm.idCompressorPerm` evaluator `(xL, xR) ↦ (xL ^^^ f xR, xR)`. -/
def idCompressorGenProg : TrinomialEvalParams × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (tp, (xL, xR)) => do
    let f ← evalTrinomialGenProg (tp, xR)
    pure (xL ^^^ f, xR)

/-- Safety domain for `idCompressorGenProg`. -/
@[expose] def IdCompressorPre (w : ℕ) : TrinomialEvalParams × (ℕ × ℕ) → Memory.State → Prop
  | (tp, (xL, xR)), s =>
    Fits w xL ∧ EvalTrinomialPre w (tp, xR) s

/-- `Memory.FramedTriple` specification of `idCompressorGenProg`. -/
theorem idCompressorGenProg_framedTriple {w totalBits t_step U xL : ℕ} {tp : TrinomialEvalParams}
    {z : Fin U} {s₀ : Memory.State}
    (hvp : TrinomialParamsValid w totalBits t_step tp s₀) (hwf₀ : Memory.WellFormed w s₀)
    (htab₀ : ClmulTabRep tp.clmulBase tp.bTri w s₀.mem) (hz_fit : Fits w z.val)
    (hz_deg : z.val < 2 ^ (2 * 3 ^ t_step)) (hfit_deg : Fits w (2 * 3 ^ t_step)) :
    let θ := extractTrinomialSeed tp.streamBase tp.seedBitOff tp.cEff tp.halfLimbs tp.kDeg
      t_step w hvp.two_mul_halfLimbs_mul_cEff s₀.mem
    Memory.FramedTriple w s₀ (idCompressorGenProg (tp, (xL, z.val)))
      (trinomialEvalCost tp.halfLimbs tp.kDeg) (triScratchSet w tp) fun r t =>
        r = (xL ^^^ (trinomialPolyHash t_step tp.kDeg U tp.sOut θ z).val, z.val) ∧
        t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  intro θ
  have hft := evalTrinomialGenProg_framedTriple hvp hwf₀ htab₀ hz_fit hz_deg hfit_deg (z := z)
  unfold idCompressorGenProg
  dsimp only
  refine (hft.call (c₂ := 0) subset_rfl fun f t₁ ⟨hf, hfr₁, hwf₁⟩ _ => ?_).mono (by omega)
    fun _ _ h => h
  rw [hf]
  exact Memory.FramedTriple.pure ⟨rfl, hfr₁, hwf₁⟩

theorem realizes_idCompressorGen :
    Realizes .exact idCompressorGenProg
      (WordEncoding.encode (α := TrinomialEvalParams × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      IdCompressorPre (fun _ _ => 0) := by
  realize [realizes_evalTrinomialGen]
  all_goals (
    rcases d with ⟨tp, ⟨xL, xR⟩⟩
    obtain ⟨hxL, totalBits, t_step, hvp, htab, hxR, hxR_deg, hfit_deg⟩ := h)
  all_goals first
    | exact ⟨totalBits, t_step, hvp, htab, hxR, hxR_deg, hfit_deg⟩
    | (have hft := evalTrinomialGenProg_framedTriple hvp hmem htab hxR hxR_deg hfit_deg
         (z := (⟨xR, Nat.lt_succ_self xR⟩ : Fin (xR + 1)))
       obtain ⟨_, _, _, hr, _⟩ := framedTriple_iff_realization.mp hft
       rw [hr]
       exact Nat.xor_lt_two_pow hxL ((trinomialPolyHash _ _ _ _ _ _).isLt.trans
         (Nat.pow_lt_pow_right Nat.one_lt_two hvp.sOut_lt_w)))

/-- Minimal 5-word parameter record for bidirectional `0 ↔ 1` routing
(`PrimCoord 0 ↔ LevelCoord 1`). Drops redundant `maskId1` (`idBits1 < w` ensures
`(1 <<< idBits1) - 1` fits in `w` bits). -/
structure PrimZeroOneParams where
  /-- Top-level (`ℓ = 0`) router parameters. -/
  topRouter : RouterEvalParams
  /-- Starting bit offset of level-1 node seeds in `streamBase`. -/
  lvl1BaseBitOff : ℕ
  /-- Bit width `P.nodeHashSeedBits 1` per level-1 node. -/
  lvl1NodeSeedBits : ℕ
  /-- `P.idBits 1`. -/
  idBits1 : ℕ
  /-- Level-1 ID-compressor `TrinomialEvalParams` template (`seedBitOff` overridden at
  runtime). -/
  idTriTemplate : TrinomialEvalParams
  deriving DecidableEq

/-- Tuple equivalence for `PrimZeroOneParams`. -/
@[expose] def PrimZeroOneParams.equiv :
    PrimZeroOneParams ≃
      (((RouterEvalParams × ℕ) × ℕ) × ℕ) × TrinomialEvalParams where
  toFun p := ((((p.topRouter, p.lvl1BaseBitOff), p.lvl1NodeSeedBits), p.idBits1), p.idTriTemplate)
  invFun := fun ((((tr, lb), ln), i1), idt) => ⟨tr, lb, ln, i1, idt⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding PrimZeroOneParams := .ofEquiv PrimZeroOneParams.equiv

/-- Forward `0 → 1` routing `(xL, xR) ↦ ((u₁, id₁), q₁)` refining
`primZeroToOneEquiv.trans primOneToCoordOneEquiv`. -/
def primZeroToCoordOneGenProg :
    PrimZeroOneParams × (ℕ × ℕ) → Memory.Prog ((ℕ × ℕ) × ℕ)
  | (p, (xL, xR)) => do
    let f0 ← routerRoundGenProg (p.topRouter, xR)
    let u1 := xL ^^^ f0
    let twoPowId ← pure (1 <<< p.idBits1)
    let maskId1 ← pure (twoPowId - 1)
    let primL := xR &&& maskId1
    let primR := xR >>> p.idBits1
    let childOff := p.lvl1BaseBitOff + u1 * p.lvl1NodeSeedBits
    let tp1 : TrinomialEvalParams := { p.idTriTemplate with seedBitOff := childOff }
    let (id1, q1) ← idCompressorGenProg (tp1, (primL, primR))
    pure ((u1, id1), q1)

/-- Safety domain for `primZeroToCoordOneGenProg`. -/
@[expose] def PrimZeroToCoordOnePre (w : ℕ) :
    PrimZeroOneParams × (ℕ × ℕ) → Memory.State → Prop
  | (p, (xL, xR)), s =>
    Fits w xL ∧ Fits w xR ∧ p.idBits1 < w ∧
    RouterRoundPre w (p.topRouter, xR) s ∧
    ∀ u1, u1 = xL ^^^ (Memory.spec 0).clientResult s (routerRoundGenProg (p.topRouter, xR)) →
      Fits w u1 ∧ Fits w (p.lvl1BaseBitOff + u1 * p.lvl1NodeSeedBits) ∧
      IdCompressorPre w
        ({ p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + u1 * p.lvl1NodeSeedBits },
          (xR &&& (2 ^ p.idBits1 - 1), xR >>> p.idBits1))
        ((Memory.spec 0).clientState s (routerRoundGenProg (p.topRouter, xR)))

/-- `Memory.FramedTriple` specification of `primZeroToCoordOneGenProg`. -/
theorem primZeroToCoordOneGenProg_framedTriple {w xL xR cR cI : ℕ} {p : PrimZeroOneParams}
    {s₀ : Memory.State} {SR SI : Set ℕ} {f0 f1 : ℕ}
    (hR : Memory.FramedTriple w s₀ (routerRoundGenProg (p.topRouter, xR)) cR SR
      fun r t => r = f0 ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t)
    (hI : ∀ t₁, t₁ = (Memory.spec 0).clientState s₀ (routerRoundGenProg (p.topRouter, xR)) →
      let childOff := p.lvl1BaseBitOff + (xL ^^^ f0) * p.lvl1NodeSeedBits
      let tp1 : TrinomialEvalParams := { p.idTriTemplate with seedBitOff := childOff }
      Memory.FramedTriple w t₁ (idCompressorGenProg (tp1, (xR &&& (2 ^ p.idBits1 - 1),
          xR >>> p.idBits1))) cI SI fun r t =>
        r = (f1, xR >>> p.idBits1) ∧ t.frontier = t₁.frontier ∧ Memory.WellFormed w t) :
    Memory.FramedTriple w s₀ (primZeroToCoordOneGenProg (p, (xL, xR))) (cR + cI) (SR ∪ SI)
      fun r t =>
        r = ((xL ^^^ f0, f1), xR >>> p.idBits1) ∧
        t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  unfold primZeroToCoordOneGenProg
  dsimp only
  have hR' := (framedTriple_with_realization hR).frame_mono (Set.subset_union_left (t := SI))
  refine (hR'.call (c₂ := cI) subset_rfl fun r0 t1 ⟨_, hs1, hr0, hfr1, hwf1⟩ _ => ?_).mono
    (by omega) fun _ _ h => h
  subst hr0
  simp only [pure_bind, Nat.shiftLeft_eq, one_mul]
  have hI' := (hI t1 hs1).frame_mono (Set.subset_union_right (s := SR))
  refine hI'.call (c₂ := 0) subset_rfl fun ⟨id1, q1⟩ t2 ⟨hid, hfr2, hwf2⟩ _ => ?_
  rw [hid]
  exact Memory.FramedTriple.pure ⟨rfl, hfr2.trans hfr1, hwf2⟩

theorem realizes_primZeroToCoordOneGen :
    Realizes .exact primZeroToCoordOneGenProg
      (WordEncoding.encode (α := PrimZeroOneParams × (ℕ × ℕ)))
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      PrimZeroToCoordOnePre (fun _ _ => 0) := by
  realize [realizes_routerRoundGen, realizes_idCompressorGen]
  all_goals (
    rcases d with ⟨p, ⟨xL, xR⟩⟩
    obtain ⟨hxL, hxR, hid1_lt, hr_pre, hcont⟩ := h
    obtain ⟨hu1_fit, hoff_fit, hid_pre⟩ := hcont _ rfl
    have hpow_id : Fits w (2 ^ p.idBits1) := Nat.pow_lt_pow_right Nat.one_lt_two hid1_lt)
  all_goals try rw [Nat.shiftLeft_eq, one_mul]
  all_goals first
    | exact hr_pre
    | exact hu1_fit
    | exact hpow_id
    | exact Nat.one_le_two_pow
    | exact hoff_fit
    | exact hid_pre

private theorem framedTriple_idComp_router {w cI cR primL f0 : ℕ} {γ : Type}
    {s₀ : Memory.State} {SI SR : Set ℕ}
    {p₁ : Memory.Prog (ℕ × ℕ)} {p₂ : ℕ → Memory.Prog ℕ} {out : ℕ → ℕ → γ}
    (hI : Memory.FramedTriple w s₀ p₁ cI SI
      fun r t => r.1 = primL ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t)
    (hR : ∀ t₁, t₁ = (Memory.spec 0).clientState s₀ p₁ →
      Memory.FramedTriple w t₁ (p₂ primL) cR SR
        fun r t => r = f0 ∧ t.frontier = t₁.frontier ∧ Memory.WellFormed w t) :
    Memory.FramedTriple w s₀
      (do
        let (pL, _) ← p₁
        let r0 ← p₂ pL
        pure (out pL r0)) (cI + cR) (SI ∪ SR)
      fun r t => r = out primL f0 ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  have hI' := (framedTriple_with_realization hI).frame_mono (Set.subset_union_left (t := SR))
  refine hI'.call (c₂ := cR) subset_rfl fun ⟨pL, pR⟩ t1 ⟨_, hs1, hpL, hfr1, hwf1⟩ _ => ?_
  dsimp only at hpL
  subst hpL
  have hR' := (hR t1 hs1).frame_mono (Set.subset_union_right (s := SI))
  refine (Nat.add_zero cR) ▸
    hR'.call (c₂ := 0) subset_rfl fun r0 t2 ⟨hr0, hfr2, hwf2⟩ _ => ?_
  subst hr0
  exact Memory.FramedTriple.pure ⟨rfl, hfr2.trans hfr1, hwf2⟩

/-- Inverse `1 → 0` routing `((u₁, id₁), q₁) ↦ (xL, xR)` refining
`(primZeroToOneEquiv.trans primOneToCoordOneEquiv).symm` without forming `xL + 2 ^ s₀ * xR`. -/
def coordOneToPrimZeroGenProg :
    PrimZeroOneParams × ((ℕ × ℕ) × ℕ) → Memory.Prog (ℕ × ℕ)
  | (p, ((u1, id1), q1)) => do
    let childOff := p.lvl1BaseBitOff + u1 * p.lvl1NodeSeedBits
    let tp1 : TrinomialEvalParams := { p.idTriTemplate with seedBitOff := childOff }
    let (primL, _) ← idCompressorGenProg (tp1, (id1, q1))
    let xR := primL + (q1 <<< p.idBits1)
    let f0 ← routerRoundGenProg (p.topRouter, xR)
    pure (u1 ^^^ f0, xR)

/-- Safety domain for `coordOneToPrimZeroGenProg`. -/
@[expose] def CoordOneToPrimZeroPre (w : ℕ) :
    PrimZeroOneParams × ((ℕ × ℕ) × ℕ) → Memory.State → Prop
  | (p, ((u1, id1), q1)), s =>
    Fits w u1 ∧ p.idBits1 < w ∧ Fits w (q1 <<< p.idBits1) ∧
    Fits w (p.lvl1BaseBitOff + u1 * p.lvl1NodeSeedBits) ∧
    let tp1 : TrinomialEvalParams :=
      { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + u1 * p.lvl1NodeSeedBits }
    IdCompressorPre w (tp1, (id1, q1)) s ∧
    ∀ primL, primL = ((Memory.spec 0).clientResult s (idCompressorGenProg (tp1, (id1, q1)))).1 →
      Fits w (primL + (q1 <<< p.idBits1)) ∧
      RouterRoundPre w (p.topRouter, primL + (q1 <<< p.idBits1))
        ((Memory.spec 0).clientState s (idCompressorGenProg (tp1, (id1, q1)))) ∧
      Fits w (u1 ^^^ (Memory.spec 0).clientResult
        ((Memory.spec 0).clientState s (idCompressorGenProg (tp1, (id1, q1))))
        (routerRoundGenProg (p.topRouter, primL + (q1 <<< p.idBits1))))

/-- `Memory.FramedTriple` specification of `coordOneToPrimZeroGenProg`. -/
theorem coordOneToPrimZeroGenProg_framedTriple {w u1 id1 q1 cI cR : ℕ} {p : PrimZeroOneParams}
    {s₀ : Memory.State} {SI SR : Set ℕ} {primL f0 : ℕ}
    (hI :
      let tp1 : TrinomialEvalParams :=
        { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + u1 * p.lvl1NodeSeedBits }
      Memory.FramedTriple w s₀ (idCompressorGenProg (tp1, (id1, q1))) cI SI
        fun r t => r.1 = primL ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t)
    (hR : ∀ t₁,
      let tp1 : TrinomialEvalParams :=
        { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + u1 * p.lvl1NodeSeedBits }
      t₁ = (Memory.spec 0).clientState s₀ (idCompressorGenProg (tp1, (id1, q1))) →
      Memory.FramedTriple w t₁ (routerRoundGenProg (p.topRouter, primL + (q1 <<< p.idBits1))) cR SR
        fun r t => r = f0 ∧ t.frontier = t₁.frontier ∧ Memory.WellFormed w t) :
    Memory.FramedTriple w s₀ (coordOneToPrimZeroGenProg (p, ((u1, id1), q1))) (cI + cR) (SI ∪ SR)
      fun r t =>
        r = (u1 ^^^ f0, primL + (q1 <<< p.idBits1)) ∧
        t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  unfold coordOneToPrimZeroGenProg
  dsimp only
  simp only [Nat.shiftLeft_eq]
  exact framedTriple_idComp_router
    (p₂ := fun pL => routerRoundGenProg (p.topRouter, pL + q1 * 2 ^ p.idBits1))
    (out := fun pL r0 => (u1 ^^^ r0, pL + q1 * 2 ^ p.idBits1))
    hI fun t₁ ht₁ => by simpa only [Nat.shiftLeft_eq, one_mul] using hR t₁ ht₁

theorem realizes_coordOneToPrimZeroGen :
    Realizes .exact coordOneToPrimZeroGenProg
      (WordEncoding.encode (α := PrimZeroOneParams × ((ℕ × ℕ) × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      CoordOneToPrimZeroPre (fun _ _ => 0) := by
  realize [realizes_idCompressorGen, realizes_routerRoundGen]
  all_goals (
    rcases d with ⟨p, ⟨⟨u1, id1⟩, q1⟩⟩
    obtain ⟨hu1, hid1_lt, hq_sh, hoff_fit, hid_pre, hcont⟩ := h
    obtain ⟨hxR_fit, hr_pre, hxL_fit⟩ := hcont _ rfl)
  all_goals trivial

/-- Minimal 10-word runtime parameter record for bidirectional edge `m ↔ m + 1` coordinate steps
(`1 ≤ m < depth`). Drops redundant `maskBranchM`, `maskIdSucc`, and `maskRemM` because
`branchBitsM < w`, `idBitsSucc < w`, and `remBitsM < w` hold throughout. -/
structure StepCoordParams where
  /-- `P.branchBits m`. -/
  branchBitsM : ℕ
  /-- `P.idBits (m + 1)`. -/
  idBitsSucc : ℕ
  /-- `P.remBits m`. -/
  remBitsM : ℕ
  /-- Level-`m` base bit offset in `streamBase`. -/
  parentBaseBitOff : ℕ
  /-- `P.nodeHashSeedBits m`. -/
  parentNodeSeedBits : ℕ
  /-- `FeistelPerm.idCompressorSeedBits (P.idBits m) (P.idCompRightUniv m)`. -/
  parentIdSeedBits : ℕ
  /-- Level-`(m + 1)` base bit offset in `streamBase`. -/
  childBaseBitOff : ℕ
  /-- `P.nodeHashSeedBits (m + 1)`. -/
  childNodeSeedBits : ℕ
  /-- Level-`m` `RouterEvalParams` template (`seedBitOff` overridden at runtime). -/
  routerTemplate : RouterEvalParams
  /-- Level-`(m + 1)` ID-compressor `TrinomialEvalParams` template (`seedBitOff` overridden). -/
  childIdTemplate : TrinomialEvalParams
  deriving DecidableEq

/-- Tuple equivalence for `StepCoordParams`. -/
@[expose] def StepCoordParams.equiv :
    StepCoordParams ≃
      (((((((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × RouterEvalParams) × TrinomialEvalParams) where
  toFun p :=
    (((((((((p.branchBitsM, p.idBitsSucc), p.remBitsM), p.parentBaseBitOff), p.parentNodeSeedBits),
      p.parentIdSeedBits), p.childBaseBitOff), p.childNodeSeedBits), p.routerTemplate),
      p.childIdTemplate)
  invFun := fun (((((((((bm, is_), rm), pb), pn), pi), cb), cn), rt), ct) =>
    ⟨bm, is_, rm, pb, pn, pi, cb, cn, rt, ct⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding StepCoordParams := .ofEquiv StepCoordParams.equiv

/-- Instantiate `rt` at runtime bit offset `rOff` by updating both `dt.seedBitOff` and
`tri.seedBitOff`. Kept reducible so `realize` unfolds record updates to live words. -/
abbrev setRouterBitOff (rt : RouterEvalParams) (rOff : ℕ) : RouterEvalParams :=
  { usesDoubleTab := rt.usesDoubleTab
    dt := { rt.dt with seedBitOff := rOff }
    tri := { rt.tri with seedBitOff := rOff } }

/-- Forward edge `m → m + 1` coordinate step `((u_m, id_m), q_m) ↦ ((u_next, id_next), q_next)`
refining `SeedAssignment.stepCoordEquiv`. -/
def stepCoordFwdGenProg : StepCoordParams × ((ℕ × ℕ) × ℕ) → Memory.Prog ((ℕ × ℕ) × ℕ)
  | (sp, ((u_m, id_m), q_m)) => do
    let twoPowBM ← pure (1 <<< sp.branchBitsM)
    let maskBM ← pure (twoPowBM - 1)
    let xL := id_m &&& maskBM
    let xR := id_m >>> sp.branchBitsM
    let rOff := sp.parentBaseBitOff + u_m * sp.parentNodeSeedBits + sp.parentIdSeedBits
    let rp := setRouterBitOff sp.routerTemplate rOff
    let f_r ← routerRoundGenProg (rp, xR)
    let b := xL ^^^ f_r
    let u_next := (u_m <<< sp.branchBitsM) + b
    let twoPowIS ← pure (1 <<< sp.idBitsSucc)
    let maskIS ← pure (twoPowIS - 1)
    let primL := xR &&& maskIS
    let primR := xR >>> sp.idBitsSucc
    let cOff := sp.childBaseBitOff + u_next * sp.childNodeSeedBits
    let tp_id : TrinomialEvalParams := { sp.childIdTemplate with seedBitOff := cOff }
    let (id_next, _) ← idCompressorGenProg (tp_id, (primL, primR))
    let q_next := (q_m <<< sp.remBitsM) + primR
    pure ((u_next, id_next), q_next)

/-- Safety domain for `stepCoordFwdGenProg`. -/
@[expose] def StepCoordFwdPre (w : ℕ) :
    StepCoordParams × ((ℕ × ℕ) × ℕ) → Memory.State → Prop
  | (sp, ((u_m, id_m), q_m)), s =>
    Fits w id_m ∧ sp.branchBitsM < w ∧ sp.idBitsSucc < w ∧ sp.remBitsM < w ∧
    Fits w ((q_m <<< sp.remBitsM) + ((id_m >>> sp.branchBitsM) >>> sp.idBitsSucc)) ∧
    let rOff := sp.parentBaseBitOff + u_m * sp.parentNodeSeedBits + sp.parentIdSeedBits
    Fits w rOff ∧
    let rp := setRouterBitOff sp.routerTemplate rOff
    let xL := id_m &&& (2 ^ sp.branchBitsM - 1)
    let xR := id_m >>> sp.branchBitsM
    RouterRoundPre w (rp, xR) s ∧
    ∀ u_next, u_next = (u_m <<< sp.branchBitsM) +
        (xL ^^^ (Memory.spec 0).clientResult s (routerRoundGenProg (rp, xR))) →
      Fits w u_next ∧ Fits w (sp.childBaseBitOff + u_next * sp.childNodeSeedBits) ∧
      IdCompressorPre w
        ({ sp.childIdTemplate with
            seedBitOff := sp.childBaseBitOff + u_next * sp.childNodeSeedBits },
          (xR &&& (2 ^ sp.idBitsSucc - 1), xR >>> sp.idBitsSucc))
        ((Memory.spec 0).clientState s (routerRoundGenProg (rp, xR)))

/-- `Memory.FramedTriple` specification of `stepCoordFwdGenProg`. -/
theorem stepCoordFwdGenProg_framedTriple {w u_m id_m q_m cR cI : ℕ} {sp : StepCoordParams}
    {s₀ : Memory.State} {SR SI : Set ℕ} {f_r id_next : ℕ}
    (hR :
      let xR := id_m >>> sp.branchBitsM
      let rp := setRouterBitOff sp.routerTemplate
        (sp.parentBaseBitOff + u_m * sp.parentNodeSeedBits + sp.parentIdSeedBits)
      Memory.FramedTriple w s₀ (routerRoundGenProg (rp, xR)) cR SR
        fun r t => r = f_r ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t)
    (hI : ∀ t₁,
      let xL := id_m &&& (2 ^ sp.branchBitsM - 1)
      let xR := id_m >>> sp.branchBitsM
      let rp := setRouterBitOff sp.routerTemplate
        (sp.parentBaseBitOff + u_m * sp.parentNodeSeedBits + sp.parentIdSeedBits)
      let u_next := (u_m <<< sp.branchBitsM) + (xL ^^^ f_r)
      let tp_id : TrinomialEvalParams :=
        { sp.childIdTemplate with seedBitOff := sp.childBaseBitOff + u_next * sp.childNodeSeedBits }
      t₁ = (Memory.spec 0).clientState s₀ (routerRoundGenProg (rp, xR)) →
      Memory.FramedTriple w t₁
        (idCompressorGenProg (tp_id, (xR &&& (2 ^ sp.idBitsSucc - 1), xR >>> sp.idBitsSucc)))
        cI SI fun r t => r.1 = id_next ∧ t.frontier = t₁.frontier ∧ Memory.WellFormed w t) :
    let u_next := (u_m <<< sp.branchBitsM) + ((id_m &&& (2 ^ sp.branchBitsM - 1)) ^^^ f_r)
    let q_next := (q_m <<< sp.remBitsM) + ((id_m >>> sp.branchBitsM) >>> sp.idBitsSucc)
    Memory.FramedTriple w s₀ (stepCoordFwdGenProg (sp, ((u_m, id_m), q_m))) (cR + cI) (SR ∪ SI)
      fun r t =>
        r = ((u_next, id_next), q_next) ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  unfold stepCoordFwdGenProg
  dsimp only
  simp only [pure_bind, Nat.shiftLeft_eq, one_mul]
  have hR' := (framedTriple_with_realization hR).frame_mono (Set.subset_union_left (t := SI))
  refine hR'.call (c₂ := cI) subset_rfl fun r0 t1 ⟨_, hs1, hr0, hfr1, hwf1⟩ _ => ?_
  rw [hr0]
  have hI' := (hI t1 hs1).frame_mono (Set.subset_union_right (s := SR))
  simp only [Nat.shiftLeft_eq] at hI' ⊢
  refine (hI'.call (c₂ := 0) subset_rfl fun ⟨idn, _⟩ t2 ⟨hid, hfr2, hwf2⟩ _ => ?_).mono
    (Nat.add_zero cI).le fun _ _ h => h
  dsimp only at hid
  subst hid
  exact Memory.FramedTriple.pure ⟨rfl, hfr2.trans hfr1, hwf2⟩

theorem realizes_stepCoordFwdGen :
    Realizes .exact stepCoordFwdGenProg
      (WordEncoding.encode (α := StepCoordParams × ((ℕ × ℕ) × ℕ)))
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      StepCoordFwdPre (fun _ _ => 0) := by
  realize [realizes_routerRoundGen, realizes_idCompressorGen]
  all_goals (
    rcases d with ⟨sp, ⟨⟨u_m, id_m⟩, q_m⟩⟩
    obtain ⟨hid_fit, hbm_lt, his_lt, hrm_lt, hqn_fit, hrOff, hr_pre, hcont⟩ := h
    obtain ⟨hun_fit, hcoff_fit, hid_pre⟩ := hcont _ rfl
    have hpow_bm : Fits w (2 ^ sp.branchBitsM) := Nat.pow_lt_pow_right Nat.one_lt_two hbm_lt
    have hpow_is : Fits w (2 ^ sp.idBitsSucc) := Nat.pow_lt_pow_right Nat.one_lt_two his_lt
    dsimp only at *
    simp only [Nat.shiftLeft_eq, one_mul] at *)
  all_goals first
    | exact hpow_bm
    | exact hpow_is
    | exact Nat.one_le_two_pow
    | exact hrOff
    | exact hr_pre
    | exact hun_fit
    | exact hcoff_fit
    | exact hid_pre
    | exact hqn_fit

/-- Inverse edge `m + 1 → m` coordinate step `((u_next, id_next), q_next) ↦ ((u_m, id_m), q_m)`
refining `(SeedAssignment.stepCoordEquiv).symm`. -/
def stepCoordInvGenProg : StepCoordParams × ((ℕ × ℕ) × ℕ) → Memory.Prog ((ℕ × ℕ) × ℕ)
  | (sp, ((u_next, id_next), q_next)) => do
    let twoPowRM ← pure (1 <<< sp.remBitsM)
    let maskRM ← pure (twoPowRM - 1)
    let rem_m := q_next &&& maskRM
    let q_m := q_next >>> sp.remBitsM
    let cOff := sp.childBaseBitOff + u_next * sp.childNodeSeedBits
    let tp_id : TrinomialEvalParams := { sp.childIdTemplate with seedBitOff := cOff }
    let (primL, _) ← idCompressorGenProg (tp_id, (id_next, rem_m))
    let xR := primL + (rem_m <<< sp.idBitsSucc)
    let twoPowBM ← pure (1 <<< sp.branchBitsM)
    let maskBM ← pure (twoPowBM - 1)
    let b := u_next &&& maskBM
    let u_m := u_next >>> sp.branchBitsM
    let rOff := sp.parentBaseBitOff + u_m * sp.parentNodeSeedBits + sp.parentIdSeedBits
    let rp := setRouterBitOff sp.routerTemplate rOff
    let f_r ← routerRoundGenProg (rp, xR)
    let xL := b ^^^ f_r
    let id_m := xL + (xR <<< sp.branchBitsM)
    pure ((u_m, id_m), q_m)

/-- Safety domain for `stepCoordInvGenProg`. -/
@[expose] def StepCoordInvPre (w : ℕ) :
    StepCoordParams × ((ℕ × ℕ) × ℕ) → Memory.State → Prop
  | (sp, ((u_next, id_next), q_next)), s =>
    Fits w u_next ∧ Fits w q_next ∧ sp.branchBitsM < w ∧ sp.idBitsSucc < w ∧ sp.remBitsM < w ∧
    Fits w ((q_next &&& (2 ^ sp.remBitsM - 1)) <<< sp.idBitsSucc) ∧
    let cOff := sp.childBaseBitOff + u_next * sp.childNodeSeedBits
    Fits w cOff ∧
    let u_m := u_next >>> sp.branchBitsM
    let rOff := sp.parentBaseBitOff + u_m * sp.parentNodeSeedBits + sp.parentIdSeedBits
    Fits w rOff ∧
    let tp_id : TrinomialEvalParams := { sp.childIdTemplate with seedBitOff := cOff }
    IdCompressorPre w (tp_id, (id_next, q_next &&& (2 ^ sp.remBitsM - 1))) s ∧
    ∀ primL, primL = ((Memory.spec 0).clientResult s
        (idCompressorGenProg (tp_id, (id_next, q_next &&& (2 ^ sp.remBitsM - 1))))).1 →
      let xR := primL + ((q_next &&& (2 ^ sp.remBitsM - 1)) <<< sp.idBitsSucc)
      let rp := setRouterBitOff sp.routerTemplate rOff
      let s1 := (Memory.spec 0).clientState s
        (idCompressorGenProg (tp_id, (id_next, q_next &&& (2 ^ sp.remBitsM - 1))))
      Fits w xR ∧ Fits w (xR <<< sp.branchBitsM) ∧
      RouterRoundPre w (rp, xR) s1 ∧
      Fits w (((u_next &&& (2 ^ sp.branchBitsM - 1)) ^^^
        (Memory.spec 0).clientResult s1 (routerRoundGenProg (rp, xR))) +
        (xR <<< sp.branchBitsM))

/-- `Memory.FramedTriple` specification of `stepCoordInvGenProg`. -/
theorem stepCoordInvGenProg_framedTriple {w u_next id_next q_next cI cR : ℕ}
    {sp : StepCoordParams} {s₀ : Memory.State} {SI SR : Set ℕ} {primL f_r : ℕ}
    (hI :
      let tp_id : TrinomialEvalParams :=
        { sp.childIdTemplate with
          seedBitOff := sp.childBaseBitOff + u_next * sp.childNodeSeedBits }
      Memory.FramedTriple w s₀
        (idCompressorGenProg (tp_id, (id_next, q_next &&& (2 ^ sp.remBitsM - 1)))) cI SI
        fun r t => r.1 = primL ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t)
    (hR : ∀ t₁,
      let tp_id : TrinomialEvalParams :=
        { sp.childIdTemplate with
          seedBitOff := sp.childBaseBitOff + u_next * sp.childNodeSeedBits }
      let xR := primL + ((q_next &&& (2 ^ sp.remBitsM - 1)) <<< sp.idBitsSucc)
      let u_m := u_next >>> sp.branchBitsM
      let rp := setRouterBitOff sp.routerTemplate
        (sp.parentBaseBitOff + u_m * sp.parentNodeSeedBits + sp.parentIdSeedBits)
      t₁ = (Memory.spec 0).clientState s₀
        (idCompressorGenProg (tp_id, (id_next, q_next &&& (2 ^ sp.remBitsM - 1)))) →
      Memory.FramedTriple w t₁ (routerRoundGenProg (rp, xR)) cR SR
        fun r t => r = f_r ∧ t.frontier = t₁.frontier ∧ Memory.WellFormed w t) :
    let u_m := u_next >>> sp.branchBitsM
    let xR := primL + ((q_next &&& (2 ^ sp.remBitsM - 1)) <<< sp.idBitsSucc)
    let id_m := ((u_next &&& (2 ^ sp.branchBitsM - 1)) ^^^ f_r) + (xR <<< sp.branchBitsM)
    Memory.FramedTriple w s₀ (stepCoordInvGenProg (sp, ((u_next, id_next), q_next))) (cI + cR)
      (SI ∪ SR) fun r t =>
        r = ((u_m, id_m), q_next >>> sp.remBitsM) ∧
        t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  unfold stepCoordInvGenProg
  dsimp only
  simp only [pure_bind, Nat.shiftLeft_eq, one_mul]
  let u_m := u_next >>> sp.branchBitsM
  let rp := setRouterBitOff sp.routerTemplate
    (sp.parentBaseBitOff + u_m * sp.parentNodeSeedBits + sp.parentIdSeedBits)
  exact framedTriple_idComp_router
    (p₂ := fun pL =>
      routerRoundGenProg (rp, pL + (q_next &&& 2 ^ sp.remBitsM - 1) * 2 ^ sp.idBitsSucc))
    (out := fun pL r0 =>
      ((u_m, ((u_next &&& 2 ^ sp.branchBitsM - 1) ^^^ r0) +
          (pL + (q_next &&& 2 ^ sp.remBitsM - 1) * 2 ^ sp.idBitsSucc) * 2 ^ sp.branchBitsM),
        q_next >>> sp.remBitsM))
    hI fun t₁ ht₁ => by simpa only [Nat.shiftLeft_eq, one_mul] using hR t₁ ht₁

theorem realizes_stepCoordInvGen :
    Realizes .exact stepCoordInvGenProg
      (WordEncoding.encode (α := StepCoordParams × ((ℕ × ℕ) × ℕ)))
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      StepCoordInvPre (fun _ _ => 0) := by
  realize [realizes_idCompressorGen, realizes_routerRoundGen]
  all_goals (
    rcases d with ⟨sp, ⟨⟨u_next, id_next⟩, q_next⟩⟩
    obtain ⟨hun, hqn, hbm_lt, his_lt, hrm_lt, hrem_sh, hcoff_fit, hrOff, hid_pre, hcont⟩ := h
    obtain ⟨hxR_fit, hxR_sh_fit, hr_pre, hidm_fit⟩ := hcont _ rfl
    have hpow_rm : Fits w (2 ^ sp.remBitsM) := Nat.pow_lt_pow_right Nat.one_lt_two hrm_lt
    have hpow_bm : Fits w (2 ^ sp.branchBitsM) := Nat.pow_lt_pow_right Nat.one_lt_two hbm_lt
    dsimp only at *
    simp only [Nat.shiftLeft_eq, one_mul] at *)
  all_goals first
    | exact hpow_rm
    | exact hpow_bm
    | exact Nat.one_le_two_pow
    | exact hcoff_fit
    | exact hid_pre
    | exact hxR_fit
    | exact hrOff
    | exact hr_pre
    | exact hidm_fit

/-- Sampling `P.nodeHashSeedBits ℓ` bits via `sampleBitsLoop` (with `SampleBitEnv` instantiated at
`oneConst = 1`) induces the exact uniform distribution `PMF.uniformOfFintype (P.NodeSeed ℓ)` under
`extractNodeSeed`. -/
theorem sampleNodeSeed_law (P : TreeSchedule) {ℓ streamBase n_clmul w nodeBitOff : ℕ}
    (s₀ : Memory.State) (hw_pos : 0 < w) (hcl : clmulChunkBits n_clmul ≤ w)
    (hb_dt : ℓ < P.depth → P.usesDoubleTabRouter ℓ →
      FeistelPerm.childRouterCharBits (FeistelPerm.childRouterChars P.epsInv)
        (P.routerRightUniv ℓ) ≤ w ∧ P.branchBits ℓ ≤ w) :
    let env : SampleBitEnv := ⟨streamBase, w, 1⟩
    (((Memory.spec w).toRandomized.withCoins.run
        (sampleBitsLoop env (P.nodeHashSeedBits ℓ) nodeBitOff) s₀).map
      fun (_, s') => extractNodeSeed P ℓ streamBase nodeBitOff n_clmul w s'.mem) =
      PMF.uniformOfFintype (P.NodeSeed ℓ) := by
  intro env
  have hcomp :
      (fun p : ℕ × Memory.State =>
        extractNodeSeed P ℓ streamBase nodeBitOff n_clmul w p.2.mem) =
      (nodeSeedBitsEquiv P ℓ) ∘
        fun p : ℕ × Memory.State =>
          extractBits env.streamBase nodeBitOff (P.nodeHashSeedBits ℓ) env.w p.2.mem :=
    funext fun ⟨_, s'⟩ => extractNodeSeed_eq_equiv P hcl hb_dt s'.mem
  rw [hcomp, ← PMF.map_comp,
    sampleBitsLoop_law (env := env) hw_pos rfl (P.nodeHashSeedBits ℓ) nodeBitOff s₀,
    PMF.uniformOfFintype_map_equiv]

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

end
