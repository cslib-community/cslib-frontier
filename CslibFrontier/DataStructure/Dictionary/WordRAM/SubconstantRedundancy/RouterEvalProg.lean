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
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.NodeSeeds
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArray
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.BitstreamSample
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DoubleTabEvalProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialEvalProg
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize

/-!
# Bitstream-Backed Regime-Switched Router and ID Compressor on the Word RAM

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024], Section 5.1,
`arXiv:2310.20536v1`). Connects `TreeSchedule` node-seed extraction (`BitstreamSample`), the
double-tabulation evaluator (`DoubleTabEvalProg`), and the trinomial polynomial evaluator
(`TrinomialEvalProg`) over `Memory.Prog`:

1. **Node-seed extraction (`extractRouterSeed`, `extractIdSeed`, `extractNodeSeed`)**: extracts
   `P.RouterSeed ℓ`, `FeistelPerm.IdCompressorSeed`, and `P.NodeSeed ℓ` from arbitrary-offset
   bitstream slices, proving exact equivalences (`routerSeedBitsEquiv`, `idSeedBitsEquiv`,
   `nodeSeedBitsEquiv`) with `extractBits` and word-range congruence laws.
2. **Regime-switched dispatch and XOR-hash step (`routerRoundGenProg`, `idCompressorGenProg`)**:
   dispatches between `evalDoubleTabGenProg` and `evalTrinomialGenProg` over the 18-word
   `RouterEvalParams` bundle for generic `doubleTabHash` / `trinomialPolyHash` evaluation, and
   evaluates `(xL, xR) ↦ (xL ^^^ trinomialPolyHash ..., xR)`, certified with `Memory.FramedTriple`
   and parameter-free `Realizes .exact`. Section 3 bridges `TreeSchedule.routerRound` and
   `FeistelPerm.idCompressorRound`; full coordinate-step compilation
   (`FeistelPerm.idCompressorPerm`) follows downstream.

3. **Shared two-call composition and level-generic layout bridge (`LevelCoordWord`,
   `TrinomialLevelLayout`, `RouterLevelLayout`, `IdLevelLayout`)**: packages the 3-word level-`ℓ`
   coordinate record, sequential router/ID composition (`routerThenId_framedTriple`,
   `idThenRouter_framedTriple`), and `TreeSchedule` layout bridges (`TrinomialLevelLayout.half_eq`,
   `routerLevelLayout_valid`, `idLevelLayout_fit_deg`, `routerRound_eq_extractRouterSeed`,
   `idCompressor_eq_extractIdSeed`).

## Main definitions

* `extractRouterSeed`, `extractIdSeed`, `extractNodeSeed`, `routerSeedBitsEquiv`,
  `idSeedBitsEquiv`, `nodeSeedBitsEquiv`: bitstream node-seed extractors and canonical
  bit-vector equivalences.
* `RouterEvalParams`, `routerRoundCost`, `routerScratchSet`, `routerStreamSet`, `routerClmulSet`:
  18-word runtime router parameters, worst-case cost budget, and scratch/stream/table footprints.
* `routerRoundGenProg`, `RouterRoundPre`, `routerRoundEval`, `RouterRoundValid`: generic
  regime-switched `doubleTabHash` / `trinomialPolyHash` dispatcher, safety domain, host-level
  evaluation, and named validity contract.
* `idCompressorGenProg`, `IdCompressorPre`: XOR-hash step `(xL, xR) ↦ (xL ^^^ f xR, xR)` and
  safety domain.
* `LevelCoordWord`, `encLevelCoordWord`, `TrinomialLevelLayout`, `RouterLevelLayout`,
  `IdLevelLayout`: shared 3-word coordinate record and level-generic Word-RAM layout contracts.

## Main results

* `extractRouterSeed_eq_equiv`, `extractIdSeed_eq_equiv`, `extractNodeSeed_eq_equiv`,
  `extractRouterSeed_congr`, `extractIdSeed_congr`, `extractNodeSeed_congr`: exact equivalence
  and word-range framing laws for bitstream seed extraction.
* `RouterRoundValid.w_pos`, `RouterRoundValid.deg_eq`, `RouterRoundValid.of_modifies`,
  `RouterRoundValid.eval_eq_of_modifies`, `RouterRoundValid.scratch_disjoint_stream`,
  `RouterRoundValid.scratch_disjoint_clmul`: validity transport, seed/evaluator invariance, and
  footprint disjointness across both regimes.
* `routerRoundGenProg_framedTriple`, `realizes_routerRoundGen`: framed correctness-and-cost and
  parameter-free `Realizes .exact` certificates across double-tabulation and trinomial regimes.
* `idCompressorGenProg_framedTriple`, `realizes_idCompressorGen`: framed correctness-and-cost
  and parameter-free `Realizes .exact` certificates for `idCompressorGenProg`.
* `routerThenId_framedTriple`, `idThenRouter_framedTriple`: sequential two-call composition across
  disjoint seed-stream and lookup-table footprints.
* `TrinomialLevelLayout.half_eq`, `idLevelLayout_fit_deg`, `routerLevelLayout_valid`,
  `routerRound_eq_extractRouterSeed`, `idCompressor_eq_extractIdSeed`: derived half-limb
  equality, level-generic layout validity, and evaluation bridges.

## References

* [LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.BitstreamSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DoubleTabEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialEvalProg
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.Probability

/-! ## Section 1: Bitstream node-seed extraction and canonical equivalences -/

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
def routerSeedBitsEquiv (P : TreeSchedule) (ℓ : ℕ) :
    (Fin (P.routerSeedBits ℓ) → Fin 2) ≃ P.RouterSeed ℓ :=
  if h : P.usesDoubleTabRouter ℓ then
    let c := FeistelPerm.childRouterChars P.epsInv
    let q := FeistelPerm.childRouterRep P.epsInv P.alphaInv
    let b := FeistelPerm.childRouterCharBits c (P.routerRightUniv ℓ)
    (Equiv.arrowCongr (finCongr (routerSeedBitsEquiv_dt_eq P h)) (Equiv.refl (Fin 2))).trans
      ((doubleTabBitsEquiv c (2 * q * c) b (P.branchBits ℓ)).trans (P.routerSeedDoubleTabEquiv h))
  else
    (Equiv.arrowCongr (finCongr (routerSeedBitsEquiv_tri_eq P h)) (Equiv.refl (Fin 2))).trans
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

/-- Exact agreement between `extractRouterSeed` and `routerSeedBitsEquiv ∘ extractBits`. -/
theorem extractRouterSeed_eq_equiv (P : TreeSchedule) {ℓ streamBase seedBitOff n_clmul w : ℕ}
    (hcl : ¬P.usesDoubleTabRouter ℓ →
      effChunkBits n_clmul (trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ)) ≤ w)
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
  · have hc_le := hcl h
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

/-- Exact agreement between `extractIdSeed` and `idSeedBitsEquiv ∘ extractBits`. -/
theorem extractIdSeed_eq_equiv (P : TreeSchedule) {ℓ streamBase seedBitOff n_clmul w : ℕ}
    (hcl : effChunkBits n_clmul (trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ)) ≤ w)
    (mem : ℕ → ℕ) :
    extractIdSeed P ℓ streamBase seedBitOff n_clmul w mem =
      idSeedBitsEquiv P ℓ
        (extractBits streamBase seedBitOff
          (FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ)) w mem) := by
  let t_step := trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ)
  change extractTrinomialSeed streamBase seedBitOff (effChunkBits n_clmul t_step)
      (effHalfLimbs n_clmul t_step) 2 t_step w (two_mul_effHalfLimbs_mul_effChunkBits _ _) mem =
    trinomialBitsEquiv 2 t_step
      ((Equiv.arrowCongr (finCongr ((FeistelPerm.idCompressorSeedBits_eq _ _).trans rfl))
        (Equiv.refl (Fin 2)))
        (extractBits streamBase seedBitOff
          (FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ)) w mem))
  rw [arrowCongr_finCongr_extractBits, extractTrinomialSeed_eq_trinomialBitsEquiv hcl]
  dsimp only [trinomialDeg]

private theorem nodeHashSeedBits_succ_lt_eq (P : TreeSchedule) {j : ℕ} (hlt : j + 1 < P.depth) :
    P.nodeHashSeedBits (j + 1) =
      FeistelPerm.idCompressorSeedBits (P.idBits (j + 1)) (P.idCompRightUniv (j + 1)) +
        P.routerSeedBits (j + 1) := by
  dsimp only [TreeSchedule.nodeHashSeedBits]
  rw [ite_eq_right (Nat.succ_ne_zero j), ite_eq_left hlt, Nat.add_comm]

private theorem nodeHashSeedBits_succ_ge_eq (P : TreeSchedule) {j : ℕ} (hge : ¬j + 1 < P.depth) :
    P.nodeHashSeedBits (j + 1) =
      FeistelPerm.idCompressorSeedBits (P.idBits (j + 1)) (P.idCompRightUniv (j + 1)) := by
  dsimp only [TreeSchedule.nodeHashSeedBits]
  rw [ite_eq_right (Nat.succ_ne_zero j), ite_eq_right hge, Nat.zero_add]

/-- Canonical equivalence `(Fin (P.nodeHashSeedBits ℓ) → Fin 2) ≃ P.NodeSeed ℓ`. -/
def nodeSeedBitsEquiv (P : TreeSchedule) :
    ∀ ℓ : ℕ, (Fin (P.nodeHashSeedBits ℓ) → Fin 2) ≃ P.NodeSeed ℓ
  | 0 => (routerSeedBitsEquiv P 0).trans P.nodeSeedZeroEquiv
  | j + 1 =>
    let idB := FeistelPerm.idCompressorSeedBits (P.idBits (j + 1)) (P.idCompRightUniv (j + 1))
    if hlt : j + 1 < P.depth then
      (Equiv.arrowCongr (finCongr (nodeHashSeedBits_succ_lt_eq P hlt)) (Equiv.refl (Fin 2))).trans
        (((Fin.appendEquiv idB (P.routerSeedBits (j + 1))).symm).trans
          ((Equiv.prodCongr (idSeedBitsEquiv P (j + 1)) (routerSeedBitsEquiv P (j + 1))).trans
            (P.nodeSeedInnerEquiv hlt)))
    else
      (Equiv.arrowCongr (finCongr (nodeHashSeedBits_succ_ge_eq P hlt)) (Equiv.refl (Fin 2))).trans
        ((idSeedBitsEquiv P (j + 1)).trans (P.nodeSeedLeafEquiv hlt))

/-- Exact agreement between `extractNodeSeed` and `nodeSeedBitsEquiv ∘ extractBits`. -/
theorem extractNodeSeed_eq_equiv (P : TreeSchedule) {ℓ streamBase nodeBitOff n_clmul w : ℕ}
    (hcl_id : ℓ ≠ 0 →
      effChunkBits n_clmul (trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ)) ≤ w)
    (hcl_rt : ℓ < P.depth → ¬P.usesDoubleTabRouter ℓ →
      effChunkBits n_clmul (trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ)) ≤ w)
    (hb_dt : ℓ < P.depth → P.usesDoubleTabRouter ℓ →
      FeistelPerm.childRouterCharBits (FeistelPerm.childRouterChars P.epsInv)
        (P.routerRightUniv ℓ) ≤ w ∧ P.branchBits ℓ ≤ w)
    (mem : ℕ → ℕ) :
    extractNodeSeed P ℓ streamBase nodeBitOff n_clmul w mem =
      nodeSeedBitsEquiv P ℓ (extractBits streamBase nodeBitOff (P.nodeHashSeedBits ℓ) w mem) := by
  cases ℓ with
  | zero =>
    have h0 : 0 < P.depth := Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth
    have hr := extractRouterSeed_eq_equiv P (streamBase := streamBase) (seedBitOff := nodeBitOff)
      (hcl_rt h0) (hb_dt h0) mem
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
        (seedBitOff := nodeBitOff) (hcl_id (Nat.succ_ne_zero j)) mem
      have hrt := extractRouterSeed_eq_equiv P (ℓ := j + 1) (streamBase := streamBase)
        (seedBitOff := nodeBitOff + idB) (hcl_rt hlt) (hb_dt hlt) mem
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
        (seedBitOff := nodeBitOff) (hcl_id (Nat.succ_ne_zero j)) mem
      have heq_leaf := P.nodeSeedLeafEquiv_apply hlt
        (idSeedBitsEquiv P (j + 1) (extractBits streamBase nodeBitOff idB w mem))
      rw [Equiv.trans_apply, arrowCongr_finCongr_extractBits]
      exact (congrArg (TreeSchedule.NodeSeed.leaf hlt) hid).trans heq_leaf.symm

/-- Word-range congruence for `extractRouterSeed`. -/
theorem extractRouterSeed_congr (P : TreeSchedule) {ℓ streamBase seedBitOff n_clmul w totalBits : ℕ}
    {mem mem' : ℕ → ℕ} (hw : 0 < w)
    (hbd : seedBitOff + P.routerSeedBits ℓ ≤ totalBits)
    (heq : ∀ a, streamBase ≤ a → a < streamBase + packedWords totalBits 1 w → mem' a = mem a) :
    extractRouterSeed P ℓ streamBase seedBitOff n_clmul w mem' =
      extractRouterSeed P ℓ streamBase seedBitOff n_clmul w mem := by
  unfold extractRouterSeed
  split_ifs with h
  · have hbd_dt : seedBitOff + FeistelPerm.childRouterChars P.epsInv *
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
        P.branchBits ℓ ≤ totalBits := by
      rw [routerSeedBitsEquiv_dt_eq P h] at hbd
      omega
    exact congrArg (TreeSchedule.RouterSeed.doubleTab h)
      (extractDoubleTabSeed_congr hw hbd_dt heq)
  · have hbd_tri : seedBitOff + 2 * FeistelPerm.childRouterHalfInd (P.nHigh ℓ) *
        (2 * 3 ^ trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ)) ≤ totalBits := by
      rwa [← routerSeedBitsEquiv_tri_eq P h]
    exact congrArg (TreeSchedule.RouterSeed.trinomial h)
      (extractTrinomialSeed_congr hw hbd_tri heq)

/-- Word-range congruence for `extractIdSeed`. -/
theorem extractIdSeed_congr (P : TreeSchedule) {ℓ streamBase seedBitOff n_clmul w totalBits : ℕ}
    {mem mem' : ℕ → ℕ} (hw : 0 < w)
    (hbd : seedBitOff + FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ) ≤
      totalBits)
    (heq : ∀ a, streamBase ≤ a → a < streamBase + packedWords totalBits 1 w → mem' a = mem a) :
    extractIdSeed P ℓ streamBase seedBitOff n_clmul w mem' =
      extractIdSeed P ℓ streamBase seedBitOff n_clmul w mem := by
  unfold extractIdSeed
  have hbd_tri : seedBitOff +
      2 * (2 * 3 ^ trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ)) ≤ totalBits := by
    change seedBitOff + 2 * trinomialDeg (P.idCompRightUniv ℓ) (P.idBits ℓ) ≤ totalBits
    rwa [← FeistelPerm.idCompressorSeedBits_eq]
  exact extractTrinomialSeed_congr hw hbd_tri heq

/-- Word-range congruence for `extractNodeSeed`. -/
theorem extractNodeSeed_congr (P : TreeSchedule) {ℓ streamBase nodeBitOff n_clmul w totalBits : ℕ}
    {mem mem' : ℕ → ℕ} (hw : 0 < w)
    (hbd : nodeBitOff + P.nodeHashSeedBits ℓ ≤ totalBits)
    (heq : ∀ a, streamBase ≤ a → a < streamBase + packedWords totalBits 1 w → mem' a = mem a) :
    extractNodeSeed P ℓ streamBase nodeBitOff n_clmul w mem' =
      extractNodeSeed P ℓ streamBase nodeBitOff n_clmul w mem := by
  cases ℓ with
  | zero =>
    exact congrArg TreeSchedule.NodeSeed.top
      (extractRouterSeed_congr P (totalBits := totalBits) hw hbd heq)
  | succ j =>
    dsimp only [extractNodeSeed]
    split_ifs with hlt
    · let idB := FeistelPerm.idCompressorSeedBits (P.idBits (j + 1)) (P.idCompRightUniv (j + 1))
      have hbd_sum : nodeBitOff + (idB + P.routerSeedBits (j + 1)) ≤ totalBits := by
        rwa [← nodeHashSeedBits_succ_lt_eq P hlt]
      have hid := extractIdSeed_congr P (ℓ := j + 1) (seedBitOff := nodeBitOff)
        (n_clmul := n_clmul) (totalBits := totalBits) hw (by omega) heq
      have hrt := extractRouterSeed_congr P (ℓ := j + 1) (seedBitOff := nodeBitOff + idB)
        (n_clmul := n_clmul) (totalBits := totalBits) hw (by omega) heq
      exact congrArg₂ (TreeSchedule.NodeSeed.inner hlt) hid hrt
    · have hbd_leaf : nodeBitOff + FeistelPerm.idCompressorSeedBits (P.idBits (j + 1))
          (P.idCompRightUniv (j + 1)) ≤ totalBits := by
        rwa [← nodeHashSeedBits_succ_ge_eq P hlt]
      exact congrArg (TreeSchedule.NodeSeed.leaf hlt)
        (extractIdSeed_congr P (ℓ := j + 1) (seedBitOff := nodeBitOff)
          (n_clmul := n_clmul) (totalBits := totalBits) hw hbd_leaf heq)

/-! ## Section 2: Regime-switched hash dispatch and XOR-hash step -/

/-- Runtime parameter record for regime-switched `doubleTabHash` / `trinomialPolyHash`
evaluation. -/
structure RouterEvalParams where
  /-- `1` selects the double-tabulation branch (`evalDoubleTabGenProg`), `0` (or `≠ 1`) selects
  the trinomial branch (`evalTrinomialGenProg`). -/
  usesDoubleTab : ℕ
  /-- Double-tabulation evaluator parameters (used when `usesDoubleTab = 1`). -/
  dt : DoubleTabEvalParams
  /-- Trinomial evaluator parameters (used when `usesDoubleTab ≠ 1`). -/
  tri : TrinomialEvalParams
  deriving DecidableEq

/-- Faithful 18-word register encoding of `RouterEvalParams`. -/
word_enc_structure encRouterEvalParams : RouterEvalParams where
  usesDoubleTab : wordWords, dt : encDoubleTabEvalParams, tri : encTrinomialEvalParams

instance : WordEncoding RouterEvalParams := ⟨18, encRouterEvalParams⟩

/-- Worst-case `Memory.Op` budget of `routerRoundGenProg`. -/
abbrev routerRoundCost (rp : RouterEvalParams) : ℕ :=
  if rp.usesDoubleTab = 1 then
    (2 * rp.dt.c + 2) * rp.dt.d
  else
    trinomialEvalCost rp.tri.halfLimbs rp.tri.kDeg

/-- Scratch footprint of `routerRoundGenProg` (`∅` in the double-tabulation regime). -/
abbrev routerScratchSet (w : ℕ) (rp : RouterEvalParams) : Set ℕ :=
  if rp.usesDoubleTab = 1 then ∅ else triScratchSet w rp.tri

/-- Regime-switched `doubleTabHash` / `trinomialPolyHash` evaluator. -/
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

/-- Seed-stream word range read by `routerRoundGenProg`. -/
abbrev routerStreamSet (w totalBits : ℕ) (rp : RouterEvalParams) : Set ℕ :=
  if rp.usesDoubleTab = 1 then
    Set.Ico rp.dt.streamBase (rp.dt.streamBase + packedWords totalBits 1 w)
  else
    triStreamSet w totalBits rp.tri

/-- Four-Russians `clmul` table word range read by `routerRoundGenProg` (`∅` in double-tab). -/
abbrev routerClmulSet (w : ℕ) (rp : RouterEvalParams) : Set ℕ :=
  if rp.usesDoubleTab = 1 then ∅ else triClmulSet w rp.tri

/-- Host-level value computed by `routerRoundGenProg` across the double-tabulation and trinomial
regimes. -/
@[expose] noncomputable def routerRoundEval (w t_step U : ℕ) (rp : RouterEvalParams)
    (mem : ℕ → ℕ)
    (hdeg : rp.usesDoubleTab ≠ 1 → 2 * rp.tri.halfLimbs * rp.tri.cEff = 2 * 3 ^ t_step)
    (z : Fin U) : ℕ :=
  if h1 : rp.usesDoubleTab = 1 then
    let θ := extractDoubleTabSeed rp.dt.streamBase rp.dt.seedBitOff rp.dt.c rp.dt.d
      rp.dt.b rp.dt.outBits w mem
    (doubleTabHash rp.dt.c rp.dt.d rp.dt.b U rp.dt.outBits θ.1 θ.2 z).val
  else
    let θ := extractTrinomialSeed rp.tri.streamBase rp.tri.seedBitOff rp.tri.cEff
      rp.tri.halfLimbs rp.tri.kDeg t_step w (hdeg h1) mem
    (trinomialPolyHash t_step rp.tri.kDeg U rp.tri.sOut θ z).val

/-- Memory and parameter validity contract for `routerRoundGenProg` across both regimes. -/
structure RouterRoundValid (w totalBits t_step : ℕ) (rp : RouterEvalParams)
    (s : Memory.State) : Prop where
  /-- Word width match in double-tabulation mode. -/
  dt_w_eq : rp.usesDoubleTab = 1 → rp.dt.w = w
  /-- Seed-stream bit bound in double-tabulation mode. -/
  dt_seed_end_le : rp.usesDoubleTab = 1 →
    rp.dt.seedBitOff + rp.dt.c * rp.dt.d * 2 ^ rp.dt.b * rp.dt.b +
      rp.dt.d * 2 ^ rp.dt.b * rp.dt.outBits ≤ totalBits
  /-- Stream allocation bound in double-tabulation mode. -/
  dt_stream_le_frontier : rp.usesDoubleTab = 1 →
    rp.dt.streamBase + packedWords totalBits 1 w ≤ s.frontier
  /-- Trinomial parameter validity in trinomial mode. -/
  tri_vp : rp.usesDoubleTab ≠ 1 → TrinomialParamsValid w totalBits t_step rp.tri s
  /-- Four-Russians `clmul` table representation in trinomial mode. -/
  tri_tab : rp.usesDoubleTab ≠ 1 → ClmulTabRep rp.tri.clmulBase rp.tri.bTri w s.mem
  /-- Word-fit bound for the trinomial degree `2 * 3 ^ t_step`. -/
  tri_fit_deg : rp.usesDoubleTab ≠ 1 → Fits w (2 * 3 ^ t_step)

namespace RouterRoundValid

/-- Positivity of `w` from `RouterRoundValid` and `Memory.WellFormed`. -/
theorem w_pos {w totalBits t_step : ℕ} {rp : RouterEvalParams} {s : Memory.State}
    (hr : RouterRoundValid w totalBits t_step rp s) (hwf : Memory.WellFormed w s) : 0 < w := by
  by_cases h1 : rp.usesDoubleTab = 1
  · exact Bitstream.pos_of_packedWords_le hwf (hr.dt_stream_le_frontier h1)
  · exact (hr.tri_vp h1).w_pos

/-- Limb-degree identity `2 * halfLimbs * cEff = 2 * 3 ^ t_step` in the trinomial regime. -/
theorem deg_eq {w totalBits t_step : ℕ} {rp : RouterEvalParams} {s : Memory.State}
    (hr : RouterRoundValid w totalBits t_step rp s) (h0 : rp.usesDoubleTab ≠ 1) :
    2 * rp.tri.halfLimbs * rp.tri.cEff = 2 * 3 ^ t_step :=
  (hr.tri_vp h0).two_mul_halfLimbs_mul_cEff

/-- Transport `RouterRoundValid` across `Memory.Modifies S` when `S` is disjoint from
`routerClmulSet`. -/
theorem of_modifies {w totalBits t_step : ℕ} {rp : RouterEvalParams}
    {s s' : Memory.State} {S : Set ℕ} (hr : RouterRoundValid w totalBits t_step rp s)
    (hmod : Memory.Modifies S s s') (hdisj : Disjoint S (routerClmulSet w rp)) :
    RouterRoundValid w totalBits t_step rp s' where
  dt_w_eq := hr.dt_w_eq
  dt_seed_end_le := hr.dt_seed_end_le
  dt_stream_le_frontier h1 := (hr.dt_stream_le_frontier h1).trans hmod.1
  tri_vp h0 := (hr.tri_vp h0).with_frontier hmod.1
  tri_tab h0 := (hr.tri_vp h0).clmulTabRep_of_modifies (hr.tri_tab h0) hmod
    (by simpa only [routerClmulSet, ite_eq_right h0] using hdisj)
  tri_fit_deg := hr.tri_fit_deg

/-- Invariance of `routerRoundEval` across `Memory.Modifies S` when `S` is disjoint from
`routerStreamSet`. -/
theorem eval_eq_of_modifies {w totalBits t_step U : ℕ} {rp : RouterEvalParams}
    {s s' : Memory.State} {S : Set ℕ} (hr : RouterRoundValid w totalBits t_step rp s)
    (hwf : Memory.WellFormed w s) (hmod : Memory.Modifies S s s')
    (hdisj : Disjoint S (routerStreamSet w totalBits rp)) (z : Fin U) :
    routerRoundEval w t_step U rp s'.mem hr.deg_eq z =
      routerRoundEval w t_step U rp s.mem hr.deg_eq z := by
  dsimp only [routerRoundEval]
  split_ifs with h1
  · have hd : Disjoint S
        (Set.Ico rp.dt.streamBase (rp.dt.streamBase + packedWords totalBits 1 w)) := by
      simpa only [routerStreamSet, ite_eq_left h1] using hdisj
    have hdt_eq := extractDoubleTabSeed_congr (hr.w_pos hwf) (hr.dt_seed_end_le h1)
      fun a hlo hhi =>
        hmod.mem_eq_of_disjoint hd (lt_of_lt_of_le hhi (hr.dt_stream_le_frontier h1)) ⟨hlo, hhi⟩
    rw [hdt_eq]
  · have htri_eq := extractTrinomialSeed_of_modifies (hr.tri_vp h1) (hr.deg_eq h1) hmod
      (by simpa only [routerStreamSet, ite_eq_right h1] using hdisj)
    rw [htri_eq]

/-- Router scratch writes are disjoint from `routerStreamSet`. -/
theorem scratch_disjoint_stream {w totalBits t_step : ℕ} {rp : RouterEvalParams}
    {s : Memory.State} (hr : RouterRoundValid w totalBits t_step rp s) :
    Disjoint (routerScratchSet w rp) (routerStreamSet w totalBits rp) := by
  by_cases h1 : rp.usesDoubleTab = 1
  · simp only [routerScratchSet, ite_eq_left h1]
    exact Set.empty_disjoint _
  · simpa only [routerScratchSet, routerStreamSet, ite_eq_right h1] using
      triScratch_disjoint_stream (hr.tri_vp h1)

/-- Router scratch writes are disjoint from `routerClmulSet`. -/
theorem scratch_disjoint_clmul {w totalBits t_step : ℕ} {rp : RouterEvalParams}
    {s : Memory.State} (hr : RouterRoundValid w totalBits t_step rp s) :
    Disjoint (routerScratchSet w rp) (routerClmulSet w rp) := by
  by_cases h1 : rp.usesDoubleTab = 1
  · simp only [routerScratchSet, ite_eq_left h1]
    exact Set.empty_disjoint _
  · simpa only [routerScratchSet, routerClmulSet, ite_eq_right h1] using
      triScratch_disjoint_clmul (hr.tri_vp h1)

end RouterRoundValid

/-- `Memory.FramedTriple` specification of `routerRoundGenProg` across both regimes. -/
theorem routerRoundGenProg_framedTriple {w totalBits t_step U : ℕ} {rp : RouterEvalParams}
    {z : Fin U} {s₀ : Memory.State} (hr : RouterRoundValid w totalBits t_step rp s₀)
    (hz_fit : rp.usesDoubleTab ≠ 1 → Fits w z.val)
    (hz_deg : rp.usesDoubleTab ≠ 1 → z.val < 2 ^ (2 * 3 ^ t_step))
    (hwf₀ : Memory.WellFormed w s₀) :
    Memory.FramedTriple w s₀ (routerRoundGenProg (rp, z.val)) (routerRoundCost rp)
      (routerScratchSet w rp) fun r t =>
        r = routerRoundEval w t_step U rp s₀.mem hr.deg_eq z ∧
        t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  unfold routerRoundGenProg
  dsimp only [routerRoundCost, routerScratchSet, routerRoundEval]
  split_ifs with h1
  · have hft := evalDoubleTabGenProg_framedTriple (hr.dt_w_eq h1) (hr.w_pos hwf₀)
      (hr.dt_seed_end_le h1) (hr.dt_stream_le_frontier h1) (z := z)
    refine hft.mono le_rfl fun r t ⟨hres, ht⟩ => ?_
    subst ht
    exact ⟨hres, rfl, hwf₀⟩
  · have hft := evalTrinomialGenProg_framedTriple (hr.tri_vp h1) hwf₀ (hr.tri_tab h1)
      (hz_fit h1) (hz_deg h1) (hr.tri_fit_deg h1) (z := z)
    exact hft

/-- Parameter-free (`¬ReadsWidth`) `Realizes .exact` certificate for `routerRoundGenProg`. -/
theorem realizes_routerRoundGen :
    Realizes .exact routerRoundGenProg
      (WordEncoding.encode (α := RouterEvalParams × ℕ))
      (WordEncoding.encode (α := ℕ))
      RouterRoundPre (fun _ _ => 0) := by
  realize [realizes_evalDoubleTabGen, realizes_evalTrinomialGen]
  all_goals (
    rcases d with ⟨rp, zVal⟩
    try dsimp only at *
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

/-- XOR-hash step `(xL, xR) ↦ (xL ^^^ trinomialPolyHash ... xR, xR)` (the Feistel primitive
underlying `FeistelPerm.idCompressorPerm`). -/
def idCompressorGenProg : TrinomialEvalParams × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (tp, (xL, xR)) => do
    let f ← evalTrinomialGenProg (tp, xR)
    pure (xL ^^^ f, xR)

/-- Safety domain for `idCompressorGenProg`. -/
@[expose] def IdCompressorPre (w : ℕ) : TrinomialEvalParams × (ℕ × ℕ) → Memory.State → Prop
  | (tp, (_, xR)), s => EvalTrinomialPre w (tp, xR) s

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

/-- Parameter-free (`¬ReadsWidth`) `Realizes .exact` certificate for `idCompressorGenProg`. -/
theorem realizes_idCompressorGen :
    Realizes .exact idCompressorGenProg
      (WordEncoding.encode (α := TrinomialEvalParams × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      IdCompressorPre (fun _ _ => 0) := by
  realize [realizes_evalTrinomialGen]
  all_goals (
    rcases d with ⟨tp, ⟨xL, xR⟩⟩
    dsimp only at *
    obtain ⟨totalBits, t_step, hvp, htab, hxR, hxR_deg, hfit_deg⟩ := h
    have hxL : Fits w xL := by
      have h10 := hwords (Fin.natAdd (WordEncoding.width TrinomialEvalParams)
        (Fin.castAdd (WordEncoding.width ℕ) 0))
      change Fits w (appendWords (WordEncoding.encode (α := TrinomialEvalParams))
        (appendWords (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := ℕ)))
        (tp, (xL, xR))
        (Fin.natAdd (WordEncoding.width TrinomialEvalParams)
          (Fin.castAdd (WordEncoding.width ℕ) 0))) at h10
      rw [appendWords_natAdd, appendWords_castAdd] at h10
      exact h10)
  all_goals first
    | exact ⟨totalBits, t_step, hvp, htab, hxR, hxR_deg, hfit_deg⟩
    | (have hft := evalTrinomialGenProg_framedTriple hvp hmem htab hxR hxR_deg hfit_deg
         (z := (⟨xR, Nat.lt_succ_self xR⟩ : Fin (xR + 1)))
       obtain ⟨_, _, _, hr, _⟩ := framedTriple_iff_realization.mp hft
       rw [hr]
       exact Nat.xor_lt_two_pow hxL ((trinomialPolyHash _ _ _ _ _ _).isLt.trans
         (Nat.pow_lt_pow_right Nat.one_lt_two hvp.sOut_lt_w)))

/-! ## Section 3: Shared coordinate record, two-call composition, and level-generic layout bridge -/

/-- 3-word register representation of a level-`ℓ` coordinate matching `TreeSchedule.LevelCoord`. -/
structure LevelCoordWord where
  /-- Node index at level `ℓ`. -/
  node : ℕ
  /-- Compressed ID at level `ℓ`. -/
  id : ℕ
  /-- Quotient at level `ℓ`. -/
  quot : ℕ
  deriving DecidableEq

/-- Faithful 3-word register encoding of `LevelCoordWord`. -/
word_enc_structure encLevelCoordWord : LevelCoordWord where
  node : wordWords, id : wordWords, quot : wordWords

instance : WordEncoding LevelCoordWord := ⟨3, encLevelCoordWord⟩

/-- Sequential router-then-ID `Memory.FramedTriple` composition across both router regimes. -/
theorem routerThenId_framedTriple {w totalBitsR t_stepR U_R totalBitsI t_stepI U_I : ℕ}
    {rp : RouterEvalParams} {zR : Fin U_R} {tp_id : TrinomialEvalParams} {xL' : ℕ} {zI : Fin U_I}
    {s₀ : Memory.State} {γ : Type} (out : ℕ → ℕ × ℕ → γ)
    (hr : RouterRoundValid w totalBitsR t_stepR rp s₀)
    (hzR_fit : rp.usesDoubleTab ≠ 1 → Fits w zR.val)
    (hzR_deg : rp.usesDoubleTab ≠ 1 → zR.val < 2 ^ (2 * 3 ^ t_stepR))
    (hvpI : TrinomialParamsValid w totalBitsI t_stepI tp_id s₀)
    (htabI : ClmulTabRep tp_id.clmulBase tp_id.bTri w s₀.mem)
    (hzI_fit : Fits w zI.val) (hzI_deg : zI.val < 2 ^ (2 * 3 ^ t_stepI))
    (hfit_degI : Fits w (2 * 3 ^ t_stepI)) (hwf₀ : Memory.WellFormed w s₀)
    (hdisj_stream : Disjoint (routerScratchSet w rp) (triStreamSet w totalBitsI tp_id))
    (hdisj_clmul : Disjoint (routerScratchSet w rp) (triClmulSet w tp_id))
    (cont : ℕ → Memory.Prog (ℕ × ℕ))
    (hcont : ∀ f_r, f_r = routerRoundEval w t_stepR U_R rp s₀.mem hr.deg_eq zR →
      cont f_r = idCompressorGenProg (tp_id, (xL', zI.val))) :
    let fR_val := routerRoundEval w t_stepR U_R rp s₀.mem hr.deg_eq zR
    let θ_id := extractTrinomialSeed tp_id.streamBase tp_id.seedBitOff tp_id.cEff
      tp_id.halfLimbs tp_id.kDeg t_stepI w hvpI.two_mul_halfLimbs_mul_cEff s₀.mem
    let idRes := (xL' ^^^ (trinomialPolyHash t_stepI tp_id.kDeg U_I tp_id.sOut θ_id zI).val,
      zI.val)
    Memory.FramedTriple w s₀
      (do
        let r₁ ← routerRoundGenProg (rp, zR.val)
        let r₂ ← cont r₁
        pure (out r₁ r₂))
      (routerRoundCost rp + trinomialEvalCost tp_id.halfLimbs tp_id.kDeg)
      (routerScratchSet w rp ∪ triScratchSet w tp_id)
      fun r t => r = out fR_val idRes ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  intro fR_val θ_id idRes
  have hR := routerRoundGenProg_framedTriple hr hzR_fit hzR_deg hwf₀
  refine hR.call Set.subset_union_left fun f_r t₁ ⟨hf_r, hfr₁, hwf₁⟩ hmod₁ => ?_
  rw [hf_r, hcont _ rfl]
  have htab₁ := hvpI.clmulTabRep_of_modifies htabI hmod₁ hdisj_clmul
  have hθ_eq := extractTrinomialSeed_of_modifies hvpI hvpI.two_mul_halfLimbs_mul_cEff hmod₁
    hdisj_stream
  have hI := idCompressorGenProg_framedTriple (xL := xL') (hvpI.with_frontier hfr₁.symm.le) hwf₁
    htab₁ hzI_fit hzI_deg hfit_degI
  rw [bind_pure_comp]
  exact ((hI.frame_mono Set.subset_union_right).mono le_rfl fun r₂ t₂ ⟨hr₂, hfr₂, hwf₂⟩ =>
    ⟨by rw [hr₂, hθ_eq], hfr₂.trans hfr₁, hwf₂⟩).map (out fR_val)

/-- Sequential ID-then-router `Memory.FramedTriple` composition across both router regimes. -/
theorem idThenRouter_framedTriple {w totalBitsI t_stepI U_I totalBitsR t_stepR U_R : ℕ}
    {tp_id : TrinomialEvalParams} {xL' : ℕ} {zI : Fin U_I} {rp : RouterEvalParams}
    {zR : Fin U_R} {s₀ : Memory.State} {γ : Type} (out : ℕ → ℕ → γ)
    (hvpI : TrinomialParamsValid w totalBitsI t_stepI tp_id s₀)
    (htabI : ClmulTabRep tp_id.clmulBase tp_id.bTri w s₀.mem)
    (hzI_fit : Fits w zI.val) (hzI_deg : zI.val < 2 ^ (2 * 3 ^ t_stepI))
    (hfit_degI : Fits w (2 * 3 ^ t_stepI)) (hwf₀ : Memory.WellFormed w s₀)
    (hr : RouterRoundValid w totalBitsR t_stepR rp s₀)
    (hzR_fit : rp.usesDoubleTab ≠ 1 → Fits w zR.val)
    (hzR_deg : rp.usesDoubleTab ≠ 1 → zR.val < 2 ^ (2 * 3 ^ t_stepR))
    (hdisj_stream : Disjoint (triScratchSet w tp_id) (routerStreamSet w totalBitsR rp))
    (hdisj_clmul : Disjoint (triScratchSet w tp_id) (routerClmulSet w rp))
    (cont : ℕ × ℕ → Memory.Prog ℕ)
    (hcont : ∀ primL,
      let θ_id := extractTrinomialSeed tp_id.streamBase tp_id.seedBitOff tp_id.cEff
        tp_id.halfLimbs tp_id.kDeg t_stepI w hvpI.two_mul_halfLimbs_mul_cEff s₀.mem
      primL = xL' ^^^ (trinomialPolyHash t_stepI tp_id.kDeg U_I tp_id.sOut θ_id zI).val →
      cont (primL, zI.val) = routerRoundGenProg (rp, zR.val)) :
    let θ_id := extractTrinomialSeed tp_id.streamBase tp_id.seedBitOff tp_id.cEff
      tp_id.halfLimbs tp_id.kDeg t_stepI w hvpI.two_mul_halfLimbs_mul_cEff s₀.mem
    let primL := xL' ^^^ (trinomialPolyHash t_stepI tp_id.kDeg U_I tp_id.sOut θ_id zI).val
    let fR_val := routerRoundEval w t_stepR U_R rp s₀.mem hr.deg_eq zR
    Memory.FramedTriple w s₀
      (do
        let r₁ ← idCompressorGenProg (tp_id, (xL', zI.val))
        let r₂ ← cont r₁
        pure (out r₁.1 r₂))
      (trinomialEvalCost tp_id.halfLimbs tp_id.kDeg + routerRoundCost rp)
      (triScratchSet w tp_id ∪ routerScratchSet w rp)
      fun r t => r = out primL fR_val ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  intro θ_id primL fR_val
  have hI := idCompressorGenProg_framedTriple (xL := xL') hvpI hwf₀ htabI hzI_fit hzI_deg hfit_degI
  refine hI.call Set.subset_union_left fun r₁ t₁ ⟨hr₁, hfr₁, hwf₁⟩ hmod₁ => ?_
  rw [hr₁, hcont _ rfl]
  have hr₁' := hr.of_modifies hmod₁ hdisj_clmul
  have hR := routerRoundGenProg_framedTriple hr₁' hzR_fit hzR_deg hwf₁
  have heval := hr.eval_eq_of_modifies hwf₀ hmod₁ hdisj_stream zR
  rw [bind_pure_comp]
  exact ((hR.frame_mono Set.subset_union_right).mono le_rfl fun r₂ t₂ ⟨hr₂, hfr₂, hwf₂⟩ =>
    ⟨by rw [hr₂, heval], hfr₂.trans hfr₁, hwf₂⟩).map (out primL)

/-- Shared Word-RAM trinomial layout contract for a level step with output universe `U`,
output bit width `sOut`, and polynomial degree bound `kDeg`. -/
structure TrinomialLevelLayout (streamBase bitOff n_clmul w totalBits U sOut kDeg : ℕ)
    (tp : TrinomialEvalParams) (s : Memory.State) : Prop where
  /-- Trinomial parameter validity against `s`. -/
  vp : TrinomialParamsValid w totalBits (trinomialStep U sOut) tp s
  /-- Four-Russians `clmul` table representation against `s.mem`. -/
  tab : ClmulTabRep tp.clmulBase tp.bTri w s.mem
  /-- Seed-stream base word address equality. -/
  stream_eq : tp.streamBase = streamBase
  /-- Bitstream start offset equality. -/
  off_eq : tp.seedBitOff = bitOff
  /-- Effective chunk bit width equality. -/
  cEff_eq : tp.cEff = ClmulTabProg.effChunkBits n_clmul (trinomialStep U sOut)
  /-- Polynomial degree bound equality. -/
  kDeg_eq : tp.kDeg = kDeg
  /-- Output bit width equality. -/
  sOut_eq : tp.sOut = sOut

/-- Derived half-limb count equality from `TrinomialParamsValid.halfLimbs_mul_cEff` and
`TrinomialLevelLayout.cEff_eq`. -/
theorem TrinomialLevelLayout.half_eq {streamBase bitOff n_clmul w totalBits U sOut kDeg : ℕ}
    {tp : TrinomialEvalParams} {s : Memory.State}
    (hlay : TrinomialLevelLayout streamBase bitOff n_clmul w totalBits U sOut kDeg tp s) :
    tp.halfLimbs = effHalfLimbs n_clmul (trinomialStep U sOut) := by
  refine Nat.eq_of_mul_eq_mul_right (effChunkBits_pos n_clmul (trinomialStep U sOut)) ?_
  calc
    tp.halfLimbs * effChunkBits n_clmul (trinomialStep U sOut)
        = tp.halfLimbs * tp.cEff := by rw [← hlay.cEff_eq]
    _ = 3 ^ trinomialStep U sOut := hlay.vp.halfLimbs_mul_cEff
    _ = effHalfLimbs n_clmul (trinomialStep U sOut) *
          effChunkBits n_clmul (trinomialStep U sOut) :=
        (effHalfLimbs_mul_effChunkBits n_clmul (trinomialStep U sOut)).symm

private theorem trinomialLevelLayout_hash_eq
    {streamBase bitOff n_clmul w totalBits U sOut kDeg : ℕ}
    {tp : TrinomialEvalParams} {s : Memory.State}
    (hlay : TrinomialLevelLayout streamBase bitOff n_clmul w totalBits U sOut kDeg tp s)
    (hdeg : 2 * tp.halfLimbs * tp.cEff = 2 * 3 ^ trinomialStep U sOut)
    (z : Fin U) :
    (trinomialPolyHash (trinomialStep U sOut) kDeg U sOut
      (extractTrinomialSeed streamBase bitOff
        (ClmulTabProg.effChunkBits n_clmul (trinomialStep U sOut))
        (effHalfLimbs n_clmul (trinomialStep U sOut)) kDeg (trinomialStep U sOut) w
        (two_mul_effHalfLimbs_mul_effChunkBits n_clmul (trinomialStep U sOut)) s.mem) z).val =
    (trinomialPolyHash (trinomialStep U sOut) tp.kDeg U tp.sOut
      (extractTrinomialSeed tp.streamBase tp.seedBitOff tp.cEff tp.halfLimbs tp.kDeg
        (trinomialStep U sOut) w hdeg s.mem) z).val := by
  have hs := hlay.stream_eq
  have ho := hlay.off_eq
  have hc := hlay.cEff_eq
  have hh := hlay.half_eq
  have hk := hlay.kDeg_eq
  have hsOut := hlay.sOut_eq
  rcases tp with ⟨w', sb, sbo, cb, bt, scb, ce, hl, kd, so⟩
  dsimp only at hs ho hc hh hk hsOut
  subst hs ho hc hh hk hsOut
  rfl

/-- Concrete Word-RAM layout realizing `P.routerRound ℓ (extractRouterSeed ...)` at `rp`. -/
structure RouterLevelLayout (P : TreeSchedule) (ℓ streamBase bitOff n_clmul w totalBits : ℕ)
    (rp : RouterEvalParams) (s : Memory.State) : Prop where
  /-- Regime flag agreement with `P.usesDoubleTabRouter ℓ`. -/
  uses_iff : rp.usesDoubleTab = 1 ↔ P.usesDoubleTabRouter ℓ
  /-- Double-tabulation bundle equality and bitstream bounds. -/
  dt_spec : P.usesDoubleTabRouter ℓ →
    rp.dt = ⟨w, streamBase, bitOff, FeistelPerm.childRouterChars P.epsInv,
      2 * FeistelPerm.childRouterRep P.epsInv P.alphaInv * FeistelPerm.childRouterChars P.epsInv,
      FeistelPerm.childRouterCharBits (FeistelPerm.childRouterChars P.epsInv)
        (P.routerRightUniv ℓ), P.branchBits ℓ⟩ ∧
    bitOff + P.routerSeedBits ℓ ≤ totalBits ∧
    streamBase + packedWords totalBits 1 w ≤ s.frontier
  /-- Trinomial layout specialization at the router output universe, branch width, and degree. -/
  tri_spec : ¬P.usesDoubleTabRouter ℓ →
    TrinomialLevelLayout streamBase bitOff n_clmul w totalBits
      (P.routerRightUniv ℓ) (P.branchBits ℓ)
      (2 * FeistelPerm.childRouterHalfInd (P.nHigh ℓ)) rp.tri s

/-- Concrete Word-RAM layout realizing `FeistelPerm.idCompressorRound` on `extractIdSeed` at
`tp`. -/
abbrev IdLevelLayout (P : TreeSchedule) (ℓ streamBase bitOff n_clmul w totalBits : ℕ)
    (tp : TrinomialEvalParams) (s : Memory.State) : Prop :=
  TrinomialLevelLayout streamBase bitOff n_clmul w totalBits
    (P.idCompRightUniv ℓ) (P.idBits ℓ) 2 tp s

private theorem fits_deg_of_trinomial {w totalBits t_step : ℕ} {tp : TrinomialEvalParams}
    {s : Memory.State} (hvp : TrinomialParamsValid w totalBits t_step tp s) (hk : 1 ≤ tp.kDeg) :
    Fits w (2 * 3 ^ t_step) := by
  have hle : 2 * 3 ^ t_step ≤ tp.kDeg * (2 * 3 ^ t_step) := Nat.le_mul_of_pos_left _ hk
  exact lt_of_le_of_lt (hle.trans ((Nat.le_add_left _ _).trans hvp.seed_end_le)) hvp.fits_totalBits

/-- Degree-bound word fit `Fits w (2 * 3 ^ t_step)` implied by `IdLevelLayout`. -/
theorem idLevelLayout_fit_deg {P : TreeSchedule} {ℓ streamBase bitOff n_clmul w : ℕ}
    {totalBits : ℕ} {tp : TrinomialEvalParams} {s : Memory.State}
    (hlay : IdLevelLayout P ℓ streamBase bitOff n_clmul w totalBits tp s) :
    Fits w (2 * 3 ^ trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ)) :=
  fits_deg_of_trinomial hlay.vp (by
    rw [hlay.kDeg_eq]
    decide)

/-- Build `RouterRoundValid` from `RouterLevelLayout` across both router regimes. -/
theorem routerLevelLayout_valid {P : TreeSchedule} {ℓ streamBase bitOff n_clmul w : ℕ}
    {totalBits : ℕ} {rp : RouterEvalParams} {s : Memory.State}
    (hlay : RouterLevelLayout P ℓ streamBase bitOff n_clmul w totalBits rp s) :
    RouterRoundValid w totalBits (trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ)) rp s where
  dt_w_eq h1 := by rw [(hlay.dt_spec (hlay.uses_iff.mp h1)).1]
  dt_seed_end_le h1 := by
    obtain ⟨hdt_eq, hbd, -⟩ := hlay.dt_spec (hlay.uses_iff.mp h1)
    rw [routerSeedBitsEquiv_dt_eq P (hlay.uses_iff.mp h1)] at hbd
    rw [hdt_eq]
    dsimp only
    omega
  dt_stream_le_frontier h1 := by
    obtain ⟨hdt_eq, -, hfr⟩ := hlay.dt_spec (hlay.uses_iff.mp h1)
    rw [hdt_eq]
    exact hfr
  tri_vp h0 := (hlay.tri_spec fun h => h0 (hlay.uses_iff.mpr h)).vp
  tri_tab h0 := (hlay.tri_spec fun h => h0 (hlay.uses_iff.mpr h)).tab
  tri_fit_deg h0 := by
    have htri := hlay.tri_spec fun h => h0 (hlay.uses_iff.mpr h)
    have hk_pos : 1 ≤ rp.tri.kDeg := by
      rw [htri.kDeg_eq, FeistelPerm.childRouterHalfInd_eq]
      omega
    exact fits_deg_of_trinomial htri.vp hk_pos

/-- Equivalence between `TreeSchedule.routerRound` on `extractRouterSeed` and `routerRoundEval`. -/
theorem routerRound_eq_extractRouterSeed {P : TreeSchedule}
    {ℓ streamBase bitOff n_clmul w totalBits : ℕ} {rp : RouterEvalParams} {s : Memory.State}
    (hlay : RouterLevelLayout P ℓ streamBase bitOff n_clmul w totalBits rp s)
    (z : Fin (P.routerRightUniv ℓ)) :
    (P.routerRound ℓ (extractRouterSeed P ℓ streamBase bitOff n_clmul w s.mem) z).val =
      routerRoundEval w (trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ))
        (P.routerRightUniv ℓ) rp s.mem (routerLevelLayout_valid hlay).deg_eq z := by
  unfold extractRouterSeed routerRoundEval
  split_ifs with h1 h2 h3
  · rw [TreeSchedule.routerRound_doubleTab, FeistelPerm.childRouterRound_apply,
      (hlay.dt_spec h1).1]
  · exact absurd (hlay.uses_iff.mpr h1) h2
  · exact absurd (hlay.uses_iff.mp h3) h1
  · have hrt : ∀ seed : P.SmallRouterSeed ℓ, (P.routerRound ℓ (.trinomial h1 seed) z).val =
        (trinomialPolyHash (trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ))
          (2 * FeistelPerm.childRouterHalfInd (P.nHigh ℓ))
          (P.routerRightUniv ℓ) (P.branchBits ℓ) seed z).val := fun seed =>
      congrArg Fin.val (TreeSchedule.routerRound_trinomial P ℓ h1 seed z)
    dsimp only [TreeSchedule.SmallRouterSeed, trinomialDeg] at hrt
    rw [hrt]
    exact trinomialLevelLayout_hash_eq (hlay.tri_spec h1)
      ((routerLevelLayout_valid hlay).deg_eq h3) z

/-- Equivalence between `FeistelPerm.idCompressorRound` on `extractIdSeed` and
`trinomialPolyHash`. -/
theorem idCompressor_eq_extractIdSeed {P : TreeSchedule} {ℓ streamBase bitOff n_clmul w : ℕ}
    {totalBits : ℕ} {tp : TrinomialEvalParams} {s : Memory.State}
    (hlay : IdLevelLayout P ℓ streamBase bitOff n_clmul w totalBits tp s)
    (z : Fin (P.idCompRightUniv ℓ)) :
    (FeistelPerm.idCompressorRound (P.idBits ℓ) (P.idCompRightUniv ℓ)
        (extractIdSeed P ℓ streamBase bitOff n_clmul w s.mem) z).val =
      (trinomialPolyHash (trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ)) tp.kDeg
        (P.idCompRightUniv ℓ) tp.sOut
        (extractTrinomialSeed tp.streamBase tp.seedBitOff tp.cEff tp.halfLimbs tp.kDeg
          (trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ)) w hlay.vp.two_mul_halfLimbs_mul_cEff
          s.mem) z).val := by
  rw [FeistelPerm.idCompressorRound_apply]
  exact trinomialLevelLayout_hash_eq hlay hlay.vp.two_mul_halfLimbs_mul_cEff z

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
