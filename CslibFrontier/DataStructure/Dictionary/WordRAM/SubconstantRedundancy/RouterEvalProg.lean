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
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.TreeRouting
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
(`TrinomialEvalProg`) to regime-switched `TreeSchedule.routerRound` and the self-inverse
`FeistelPerm.idCompressorPerm` map:

1. **Node-seed extraction (`extractRouterSeed`, `extractIdSeed`, `extractNodeSeed`)**: extracts
   `P.RouterSeed ℓ`, `FeistelPerm.IdCompressorSeed`, and `P.NodeSeed ℓ` from arbitrary-offset
   bitstream slices, proving exact equivalences (`routerSeedBitsEquiv`, `idSeedBitsEquiv`,
   `nodeSeedBitsEquiv`) with `extractBits` and word-range congruence laws.
2. **Regime-switched router and ID compressor (`routerRoundGenProg`, `idCompressorGenProg`)**:
   dispatches between `evalDoubleTabGenProg` and `evalTrinomialGenProg` over the 18-word
   `RouterEvalParams` bundle, and evaluates `(xL, xR) ↦ (xL ^^^ f xR, xR)`, certified with
   `Memory.FramedTriple` and parameter-free `Realizes .exact`.

## Main definitions

* `extractRouterSeed`, `extractIdSeed`, `extractNodeSeed`, `routerSeedBitsEquiv`,
  `idSeedBitsEquiv`, `nodeSeedBitsEquiv`: bitstream node-seed extractors and canonical
  bit-vector equivalences.
* `RouterEvalParams`, `routerRoundCost`, `routerScratchSet`: 18-word runtime router parameters,
  worst-case cost budget, and scratch footprint.
* `routerRoundGenProg`, `RouterRoundPre`: regime-switched `TreeSchedule.routerRound` evaluator and
  safety domain.
* `idCompressorGenProg`, `IdCompressorPre`: self-inverse ID compressor evaluator and safety domain.

## Main results

* `extractRouterSeed_eq_equiv`, `extractIdSeed_eq_equiv`, `extractNodeSeed_eq_equiv`,
  `extractRouterSeed_congr`, `extractIdSeed_congr`, `extractNodeSeed_congr`: exact equivalence
  and word-range framing laws for bitstream seed extraction.
* `routerRoundGenProg_framedTriple`, `realizes_routerRoundGen`: framed correctness-and-cost and
  parameter-free `Realizes .exact` certificates across double-tabulation and trinomial regimes.
* `idCompressorGenProg_framedTriple`, `realizes_idCompressorGen`: framed correctness-and-cost
  and parameter-free `Realizes .exact` certificates for `idCompressorGenProg`.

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

/-- Exact agreement between `extractRouterSeed` and `routerSeedBitsEquiv ∘ extractBits`. -/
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

/-- Exact agreement between `extractIdSeed` and `idSeedBitsEquiv ∘ extractBits`. -/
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

/-- Exact agreement between `extractNodeSeed` and `nodeSeedBitsEquiv ∘ extractBits`. -/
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

/-- Word-range congruence for `extractRouterSeed`. -/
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

/-- Word-range congruence for `extractIdSeed`. -/
theorem extractIdSeed_congr (P : TreeSchedule) {ℓ streamBase seedBitOff n_clmul w totalBits : ℕ}
    {mem mem' : ℕ → ℕ} (hw : 0 < w) (hcl : clmulChunkBits n_clmul ≤ w)
    (hbd : seedBitOff + FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ) ≤
      totalBits)
    (heq : ∀ a, streamBase ≤ a → a < streamBase + packedWords totalBits 1 w → mem' a = mem a) :
    extractIdSeed P ℓ streamBase seedBitOff n_clmul w mem' =
      extractIdSeed P ℓ streamBase seedBitOff n_clmul w mem := by
  rw [extractIdSeed_eq_equiv P hcl mem', extractIdSeed_eq_equiv P hcl mem,
    extractBits_congr_mem hw hbd heq]

/-- Word-range congruence for `extractNodeSeed`. -/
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

/-! ## Section 2: Regime-switched router and self-inverse ID compressor -/

/-- Runtime parameter record for regime-switched `TreeSchedule.routerRound` evaluation. -/
structure RouterEvalParams where
  /-- `1` when `P.usesDoubleTabRouter ℓ` holds, `0` otherwise. -/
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

/-- Parameter-free (`¬ReadsWidth`) `Realizes .exact` certificate for `routerRoundGenProg`. -/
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

/-- Parameter-free (`¬ReadsWidth`) `Realizes .exact` certificate for `idCompressorGenProg`. -/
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

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
