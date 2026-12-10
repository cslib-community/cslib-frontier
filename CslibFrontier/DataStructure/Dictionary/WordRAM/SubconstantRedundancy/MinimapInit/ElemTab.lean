/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInit.Layout
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpLayout
import CslibFrontier.Foundations.Combinatorics.CentralBinomial
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg
import CslibFrontier.Tactic.WramOmega

/-!
# Shared `Minimap` Element Unranking Table Initialization on the Word RAM

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024];
[arXiv:2310.20536v1, §3.4, proof of Lemma 3.7](https://arxiv.org/html/2310.20536v1#S3.SS4)):
in that construction, sorted subset ID lists serve as inputs to the shared lookup entries.
Compiling and verifying `initElemProg` over `MinimapElemEnv` (`MinimapInit.Layout`) provides an
original initializer for those sorted ID lists: given a populated persistent Pascal table
(`ChooseTabRep`), it unranks each `nLeaf`-element subset index `subIdx < base.chooseUn` into
`[elemOff, elemEndBit)` in strictly increasing `idBits`-bit order (`ElemTabRep`), leaving full
lookup-table construction and the dynamic dictionary open under `#5349`. The deterministic
`initElemCost = 6 * uLeaf * chooseUn` bound counts Word-RAM memory operations (at most `2` for
the Pascal read and `4` when writing a selected ID), separate from native Word-RAM instruction cost
(`C * (memoryCost + 1)`) and the `work = 0` parameter of `realizes_initElem`; the `WordEncoding`
wrapper, validity bundle, and realizations here are original formalization infrastructure.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapElemEnv.writeRegion`:
  conservative word range covering the allocated shared-table, `chooseTab`, and `elemTab`
  bitstream up to `writeEndBit`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapElemEnv.Valid`: bit-width
  and slice-disjointness validity predicate extending `MinimapInitEnv.Valid`, preserving both
  `chooseTab` and `powK` (`[mmTabBitOff, mmSubTabOff)`) for sequential composition after
  `initPowKProg` and `initChooseProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ElemTabRep`: invariant for the
  scratch unranked element table `elemTab`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.initElemCost`: worst-case memory
  operation bound `6 * uLeaf * chooseUn` for `initElemProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InitElemPre`: precondition for
  `initElemProg` at word width `w`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.initElemProg`: parameter-free
  Word-RAM program initializing `elemTab`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapElemEnv.elemEntry_bounds`:
  places entry `(subIdx, outPos)` inside `[elemOff, elemEndBit)`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.card_filter_lt_orderEmbOfFin`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.count_true_take_of_iff`:
  order-embedding prefix count and boolean indicator prefix-count combinatorics.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.realizes_initElem`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.initElemProg_framedTriple`:
  uniform `Realizes .exact` and `Memory.FramedTriple` certificates establishing `ElemTabRep`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp (mul_add_lt_mul_bound)
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.Tactic

/-- End bit offset of the `elemTab` table (`chooseUn * nLeaf` entries of `idBits` bits). -/
@[expose] def MinimapElemEnv.elemEndBit (env : MinimapElemEnv) : ℕ :=
  env.elemOff + env.base.chooseUn * env.base.ctx.env.nLeaf * env.idBits

attribute [local wram_arith] MinimapElemEnv.elemEndBit MinimapInitEnv.chooseEndBit DisjointIntervals

/-- Bit-interval bounds for entry `(subIdx, outPos)` inside `[elemOff, elemEndBit)`. -/
theorem MinimapElemEnv.elemEntry_bounds (env : MinimapElemEnv) {subIdx outPos : ℕ}
    (hsub : subIdx < env.base.chooseUn) (hop_lt : outPos < env.base.ctx.env.nLeaf) :
    env.elemOff + subIdx * env.base.ctx.env.nLeaf * env.idBits ≤
      env.elemOff + (subIdx * env.base.ctx.env.nLeaf + outPos) * env.idBits ∧
    env.elemOff + (subIdx * env.base.ctx.env.nLeaf + outPos) * env.idBits + env.idBits ≤
      env.elemOff + (subIdx + 1) * env.base.ctx.env.nLeaf * env.idBits ∧
    env.elemOff + (subIdx + 1) * env.base.ctx.env.nLeaf * env.idBits ≤ env.elemEndBit := by
  have h1 : subIdx * env.base.ctx.env.nLeaf * env.idBits ≤
      (subIdx * env.base.ctx.env.nLeaf + outPos) * env.idBits := by
    rw [Nat.add_mul]
    omega
  have h2 : (subIdx * env.base.ctx.env.nLeaf + outPos) * env.idBits + env.idBits ≤
      (subIdx + 1) * env.base.ctx.env.nLeaf * env.idBits := by
    have hst := StrideOmega.mul_add_le_of_lt (s := env.idBits) hop_lt
    rw [Nat.add_mul, Nat.succ_mul, Nat.add_mul]
    omega
  have h3 : (subIdx + 1) * env.base.ctx.env.nLeaf * env.idBits ≤
      env.base.chooseUn * env.base.ctx.env.nLeaf * env.idBits :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsub)
  exact ⟨by omega, by omega, by wram_omega⟩

/-- Conservative upper bit bound in the allocated bitstream covering `env.base.writeEndBit` and
`elemEndBit` (actual writes of `initElemProg` lie within `[elemOff, elemEndBit)`). -/
@[expose] def MinimapElemEnv.writeEndBit (env : MinimapElemEnv) : ℕ :=
  max env.base.writeEndBit env.elemEndBit

/-- Conservative word range `[streamBase, streamBase + packedWords env.writeEndBit 1 w)` covering
the allocated bitstream up to `writeEndBit` (a superset of the words actually modified inside
`[elemOff, elemEndBit)`). -/
@[expose] def MinimapElemEnv.writeRegion (env : MinimapElemEnv) : Set ℕ :=
  Set.Ico env.base.ctx.env.streamBase
    (env.base.ctx.env.streamBase + packedWords env.writeEndBit 1 env.base.ctx.env.w)

/-- Layout, bit-width, and slice-disjointness validity predicate extending
`MinimapInitEnv.Valid` for `initElemProg`. Both persistent `chooseTab` (`choose_elem_disjoint`)
and the `powK` power slice `[mmTabBitOff, mmSubTabOff)` (`pow_elem_disjoint`) are kept disjoint
from `[elemOff, elemEndBit)` so callers may compose `initPowKProg`, `initChooseProg`, and
`initElemProg` in sequence without overwriting `powK`. -/
structure MinimapElemEnv.Valid (env : MinimapElemEnv) (X : ℕ) (frontier : ℕ) : Prop extends
    toInitValid : env.base.Valid X frontier where
  /-- Element identifiers `< uLeaf` fit in `idBits` bits. -/
  uLeaf_le_pow_idBits : env.base.ctx.env.uLeaf ≤ 2 ^ env.idBits
  /-- Element bit width fits in a machine word. -/
  idBits_le_w : env.idBits ≤ env.base.ctx.env.w
  /-- Power table `[mmTabBitOff, mmSubTabOff)` and `elemTab` occupy disjoint bit intervals so
  composing `initElemProg` after `initPowKProg` preserves `powK`. -/
  pow_elem_disjoint :
    DisjointIntervals env.base.ctx.env.mmTabBitOff (mmSubTabOff env.base.ctx.env)
      env.elemOff env.elemEndBit
  /-- Persistent `chooseTab` and `elemTab` occupy disjoint bit intervals. -/
  choose_elem_disjoint :
    DisjointIntervals env.base.chooseOff env.base.chooseEndBit env.elemOff env.elemEndBit
  /-- Conservative bit-length upper bound fits in a machine word. -/
  elemWriteEndBit_fits : Fits env.base.ctx.env.w env.writeEndBit
  /-- Allocated bitstream words lie strictly below `frontier`. -/
  elemFrontier_le :
    env.base.ctx.env.streamBase + packedWords env.writeEndBit 1 env.base.ctx.env.w ≤ frontier

/-- Representation invariant for the scratch element-unranking table
`elemTab[subIdx * n' + r]` storing the `r`-th element of subset `subIdx` in `idBits` bits. -/
@[expose] def ElemTabRep (env : MinimapElemEnv) (mem : ℕ → ℕ) : Prop :=
  ∀ (subIdx : Fin (env.base.ctx.env.uLeaf.choose env.base.ctx.env.nLeaf))
    (r : Fin env.base.ctx.env.nLeaf),
    let S := (Cslib.BitString.subsetEquiv env.base.ctx.env.uLeaf env.base.ctx.env.nLeaf).symm subIdx
    readBitsAt env.base.ctx.env.streamBase
      (env.elemOff + (subIdx.val * env.base.ctx.env.nLeaf + r.val) * env.idBits)
      env.idBits env.base.ctx.env.w mem = (S.val.orderEmbOfFin S.property r).val

/-- Element identifier bit width `idBits` is at least `1`. -/
theorem MinimapElemEnv.Valid.idBits_pos {env : MinimapElemEnv} {X fr : ℕ}
    (hv : env.Valid X fr) : 1 ≤ env.idBits := by
  by_contra h0
  have hid : env.idBits = 0 := by omega
  have hle := hv.uLeaf_le_pow_idBits
  rw [hid, pow_zero] at hle
  have := hv.nLeaf_pos
  have := hv.two_mul_nLeaf_le_uLeaf
  omega

/-- Number of elements of `S` strictly preceding `S.orderEmbOfFin hS r` is `r.val`. -/
theorem card_filter_lt_orderEmbOfFin {m k : ℕ} (S : Finset (Fin m)) (hS : S.card = k)
    (r : Fin k) :
    (S.filter fun x => x < S.orderEmbOfFin hS r).card = r.val := by
  have h : (S.filter fun x => x < S.orderEmbOfFin hS r) =
      (Finset.Iio r).map (S.orderEmbOfFin hS).toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio, RelEmbedding.coe_toEmbedding]
    refine ⟨fun ⟨hx, hlt⟩ => ?_, fun ⟨j, hj, hjx⟩ =>
      hjx ▸ ⟨S.orderEmbOfFin_mem hS j, (S.orderEmbOfFin hS).lt_iff_lt.2 hj⟩⟩
    obtain ⟨j, rfl⟩ : x ∈ Set.range (S.orderEmbOfFin hS) := by rwa [S.range_orderEmbOfFin hS]
    exact ⟨j, (S.orderEmbOfFin hS).lt_iff_lt.1 hlt, rfl⟩
  rw [h, Finset.card_map, Fin.card_Iio]

private theorem orderEmbOfFin_eq_of_card_filter_lt {m k : ℕ} (S : Finset (Fin m)) (hS : S.card = k)
    {x : Fin m} (hx : x ∈ S) {r : Fin k} (hcnt : (S.filter fun y => y < x).card = r.val) :
    S.orderEmbOfFin hS r = x := by
  let j := (S.orderIsoOfFin hS).symm ⟨x, hx⟩
  have hj_val : S.orderEmbOfFin hS j = x := by
    change ((S.orderIsoOfFin hS) j).val = x
    simp [j]
  have h1 := card_filter_lt_orderEmbOfFin S hS j
  rw [hj_val, hcnt] at h1
  exact (Fin.ext h1.symm) ▸ hj_val

/-- Number of `true` entries in the `u`-prefix of a length-`m` boolean indicator list matching
`S : Finset (Fin m)`. -/
theorem count_true_take_of_iff {m u : ℕ} (S : Finset (Fin m)) (bs : List Bool)
    (hlen : bs.length = m) (hmem : ∀ i : Fin m, bs.getD i.val false = true ↔ i ∈ S)
    (hu : u ≤ m) :
    (bs.take u).count true = (S.filter fun x : Fin m => x.val < u).card := by
  have htake_len : (bs.take u).length = u := List.length_take_of_le (hlen ▸ hu)
  rw [← Cslib.BitString.card_supportOfList_of_length htake_len,
    ← Finset.card_map ⟨Fin.castLE hu, Fin.castLE_injective hu⟩]
  congr 1
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk,
    Cslib.BitString.mem_supportOfList, ← hmem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨?_, i.isLt⟩
    simpa only [Fin.val_castLE, List.getD_eq_getElem?_getD, List.getElem?_take,
      ite_eq_left i.isLt] using hi
  · rintro ⟨hxS, hxu⟩
    exact ⟨⟨x.val, hxu⟩,
      by simpa only [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hxu] using hxS,
      Fin.ext rfl⟩

private theorem count_true_take_unrank {U' n' subIdx u : ℕ} (hsub : subIdx < U'.choose n')
    (hu : u ≤ U') :
    let bs := Cslib.BitString.unrankCombination U' n' subIdx
    let S := (Cslib.BitString.subsetEquiv U' n').symm ⟨subIdx, hsub⟩
    (bs.take u).count true = (S.val.filter fun x : Fin U' => x.val < u).card :=
  count_true_take_of_iff _ _ (Cslib.BitString.length_unrankCombination U' n' subIdx)
    (fun i => by rw [Cslib.BitString.coe_subsetEquiv_symm ⟨subIdx, hsub⟩,
      Cslib.BitString.mem_supportOfList]) hu

/-- Loop state for bit-by-bit combination unranking in `unrankElemStepProg`. -/
private structure UnrankElemState where
  /-- Current candidate element index `0 ≤ u ≤ uLeaf`. -/
  u : ℕ
  /-- Remaining `true` bits (elements) to emit. -/
  remK : ℕ
  /-- Remaining lexicographic combination rank within the suffix `drop u`. -/
  remRank : ℕ
  /-- Number of elements written so far (`0 ≤ outPos ≤ nLeaf`). -/
  outPos : ℕ
  deriving DecidableEq

/-- Faithful 4-word register encoding of `UnrankElemState`. -/
private word_enc_structure encUnrankElemState : UnrankElemState where
  u : wordWords, remK : wordWords, remRank : wordWords, outPos : wordWords

private instance : WordEncoding UnrankElemState := ⟨4, encUnrankElemState⟩

private def unrankElemStepProg :
    (MinimapElemEnv × ℕ) × UnrankElemState → Memory.Prog UnrankElemState
  | ((env, subIdx), st) => do
    let cIdx := (env.base.ctx.env.uLeaf - 1 - st.u) * (env.base.ctx.env.nLeaf + 1) + st.remK
    let c ← readBitsAtGenProg
      ⟨env.base.ctx.env.streamBase, env.base.chooseOff + cIdx * env.base.ctx.layout.subBits,
        env.base.ctx.layout.subBits, env.base.ctx.env.w⟩
    if st.remRank < c then pure ⟨st.u + 1, st.remK, st.remRank, st.outPos⟩
    else do
      writeBitsAtGenProg
        (⟨env.base.ctx.env.streamBase,
          env.elemOff + (subIdx * env.base.ctx.env.nLeaf + st.outPos) * env.idBits,
          env.idBits, env.base.ctx.env.w⟩, st.u)
      pure ⟨st.u + 1, st.remK - 1, st.remRank - c, st.outPos + 1⟩

private def UnrankElemStepPre (w : ℕ) :
    (MinimapElemEnv × ℕ) × UnrankElemState → Memory.State → Prop
  | ((env, subIdx), st), s =>
    ∃ X, env.base.ctx.env.w = w ∧ env.Valid X s.frontier ∧ Memory.WellFormed w s ∧
      subIdx < env.base.chooseUn ∧ st.u < env.base.ctx.env.uLeaf ∧
      st.remK ≤ env.base.ctx.env.nLeaf ∧ st.remRank < env.base.chooseUn ∧
      st.outPos ≤ env.base.ctx.env.nLeaf ∧
      (¬(st.remRank < readBitsAt env.base.ctx.env.streamBase
        (env.base.chooseOff +
          ((env.base.ctx.env.uLeaf - 1 - st.u) * (env.base.ctx.env.nLeaf + 1) + st.remK) *
            env.base.ctx.layout.subBits)
        env.base.ctx.layout.subBits w s.mem) → 1 ≤ st.remK ∧ st.outPos < env.base.ctx.env.nLeaf)

private theorem unrankElemStep_choose_lt {X u remK : ℕ} {env : MinimapElemEnv}
    {fr : ℕ} (hv : env.Valid X fr) (hu : u < env.base.ctx.env.uLeaf)
    (hrk : remK ≤ env.base.ctx.env.nLeaf) :
    env.base.chooseOff + ((env.base.ctx.env.uLeaf - 1 - u) * (env.base.ctx.env.nLeaf + 1) + remK) *
      env.base.ctx.layout.subBits < env.base.chooseEndBit := by
  have := hv.subBits_pos
  have := StrideOmega.mul_add_le_of_lt (s := env.base.ctx.layout.subBits)
    (mul_add_lt_mul_bound (by omega : env.base.ctx.env.uLeaf - 1 - u < env.base.ctx.env.uLeaf + 1)
      (by omega : remK < env.base.ctx.env.nLeaf + 1))
  wram_omega

private theorem unrankElemStep_elem_lt {X subIdx outPos : ℕ} {env : MinimapElemEnv}
    {fr : ℕ} (hv : env.Valid X fr) (hsub : subIdx < env.base.chooseUn)
    (ho : outPos < env.base.ctx.env.nLeaf) :
    env.elemOff + (subIdx * env.base.ctx.env.nLeaf + outPos) * env.idBits < env.elemEndBit := by
  obtain ⟨_, hhi, hend⟩ := env.elemEntry_bounds hsub ho
  have := hv.idBits_pos
  omega

private theorem realizes_unrankElemStep :
    Realizes .exact unrankElemStepProg WordEncoding.encode WordEncoding.encode
      UnrankElemStepPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_writeBitsAtGen]
  all_goals
    clear hwords
    rcases d with ⟨⟨env, subIdx⟩, u, remK, remRank, outPos⟩
    obtain ⟨X, hew, hv, hwf, hsub, hu, hrk, hrr, hop, hcond⟩ := h
    subst hew
    have hcpos := unrankElemStep_choose_lt hv hu hrk
    have hch_we : env.base.chooseEndBit ≤ env.writeEndBit :=
      (le_max_right _ _).trans (le_max_left _ _)
    have hwf_bd := hv.elemWriteEndBit_fits
    have h0w : 0 < 2 ^ env.base.ctx.env.w := Nat.pow_pos two_pos
    have hw_pow : env.base.ctx.env.w < 2 ^ env.base.ctx.env.w := Nat.lt_two_pow_self
    have hr_lt : remRank < 2 ^ env.base.ctx.env.w := hrr.trans hv.chooseUn_lt_pow_w
    have hc_lt_w : readBitsAt env.base.ctx.env.streamBase
        (env.base.chooseOff +
          ((env.base.ctx.env.uLeaf - 1 - u) * (env.base.ctx.env.nLeaf + 1) + remK) *
            env.base.ctx.layout.subBits)
        env.base.ctx.layout.subBits env.base.ctx.env.w s.mem < 2 ^ env.base.ctx.env.w :=
      (readBitsAt_lt _ _ _ _ _).trans_le (Nat.pow_le_pow_right two_pos hv.subBits_le_w)
    have := hv.subBits_pos
    have := hv.idBits_pos
    have := hv.chooseUn_lt_pow_w
    have := hv.two_mul_nLeaf_le_uLeaf
    have := hv.nLeaf_pos
    have := hv.uLeaf_add_nLeaf_lt_pow
    have := hv.subBits_le_w
    have := hv.idBits_le_w
    have : env.elemEndBit ≤ env.writeEndBit := le_max_right _ _
    have := Nat.le_mul_of_pos_right
      ((env.base.ctx.env.uLeaf - 1 - u) * (env.base.ctx.env.nLeaf + 1) + remK) hv.subBits_pos
    have := Nat.le_mul_of_pos_right (subIdx * env.base.ctx.env.nLeaf + outPos) hv.idBits_pos
    try rw [clientState_readBitsAtGenProg] at *
    simp only [clientResult_readBitsAtGenProg] at *
    dsimp only [BitAccessPre, Fits] at *
    first
      | exact ⟨env.writeEndBit, rfl, hv.w_pos, hv.subBits_le_w, hcpos.trans_le hch_we,
          hv.elemFrontier_le⟩
      | (have ⟨_, _⟩ := hcond ‹_›
         exact ⟨env.writeEndBit, rfl, hv.w_pos, hv.idBits_le_w,
           (unrankElemStep_elem_lt hv hsub (by omega)).trans_le (le_max_right _ _),
           hv.elemFrontier_le⟩)
      | (have ⟨_, _⟩ := hcond ‹_›
         have := unrankElemStep_elem_lt hv hsub (by omega)
         omega)
      | omega

private def unrankElemLoopProg :
    ((MinimapElemEnv × ℕ) × UnrankElemState) × ℕ → Memory.Prog UnrankElemState
  | ((es, st₀), fuel) => iterate unrankElemStepProg es fuel st₀

private theorem realizes_unrankElemLoop :
    Realizes .exact unrankElemLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((es, st₀), fuel) s =>
        iterationSafe unrankElemStepProg UnrankElemStepPre w es fuel st₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_unrankElemStep fun _ s => by
    dsimp only [unrankElemStepProg]
    prog_cost [memoryCost_readBitsAtGenProg]

private theorem unrankCombination_drop_step {U' n' subIdx u : ℕ} (hu : u < U') :
    let bs := Cslib.BitString.unrankCombination U' n' subIdx
    let tail := bs.drop u
    let tail' := bs.drop (u + 1)
    let remK := tail.count true
    let remRank := Cslib.BitString.rankCombination tail
    let c := (U' - 1 - u).choose remK
    remRank < (U' - u).choose remK ∧
    (remRank < c → bs[u]'(Cslib.BitString.length_unrankCombination _ _ _ ▸ hu) = false ∧
      tail'.count true = remK ∧ Cslib.BitString.rankCombination tail' = remRank) ∧
    (¬remRank < c → bs[u]'(Cslib.BitString.length_unrankCombination _ _ _ ▸ hu) = true ∧
      1 ≤ remK ∧ tail'.count true = remK - 1 ∧
      Cslib.BitString.rankCombination tail' = remRank - c) := by
  intro bs tail tail' remK remRank c
  have hlen : bs.length = U' := Cslib.BitString.length_unrankCombination U' n' subIdx
  have hlen_t : tail.length = U' - u := by simp [tail, List.length_drop, hlen]
  have hrk : remRank < (U' - u).choose remK := by
    simpa only [hlen_t] using Cslib.BitString.rankCombination_lt_choose tail
  have hcons : tail = bs[u]'(by omega) :: tail' := by
    have := List.drop_eq_getElem_cons (i := u) (l := bs) (by omega)
    simp [tail, tail']
  have hrc : Cslib.BitString.unrankCombination (U' - u) remK remRank = tail := by
    simpa only [hlen_t] using Cslib.BitString.unrankCombination_rankCombination tail
  have hsub_eq : U' - u = (U' - 1 - u) + 1 := by omega
  rw [hsub_eq, Cslib.BitString.unrankCombination] at hrc
  refine ⟨hrk, fun hlt => ?_, fun hge => ?_⟩
  · rw [ite_eq_left hlt, hcons] at hrc
    have hb : bs[u]'(by omega) = false := (List.cons.inj hrc).1.symm
    have htl : tail = false :: tail' := by rw [hcons, hb]
    exact ⟨hb, by simp [remK, htl], by simp [remRank, htl, Cslib.BitString.rankCombination]⟩
  · rw [ite_eq_right hge, hcons] at hrc
    have hb : bs[u]'(by omega) = true := (List.cons.inj hrc).1.symm
    have htl : tail = true :: tail' := by rw [hcons, hb]
    have hlen' : tail'.length = U' - 1 - u := by
      simp [tail', List.length_drop, hlen]
      omega
    have hcnt' : tail'.count true = remK - 1 := by simp [remK, htl]
    have hrk1 : 1 ≤ remK := by simp [remK, htl]
    have hrc' : Cslib.BitString.rankCombination (true :: tail') =
        (U' - 1 - u).choose remK + Cslib.BitString.rankCombination tail' := by
      simp [Cslib.BitString.rankCombination, hlen', hcnt', show remK - 1 + 1 = remK by omega]
    exact ⟨hb, hrk1, hcnt', by
      have : remRank = Cslib.BitString.rankCombination (true :: tail') := by rw [← htl]
      omega⟩

private abbrev unrankBs (env : MinimapElemEnv) (subIdx : ℕ) : List Bool :=
  Cslib.BitString.unrankCombination env.base.ctx.env.uLeaf env.base.ctx.env.nLeaf subIdx

private theorem take_count_lt_nLeaf {U' n' subIdx k r : ℕ} (hsub : subIdx < U'.choose n')
    (hr : r < ((Cslib.BitString.unrankCombination U' n' subIdx).take k).count true) :
    r < n' := by
  have hcnt := Cslib.BitString.count_true_unrankCombination hsub
  have htd := congrArg (List.count true)
    (List.take_append_drop k (Cslib.BitString.unrankCombination U' n' subIdx))
  rw [List.count_append, hcnt] at htd
  omega

private theorem unrankElemStep_elemVal {X subIdx u outPos fr : ℕ} {env : MinimapElemEnv}
    (hv : env.Valid X fr) (hsub : subIdx < env.base.chooseUn) (hu : u < env.base.ctx.env.uLeaf)
    (hop : outPos = ((unrankBs env subIdx).take u).count true)
    (hop_lt : outPos < env.base.ctx.env.nLeaf)
    (hbu : (unrankBs env subIdx)[u]'(Cslib.BitString.length_unrankCombination _ _ _ ▸ hu) =
      true) :
    let S := (Cslib.BitString.subsetEquiv env.base.ctx.env.uLeaf env.base.ctx.env.nLeaf).symm
      ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    (S.val.orderEmbOfFin S.property ⟨outPos, hop_lt⟩).val = u := by
  have hsub' : subIdx < env.base.ctx.env.uLeaf.choose env.base.ctx.env.nLeaf :=
    hv.chooseUn_eq ▸ hsub
  set S := (Cslib.BitString.subsetEquiv env.base.ctx.env.uLeaf env.base.ctx.env.nLeaf).symm
    ⟨subIdx, hsub'⟩
  have hlen_u : u < (unrankBs env subIdx).length := by
    dsimp only [unrankBs]
    rw [Cslib.BitString.length_unrankCombination]
    exact hu
  have hget : (unrankBs env subIdx).getD u false = true := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_u, Option.getD_some, hbu]
  have hmem : (⟨u, hu⟩ : Fin env.base.ctx.env.uLeaf) ∈ S.val :=
    (show S.val = Cslib.BitString.supportOfList env.base.ctx.env.uLeaf (unrankBs env subIdx) from
      Cslib.BitString.coe_subsetEquiv_symm ⟨subIdx, hsub'⟩) ▸
      (Cslib.BitString.mem_supportOfList (n := env.base.ctx.env.uLeaf)
        (word := unrankBs env subIdx) (i := ⟨u, hu⟩)).mpr hget
  have hcnt_f :
      (S.val.filter fun y : Fin env.base.ctx.env.uLeaf => y < ⟨u, hu⟩).card = outPos := by
    simpa only [Fin.lt_def, hop] using (count_true_take_unrank hsub' hu.le).symm
  exact congrArg Fin.val (orderEmbOfFin_eq_of_card_filter_lt S.val S.property hmem
    (r := ⟨outPos, hop_lt⟩) hcnt_f)

private def UnrankElemStepInv {X : ℕ} (env : MinimapElemEnv) (subIdx : ℕ) (s₀ : Memory.State)
    (hsub : subIdx < env.base.chooseUn) (hv : env.Valid X s₀.frontier)
    (k : ℕ) (st : UnrankElemState) (t : Memory.State) : Prop :=
  let bs := unrankBs env subIdx
  let hsub' : subIdx < env.base.ctx.env.uLeaf.choose env.base.ctx.env.nLeaf :=
    hv.chooseUn_eq ▸ hsub
  st = ⟨k, (bs.drop k).count true, Cslib.BitString.rankCombination (bs.drop k),
    (bs.take k).count true⟩ ∧
  Memory.WellFormed env.base.ctx.env.w t ∧ t.frontier = s₀.frontier ∧
  ChooseTabRep env.base.ctx.env env.base.ctx.layout env.base.chooseOff t.mem ∧
  (∀ (r : ℕ) (hr : r < (bs.take k).count true),
    let S := (Cslib.BitString.subsetEquiv env.base.ctx.env.uLeaf env.base.ctx.env.nLeaf).symm
      ⟨subIdx, hsub'⟩
    readBitsAt env.base.ctx.env.streamBase
      (env.elemOff + (subIdx * env.base.ctx.env.nLeaf + r) * env.idBits)
      env.idBits env.base.ctx.env.w t.mem =
      (S.val.orderEmbOfFin S.property ⟨r, take_count_lt_nLeaf hsub' hr⟩).val) ∧
  (∀ off width, (off + width ≤ env.elemOff + subIdx * env.base.ctx.env.nLeaf * env.idBits ∨
      env.elemOff + (subIdx + 1) * env.base.ctx.env.nLeaf * env.idBits ≤ off) →
    readBitsAt env.base.ctx.env.streamBase off width env.base.ctx.env.w t.mem =
      readBitsAt env.base.ctx.env.streamBase off width env.base.ctx.env.w s₀.mem)

private theorem unrankElemStepProg_ft_write {X subIdx u : ℕ} {st : UnrankElemState}
    {env : MinimapElemEnv} {s₀ t : Memory.State} (hv : env.Valid X s₀.frontier)
    (hsub : subIdx < env.base.chooseUn) (hu : u < env.base.ctx.env.uLeaf)
    (hfrt : t.frontier = s₀.frontier)
    (hinv : UnrankElemStepInv env subIdx s₀ hsub hv u st t)
    (hsum : st.outPos + st.remK = env.base.ctx.env.nLeaf)
    (hbu : (unrankBs env subIdx)[u]'(Cslib.BitString.length_unrankCombination _ _ _ ▸ hu) = true)
    (htake : (unrankBs env subIdx).take (u + 1) = (unrankBs env subIdx).take u ++ [true]) :
    let m' := writeBitsAt env.base.ctx.env.streamBase
      (env.elemOff + (subIdx * env.base.ctx.env.nLeaf + st.outPos) * env.idBits)
      env.idBits env.base.ctx.env.w t.mem u
    let t' := { mem := m', frontier := t.frontier }
    Memory.FramedTriple env.base.ctx.env.w t (writeBitsAtGenProg
      (⟨env.base.ctx.env.streamBase,
        env.elemOff + (subIdx * env.base.ctx.env.nLeaf + st.outPos) * env.idBits,
        env.idBits, env.base.ctx.env.w⟩, u)) 4 env.writeRegion (fun r u' => r = () ∧ u' = t') ∧
    UnrankElemStepInv env subIdx s₀ hsub hv (u + 1)
      ⟨u + 1, ((unrankBs env subIdx).drop (u + 1)).count true,
        Cslib.BitString.rankCombination ((unrankBs env subIdx).drop (u + 1)),
        ((unrankBs env subIdx).take (u + 1)).count true⟩ t' := by
  have hv_t : env.Valid X t.frontier := hfrt.symm ▸ hv
  obtain ⟨hst, hwft, _, hch, het, hdisj⟩ := hinv
  have hop : st.outPos = ((unrankBs env subIdx).take u).count true :=
    congrArg UnrankElemState.outPos hst
  have hop_lt : st.outPos < env.base.ctx.env.nLeaf := by
    have hrk : st.remK = ((unrankBs env subIdx).drop u).count true :=
      congrArg UnrankElemState.remK hst
    have hdrop := List.drop_eq_getElem_cons (i := u) (l := unrankBs env subIdx) (by
      rw [Cslib.BitString.length_unrankCombination]
      exact hu)
    have h1 : 1 ≤ st.remK := by simp [hrk, hdrop, hbu]
    omega
  obtain ⟨hlo_e, hhi_e, hend_e⟩ := env.elemEntry_bounds hsub hop_lt
  have hw := writeBitsAtGenProg_framedTriple_unit hv_t.idBits_le_w
    ((unrankElemStep_elem_lt hv_t hsub hop_lt).trans_le (le_max_right _ _))
    hwft hv_t.elemFrontier_le
    (bitPos := env.elemOff + (subIdx * env.base.ctx.env.nLeaf + st.outPos) * env.idBits)
    (width := env.idBits) (val := u)
  have hch' : ChooseTabRep env.base.ctx.env env.base.ctx.layout env.base.chooseOff
      (writeBitsAt env.base.ctx.env.streamBase
        (env.elemOff + (subIdx * env.base.ctx.env.nLeaf + st.outPos) * env.idBits)
        env.idBits env.base.ctx.env.w t.mem u) := by
    refine ⟨fun m hm j hj => ?_⟩
    rw [readBitsAt_writeBitsAt_of_disjoint hv_t.w_pos]
    · exact hch.choose_eq m hm j hj
    · have hce := hv_t.choose_elem_disjoint
      have := hv_t.subBits_pos
      have := StrideOmega.mul_add_le_of_lt (s := env.base.ctx.layout.subBits)
        (mul_add_lt_mul_bound (by omega : m < env.base.ctx.env.uLeaf + 1)
          (by omega : j < env.base.ctx.env.nLeaf + 1))
      wram_omega
  refine ⟨hw, rfl, hwft.writeBitsAt hv_t.idBits_le_w u, hfrt, hch', fun r hr => ?_,
    fun off wid hd => (readBitsAt_writeBitsAt_of_disjoint hv_t.w_pos
      (by omega) _ _).trans (hdisj off wid hd)⟩
  have hcf1 : ([true] : List Bool).count true = 1 := rfl
  rw [htake, List.count_append, hcf1, ← hop] at hr
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hr) with heq | hrlt
  · have hbp_eq : env.elemOff + (subIdx * env.base.ctx.env.nLeaf + r) * env.idBits =
        env.elemOff + (subIdx * env.base.ctx.env.nLeaf + st.outPos) * env.idBits := by rw [heq]
    rw [hbp_eq, readBitsAt_writeBitsAt_self _ _ _ _ _ (hu.trans_le hv_t.uLeaf_le_pow_idBits)]
    have hidx : (⟨r, by omega⟩ : Fin env.base.ctx.env.nLeaf) = ⟨st.outPos, hop_lt⟩ := Fin.ext heq
    rw [hidx]
    exact (unrankElemStep_elemVal hv_t hsub hu hop hop_lt hbu).symm
  · have h_mul := StrideOmega.mul_add_le_of_lt (s := env.idBits) hrlt
    have h_eq1 : (subIdx * env.base.ctx.env.nLeaf + r) * env.idBits =
        subIdx * env.base.ctx.env.nLeaf * env.idBits + r * env.idBits := Nat.add_mul _ _ _
    have h_eq2 : (subIdx * env.base.ctx.env.nLeaf + st.outPos) * env.idBits =
        subIdx * env.base.ctx.env.nLeaf * env.idBits + st.outPos * env.idBits := Nat.add_mul _ _ _
    exact (readBitsAt_writeBitsAt_of_disjoint hv_t.w_pos
      (by omega) _ _).trans (het r (hop ▸ hrlt))

private theorem unrankElemStep_pre {X subIdx : ℕ} {st : UnrankElemState}
    {env : MinimapElemEnv} {s₀ t : Memory.State} (hv : env.Valid X s₀.frontier)
    (hsub : subIdx < env.base.chooseUn) (hu : st.u < env.base.ctx.env.uLeaf)
    (hch : ChooseTabRep env.base.ctx.env env.base.ctx.layout env.base.chooseOff t.mem)
    (hwft : Memory.WellFormed env.base.ctx.env.w t) (hfrt : t.frontier = s₀.frontier)
    (hrk : st.remK = ((unrankBs env subIdx).drop st.u).count true)
    (hrr : st.remRank = Cslib.BitString.rankCombination ((unrankBs env subIdx).drop st.u))
    (hop : st.outPos = ((unrankBs env subIdx).take st.u).count true) :
    st.outPos + st.remK = env.base.ctx.env.nLeaf ∧
    readBitsAt env.base.ctx.env.streamBase
      (env.base.chooseOff +
        ((env.base.ctx.env.uLeaf - 1 - st.u) * (env.base.ctx.env.nLeaf + 1) + st.remK) *
          env.base.ctx.layout.subBits)
      env.base.ctx.layout.subBits env.base.ctx.env.w t.mem =
        (env.base.ctx.env.uLeaf - 1 - st.u).choose st.remK ∧
    UnrankElemStepPre env.base.ctx.env.w ((env, subIdx), st) t := by
  have hv_t : env.Valid X t.frontier := hfrt.symm ▸ hv
  have hsub' : subIdx < env.base.ctx.env.uLeaf.choose env.base.ctx.env.nLeaf :=
    hv.chooseUn_eq ▸ hsub
  have hsum : st.outPos + st.remK = env.base.ctx.env.nLeaf := by
    have htd := congrArg (List.count true) (List.take_append_drop st.u (unrankBs env subIdx))
    dsimp only [unrankBs] at htd
    rw [List.count_append, Cslib.BitString.count_true_unrankCombination hsub',
      ← hop, ← hrk] at htd
    exact htd
  have hrk_le : st.remK ≤ env.base.ctx.env.nLeaf := by omega
  have hc_read := hch.choose_eq (env.base.ctx.env.uLeaf - 1 - st.u) (by omega) st.remK hrk_le
  obtain ⟨hrr_bd, _, hbr1⟩ :=
    unrankCombination_drop_step (n' := env.base.ctx.env.nLeaf) (subIdx := subIdx) hu
  have hrk_drop : ((unrankBs env subIdx).drop st.u).count true ≤ env.base.ctx.env.nLeaf := by
    rw [← hrk]
    exact hrk_le
  have hle_c := (Nat.choose_le_choose _ (Nat.sub_le env.base.ctx.env.uLeaf st.u)).trans
    (Cslib.choose_le_choose_of_le_of_le_half (n := env.base.ctx.env.uLeaf) hrk_drop (by
      have := hv.two_mul_nLeaf_le_uLeaf
      omega))
  have hc_lt : st.remRank < env.base.chooseUn :=
    hrr ▸ hrr_bd.trans_le (hle_c.trans_eq hv.chooseUn_eq.symm)
  refine ⟨hsum, hc_read, ⟨X, rfl, hv_t, hwft, hsub, hu, hrk_le, hc_lt, by omega, fun hge => ?_⟩⟩
  rw [hc_read] at hge
  have hge' : ¬Cslib.BitString.rankCombination ((unrankBs env subIdx).drop st.u) <
      (env.base.ctx.env.uLeaf - 1 - st.u).choose
        (((unrankBs env subIdx).drop st.u).count true) := by
    rwa [← hrr, ← hrk]
  have hk1 : 1 ≤ st.remK := by
    rw [hrk]
    exact (hbr1 hge').2.1
  exact ⟨hk1, by omega⟩

private theorem unrankElemStepProg_ft {X subIdx u : ℕ} {st : UnrankElemState}
    {env : MinimapElemEnv} {s₀ t : Memory.State} (hv : env.Valid X s₀.frontier)
    (hsub : subIdx < env.base.chooseUn) (hu : u < env.base.ctx.env.uLeaf)
    (hinv : UnrankElemStepInv env subIdx s₀ hsub hv u st t) :
    UnrankElemStepPre env.base.ctx.env.w ((env, subIdx), st) t ∧
    Memory.FramedTriple env.base.ctx.env.w t (unrankElemStepProg ((env, subIdx), st))
      6 env.writeRegion (UnrankElemStepInv env subIdx s₀ hsub hv (u + 1)) := by
  rcases st with ⟨u', remK, remRank, outPos⟩
  obtain ⟨hst, hwft, hfrt, hch, het, hdisj⟩ := hinv
  have hu_eq : u' = u := congrArg UnrankElemState.u hst
  subst u'
  have hrk : remK = ((unrankBs env subIdx).drop u).count true :=
    congrArg UnrankElemState.remK hst
  have hrr : remRank = Cslib.BitString.rankCombination ((unrankBs env subIdx).drop u) :=
    congrArg UnrankElemState.remRank hst
  have hop : outPos = ((unrankBs env subIdx).take u).count true :=
    congrArg UnrankElemState.outPos hst
  have hv_t : env.Valid X t.frontier := hfrt.symm ▸ hv
  have hlen : (unrankBs env subIdx).length = env.base.ctx.env.uLeaf :=
    Cslib.BitString.length_unrankCombination _ _ _
  obtain ⟨hsum, hc_read, hpre⟩ :=
    unrankElemStep_pre (st := ⟨u, remK, remRank, outPos⟩) hv hsub hu hch hwft hfrt hrk hrr hop
  dsimp only at hsum hc_read
  obtain ⟨_, hbr0, hbr1⟩ :=
    unrankCombination_drop_step (n' := env.base.ctx.env.nLeaf) (subIdx := subIdx) hu
  have hcpos := unrankElemStep_choose_lt hv hu (by omega : remK ≤ env.base.ctx.env.nLeaf)
  have hch_we : env.base.chooseEndBit ≤ env.writeEndBit :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hr_ch := (readBitsAtGenProg_framedTriple rfl hv.w_pos (hcpos.trans_le hch_we)
    hv_t.elemFrontier_le (a := ⟨env.base.ctx.env.streamBase,
      env.base.chooseOff +
        ((env.base.ctx.env.uLeaf - 1 - u) * (env.base.ctx.env.nLeaf + 1) + remK) *
          env.base.ctx.layout.subBits,
      env.base.ctx.layout.subBits, env.base.ctx.env.w⟩)).mono le_rfl
    fun _ _ h => And.intro (h.1.trans hc_read) h.2
  refine ⟨hpre, ?_⟩
  unfold unrankElemStepProg
  dsimp only
  let mkTake (b : Bool) (hb : (unrankBs env subIdx)[u]'(by omega) = b) :
      (unrankBs env subIdx).take (u + 1) = (unrankBs env subIdx).take u ++ [b] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), hb]
    rfl
  by_cases hlt : remRank < (env.base.ctx.env.uLeaf - 1 - u).choose remK
  · obtain ⟨hbu, hcnt', hrr'⟩ := hbr0 (hrk ▸ hrr ▸ hlt)
    have htake := mkTake false hbu
    have hcf : ([false] : List Bool).count true = 0 := rfl
    framed_triple [hr_ch, hlt]
    refine ⟨?_, hwft, hfrt, hch, fun r hr => ?_, hdisj⟩
    · simp only [htake, List.count_append, hcf, Nat.add_zero, hcnt', hrr', ← hrk, ← hrr, ← hop]
    · rw [htake, List.count_append, hcf, Nat.add_zero] at hr
      exact het r hr
  · obtain ⟨hbu, _, hcnt', hrr'⟩ := hbr1 (hrk ▸ hrr ▸ hlt)
    have htake := mkTake true hbu
    have hct : ([true] : List Bool).count true = 1 := rfl
    obtain ⟨hw, hinv'⟩ := unrankElemStepProg_ft_write hv hsub hu hfrt
      ⟨hst, hwft, hfrt, hch, het, hdisj⟩ hsum hbu htake
    framed_triple [hr_ch, hlt, hw]
    exact ⟨by simp only [htake, List.count_append, hct, hcnt', hrr', ← hrk, ← hrr, ← hop],
      hinv'.2⟩

private theorem unrankElemLoopProg_framedTriple {X subIdx : ℕ} {env : MinimapElemEnv}
    {s : Memory.State} (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.base.ctx.env.w s)
    (hch : ChooseTabRep env.base.ctx.env env.base.ctx.layout env.base.chooseOff s.mem)
    (hsub : subIdx < env.base.chooseUn) :
    iterationSafe unrankElemStepProg UnrankElemStepPre env.base.ctx.env.w (env, subIdx)
      env.base.ctx.env.uLeaf ⟨0, env.base.ctx.env.nLeaf, subIdx, 0⟩ s ∧
    Memory.FramedTriple env.base.ctx.env.w s
      (unrankElemLoopProg
        (((env, subIdx), ⟨0, env.base.ctx.env.nLeaf, subIdx, 0⟩), env.base.ctx.env.uLeaf))
      (6 * env.base.ctx.env.uLeaf) env.writeRegion fun _ s' =>
      Memory.WellFormed env.base.ctx.env.w s' ∧ s'.frontier = s.frontier ∧
      ChooseTabRep env.base.ctx.env env.base.ctx.layout env.base.chooseOff s'.mem ∧
      (∀ r : Fin env.base.ctx.env.nLeaf,
        let S := (Cslib.BitString.subsetEquiv env.base.ctx.env.uLeaf env.base.ctx.env.nLeaf).symm
          ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
        readBitsAt env.base.ctx.env.streamBase
          (env.elemOff + (subIdx * env.base.ctx.env.nLeaf + r.val) * env.idBits)
          env.idBits env.base.ctx.env.w s'.mem = (S.val.orderEmbOfFin S.property r).val) ∧
      (∀ off width,
        (off + width ≤ env.elemOff + subIdx * env.base.ctx.env.nLeaf * env.idBits ∨
          env.elemOff + (subIdx + 1) * env.base.ctx.env.nLeaf * env.idBits ≤ off) →
        readBitsAt env.base.ctx.env.streamBase off width env.base.ctx.env.w s'.mem =
          readBitsAt env.base.ctx.env.streamBase off width env.base.ctx.env.w s.mem) := by
  have hsub' : subIdx < env.base.ctx.env.uLeaf.choose env.base.ctx.env.nLeaf :=
    hv.chooseUn_eq ▸ hsub
  have hlen : (unrankBs env subIdx).length = env.base.ctx.env.uLeaf :=
    Cslib.BitString.length_unrankCombination _ _ _
  have hcnt := Cslib.BitString.count_true_unrankCombination hsub'
  have hrc0 : Cslib.BitString.rankCombination (unrankBs env subIdx) = subIdx :=
    Cslib.BitString.rankCombination_unrankCombination hsub'
  dsimp only [unrankElemLoopProg]
  exact Memory.FramedTriple.iterate (w := env.base.ctx.env.w) (s := s) (body := unrankElemStepProg)
    (safe := UnrankElemStepPre) (d := (env, subIdx)) (n := env.base.ctx.env.uLeaf)
    (a₀ := ⟨0, env.base.ctx.env.nLeaf, subIdx, 0⟩) (c := 6) (S := env.writeRegion)
    (UnrankElemStepInv env subIdx s hsub hv)
    ⟨by simp [unrankBs, hcnt, hrc0], hwf, rfl, hch, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ => rfl⟩
    (fun k hk st t hinv _ => unrankElemStepProg_ft hv hsub hk hinv)
    (fun _ t ⟨_, hwft, hfrt, hcht, het, hdisjt⟩ _ =>
      ⟨hwft, hfrt, hcht, fun r => het r.val (by
        rw [List.take_of_length_le hlen.le, hcnt]
        exact r.isLt), hdisjt⟩)

private def nonZeroULeafProg : MinimapElemEnv → Memory.Prog ℕ
  | env => if env.base.ctx.env.uLeaf = 0 then pure 1 else pure env.base.ctx.env.uLeaf

private theorem realizes_nonZeroULeaf :
    Realizes .exact nonZeroULeafProg WordEncoding.encode WordEncoding.encode
      (fun w env _ => env.base.ctx.env.w = w ∧ 1 < 2 ^ w ∧ env.base.ctx.env.uLeaf < 2 ^ w)
      (fun _ _ => 0) := by
  realize []
  clear hwords
  obtain ⟨rfl, hw1, hu⟩ := h
  wram_omega

private def initElemStepProg : MinimapElemEnv × ℕ → Memory.Prog ℕ
  | (env, subIdx) => do
    let fuel ← nonZeroULeafProg env
    let _ ← unrankElemLoopProg
      (((env, subIdx), ⟨0, env.base.ctx.env.nLeaf, subIdx, 0⟩), fuel)
    pure (subIdx + 1)

private def InitElemStepPre (w : ℕ) : MinimapElemEnv × ℕ → Memory.State → Prop
  | (env, subIdx), s =>
    ∃ X, env.base.ctx.env.w = w ∧ env.Valid X s.frontier ∧ Memory.WellFormed w s ∧
      ChooseTabRep env.base.ctx.env env.base.ctx.layout env.base.chooseOff s.mem ∧
      subIdx < env.base.chooseUn

private theorem realizes_initElemStep :
    Realizes .exact initElemStepProg WordEncoding.encode WordEncoding.encode
      InitElemStepPre (fun _ _ => 0) := by
  realize [realizes_nonZeroULeaf, realizes_unrankElemLoop]
  all_goals
    clear hwords
    rcases d with ⟨env, subIdx⟩
    obtain ⟨X, hew, hv, hwf, hch, hsub⟩ := h
    subst hew
    have hw1 : 1 < 2 ^ env.base.ctx.env.w := (by decide : 1 < 2 ^ 1).trans_le
      (Nat.pow_le_pow_right two_pos hv.w_pos)
    have := hv.uLeaf_add_nLeaf_lt_pow
    have := hv.chooseUn_lt_pow_w
    have := hv.two_mul_nLeaf_le_uLeaf
    have := hv.nLeaf_pos
    have := hv.elemWriteEndBit_fits
    have : env.elemEndBit ≤ env.writeEndBit := le_max_right _ _
    dsimp only at *
    try dsimp only [nonZeroULeafProg]
    try rw [ite_eq_right (by omega : env.base.ctx.env.uLeaf ≠ 0)]
    first
      | done
      | wram_omega
      | exact (unrankElemLoopProg_framedTriple hv hwf hch hsub).1

private def initElemLoopProg : (MinimapElemEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((env, st₀), fuel) => iterate initElemStepProg env fuel st₀

private theorem realizes_initElemLoop :
    Realizes .exact initElemLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((env, st₀), fuel) s =>
        iterationSafe initElemStepProg InitElemStepPre w env fuel st₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode
      realizes_initElemStep fun ⟨env, subIdx⟩ s => by
    dsimp only [initElemStepProg, nonZeroULeafProg]
    split_ifs with h0
    · prog_cost [unrankElemLoopProg, iterate, unrankElemStepProg, memoryCost_readBitsAtGenProg]
    · obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero h0
      prog_cost [unrankElemLoopProg, hu, iterate, unrankElemStepProg,
        memoryCost_readBitsAtGenProg]

private theorem initElemStepProg_ft {X k : ℕ} {env : MinimapElemEnv} {s₀ t : Memory.State}
    (hv : env.Valid X s₀.frontier) (hk : k < env.base.chooseUn)
    (hwft : Memory.WellFormed env.base.ctx.env.w t) (hfrt : t.frontier = s₀.frontier)
    (hcht : ChooseTabRep env.base.ctx.env env.base.ctx.layout env.base.chooseOff t.mem)
    (het : ∀ (si : Fin (env.base.ctx.env.uLeaf.choose env.base.ctx.env.nLeaf)), si.val < k →
      ∀ r : Fin env.base.ctx.env.nLeaf,
        let S := (Cslib.BitString.subsetEquiv env.base.ctx.env.uLeaf env.base.ctx.env.nLeaf).symm si
        readBitsAt env.base.ctx.env.streamBase
          (env.elemOff + (si.val * env.base.ctx.env.nLeaf + r.val) * env.idBits)
          env.idBits env.base.ctx.env.w t.mem = (S.val.orderEmbOfFin S.property r).val)
    (hdisjt : ∀ off width, (off + width ≤ env.elemOff ∨ env.elemEndBit ≤ off) →
      readBitsAt env.base.ctx.env.streamBase off width env.base.ctx.env.w t.mem =
        readBitsAt env.base.ctx.env.streamBase off width env.base.ctx.env.w s₀.mem) :
    InitElemStepPre env.base.ctx.env.w (env, k) t ∧
    Memory.FramedTriple env.base.ctx.env.w t (initElemStepProg (env, k))
      (6 * env.base.ctx.env.uLeaf) env.writeRegion fun subIdx' t' =>
      subIdx' = k + 1 ∧ Memory.WellFormed env.base.ctx.env.w t' ∧ t'.frontier = s₀.frontier ∧
      ChooseTabRep env.base.ctx.env env.base.ctx.layout env.base.chooseOff t'.mem ∧
      (∀ (si : Fin (env.base.ctx.env.uLeaf.choose env.base.ctx.env.nLeaf)), si.val < k + 1 →
        ∀ r : Fin env.base.ctx.env.nLeaf,
          let S :=
            (Cslib.BitString.subsetEquiv env.base.ctx.env.uLeaf env.base.ctx.env.nLeaf).symm si
          readBitsAt env.base.ctx.env.streamBase
            (env.elemOff + (si.val * env.base.ctx.env.nLeaf + r.val) * env.idBits)
            env.idBits env.base.ctx.env.w t'.mem = (S.val.orderEmbOfFin S.property r).val) ∧
      (∀ off width, (off + width ≤ env.elemOff ∨ env.elemEndBit ≤ off) →
        readBitsAt env.base.ctx.env.streamBase off width env.base.ctx.env.w t'.mem =
          readBitsAt env.base.ctx.env.streamBase off width env.base.ctx.env.w s₀.mem) := by
  have hv_t : env.Valid X t.frontier := hfrt.symm ▸ hv
  have hu := unrankElemLoopProg_framedTriple hv_t hwft hcht hk
  refine ⟨⟨X, rfl, hv_t, hwft, hcht, hk⟩, ?_⟩
  unfold initElemStepProg nonZeroULeafProg
  dsimp only
  have hpos_u : 0 < env.base.ctx.env.uLeaf := by
    have := hv.nLeaf_pos
    have := hv.two_mul_nLeaf_le_uLeaf
    omega
  obtain ⟨_, t', -, -, hu_eq, -, hwf', hfr', hch', het', hd'⟩ := hu.2.exists_eq
  rw [ite_eq_right hpos_u.ne', pure_bind]
  framed_triple
  refine ⟨rfl, hwf', hfr'.trans hfrt, hch', fun si hsi r => ?_, fun off wid hd => ?_⟩
  · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hsi) with heq | hlt
    · obtain rfl : si = ⟨k, hv.chooseUn_eq ▸ hk⟩ := Fin.ext heq
      exact het' r
    · have h1 := StrideOmega.mul_add_le_of_lt (s := env.idBits) (mul_add_lt_mul_bound hlt r.isLt)
      rw [hd' _ _ (Or.inl (by omega))]
      exact het si hlt r
  · have hhi : env.elemOff + (k + 1) * env.base.ctx.env.nLeaf * env.idBits ≤ env.elemEndBit :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk)) _
    exact (hd' off wid (by omega)).trans (hdisjt off wid hd)

private theorem initElemLoopProg_framedTriple {X : ℕ} {env : MinimapElemEnv} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.base.ctx.env.w s)
    (hch : ChooseTabRep env.base.ctx.env env.base.ctx.layout env.base.chooseOff s.mem) :
    iterationSafe initElemStepProg InitElemStepPre env.base.ctx.env.w env env.base.chooseUn 0 s ∧
    Memory.FramedTriple env.base.ctx.env.w s (initElemLoopProg ((env, 0), env.base.chooseUn))
      (6 * env.base.ctx.env.uLeaf * env.base.chooseUn) env.writeRegion fun _ s' =>
      Memory.WellFormed env.base.ctx.env.w s' ∧ s'.frontier = s.frontier ∧
      ChooseTabRep env.base.ctx.env env.base.ctx.layout env.base.chooseOff s'.mem ∧
      ElemTabRep env s'.mem ∧
      (∀ off width, (off + width ≤ env.elemOff ∨ env.elemEndBit ≤ off) →
        readBitsAt env.base.ctx.env.streamBase off width env.base.ctx.env.w s'.mem =
          readBitsAt env.base.ctx.env.streamBase off width env.base.ctx.env.w s.mem) := by
  dsimp only [initElemLoopProg]
  exact Memory.FramedTriple.iterate (w := env.base.ctx.env.w) (s := s) (body := initElemStepProg)
    (safe := InitElemStepPre) (d := env) (n := env.base.chooseUn) (a₀ := 0)
    (c := 6 * env.base.ctx.env.uLeaf) (S := env.writeRegion)
    (fun k subIdx t =>
      subIdx = k ∧ Memory.WellFormed env.base.ctx.env.w t ∧ t.frontier = s.frontier ∧
      ChooseTabRep env.base.ctx.env env.base.ctx.layout env.base.chooseOff t.mem ∧
      (∀ (si : Fin (env.base.ctx.env.uLeaf.choose env.base.ctx.env.nLeaf)), si.val < k →
        ∀ r : Fin env.base.ctx.env.nLeaf,
          let S :=
            (Cslib.BitString.subsetEquiv env.base.ctx.env.uLeaf env.base.ctx.env.nLeaf).symm si
          readBitsAt env.base.ctx.env.streamBase
            (env.elemOff + (si.val * env.base.ctx.env.nLeaf + r.val) * env.idBits)
            env.idBits env.base.ctx.env.w t.mem = (S.val.orderEmbOfFin S.property r).val) ∧
      (∀ off width, (off + width ≤ env.elemOff ∨ env.elemEndBit ≤ off) →
        readBitsAt env.base.ctx.env.streamBase off width env.base.ctx.env.w t.mem =
          readBitsAt env.base.ctx.env.streamBase off width env.base.ctx.env.w s.mem))
    ⟨rfl, hwf, rfl, hch, fun si h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
    (fun _ hk subIdx t ⟨hsi, hwft, hfrt, hcht, het, hdisjt⟩ _ => by
      subst hsi
      exact initElemStepProg_ft hv hk hwft hfrt hcht het hdisjt)
    (fun _ t ⟨_, hwft, hfrt, hcht, het, hdisjt⟩ _ =>
      ⟨hwft, hfrt, hcht, fun si r => het si (by
        rw [hv.chooseUn_eq]
        exact si.isLt) r, hdisjt⟩)

/-- Worst-case deterministic memory cost bound for `initElemProg`. -/
@[expose] def initElemCost (uLeaf chooseUn : ℕ) : ℕ := 6 * uLeaf * chooseUn

/-- Parameter-free Word-RAM program unranking all `nLeaf`-element subsets into `elemTab`. -/
def initElemProg (env : MinimapElemEnv) : Memory.Prog Unit := do
  let _ ← initElemLoopProg ((env, 0), env.base.chooseUn)
  pure ()

/-- Precondition for `initElemProg` at word width `w`. -/
@[expose] def InitElemPre (w : ℕ) (env : MinimapElemEnv) (s : Memory.State) : Prop :=
  ∃ X, env.base.ctx.env.w = w ∧ env.Valid X s.frontier ∧ Memory.WellFormed w s ∧
    ChooseTabRep env.base.ctx.env env.base.ctx.layout env.base.chooseOff s.mem

/-- Uniform parameter-free `Realizes .exact` certificate for `initElemProg`. -/
theorem realizes_initElem :
    Realizes .exact initElemProg WordEncoding.encode WordEncoding.encode
      InitElemPre (fun _ _ => 0) := by
  realize [realizes_initElemLoop]
  clear hwords
  obtain ⟨X, hew, hv, hwf, hch⟩ := h
  subst hew
  exact (initElemLoopProg_framedTriple hv hwf hch).1

/-- `Memory.FramedTriple` specification of `initElemProg`, establishing `ElemTabRep` within
`env.writeRegion` while preserving `ChooseTabRep` and all disjoint bit intervals outside
`[elemOff, elemEndBit)` (including `powK` at `[mmTabBitOff, mmSubTabOff)` by
`hv.pow_elem_disjoint`). -/
theorem initElemProg_framedTriple {X : ℕ} {env : MinimapElemEnv} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.base.ctx.env.w s)
    (hch : ChooseTabRep env.base.ctx.env env.base.ctx.layout env.base.chooseOff s.mem) :
    Memory.FramedTriple env.base.ctx.env.w s (initElemProg env)
      (initElemCost env.base.ctx.env.uLeaf env.base.chooseUn) env.writeRegion fun _ s' =>
      Memory.WellFormed env.base.ctx.env.w s' ∧ s'.frontier = s.frontier ∧
      ChooseTabRep env.base.ctx.env env.base.ctx.layout env.base.chooseOff s'.mem ∧
      ElemTabRep env s'.mem ∧
      (∀ off width, (off + width ≤ env.elemOff ∨ env.elemEndBit ≤ off) →
        readBitsAt env.base.ctx.env.streamBase off width env.base.ctx.env.w s'.mem =
          readBitsAt env.base.ctx.env.streamBase off width env.base.ctx.env.w s.mem) := by
  obtain ⟨_, _, -, -, hlp, -, hpost⟩ := (initElemLoopProg_framedTriple hv hwf hch).2.exists_eq
  unfold initElemProg initElemCost
  framed_triple

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

end
