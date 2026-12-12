/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.RadixSortProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInit.Layout
import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg
import CslibFrontier.Foundations.Data.Finset.OrderGlue
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega

/-!
# Leaf `Minimap` Subset-Rank Builder on the Word RAM

This module implements and verifies Phase 1 (`minimapBuildSubidxProg`) of the bulk leaf `Minimap`
encoder of [LiLiangYuZhou2024, Sections 3.3 and 5.5] over `RadixSortProg`, `LeafMinimap`, and
`ChooseTabRep`: given `nLeaf` distinct `(keyId, payloadIdx)` pairs in `env.re`, a `(quot, val)`
payload table at `env.qvBitOff`, and precomputed `powK`, `subTab`, and `chooseTab` tables,
`minimapBuildSubidxProg` sorts the pairs via `radixSortEvenProg` and computes the combinatorial
subset rank `(Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf ⟨S, hS⟩).val` via `chooseTab`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafBuildEnv`: 28-word runtime
  descriptor for leaf `Minimap` sorting and subset ranking, with `WordEncoding` (`encLeafBuildEnv`).
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafBuildEnv.chooseEndBit`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafBuildEnv.qvEndBit`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafBuildEnv.streamReg`:
  bitstream bounds and word region.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafBuildLayout`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafBuildEnv.Valid`: parameter,
  bit-width, layout-disjointness, and input-representation validity predicates.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.leafPayloadIdx`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafQvMatch`: sorted payload
  index lookup and `(quot, val)` representation invariant.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.minimapBuildSubidxCost`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.minimapBuildSubidxProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapBuildSubidxPre`: worst-case
  cost bound, parameter-free Word-RAM sort-and-rank program, and realization safety domain.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.subsetEquiv_val_eq_sum`:
  combinatorial number system identity for `Cslib.BitString.subsetEquiv`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.minimapBuildSubidxProg_ft`:
  `Memory.FramedTriple` spec certifying sorted keys, `LeafQvMatch`, `MinimapTablesRep`, bitstream
  preservation, and exact `subsetEquiv` rank output.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.realizes_minimapBuildSubidx`:
  uniform parameter-free `Realizes .exact` (`work = 0`) certificate.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.WordRAM
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
open Cslib.Tactic
open Finset

/-! ## Pure Combinatorial Helpers -/

private theorem filter_ge_succ_mem {U' : ℕ} (S : Finset (Fin U')) {u₀ : ℕ} (hu : u₀ < U')
    (hmem : (⟨u₀, hu⟩ : Fin U') ∈ S) :
    (S.filter fun x => u₀ ≤ x.val) =
      insert ⟨u₀, hu⟩ (S.filter fun x => u₀ + 1 ≤ x.val) := by
  ext x
  simp only [mem_filter, mem_insert]
  exact ⟨fun ⟨hx, hl⟩ => (eq_or_lt_of_le hl).elim
      (fun heq => Or.inl (Fin.ext heq.symm)) (fun hlt => Or.inr ⟨hx, hlt⟩),
    fun hx => hx.elim (fun heq => heq ▸ ⟨hmem, le_rfl⟩)
      (fun ⟨hx, hl⟩ => ⟨hx, Nat.le_of_succ_le hl⟩)⟩

private theorem filter_lt_card_eq_rank {U' n' : ℕ} (S : Finset (Fin U')) (hS : S.card = n')
    {u₀ : ℕ} (hu : u₀ < U') (hmem : (⟨u₀, hu⟩ : Fin U') ∈ S) :
    (S.filter fun x : Fin U' => x.val < u₀).card =
      ((S.orderIsoOfFin hS).symm ⟨⟨u₀, hu⟩, hmem⟩).val := by
  set r₀ := (S.orderIsoOfFin hS).symm ⟨⟨u₀, hu⟩, hmem⟩
  have hr₀ : S.orderEmbOfFin hS r₀ = ⟨u₀, hu⟩ :=
    congrArg Subtype.val (OrderIso.apply_symm_apply (S.orderIsoOfFin hS) ⟨⟨u₀, hu⟩, hmem⟩)
  have hfilt : (S.filter fun x : Fin U' => x.val < u₀) =
      S.filter fun x => x < S.orderEmbOfFin hS r₀ := by
    ext x
    simp only [mem_filter, hr₀, Fin.lt_def]
  rw [hfilt, Cslib.ForMathlib.Finset.card_filter_lt_orderEmbOfFin]

private theorem drop_ofFn_head {U' : ℕ} (S : Finset (Fin U')) {u₀ : ℕ} (hu : u₀ < U') :
    (List.ofFn fun u : Fin U' => decide (u ∈ S)).drop u₀ =
      decide (⟨u₀, hu⟩ ∈ S) :: (List.ofFn fun u : Fin U' => decide (u ∈ S)).drop (u₀ + 1) := by
  have hlen : u₀ < (List.ofFn fun u : Fin U' => decide (u ∈ S)).length := by
    simpa only [List.length_ofFn] using hu
  have h1 := List.getElem_cons_drop hlen
  simpa only [List.getElem_ofFn] using h1.symm

private theorem drop_ofFn_count {U' : ℕ} (S : Finset (Fin U')) :
    ∀ k u₀, u₀ + k = U' →
      ((List.ofFn fun u : Fin U' => decide (u ∈ S)).drop u₀).count true =
        (S.filter fun x => u₀ ≤ x.val).card := by
  intro k
  induction k with
  | zero =>
    intro u₀ hu₀
    have hu_eq : u₀ = U' := by omega
    subst u₀
    rw [List.drop_of_length_le (by simp only [List.length_ofFn, le_refl]), List.count_nil,
      Finset.filter_eq_empty_iff.mpr fun x _ => not_le_of_gt x.isLt, card_empty]
  | succ k ih =>
    intro u₀ hu₀
    have hu_lt : u₀ < U' := by omega
    rw [drop_ofFn_head S hu_lt]
    by_cases hmem : (⟨u₀, hu_lt⟩ : Fin U') ∈ S
    · rw [decide_eq_true hmem, List.count_cons_self, ih (u₀ + 1) (by omega),
        filter_ge_succ_mem S hu_lt hmem, card_insert_of_notMem (by
          simp only [mem_filter, not_and, not_le]
          exact fun _ => Nat.lt_succ_self u₀)]
    · have hfilt : S.filter (fun x => u₀ ≤ x.val) = S.filter fun x => u₀ + 1 ≤ x.val := by
        ext x
        simp only [mem_filter]
        exact ⟨fun ⟨hx, hl⟩ => ⟨hx, lt_of_le_of_ne hl fun heq =>
            hmem ((Fin.ext heq : (⟨u₀, hu_lt⟩ : Fin U') = x) ▸ hx)⟩,
          fun ⟨hx, hl⟩ => ⟨hx, Nat.le_of_succ_le hl⟩⟩
      rw [decide_eq_false hmem, List.count_cons_of_ne (by decide), ih (u₀ + 1) (by omega), hfilt]

private theorem drop_ofFn_rank {U' n' : ℕ} (S : Finset (Fin U')) (hS : S.card = n') :
    ∀ k u₀, u₀ + k = U' →
      Cslib.BitString.rankCombination
          ((List.ofFn fun u : Fin U' => decide (u ∈ S)).drop u₀) =
        ∑ r : Fin n', if u₀ ≤ (S.orderEmbOfFin hS r).val then
          (U' - 1 - (S.orderEmbOfFin hS r).val).choose (n' - r.val) else 0 := by
  intro k
  induction k with
  | zero =>
    intro u₀ hu₀
    obtain rfl : U' = u₀ := by omega
    rw [List.drop_of_length_le (by simp only [List.length_ofFn, le_refl]),
      Cslib.BitString.rankCombination]
    exact (Finset.sum_eq_zero fun r _ =>
      ite_eq_right (not_le_of_gt (S.orderEmbOfFin hS r).isLt)).symm
  | succ k ih =>
    intro u₀ hu₀
    have hu_lt : u₀ < U' := by omega
    rw [drop_ofFn_head S hu_lt]
    by_cases hmem : (⟨u₀, hu_lt⟩ : Fin U') ∈ S
    · set r₀ := (S.orderIsoOfFin hS).symm ⟨⟨u₀, hu_lt⟩, hmem⟩
      have hr₀_val : (S.orderEmbOfFin hS r₀).val = u₀ := congrArg (fun x : S => x.val.val)
        ((S.orderIsoOfFin hS).apply_symm_apply ⟨⟨u₀, hu_lt⟩, hmem⟩)
      have hpart : (S.filter fun x => x.val < u₀).card +
          (S.filter fun x => u₀ ≤ x.val).card = S.card := by
        rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 => by omega)]
        exact congrArg card (Finset.ext fun x => by
          simp only [mem_union, mem_filter]
          exact ⟨fun h => h.elim (·.1) (·.1), fun h =>
            (lt_or_ge x.val u₀).elim (fun h1 => Or.inl ⟨h, h1⟩) (fun h1 => Or.inr ⟨h, h1⟩)⟩)
      have hlt_c := filter_lt_card_eq_rank S hS hu_lt hmem
      have hge_c : (S.filter fun x => u₀ ≤ x.val).card =
          (S.filter fun x => u₀ + 1 ≤ x.val).card + 1 :=
        (congrArg card (filter_ge_succ_mem S hu_lt hmem)).trans (card_insert_of_notMem (by
          simp only [mem_filter, not_and, not_le]
          exact fun _ => Nat.lt_succ_self u₀))
      have hcnt1 := drop_ofFn_count S k (u₀ + 1) (by omega)
      rw [decide_eq_true hmem, Cslib.BitString.rankCombination, List.length_drop, List.length_ofFn,
        show U' - (u₀ + 1) = U' - 1 - u₀ by omega,
        show ((List.ofFn fun u : Fin U' => decide (u ∈ S)).drop (u₀ + 1)).count true + 1 =
          n' - r₀.val by omega, ih (u₀ + 1) (by omega)]
      have hsplit1 := Finset.add_sum_erase (Finset.univ : Finset (Fin n'))
        (fun r => if u₀ ≤ (S.orderEmbOfFin hS r).val then
          (U' - 1 - (S.orderEmbOfFin hS r).val).choose (n' - r.val) else 0) (mem_univ r₀)
      have hsplit2 := Finset.add_sum_erase (Finset.univ : Finset (Fin n'))
        (fun r => if u₀ + 1 ≤ (S.orderEmbOfFin hS r).val then
          (U' - 1 - (S.orderEmbOfFin hS r).val).choose (n' - r.val) else 0) (mem_univ r₀)
      rw [← hsplit1, ← hsplit2, ite_eq_left (le_of_eq hr₀_val.symm),
        ite_eq_right (not_le_of_gt (by omega : (S.orderEmbOfFin hS r₀).val < u₀ + 1)),
        hr₀_val, zero_add]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun r hr => ?_)
      rcases lt_or_gt_of_ne (mem_erase.mp hr).1 with hlt | hgt
      · have hnl : ¬ u₀ ≤ (S.orderEmbOfFin hS r).val :=
          hr₀_val ▸ not_le_of_gt ((S.orderEmbOfFin hS).lt_iff_lt.mpr hlt)
        rw [ite_eq_right (not_le_of_gt (by omega)), ite_eq_right hnl]
      · have hge : u₀ + 1 ≤ (S.orderEmbOfFin hS r).val :=
          hr₀_val ▸ (S.orderEmbOfFin hS).lt_iff_lt.mpr hgt
        rw [ite_eq_left hge, ite_eq_left (by omega)]
    · rw [decide_eq_false hmem, Cslib.BitString.rankCombination, ih (u₀ + 1) (by omega)]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases h1 : u₀ + 1 ≤ (S.orderEmbOfFin hS r).val
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · have hne : (S.orderEmbOfFin hS r).val ≠ u₀ := fun h =>
          hmem ((Fin.ext h : S.orderEmbOfFin hS r = ⟨u₀, hu_lt⟩) ▸ S.orderEmbOfFin_mem hS r)
        rw [ite_eq_right h1, ite_eq_right (by omega)]

/-- Combinatorial number system identity for `Cslib.BitString.subsetEquiv`. -/
theorem subsetEquiv_val_eq_sum {U' n' : ℕ} (S : Finset (Fin U')) (hS : S.card = n') :
    (Cslib.BitString.subsetEquiv U' n' ⟨S, hS⟩).val =
      ∑ r : Fin n', (U' - 1 - (S.orderEmbOfFin hS r).val).choose (n' - r.val) := by
  rw [Cslib.BitString.val_subsetEquiv]
  simpa only [List.drop_zero, Nat.zero_le, ↓reduceIte] using
    drop_ofFn_rank S hS U' 0 (Nat.zero_add U')

/-! ## Environment, Layout, and Validity -/

/-- Runtime parameter record for `minimapBuildSubidxProg`. -/
structure LeafBuildEnv where
  /-- Shared leaf-minimap environment (`powK` and `subTab`). -/
  mm : MinimapEnv
  /-- Bit-packed LSD radix-sort workspace (`keysBase` = key IDs, `valsBase` = payload indices). -/
  re : RadixSortEnv
  /-- Bit offset of the persistent `(uLeaf + 1) * (nLeaf + 1)` Pascal table `chooseTab`. -/
  chooseOff : ℕ
  /-- Entry bit width `subBits` of `chooseTab` (`1 ≤ subBits ≤ w`). -/
  subBits : ℕ
  /-- Half the number of radix-sort passes (`re.keyBits ≤ 2 * halfPasses * re.radBits`). -/
  halfPasses : ℕ
  /-- Bit offset of the `(quot, val)` payload scratch array in `mm.streamBase`. -/
  qvBitOff : ℕ
  /-- Number of entries in the `(quot, val)` payload scratch array. -/
  qvLen : ℕ
  /-- Bit width of each `quot` entry. -/
  qBits : ℕ
  /-- Bit width of each `val` entry. -/
  vBits : ℕ
  deriving DecidableEq

/-- Faithful 28-word encoding of `LeafBuildEnv`. -/
word_enc_structure encLeafBuildEnv : LeafBuildEnv where
  mm : encMinimapEnv,
  re : encRadixSortEnv,
  chooseOff : wordWords,
  subBits : wordWords,
  halfPasses : wordWords,
  qvBitOff : wordWords,
  qvLen : wordWords,
  qBits : wordWords,
  vBits : wordWords

instance : WordEncoding LeafBuildEnv := ⟨28, encLeafBuildEnv⟩

namespace LeafBuildEnv

/-- End bit offset of the persistent Pascal table `chooseTab`. -/
@[expose] def chooseEndBit (env : LeafBuildEnv) : ℕ :=
  env.chooseOff + (env.mm.uLeaf + 1) * (env.mm.nLeaf + 1) * env.subBits

/-- End bit offset of the `(quot, val)` payload scratch array. -/
@[expose] def qvEndBit (env : LeafBuildEnv) : ℕ :=
  env.qvBitOff + env.qvLen * (env.qBits + env.vBits)

/-- Word region covering the unified bitstream of length `totalBits` bits at `env.mm.streamBase`. -/
@[expose, region_simps] def streamReg (env : LeafBuildEnv) (totalBits : ℕ) : Set ℕ :=
  Set.Ico env.mm.streamBase (env.mm.streamBase + packedWords totalBits 1 env.mm.w)

end LeafBuildEnv

attribute [local wram_arith] LeafBuildEnv.chooseEndBit LeafBuildEnv.qvEndBit

/-- Parameter, bit-width, bitstream-bound, and interval-disjointness bundle for `LeafBuildEnv`. -/
structure LeafBuildLayout (env : LeafBuildEnv) (w totalBits : ℕ)
    (l : MinimapReplaceLayout) (frontier : ℕ) : Prop where
  /-- Number of passes `2 * halfPasses` covers all `re.keyBits` key bits. -/
  halfPasses_ge : env.re.keyBits ≤ 2 * env.halfPasses * env.re.radBits
  /-- Total radix shift `2 * halfPasses * re.radBits` fits in a machine word. -/
  halfPasses_fits : Fits w (2 * env.halfPasses * env.re.radBits)
  /-- Minimap word width equals `w`. -/
  mm_w : env.mm.w = w
  /-- Radix-sort length equals `nLeaf`. -/
  nLeaf_eq : env.re.len = env.mm.nLeaf
  /-- Radix-sort workspace words are disjoint from the bitstream words at `streamBase`. -/
  stream_disj : Disjoint env.re.workReg (env.streamReg totalBits)
  /-- `chooseTab` entry width matches `l.subBits`. -/
  subBits_eq : l.subBits = env.subBits
  /-- `chooseTab` entry width fits in `w` bits. -/
  subBits_le : env.subBits ≤ w
  /-- Persistent `chooseTab` lies within `[0, totalBits)`. -/
  choose_bd : env.chooseEndBit ≤ totalBits
  /-- Shared lookup tables (`powK`, `subTab`) lie within `[0, totalBits)`. -/
  tables_bd : mmLookupEndOff env.mm ≤ totalBits
  /-- Payload `(quot, val)` scratch array lies within `[0, totalBits)`. -/
  qv_bd : env.qvEndBit ≤ totalBits
  /-- Total bitstream length `totalBits` fits in a machine word. -/
  totalBits_fits : Fits w totalBits
  /-- Unified bitstream lies below `frontier`. -/
  frontier_le : env.mm.streamBase + packedWords totalBits 1 w ≤ frontier

/-- Full validity bundle for `minimapBuildSubidxProg` combining `LeafBuildLayout`, radix-sort
validity, shared `MinimapTablesRep` / `ChooseTabRep` invariants, and input pair representation. -/
structure LeafBuildEnv.Valid (env : LeafBuildEnv) (w totalBits X Q V : ℕ)
    (l : MinimapReplaceLayout) (scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf)
    (S : Finset (Fin env.mm.uLeaf)) (hS : S.card = env.mm.nLeaf)
    (f : Fin env.mm.uLeaf → Fin Q × Fin V) (s : Memory.State) : Prop extends
    toLayout : LeafBuildLayout env w totalBits l s.frontier where
  /-- Radix-sort workspace is valid at width `w`. -/
  rad_valid : RadixSortValid w env.re s
  /-- Shared lookup tables (`powK` and `subTab`) are valid in `s.mem`. -/
  tables_rep : MinimapTablesRep env.mm X scheme s.mem
  /-- Persistent `chooseTab` is valid in `s.mem`. -/
  choose_rep : ChooseTabRep env.mm l env.chooseOff s.mem
  /-- Input key IDs in `env.re` are duplicate-free. -/
  in_nodup : ((extractPairs env.re.keysBase env.re.valsBase env.re.keyBits env.re.valBits w
    env.re.len s.mem).map Prod.fst).Nodup
  /-- Each input pair `(k, idx)` encodes an element of `S` whose `(quot, val)` payload at `idx`
  matches `f ⟨k, hp⟩`. -/
  in_mem : ∀ p ∈ extractPairs env.re.keysBase env.re.valsBase env.re.keyBits env.re.valBits w
    env.re.len s.mem, ∃ (hp : p.1 < env.mm.uLeaf), (⟨p.1, hp⟩ : Fin env.mm.uLeaf) ∈ S ∧
      p.2 < env.qvLen ∧
      readBitsAt env.mm.streamBase (env.qvBitOff + p.2 * (env.qBits + env.vBits))
        env.qBits env.mm.w s.mem = (f ⟨p.1, hp⟩).1.val ∧
      readBitsAt env.mm.streamBase (env.qvBitOff + p.2 * (env.qBits + env.vBits) + env.qBits)
        env.vBits env.mm.w s.mem = (f ⟨p.1, hp⟩).2.val

/-- Payload table index stored at sorted position `r` (`0` when `re.valBits = 0`). -/
@[expose] def leafPayloadIdx (re : RadixSortEnv) (w : ℕ) (mem : ℕ → ℕ) (r : ℕ) : ℕ :=
  if re.valBits = 0 then 0 else readPacked re.valsBase re.valBits w mem r

/-- Invariant asserting that sorted position `r` points to a `(quot, val)` payload entry matching
`f (S.orderEmbOfFin hS ⟨r, hr⟩)`. -/
@[expose] def LeafQvMatch (env : LeafBuildEnv) (w Q V : ℕ)
    (S : Finset (Fin env.mm.uLeaf)) (hS : S.card = env.mm.nLeaf)
    (f : Fin env.mm.uLeaf → Fin Q × Fin V) (mem : ℕ → ℕ) : Prop :=
  ∀ r (hr : r < env.mm.nLeaf),
    let idx := leafPayloadIdx env.re w mem r
    idx < env.qvLen ∧
    readBitsAt env.mm.streamBase (env.qvBitOff + idx * (env.qBits + env.vBits))
      env.qBits env.mm.w mem = (f (S.orderEmbOfFin hS ⟨r, hr⟩)).1.val ∧
    readBitsAt env.mm.streamBase (env.qvBitOff + idx * (env.qBits + env.vBits) + env.qBits)
      env.vBits env.mm.w mem = (f (S.orderEmbOfFin hS ⟨r, hr⟩)).2.val

/-- Transport `LeafBuildLayout` across an unchanged memory frontier. -/
theorem LeafBuildLayout.of_frontier {env : LeafBuildEnv} {w totalBits fr₁ fr₂ : ℕ}
    {l : MinimapReplaceLayout} (h : LeafBuildLayout env w totalBits l fr₁)
    (hfr : fr₂ = fr₁) : LeafBuildLayout env w totalBits l fr₂ :=
  { h with frontier_le := hfr.symm ▸ h.frontier_le }

private theorem chooseTabRep_subBits_pos {env : LeafBuildEnv} {l : MinimapReplaceLayout}
    {mem : ℕ → ℕ} (hch : ChooseTabRep env.mm l env.chooseOff mem)
    (heq : l.subBits = env.subBits) : 1 ≤ env.subBits := by
  refine Nat.pos_of_ne_zero fun hb0 => ?_
  have h0 := hch.choose_eq 0 (Nat.zero_le _) 0 (Nat.zero_le _)
  have hlt := readBitsAt_lt env.mm.streamBase
    (env.chooseOff + (0 * (env.mm.nLeaf + 1) + 0) * l.subBits) l.subBits env.mm.w mem
  rw [h0, Nat.choose_zero_right, heq, hb0, pow_zero] at hlt
  omega

private theorem chooseUn_le_pow_w_of_rep {e : MinimapEnv} {X w : ℕ}
    {scheme : DynamicMatching.Scheme e.uLeaf e.nLeaf} {mem : ℕ → ℕ}
    (hew : e.w = w) (htab : MinimapTablesRep e X scheme mem) :
    e.uLeaf.choose e.nLeaf ≤ 2 ^ w := by
  have hpos : 1 ≤ (Spillover.spillUniv X e.nLeaf) ^ e.nLeaf :=
    Nat.one_le_pow _ _ (htab.spillRadix_eq ▸ htab.spillRadix_pos)
  exact ((Nat.le_mul_of_pos_right _ hpos).trans htab.hdrUniv_le_pow).trans
    (Nat.pow_le_pow_right two_pos (hew ▸ htab.hdrBits_le_w))

private theorem radixSortValid_key_val_bounds {w : ℕ} {re : RadixSortEnv} {s : Memory.State}
    (hrad : RadixSortValid w re s) :
    re.keysBase + packedWords re.len re.keyBits w ≤ s.frontier ∧
    (0 < re.valBits → re.valsBase + packedWords re.len re.valBits w ≤ s.frontier) := by
  have hw := hrad.w_eq
  have hreg : ∀ b k, re.reg b k ⊆ re.workReg → b + packedWords re.len k w ≤ s.frontier :=
    fun b k hsub => packedWords_add_le_of_subset (fun _ hm =>
      hsub (by simpa only [RadixSortEnv.reg, hw] using hm)) hrad.work_lt
  refine ⟨hreg _ _ fun _ h => by
      simp only [RadixSortEnv.workReg, RadixSortEnv.keysReg, Set.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inl h))),
    fun hvB => hreg _ _ fun _ h => by
      simp only [RadixSortEnv.workReg, RadixSortEnv.valsReg, hvB, ↓reduceIte, Set.mem_union]
      exact Or.inl (Or.inl (Or.inr h))⟩

private theorem chooseEntry_lt_totalBits {env : LeafBuildEnv} {totalBits a r : ℕ}
    (hsbb1 : 1 ≤ env.subBits) (hch_bd : env.chooseEndBit ≤ totalBits) :
    env.chooseOff + ((env.mm.uLeaf - 1 - a) * (env.mm.nLeaf + 1) + (env.mm.nLeaf - r)) *
      env.subBits < totalBits := by
  have h1 := StrideOmega.mul_add_le_of_lt (s := env.mm.nLeaf + 1)
    (by omega : env.mm.uLeaf - 1 - a < env.mm.uLeaf + 1)
  have h2 := StrideOmega.mul_add_le_of_lt (s := env.subBits)
    (show (env.mm.uLeaf - 1 - a) * (env.mm.nLeaf + 1) + (env.mm.nLeaf - r) <
      (env.mm.uLeaf + 1) * (env.mm.nLeaf + 1) by omega)
  dsimp only [LeafBuildEnv.chooseEndBit] at hch_bd
  omega

/-! ## Word-RAM Subprograms and Verification -/

private def leafSubIdxStepProg : (LeafBuildEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((env, r), acc) => do
    let e := env.mm
    let re := env.re
    let a_r ← readPackedGenProg (((re.keysBase, 0), (re.keyBits, re.w)), r)
    let m := e.uLeaf - 1 - a_r
    let k := e.nLeaf - r
    let cOff := env.chooseOff + (m * (e.nLeaf + 1) + k) * env.subBits
    let c ← readBitsAtGenProg ⟨e.streamBase, cOff, env.subBits, e.w⟩
    pure (acc + c)

private def LeafSubIdxStepPre (w : ℕ) : (LeafBuildEnv × ℕ) × ℕ → Memory.State → Prop
  | ((env, r), acc), s =>
    let e := env.mm
    let re := env.re
    ∃ totalBits,
      RadixSortValid w re s ∧
      e.w = w ∧ e.nLeaf = re.len ∧
      1 ≤ e.nLeaf ∧ 1 ≤ e.uLeaf ∧ 1 ≤ env.subBits ∧ env.subBits ≤ w ∧
      env.chooseEndBit ≤ totalBits ∧ Fits w totalBits ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
      r < e.nLeaf ∧ readPacked re.keysBase re.keyBits w s.mem r < e.uLeaf ∧
      acc + readBitsAt e.streamBase
        (env.chooseOff +
          ((e.uLeaf - 1 - readPacked re.keysBase re.keyBits w s.mem r) * (e.nLeaf + 1) +
            (e.nLeaf - r)) * env.subBits)
        env.subBits e.w s.mem < 2 ^ w

private theorem realizes_leafSubIdxStep :
    Realizes .exact leafSubIdxStepProg WordEncoding.encode WordEncoding.encode
      LeafSubIdxStepPre (fun _ _ => 0) := by
  realize [realizes_readPackedGen, realizes_readBitsAtGen]
  all_goals
    clear hwords
    rcases d with ⟨⟨env, r⟩, acc⟩
    obtain ⟨totalBits, hrad, hew, hnl_eq, hn1, hu1, hsbb1, hsbbw, hch_bd, hfit_tb, hfr_st,
      hr_lt, hkey_lt, hacc_lt⟩ := h
    have hw : 0 < w := Nat.zero_lt_of_lt hrad.radBits_lt
    have hw_fit : w < 2 ^ w := Nat.lt_two_pow_self
    have hfr_fit : s.frontier < 2 ^ w := hmem.frontier_fits
    have hrw := hrad.w_eq
    have hkeys_fit : Fits w (env.re.keysBase + packedWords env.re.len env.re.keyBits w) :=
      hmem.frontier_fits.of_le (radixSortValid_key_val_bounds hrad).1
    have hcOff_lt := chooseEntry_lt_totalBits (a := readPacked env.re.keysBase env.re.keyBits w
      s.mem r) (r := r) hsbb1 hch_bd
    have hce1 : env.chooseOff + (env.mm.uLeaf + 1) * (env.mm.nLeaf + 1) ≤ totalBits := by
      have := Nat.le_mul_of_pos_right ((env.mm.uLeaf + 1) * (env.mm.nLeaf + 1)) hsbb1
      dsimp only [LeafBuildEnv.chooseEndBit] at hch_bd
      omega
    have hu1_le : env.mm.uLeaf + 1 ≤ (env.mm.uLeaf + 1) * (env.mm.nLeaf + 1) := by stride_omega
    have hn1_le : env.mm.nLeaf + 1 ≤ (env.mm.uLeaf + 1) * (env.mm.nLeaf + 1) := by stride_omega
    have hm1 := StrideOmega.mul_add_le_of_lt (s := env.mm.nLeaf + 1)
      (by omega : env.mm.uLeaf - 1 - readPacked env.re.keysBase env.re.keyBits w s.mem r <
        env.mm.uLeaf + 1)
    have hm_lt : (env.mm.uLeaf - 1 - readPacked env.re.keysBase env.re.keyBits w s.mem r) *
        (env.mm.nLeaf + 1) + (env.mm.nLeaf - r) <
        (env.mm.uLeaf + 1) * (env.mm.nLeaf + 1) := by omega
    have hst_rp : (Memory.spec 0).clientState s
        (readPackedProg env.re.keysBase 0 env.re.keyBits w r) = s := rfl
    dsimp only [BitAccessPre, Fits, readPackedGenProg] at *
    first
    | exact ⟨env.re.len, hrw.symm, hw, hrad.keyBits_le, hnl_eq.symm ▸ hr_lt,
        by simpa only [Nat.add_zero] using hkeys_fit⟩
    | (simp only [clientResult_readPackedProg, Nat.add_zero, hrw, hst_rp] at *
       exact ⟨totalBits, hew, hw, hsbbw, hcOff_lt, hfr_st⟩)
    | (simp only [clientResult_readPackedProg, clientResult_readBitsAtGenProg,
        Nat.add_zero, hrw, hst_rp] at *
       exact hacc_lt)
    | (try simp only [clientResult_readPackedProg, Nat.add_zero] at *
       rw [hrw] at *
       omega)

/-- Worst-case deterministic memory cost bound for `minimapBuildSubidxProg`. -/
@[expose] def minimapBuildSubidxCost (env : LeafBuildEnv) : ℕ :=
  2 * env.halfPasses * (env.re.cntWords + 6 * 2 ^ env.re.radBits + 26 * env.mm.nLeaf) +
    4 * env.mm.nLeaf

/-- Parameter-free Word-RAM program sorting `nLeaf` `(keyId, payloadIdx)` pairs via
`radixSortEvenProg` and computing the active subset rank `subIdx` via `chooseTab`. -/
def minimapBuildSubidxProg (env : LeafBuildEnv) : Memory.Prog ℕ := do
  radixSortEvenProg env.re env.halfPasses
  forRangeFoldProg leafSubIdxStepProg env env.mm.nLeaf 0

/-- Safety domain for parameter-free Word-RAM realization of `minimapBuildSubidxProg`. -/
@[expose] def MinimapBuildSubidxPre (w : ℕ) (env : LeafBuildEnv) (s : Memory.State) : Prop :=
  ∃ (totalBits X Q V : ℕ) (l : MinimapReplaceLayout)
    (scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf)
    (S : Finset (Fin env.mm.uLeaf)) (hS : S.card = env.mm.nLeaf)
    (f : Fin env.mm.uLeaf → Fin Q × Fin V),
    Memory.WellFormed w s ∧ env.Valid w totalBits X Q V l scheme S hS f s

private theorem leafSubIdxStep_ft {w totalBits X : ℕ} {env : LeafBuildEnv}
    {l : MinimapReplaceLayout} {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf}
    {S : Finset (Fin env.mm.uLeaf)} {hS : S.card = env.mm.nLeaf}
    {s : Memory.State}
    (hlay : LeafBuildLayout env w totalBits l s.frontier)
    (hrad : RadixSortValid w env.re s)
    (htab : MinimapTablesRep env.mm X scheme s.mem)
    (hch : ChooseTabRep env.mm l env.chooseOff s.mem)
    (hsorted : ∀ r : Fin env.mm.nLeaf,
      readPacked env.re.keysBase env.re.keyBits w s.mem r.val = (S.orderEmbOfFin hS r).val)
    {r acc : ℕ} (hr : r < env.mm.nLeaf)
    (hacc : acc = ∑ j ∈ Finset.range r, if hj : j < env.mm.nLeaf then
      (env.mm.uLeaf - 1 - (S.orderEmbOfFin hS ⟨j, hj⟩).val).choose (env.mm.nLeaf - j) else 0) :
    let subTerm (j : ℕ) := if hj : j < env.mm.nLeaf then
      (env.mm.uLeaf - 1 - (S.orderEmbOfFin hS ⟨j, hj⟩).val).choose (env.mm.nLeaf - j) else 0
    LeafSubIdxStepPre w ((env, r), acc) s ∧
    Memory.FramedTriple w s (leafSubIdxStepProg ((env, r), acc)) 4 ∅ fun acc' t =>
      t = s ∧ acc' = acc + subTerm r := by
  intro subTerm
  have hw : 0 < w := Nat.zero_lt_of_lt hrad.radBits_lt
  have hsbb1 := chooseTabRep_subBits_pos hch hlay.subBits_eq
  set aVal := (S.orderEmbOfFin hS ⟨r, hr⟩).val
  have ha_lt : aVal < env.mm.uLeaf := (S.orderEmbOfFin hS ⟨r, hr⟩).isLt
  have hsubIdx := subsetEquiv_val_eq_sum S hS
  have hterm_eq : subTerm r = (env.mm.uLeaf - 1 - aVal).choose (env.mm.nLeaf - r) :=
    dite_eq_left hr
  have hsum_le : acc + subTerm r ≤
      (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf ⟨S, hS⟩).val := by
    rw [hacc, ← Finset.sum_range_succ, hsubIdx, Finset.sum_fin_eq_sum_range]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hr)
  have hsum_lt_w : acc + subTerm r < 2 ^ w :=
    hsum_le.trans_lt (lt_of_lt_of_le (Cslib.BitString.subsetEquiv _ _ _).isLt
      (chooseUn_le_pow_w_of_rep hlay.mm_w htab))
  have hch_rd : readBitsAt env.mm.streamBase
      (env.chooseOff + ((env.mm.uLeaf - 1 - aVal) * (env.mm.nLeaf + 1) + (env.mm.nLeaf - r)) *
        env.subBits) env.subBits env.mm.w s.mem = subTerm r := by
    rw [← hlay.subBits_eq,
      hch.choose_eq (env.mm.uLeaf - 1 - aVal) (by omega) (env.mm.nLeaf - r) (by omega), hterm_eq]
  set cOff := env.chooseOff +
    ((env.mm.uLeaf - 1 - aVal) * (env.mm.nLeaf + 1) + (env.mm.nLeaf - r)) * env.subBits
  have hr_rd := framedTriple_readPacked0 (base := env.re.keysBase) (k := env.re.keyBits)
    (N := env.re.len) (idx := r) hw (hlay.nLeaf_eq.symm ▸ hr) (radixSortValid_key_val_bounds hrad).1
  have hcOff_lt := chooseEntry_lt_totalBits (a := aVal) (r := r) hsbb1 hlay.choose_bd
  have hc_rd : Memory.FramedTriple w s
      (readBitsAtGenProg ⟨env.mm.streamBase, cOff, env.subBits, env.mm.w⟩) 2 ∅ fun c t =>
      c = readBitsAt env.mm.streamBase cOff env.subBits w s.mem ∧ t = s :=
    (readBitsAtGenProg_framedTriple (a := ⟨env.mm.streamBase, cOff, env.subBits, env.mm.w⟩)
      hlay.mm_w hw hcOff_lt hlay.frontier_le).mono le_rfl fun _ _ h => by
        dsimp only at h
        exact h
  have hu1 : 1 ≤ env.mm.uLeaf := Nat.lt_of_lt_of_le htab.nLeaf_pos htab.nLeaf_le_uLeaf
  have hsr : readPacked env.re.keysBase env.re.keyBits w s.mem r = aVal := hsorted ⟨r, hr⟩
  refine ⟨⟨totalBits, hrad, hlay.mm_w, hlay.nLeaf_eq.symm, htab.nLeaf_pos, hu1, hsbb1,
      hlay.subBits_le, hlay.choose_bd, hlay.totalBits_fits, hlay.frontier_le, hr,
      hsr.symm ▸ ha_lt, ?_⟩, ?_⟩
  · rw [hsr, hch_rd]
    exact hsum_lt_w
  · unfold leafSubIdxStepProg
    dsimp only
    rw [hrad.w_eq]
    framed_triple [hr_rd, hc_rd, hsr]
    refine ⟨rfl, ?_⟩
    rw [← hlay.mm_w, hch_rd]

private theorem leafSubIdxLoop_framed {w totalBits X : ℕ} {env : LeafBuildEnv}
    {l : MinimapReplaceLayout} {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf}
    {S : Finset (Fin env.mm.uLeaf)} {hS : S.card = env.mm.nLeaf}
    {s : Memory.State}
    (hlay : LeafBuildLayout env w totalBits l s.frontier)
    (hrad : RadixSortValid w env.re s)
    (htab : MinimapTablesRep env.mm X scheme s.mem)
    (hch : ChooseTabRep env.mm l env.chooseOff s.mem)
    (hsorted : ∀ r : Fin env.mm.nLeaf,
      readPacked env.re.keysBase env.re.keyBits w s.mem r.val = (S.orderEmbOfFin hS r).val) :
    forRangeFoldSafe leafSubIdxStepProg LeafSubIdxStepPre w env env.mm.nLeaf 0 s ∧
    Memory.FramedTriple w s (forRangeFoldProg leafSubIdxStepProg env env.mm.nLeaf 0)
      (4 * env.mm.nLeaf) ∅ fun subIdx t =>
      t = s ∧ subIdx = (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf ⟨S, hS⟩).val := by
  let subTerm (j : ℕ) := if hj : j < env.mm.nLeaf then
    (env.mm.uLeaf - 1 - (S.orderEmbOfFin hS ⟨j, hj⟩).val).choose (env.mm.nLeaf - j) else 0
  refine forRangeFoldProg_framed (w := w) (s := s) (body := leafSubIdxStepProg)
    (bodySafe := LeafSubIdxStepPre) (env := env) (n := env.mm.nLeaf) (c := 4) (S := ∅)
    (fun k acc t => t = s ∧ acc = ∑ j ∈ Finset.range k, subTerm j)
    ⟨rfl, by simp only [Finset.range_zero, Finset.sum_empty]⟩
    (fun k hk acc t ⟨ht, hacc⟩ _ => by
      subst ht
      obtain ⟨hsf, hft⟩ := leafSubIdxStep_ft hlay hrad htab hch hsorted hk hacc
      exact ⟨hsf, hft.mono le_rfl fun acc' t' ⟨ht', hacc'⟩ =>
        ⟨ht', by rw [hacc', hacc, Finset.sum_range_succ]⟩⟩)
    fun acc t ⟨ht, hacc⟩ _ => ⟨ht, by
      rw [hacc, subsetEquiv_val_eq_sum S hS, Finset.sum_fin_eq_sum_range]⟩

private theorem readBitsAt_congr_of_lt {base off width w totalBits : ℕ} {mem mem' : ℕ → ℕ}
    (hw : 0 < w) (hbd : off + width ≤ totalBits)
    (heq : ∀ a, base ≤ a → a < base + packedWords totalBits 1 w → mem' a = mem a) :
    readBitsAt base off width w mem' = readBitsAt base off width w mem := by
  by_cases hw0 : width = 0
  · subst hw0
    have hL := readBitsAt_lt base off 0 w mem'
    have hR := readBitsAt_lt base off 0 w mem
    rw [pow_zero] at hL hR
    omega
  · exact readBitsAt_congr hw (by omega) heq

private theorem radixSort_preserves_stream {w totalBits X Q V : ℕ} {env : LeafBuildEnv}
    {l : MinimapReplaceLayout} {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf}
    {S : Finset (Fin env.mm.uLeaf)} {hS : S.card = env.mm.nLeaf}
    {f : Fin env.mm.uLeaf → Fin Q × Fin V} {s₀ sSort : Memory.State}
    (hv₀ : env.Valid w totalBits X Q V l scheme S hS f s₀)
    (hmod : Memory.Modifies env.re.workReg s₀ sSort) :
    MinimapTablesRep env.mm X scheme sSort.mem ∧
    ChooseTabRep env.mm l env.chooseOff sSort.mem ∧
    ∀ a ∈ env.streamReg totalBits, sSort.mem a = s₀.mem a := by
  have hw : 0 < w := Nat.zero_lt_of_lt hv₀.rad_valid.radBits_lt
  have hstream : ∀ a ∈ env.streamReg totalBits, sSort.mem a = s₀.mem a := fun a ha =>
    hmod.mem_eq_of_not_mem (by
        have ha' := Set.mem_Ico.mp ha
        rw [hv₀.mm_w] at ha'
        exact lt_of_lt_of_le ha'.2 hv₀.frontier_le)
      (Set.disjoint_right.mp hv₀.stream_disj ha)
  have hmc : ∀ a, env.mm.streamBase ≤ a →
      a < env.mm.streamBase + packedWords totalBits 1 w → sSort.mem a = s₀.mem a :=
    fun a ha1 ha2 => hstream a ⟨ha1, by simpa only [hv₀.mm_w] using ha2⟩
  have htab : MinimapTablesRep env.mm X scheme sSort.mem :=
    hv₀.tables_rep.congr fun off width _ h2 =>
      hv₀.mm_w.symm ▸ readBitsAt_congr_of_lt hw (h2.trans hv₀.tables_bd) hmc
  have hch : ChooseTabRep env.mm l env.chooseOff sSort.mem :=
    ⟨fun m hm j hj => by
      have h1 := StrideOmega.mul_add_le_of_lt (s := env.mm.nLeaf + 1)
        (by omega : m < env.mm.uLeaf + 1)
      have h2 := StrideOmega.mul_add_le_of_lt (s := env.subBits)
        (show m * (env.mm.nLeaf + 1) + j < (env.mm.uLeaf + 1) * (env.mm.nLeaf + 1) by omega)
      have hbd : env.chooseOff + (env.mm.uLeaf + 1) * (env.mm.nLeaf + 1) * env.subBits ≤
          totalBits := hv₀.choose_bd
      rw [hv₀.mm_w, readBitsAt_congr_of_lt hw (by
          rw [hv₀.subBits_eq]
          omega) hmc, ← hv₀.mm_w]
      exact hv₀.choose_rep.choose_eq m hm j hj⟩
  exact ⟨htab, hch, hstream⟩

private theorem radixSort_preserves_qv {w totalBits X Q V : ℕ} {env : LeafBuildEnv}
    {l : MinimapReplaceLayout} {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf}
    {S : Finset (Fin env.mm.uLeaf)} {hS : S.card = env.mm.nLeaf}
    {f : Fin env.mm.uLeaf → Fin Q × Fin V} {s₀ sSort : Memory.State}
    (hv₀ : env.Valid w totalBits X Q V l scheme S hS f s₀) (hfr_sort : sSort.frontier = s₀.frontier)
    (hstream : ∀ a ∈ env.streamReg totalBits, sSort.mem a = s₀.mem a)
    (hperm : (extractPairs env.re.keysBase env.re.valsBase env.re.keyBits env.re.valBits w
        env.re.len sSort.mem).Perm
      (extractPairs env.re.keysBase env.re.valsBase env.re.keyBits env.re.valBits w
        env.re.len s₀.mem))
    (hpw : (extractPairs env.re.keysBase env.re.valsBase env.re.keyBits env.re.valBits w
        env.re.len sSort.mem).Pairwise fun a b => a.1 ≤ b.1) :
    RadixSortValid w env.re sSort ∧
    (∀ r : Fin env.mm.nLeaf,
      readPacked env.re.keysBase env.re.keyBits w sSort.mem r.val = (S.orderEmbOfFin hS r).val) ∧
    LeafQvMatch env w Q V S hS f sSort.mem := by
  have hw : 0 < w := Nat.zero_lt_of_lt hv₀.rad_valid.radBits_lt
  have hmc : ∀ a, env.mm.streamBase ≤ a →
      a < env.mm.streamBase + packedWords totalBits 1 w → sSort.mem a = s₀.mem a :=
    fun a ha1 ha2 => hstream a ⟨ha1, by simpa only [hv₀.mm_w] using ha2⟩
  set sorted := extractPairs env.re.keysBase env.re.valsBase env.re.keyBits env.re.valBits w
    env.re.len sSort.mem
  have hlen : sorted.length = env.mm.nLeaf := by
    simp only [sorted, extractPairs, List.length_map, List.length_range, hv₀.nLeaf_eq]
  have hmem : ∀ p ∈ sorted,
      ∃ (hp : p.1 < env.mm.uLeaf), (⟨p.1, hp⟩ : Fin env.mm.uLeaf) ∈ S ∧ p.2 < env.qvLen ∧
        readBitsAt env.mm.streamBase (env.qvBitOff + p.2 * (env.qBits + env.vBits))
          env.qBits env.mm.w sSort.mem = (f ⟨p.1, hp⟩).1.val ∧
        readBitsAt env.mm.streamBase (env.qvBitOff + p.2 * (env.qBits + env.vBits) + env.qBits)
          env.vBits env.mm.w sSort.mem = (f ⟨p.1, hp⟩).2.val := fun p hp => by
    obtain ⟨hp_lt, hp_S, hp2_lt, hq_eq, hv_eq⟩ := hv₀.in_mem p (hperm.subset hp)
    have hmul := StrideOmega.mul_add_le_of_lt (s := env.qBits + env.vBits) hp2_lt
    have hqv_bd : env.qvBitOff + env.qvLen * (env.qBits + env.vBits) ≤ totalBits := hv₀.qv_bd
    rw [hv₀.mm_w]
    exact ⟨hp_lt, hp_S, hp2_lt,
      (readBitsAt_congr_of_lt hw (by omega) hmc).trans (hv₀.mm_w ▸ hq_eq),
      (readBitsAt_congr_of_lt hw (by omega) hmc).trans (hv₀.mm_w ▸ hv_eq)⟩
  have horderEmb : ∀ r : Fin env.mm.nLeaf,
      readPacked env.re.keysBase env.re.keyBits w sSort.mem r.val = (S.orderEmbOfFin hS r).val := by
    intro r
    let s0 := sorted.map fun p => (p.1, 0)
    have heq := sorted_perm_eq_orderEmbOfFin (f := fun _ => 0) hS
      (by simp only [s0, List.length_map, hlen])
      (by simpa only [s0, List.map_map, Function.comp_def] using
        (hperm.map Prod.fst).nodup_iff.mpr hv₀.in_nodup)
      (fun p hp => by
        rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
        obtain ⟨hk_lt, hk_S, _, _, _⟩ := hmem q hq
        exact ⟨⟨q.1, hk_lt⟩, hk_S, rfl, rfl⟩)
      (List.Perm.refl s0) (List.Pairwise.map _ (fun _ _ h => h) hpw) r
    simpa only [s0, sorted, extractPairs, List.getElem_map, List.getElem_range] using
      congrArg Prod.fst heq
  have hidx : LeafQvMatch env w Q V S hS f sSort.mem := fun r hr => by
    obtain ⟨hp_lt, _, hp2_lt, hq_eq, hv_eq⟩ :=
      hmem _ (List.getElem_mem (l := sorted) (hr.trans_eq hlen.symm))
    have hfst : (sorted[r]'(hr.trans_eq hlen.symm)).1 = (S.orderEmbOfFin hS ⟨r, hr⟩).val := by
      simpa only [sorted, extractPairs, List.getElem_map, List.getElem_range] using
        horderEmb ⟨r, hr⟩
    have hsnd : (sorted[r]'(hr.trans_eq hlen.symm)).2 = leafPayloadIdx env.re w sSort.mem r := by
      simp only [sorted, extractPairs, leafPayloadIdx, List.getElem_map, List.getElem_range]
      split_ifs with hv0
      · rw [hv0]
        have h0 := readPacked_lt env.re.valsBase 0 w sSort.mem r
        rw [pow_zero] at h0
        omega
      · rfl
    have hfe : (⟨_, hp_lt⟩ : Fin env.mm.uLeaf) = S.orderEmbOfFin hS ⟨r, hr⟩ := Fin.ext hfst
    dsimp only
    rw [← hsnd]
    rw [hfe] at hq_eq hv_eq
    exact ⟨hp2_lt, hq_eq, hv_eq⟩
  exact ⟨{ hv₀.rad_valid with work_lt := fun a ha => hfr_sort ▸ hv₀.rad_valid.work_lt a ha },
    horderEmb, hidx⟩

private theorem minimapBuildSubidx_safe_and_ft {w totalBits X Q V : ℕ} {env : LeafBuildEnv}
    {l : MinimapReplaceLayout} {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf}
    {S : Finset (Fin env.mm.uLeaf)} {hS : S.card = env.mm.nLeaf}
    {f : Fin env.mm.uLeaf → Fin Q × Fin V} {s₀ : Memory.State}
    (hwf₀ : Memory.WellFormed w s₀) (hv₀ : env.Valid w totalBits X Q V l scheme S hS f s₀) :
    let subIdxFin := Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf ⟨S, hS⟩
    (RadixSortValid w env.re s₀ ∧ Fits w (2 * env.halfPasses * env.re.radBits)) ∧
    forRangeFoldSafe leafSubIdxStepProg LeafSubIdxStepPre w env env.mm.nLeaf 0
      ((Memory.spec 0).clientState s₀ (radixSortEvenProg env.re env.halfPasses)) ∧
    Memory.FramedTriple w s₀ (minimapBuildSubidxProg env) (minimapBuildSubidxCost env)
      env.re.workReg fun subIdx s₁ =>
      subIdx = subIdxFin.val ∧ Memory.WellFormed w s₁ ∧ s₁.frontier = s₀.frontier ∧
      RadixSortValid w env.re s₁ ∧
      MinimapTablesRep env.mm X scheme s₁.mem ∧
      (∀ a ∈ env.streamReg totalBits, s₁.mem a = s₀.mem a) ∧
      (∀ r : Fin env.mm.nLeaf,
        readPacked env.re.keysBase env.re.keyBits w s₁.mem r.val = (S.orderEmbOfFin hS r).val) ∧
      LeafQvMatch env w Q V S hS f s₁.mem := by
  have hsort := radixSortEvenProg_framedTriple hwf₀ hv₀.rad_valid hv₀.halfPasses_ge
  obtain ⟨_, sSort, _, hst_sort, hsort_ft, hsort_mod, ⟨hfr_sort, hwf_sort⟩,
    _, hperm_sort, hpw_sort⟩ := hsort.exists_eq
  obtain ⟨htab_sort, hch_sort, hstream_sort⟩ :=
    radixSort_preserves_stream hv₀ hsort_mod
  obtain ⟨hrad_sort, horderEmb, hidx_sort⟩ :=
    radixSort_preserves_qv hv₀ hfr_sort hstream_sort hperm_sort hpw_sort
  obtain ⟨hsafe_sub, hft_sub⟩ := leafSubIdxLoop_framed (hv₀.toLayout.of_frontier hfr_sort)
    hrad_sort htab_sort hch_sort horderEmb
  refine ⟨⟨hv₀.rad_valid, hv₀.halfPasses_fits⟩, hst_sort ▸ hsafe_sub, ?_⟩
  unfold minimapBuildSubidxProg minimapBuildSubidxCost
  exact (hsort_ft.call_eq subset_rfl (hft_sub.frame_mono (Set.empty_subset _))).mono
    (le_of_eq (by rw [hv₀.nLeaf_eq])) fun _ _ ⟨hs₁, hsubIdx⟩ => hs₁ ▸ ⟨hsubIdx, hwf_sort,
      hfr_sort, hrad_sort, htab_sort, hstream_sort, horderEmb, hidx_sort⟩

/-- `Memory.FramedTriple` specification of `minimapBuildSubidxProg` sorting `(keyId, payloadIdx)`
pairs within `env.re.workReg`, preserving `MinimapTablesRep` and all words in
`env.streamReg totalBits`, establishing `LeafQvMatch`, and returning the exact combinatorial
subset index `(Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf ⟨S, hS⟩).val`. -/
theorem minimapBuildSubidxProg_ft {w totalBits X Q V : ℕ} {env : LeafBuildEnv}
    {l : MinimapReplaceLayout} {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf}
    {S : Finset (Fin env.mm.uLeaf)} {hS : S.card = env.mm.nLeaf}
    {f : Fin env.mm.uLeaf → Fin Q × Fin V} {s₀ : Memory.State}
    (hwf₀ : Memory.WellFormed w s₀) (hv₀ : env.Valid w totalBits X Q V l scheme S hS f s₀) :
    let subIdxFin := Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf ⟨S, hS⟩
    Memory.FramedTriple w s₀ (minimapBuildSubidxProg env) (minimapBuildSubidxCost env)
      env.re.workReg fun subIdx s₁ =>
      subIdx = subIdxFin.val ∧ Memory.WellFormed w s₁ ∧ s₁.frontier = s₀.frontier ∧
      RadixSortValid w env.re s₁ ∧
      MinimapTablesRep env.mm X scheme s₁.mem ∧
      (∀ a ∈ env.streamReg totalBits, s₁.mem a = s₀.mem a) ∧
      (∀ r : Fin env.mm.nLeaf,
        readPacked env.re.keysBase env.re.keyBits w s₁.mem r.val = (S.orderEmbOfFin hS r).val) ∧
      LeafQvMatch env w Q V S hS f s₁.mem := by
  obtain ⟨_, _, hft⟩ := minimapBuildSubidx_safe_and_ft hwf₀ hv₀
  exact hft

/-- Uniform parameter-free `Realizes .exact` certificate (`work = 0`) for
`minimapBuildSubidxProg`. -/
theorem realizes_minimapBuildSubidx :
    Realizes .exact minimapBuildSubidxProg WordEncoding.encode WordEncoding.encode
      MinimapBuildSubidxPre (fun _ _ => 0) := by
  have hsubLoop := realizes_forRangeFoldProg realizes_leafSubIdxStep fun ⟨⟨env, r⟩, acc⟩ s => by
    dsimp only [leafSubIdxStepProg]
    rw [memoryCost_bind', memoryCost_readPackedGen]
    omega
  unfold minimapBuildSubidxProg
  realize [realizes_radixSortEvenProg, hsubLoop]
  all_goals
    clear hwords
    rename' d => env
    obtain ⟨totalBits, X, Q, V, l, scheme, S, hS, f, hwf, hv⟩ := h
    obtain ⟨hrad0, hsafe_sub, _⟩ := minimapBuildSubidx_safe_and_ft hwf hv
    first
    | exact hrad0.1
    | exact hrad0.2
    | exact hsafe_sub

/-! ## Non-Vacuity Check -/

private def testSubidxMem (a : ℕ) : ℕ :=
  if a = 3 then 1
  else if a = 15 then 17
  else if a = 16 then 37
  else if a = 17 then 1
  else if a = 18 then 1
  else if a = 19 then 6
  else if a = 20 then 12
  else 0

private def testSubidxEnv : LeafBuildEnv :=
  { mm := ⟨6, 15, 2, 1, 1, 6, 1, 12, 24⟩
    re := ⟨0, 3, 6, 9, 12, 3, 1, 1, 1, 1, 1, 6⟩
    chooseOff := 0
    subBits := 2
    halfPasses := 1
    qvBitOff := 30
    qvLen := 2
    qBits := 1
    vBits := 1 }

private theorem testSubidx_singleton_rank (a : Fin 2) :
    (Cslib.BitString.subsetEquiv 2 1 ⟨({a} : Finset (Fin 2)), Finset.card_singleton a⟩).val =
      1 - a.val := by
  have hemb : ({a} : Finset (Fin 2)).orderEmbOfFin (Finset.card_singleton a) 0 = a :=
    Finset.mem_singleton.mp (({a} : Finset (Fin 2)).orderEmbOfFin_mem (Finset.card_singleton a) 0)
  rw [subsetEquiv_val_eq_sum]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
  rw [congrArg Fin.val hemb]
  fin_cases a <;> decide

private theorem testSubidx_valid :
    Memory.WellFormed 6 ⟨testSubidxMem, 23⟩ ∧
    testSubidxEnv.Valid 6 34 4 2 2 ⟨2, 2, 28, 0, 0⟩ (fun _ => Equiv.refl _)
      ({0} : Finset (Fin 2)) rfl (fun _ => (1, 1)) ⟨testSubidxMem, 23⟩ := by
  have hpw1 : packedWords 1 1 6 = 3 := by decide
  have hwf : Memory.WellFormed 6 ⟨testSubidxMem, 23⟩ := by
    refine ⟨by decide, fun a => ?_⟩
    simp only [testSubidxMem]
    split_ifs <;> decide
  have hlay : LeafBuildLayout testSubidxEnv 6 34 ⟨2, 2, 28, 0, 0⟩ 23 :=
    ⟨by decide, by decide, rfl, rfl, Set.disjoint_iff.mpr fun a ⟨h1, h2⟩ => by
        simp only [region_simps, testSubidxEnv, hpw1, show packedWords 34 1 6 = 8 from by decide,
          Set.mem_union, Set.mem_Ico, Nat.zero_lt_one, ↓reduceIte] at h1 h2
        omega,
      rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hrad : RadixSortValid 6 testSubidxEnv.re ⟨testSubidxMem, 23⟩ :=
    ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide,
      fun a ha => by
        simp only [region_simps, testSubidxEnv, hpw1, Set.mem_union, Set.mem_Ico,
          Nat.zero_lt_one, ↓reduceIte] at ha
        dsimp only
        omega,
      by simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
           forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true,
           Set.disjoint_iff, Set.subset_def, Set.mem_inter_iff, Set.mem_empty_iff_false,
           Set.mem_Ico, region_simps, testSubidxEnv, hpw1, Nat.zero_lt_one, ↓reduceIte]
         refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
         all_goals exact fun _ _ => by omega⟩
  have htab : MinimapTablesRep testSubidxEnv.mm 4 (fun _ => Equiv.refl _) testSubidxMem :=
    ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
      fun r (hr : r ≤ 1) => by interval_cases r <;> decide,
      fun subIdx u => by
        dsimp only [testSubidxEnv]
        have hs : ∀ (i : Fin (Nat.choose 2 1)) (a : Fin 2), i.val = 1 - a.val →
            ((Cslib.BitString.subsetEquiv 2 1).symm i).val = ({a} : Finset (Fin 2)) :=
          fun i a h => congrArg Subtype.val ((Cslib.BitString.subsetEquiv 2 1).symm_apply_eq.mpr
            (Fin.ext (h.trans (testSubidx_singleton_rank a).symm)))
        have h0 := hs ⟨0, by decide⟩ 1 rfl
        have h1 := hs ⟨1, by decide⟩ 0 rfl
        fin_cases subIdx <;> fin_cases u
        · rw [dite_eq_right fun h =>
            absurd (congrArg Fin.val (Finset.mem_singleton.mp (h0 ▸ h))) (by decide)]
          decide
        · rw [dite_eq_left (h0.symm ▸ (by decide : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)))),
            show readBitsAt 15 (24 + (0 * 2 + 1) * 1) 1 6 testSubidxMem = 1 from by decide]
          omega
        · rw [dite_eq_left (h1.symm ▸ (by decide : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)))),
            show readBitsAt 15 (24 + (1 * 2 + 0) * 1) 1 6 testSubidxMem = 1 from by decide]
          omega
        · rw [dite_eq_right fun h =>
            absurd (congrArg Fin.val (Finset.mem_singleton.mp (h1 ▸ h))) (by decide)]
          decide⟩
  exact ⟨hwf, hlay, hrad, htab,
    ⟨fun m (hm : m ≤ 2) j (hj : j ≤ 1) => by interval_cases m <;> interval_cases j <;> decide⟩,
    by simp only [extractPairs, testSubidxEnv, List.range_one, List.map_cons, List.map_nil,
         List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self],
    fun p hp => by
      simp only [extractPairs, testSubidxEnv, List.range_one, List.map_cons, List.map_nil,
        List.mem_singleton] at hp
      subst hp
      exact ⟨by decide, Finset.mem_singleton.mpr (Fin.ext (by decide)),
        by decide, by decide, by decide⟩⟩

private example :
    ∃ (s₀ : Memory.State) (X Q V : ℕ) (scheme : DynamicMatching.Scheme 2 1)
      (S : Finset (Fin 2)) (hS : S.card = 1) (f : Fin 2 → Fin Q × Fin V),
      (Memory.spec 0).clientResult s₀ (minimapBuildSubidxProg testSubidxEnv) = 1 ∧
      1 = (Cslib.BitString.subsetEquiv 2 1 ⟨S, hS⟩).val ∧
      MinimapTablesRep testSubidxEnv.mm X scheme
        ((Memory.spec 0).clientState s₀ (minimapBuildSubidxProg testSubidxEnv)).mem ∧
      LeafQvMatch testSubidxEnv 6 Q V S hS f
        ((Memory.spec 0).clientState s₀ (minimapBuildSubidxProg testSubidxEnv)).mem := by
  obtain ⟨hwf, hv⟩ := testSubidx_valid
  obtain ⟨_, _, _, hres, _, _, _, htab₁, _, _, hqv₁⟩ :=
    framedTriple_iff_realization.mp (minimapBuildSubidxProg_ft hwf hv)
  exact ⟨_, 4, 2, 2, _, _, rfl, _, hres.trans (testSubidx_singleton_rank 0),
    (testSubidx_singleton_rank 0).symm, htab₁, hqv₁⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

end
