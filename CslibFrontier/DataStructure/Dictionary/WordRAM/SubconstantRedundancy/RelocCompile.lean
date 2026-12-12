/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
public import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
public import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega

/-!
# Generic Two-Phase Relocation Bytecode Compiler

This module compiles arbitrary partial functions `target : ℕ → ℕ` on `[0, n')` (encoding
`none ↦ 0`, `some src ↦ src + 1` with `target dst ≤ n'`) into at most `2 * n'` micro-instructions
decoded by `LeafMinimapReplace.evalRelocOps` (`op = 0`: copy `src → dst`; `op = 1`: load
`reg := slots[src]`; `op = 2`: store `slots[dst] := reg`), with zero dependencies on
`DynamicMatching` or leaf minimap structures beyond `Bitstream` (packed bitfield access) and
`LeafMinimapReplace.evalRelocOps`. It is original formalization infrastructure toward `#5349`
([LiLiangYuZhou2024]).

Both a pure specification (`emitRelocPure`) and a bitstream-backed parameter-free (`¬ReadsWidth`)
Word-RAM program (`emitRelocGenProg`) are provided:

1. **Phase 1 (DAG path peeling):** Repeatedly locates an active `dst < n'` with in-degree `0` in
   `target`, emits `op = 0` (`src → dst`), and clears `target[dst] := 0`.
2. **Phase 2 (Cycle decomposition via temporary register):** Traces each remaining active cycle
   starting at `start`, emitting `op = 1` (`load start`), `op = 0` along the cycle, and `op = 2`
   (`store cur`) upon returning to `start`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.emitRelocPure`
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RelocEmitEnv`
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.emitRelocGenProg`

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.emitRelocPure_len_le`
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.emitRelocPure_spec`
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.emitRelocPure_code_lt`
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RelocEmitEnv.Valid.w_pos`
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.realizes_emitRelocGen`
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.emitRelocGenProg_framedTriple`

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
open Finset

/-! ### 1. Pure 2-phase relocation compiler -/

/-- Pure single-step scan testing whether any `j` satisfies `arr j = 1 + dst`. -/
@[expose] def hasRefStepPure (arr : ℕ → ℕ) (dst : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  (st.1 + 1, if arr st.1 = 1 + dst then 1 else st.2)

private theorem hasRefStepPure_inv (arr : ℕ → ℕ) (dst : ℕ) :
    ∀ k : ℕ,
      let out := (hasRefStepPure arr dst)^[k] (0, 0)
      out.1 = k ∧ (out.2 = 0 ∨ out.2 = 1) ∧ (out.2 = 0 ↔ ∀ j < k, arr j ≠ 1 + dst)
  | 0 => ⟨rfl, Or.inl rfl, ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩⟩
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    obtain ⟨hk1, hk01, hkiff⟩ := hasRefStepPure_inv arr dst k
    dsimp only [hasRefStepPure]
    rw [hk1]
    refine ⟨rfl, ?_, ?_⟩
    · split_ifs <;> simp [hk01]
    · by_cases hk : arr k = 1 + dst
      · rw [ite_eq_left hk]
        exact ⟨fun h => by omega, fun hall => absurd hk (hall k (Nat.lt_succ_self k))⟩
      · rw [ite_eq_right hk, hkiff]
        exact ⟨fun h j hj => by
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
            · exact hk
            · exact h j hlt,
          fun h j hj => h j (Nat.lt_succ_of_lt hj)⟩

/-- Pure bounded scan returning `0` iff no `j < n'` satisfies `arr j = 1 + dst`. -/
@[expose] def hasRefPure (n' : ℕ) (arr : ℕ → ℕ) (dst : ℕ) : ℕ :=
  ((hasRefStepPure arr dst)^[n'] (0, 0)).2

private theorem hasRefPure_spec (n' : ℕ) (arr : ℕ → ℕ) (dst : ℕ) :
    hasRefPure n' arr dst = 0 ↔ ∀ j < n', arr j ≠ 1 + dst :=
  (hasRefStepPure_inv arr dst n').2.2

/-- Pure scan step locating an active coordinate `dst` with no incoming edge `1 + dst`. -/
@[expose] def findLeafDstStepPure (n' : ℕ) (arr : ℕ → ℕ)
    (st : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let (dst, found, bestDst, bestSrc) := st
  if found = 1 then (dst + 1, 1, bestDst, bestSrc)
  else if arr dst = 0 then (dst + 1, 0, bestDst, bestSrc)
  else if hasRefPure n' arr dst = 0 then (dst + 1, 1, dst, arr dst - 1)
  else (dst + 1, 0, bestDst, bestSrc)

private theorem findLeafDstStepPure_inv (n' : ℕ) (arr : ℕ → ℕ) :
    ∀ k : ℕ,
      let out := (findLeafDstStepPure n' arr)^[k] (0, 0, 0, 0)
      out.1 = k ∧
      ((out.2.1 = 0 ∧ ∀ j < k, arr j ≠ 0 → ∃ d < n', arr d = 1 + j) ∨
       (out.2.1 = 1 ∧ out.2.2.1 < k ∧ arr out.2.2.1 = 1 + out.2.2.2 ∧
         ∀ d < n', arr d ≠ 1 + out.2.2.1))
  | 0 => ⟨rfl, Or.inl ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    obtain ⟨hk1, hinv⟩ := findLeafDstStepPure_inv n' arr k
    dsimp only [findLeafDstStepPure]
    rw [hk1]
    rcases hinv with ⟨hf0, hprev⟩ | ⟨hf1, hbd, harr_bd, hno_bd⟩
    · rw [hf0, ite_eq_right (by omega : ¬(0 = 1))]
      by_cases hz : arr k = 0
      · rw [ite_eq_left hz]
        refine ⟨rfl, Or.inl ⟨rfl, fun j hj hnz => ?_⟩⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
        · exact absurd hz hnz
        · exact hprev j hlt hnz
      · rw [ite_eq_right hz]
        by_cases href : hasRefPure n' arr k = 0
        · rw [ite_eq_left href]
          have hpos : 1 ≤ arr k := Nat.pos_of_ne_zero hz
          dsimp only
          exact ⟨rfl, Or.inr ⟨rfl, Nat.lt_succ_self k, by omega,
            (hasRefPure_spec n' arr k).mp href⟩⟩
        · rw [ite_eq_right href]
          have hex : ∃ d < n', arr d = 1 + k := by_contra fun hall =>
            href ((hasRefPure_spec n' arr k).mpr (by
              push Not at hall
              exact hall))
          refine ⟨rfl, Or.inl ⟨rfl, fun j hj hnz => ?_⟩⟩
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
          · exact hex
          · exact hprev j hlt hnz
    · rw [hf1, ite_eq_left rfl]
      exact ⟨rfl, Or.inr ⟨rfl, Nat.lt_succ_of_lt hbd, harr_bd, hno_bd⟩⟩

private theorem findLeafDstPure_spec (n' : ℕ) (arr : ℕ → ℕ) :
    let out := ((findLeafDstStepPure n' arr)^[n'] (0, 0, 0, 0)).2
    (out.1 = 0 ∧ ∀ dst < n', arr dst ≠ 0 → ∃ d < n', arr d = 1 + dst) ∨
    (out.1 = 1 ∧ out.2.1 < n' ∧ arr out.2.1 = 1 + out.2.2 ∧ ∀ d < n', arr d ≠ 1 + out.2.1) :=
  (findLeafDstStepPure_inv n' arr n').2

/-- One Phase 1 leaf-peeling step emitting a direct move `encodeRelocOp n' 0 src dst`. -/
@[expose] def relocPhase1StepPure (n' : ℕ) (st : (ℕ → ℕ) × ℕ × (ℕ → ℕ)) :
    (ℕ → ℕ) × ℕ × (ℕ → ℕ) :=
  let (arr, numOps, code) := st
  let (_, found, dst, src) := (findLeafDstStepPure n' arr)^[n'] (0, 0, 0, 0)
  if found = 1 then
    (Function.update arr dst 0, numOps + 1,
      Function.update code numOps (encodeRelocOp n' 0 src dst))
  else
    st

/-- Pure scan step locating the first active slot `b` with `arr b ≠ 0`. -/
@[expose] def findFirstNzStepPure (arr : ℕ → ℕ) (st : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let (b, found, bestB) := st
  if found = 1 then (b + 1, 1, bestB)
  else if arr b = 0 then (b + 1, 0, bestB)
  else (b + 1, 1, b)

private theorem findFirstNzStepPure_inv (arr : ℕ → ℕ) :
    ∀ k : ℕ,
      let out := (findFirstNzStepPure arr)^[k] (0, 0, 0)
      out.1 = k ∧
      ((out.2.1 = 0 ∧ ∀ j < k, arr j = 0) ∨ (out.2.1 = 1 ∧ out.2.2 < k ∧ arr out.2.2 ≠ 0))
  | 0 => ⟨rfl, Or.inl ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    obtain ⟨hk1, hinv⟩ := findFirstNzStepPure_inv arr k
    dsimp only [findFirstNzStepPure]
    rw [hk1]
    rcases hinv with ⟨hf0, h0⟩ | ⟨hf1, hb_lt, hnz⟩
    · rw [hf0, ite_eq_right (by omega : ¬(0 = 1))]
      by_cases hzb : arr k = 0
      · rw [ite_eq_left hzb]
        refine ⟨rfl, Or.inl ⟨rfl, fun j hj => ?_⟩⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
        · exact hzb
        · exact h0 j hlt
      · rw [ite_eq_right hzb]
        exact ⟨rfl, Or.inr ⟨rfl, Nat.lt_succ_self k, hzb⟩⟩
    · rw [hf1, ite_eq_left rfl]
      exact ⟨rfl, Or.inr ⟨rfl, Nat.lt_succ_of_lt hb_lt, hnz⟩⟩

private theorem findFirstNzPure_spec (n' : ℕ) (arr : ℕ → ℕ) :
    let out := ((findFirstNzStepPure arr)^[n'] (0, 0, 0)).2
    (out.1 = 0 ∧ ∀ b < n', arr b = 0) ∨ (out.1 = 1 ∧ out.2 < n' ∧ arr out.2 ≠ 0) :=
  (findFirstNzStepPure_inv arr n').2

/-- One cycle-tracing step emitting moves along the cycle starting at `start`. -/
@[expose] def traceCycleStepPure (n' start : ℕ)
    (st : ((ℕ × ℕ) × (ℕ → ℕ)) × ℕ × (ℕ → ℕ)) : ((ℕ × ℕ) × (ℕ → ℕ)) × ℕ × (ℕ → ℕ) :=
  let (((done, cur), arr), curOps, code) := st
  if done = 1 then
    st
  else
    let sv := arr cur
    let arr' := Function.update arr cur 0
    let s := sv - 1
    if s = start then
      (((1, cur), arr'), curOps + 1, Function.update code curOps (encodeRelocOp n' 2 0 cur))
    else
      (((0, s), arr'), curOps + 1, Function.update code curOps (encodeRelocOp n' 0 s cur))

/-- One Phase 2 cycle-decomposition step emitting save-to-register and cycle moves. -/
@[expose] def relocPhase2StepPure (n' : ℕ) (st : (ℕ → ℕ) × ℕ × (ℕ → ℕ)) :
    (ℕ → ℕ) × ℕ × (ℕ → ℕ) :=
  let (arr, numOps, code) := st
  let (_, found, start) := (findFirstNzStepPure arr)^[n'] (0, 0, 0)
  if found = 1 then
    let code₁ := Function.update code numOps (encodeRelocOp n' 1 start 0)
    let ((_, arrOut), opsCodeOut) :=
      (traceCycleStepPure n' start)^[n'] (((0, start), arr), numOps + 1, code₁)
    (arrOut, opsCodeOut)
  else
    st

/-- Pure 2-phase compiler mapping a partial function `target : ℕ → ℕ` (encoding `none ↦ 0`,
`some src ↦ src + 1` on `dst < n'`) into `(numOps, code)` with `numOps ≤ 2 * n'` such that whenever
`∀ dst < n', target dst ≤ n'`, `evalRelocOps n' code numOps 0 (slots, initReg)` writes
`slots src` to every `dst` with `target dst = src + 1`. -/
@[expose] def emitRelocPure (n' : ℕ) (target : ℕ → ℕ) : ℕ × (ℕ → ℕ) :=
  let res := (relocPhase2StepPure n')^[n'] ((relocPhase1StepPure n')^[n'] (target, 0, fun _ => 0))
  res.2

private def activeRelocSet (n' : ℕ) (arr : ℕ → ℕ) : Finset ℕ :=
  (Finset.range n').filter fun b => arr b ≠ 0

private theorem activeRelocSet_card_pos {n' dst : ℕ} {arr : ℕ → ℕ}
    (hdst : dst < n') (hnz : arr dst ≠ 0) :
    1 ≤ (activeRelocSet n' arr).card :=
  card_pos.mpr ⟨dst, mem_filter.mpr ⟨mem_range.mpr hdst, hnz⟩⟩

private def RelocInv (α : Type*) (n' : ℕ) (target : ℕ → ℕ) (st : (ℕ → ℕ) × ℕ × (ℕ → ℕ)) :
    Prop :=
  let (arr, numOps, code) := st
  (∀ b < n', arr b ≠ 0 → arr b = target b) ∧ (∀ b < n', target b = 0 → arr b = 0) ∧
  (∀ t < numOps, code t < 4 * n' * n') ∧
  (∀ (slots₀ : ℕ → α) (reg₀ : α),
    let slots := (evalRelocOps n' code numOps 0 (slots₀, reg₀)).1
    (∀ b < n', target b ≠ 0 → arr b = 0 → slots b = slots₀ (target b - 1)) ∧
    (∀ b < n', (∃ d < n', arr d = 1 + b) → slots b = slots₀ b) ∧
    (∀ b < n', target b = 0 → slots b = slots₀ b))

private theorem relocInv_init (α : Type*) (n' : ℕ) (target : ℕ → ℕ) :
    RelocInv α n' target (target, 0, fun _ => 0) := by
  refine ⟨fun _ _ _ => rfl, fun _ _ h => h, fun _ h => absurd h (Nat.not_lt_zero _), ?_⟩
  intro slots₀ reg₀
  refine ⟨fun b _ hnz h0 => absurd h0 hnz, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

private theorem activeRelocSet_erase {n' dst : ℕ} {arr : ℕ → ℕ}
    (hdst : dst < n') (hnz : arr dst ≠ 0) :
    let arr' := Function.update arr dst 0
    activeRelocSet n' arr' = (activeRelocSet n' arr).erase dst ∧ dst ∈ activeRelocSet n' arr ∧
    (activeRelocSet n' arr').card + 1 = (activeRelocSet n' arr).card := by
  have hmem : dst ∈ activeRelocSet n' arr := mem_filter.mpr ⟨mem_range.mpr hdst, hnz⟩
  have hset : activeRelocSet n' (Function.update arr dst 0) =
      (activeRelocSet n' arr).erase dst := by
    ext x
    by_cases hx : x = dst
    · subst hx
      simp [activeRelocSet]
    · simp [activeRelocSet, hx]
  have hcard : (activeRelocSet n' (Function.update arr dst 0)).card =
      (activeRelocSet n' arr).card - 1 := by
    rw [hset, card_erase_of_mem hmem]
  have hpos : 1 ≤ (activeRelocSet n' arr).card := activeRelocSet_card_pos hdst hnz
  exact ⟨hset, hmem, by omega⟩

private theorem update_sub {n' dst : ℕ} {target arr : ℕ → ℕ}
    (hsub : ∀ b < n', arr b ≠ 0 → arr b = target b) {b : ℕ} (hb : b < n')
    (hnz : Function.update arr dst 0 b ≠ 0) : Function.update arr dst 0 b = target b := by
  have hbc : b ≠ dst := fun h => by simp [h] at hnz
  rw [Function.update_of_ne hbc] at hnz ⊢
  exact hsub b hb hnz

private theorem update_zero {n' dst : ℕ} {target arr : ℕ → ℕ}
    (hzero : ∀ b < n', target b = 0 → arr b = 0) {b : ℕ} (hb : b < n')
    (ht0 : target b = 0) : Function.update arr dst 0 b = 0 := by
  by_cases hbc : b = dst
  · exact hbc ▸ Function.update_self ..
  · rw [Function.update_of_ne hbc]
    exact hzero b hb ht0

private theorem update_code_lt {n' cap op src dst : ℕ} {code : ℕ → ℕ}
    (hbds : ∀ t < cap, code t < 4 * n' * n') (hop : op < 4) (hs : src < n') (hd : dst < n')
    {t : ℕ} (ht : t < cap + 1) :
    Function.update code cap (encodeRelocOp n' op src dst) t < 4 * n' * n' := by
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp ht) with rfl | ht_lt
  · rw [Function.update_self]
    exact encodeRelocOp_lt hop hs hd
  · rw [Function.update_of_ne (ne_of_lt ht_lt)]
    exact hbds t ht_lt

private theorem relocInv_eval_step0 {α : Type*} {n' numOps dst src : ℕ}
    {target arr code : ℕ → ℕ} (hsub : ∀ b < n', arr b ≠ 0 → arr b = target b)
    (hzero : ∀ b < n', target b = 0 → arr b = 0)
    (heval : ∀ (s₀ : ℕ → α) (r₀ : α),
      let slots := (evalRelocOps n' code numOps 0 (s₀, r₀)).1
      (∀ b < n', target b ≠ 0 → arr b = 0 → slots b = s₀ (target b - 1)) ∧
      (∀ b < n', (∃ d < n', arr d = 1 + b) → slots b = s₀ b) ∧
      (∀ b < n', target b = 0 → slots b = s₀ b))
    (hdst_lt : dst < n') (hsrc_lt : src < n') (harr_dst : arr dst = 1 + src)
    (hno_dst : ∀ d < n', arr d ≠ 1 + dst)
    (slots₀ : ℕ → α) (reg₀ : α) :
    let arr' := Function.update arr dst 0
    let code' := Function.update code numOps (encodeRelocOp n' 0 src dst)
    let slots := (evalRelocOps n' code' (numOps + 1) 0 (slots₀, reg₀)).1
    (∀ b < n', target b ≠ 0 → arr' b = 0 → slots b = slots₀ (target b - 1)) ∧
    (∀ b < n', (∃ d < n', arr' d = 1 + b) → slots b = slots₀ b) ∧
    (∀ b < n', target b = 0 → slots b = slots₀ b) := by
  intro arr' code'
  rw [evalRelocOps_snoc (by omega : 0 < 4) hsrc_lt code (slots₀, reg₀)]
  simp only [evalRelocStep, ↓reduceIte]
  obtain ⟨he1, he2, he3⟩ := heval slots₀ reg₀
  have hnz_dst : arr dst ≠ 0 := by omega
  have hsrc_eq : target dst - 1 = src := by
    have := hsub dst hdst_lt hnz_dst
    omega
  have hsl_src : (evalRelocOps n' code numOps 0 (slots₀, reg₀)).1 src = slots₀ src :=
    he2 src hsrc_lt ⟨dst, hdst_lt, harr_dst⟩
  refine ⟨fun b hb htnz ha0 => ?_, fun b hb ⟨d, hd_lt, hd_eq⟩ => ?_, fun b hb ht0 => ?_⟩
  · by_cases hbd : b = dst
    · subst hbd
      rw [Function.update_self, hsl_src, hsrc_eq]
    · rw [Function.update_of_ne hbd]
      dsimp only [arr'] at ha0
      rw [Function.update_of_ne hbd] at ha0
      exact he1 b hb htnz ha0
  · dsimp only [arr'] at hd_eq
    have hdd : d ≠ dst := fun h => by
      subst h
      rw [Function.update_self] at hd_eq
      omega
    rw [Function.update_of_ne hdd] at hd_eq
    have hbd : b ≠ dst := fun h => hno_dst d hd_lt (h ▸ hd_eq)
    rw [Function.update_of_ne hbd]
    exact he2 b hb ⟨d, hd_lt, hd_eq⟩
  · have hbd : b ≠ dst := fun h => by
      have := hzero dst hdst_lt (h ▸ ht0)
      omega
    rw [Function.update_of_ne hbd]
    exact he3 b hb ht0

private theorem relocPhase1StepPure_card (n' cap : ℕ) (st : (ℕ → ℕ) × ℕ × (ℕ → ℕ))
    (hpot : st.2.1 + 2 * (activeRelocSet n' st.1).card ≤ cap) :
    let st' := relocPhase1StepPure n' st
    st'.2.1 + 2 * (activeRelocSet n' st'.1).card ≤ cap ∧
    ((activeRelocSet n' st'.1).card + 1 ≤ (activeRelocSet n' st.1).card ∨
     (st' = st ∧ ∀ dst < n', st.1 dst ≠ 0 → ∃ d < n', st.1 d = 1 + dst)) := by
  rcases st with ⟨arr, numOps, code⟩
  unfold relocPhase1StepPure
  dsimp only at hpot ⊢
  rcases findLeafDstPure_spec n' arr with ⟨hf0, hall_ref⟩ | ⟨hf1, hdst_lt, harr_dst, _⟩
  · rw [hf0, ite_eq_right (by omega : ¬(0 = 1))]
    exact ⟨hpot, Or.inr ⟨rfl, hall_ref⟩⟩
  · rw [hf1, ite_eq_left rfl]
    set dst := ((findLeafDstStepPure n' arr)^[n'] (0, 0, 0, 0)).2.2.1
    have hnz_dst : arr dst ≠ 0 := by omega
    obtain ⟨_, _, hcard⟩ := activeRelocSet_erase hdst_lt hnz_dst
    dsimp only
    exact ⟨by omega, Or.inl (by omega)⟩

private theorem relocPhase1Loop_card (n' cap : ℕ) :
    ∀ (k : ℕ) (st : (ℕ → ℕ) × ℕ × (ℕ → ℕ)),
      st.2.1 + 2 * (activeRelocSet n' st.1).card ≤ cap →
      let stf := (relocPhase1StepPure n')^[k] st
      stf.2.1 + 2 * (activeRelocSet n' stf.1).card ≤ cap ∧
      ((activeRelocSet n' stf.1).card + k ≤ (activeRelocSet n' st.1).card ∨
        ∀ dst < n', stf.1 dst ≠ 0 → ∃ d < n', stf.1 d = 1 + dst)
  | 0, st, hpot => ⟨hpot, Or.inl (Nat.le_refl _)⟩
  | k + 1, st, hpot => by
    rw [Function.iterate_succ_apply]
    obtain ⟨hpot₁, hprog⟩ := relocPhase1StepPure_card n' cap st hpot
    obtain ⟨hpot₂, hprog₂⟩ := relocPhase1Loop_card n' cap k (relocPhase1StepPure n' st) hpot₁
    rcases hprog with hdec | ⟨heq, hall_ref⟩
    · refine ⟨hpot₂, ?_⟩
      rcases hprog₂ with hdec₂ | hall₂
      · exact Or.inl (by omega)
      · exact Or.inr hall₂
    · have hfix : ∀ m, (relocPhase1StepPure n')^[m] st = st := fun m => by
        induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply, heq, ihm]
      dsimp only
      rw [heq, hfix k]
      exact ⟨hpot, Or.inr hall_ref⟩

private theorem relocPhase1_card_all_ref {n' : ℕ} {target : ℕ → ℕ} :
    let st₁ := (relocPhase1StepPure n')^[n'] (target, 0, fun _ => 0)
    st₁.2.1 + 2 * (activeRelocSet n' st₁.1).card ≤ 2 * (activeRelocSet n' target).card ∧
    ∀ dst < n', st₁.1 dst ≠ 0 → ∃ d < n', st₁.1 d = 1 + dst := by
  obtain ⟨hpot1, hprog1⟩ :=
    relocPhase1Loop_card n' (2 * (activeRelocSet n' target).card) n' (target, 0, fun _ => 0)
      (by dsimp only; omega)
  refine ⟨hpot1, hprog1.elim (fun hle dst hdst hnz => ?_) id⟩
  have hcard₀ : (activeRelocSet n' target).card ≤ n' :=
    (card_filter_le _ _).trans (by rw [card_range])
  dsimp only at hle
  have hc0 : (activeRelocSet n'
      ((relocPhase1StepPure n')^[n'] (target, 0, fun _ => 0)).1).card = 0 := by omega
  exact absurd (mem_filter.mpr ⟨mem_range.mpr hdst, hnz⟩)
    ((card_eq_zero.mp hc0).symm ▸ notMem_empty dst)

private theorem relocPhase1StepPure_inv {α : Type*} {n' : ℕ} {target : ℕ → ℕ}
    (hdom : ∀ dst < n', target dst ≤ n') (cap : ℕ)
    (st : (ℕ → ℕ) × ℕ × (ℕ → ℕ)) (hinv : RelocInv α n' target st)
    (hpot : st.2.1 + 2 * (activeRelocSet n' st.1).card ≤ cap) :
    let st' := relocPhase1StepPure n' st
    RelocInv α n' target st' ∧ st'.2.1 + 2 * (activeRelocSet n' st'.1).card ≤ cap ∧
    ((activeRelocSet n' st'.1).card + 1 ≤ (activeRelocSet n' st.1).card ∨
     (st' = st ∧ ∀ dst < n', st.1 dst ≠ 0 → ∃ d < n', st.1 d = 1 + dst)) := by
  rcases st with ⟨arr, numOps, code⟩
  obtain ⟨hsub, hzero, hbds, heval⟩ := hinv
  unfold relocPhase1StepPure
  dsimp only at hpot ⊢
  rcases findLeafDstPure_spec n' arr with ⟨hf0, hall_ref⟩ | ⟨hf1, hdst_lt, harr_dst, hno_dst⟩
  · rw [hf0, ite_eq_right (by omega : ¬(0 = 1))]
    exact ⟨⟨hsub, hzero, hbds, heval⟩, hpot, Or.inr ⟨rfl, hall_ref⟩⟩
  · rw [hf1, ite_eq_left rfl]
    set dst := ((findLeafDstStepPure n' arr)^[n'] (0, 0, 0, 0)).2.2.1
    set src := ((findLeafDstStepPure n' arr)^[n'] (0, 0, 0, 0)).2.2.2
    have hnz_dst : arr dst ≠ 0 := by omega
    have hsrc_lt : src < n' := by
      have := hsub dst hdst_lt hnz_dst
      have := hdom dst hdst_lt
      omega
    obtain ⟨_, _, hcard⟩ := activeRelocSet_erase hdst_lt hnz_dst
    dsimp only
    refine ⟨⟨fun _ hb hnz => update_sub hsub hb hnz, fun _ hb ht0 => update_zero hzero hb ht0,
      fun _ ht => update_code_lt hbds (by omega) hsrc_lt hdst_lt ht,
      fun s₀ r₀ => relocInv_eval_step0 hsub hzero heval hdst_lt hsrc_lt harr_dst hno_dst s₀ r₀⟩,
      by omega, Or.inl (by omega)⟩

private theorem relocPhase1Loop_inv {α : Type*} {n' : ℕ} {target : ℕ → ℕ}
    (hdom : ∀ dst < n', target dst ≤ n') (cap : ℕ) :
    ∀ (k : ℕ) (st : (ℕ → ℕ) × ℕ × (ℕ → ℕ)),
      RelocInv α n' target st → st.2.1 + 2 * (activeRelocSet n' st.1).card ≤ cap →
      let stf := (relocPhase1StepPure n')^[k] st
      RelocInv α n' target stf ∧ stf.2.1 + 2 * (activeRelocSet n' stf.1).card ≤ cap ∧
      ((activeRelocSet n' stf.1).card + k ≤ (activeRelocSet n' st.1).card ∨
        ∀ dst < n', stf.1 dst ≠ 0 → ∃ d < n', stf.1 d = 1 + dst)
  | 0, st, hinv, hpot => ⟨hinv, hpot, Or.inl (Nat.le_refl _)⟩
  | k + 1, st, hinv, hpot => by
    rw [Function.iterate_succ_apply]
    obtain ⟨hinv₁, hpot₁, hprog⟩ := relocPhase1StepPure_inv hdom cap st hinv hpot
    obtain ⟨hinv₂, hpot₂, hprog₂⟩ :=
      relocPhase1Loop_inv hdom cap k (relocPhase1StepPure n' st) hinv₁ hpot₁
    rcases hprog with hdec | ⟨heq, hall_ref⟩
    · refine ⟨hinv₂, hpot₂, ?_⟩
      rcases hprog₂ with hdec₂ | hall₂
      · exact Or.inl (by omega)
      · exact Or.inr hall₂
    · have hfix : ∀ m, (relocPhase1StepPure n')^[m] st = st := fun m => by
        induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply, heq, ihm]
      dsimp only
      rw [heq, hfix k]
      exact ⟨hinv, hpot, Or.inr hall_ref⟩

private theorem active_closed_of_all_ref {n' : ℕ} {arr : ℕ → ℕ}
    (hall_ref : ∀ dst < n', arr dst ≠ 0 → ∃ d < n', arr d = 1 + dst) :
    (∀ d < n', arr d ≠ 0 → arr (arr d - 1) ≠ 0 ∧ arr d ≤ n') ∧
    (∀ d₁ < n', ∀ d₂ < n', arr d₁ ≠ 0 → arr d₁ = arr d₂ → d₁ = d₂) := by
  let A := activeRelocSet n' arr
  have hmemA : ∀ x, x ∈ A ↔ x < n' ∧ arr x ≠ 0 := fun x => by
    simp [A, activeRelocSet, mem_filter, mem_range]
  let f : ℕ → ℕ := fun d => arr d - 1
  have hA_sub_img : A ⊆ A.image f := fun b hb => by
    obtain ⟨hb_lt, hb_nz⟩ := (hmemA b).mp hb
    obtain ⟨d, hd_lt, hd_eq⟩ := hall_ref b hb_lt hb_nz
    exact mem_image.mpr ⟨d, (hmemA d).mpr ⟨hd_lt, by omega⟩, by
      dsimp only [f]
      omega⟩
  have himg_eq : A.image f = A := (eq_of_subset_of_card_le hA_sub_img card_image_le).symm
  have hinj_on : Set.InjOn f A := card_image_iff.mp (congrArg Finset.card himg_eq)
  refine ⟨fun d hd_lt hnz_d => ?_, fun d₁ hd1 d₂ hd2 hnz1 heq => ?_⟩
  · have hmem : f d ∈ A := himg_eq ▸ mem_image_of_mem f ((hmemA d).mpr ⟨hd_lt, hnz_d⟩)
    obtain ⟨hf_lt, hf_nz⟩ := (hmemA (f d)).mp hmem
    dsimp only [f] at hf_lt hf_nz
    exact ⟨hf_nz, by omega⟩
  · have hnz2 : arr d₂ ≠ 0 := heq ▸ hnz1
    exact hinj_on ((hmemA d₁).mpr ⟨hd1, hnz1⟩) ((hmemA d₂).mpr ⟨hd2, hnz2⟩) (by
      dsimp only [f]
      rw [heq])

private def CycleInv (α : Type*) (n' start cap : ℕ) (arr₀ target : ℕ → ℕ)
    (st : ((ℕ × ℕ) × (ℕ → ℕ)) × ℕ × (ℕ → ℕ)) : Prop :=
  let (((done, cur), arr), curOps, code) := st
  (done = 0 ∨ done = 1) ∧ cur < n' ∧ curOps ≤ cap ∧
  (∀ b < n', arr₀ b ≠ 0 → arr₀ b = target b) ∧ (∀ b < n', target b = 0 → arr₀ b = 0) ∧
  (∀ d < n', arr₀ d ≠ 0 → arr₀ d ≤ n') ∧
  (∀ d₁ < n', ∀ d₂ < n', arr₀ d₁ ≠ 0 → arr₀ d₁ = arr₀ d₂ → d₁ = d₂) ∧
  (∀ b < n', arr b ≠ 0 → arr b = arr₀ b) ∧ (∀ b < n', arr₀ b = 0 → arr b = 0) ∧
  (∀ t < curOps, code t < 4 * n' * n') ∧
  (done = 0 → arr cur ≠ 0 ∧ (cur ≠ start → arr start = 0) ∧
    (cur ≠ start → ∃ p < n', arr₀ p = 1 + cur ∧ arr p = 0) ∧
    (∀ b < n', arr b ≠ 0 → b ≠ cur → ∃ d < n', arr d = 1 + b) ∧
    (∀ d < n', arr d ≠ 0 → arr (arr d - 1) ≠ 0 ∨ arr d - 1 = start) ∧
    curOps + 2 * (activeRelocSet n' arr).card ≤ cap + 1) ∧
  (done = 1 → (∀ b < n', arr b ≠ 0 → ∃ d < n', arr d = 1 + b) ∧
    curOps + 2 * (activeRelocSet n' arr).card ≤ cap) ∧
  (∀ (slots₀ : ℕ → α) (reg₀ : α),
    let res := evalRelocOps n' code curOps 0 (slots₀, reg₀)
    (done = 0 → res.2 = slots₀ start) ∧
    (∀ b < n', target b ≠ 0 → arr b = 0 → res.1 b = slots₀ (target b - 1)) ∧
    (∀ b < n', arr b ≠ 0 → res.1 b = slots₀ b) ∧ (∀ b < n', target b = 0 → res.1 b = slots₀ b))

private theorem cycleInv_init {α : Type*} {n' start numOps cap : ℕ} {target arr₀ : ℕ → ℕ}
    {code : ℕ → ℕ}
    (hinv : RelocInv α n' target (arr₀, numOps, code))
    (hall_ref : ∀ dst < n', arr₀ dst ≠ 0 → ∃ d < n', arr₀ d = 1 + dst)
    (hpot : numOps + 2 * (activeRelocSet n' arr₀).card ≤ cap)
    (hstart_lt : start < n') (hstart_nz : arr₀ start ≠ 0) :
    let code₁ := Function.update code numOps (encodeRelocOp n' 1 start 0)
    CycleInv α n' start cap arr₀ target (((0, start), arr₀), numOps + 1, code₁) := by
  obtain ⟨hsub, hzero, hbds, heval⟩ := hinv
  obtain ⟨hclosed, hinj₀⟩ := active_closed_of_all_ref hall_ref
  have hcard_pos : 1 ≤ (activeRelocSet n' arr₀).card :=
    activeRelocSet_card_pos hstart_lt hstart_nz
  refine ⟨Or.inl rfl, hstart_lt, by omega, hsub, hzero, fun d hd hnz => (hclosed d hd hnz).2,
    hinj₀, fun _ _ _ => rfl, fun _ _ h => h,
    fun _ ht => update_code_lt hbds (by omega) hstart_lt (by omega) ht,
    fun _ => ?_, fun h => absurd h (by omega), ?_⟩
  · exact ⟨hstart_nz, fun h => absurd rfl h, fun h => absurd rfl h,
      fun b hb hnz _ => hall_ref b hb hnz,
      fun d hd hnz => Or.inl (hclosed d hd hnz).1, by omega⟩
  · intro slots₀ reg₀
    dsimp only
    rw [evalRelocOps_snoc (dst := 0) (by omega : 1 < 4) hstart_lt code (slots₀, reg₀)]
    simp only [evalRelocStep, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
    obtain ⟨he1, he2, he3⟩ := heval slots₀ reg₀
    have hsl_s : (evalRelocOps n' code numOps 0 (slots₀, reg₀)).1 start = slots₀ start :=
      he2 start hstart_lt (hall_ref start hstart_lt hstart_nz)
    refine ⟨fun _ => hsl_s, he1, fun b hb hnz => he2 b hb (hall_ref b hb hnz), he3⟩

private theorem cycleInv_step_done1_eval {α : Type*} {n' start cur curOps : ℕ}
    {target arr code : ℕ → ℕ} (hsub : ∀ b < n', arr b ≠ 0 → arr b = target b)
    (hzero : ∀ b < n', target b = 0 → arr b = 0)
    (hcur_lt : cur < n') (hcur_nz : arr cur ≠ 0) (hs_eq : arr cur - 1 = start)
    (heval : ∀ (s₀ : ℕ → α) (r₀ : α),
      let res := evalRelocOps n' code curOps 0 (s₀, r₀)
      res.2 = s₀ start ∧ (∀ b < n', target b ≠ 0 → arr b = 0 → res.1 b = s₀ (target b - 1)) ∧
      (∀ b < n', arr b ≠ 0 → res.1 b = s₀ b) ∧ (∀ b < n', target b = 0 → res.1 b = s₀ b))
    (s₀ : ℕ → α) (r₀ : α) :
    let arr' := Function.update arr cur 0
    let code' := Function.update code curOps (encodeRelocOp n' 2 0 cur)
    let res := evalRelocOps n' code' (curOps + 1) 0 (s₀, r₀)
    (∀ b < n', target b ≠ 0 → arr' b = 0 → res.1 b = s₀ (target b - 1)) ∧
    (∀ b < n', arr' b ≠ 0 → res.1 b = s₀ b) ∧ (∀ b < n', target b = 0 → res.1 b = s₀ b) := by
  have h0_lt : 0 < n' := Nat.zero_lt_of_lt hcur_lt
  dsimp only
  rw [evalRelocOps_snoc (src := 0) (dst := cur) (by omega : 2 < 4) h0_lt code (s₀, r₀)]
  simp only [evalRelocStep, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
  obtain ⟨hreg, he1, he2, he3⟩ := heval s₀ r₀
  have htc : target cur - 1 = start := by rw [← hsub cur hcur_lt hcur_nz, hs_eq]
  refine ⟨fun b hb htnz ha0 => ?_, fun b hb hnz => ?_, fun b hb ht0 => ?_⟩
  · by_cases hbc : b = cur
    · subst hbc
      rw [Function.update_self, hreg, htc]
    · rw [Function.update_of_ne hbc]
      exact he1 b hb htnz (by simpa [hbc] using ha0)
  · have hbc : b ≠ cur := fun h => by simp [h] at hnz
    rw [Function.update_of_ne hbc] at hnz ⊢
    exact he2 b hb hnz
  · have hbc : b ≠ cur := fun h => hcur_nz (hzero cur hcur_lt (h ▸ ht0))
    rw [Function.update_of_ne hbc]
    exact he3 b hb ht0

private theorem cycleInv_step_done1 {α : Type*} {n' start cap cur curOps : ℕ}
    {arr₀ target arr code : ℕ → ℕ}
    (hsub₀ : ∀ b < n', arr₀ b ≠ 0 → arr₀ b = target b)
    (hzero₀ : ∀ b < n', target b = 0 → arr₀ b = 0)
    (hdom₀ : ∀ d < n', arr₀ d ≠ 0 → arr₀ d ≤ n')
    (hinj₀ : ∀ d₁ < n', ∀ d₂ < n', arr₀ d₁ ≠ 0 → arr₀ d₁ = arr₀ d₂ → d₁ = d₂)
    (hsub : ∀ b < n', arr b ≠ 0 → arr b = arr₀ b) (hzero : ∀ b < n', arr₀ b = 0 → arr b = 0)
    (hbds : ∀ t < curOps, code t < 4 * n' * n')
    (hcur_lt : cur < n') (hcur_nz : arr cur ≠ 0) (hstart0 : cur ≠ start → arr start = 0)
    (href_ex : ∀ b < n', arr b ≠ 0 → b ≠ cur → ∃ d < n', arr d = 1 + b)
    (hpot : curOps + 2 * (activeRelocSet n' arr).card ≤ cap + 1)
    (heval : ∀ (slots₀ : ℕ → α) (reg₀ : α),
      let res := evalRelocOps n' code curOps 0 (slots₀, reg₀)
      res.2 = slots₀ start ∧
      (∀ b < n', target b ≠ 0 → arr b = 0 → res.1 b = slots₀ (target b - 1)) ∧
      (∀ b < n', arr b ≠ 0 → res.1 b = slots₀ b) ∧ (∀ b < n', target b = 0 → res.1 b = slots₀ b))
    (hs_eq : arr cur - 1 = start) :
    let arr' := Function.update arr cur 0
    let code' := Function.update code curOps (encodeRelocOp n' 2 0 cur)
    CycleInv α n' start cap arr₀ target (((1, cur), arr'), curOps + 1, code') := by
  obtain ⟨_, _, hcard⟩ := activeRelocSet_erase hcur_lt hcur_nz
  have h0_lt : 0 < n' := Nat.zero_lt_of_lt hcur_lt
  have hsub_t : ∀ b < n', arr b ≠ 0 → arr b = target b := fun b hb hnz =>
    (hsub b hb hnz).trans (hsub₀ b hb (hsub b hb hnz ▸ hnz))
  have hzero_t : ∀ b < n', target b = 0 → arr b = 0 := fun b hb ht0 => hzero b hb (hzero₀ b hb ht0)
  refine ⟨Or.inr rfl, hcur_lt, by omega, hsub₀, hzero₀, hdom₀, hinj₀,
    fun _ hb hnz => update_sub hsub hb hnz, fun _ hb ha0 => update_zero hzero hb ha0,
    fun _ ht => update_code_lt hbds (by omega) h0_lt hcur_lt ht,
    fun h => absurd h (by omega), fun _ => ⟨fun b hb hnz => ?_, by omega⟩, fun s₀ r₀ => ?_⟩
  · have hbc : b ≠ cur := fun h => by simp [h] at hnz
    rw [Function.update_of_ne hbc] at hnz
    obtain ⟨d, hd_lt, hd_eq⟩ := href_ex b hb hnz hbc
    have hdc : d ≠ cur := fun h => by
      subst h
      have hbs : b = start := by omega
      subst hbs
      exact absurd (hstart0 (Ne.symm hbc)) hnz
    exact ⟨d, hd_lt, by rwa [Function.update_of_ne hdc]⟩
  · exact ⟨fun h => absurd h (by omega),
      cycleInv_step_done1_eval hsub_t hzero_t hcur_lt hcur_nz hs_eq heval s₀ r₀⟩

private theorem update_closed {n' start cur : ℕ} {arr₀ arr : ℕ → ℕ}
    (hinj₀ : ∀ d₁ < n', ∀ d₂ < n', arr₀ d₁ ≠ 0 → arr₀ d₁ = arr₀ d₂ → d₁ = d₂)
    (hsub : ∀ b < n', arr b ≠ 0 → arr b = arr₀ b)
    (hprev_cur : cur ≠ start → ∃ p < n', arr₀ p = 1 + cur ∧ arr p = 0)
    (hclosed : ∀ d < n', arr d ≠ 0 → arr (arr d - 1) ≠ 0 ∨ arr d - 1 = start)
    {d : ℕ} (hd_lt : d < n') (hnz : Function.update arr cur 0 d ≠ 0) :
    Function.update arr cur 0 (Function.update arr cur 0 d - 1) ≠ 0 ∨
      Function.update arr cur 0 d - 1 = start := by
  have hdc : d ≠ cur := fun h => by simp [h] at hnz
  rw [Function.update_of_ne hdc] at hnz ⊢
  rcases hclosed d hd_lt hnz with hnz_t | hst_t
  · by_cases heq_cur : arr d - 1 = cur
    · by_cases hcs : cur = start
      · exact Or.inr (heq_cur.trans hcs)
      · obtain ⟨p, hp_lt, htp, hap⟩ := hprev_cur hcs
        have hdp : d = p := hinj₀ d hd_lt p hp_lt (hsub d hd_lt hnz ▸ hnz) (by
          rw [← hsub d hd_lt hnz, htp]
          omega)
        exact absurd (hdp ▸ hap) hnz
    · rw [Function.update_of_ne heq_cur]
      exact Or.inl hnz_t
  · exact Or.inr hst_t

private theorem cycleInv_step_done0_eval {α : Type*} {n' start cur curOps s : ℕ}
    {target arr code : ℕ → ℕ} (hsub : ∀ b < n', arr b ≠ 0 → arr b = target b)
    (hzero : ∀ b < n', target b = 0 → arr b = 0)
    (hcur_lt : cur < n') (hcur_nz : arr cur ≠ 0) (hs_def : s = arr cur - 1)
    (hs_lt : s < n') (hs_nz : Function.update arr cur 0 s ≠ 0) (hs_ne_cur : s ≠ cur)
    (heval : ∀ (s₀ : ℕ → α) (r₀ : α),
      let res := evalRelocOps n' code curOps 0 (s₀, r₀)
      res.2 = s₀ start ∧ (∀ b < n', target b ≠ 0 → arr b = 0 → res.1 b = s₀ (target b - 1)) ∧
      (∀ b < n', arr b ≠ 0 → res.1 b = s₀ b) ∧ (∀ b < n', target b = 0 → res.1 b = s₀ b))
    (s₀ : ℕ → α) (r₀ : α) :
    let arr' := Function.update arr cur 0
    let code' := Function.update code curOps (encodeRelocOp n' 0 s cur)
    let res := evalRelocOps n' code' (curOps + 1) 0 (s₀, r₀)
    res.2 = s₀ start ∧ (∀ b < n', target b ≠ 0 → arr' b = 0 → res.1 b = s₀ (target b - 1)) ∧
    (∀ b < n', arr' b ≠ 0 → res.1 b = s₀ b) ∧ (∀ b < n', target b = 0 → res.1 b = s₀ b) := by
  dsimp only
  rw [evalRelocOps_snoc (src := s) (dst := cur) (by omega : 0 < 4) hs_lt code (s₀, r₀)]
  simp only [evalRelocStep, ↓reduceIte]
  obtain ⟨hreg, he1, he2, he3⟩ := heval s₀ r₀
  have htc : target cur - 1 = s := by rw [← hsub cur hcur_lt hcur_nz, hs_def]
  refine ⟨hreg, fun b hb htnz ha0 => ?_, fun b hb hnz => ?_, fun b hb ht0 => ?_⟩
  · by_cases hbc : b = cur
    · subst hbc
      have hs_nz' : arr s ≠ 0 := by rwa [Function.update_of_ne hs_ne_cur] at hs_nz
      rw [Function.update_self, he2 s hs_lt hs_nz', htc]
    · rw [Function.update_of_ne hbc]
      exact he1 b hb htnz (by simpa [hbc] using ha0)
  · have hbc : b ≠ cur := fun h => by simp [h] at hnz
    rw [Function.update_of_ne hbc] at hnz ⊢
    exact he2 b hb hnz
  · have hbc : b ≠ cur := fun h => hcur_nz (hzero cur hcur_lt (h ▸ ht0))
    rw [Function.update_of_ne hbc]
    exact he3 b hb ht0

private theorem cycleInv_step_done0 {α : Type*} {n' start cap cur curOps : ℕ}
    {arr₀ target arr code : ℕ → ℕ}
    (hsub₀ : ∀ b < n', arr₀ b ≠ 0 → arr₀ b = target b)
    (hzero₀ : ∀ b < n', target b = 0 → arr₀ b = 0)
    (hdom₀ : ∀ d < n', arr₀ d ≠ 0 → arr₀ d ≤ n')
    (hinj₀ : ∀ d₁ < n', ∀ d₂ < n', arr₀ d₁ ≠ 0 → arr₀ d₁ = arr₀ d₂ → d₁ = d₂)
    (hsub : ∀ b < n', arr b ≠ 0 → arr b = arr₀ b) (hzero : ∀ b < n', arr₀ b = 0 → arr b = 0)
    (hbds : ∀ t < curOps, code t < 4 * n' * n')
    (hcur_lt : cur < n') (hcur_nz : arr cur ≠ 0) (hstart0 : cur ≠ start → arr start = 0)
    (hprev_cur : cur ≠ start → ∃ p < n', arr₀ p = 1 + cur ∧ arr p = 0)
    (href_ex : ∀ b < n', arr b ≠ 0 → b ≠ cur → ∃ d < n', arr d = 1 + b)
    (hclosed : ∀ d < n', arr d ≠ 0 → arr (arr d - 1) ≠ 0 ∨ arr d - 1 = start)
    (hpot : curOps + 2 * (activeRelocSet n' arr).card ≤ cap + 1)
    (heval : ∀ (slots₀ : ℕ → α) (reg₀ : α),
      let res := evalRelocOps n' code curOps 0 (slots₀, reg₀)
      res.2 = slots₀ start ∧
      (∀ b < n', target b ≠ 0 → arr b = 0 → res.1 b = slots₀ (target b - 1)) ∧
      (∀ b < n', arr b ≠ 0 → res.1 b = slots₀ b) ∧ (∀ b < n', target b = 0 → res.1 b = slots₀ b))
    (hs_ne : arr cur - 1 ≠ start) :
    let s := arr cur - 1
    let arr' := Function.update arr cur 0
    let code' := Function.update code curOps (encodeRelocOp n' 0 s cur)
    CycleInv α n' start cap arr₀ target (((0, s), arr'), curOps + 1, code') := by
  set s := arr cur - 1
  have hs_lt : s < n' := Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero hcur_nz) Nat.one_pos)
    ((hsub cur hcur_lt hcur_nz).symm ▸ hdom₀ cur hcur_lt (hsub cur hcur_lt hcur_nz ▸ hcur_nz))
  have hs_ne_cur : s ≠ cur := fun h => by
    obtain ⟨p, hp_lt, htp, hap⟩ := hprev_cur fun hc => hs_ne (hc ▸ h)
    have hdp : cur = p := hinj₀ cur hcur_lt p hp_lt (hsub cur hcur_lt hcur_nz ▸ hcur_nz) (by
      rw [← hsub cur hcur_lt hcur_nz, htp]
      omega)
    exact absurd (hdp ▸ hap) hcur_nz
  have hs_nz : Function.update arr cur 0 s ≠ 0 := by
    rw [Function.update_of_ne hs_ne_cur]
    exact (hclosed cur hcur_lt hcur_nz).resolve_right hs_ne
  obtain ⟨_, _, hcard⟩ := activeRelocSet_erase hcur_lt hcur_nz
  have hsub_t : ∀ b < n', arr b ≠ 0 → arr b = target b := fun b hb hnz =>
    (hsub b hb hnz).trans (hsub₀ b hb (hsub b hb hnz ▸ hnz))
  have hzero_t : ∀ b < n', target b = 0 → arr b = 0 := fun b hb ht0 => hzero b hb (hzero₀ b hb ht0)
  refine ⟨Or.inl rfl, hs_lt, by omega, hsub₀, hzero₀, hdom₀, hinj₀,
    fun _ hb hnz => update_sub hsub hb hnz, fun _ hb ha0 => update_zero hzero hb ha0,
    fun _ ht => update_code_lt hbds (by omega) hs_lt hcur_lt ht,
    fun _ => ⟨hs_nz, fun _ => ?_, fun _ => ⟨cur, hcur_lt, ?_, Function.update_self ..⟩,
      fun b hb hnz hne_s => ?_,
      fun d hd_lt hnz => update_closed hinj₀ hsub hprev_cur hclosed hd_lt hnz, by omega⟩,
    fun h => absurd h (by omega), fun s₀ r₀ =>
      let he := cycleInv_step_done0_eval hsub_t hzero_t hcur_lt hcur_nz rfl hs_lt hs_nz hs_ne_cur
        heval s₀ r₀
      ⟨fun _ => he.1, he.2.1, he.2.2.1, he.2.2.2⟩⟩
  · by_cases hcs : cur = start
    · exact hcs ▸ Function.update_self ..
    · rw [Function.update_of_ne (Ne.symm hcs)]
      exact hstart0 hcs
  · rw [← hsub cur hcur_lt hcur_nz]
    omega
  · have hbc : b ≠ cur := fun h => by simp [h] at hnz
    rw [Function.update_of_ne hbc] at hnz
    obtain ⟨d, hd_lt, hd_eq⟩ := href_ex b hb hnz hbc
    have hdc : d ≠ cur := fun h => hne_s (by
      dsimp only [s]
      rw [← h, hd_eq, Nat.add_sub_cancel_left])
    exact ⟨d, hd_lt, by rwa [Function.update_of_ne hdc]⟩

private theorem traceCycleStepPure_inv {α : Type*} {n' start cap : ℕ} {arr₀ target : ℕ → ℕ}
    (st : ((ℕ × ℕ) × (ℕ → ℕ)) × ℕ × (ℕ → ℕ))
    (hinv : CycleInv α n' start cap arr₀ target st) :
    let st' := traceCycleStepPure n' start st
    CycleInv α n' start cap arr₀ target st' ∧
    (st'.1.1.1 = 1 ∨ (activeRelocSet n' st'.1.2).card + 1 ≤ (activeRelocSet n' st.1.2).card) := by
  rcases st with ⟨⟨⟨done, cur⟩, arr⟩, curOps, code⟩
  obtain ⟨hd_cases, hcur_c, hops_c, hsub₀, hzero₀, hdom₀, hinj₀, hsub, hzero, hbds,
    hd0, hd1, heval⟩ := hinv
  unfold traceCycleStepPure
  dsimp only
  rcases hd_cases with rfl | rfl
  · rw [ite_eq_right (by omega : ¬(0 = 1))]
    obtain ⟨hcur_nz, hstart0, hprev_cur, href_ex, hclosed, hpot⟩ := hd0 rfl
    have hev0 : ∀ (s₀ : ℕ → α) (r₀ : α), (evalRelocOps n' code curOps 0 (s₀, r₀)).2 = s₀ start ∧
        (∀ b < n', target b ≠ 0 → arr b = 0 →
          (evalRelocOps n' code curOps 0 (s₀, r₀)).1 b = s₀ (target b - 1)) ∧
        (∀ b < n', arr b ≠ 0 → (evalRelocOps n' code curOps 0 (s₀, r₀)).1 b = s₀ b) ∧
        (∀ b < n', target b = 0 → (evalRelocOps n' code curOps 0 (s₀, r₀)).1 b = s₀ b) :=
      fun s₀ r₀ => ⟨(heval s₀ r₀).1 rfl, (heval s₀ r₀).2.1, (heval s₀ r₀).2.2.1,
        (heval s₀ r₀).2.2.2⟩
    by_cases hs : arr cur - 1 = start
    · rw [ite_eq_left hs]
      exact ⟨cycleInv_step_done1 hsub₀ hzero₀ hdom₀ hinj₀ hsub hzero hbds hcur_c hcur_nz
        hstart0 href_ex hpot hev0 hs, Or.inl rfl⟩
    · rw [ite_eq_right hs]
      obtain ⟨_, _, hcard⟩ := activeRelocSet_erase hcur_c hcur_nz
      exact ⟨cycleInv_step_done0 hsub₀ hzero₀ hdom₀ hinj₀ hsub hzero hbds hcur_c hcur_nz
        hstart0 hprev_cur href_ex hclosed hpot hev0 hs, Or.inr hcard.le⟩
  · rw [ite_eq_left rfl]
    exact ⟨⟨Or.inr rfl, hcur_c, hops_c, hsub₀, hzero₀, hdom₀, hinj₀, hsub, hzero, hbds,
      hd0, hd1, heval⟩, Or.inl rfl⟩

private theorem traceCycleLoop_inv {α : Type*} {n' start cap : ℕ} {arr₀ target : ℕ → ℕ} :
    ∀ (k : ℕ) (st : ((ℕ × ℕ) × (ℕ → ℕ)) × ℕ × (ℕ → ℕ)),
      CycleInv α n' start cap arr₀ target st →
      (activeRelocSet n' st.1.2).card ≤ k →
      let stf := (traceCycleStepPure n' start)^[k] st
      CycleInv α n' start cap arr₀ target stf ∧ stf.1.1.1 = 1
  | 0, st, hinv, hcard => by
    rcases st with ⟨⟨⟨done, cur⟩, arr⟩, curOps, code⟩
    have ⟨hd_cases, hcur_c, _, _, _, _, _, _, _, _, hd0, _, _⟩ := hinv
    rcases hd_cases with rfl | rfl
    · obtain ⟨hcur_nz, _⟩ := hd0 rfl
      have hpos : 1 ≤ (activeRelocSet n' arr).card := activeRelocSet_card_pos hcur_c hcur_nz
      dsimp only at hcard
      omega
    · exact ⟨hinv, rfl⟩
  | k + 1, st, hinv, hcard => by
    rw [Function.iterate_succ_apply]
    obtain ⟨hinv₁, hprog⟩ := traceCycleStepPure_inv st hinv
    rcases hprog with hdone1 | hdec
    · suffices ∀ m s, CycleInv α n' start cap arr₀ target s → s.1.1.1 = 1 →
          CycleInv α n' start cap arr₀ target ((traceCycleStepPure n' start)^[m] s) ∧
          ((traceCycleStepPure n' start)^[m] s).1.1.1 = 1 from
        this k (traceCycleStepPure n' start st) hinv₁ hdone1
      intro m
      induction m with
      | zero => exact fun _ hs hd => ⟨hs, hd⟩
      | succ m ihm =>
        intro s hs hd
        rw [Function.iterate_succ_apply]
        have hstep : traceCycleStepPure n' start s = s := by
          rcases s with ⟨⟨⟨d, c⟩, a⟩, o, cd⟩
          dsimp only at hd
          subst hd
          rfl
        rw [hstep]
        exact ihm s hs hd
    · exact traceCycleLoop_inv k (traceCycleStepPure n' start st) hinv₁ (by omega)

private theorem traceCycleStep_sub {n' start : ℕ}
    (st : ((ℕ × ℕ) × (ℕ → ℕ)) × ℕ × (ℕ → ℕ)) (b : ℕ) :
    (traceCycleStepPure n' start st).1.2 b ≠ 0 → st.1.2 b ≠ 0 := by
  rcases st with ⟨⟨⟨done, cur⟩, arr⟩, curOps, code⟩
  unfold traceCycleStepPure
  dsimp only
  split_ifs with hd hs
  · exact id
  · intro h
    by_cases hbc : b = cur
    · subst hbc
      exact absurd h (by
        dsimp only
        rw [Function.update_self]
        decide)
    · simpa [hbc] using h
  · intro h
    by_cases hbc : b = cur
    · subst hbc
      exact absurd h (by
        dsimp only
        rw [Function.update_self]
        decide)
    · simpa [hbc] using h

private theorem traceCycleLoop_shrinks {n' start : ℕ} (k : ℕ) (hk : 1 ≤ k)
    (st : ((ℕ × ℕ) × (ℕ → ℕ)) × ℕ × (ℕ → ℕ)) (hdone0 : st.1.1.1 = 0) (hst_eq : st.1.1.2 = start)
    (hst_lt : start < n') (hst_nz : st.1.2 start ≠ 0) :
    (activeRelocSet n' ((traceCycleStepPure n' start)^[k] st).1.2).card + 1 ≤
      (activeRelocSet n' st.1.2).card := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Function.iterate_succ_apply]
  rcases st with ⟨⟨⟨done, cur⟩, arr⟩, curOps, code⟩
  dsimp only at hdone0 hst_eq hst_nz ⊢
  rw [hdone0, hst_eq]
  have hsub1 : activeRelocSet n' (traceCycleStepPure n' start
      (((0, start), arr), curOps, code)).1.2 = (activeRelocSet n' arr).erase start := by
    unfold traceCycleStepPure
    dsimp only
    rw [ite_eq_right (by omega : ¬(0 = 1))]
    split_ifs <;> exact (activeRelocSet_erase hst_lt hst_nz).1
  have hsubm : ∀ (j : ℕ) (s : ((ℕ × ℕ) × (ℕ → ℕ)) × ℕ × (ℕ → ℕ)),
      activeRelocSet n' ((traceCycleStepPure n' start)^[j] s).1.2 ⊆ activeRelocSet n' s.1.2 := by
    intro j
    induction j with
    | zero => exact fun _ => Subset.rfl
    | succ j ih =>
      intro s
      rw [Function.iterate_succ_apply']
      intro x hx
      exact ih s (mem_filter.mpr ⟨(mem_filter.mp hx).1,
        traceCycleStep_sub _ x (mem_filter.mp hx).2⟩)
  have hle := card_le_card (hsubm m (traceCycleStepPure n' start (((0, start), arr), curOps, code)))
  have hmem : start ∈ activeRelocSet n' arr := mem_filter.mpr ⟨mem_range.mpr hst_lt, hst_nz⟩
  rw [hsub1, card_erase_of_mem hmem] at hle
  have hpos : 1 ≤ (activeRelocSet n' arr).card := activeRelocSet_card_pos hst_lt hst_nz
  omega

private theorem relocPhase2StepPure_inv {α : Type*} {n' cap : ℕ} {target : ℕ → ℕ}
    (st : (ℕ → ℕ) × ℕ × (ℕ → ℕ)) (hinv : RelocInv α n' target st)
    (hall_ref : ∀ dst < n', st.1 dst ≠ 0 → ∃ d < n', st.1 d = 1 + dst)
    (hpot : st.2.1 + 2 * (activeRelocSet n' st.1).card ≤ cap) :
    let st' := relocPhase2StepPure n' st
    RelocInv α n' target st' ∧ (∀ dst < n', st'.1 dst ≠ 0 → ∃ d < n', st'.1 d = 1 + dst) ∧
    st'.2.1 + 2 * (activeRelocSet n' st'.1).card ≤ cap ∧
    ((activeRelocSet n' st'.1).card + 1 ≤ (activeRelocSet n' st.1).card ∨
     (st' = st ∧ ∀ b < n', st.1 b = 0)) := by
  rcases st with ⟨arr, numOps, code⟩
  unfold relocPhase2StepPure
  dsimp only at hall_ref hpot ⊢
  rcases findFirstNzPure_spec n' arr with ⟨hf0, hall0⟩ | ⟨hf1, hst_lt, hst_nz⟩
  · rw [hf0, ite_eq_right (by omega : ¬(0 = 1))]
    exact ⟨hinv, hall_ref, hpot, Or.inr ⟨rfl, hall0⟩⟩
  · rw [hf1, ite_eq_left rfl]
    set start := ((findFirstNzStepPure arr)^[n'] (0, 0, 0)).2.2
    have hcard_le : (activeRelocSet n' arr).card ≤ n' :=
      (card_filter_le _ _).trans (by rw [card_range])
    have hc0 := cycleInv_init hinv hall_ref hpot hst_lt hst_nz
    obtain ⟨hcf, hd1⟩ := traceCycleLoop_inv n' _ hc0 hcard_le
    obtain ⟨_, _, _, hsub₀, hzero₀, _, _, hsub, hzero, hbds, _, hd1_post, heval⟩ := hcf
    obtain ⟨hall_ref', hpot'⟩ := hd1_post hd1
    have hshrink := traceCycleLoop_shrinks n' (by omega)
      (((0, start), arr), numOps + 1, Function.update code numOps (encodeRelocOp n' 1 start 0))
      rfl rfl hst_lt hst_nz
    set out := (traceCycleStepPure n' start)^[n']
      (((0, start), arr), numOps + 1, Function.update code numOps (encodeRelocOp n' 1 start 0))
    have hsub_t : ∀ b < n', out.1.2 b ≠ 0 → out.1.2 b = target b := fun b hb hnz =>
      (hsub b hb hnz).trans (hsub₀ b hb (hsub b hb hnz ▸ hnz))
    have hzero_t : ∀ b < n', target b = 0 → out.1.2 b = 0 := fun b hb ht0 =>
      hzero b hb (hzero₀ b hb ht0)
    refine ⟨⟨hsub_t, hzero_t, hbds, fun s₀ r₀ => ?_⟩, hall_ref', hpot', Or.inl hshrink⟩
    obtain ⟨_, he1, he2, he3⟩ := heval s₀ r₀
    obtain ⟨hcl, _⟩ := active_closed_of_all_ref hall_ref'
    refine ⟨he1, fun b hb ⟨d, hd_lt, hd_eq⟩ => ?_, he3⟩
    have hd_nz : out.1.2 d ≠ 0 := by
      change out.1.2 d = 1 + b at hd_eq
      omega
    have hne := (hcl d hd_lt hd_nz).1
    change out.1.2 d = 1 + b at hd_eq
    rw [hd_eq, Nat.add_sub_cancel_left] at hne
    exact he2 b hb hne

private theorem relocPhase2Loop_inv {α : Type*} (n' cap : ℕ) {target : ℕ → ℕ} :
    ∀ (k : ℕ) (st : (ℕ → ℕ) × ℕ × (ℕ → ℕ)), RelocInv α n' target st →
      (∀ dst < n', st.1 dst ≠ 0 → ∃ d < n', st.1 d = 1 + dst) →
      st.2.1 + 2 * (activeRelocSet n' st.1).card ≤ cap → (activeRelocSet n' st.1).card ≤ k →
      let stf := (relocPhase2StepPure n')^[k] st
      RelocInv α n' target stf ∧ stf.2.1 ≤ cap ∧ ∀ dst < n', stf.1 dst = 0
  | 0, st, hinv, _, hpot, hcard => by
    dsimp only
    simp only [Function.iterate_zero, id_eq] at hpot hcard ⊢
    refine ⟨hinv, by omega, fun dst hdst => ?_⟩
    by_contra hnz
    have hpos : 1 ≤ (activeRelocSet n' st.1).card := activeRelocSet_card_pos hdst hnz
    omega
  | k + 1, st, hinv, hall_ref, hpot, hcard => by
    rw [Function.iterate_succ_apply]
    obtain ⟨hinv₁, hall₁, hpot₁, hprog⟩ := relocPhase2StepPure_inv st hinv hall_ref hpot
    rcases hprog with hdec | ⟨heq, hall0⟩
    · exact relocPhase2Loop_inv n' cap k _ hinv₁ hall₁ hpot₁ (by omega)
    · rw [heq]
      suffices ∀ m, RelocInv α n' target ((relocPhase2StepPure n')^[m] st) ∧
          ((relocPhase2StepPure n')^[m] st).2.1 ≤ cap ∧
          ∀ dst < n', ((relocPhase2StepPure n')^[m] st).1 dst = 0 from
        let h := this k
        ⟨h.1, h.2.1, h.2.2⟩
      intro m
      induction m with
      | zero =>
        rw [Function.iterate_zero_apply]
        exact ⟨hinv, by omega, hall0⟩
      | succ m ihm =>
        rw [Function.iterate_succ_apply']
        rcases ihm with ⟨hs, hp, hz⟩
        have hfix : relocPhase2StepPure n' ((relocPhase2StepPure n')^[m] st) =
            (relocPhase2StepPure n')^[m] st := by
          rcases findFirstNzPure_spec n' ((relocPhase2StepPure n')^[m] st).1 with
            ⟨hf0, _⟩ | ⟨_, hb, hnz⟩
          · rcases hst : (relocPhase2StepPure n')^[m] st with ⟨arr, numOps, code⟩
            rw [hst] at hf0
            unfold relocPhase2StepPure
            dsimp only at hf0 ⊢
            rw [hf0, ite_eq_right (by omega : ¬(0 = 1))]
          · exact absurd (hz _ hb) hnz
        rw [hfix]
        exact ⟨hs, hp, hz⟩

private theorem relocPhase1_all_ref (α : Type*) {n' : ℕ} {target : ℕ → ℕ}
    (hdom : ∀ dst < n', target dst ≤ n') (cap : ℕ)
    (hpot₀ : 0 + 2 * (activeRelocSet n' target).card ≤ cap) :
    let st₁ := (relocPhase1StepPure n')^[n'] (target, 0, fun _ => 0)
    RelocInv α n' target st₁ ∧ st₁.2.1 + 2 * (activeRelocSet n' st₁.1).card ≤ cap ∧
    ∀ dst < n', st₁.1 dst ≠ 0 → ∃ d < n', st₁.1 d = 1 + dst := by
  obtain ⟨hinv1, hpot1, hprog1⟩ :=
    relocPhase1Loop_inv hdom cap n' (target, 0, fun _ => 0) (relocInv_init α n' target) hpot₀
  refine ⟨hinv1, hpot1, hprog1.elim (fun hle dst hdst hnz => ?_) id⟩
  have hcard₀ : (activeRelocSet n' target).card ≤ n' :=
    (card_filter_le _ _).trans (by rw [card_range])
  dsimp only at hle
  have hc0 : (activeRelocSet n'
      ((relocPhase1StepPure n')^[n'] (target, 0, fun _ => 0)).1).card = 0 := by omega
  exact absurd (mem_filter.mpr ⟨mem_range.mpr hdst, hnz⟩)
    ((card_eq_zero.mp hc0).symm ▸ notMem_empty dst)

private theorem traceCycleStepPure_drop_code (n' start : ℕ)
    (st : (ℕ × ℕ) × (ℕ → ℕ)) (curOps : ℕ) (c₁ c₂ : ℕ → ℕ) :
    let r₁ := traceCycleStepPure n' start (st, curOps, c₁)
    let r₂ := traceCycleStepPure n' start (st, curOps, c₂)
    r₁.1 = r₂.1 ∧ r₁.2.1 = r₂.2.1 := by
  rcases st with ⟨⟨done, cur⟩, arr⟩
  unfold traceCycleStepPure
  dsimp only
  split_ifs <;> exact ⟨rfl, rfl⟩

private theorem traceCycleLoop_drop_code (n' start : ℕ) :
    ∀ (k : ℕ) (st : (ℕ × ℕ) × (ℕ → ℕ)) (curOps : ℕ) (c₁ c₂ : ℕ → ℕ),
      let r₁ := (traceCycleStepPure n' start)^[k] (st, curOps, c₁)
      let r₂ := (traceCycleStepPure n' start)^[k] (st, curOps, c₂)
      r₁.1 = r₂.1 ∧ r₁.2.1 = r₂.2.1
  | 0, _, _, _, _ => ⟨rfl, rfl⟩
  | k + 1, st, curOps, c₁, c₂ => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hs := traceCycleStepPure_drop_code n' start st curOps c₁ c₂
    rcases h₁ : traceCycleStepPure n' start (st, curOps, c₁) with ⟨a₁, b₁, d₁⟩
    rcases h₂ : traceCycleStepPure n' start (st, curOps, c₂) with ⟨a₂, b₂, d₂⟩
    rw [h₁, h₂] at hs
    obtain ⟨rfl, rfl⟩ := hs
    exact traceCycleLoop_drop_code n' start k a₁ b₁ d₁ d₂

private theorem relocPhase2StepPure_drop_code (n' : ℕ)
    (arr : ℕ → ℕ) (numOps : ℕ) (c₁ c₂ : ℕ → ℕ) :
    let r₁ := relocPhase2StepPure n' (arr, numOps, c₁)
    let r₂ := relocPhase2StepPure n' (arr, numOps, c₂)
    r₁.1 = r₂.1 ∧ r₁.2.1 = r₂.2.1 := by
  unfold relocPhase2StepPure
  dsimp only
  split_ifs
  · set res := ((findFirstNzStepPure arr)^[n'] (0, 0, 0)).2
    have htc := traceCycleLoop_drop_code n' res.2 n' ((0, res.2), arr) (numOps + 1)
      (Function.update c₁ numOps (1 + 4 * (res.2 + n' * 0)))
      (Function.update c₂ numOps (1 + 4 * (res.2 + n' * 0)))
    exact ⟨congrArg Prod.snd htc.1, htc.2⟩
  · exact ⟨rfl, rfl⟩

private theorem relocPhase2Loop_drop_code (n' : ℕ) :
    ∀ (k : ℕ) (arr : ℕ → ℕ) (numOps : ℕ) (c₁ c₂ : ℕ → ℕ),
      let r₁ := (relocPhase2StepPure n')^[k] (arr, numOps, c₁)
      let r₂ := (relocPhase2StepPure n')^[k] (arr, numOps, c₂)
      r₁.1 = r₂.1 ∧ r₁.2.1 = r₂.2.1
  | 0, _, _, _, _ => ⟨rfl, rfl⟩
  | k + 1, arr, numOps, c₁, c₂ => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hs := relocPhase2StepPure_drop_code n' arr numOps c₁ c₂
    rcases h₁ : relocPhase2StepPure n' (arr, numOps, c₁) with ⟨a₁, b₁, d₁⟩
    rcases h₂ : relocPhase2StepPure n' (arr, numOps, c₂) with ⟨a₂, b₂, d₂⟩
    rw [h₁, h₂] at hs
    obtain ⟨rfl, rfl⟩ := hs
    exact relocPhase2Loop_drop_code n' k a₁ b₁ d₁ d₂

private theorem emitRelocPure_inv {α : Type*} {n' : ℕ} {target : ℕ → ℕ}
    (hdom : ∀ dst < n', target dst ≤ n') :
    let stf := (relocPhase2StepPure n')^[n'] ((relocPhase1StepPure n')^[n'] (target, 0, fun _ => 0))
    RelocInv α n' target stf ∧ stf.2.1 ≤ 2 * (activeRelocSet n' target).card ∧
    ∀ dst < n', stf.1 dst = 0 := by
  obtain ⟨hinv1, hpot1, hall_ref⟩ :=
    relocPhase1_all_ref α hdom (2 * (activeRelocSet n' target).card) (by omega)
  have hcard1 : (activeRelocSet n'
      ((relocPhase1StepPure n')^[n'] (target, 0, fun _ => 0)).1).card ≤ n' :=
    (card_filter_le _ _).trans (by rw [card_range])
  exact relocPhase2Loop_inv n' _ n' _ hinv1 hall_ref hpot1 hcard1

/-- `emitRelocPure` emits at most `2 * #{dst < n' | target dst ≠ 0}` instructions for any
function `target : ℕ → ℕ`. -/
theorem emitRelocPure_len_le_card {n' : ℕ} {target : ℕ → ℕ} :
    (emitRelocPure n' target).1 ≤ 2 * ((Finset.range n').filter fun b => target b ≠ 0).card := by
  rcases Nat.eq_zero_or_pos n' with rfl | hn_pos
  · simp [emitRelocPure]
  · obtain ⟨hpot1, hall_ref⟩ := relocPhase1_card_all_ref (n' := n') (target := target)
    rcases hst₁ : (relocPhase1StepPure n')^[n'] (target, 0, fun _ => 0) with ⟨arr₁, n₁, c₁⟩
    rw [hst₁] at hpot1 hall_ref
    have hinv₁ : RelocInv Unit n' arr₁ (arr₁, n₁, fun _ => 0) :=
      ⟨fun _ _ _ => rfl, fun _ _ h => h, fun _ _ => by positivity,
        fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩⟩
    have hcard1 : (activeRelocSet n' arr₁).card ≤ n' :=
      (card_filter_le _ _).trans (by rw [card_range])
    have hlen := (relocPhase2Loop_inv n' _ n' _ hinv₁ hall_ref hpot1 hcard1).2.1
    have hdrop := (relocPhase2Loop_drop_code n' n' arr₁ n₁ c₁ (fun _ => 0)).2
    change ((relocPhase2StepPure n')^[n']
      ((relocPhase1StepPure n')^[n'] (target, 0, fun _ => 0))).2.1 ≤
      2 * (activeRelocSet n' target).card
    rw [hst₁]
    exact hdrop.trans_le hlen

/-- `emitRelocPure` emits at most `2 * n'` instructions for any function `target : ℕ → ℕ`. -/
theorem emitRelocPure_len_le {n' : ℕ} {target : ℕ → ℕ} :
    (emitRelocPure n' target).1 ≤ 2 * n' :=
  emitRelocPure_len_le_card.trans
    (Nat.mul_le_mul_left 2 ((card_filter_le _ _).trans (by rw [card_range])))

/-- Every active coordinate `dst < n'` with `0 < target dst` receives `slots (target dst - 1)`
after executing `emitRelocPure n' target`. -/
theorem emitRelocPure_spec {α : Type*} {n' : ℕ} {target : ℕ → ℕ}
    (hdom : ∀ dst < n', target dst ≤ n')
    (slots : ℕ → α) (initReg : α) (dst : ℕ) (hdst : dst < n') (hpos : 0 < target dst) :
    (evalRelocOps n' (emitRelocPure n' target).2 (emitRelocPure n' target).1 0
      (slots, initReg)).1 dst = slots (target dst - 1) := by
  obtain ⟨⟨_, _, _, heval⟩, _, hz⟩ := emitRelocPure_inv (α := α) hdom
  exact (heval slots initReg).1 dst hdst (Nat.ne_of_gt hpos) (hz dst hdst)

/-- Every instruction emitted by `emitRelocPure` lies strictly below `4 * n' * n'`. -/
theorem emitRelocPure_code_lt {n' : ℕ} {target : ℕ → ℕ}
    (hdom : ∀ dst < n', target dst ≤ n')
    {t : ℕ} (ht : t < (emitRelocPure n' target).1) :
    (emitRelocPure n' target).2 t < 4 * n' * n' :=
  (emitRelocPure_inv (α := ℕ) hdom).1.2.2.1 t ht

private theorem evalRelocOps_frame {α : Type*} (n' : ℕ) (code : ℕ → ℕ) {dst : ℕ}
    (hdst : n' ≤ dst) :
    ∀ (fuel idx : ℕ) (st : (ℕ → α) × α),
      (∀ t, idx ≤ t → t < idx + fuel → code t < 4 * n' * n') →
      (evalRelocOps n' code fuel idx st).1 dst = st.1 dst
  | 0, _, _, _ => rfl
  | fuel + 1, idx, st, hcode => by
    have hlt : code idx < 4 * n' * n' := hcode idx le_rfl (by omega)
    have hn_pos : 0 < n' := Nat.pos_of_ne_zero fun h => by simp [h] at hlt
    have hd_lt : (code idx / 4) / n' < n' := by
      rw [Nat.div_lt_iff_lt_mul hn_pos, Nat.div_lt_iff_lt_mul (by decide : 0 < 4),
        Nat.mul_comm (n' * n') 4, ← Nat.mul_assoc]
      exact hlt
    have hstep : (evalRelocStep (code idx % 4) ((code idx / 4) % n')
        ((code idx / 4) / n') st).1 dst = st.1 dst := by
      dsimp only [evalRelocStep]
      split_ifs <;> simp [Function.update_of_ne (by omega : dst ≠ (code idx / 4) / n')]
    simpa only [evalRelocOps, decodeRelocOp] using
      (evalRelocOps_frame n' code hdst fuel (idx + 1) _ fun t ht₁ ht₂ =>
        hcode t (by omega) (by omega)).trans hstep

/-- Every coordinate `dst ≥ n'` is left untouched by `emitRelocPure`, unconditionally on
`target dst`. -/
theorem emitRelocPure_frame {α : Type*} {n' : ℕ} {target : ℕ → ℕ}
    (hdom : ∀ dst < n', target dst ≤ n')
    (slots : ℕ → α) (initReg : α) {dst : ℕ} (hdst : n' ≤ dst) :
    (evalRelocOps n' (emitRelocPure n' target).2 (emitRelocPure n' target).1 0
      (slots, initReg)).1 dst = slots dst :=
  evalRelocOps_frame n' (emitRelocPure n' target).2 hdst (emitRelocPure n' target).1 0
    (slots, initReg) fun _ _ ht =>
      emitRelocPure_code_lt hdom (by simpa only [Nat.zero_add] using ht)

/-- Inactive coordinates with `target dst = 0` (and all `dst ≥ n'`) are left untouched by
`emitRelocPure`. -/
theorem emitRelocPure_spec_zero {α : Type*} {n' : ℕ} {target : ℕ → ℕ}
    (hdom : ∀ dst < n', target dst ≤ n')
    (slots : ℕ → α) (initReg : α) (dst : ℕ) (hz0 : target dst = 0) :
    (evalRelocOps n' (emitRelocPure n' target).2 (emitRelocPure n' target).1 0
      (slots, initReg)).1 dst = slots dst := by
  by_cases hdst : dst < n'
  · exact ((emitRelocPure_inv (α := α) hdom).1.2.2.2 slots initReg).2.2 dst hdst hz0
  · exact emitRelocPure_frame hdom slots initReg (Nat.le_of_not_lt hdst)

/-! ### 2. Bitstream-backed Word-RAM `emitRelocGenProg` -/

/-- Descriptor for bitstream-backed Word-RAM execution of `emitRelocPure`. -/
structure RelocEmitEnv where
  /-- Machine word width `w`. -/
  w : ℕ
  /-- Base word address of the unified bitstream. -/
  streamBase : ℕ
  /-- Number of logical slots `n'`. -/
  nLeaf : ℕ
  /-- Bit width per slot/target entry (`nLeaf < 2 ^ slotBits`, `2 + 2 * slotBits ≤ w`). -/
  slotBits : ℕ
  /-- Scratch bit offset of `nLeaf` entries of width `slotBits` holding `target`. -/
  bufOff : ℕ
  /-- Output bit offset of `2 * nLeaf` entries of width `2 + 2 * slotBits`. -/
  outOff : ℕ
  deriving DecidableEq

/-- Faithful 6-word encoding of `RelocEmitEnv`. -/
word_enc_structure encRelocEmitEnv : RelocEmitEnv where
  w : wordWords, streamBase : wordWords, nLeaf : wordWords, slotBits : wordWords,
  bufOff : wordWords, outOff : wordWords

instance : WordEncoding RelocEmitEnv := ⟨6, encRelocEmitEnv⟩

/-- Layout, bit-width, and frontier validity predicate for `emitRelocGenProg`. -/
structure RelocEmitEnv.Valid (totalBits : ℕ) (e : RelocEmitEnv) (frontier : ℕ) : Prop where
  /-- Slot count `nLeaf` is positive. -/
  nLeaf_pos : 1 ≤ e.nLeaf
  /-- Both `nLeaf` and encoded targets `≤ nLeaf` fit strictly inside `slotBits` bits. -/
  nLeaf_lt_slotBits : e.nLeaf < 2 ^ e.slotBits
  /-- Micro-instruction width `2 + 2 * slotBits` fits in a machine word. -/
  codeBits_le_w : 2 + 2 * e.slotBits ≤ e.w
  /-- Input/scratch target buffer fits in `[0, totalBits]`. -/
  buf_bd : e.bufOff + e.nLeaf * e.slotBits ≤ totalBits
  /-- Output instruction array fits in `[0, totalBits]`. -/
  out_bd : e.outOff + 2 * e.nLeaf * (2 + 2 * e.slotBits) ≤ totalBits
  /-- Target buffer and output instruction array are disjoint. -/
  buf_disj_out :
    e.bufOff + e.nLeaf * e.slotBits ≤ e.outOff ∨
    e.outOff + 2 * e.nLeaf * (2 + 2 * e.slotBits) ≤ e.bufOff
  /-- Total stream bit length fits in a machine word. -/
  totalBits_fits : Fits e.w totalBits
  /-- Stream words lie below `frontier`. -/
  frontier_le : e.streamBase + packedWords totalBits 1 e.w ≤ frontier

/-- Machine word width is positive for any valid `RelocEmitEnv`. -/
theorem RelocEmitEnv.Valid.w_pos {tb : ℕ} {e : RelocEmitEnv} {fr : ℕ}
    (hv : e.Valid tb fr) : 0 < e.w :=
  Nat.lt_of_lt_of_le (by omega : 0 < 2 + 2 * e.slotBits) hv.codeBits_le_w

private theorem RelocEmitEnv.Valid.slotBits_pos {tb : ℕ} {e : RelocEmitEnv} {fr : ℕ}
    (hv : e.Valid tb fr) : 1 ≤ e.slotBits :=
  Nat.pos_of_ne_zero fun h0 => by
    have := hv.nLeaf_lt_slotBits
    rw [h0, pow_zero] at this
    exact Nat.not_lt_of_ge hv.nLeaf_pos this

private theorem RelocEmitEnv.Valid.slotBits_le_w {tb : ℕ} {e : RelocEmitEnv} {fr : ℕ}
    (hv : e.Valid tb fr) : e.slotBits ≤ e.w :=
  Nat.le_trans (by omega : e.slotBits ≤ 2 + 2 * e.slotBits) hv.codeBits_le_w

private theorem RelocEmitEnv.Valid.nLeaf_lt_w {tb : ℕ} {e : RelocEmitEnv} {fr : ℕ}
    (hv : e.Valid tb fr) : e.nLeaf < 2 ^ e.w :=
  hv.nLeaf_lt_slotBits.trans_le (Nat.pow_le_pow_right two_pos hv.slotBits_le_w)

private theorem RelocEmitEnv.Valid.two_nLeaf_le_w {tb : ℕ} {e : RelocEmitEnv} {fr : ℕ}
    (hv : e.Valid tb fr) : 2 * e.nLeaf < 2 ^ e.w := by
  have h1 := hv.nLeaf_lt_slotBits
  have h2 : 2 * 2 ^ e.slotBits ≤ 2 ^ e.w := by
    rw [← pow_succ']
    have := hv.codeBits_le_w
    exact Nat.pow_le_pow_right two_pos (by omega)
  omega

private theorem RelocEmitEnv.Valid.buf_entry_bd {tb i : ℕ} {e : RelocEmitEnv} {fr : ℕ}
    (hv : e.Valid tb fr) (hi : i < e.nLeaf) :
    e.bufOff + i * e.slotBits + e.slotBits ≤ tb := by
  have := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := e.slotBits) hi
  have := hv.buf_bd
  omega

private theorem RelocEmitEnv.Valid.out_entry_bd {tb t : ℕ} {e : RelocEmitEnv} {fr : ℕ}
    (hv : e.Valid tb fr) (ht : t < 2 * e.nLeaf) :
    e.outOff + t * (2 + 2 * e.slotBits) + (2 + 2 * e.slotBits) ≤ tb := by
  have := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := 2 + 2 * e.slotBits) ht
  have := hv.out_bd
  omega

private theorem RelocEmitEnv.Valid.buf_disj_out_entry {tb i t : ℕ} {e : RelocEmitEnv} {fr : ℕ}
    (hv : e.Valid tb fr) (hi : i < e.nLeaf) (ht : t < 2 * e.nLeaf) :
    e.bufOff + i * e.slotBits + e.slotBits ≤ e.outOff + t * (2 + 2 * e.slotBits) ∨
    e.outOff + t * (2 + 2 * e.slotBits) + (2 + 2 * e.slotBits) ≤
      e.bufOff + i * e.slotBits := by
  have := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := e.slotBits) hi
  have := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := 2 + 2 * e.slotBits) ht
  exact Or.imp (fun _ => by omega) (fun _ => by omega) hv.buf_disj_out

private theorem RelocEmitEnv.Valid.buf_bit_lt {tb i : ℕ} {e : RelocEmitEnv} {fr : ℕ}
    (hv : e.Valid tb fr) (hi : i < e.nLeaf) : e.bufOff + i * e.slotBits < tb :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hv.slotBits_pos) (hv.buf_entry_bd hi)

private theorem RelocEmitEnv.Valid.out_bit_lt {tb t : ℕ} {e : RelocEmitEnv} {fr : ℕ}
    (hv : e.Valid tb fr) (ht : t < 2 * e.nLeaf) :
    e.outOff + t * (2 + 2 * e.slotBits) < tb :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by omega : 0 < 2 + 2 * e.slotBits))
    (hv.out_entry_bd ht)

private theorem RelocEmitEnv.Valid.buf_pos_lt_tb {tb : ℕ} {e : RelocEmitEnv} {fr : ℕ}
    (hv : e.Valid tb fr) : e.bufOff < tb :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.mul_pos hv.nLeaf_pos hv.slotBits_pos)) hv.buf_bd

private theorem RelocEmitEnv.Valid.step_bounds {tb : ℕ} {e : RelocEmitEnv} {fr : ℕ}
    (hv : e.Valid tb fr) :
    2 * e.nLeaf < 2 ^ e.w ∧ e.nLeaf < 2 ^ e.w ∧ 2 + 2 * e.slotBits ≤ e.w ∧
    tb < 2 ^ e.w ∧ 1 ≤ e.nLeaf ∧ 1 ≤ e.slotBits ∧
    e.bufOff < tb ∧ e.streamBase + packedWords tb 1 e.w ≤ fr :=
  ⟨hv.two_nLeaf_le_w, hv.nLeaf_lt_w, hv.codeBits_le_w, hv.totalBits_fits,
    hv.nLeaf_pos, hv.slotBits_pos, hv.buf_pos_lt_tb, hv.frontier_le⟩

private theorem activeRelocSet_two_card_le (n' : ℕ) (arr : ℕ → ℕ) :
    0 + 2 * (activeRelocSet n' arr).card ≤ 2 * n' := by
  rw [Nat.zero_add]
  exact Nat.mul_le_mul_left 2 ((card_filter_le _ _).trans (by rw [card_range]))

private theorem bitSlot_disjoint {off width i j : ℕ} (hne : i ≠ j) :
    off + i * width + width ≤ off + j * width ∨ off + j * width + width ≤ off + i * width := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := width) h
    exact Or.inl (by omega)
  · have := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := width) h
    exact Or.inr (by omega)

private theorem four_nLeaf_sq_le {tb : ℕ} {e : RelocEmitEnv} {fr : ℕ}
    (hv : e.Valid tb fr) : 4 * e.nLeaf * e.nLeaf ≤ 2 ^ (2 + 2 * e.slotBits) := by
  rw [Nat.pow_add, two_mul, Nat.pow_add, Nat.mul_assoc]
  exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul hv.nLeaf_lt_slotBits.le hv.nLeaf_lt_slotBits.le)

/-- Worst-case deterministic memory cost upper bound for `emitRelocGenProg`. -/
@[expose] def emitRelocCost (nLeaf : ℕ) : ℕ :=
  ((2 + 2 * nLeaf) * nLeaf + 10) * nLeaf + (14 * nLeaf + 6) * nLeaf

/-- Word-RAM loop body testing whether slot `j` in `e.bufOff` holds `1 + dst`. -/
@[expose] def hasRefBodyProg : ((RelocEmitEnv × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (((e, dst), j), found) => do
    let val ← readBitsAtGenProg ⟨e.streamBase, e.bufOff + j * e.slotBits, e.slotBits, e.w⟩
    if val = 1 + dst then pure 1 else pure found

private def HasRefBodyPre (w : ℕ) : ((RelocEmitEnv × ℕ) × ℕ) × ℕ → Memory.State → Prop
  | (((e, dst), j), found), s =>
    ∃ tb, e.w = w ∧ e.Valid tb s.frontier ∧ dst < e.nLeaf ∧ j < e.nLeaf ∧ found ≤ 1

private theorem realizes_hasRefBody :
    Realizes .exact hasRefBodyProg WordEncoding.encode WordEncoding.encode
      HasRefBodyPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen]
  all_goals
    rcases d with ⟨⟨⟨e, dst⟩, j⟩, found⟩
    obtain ⟨tb, hew, hv, hdst, hj, hf⟩ := h
    subst hew
    obtain ⟨_, hn_w, _, htb, hn1, hs1, _, hfr⟩ := hv.step_bounds
    have := hv.buf_bit_lt hj
    have := Nat.lt_two_pow_self (n := e.w)
    dsimp only [BitAccessPre, Fits] at *
    first | exact ⟨tb, rfl, hv.w_pos, hv.slotBits_le_w, hv.buf_bit_lt hj, hfr⟩ | omega

/-- Word-RAM program returning `0` iff no `j < e.nLeaf` in `e.bufOff` holds `1 + dst`. -/
@[expose] def hasRefProg : RelocEmitEnv × ℕ → Memory.Prog ℕ
  | (e, dst) => forRangeFoldProg hasRefBodyProg (e, dst) e.nLeaf 0

private theorem hasRefProg_framedTriple {tb dst : ℕ} {e : RelocEmitEnv} {s : Memory.State}
    (hv : e.Valid tb s.frontier) (hdst : dst < e.nLeaf) :
    let arr := fun i => readBitsAt e.streamBase (e.bufOff + i * e.slotBits) e.slotBits e.w s.mem
    forRangeFoldSafe hasRefBodyProg HasRefBodyPre e.w (e, dst) e.nLeaf 0 s ∧
    Memory.FramedTriple e.w s (hasRefProg (e, dst)) (2 * e.nLeaf) ∅ fun r t =>
      r = hasRefPure e.nLeaf arr dst ∧ t = s := by
  intro arr
  exact forRangeFoldProg_framed (w := e.w) (s := s) (body := hasRefBodyProg)
    (bodySafe := HasRefBodyPre) (env := (e, dst)) (n := e.nLeaf) (init := 0) (c := 2) (S := ∅)
    (fun k f t => f = ((hasRefStepPure arr dst)^[k] (0, 0)).2 ∧ t = s)
    ⟨rfl, rfl⟩
    (fun k hk f t ⟨hf_eq, hte⟩ _ => by
      subst hte hf_eq
      have hk_inv := hasRefStepPure_inv arr dst k
      rw [Function.iterate_succ_apply']
      rcases hcur : (hasRefStepPure arr dst)^[k] (0, 0) with ⟨j, found⟩
      rw [hcur] at hk_inv
      dsimp only at hk_inv ⊢
      have hj_eq : j = k := hk_inv.1
      subst hj_eq
      have hf : found ≤ 1 := by rcases hk_inv.2.1 with h0 | h1 <;> omega
      have hrd := readBitsAtGenProg_framedTriple (w := e.w) rfl hv.w_pos (hv.buf_bit_lt hk)
        hv.frontier_le (a := ⟨e.streamBase, e.bufOff + j * e.slotBits, e.slotBits, e.w⟩)
      refine ⟨⟨tb, rfl, hv, hdst, hk, hf⟩, ?_⟩
      unfold hasRefBodyProg
      dsimp only [hasRefStepPure]
      refine Memory.FramedTriple.call (c₂ := 0) hrd (Set.empty_subset _)
        fun val t1 ⟨hval, ht1⟩ _ => ?_
      subst hval
      rcases ht1.symm with rfl
      by_cases h1 :
          readBitsAt e.streamBase (e.bufOff + j * e.slotBits) e.slotBits e.w t.mem = 1 + dst
      · rw [ite_eq_left h1]
        exact Memory.FramedTriple.pure (by simp [arr, h1])
      · rw [ite_eq_right h1]
        exact Memory.FramedTriple.pure (by simp [arr, h1]))
    fun _ _ h _ => h

private theorem realizes_hasRefProg :
    Realizes .exact hasRefProg WordEncoding.encode WordEncoding.encode
      (fun w (e, dst) s => ∃ tb, e.w = w ∧ e.Valid tb s.frontier ∧ dst < e.nLeaf)
      (fun _ _ => 0) := by
  have hloop := realizes_forRangeFoldProg realizes_hasRefBody fun _ _ => by
    dsimp only [hasRefBodyProg]
    rw [memoryCost_bind', memoryCost_readBitsAtGenProg]
    split_ifs <;> simp [memoryCost_pure]
  unfold hasRefProg
  realize [hloop]
  rcases d with ⟨e, dst⟩
  obtain ⟨tb, hew, hv, hdst⟩ := h
  subst hew
  exact (hasRefProg_framedTriple hv hdst).1

/-- Word-RAM loop body scanning `e.bufOff` for an active slot `dst` with no incoming edge. -/
@[expose] def findLeafDstBodyProg :
    (RelocEmitEnv × ℕ) × (ℕ × ℕ × ℕ) → Memory.Prog (ℕ × ℕ × ℕ)
  | ((e, dst), found, bestDst, bestSrc) => do
    let val ← readBitsAtGenProg ⟨e.streamBase, e.bufOff + dst * e.slotBits, e.slotBits, e.w⟩
    if found = 1 then pure (1, bestDst, bestSrc)
    else if val = 0 then pure (0, bestDst, bestSrc)
    else do
      let hr ← hasRefProg (e, dst)
      if hr = 0 then pure (1, dst, val - 1)
      else pure (0, bestDst, bestSrc)

private def FindLeafDstBodyPre (w : ℕ) :
    (RelocEmitEnv × ℕ) × (ℕ × ℕ × ℕ) → Memory.State → Prop
  | ((e, dst), found, bd, bs), s =>
    ∃ tb, e.w = w ∧ e.Valid tb s.frontier ∧ dst < e.nLeaf ∧ found ≤ 1 ∧ Fits w bd ∧ Fits w bs

private theorem findLeafDstBody_goals {w dst found bd bs : ℕ} {e : RelocEmitEnv} {s : Memory.State}
    (h : FindLeafDstBodyPre w ((e, dst), found, bd, bs) s) :
    e.w = w ∧ BitAccessPre w ⟨e.streamBase, e.bufOff + dst * e.slotBits, e.slotBits, e.w⟩ s ∧
    (∃ tb, e.w = w ∧ e.Valid tb s.frontier ∧ dst < e.nLeaf) ∧
    (Fits w (e.bufOff + dst * e.slotBits) ∧ Fits w 1 ∧ Fits w dst ∧ Fits w bd ∧ Fits w bs ∧
      readBitsAt e.streamBase (e.bufOff + dst * e.slotBits) e.slotBits w s.mem < 2 ^ w) := by
  obtain ⟨tb, hew, hv, hdst, hf, hbd, hbs⟩ := h; subst hew
  obtain ⟨_, hn_w, _, _, _, _, _, hfr⟩ := hv.step_bounds
  have := hv.buf_bit_lt hdst; have := Nat.lt_two_pow_self (n := e.w); dsimp only [Fits] at *
  exact ⟨rfl, ⟨tb, rfl, hv.w_pos, hv.slotBits_le_w, hv.buf_bit_lt hdst, hfr⟩, ⟨tb, rfl, hv, hdst⟩,
    by omega, by omega, by omega, hbd, hbs,
    (readBitsAt_lt _ _ _ _ _).trans_le (Nat.pow_le_pow_right two_pos hv.slotBits_le_w)⟩

private theorem realizes_findLeafDstBody :
    Realizes .exact findLeafDstBodyProg WordEncoding.encode WordEncoding.encode
      FindLeafDstBodyPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_hasRefProg]
  all_goals (
    rcases d with ⟨⟨e, dst⟩, found, bd, bs⟩
    obtain ⟨hew, hba, hhr, hbuf, h1, hdst, hbd, hbs, hval⟩ := findLeafDstBody_goals h
    subst hew; try rw [clientState_readBitsAtGenProg] at *
    try rw [clientResult_readBitsAtGenProg] at *
    dsimp only [Fits] at *; first | exact hba | exact hhr | omega)

/-- Word-RAM program searching `e.bufOff` for a leaf slot `dst` to peel in Phase 1. -/
@[expose] def findLeafDstProg (e : RelocEmitEnv) : Memory.Prog (ℕ × ℕ × ℕ) :=
  forRangeFoldProg findLeafDstBodyProg e e.nLeaf (0, 0, 0)

private theorem findLeafDstBody_framedTriple {tb k : ℕ} {e : RelocEmitEnv} {s : Memory.State}
    (hv : e.Valid tb s.frontier) (hk : k < e.nLeaf) :
    let arr := fun i => readBitsAt e.streamBase (e.bufOff + i * e.slotBits) e.slotBits e.w s.mem
    let cur := (findLeafDstStepPure e.nLeaf arr)^[k] (0, 0, 0, 0)
    cur.2.1 ≤ 1 → Fits e.w cur.2.2.1 → Fits e.w cur.2.2.2 →
    FindLeafDstBodyPre e.w ((e, k), cur.2) s ∧
    Memory.FramedTriple e.w s (findLeafDstBodyProg ((e, k), cur.2)) (2 + 2 * e.nLeaf) ∅
      fun st' t' =>
      st' = (findLeafDstStepPure e.nLeaf arr cur).2 ∧ t' = s ∧
      st'.1 ≤ 1 ∧ Fits e.w st'.2.1 ∧ Fits e.w st'.2.2 := by
  intro arr cur hf hbd hbs
  have hk_eq : cur.1 = k := (findLeafDstStepPure_inv e.nLeaf arr k).1
  rcases cur with ⟨dst, found, bd, bs⟩
  dsimp only at hk_eq hf hbd hbs ⊢
  subst hk_eq
  have hrd := readBitsAtGenProg_framedTriple (w := e.w) rfl hv.w_pos (hv.buf_bit_lt hk)
    hv.frontier_le (a := ⟨e.streamBase, e.bufOff + dst * e.slotBits, e.slotBits, e.w⟩) (s := s)
  have hhr := (hasRefProg_framedTriple hv hk).2
  have hval_lt : arr dst < 2 ^ e.w :=
    (readBitsAt_lt _ _ _ _ _).trans_le (Nat.pow_le_pow_right two_pos hv.slotBits_le_w)
  have hdst_w : Fits e.w dst := hk.trans hv.nLeaf_lt_w
  refine ⟨⟨tb, rfl, hv, hk, hf, hbd, hbs⟩, ?_⟩
  unfold findLeafDstBodyProg
  dsimp only [findLeafDstStepPure]
  refine Memory.FramedTriple.call (c₂ := 2 * e.nLeaf) hrd (Set.empty_subset _)
    fun val t1 ⟨hval, ht1⟩ _ => ?_
  subst hval
  rcases ht1.symm with rfl
  by_cases h1 : found = 1
  · rw [ite_eq_left h1]
    exact Memory.FramedTriple.pure (by simp [h1, hbd, hbs])
  · rw [ite_eq_right h1]
    by_cases h2 :
        readBitsAt e.streamBase (e.bufOff + dst * e.slotBits) e.slotBits e.w s.mem = 0
    · rw [ite_eq_left h2]
      exact Memory.FramedTriple.pure (by simp [arr, h1, h2, hbd, hbs])
    · rw [ite_eq_right h2]
      refine Memory.FramedTriple.call (c₂ := 0) hhr (Set.empty_subset _)
        fun hr t2 ⟨hhr_eq, ht2⟩ _ => ?_
      subst hhr_eq
      rcases ht2.symm with rfl
      by_cases h3 : hasRefPure e.nLeaf arr dst = 0
      · rw [ite_eq_left h3]
        exact Memory.FramedTriple.pure (by
          simp [arr, h1, h2, h3, hdst_w, show Fits e.w (arr dst - 1) by
            fits])
      · rw [ite_eq_right h3]
        exact Memory.FramedTriple.pure (by simp [arr, h1, h2, h3, hbd, hbs])

private theorem findLeafDstProg_framedTriple {tb : ℕ} {e : RelocEmitEnv} {s : Memory.State}
    (hv : e.Valid tb s.frontier) :
    let arr := fun i => readBitsAt e.streamBase (e.bufOff + i * e.slotBits) e.slotBits e.w s.mem
    forRangeFoldSafe findLeafDstBodyProg FindLeafDstBodyPre e.w e e.nLeaf (0, 0, 0) s ∧
    Memory.FramedTriple e.w s (findLeafDstProg e) ((2 + 2 * e.nLeaf) * e.nLeaf) ∅ fun r t =>
      r = ((findLeafDstStepPure e.nLeaf arr)^[e.nLeaf] (0, 0, 0, 0)).2 ∧ t = s := by
  intro arr
  exact forRangeFoldProg_framed (w := e.w) (s := s) (body := findLeafDstBodyProg)
    (bodySafe := FindLeafDstBodyPre) (env := e) (n := e.nLeaf) (init := (0, 0, 0))
    (c := 2 + 2 * e.nLeaf) (S := ∅)
    (fun k st t => st = ((findLeafDstStepPure e.nLeaf arr)^[k] (0, 0, 0, 0)).2 ∧ t = s ∧
      st.1 ≤ 1 ∧ Fits e.w st.2.1 ∧ Fits e.w st.2.2)
    ⟨rfl, rfl, by decide, Nat.two_pow_pos _, Nat.two_pow_pos _⟩
    (fun k hk st t ⟨hst, hte, hf, hbd, hbs⟩ _ => by
      subst hte hst
      rw [Function.iterate_succ_apply']
      exact findLeafDstBody_framedTriple hv hk hf hbd hbs)
    fun _ _ ⟨hst, hte, _⟩ _ => ⟨hst, hte⟩

private theorem realizes_findLeafDstProg :
    Realizes .exact findLeafDstProg WordEncoding.encode WordEncoding.encode
      (fun w e s => ∃ tb, e.w = w ∧ e.Valid tb s.frontier) (fun _ _ => 0) := by
  have hloop := realizes_forRangeFoldProg realizes_findLeafDstBody fun _ _ => by
    dsimp only [findLeafDstBodyProg]
    rw [memoryCost_bind', memoryCost_readBitsAtGenProg]
    omega
  unfold findLeafDstProg
  realize [hloop]
  clear hwords
  obtain ⟨tb, hew, hv⟩ := h
  subst hew
  exact (findLeafDstProg_framedTriple hv).1

/-- Word-RAM program executing one Phase 1 leaf-peeling step on `e.bufOff` and `e.outOff`. -/
@[expose] def relocPhase1StepProg : RelocEmitEnv × ℕ → Memory.Prog ℕ
  | (e, numOps) => do
    let _ ← readBitsAtGenProg ⟨e.streamBase, e.bufOff, 1, e.w⟩
    let (found, dst, src) ← findLeafDstProg e
    if found = 1 then do
      let dst ← pure dst
      let src ← pure src
      writeBitsAtGenProg (⟨e.streamBase, e.bufOff + dst * e.slotBits, e.slotBits, e.w⟩, 0)
      writeBitsAtGenProg
        (⟨e.streamBase, e.outOff + numOps * (2 + 2 * e.slotBits),
          2 + 2 * e.slotBits, e.w⟩, 0 + 4 * (src + e.nLeaf * dst))
      pure (numOps + 1)
    else pure numOps

private def RelocPhase1StepPre (w : ℕ) : RelocEmitEnv × ℕ → Memory.State → Prop
  | (e, numOps), s =>
    ∃ tb, e.w = w ∧ e.Valid tb s.frontier ∧ Memory.WellFormed w s ∧ numOps ≤ 2 * e.nLeaf ∧
      let arr := fun i => readBitsAt e.streamBase (e.bufOff + i * e.slotBits) e.slotBits w s.mem
      let res := ((findLeafDstStepPure e.nLeaf arr)^[e.nLeaf] (0, 0, 0, 0)).2
      res.1 = 1 → numOps < 2 * e.nLeaf ∧ arr res.2.1 - 1 < e.nLeaf

private theorem relocPhase1Step_goals {w numOps : ℕ} {e : RelocEmitEnv} {s : Memory.State}
    (h : RelocPhase1StepPre w (e, numOps) s) :
    let res := (Memory.spec 0).clientResult s (findLeafDstProg e)
    let w1Prog :=
      writeBitsAtGenProg (⟨e.streamBase, e.bufOff + res.2.1 * e.slotBits, e.slotBits, e.w⟩, 0)
    e.w = w ∧ BitAccessPre w ⟨e.streamBase, e.bufOff, 1, e.w⟩ s ∧
    (∃ tb, e.w = w ∧ e.Valid tb s.frontier) ∧
    (Memory.spec 0).clientState s (findLeafDstProg e) = s ∧
    Fits w 1 ∧ (res.1 = 1 →
      BitAccessPre w ⟨e.streamBase, e.bufOff + res.2.1 * e.slotBits, e.slotBits, e.w⟩ s ∧
      BitAccessPre w ⟨e.streamBase, e.outOff + numOps * (2 + 2 * e.slotBits),
        2 + 2 * e.slotBits, e.w⟩ ((Memory.spec 0).clientState s w1Prog) ∧
      Fits w (e.bufOff + res.2.1 * e.slotBits) ∧ Fits w (e.outOff + numOps * (2 + 2 * e.slotBits)) ∧
      Fits w (0 + 4 * (res.2.2 + e.nLeaf * res.2.1)) ∧ Fits w (2 + 2 * e.slotBits) ∧
      Fits w (numOps + 1) ∧ Fits w 4) := by
  obtain ⟨tb, hew, hv, hwf, hno_le, hact⟩ := h; subst hew
  obtain ⟨h2n, hn_w, hcw, _, hn1, hs1, hbd0, hfr⟩ := hv.step_bounds
  obtain ⟨hres_fl, hst_fl⟩ :=
    (framedTriple_iff_realization.mp (findLeafDstProg_framedTriple hv).2).2.2.2
  have h1w : 1 ≤ e.w := by omega
  have := Nat.lt_two_pow_self (n := e.w)
  refine ⟨rfl, ⟨tb, rfl, hv.w_pos, h1w, hbd0, hfr⟩, ⟨tb, rfl, hv⟩, hst_fl, by unfold Fits; omega,
    fun hf => ?_⟩
  rw [hres_fl] at hf ⊢
  set arr := fun i => readBitsAt e.streamBase (e.bufOff + i * e.slotBits) e.slotBits e.w s.mem
  set res := ((findLeafDstStepPure e.nLeaf arr)^[e.nLeaf] (0, 0, 0, 0)).2
  have hspec := findLeafDstPure_spec e.nLeaf arr
  change (res.1 = 0 ∧ _) ∨ (res.1 = 1 ∧ res.2.1 < e.nLeaf ∧ arr res.2.1 = 1 + res.2.2 ∧ _) at hspec
  rcases hspec with ⟨hf0, _⟩ | ⟨hf1, hdst_lt, harr_dst, _⟩
  · exact absurd (hf0.symm.trans hf) (by decide)
  · obtain ⟨hno_lt, hsrc_lt⟩ := hact hf1
    have hsrc' : res.2.2 < e.nLeaf := by dsimp only [arr, res] at harr_dst hsrc_lt ⊢; omega
    have hhop_w := ((encodeRelocOp_lt (op := 0) (by omega) hsrc' hdst_lt).trans_le
      (four_nLeaf_sq_le hv)).trans_le (Nat.pow_le_pow_right two_pos hcw)
    have := hv.buf_entry_bd hdst_lt; have := hv.buf_bd; have := hv.out_bd
    have := Nat.mul_le_mul_right e.slotBits hdst_lt.le
    have := Nat.mul_le_mul_right (2 + 2 * e.slotBits) hno_le
    have hst_w1 := (framedTriple_iff_realization.mp (writeBitsAtGenProg_framedTriple (w := e.w) rfl
      hv.slotBits_le_w (hv.buf_bit_lt hdst_lt) hwf hfr
      (a := ⟨e.streamBase, e.bufOff + res.2.1 * e.slotBits, e.slotBits, e.w⟩) (val := 0))).2.2.2
    refine ⟨⟨tb, rfl, hv.w_pos, hv.slotBits_le_w, hv.buf_bit_lt hdst_lt, hfr⟩,
      by rw [hst_w1]; exact ⟨tb, rfl, hv.w_pos, hcw, hv.out_bit_lt hno_lt, hfr⟩, ?_⟩
    dsimp only [Fits, encodeRelocOp] at *
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem realizes_relocPhase1Step :
    Realizes .exact relocPhase1StepProg WordEncoding.encode WordEncoding.encode
      RelocPhase1StepPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_findLeafDstProg, realizes_writeBitsAtGen]
  all_goals (
    rcases d with ⟨e, numOps⟩
    obtain ⟨hew, hba0, hfl, hst, h1, hact⟩ := relocPhase1Step_goals h
    subst hew; repeat rw [clientState_readBitsAtGenProg] at *
    rw [hst] at *
    first
    | exact hba0 | exact hfl | exact h1
    | (obtain ⟨hbab, hbao, hfb, hfo, hfv, hf2, hfn, hf4⟩ := hact hc
       dsimp only [Fits] at hfb hfo hfv hf2 hfn hf4 ⊢; first | exact hbab | exact hbao | omega))

/-- Word-RAM loop iterating `relocPhase1StepProg` up to `fuel` times. -/
@[expose] def relocPhase1LoopProg : (RelocEmitEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((e, numOps), fuel) => iterate relocPhase1StepProg e fuel numOps

private theorem realizes_relocPhase1Loop :
    Realizes .exact relocPhase1LoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((e, n0), fuel) s =>
        iterationSafe relocPhase1StepProg RelocPhase1StepPre w e fuel n0 s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_relocPhase1Step
    fun ⟨e, _⟩ s => by
    dsimp only [relocPhase1StepProg]
    rw [memoryCost_bind', memoryCost_readBitsAtGenProg]
    simp only [memoryCost_bind']
    omega

private theorem findLeafDstPure_congr {n' : ℕ} {a₁ a₂ : ℕ → ℕ}
    (heq : ∀ i < n', a₁ i = a₂ i) :
    ∀ k ≤ n', (findLeafDstStepPure n' a₁)^[k] (0, 0, 0, 0) =
      (findLeafDstStepPure n' a₂)^[k] (0, 0, 0, 0)
  | 0, _ => rfl
  | k + 1, hk => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      findLeafDstPure_congr heq k (by omega)]
    have hk1 : ((findLeafDstStepPure n' a₂)^[k] (0, 0, 0, 0)).1 = k :=
      (findLeafDstStepPure_inv n' a₂ k).1
    have hhr : hasRefPure n' a₁ k = hasRefPure n' a₂ k := by
      suffices ∀ m ≤ n', (hasRefStepPure a₁ k)^[m] (0, 0) =
          (hasRefStepPure a₂ k)^[m] (0, 0) from congrArg Prod.snd (this n' le_rfl)
      intro m hm
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihm (by omega)]
        have hm1 := (hasRefStepPure_inv a₂ k m).1
        dsimp only [hasRefStepPure]
        rw [hm1, heq m (by omega)]
    simp only [findLeafDstStepPure, hk1, heq k (by omega), hhr]

private def RelocMemInv (e : RelocEmitEnv) (s₀ : Memory.State)
    (arr : ℕ → ℕ) (numOps : ℕ) (code : ℕ → ℕ) (t : Memory.State) : Prop := Memory.WellFormed e.w t ∧
  t.frontier = s₀.frontier ∧
  (∀ i < e.nLeaf,
    readBitsAt e.streamBase (e.bufOff + i * e.slotBits) e.slotBits e.w t.mem = arr i) ∧
  (∀ j < numOps,
    readBitsAt e.streamBase (e.outOff + j * (2 + 2 * e.slotBits)) (2 + 2 * e.slotBits) e.w t.mem =
      code j) ∧
  (∀ bitPos len, (bitPos + len ≤ e.bufOff ∨ e.bufOff + e.nLeaf * e.slotBits ≤ bitPos) →
    (bitPos + len ≤ e.outOff ∨ e.outOff + 2 * e.nLeaf * (2 + 2 * e.slotBits) ≤ bitPos) →
    readBitsAt e.streamBase bitPos len e.w t.mem = readBitsAt e.streamBase bitPos len e.w s₀.mem)

private theorem bitSlot_outside_disjoint {off width n idx bp len : ℕ} (hi : idx < n)
    (h : bp + len ≤ off ∨ off + n * width ≤ bp) :
    off + idx * width + width ≤ bp ∨ bp + len ≤ off + idx * width := by
  have hmul := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := width) hi
  exact h.symm.imp (fun _ => by omega) (fun _ => by omega)

private theorem relocMemInv_update_buf {tb dst numOps : ℕ} {e : RelocEmitEnv}
    {s₀ t : Memory.State} {arr code : ℕ → ℕ}
    (hv : e.Valid tb s₀.frontier) (hdst : dst < e.nLeaf) (hno : numOps ≤ 2 * e.nLeaf)
    (hm : RelocMemInv e s₀ arr numOps code t) :
    RelocMemInv e s₀ (Function.update arr dst 0) numOps code
      { mem := writeBitsAt e.streamBase (e.bufOff + dst * e.slotBits) e.slotBits e.w t.mem 0
        frontier := t.frontier } := by
  obtain ⟨hwf, hfr, hbuf, hout, hdisj⟩ := hm
  refine ⟨hwf.writeBitsAt hv.slotBits_le_w 0,
    hfr, fun i hi => ?_, fun j hj => ?_, fun bp len hdb hdo => ?_⟩
  · by_cases hid : i = dst
    · subst hid
      rw [Function.update_self]
      exact readBitsAt_writeBitsAt_self _ _ _ _ _ (Nat.two_pow_pos _)
    · rw [Function.update_of_ne hid, ← hbuf i hi]
      exact readBitsAt_writeBitsAt_of_disjoint hv.w_pos
        (bitSlot_disjoint (Ne.symm hid) (off := e.bufOff) (width := e.slotBits)) t.mem 0
  · rw [← hout j hj]
    exact readBitsAt_writeBitsAt_of_disjoint hv.w_pos
      (hv.buf_disj_out_entry hdst (by omega)) t.mem 0
  · rw [← hdisj bp len hdb hdo]
    exact readBitsAt_writeBitsAt_of_disjoint hv.w_pos
      (bitSlot_outside_disjoint hdst hdb) t.mem 0

private theorem relocMemInv_update_out {tb numOps op : ℕ} {e : RelocEmitEnv}
    {s₀ t : Memory.State} {arr code : ℕ → ℕ}
    (hv : e.Valid tb s₀.frontier) (hno : numOps < 2 * e.nLeaf) (hop : op < 2 ^ (2 + 2 * e.slotBits))
    (hm : RelocMemInv e s₀ arr numOps code t) :
    RelocMemInv e s₀ arr (numOps + 1) (Function.update code numOps op)
      { mem := writeBitsAt e.streamBase (e.outOff + numOps * (2 + 2 * e.slotBits))
          (2 + 2 * e.slotBits) e.w t.mem op
        frontier := t.frontier } := by
  obtain ⟨hwf, hfr, hbuf, hout, hdisj⟩ := hm
  refine ⟨hwf.writeBitsAt hv.codeBits_le_w op,
    hfr, fun i hi => ?_, fun j hj => ?_, fun bp len hdb hdo => ?_⟩
  · rw [← hbuf i hi]
    exact readBitsAt_writeBitsAt_of_disjoint hv.w_pos
      (hv.buf_disj_out_entry hi hno).symm t.mem op
  · by_cases hjn : j = numOps
    · subst hjn
      rw [Function.update_self]
      exact readBitsAt_writeBitsAt_self _ _ _ _ _ hop
    · rw [Function.update_of_ne hjn, ← hout j (by omega)]
      exact readBitsAt_writeBitsAt_of_disjoint hv.w_pos
        (bitSlot_disjoint (Ne.symm hjn) (off := e.outOff) (width := 2 + 2 * e.slotBits)) t.mem op
  · rw [← hdisj bp len hdb hdo]
    exact readBitsAt_writeBitsAt_of_disjoint hv.w_pos
      (bitSlot_outside_disjoint hno hdo) t.mem op

private def RelocStateInv (e : RelocEmitEnv) (target : ℕ → ℕ) (s₀ : Memory.State)
    (st : (ℕ → ℕ) × ℕ × (ℕ → ℕ)) (t : Memory.State) : Prop :=
  RelocMemInv e s₀ st.1 st.2.1 st.2.2 t ∧ RelocInv ℕ e.nLeaf target st ∧
  st.2.1 + 2 * (activeRelocSet e.nLeaf st.1).card ≤ 2 * e.nLeaf

private theorem relocPhase1Step_write_framedTriple {tb numOps : ℕ} {e : RelocEmitEnv}
    {target arr code : ℕ → ℕ} {s₀ t : Memory.State}
    (hv : e.Valid tb s₀.frontier) (hdom : ∀ dst < e.nLeaf, target dst ≤ e.nLeaf)
    (hm : RelocMemInv e s₀ arr numOps code t)
    (hrinv : RelocInv ℕ e.nLeaf target (arr, numOps, code))
    (hpot : numOps + 2 * (activeRelocSet e.nLeaf arr).card ≤ 2 * e.nLeaf)
    (h1 : ((findLeafDstStepPure e.nLeaf arr)^[e.nLeaf] (0, 0, 0, 0)).2.1 = 1)
    (hno_lt : numOps < 2 * e.nLeaf)
    (hdst_lt : ((findLeafDstStepPure e.nLeaf arr)^[e.nLeaf] (0, 0, 0, 0)).2.2.1 < e.nLeaf)
    (harr_dst : arr ((findLeafDstStepPure e.nLeaf arr)^[e.nLeaf] (0, 0, 0, 0)).2.2.1 =
      1 + ((findLeafDstStepPure e.nLeaf arr)^[e.nLeaf] (0, 0, 0, 0)).2.2.2) :
    let res := ((findLeafDstStepPure e.nLeaf arr)^[e.nLeaf] (0, 0, 0, 0)).2
    let st' := relocPhase1StepPure e.nLeaf (arr, numOps, code)
    Memory.FramedTriple e.w t (do
      writeBitsAtGenProg (⟨e.streamBase, e.bufOff + res.2.1 * e.slotBits, e.slotBits, e.w⟩, 0)
      writeBitsAtGenProg (⟨e.streamBase, e.outOff + numOps * (2 + 2 * e.slotBits),
        2 + 2 * e.slotBits, e.w⟩, 0 + 4 * (res.2.2 + e.nLeaf * res.2.1))
      pure (numOps + 1)) 8 (Set.Ico e.streamBase (e.streamBase + packedWords tb 1 e.w))
      fun r t' => r = st'.2.1 ∧ RelocStateInv e target s₀ st' t' := by
  intro res st'
  have ⟨hwf, hfr, _, _, _⟩ := hm
  have hv_t : e.Valid tb t.frontier := hfr.symm ▸ hv
  have hsrc_lt : res.2.2 < e.nLeaf := by
    have harr_eq : arr res.2.1 = 1 + res.2.2 := harr_dst
    have hnz : arr res.2.1 ≠ 0 := by omega
    have := hrinv.1 res.2.1 hdst_lt hnz
    have := hdom res.2.1 hdst_lt
    omega
  have hop_lt := (encodeRelocOp_lt (op := 0) (by omega) hsrc_lt hdst_lt).trans_le
    (four_nLeaf_sq_le hv)
  have hw1 := writeBitsAtGenProg_framedTriple (w := e.w) rfl hv.slotBits_le_w
    (hv_t.buf_bit_lt hdst_lt) hwf hv_t.frontier_le
    (a := ⟨e.streamBase, e.bufOff + res.2.1 * e.slotBits, e.slotBits, e.w⟩) (val := 0)
  have hu1 := relocMemInv_update_buf hv hdst_lt hno_lt.le hm
  have hw2 := writeBitsAtGenProg_framedTriple (w := e.w) rfl hv.codeBits_le_w
    (hv.out_bit_lt hno_lt) hu1.1 (hu1.2.1.symm ▸ hv.frontier_le)
    (a := ⟨e.streamBase, e.outOff + numOps * (2 + 2 * e.slotBits), 2 + 2 * e.slotBits, e.w⟩)
    (val := 0 + 4 * (res.2.2 + e.nLeaf * res.2.1))
  have hu2 := relocMemInv_update_out hv hno_lt hop_lt hu1
  dsimp only [encodeRelocOp] at hu2
  have hstep := relocPhase1StepPure_inv hdom (2 * e.nLeaf) (arr, numOps, code) hrinv hpot
  dsimp only [st'] at hstep ⊢
  unfold relocPhase1StepPure at hstep ⊢
  dsimp only at hstep ⊢
  rw [ite_eq_left h1] at hstep ⊢
  refine Memory.FramedTriple.call (c₂ := 4) hw1 Set.Subset.rfl fun _ t2 ht2 _ => ?_
  subst ht2
  exact Memory.FramedTriple.call (c₂ := 0) hw2 Set.Subset.rfl fun _ _ ht3 _ =>
    Memory.FramedTriple.pure (ht3 ▸ ⟨rfl, hu2, hstep.1, hstep.2.1⟩)

private theorem relocPhase1StepProg_framedTriple {tb : ℕ} {e : RelocEmitEnv} {target : ℕ → ℕ}
    {s₀ t : Memory.State} {st : (ℕ → ℕ) × ℕ × (ℕ → ℕ)}
    (hv : e.Valid tb s₀.frontier) (hdom : ∀ dst < e.nLeaf, target dst ≤ e.nLeaf)
    (hinv : RelocStateInv e target s₀ st t) :
    let st' := relocPhase1StepPure e.nLeaf st
    RelocPhase1StepPre e.w (e, st.2.1) t ∧
    Memory.FramedTriple e.w t (relocPhase1StepProg (e, st.2.1)) ((2 + 2 * e.nLeaf) * e.nLeaf + 10)
      (Set.Ico e.streamBase (e.streamBase + packedWords tb 1 e.w)) fun r t' =>
      r = st'.2.1 ∧ RelocStateInv e target s₀ st' t' := by
  intro st'
  rcases st with ⟨arr, numOps, code⟩
  obtain ⟨hm, hrinv, hpot⟩ := hinv
  have ⟨hwf, hfr, hbuf, _⟩ := hm
  have hv_t : e.Valid tb t.frontier := hfr.symm ▸ hv
  have hrd0 := readBitsAtGenProg_framedTriple (w := e.w) rfl hv.w_pos hv.buf_pos_lt_tb
    hv_t.frontier_le (a := ⟨e.streamBase, e.bufOff, 1, e.w⟩) (s := t)
  have hfl := (findLeafDstProg_framedTriple hv_t).2
  set arr_t := fun i => readBitsAt e.streamBase (e.bufOff + i * e.slotBits) e.slotBits e.w t.mem
  have hcongr : ((findLeafDstStepPure e.nLeaf arr_t)^[e.nLeaf] (0, 0, 0, 0)).2 =
      ((findLeafDstStepPure e.nLeaf arr)^[e.nLeaf] (0, 0, 0, 0)).2 :=
    congrArg Prod.snd (findLeafDstPure_congr (fun i hi => hbuf i hi) e.nLeaf le_rfl)
  set res := ((findLeafDstStepPure e.nLeaf arr)^[e.nLeaf] (0, 0, 0, 0)).2
  have hspec := findLeafDstPure_spec e.nLeaf arr
  change (res.1 = 0 ∧ _) ∨ (res.1 = 1 ∧ res.2.1 < e.nLeaf ∧ arr res.2.1 = 1 + res.2.2 ∧ _) at hspec
  dsimp only at hpot ⊢
  have hact : res.1 = 1 → numOps < 2 * e.nLeaf ∧ arr_t res.2.1 - 1 < e.nLeaf := by
    intro hr1
    rcases hspec with ⟨hf0, _⟩ | ⟨_, hdst_lt, harr_dst, _⟩
    · exact absurd (hf0.symm.trans hr1) (by omega)
    · have hpos : 1 ≤ (activeRelocSet e.nLeaf arr).card :=
        activeRelocSet_card_pos hdst_lt (by omega)
      have := hrinv.1 res.2.1 hdst_lt (by omega)
      have := hdom res.2.1 hdst_lt
      rw [show arr_t res.2.1 = arr res.2.1 from hbuf res.2.1 hdst_lt]
      exact ⟨by omega, by omega⟩
  refine ⟨⟨tb, rfl, hv_t, hwf, by omega, fun hr1 => ?_⟩, ?_⟩
  · have hpair := hact (hcongr.symm ▸ hr1)
    dsimp only [arr_t, res] at hpair
    rwa [hcongr]
  unfold relocPhase1StepProg st' relocPhase1StepPure
  simp only [pure_bind]
  refine Memory.FramedTriple.mono (c := 2 + ((2 + 2 * e.nLeaf) * e.nLeaf + max 8 0))
    ?_ (by omega) fun _ _ => id
  refine Memory.FramedTriple.call hrd0 (Set.empty_subset _) fun _ t0 ⟨_, ht0⟩ _ => ?_
  subst ht0
  refine Memory.FramedTriple.call hfl (Set.empty_subset _) fun r1 t1 ⟨hr1, ht1⟩ _ => ?_
  subst ht1
  rw [hr1, hcongr]
  refine Memory.FramedTriple.ite_max (c₁ := 8) (c₂ := 0) (fun h1 => ?_) fun hne => ?_
  · rcases hspec with ⟨hf0, _⟩ | ⟨_, hdst_lt, harr_dst, _⟩
    · exact absurd (hf0.symm.trans h1) (by omega)
    · exact relocPhase1Step_write_framedTriple hv hdom hm hrinv hpot h1 (hact h1).1 hdst_lt
        harr_dst
  · rw [ite_eq_right hne]
    exact Memory.FramedTriple.pure ⟨rfl, hm, hrinv, hpot⟩

/-- Word-RAM loop body checking whether slot `b` in `e.bufOff` is nonzero. -/
@[expose] def findFirstNzBodyProg : (RelocEmitEnv × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((e, b), found, bestB) => do
    let val ← readBitsAtGenProg ⟨e.streamBase, e.bufOff + b * e.slotBits, e.slotBits, e.w⟩
    if found = 1 then pure (1, bestB)
    else if val = 0 then pure (0, bestB) else pure (1, b)

private def FindFirstNzBodyPre (w : ℕ) : (RelocEmitEnv × ℕ) × (ℕ × ℕ) → Memory.State → Prop
  | ((e, b), found, bb), s =>
    ∃ tb, e.w = w ∧ e.Valid tb s.frontier ∧ b < e.nLeaf ∧ found ≤ 1 ∧ Fits w bb

private theorem realizes_findFirstNzBody :
    Realizes .exact findFirstNzBodyProg WordEncoding.encode WordEncoding.encode
      FindFirstNzBodyPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen]
  all_goals
    rcases d with ⟨⟨e, b⟩, found, bb⟩
    obtain ⟨tb, hew, hv, hb, hf, hbb⟩ := h
    subst hew
    obtain ⟨_, hn_w, _, htb, hn1, hs1, _, hfr⟩ := hv.step_bounds
    have := hv.buf_bit_lt hb
    have := Nat.lt_two_pow_self (n := e.w)
    dsimp only [BitAccessPre, Fits] at *
    first | exact ⟨tb, rfl, hv.w_pos, hv.slotBits_le_w, hv.buf_bit_lt hb, hfr⟩ | omega

/-- Word-RAM program finding the first nonzero slot in `e.bufOff`. -/
@[expose] def findFirstNzProg (e : RelocEmitEnv) : Memory.Prog (ℕ × ℕ) :=
  forRangeFoldProg findFirstNzBodyProg e e.nLeaf (0, 0)

private theorem findFirstNzProg_framedTriple {tb : ℕ} {e : RelocEmitEnv} {s : Memory.State}
    (hv : e.Valid tb s.frontier) :
    let arr := fun i => readBitsAt e.streamBase (e.bufOff + i * e.slotBits) e.slotBits e.w s.mem
    forRangeFoldSafe findFirstNzBodyProg FindFirstNzBodyPre e.w e e.nLeaf (0, 0) s ∧
    Memory.FramedTriple e.w s (findFirstNzProg e) (2 * e.nLeaf) ∅ fun r t =>
      r = ((findFirstNzStepPure arr)^[e.nLeaf] (0, 0, 0)).2 ∧ t = s := by
  intro arr
  exact forRangeFoldProg_framed (w := e.w) (s := s) (body := findFirstNzBodyProg)
    (bodySafe := FindFirstNzBodyPre) (env := e) (n := e.nLeaf) (init := (0, 0)) (c := 2) (S := ∅)
    (fun k st t => st = ((findFirstNzStepPure arr)^[k] (0, 0, 0)).2 ∧ t = s ∧
      st.1 ≤ 1 ∧ Fits e.w st.2)
    ⟨rfl, rfl, by decide, Nat.two_pow_pos _⟩
    (fun k hk st t ⟨hst, hte, hf, hbb⟩ _ => by
      subst hte hst
      have hk_eq : ((findFirstNzStepPure arr)^[k] (0, 0, 0)).1 = k :=
        (findFirstNzStepPure_inv arr k).1
      rw [Function.iterate_succ_apply']
      rcases hcur_eq : (findFirstNzStepPure arr)^[k] (0, 0, 0) with ⟨b, found, bb⟩
      rw [hcur_eq] at hk_eq hf hbb
      dsimp only at hk_eq hf hbb ⊢
      subst hk_eq
      have hrd := readBitsAtGenProg_framedTriple (w := e.w) rfl hv.w_pos (hv.buf_bit_lt hk)
        hv.frontier_le (a := ⟨e.streamBase, e.bufOff + b * e.slotBits, e.slotBits, e.w⟩)
      refine ⟨⟨tb, rfl, hv, hk, hf, hbb⟩, ?_⟩
      unfold findFirstNzBodyProg
      dsimp only [findFirstNzStepPure]
      refine Memory.FramedTriple.call (c₂ := 0) hrd (Set.empty_subset _)
        fun val t1 ⟨hval, ht1⟩ _ => ?_
      subst hval
      rcases ht1.symm with rfl
      by_cases h1 : found = 1
      · rw [ite_eq_left h1]
        exact Memory.FramedTriple.pure (by simp [h1, hbb])
      · rw [ite_eq_right h1]
        by_cases h2 :
            readBitsAt e.streamBase (e.bufOff + b * e.slotBits) e.slotBits e.w t.mem = 0
        · rw [ite_eq_left h2]
          exact Memory.FramedTriple.pure (by simp [arr, h1, h2, hbb])
        · rw [ite_eq_right h2]
          have hb_fits : Fits e.w b := hk.trans hv.nLeaf_lt_w
          exact Memory.FramedTriple.pure (by simp [arr, h1, h2, hb_fits]))
    fun _ _ ⟨hst, hte, _⟩ _ => ⟨hst, hte⟩

private theorem realizes_findFirstNzProg :
    Realizes .exact findFirstNzProg WordEncoding.encode WordEncoding.encode
      (fun w e s => ∃ tb, e.w = w ∧ e.Valid tb s.frontier) (fun _ _ => 0) := by
  have hloop := realizes_forRangeFoldProg realizes_findFirstNzBody fun _ _ => by
    dsimp only [findFirstNzBodyProg]
    rw [memoryCost_bind', memoryCost_readBitsAtGenProg]
    omega
  unfold findFirstNzProg
  realize [hloop]
  clear hwords
  obtain ⟨tb, hew, hv⟩ := h
  subst hew
  exact (findFirstNzProg_framedTriple hv).1

/-- Word-RAM program executing one step of cycle tracing from `start` in Phase 2. -/
@[expose] def traceCycleStepProg :
    (RelocEmitEnv × ℕ) × ((ℕ × ℕ) × ℕ) → Memory.Prog ((ℕ × ℕ) × ℕ)
  | ((e, start), (done, cur), curOps) => do
    let _ ← readBitsAtGenProg ⟨e.streamBase, e.bufOff, 1, e.w⟩
    if done = 1 then pure ((1, cur), curOps)
    else do
      let sv ← readBitsAtGenProg ⟨e.streamBase, e.bufOff + cur * e.slotBits, e.slotBits, e.w⟩
      writeBitsAtGenProg (⟨e.streamBase, e.bufOff + cur * e.slotBits, e.slotBits, e.w⟩, 0)
      let s ← pure (sv - 1)
      if s = start then do
        writeBitsAtGenProg
          (⟨e.streamBase, e.outOff + curOps * (2 + 2 * e.slotBits),
            2 + 2 * e.slotBits, e.w⟩, 2 + 4 * (0 + e.nLeaf * cur))
        pure ((1, cur), curOps + 1)
      else do
        writeBitsAtGenProg
          (⟨e.streamBase, e.outOff + curOps * (2 + 2 * e.slotBits),
            2 + 2 * e.slotBits, e.w⟩, 0 + 4 * (s + e.nLeaf * cur))
        pure ((0, s), curOps + 1)

private def TraceCycleStepPre (w : ℕ) :
    (RelocEmitEnv × ℕ) × ((ℕ × ℕ) × ℕ) → Memory.State → Prop
  | ((e, start), (done, cur), curOps), s =>
    ∃ tb, e.w = w ∧ e.Valid tb s.frontier ∧ cur < e.nLeaf ∧ curOps ≤ 2 * e.nLeaf ∧
      (done = 1 ∨ Memory.WellFormed w s ∧ start < e.nLeaf ∧ curOps < 2 * e.nLeaf ∧
        0 < readBitsAt e.streamBase (e.bufOff + cur * e.slotBits) e.slotBits w s.mem ∧
        readBitsAt e.streamBase (e.bufOff + cur * e.slotBits) e.slotBits w s.mem ≤ e.nLeaf)

private theorem traceCycleStep_goals {w start done cur curOps : ℕ} {e : RelocEmitEnv}
    {s : Memory.State}
    (h : TraceCycleStepPre w ((e, start), (done, cur), curOps) s) :
    let sv := readBitsAt e.streamBase (e.bufOff + cur * e.slotBits) e.slotBits e.w s.mem
    e.w = w ∧ BitAccessPre w ⟨e.streamBase, e.bufOff, 1, e.w⟩ s ∧ Fits w 1 ∧
    (done ≠ 1 →
      BitAccessPre w ⟨e.streamBase, e.bufOff + cur * e.slotBits, e.slotBits, e.w⟩ s ∧
      BitAccessPre w ⟨e.streamBase, e.outOff + curOps * (2 + 2 * e.slotBits),
        2 + 2 * e.slotBits, e.w⟩ s ∧
      1 ≤ sv ∧ Fits w (e.bufOff + cur * e.slotBits) ∧
      Fits w (e.outOff + curOps * (2 + 2 * e.slotBits)) ∧
      Fits w (2 + 4 * (0 + e.nLeaf * cur)) ∧ Fits w (0 + 4 * (sv - 1 + e.nLeaf * cur)) ∧
      Fits w (2 + 2 * e.slotBits) ∧ Fits w (curOps + 1) ∧ Fits w 4) := by
  obtain ⟨tb, hew, hv, hcur, hops_le, hd⟩ := h; subst hew
  obtain ⟨h2n, hn_w, hcw, _, hn1, hs1, hbd0, hfr⟩ := hv.step_bounds
  have := Nat.lt_two_pow_self (n := e.w)
  refine ⟨rfl, ⟨tb, rfl, hv.w_pos, show 1 ≤ e.w by omega, hbd0, hfr⟩, by unfold Fits; omega,
    fun hne => ?_⟩
  rcases hd with rfl | ⟨hwf, hst, hops, hpos, hle⟩
  · exact absurd rfl hne
  · have hpow := Nat.pow_le_pow_right two_pos hcw
    have hlt2 := ((encodeRelocOp_lt (n' := e.nLeaf) (op := 2) (src := 0) (dst := cur)
      (by omega) hv.nLeaf_pos hcur).trans_le (four_nLeaf_sq_le hv)).trans_le hpow
    have hlt0 := ((encodeRelocOp_lt (n' := e.nLeaf) (op := 0)
      (src := readBitsAt e.streamBase (e.bufOff + cur * e.slotBits) e.slotBits e.w s.mem - 1)
      (dst := cur) (by omega) (by omega) hcur).trans_le (four_nLeaf_sq_le hv)).trans_le hpow
    have := hv.buf_bit_lt hcur; have := hv.out_bit_lt hops
    refine ⟨⟨tb, rfl, hv.w_pos, hv.slotBits_le_w, hv.buf_bit_lt hcur, hfr⟩,
      ⟨tb, rfl, hv.w_pos, hcw, hv.out_bit_lt hops, hfr⟩, ?_⟩
    dsimp only [Fits, encodeRelocOp] at *
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem realizes_traceCycleStep :
    Realizes .exact traceCycleStepProg WordEncoding.encode WordEncoding.encode
      TraceCycleStepPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_writeBitsAtGen]
  all_goals (
    rcases d with ⟨⟨e, start⟩, ⟨done, cur⟩, curOps⟩
    obtain ⟨hew, hba0, h1, hact⟩ := traceCycleStep_goals h
    subst hew; clear h
    try repeat rw [clientState_readBitsAtGenProg]
    try repeat rw [clientResult_readBitsAtGenProg]
    try repeat rw [clientState_writeBitsAtGenProg]
    first
    | exact hba0 | exact h1
    | (obtain ⟨hbab, hbao, hpos, hfb, hfo, hfv2, hfv0, hf2, hfn, hf4⟩ := hact ‹done ≠ 1›
       dsimp only [Fits] at hfb hfo hfv2 hfv0 hf2 hfn hf4 ⊢
       first | exact hbab | exact hbao | omega))

/-- Word-RAM loop iterating `traceCycleStepProg` up to `fuel` times. -/
@[expose] def traceCycleLoopProg :
    ((RelocEmitEnv × ℕ) × ((ℕ × ℕ) × ℕ)) × ℕ → Memory.Prog ((ℕ × ℕ) × ℕ)
  | ((ed, st), fuel) => iterate traceCycleStepProg ed fuel st

private theorem realizes_traceCycleLoop :
    Realizes .exact traceCycleLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((ed, st), fuel) s =>
        iterationSafe traceCycleStepProg TraceCycleStepPre w ed fuel st s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_traceCycleStep fun _ _ => by
    dsimp only [traceCycleStepProg]
    rw [memoryCost_bind', memoryCost_readBitsAtGenProg]
    omega

/-- Word-RAM program executing one Phase 2 cycle-decomposition step on `e`. -/
@[expose] def relocPhase2StepProg : RelocEmitEnv × ℕ → Memory.Prog ℕ
  | (e, numOps) => do
    let _ ← readBitsAtGenProg ⟨e.streamBase, e.bufOff, 1, e.w⟩
    let res ← findFirstNzProg e
    if res.1 = 1 then do
      let start ← pure res.2
      writeBitsAtGenProg
        (⟨e.streamBase, e.outOff + numOps * (2 + 2 * e.slotBits),
          2 + 2 * e.slotBits, e.w⟩, 1 + 4 * (start + e.nLeaf * 0))
      let out ← traceCycleLoopProg (((e, start), (0, start), numOps + 1), e.nLeaf)
      pure out.2
    else pure numOps

/-- Word-RAM loop iterating `relocPhase2StepProg` up to `fuel` times. -/
@[expose] def relocPhase2LoopProg : (RelocEmitEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((e, n0), fuel) => iterate relocPhase2StepProg e fuel n0

/-- Width-free Word-RAM program compiling `target` stored at `e.bufOff` into relocation
micro-instructions at `e.outOff`, returning `numOps ≤ 2 * e.nLeaf`. -/
@[expose] def emitRelocGenProg (e : RelocEmitEnv) : Memory.Prog ℕ := do
  let n1 ← relocPhase1LoopProg ((e, 0), e.nLeaf)
  relocPhase2LoopProg ((e, n1), e.nLeaf)

/-- Precondition for `emitRelocGenProg` at word width `w`. -/
@[expose] def RelocEmitPre (w : ℕ) (e : RelocEmitEnv) (s : Memory.State) : Prop :=
  ∃ (totalBits : ℕ) (target : ℕ → ℕ),
    e.w = w ∧ e.Valid totalBits s.frontier ∧ Memory.WellFormed w s ∧
    (∀ dst < e.nLeaf, readBitsAt e.streamBase (e.bufOff + dst * e.slotBits) e.slotBits w s.mem =
      target dst) ∧ (∀ dst < e.nLeaf, target dst ≤ e.nLeaf)

private theorem relocPhase1LoopProg_framedTriple {tb : ℕ} {e : RelocEmitEnv} {target : ℕ → ℕ}
    {s₀ : Memory.State} (hv : e.Valid tb s₀.frontier)
    (hwf : Memory.WellFormed e.w s₀) (hbuf : ∀ dst < e.nLeaf,
      readBitsAt e.streamBase (e.bufOff + dst * e.slotBits) e.slotBits e.w s₀.mem = target dst)
    (hdom : ∀ dst < e.nLeaf, target dst ≤ e.nLeaf) :
    let st₁ := (relocPhase1StepPure e.nLeaf)^[e.nLeaf] (target, 0, fun _ => 0)
    iterationSafe relocPhase1StepProg RelocPhase1StepPre e.w e e.nLeaf 0 s₀ ∧
    Memory.FramedTriple e.w s₀ (relocPhase1LoopProg ((e, 0), e.nLeaf))
      (((2 + 2 * e.nLeaf) * e.nLeaf + 10) * e.nLeaf)
      (Set.Ico e.streamBase (e.streamBase + packedWords tb 1 e.w)) fun n1 t₁ =>
      n1 = st₁.2.1 ∧ RelocStateInv e target s₀ st₁ t₁ := by
  have hinv₀ : RelocStateInv e target s₀ (target, 0, fun _ => 0) s₀ :=
    ⟨⟨hwf, rfl, hbuf, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩,
      relocInv_init ℕ e.nLeaf target, activeRelocSet_two_card_le e.nLeaf target⟩
  exact Memory.FramedTriple.iterate (w := e.w) (s := s₀) (body := relocPhase1StepProg)
    (safe := RelocPhase1StepPre) (d := e) (n := e.nLeaf) (a₀ := 0)
    (c := (2 + 2 * e.nLeaf) * e.nLeaf + 10)
    (S := Set.Ico e.streamBase (e.streamBase + packedWords tb 1 e.w))
    (fun k r t =>
      r = ((relocPhase1StepPure e.nLeaf)^[k] (target, 0, fun _ => 0)).2.1 ∧
      RelocStateInv e target s₀ ((relocPhase1StepPure e.nLeaf)^[k] (target, 0, fun _ => 0)) t)
    ⟨rfl, hinv₀⟩
    (fun k _ r t ⟨hr, hinv⟩ _ => by
      subst hr
      rw [Function.iterate_succ_apply']
      exact relocPhase1StepProg_framedTriple hv hdom hinv)
    (fun r t h _ => h)

private theorem findFirstNzPure_congr {n' : ℕ} {a₁ a₂ : ℕ → ℕ}
    (heq : ∀ i < n', a₁ i = a₂ i) :
    ∀ k ≤ n', (findFirstNzStepPure a₁)^[k] (0, 0, 0) = (findFirstNzStepPure a₂)^[k] (0, 0, 0)
  | 0, _ => rfl
  | k + 1, hk => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      findFirstNzPure_congr heq k (by omega)]
    have hk1 := (findFirstNzStepPure_inv a₂ k).1
    dsimp only [findFirstNzStepPure]
    rw [hk1, heq k (by omega)]

private theorem traceCycleStepProg_ft_active {tb start done cur curOps sv : ℕ}
    {e : RelocEmitEnv} {t : Memory.State} (hv : e.Valid tb t.frontier)
    (hwf : Memory.WellFormed e.w t) (hcur : cur < e.nLeaf) (hops : curOps < 2 * e.nLeaf)
    (hd1 : done ≠ 1)
    (hsv : readBitsAt e.streamBase (e.bufOff + cur * e.slotBits) e.slotBits e.w t.mem = sv) :
    let m1 := writeBitsAt e.streamBase (e.bufOff + cur * e.slotBits) e.slotBits e.w t.mem 0
    let op := if sv - 1 = start then encodeRelocOp e.nLeaf 2 0 cur
      else encodeRelocOp e.nLeaf 0 (sv - 1) cur
    let m2 := writeBitsAt e.streamBase (e.outOff + curOps * (2 + 2 * e.slotBits))
      (2 + 2 * e.slotBits) e.w m1 op
    Memory.FramedTriple e.w t (traceCycleStepProg ((e, start), (done, cur), curOps)) 12
      (Set.Ico e.streamBase (e.streamBase + packedWords tb 1 e.w)) fun r t' =>
      t' = { mem := m2, frontier := t.frontier } ∧
      r = if sv - 1 = start then ((1, cur), curOps + 1) else ((0, sv - 1), curOps + 1) := by
  have hrd0 := readBitsAtGenProg_framedTriple (w := e.w) rfl hv.w_pos hv.buf_pos_lt_tb
    hv.frontier_le (a := ⟨e.streamBase, e.bufOff, 1, e.w⟩) (s := t)
  have hrd := readBitsAtGenProg_framedTriple (w := e.w) rfl hv.w_pos (hv.buf_bit_lt hcur)
    hv.frontier_le (a := ⟨e.streamBase, e.bufOff + cur * e.slotBits, e.slotBits, e.w⟩) (s := t)
  have hw1 := writeBitsAtGenProg_framedTriple (w := e.w) rfl hv.slotBits_le_w (hv.buf_bit_lt hcur)
    hwf hv.frontier_le (a := ⟨e.streamBase, e.bufOff + cur * e.slotBits, e.slotBits, e.w⟩)
    (val := 0)
  have hwf1 : Memory.WellFormed e.w
      { mem := writeBitsAt e.streamBase (e.bufOff + cur * e.slotBits) e.slotBits e.w t.mem 0
        frontier := t.frontier } :=
    hwf.writeBitsAt hv.slotBits_le_w 0
  have hw2 (v : ℕ) := writeBitsAtGenProg_framedTriple (w := e.w) rfl hv.codeBits_le_w
    (hv.out_bit_lt hops) hwf1 hv.frontier_le
    (a := ⟨e.streamBase, e.outOff + curOps * (2 + 2 * e.slotBits), 2 + 2 * e.slotBits, e.w⟩)
    (val := v)
  unfold traceCycleStepProg
  dsimp only [encodeRelocOp]
  rw [ite_eq_right hd1]
  simp only [pure_bind]
  refine Memory.FramedTriple.mono (c := 2 + (2 + (4 + max 4 4))) ?_ (by omega) fun _ _ => id
  refine Memory.FramedTriple.call hrd0 (Set.empty_subset _) fun _ t0 ⟨_, ht0⟩ _ => ?_
  rcases ht0.symm with rfl
  refine Memory.FramedTriple.call hrd (Set.empty_subset _) fun rv t1 ⟨hrv, ht1⟩ _ => ?_
  subst hrv
  rcases ht1.symm with rfl
  refine Memory.FramedTriple.call hw1 Set.Subset.rfl fun _ t2 ht2 _ => ?_
  subst ht2
  refine Memory.FramedTriple.ite_max (c₁ := 4) (c₂ := 4) (fun h2 => ?_) fun hne => ?_
  · dsimp only at h2
    rw [hsv] at h2
    simp only [h2, ↓reduceIte]
    exact Memory.FramedTriple.call (c₂ := 0) (hw2 _) Set.Subset.rfl fun _ _ ht3 _ =>
      Memory.FramedTriple.pure ⟨ht3, rfl⟩
  · dsimp only at hne
    rw [hsv] at hne
    simp only [hne, ↓reduceIte]
    exact Memory.FramedTriple.call (c₂ := 0) (hw2 _) Set.Subset.rfl fun _ _ ht3 _ => by
      dsimp only at ht3
      rw [hsv] at ht3 ⊢
      exact Memory.FramedTriple.pure ⟨ht3, rfl⟩

private theorem traceCycleStepProg_framedTriple {tb start : ℕ} {e : RelocEmitEnv}
    {arr₀ target : ℕ → ℕ} {s₀ t : Memory.State} {st : ((ℕ × ℕ) × (ℕ → ℕ)) × ℕ × (ℕ → ℕ)}
    (hv : e.Valid tb s₀.frontier)
    (hstart : start < e.nLeaf) (hm : RelocMemInv e s₀ st.1.2 st.2.1 st.2.2 t)
    (hc : CycleInv ℕ e.nLeaf start (2 * e.nLeaf) arr₀ target st) :
    let st' := traceCycleStepPure e.nLeaf start st
    TraceCycleStepPre e.w ((e, start), st.1.1, st.2.1) t ∧
    Memory.FramedTriple e.w t (traceCycleStepProg ((e, start), st.1.1, st.2.1)) 12
      (Set.Ico e.streamBase (e.streamBase + packedWords tb 1 e.w)) fun r t' =>
      r = (st'.1.1, st'.2.1) ∧ RelocMemInv e s₀ st'.1.2 st'.2.1 st'.2.2 t' ∧
      CycleInv ℕ e.nLeaf start (2 * e.nLeaf) arr₀ target st' := by
  rcases st with ⟨⟨⟨done, cur⟩, arr⟩, curOps, code⟩
  have ⟨hwf, hfr, hbuf, hout, _⟩ := hm
  have hv_t : e.Valid tb t.frontier := hfr.symm ▸ hv
  have hrd0 := readBitsAtGenProg_framedTriple (w := e.w) rfl hv.w_pos hv.buf_pos_lt_tb
    hv_t.frontier_le (a := ⟨e.streamBase, e.bufOff, 1, e.w⟩) (s := t)
  have ⟨_, hcur_c, hops_c, _, _, hdom₀, _, hsub, _, _, hd0, _, _⟩ := hc
  by_cases hd1 : done = 1
  · subst hd1
    refine ⟨⟨tb, rfl, hv_t, hcur_c, hops_c, Or.inl rfl⟩, ?_⟩
    unfold traceCycleStepProg traceCycleStepPure
    dsimp only
    rw [ite_eq_left rfl, ite_eq_left rfl]
    exact Memory.FramedTriple.call (c₂ := 10) hrd0 (Set.empty_subset _) fun _ _ ⟨_, rfl⟩ _ =>
      Memory.FramedTriple.pure ⟨rfl, hm, hc⟩
  · have hd0' : done = 0 := hc.1.resolve_right hd1
    obtain ⟨harr_nz, _, _, _, _, hpot_c⟩ := hd0 hd0'
    have harr_le : arr cur ≤ e.nLeaf :=
      (hsub cur hcur_c harr_nz).symm ▸ hdom₀ cur hcur_c (hsub cur hcur_c harr_nz ▸ harr_nz)
    have hcard_pos : 1 ≤ (activeRelocSet e.nLeaf arr).card :=
      activeRelocSet_card_pos hcur_c harr_nz
    have hops : curOps < 2 * e.nLeaf := by omega
    refine ⟨⟨tb, rfl, hv_t, hcur_c, hops.le, Or.inr ⟨hwf, hstart, hops,
      hbuf cur hcur_c ▸ Nat.pos_of_ne_zero harr_nz, hbuf cur hcur_c ▸ harr_le⟩⟩, ?_⟩
    have hu1 := relocMemInv_update_buf hv hcur_c hops.le hm
    have hu2 (op src : ℕ) (hop : op < 4) (hs : src < e.nLeaf) :=
      relocMemInv_update_out hv hops
        ((encodeRelocOp_lt hop hs hcur_c).trans_le (four_nLeaf_sq_le hv)) hu1
    have hc_next := (traceCycleStepPure_inv (((done, cur), arr), curOps, code) hc).1
    refine (traceCycleStepProg_ft_active hv_t hwf hcur_c hops hd1 (hbuf cur hcur_c)).mono le_rfl
      fun _ _ ⟨ht3, hr3⟩ => ?_
    subst ht3 hr3
    unfold traceCycleStepPure at hc_next ⊢
    dsimp only at hc_next ⊢
    rw [ite_eq_right hd1] at hc_next ⊢
    by_cases h2 : arr cur - 1 = start
    · simp only [h2, ↓reduceIte] at hc_next ⊢
      exact ⟨trivial, hu2 2 0 (by omega) hv.nLeaf_pos, hc_next⟩
    · simp only [h2, ↓reduceIte] at hc_next ⊢
      exact ⟨trivial, hu2 0 (arr cur - 1) (by omega) (by omega), hc_next⟩

private theorem traceCycleLoopProg_framedTriple {tb start numOps : ℕ} {e : RelocEmitEnv}
    {arr₀ target arr code : ℕ → ℕ} {s₀ t : Memory.State}
    (hv : e.Valid tb s₀.frontier)
    (hstart : start < e.nLeaf) (hm : RelocMemInv e s₀ arr (numOps + 1) code t)
    (hc₀ : CycleInv ℕ e.nLeaf start (2 * e.nLeaf) arr₀ target
      (((0, start), arr), numOps + 1, code)) :
    let stf := (traceCycleStepPure e.nLeaf start)^[e.nLeaf] (((0, start), arr), numOps + 1, code)
    iterationSafe traceCycleStepProg TraceCycleStepPre e.w
      (e, start) e.nLeaf ((0, start), numOps + 1) t ∧
    Memory.FramedTriple e.w t (traceCycleLoopProg (((e, start), (0, start), numOps + 1), e.nLeaf))
      (12 * e.nLeaf) (Set.Ico e.streamBase (e.streamBase + packedWords tb 1 e.w)) fun r t' =>
      r = (stf.1.1, stf.2.1) ∧ RelocMemInv e s₀ stf.1.2 stf.2.1 stf.2.2 t' ∧
      CycleInv ℕ e.nLeaf start (2 * e.nLeaf) arr₀ target stf :=
  Memory.FramedTriple.iterate (w := e.w) (s := t) (body := traceCycleStepProg)
    (safe := TraceCycleStepPre) (d := (e, start)) (n := e.nLeaf) (a₀ := ((0, start), numOps + 1))
    (c := 12) (S := Set.Ico e.streamBase (e.streamBase + packedWords tb 1 e.w))
    (fun k r u =>
      let stk := (traceCycleStepPure e.nLeaf start)^[k] (((0, start), arr), numOps + 1, code)
      r = (stk.1.1, stk.2.1) ∧ RelocMemInv e s₀ stk.1.2 stk.2.1 stk.2.2 u ∧
      CycleInv ℕ e.nLeaf start (2 * e.nLeaf) arr₀ target stk)
    ⟨rfl, hm, hc₀⟩
    (fun k _ r u ⟨hr, hmu, hcu⟩ _ => by
      subst hr
      rw [Function.iterate_succ_apply']
      exact traceCycleStepProg_framedTriple hv hstart hmu hcu)
    (fun r u h _ => h)

private def RelocPhase2StepPre (w : ℕ) : RelocEmitEnv × ℕ → Memory.State → Prop
  | (e, numOps), s =>
    ∃ tb target s₀ arr code,
      e.w = w ∧ e.Valid tb s₀.frontier ∧
      RelocStateInv e target s₀ (arr, numOps, code) s ∧
      (∀ dst < e.nLeaf, arr dst ≠ 0 → ∃ d < e.nLeaf, arr d = 1 + dst)

private theorem relocPhase2Step_active_ft {tb : ℕ} {e : RelocEmitEnv}
    {target arr code : ℕ → ℕ} {numOps : ℕ} {s₀ t : Memory.State}
    (hv : e.Valid tb s₀.frontier)
    (hm : RelocMemInv e s₀ arr numOps code t)
    (hrinv : RelocInv ℕ e.nLeaf target (arr, numOps, code))
    (hall : ∀ dst < e.nLeaf, arr dst ≠ 0 → ∃ d < e.nLeaf, arr d = 1 + dst)
    (hpot : numOps + 2 * (activeRelocSet e.nLeaf arr).card ≤ 2 * e.nLeaf)
    (h1 : ((findFirstNzStepPure arr)^[e.nLeaf] (0, 0, 0)).2.1 = 1) :
    let res := ((findFirstNzStepPure arr)^[e.nLeaf] (0, 0, 0)).2
    let st' := relocPhase2StepPure e.nLeaf (arr, numOps, code)
    Memory.FramedTriple e.w t (do
      writeBitsAtGenProg
        (⟨e.streamBase, e.outOff + numOps * (2 + 2 * e.slotBits), 2 + 2 * e.slotBits, e.w⟩,
          1 + 4 * (res.2 + e.nLeaf * 0))
      let out ← traceCycleLoopProg (((e, res.2), (0, res.2), numOps + 1), e.nLeaf)
      pure out.2) (4 + 12 * e.nLeaf)
      (Set.Ico e.streamBase (e.streamBase + packedWords tb 1 e.w)) fun r t' =>
      r = st'.2.1 ∧ RelocStateInv e target s₀ st' t' ∧
      (∀ dst < e.nLeaf, st'.1 dst ≠ 0 → ∃ d < e.nLeaf, st'.1 d = 1 + dst) := by
  intro res st'
  have ⟨hwf, hfr, _, _, _⟩ := hm
  have hv_t : e.Valid tb t.frontier := hfr.symm ▸ hv
  rcases findFirstNzPure_spec e.nLeaf arr with ⟨hf0, _⟩ | ⟨_, hst_lt, hst_nz⟩
  · exact absurd (hf0.symm.trans h1) (by omega)
  · have hcard_pos : 1 ≤ (activeRelocSet e.nLeaf arr).card :=
      activeRelocSet_card_pos hst_lt hst_nz
    have hno : numOps < 2 * e.nLeaf := by omega
    have hop_lt := (encodeRelocOp_lt (n' := e.nLeaf) (op := 1) (src := res.2) (dst := 0)
      (by omega) hst_lt hv.nLeaf_pos).trans_le (four_nLeaf_sq_le hv)
    have hw1 := writeBitsAtGenProg_framedTriple (w := e.w) rfl hv.codeBits_le_w
      (hv.out_bit_lt hno) hwf hv_t.frontier_le
      (a := ⟨e.streamBase, e.outOff + numOps * (2 + 2 * e.slotBits), 2 + 2 * e.slotBits, e.w⟩)
      (val := 1 + 4 * (res.2 + e.nLeaf * 0))
    have hu1 := relocMemInv_update_out hv hno hop_lt hm
    dsimp only [encodeRelocOp] at hu1
    have hc0 := cycleInv_init hrinv hall hpot hst_lt hst_nz
    have htc := (traceCycleLoopProg_framedTriple hv hst_lt hu1 hc0).2
    have hstep := relocPhase2StepPure_inv (arr, numOps, code) hrinv hall hpot
    unfold relocPhase2StepPure at hstep
    dsimp only at hstep
    rw [h1, ite_eq_left rfl] at hstep
    refine Memory.FramedTriple.call hw1 Set.Subset.rfl fun _ t2 ht2 _ => ?_
    rcases ht2.symm with rfl
    refine Memory.FramedTriple.call (c₂ := 0) htc Set.Subset.rfl
      fun out t' ⟨hr_tc, hm_tc, _⟩ _ => ?_
    exact Memory.FramedTriple.pure (by
      subst hr_tc
      dsimp only [res, st'] at *
      unfold relocPhase2StepPure
      dsimp only
      rw [ite_eq_left h1]
      dsimp only [encodeRelocOp] at hstep ⊢
      exact ⟨rfl, ⟨hm_tc, hstep.1, hstep.2.2.1⟩, hstep.2.1⟩)

private theorem relocPhase2StepProg_framedTriple {tb : ℕ} {e : RelocEmitEnv} {target : ℕ → ℕ}
    {s₀ t : Memory.State} {st : (ℕ → ℕ) × ℕ × (ℕ → ℕ)}
    (hv : e.Valid tb s₀.frontier)
    (hinv : RelocStateInv e target s₀ st t)
    (hall : ∀ dst < e.nLeaf, st.1 dst ≠ 0 → ∃ d < e.nLeaf, st.1 d = 1 + dst) :
    let st' := relocPhase2StepPure e.nLeaf st
    RelocPhase2StepPre e.w (e, st.2.1) t ∧
    Memory.FramedTriple e.w t (relocPhase2StepProg (e, st.2.1)) (14 * e.nLeaf + 6)
      (Set.Ico e.streamBase (e.streamBase + packedWords tb 1 e.w)) fun r t' =>
      r = st'.2.1 ∧ RelocStateInv e target s₀ st' t' ∧
      (∀ dst < e.nLeaf, st'.1 dst ≠ 0 → ∃ d < e.nLeaf, st'.1 d = 1 + dst) := by
  intro st'
  rcases st with ⟨arr, numOps, code⟩
  obtain ⟨hm, hrinv, hpot⟩ := hinv
  have ⟨hwf, hfr, hbuf, hout, _⟩ := hm
  have hv_t : e.Valid tb t.frontier := hfr.symm ▸ hv
  have hrd0 := readBitsAtGenProg_framedTriple (w := e.w) rfl hv.w_pos hv.buf_pos_lt_tb
    hv_t.frontier_le (a := ⟨e.streamBase, e.bufOff, 1, e.w⟩) (s := t)
  dsimp only at hpot ⊢
  refine ⟨⟨tb, target, s₀, arr, code, rfl, hv, ⟨hm, hrinv, hpot⟩, hall⟩, ?_⟩
  have hfn := (findFirstNzProg_framedTriple hv_t).2
  have hcongr : ((findFirstNzStepPure fun i =>
      readBitsAt e.streamBase (e.bufOff + i * e.slotBits) e.slotBits e.w t.mem)^[e.nLeaf]
      (0, 0, 0)).2 = ((findFirstNzStepPure arr)^[e.nLeaf] (0, 0, 0)).2 :=
    congrArg Prod.snd (findFirstNzPure_congr (fun i hi => hbuf i hi) e.nLeaf le_rfl)
  unfold relocPhase2StepProg st' relocPhase2StepPure
  simp only [pure_bind]
  refine Memory.FramedTriple.mono (c := 2 + (2 * e.nLeaf + max (4 + 12 * e.nLeaf) 0))
    ?_ (by omega) fun _ _ => id
  refine Memory.FramedTriple.call hrd0 (Set.empty_subset _) fun _ t0 ⟨_, ht0⟩ _ => ?_
  rcases ht0.symm with rfl
  refine Memory.FramedTriple.call hfn (Set.empty_subset _) fun r1 t1 ⟨hr1, ht1⟩ _ => ?_
  rcases ht1.symm with rfl
  rw [hr1, hcongr]
  refine Memory.FramedTriple.ite_max (c₁ := 4 + 12 * e.nLeaf) (c₂ := 0) (fun h1 => ?_) fun hne => ?_
  · exact relocPhase2Step_active_ft hv hm hrinv hall hpot h1
  · rw [ite_eq_right hne]
    exact Memory.FramedTriple.pure ⟨rfl, ⟨hm, hrinv, hpot⟩, hall⟩

private theorem relocPhase2Step_goals {w numOps : ℕ} {e : RelocEmitEnv} {s : Memory.State}
    (h : RelocPhase2StepPre w (e, numOps) s) :
    let res := (Memory.spec 0).clientResult s (findFirstNzProg e)
    let s2 := (Memory.spec 0).clientState s (findFirstNzProg e)
    let w1Prog := writeBitsAtGenProg
      (⟨e.streamBase, e.outOff + numOps * (2 + 2 * e.slotBits), 2 + 2 * e.slotBits, e.w⟩,
        1 + 4 * (res.2 + e.nLeaf * 0))
    e.w = w ∧ BitAccessPre w ⟨e.streamBase, e.bufOff, 1, e.w⟩ s ∧
    (∃ tb, e.w = w ∧ e.Valid tb s.frontier) ∧ s2 = s ∧ Fits w 1 ∧
    (res.1 = 1 →
      BitAccessPre w ⟨e.streamBase, e.outOff + numOps * (2 + 2 * e.slotBits),
        2 + 2 * e.slotBits, e.w⟩ s ∧
      iterationSafe traceCycleStepProg TraceCycleStepPre w (e, res.2) e.nLeaf
        ((0, res.2), numOps + 1) ((Memory.spec 0).clientState s w1Prog) ∧
      Fits w (e.outOff + numOps * (2 + 2 * e.slotBits)) ∧
      Fits w (1 + 4 * (res.2 + e.nLeaf * 0)) ∧ Fits w (2 + 2 * e.slotBits) ∧
      Fits w (numOps + 1) ∧ Fits w 4) := by
  obtain ⟨tb, target, s₀, arr, code, hew, hv, ⟨hm, hrinv, hpot⟩, hall⟩ := h; subst hew
  have ⟨hwf, hfr, hbuf, _, _⟩ := hm
  have hv_t : e.Valid tb s.frontier := hfr.symm ▸ hv
  obtain ⟨h2n, hn_w, hcw, _, hn1, hs1, hbd0, hfr_le⟩ := hv_t.step_bounds
  obtain ⟨hres_fn, hst_fn⟩ :=
    (framedTriple_iff_realization.mp (findFirstNzProg_framedTriple hv_t).2).2.2.2
  have h1w : 1 ≤ e.w := by omega
  have := Nat.lt_two_pow_self (n := e.w)
  refine ⟨rfl, ⟨tb, rfl, hv.w_pos, h1w, hbd0, hfr_le⟩, ⟨tb, rfl, hv_t⟩, hst_fn,
    by unfold Fits; omega, fun hf => ?_⟩
  rw [hres_fn] at hf ⊢
  set res := ((findFirstNzStepPure (fun i =>
    readBitsAt e.streamBase (e.bufOff + i * e.slotBits) e.slotBits e.w s.mem))^[e.nLeaf]
      (0, 0, 0)).2
  have hcongr := congrArg Prod.snd (findFirstNzPure_congr (fun i hi => hbuf i hi) e.nLeaf le_rfl)
  have hfn_spec := findFirstNzPure_spec e.nLeaf arr
  rw [← hcongr] at hfn_spec
  rcases hfn_spec with ⟨hf0, _⟩ | ⟨hf1, hst_lt, hst_nz⟩
  · exact absurd (hf0.symm.trans hf) (by decide)
  · have hcard_pos : 1 ≤ (activeRelocSet e.nLeaf arr).card := activeRelocSet_card_pos hst_lt hst_nz
    dsimp only at hpot; have hno : numOps < 2 * e.nLeaf := by omega
    have hop_lt := (encodeRelocOp_lt (n' := e.nLeaf) (op := 1) (src := res.2) (dst := 0)
      (by omega) hst_lt hn1).trans_le (four_nLeaf_sq_le hv)
    have hst_w1 := (framedTriple_iff_realization.mp (writeBitsAtGenProg_framedTriple (w := e.w) rfl
      hcw (hv.out_bit_lt hno) hwf hfr_le
      (a := ⟨e.streamBase, e.outOff + numOps * (2 + 2 * e.slotBits), 2 + 2 * e.slotBits, e.w⟩)
      (val := encodeRelocOp e.nLeaf 1 res.2 0))).2.2.2
    have hhop_w := hop_lt.trans_le (Nat.pow_le_pow_right two_pos hcw)
    have := Nat.mul_le_mul_right (2 + 2 * e.slotBits) (by omega : numOps ≤ 2 * e.nLeaf)
    have := hv.out_bd
    refine ⟨⟨tb, rfl, hv.w_pos, hcw, hv.out_bit_lt hno, hfr_le⟩, ?_, ?_⟩
    · rw [show (1 + 4 * (res.2 + e.nLeaf * 0)) = encodeRelocOp e.nLeaf 1 res.2 0 from rfl, hst_w1]
      exact (traceCycleLoopProg_framedTriple hv hst_lt (relocMemInv_update_out hv hno hop_lt hm)
        (cycleInv_init hrinv hall hpot hst_lt hst_nz)).1
    · dsimp only [Fits, encodeRelocOp] at *
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem realizes_relocPhase2Step :
    Realizes .exact relocPhase2StepProg WordEncoding.encode WordEncoding.encode
      RelocPhase2StepPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_findFirstNzProg, realizes_writeBitsAtGen,
    realizes_traceCycleLoop]
  all_goals (
    rcases d with ⟨e, numOps⟩
    obtain ⟨hew, hba0, hfn, hst, h1, hact⟩ := relocPhase2Step_goals h
    subst hew; repeat rw [clientState_readBitsAtGenProg] at *
    rw [hst] at *
    first
    | exact hba0 | exact hfn | exact h1
    | (obtain ⟨hbao, hloop, hfo, hfv, hf2, hfn, hf4⟩ := hact hc
       dsimp only [Fits] at hfo hfv hf2 hfn hf4 ⊢; first | exact hbao | exact hloop | omega))

private theorem relocPhase2LoopProg_framedTriple {tb : ℕ} {e : RelocEmitEnv} {target : ℕ → ℕ}
    {s₀ t : Memory.State} {st : (ℕ → ℕ) × ℕ × (ℕ → ℕ)}
    (hv : e.Valid tb s₀.frontier) (hinv : RelocStateInv e target s₀ st t)
    (hall : ∀ dst < e.nLeaf, st.1 dst ≠ 0 → ∃ d < e.nLeaf, st.1 d = 1 + dst) :
    let stf := (relocPhase2StepPure e.nLeaf)^[e.nLeaf] st
    iterationSafe relocPhase2StepProg RelocPhase2StepPre e.w e e.nLeaf st.2.1 t ∧
    Memory.FramedTriple e.w t (relocPhase2LoopProg ((e, st.2.1), e.nLeaf))
      ((14 * e.nLeaf + 6) * e.nLeaf)
      (Set.Ico e.streamBase (e.streamBase + packedWords tb 1 e.w)) fun n2 t' =>
      n2 = stf.2.1 ∧ RelocStateInv e target s₀ stf t' := by
  intro stf
  exact Memory.FramedTriple.iterate (w := e.w) (s := t) (body := relocPhase2StepProg)
    (safe := RelocPhase2StepPre) (d := e) (n := e.nLeaf) (a₀ := st.2.1)
    (c := 14 * e.nLeaf + 6) (S := Set.Ico e.streamBase (e.streamBase + packedWords tb 1 e.w))
    (Q := fun n2 t' => n2 = stf.2.1 ∧ RelocStateInv e target s₀ stf t')
    (fun k r u =>
      let stk := (relocPhase2StepPure e.nLeaf)^[k] st
      r = stk.2.1 ∧ RelocStateInv e target s₀ stk u ∧
      (∀ dst < e.nLeaf, stk.1 dst ≠ 0 → ∃ d < e.nLeaf, stk.1 d = 1 + dst))
    ⟨rfl, hinv, hall⟩
    (fun k _ r u ⟨hr, hiu, hau⟩ _ => by
      subst hr
      rw [Function.iterate_succ_apply']
      exact relocPhase2StepProg_framedTriple hv hiu hau)
    (fun r u ⟨hr, hiu, _⟩ _ => ⟨hr, hiu⟩)

private theorem realizes_relocPhase2Loop :
    Realizes .exact relocPhase2LoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((e, n0), fuel) s =>
        iterationSafe relocPhase2StepProg RelocPhase2StepPre w e fuel n0 s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_relocPhase2Step
    fun ⟨e, _⟩ s => by
    dsimp only [relocPhase2StepProg]
    rw [memoryCost_bind', memoryCost_readBitsAtGenProg]
    omega

/-- Uniform parameter-free `Realizes .exact` certificate for `emitRelocGenProg`. -/
theorem realizes_emitRelocGen :
    Realizes .exact emitRelocGenProg WordEncoding.encode WordEncoding.encode
      RelocEmitPre (fun _ _ => 0) := by
  realize [realizes_relocPhase1Loop, realizes_relocPhase2Loop]
  · clear hwords
    obtain ⟨tb, target, hew, hv, hwf, hbuf, hdom⟩ := h
    subst hew
    exact (relocPhase1LoopProg_framedTriple hv hwf hbuf hdom).1
  · clear hwords
    obtain ⟨tb, target, hew, hv, hwf, hbuf, hdom⟩ := h
    subst hew
    have hp1 := relocPhase1LoopProg_framedTriple hv hwf hbuf hdom
    have hall1 := (relocPhase1_all_ref ℕ hdom (2 * d.nLeaf)
      (activeRelocSet_two_card_le d.nLeaf target)).2.2
    obtain ⟨hn1, hst1⟩ := (framedTriple_iff_realization.mp hp1.2).2.2.2
    rw [hn1]
    exact (relocPhase2LoopProg_framedTriple hv hst1 hall1).1

/-- `Memory.FramedTriple` specification of `emitRelocGenProg` confined to
`[e.streamBase, e.streamBase + packedWords totalBits 1 e.w)`, writing
`(emitRelocPure e.nLeaf target).2` to `e.outOff`, leaving disjoint bitstream intervals outside
`bufOff` and `outOff` unchanged. -/
theorem emitRelocGenProg_framedTriple {totalBits : ℕ} {e : RelocEmitEnv} {target : ℕ → ℕ}
    {s : Memory.State} (hv : e.Valid totalBits s.frontier) (hwf : Memory.WellFormed e.w s)
    (hbuf : ∀ dst < e.nLeaf,
      readBitsAt e.streamBase (e.bufOff + dst * e.slotBits) e.slotBits e.w s.mem = target dst)
    (hdom : ∀ dst < e.nLeaf, target dst ≤ e.nLeaf) :
    let out := emitRelocPure e.nLeaf target
    Memory.FramedTriple e.w s (emitRelocGenProg e) (emitRelocCost e.nLeaf)
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 e.w)) fun numOps s' =>
      numOps = out.1 ∧ numOps ≤ 2 * ((Finset.range e.nLeaf).filter fun b => target b ≠ 0).card ∧
      numOps ≤ 2 * e.nLeaf ∧ Memory.WellFormed e.w s' ∧ s'.frontier = s.frontier ∧
      (∀ t < numOps,
        readBitsAt e.streamBase (e.outOff + t * (2 + 2 * e.slotBits)) (2 + 2 * e.slotBits) e.w
          s'.mem = out.2 t) ∧
      (∀ bitPos len, (bitPos + len ≤ e.bufOff ∨ e.bufOff + e.nLeaf * e.slotBits ≤ bitPos) →
        (bitPos + len ≤ e.outOff ∨ e.outOff + 2 * e.nLeaf * (2 + 2 * e.slotBits) ≤ bitPos) →
        readBitsAt e.streamBase bitPos len e.w s'.mem =
          readBitsAt e.streamBase bitPos len e.w s.mem) := by
  intro out
  have hp1 := relocPhase1LoopProg_framedTriple hv hwf hbuf hdom
  have hall1 := (relocPhase1_all_ref ℕ hdom (2 * e.nLeaf)
    (activeRelocSet_two_card_le e.nLeaf target)).2.2
  unfold emitRelocGenProg emitRelocCost
  refine Memory.FramedTriple.call hp1.2 Set.Subset.rfl fun n1 t1 ⟨hn1, hst1⟩ _ => ?_
  subst hn1
  refine Memory.FramedTriple.mono (relocPhase2LoopProg_framedTriple hv hst1 hall1).2 le_rfl
    fun r t ⟨hr, ⟨hm, _, hpot2⟩⟩ => ?_
  subst hr
  exact ⟨rfl, emitRelocPure_len_le_card (n' := e.nLeaf) (target := target), by omega,
    hm.1, hm.2.1, hm.2.2.2.1, hm.2.2.2.2⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

end
