/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Core.Invariants

import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.WramOmega

/-!
# One-Side `H`-Adjacency Subroutines for Dynamic EDCS Maintenance

This module defines the generic one-side fixed-stride `H`-adjacency invariant (`AdjSideInv`), the
bundled memory-layout specification (`AdjMemSpec`), the Word-RAM subroutines `adjHAddSideCode`,
`adjHRemSideCode`, and `maybePushScCode`, their execution proofs (`exec_adjHAddSideCode`,
`exec_adjHRemSideCode`, `exec_maybePushScCode`), and the projection/assembly bridges to
`SubgraphInv` (`SubgraphInv.adjLeft`, `SubgraphInv.adjRight`, `SubgraphInv.actLeft`,
`SubgraphInv.actRight`, `SubgraphInv.ovLStack`, `SubgraphInv.ovRStack`, `SubgraphInv.scLStack`,
`SubgraphInv.scRStack`, `SubgraphInv.of_parts`).

## Main definitions

* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.AdjSideInv`: one-side fixed-stride `H`-adjacency
  invariant shared by the left and right sides of `SubgraphInv`.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.AdjMemSpec`: header pointers, pairwise region
  disjointness, and word-width fits predicates for one side's `H`-adjacency arrays.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.adjHAddSideCode`: appends an edge handle to one
  side's `H`-adjacency list and updates `posH`, `degH`, `act`, and `scanDeg`.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.adjHRemSideCode`: swap-with-last removal of an
  edge handle from one side's `H`-adjacency list, `posH`, `degH`, and `act`.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.maybePushScCode`: conditionally queues a vertex
  onto a lazy-scan stack when `scanDeg[v] - degH[v] > gamma`.

## Main results

* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.exec_adjHAddSideCode`: execution, frame, and
  invariant preservation for `adjHAddSideCode`.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.exec_adjHRemSideCode`: execution, frame, and
  invariant preservation for `adjHRemSideCode`.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.exec_maybePushScCode`: execution, frame, and
  stack invariant preservation for `maybePushScCode`.
-/

public section

namespace Cslib.Algorithms.WordRAM.DynamicMatching.EDCS

open Cslib.WordRAM

/-- Generic one-side fixed-stride `H`-adjacency invariant (instantiated for Left and Right). -/
structure AdjSideInv (cap maxE betaScan : ℕ)
    (adjH posH degH scanDeg endSelf inH : ℕ → ℕ) : Prop where
  /-- Every vertex `H`-degree is bounded by `betaScan`. -/
  deg_le : ∀ v < cap, degH v ≤ betaScan
  /-- Every vertex scan degree is at least its current `H`-degree. -/
  scan_ge : ∀ v < cap, degH v ≤ scanDeg v
  /-- Every vertex scan degree is bounded by `betaScan`. -/
  scan_le : ∀ v < cap, scanDeg v ≤ betaScan
  /-- Every occupied adjacency slot `(v, p)` holds a valid `H`-edge handle incident to `v` at
  inverse position `p`. -/
  adj_valid : ∀ v < cap, ∀ p < degH v,
    ∃ h < maxE, adjH (v * betaScan + p) = h + 1 ∧ inH h = 1 ∧ endSelf h = v ∧ posH h = p
  /-- Every `H`-edge handle has its endpoint in range and appears at its inverse position in
  `adjH`. -/
  pos_valid : ∀ h < maxE, inH h = 1 →
    endSelf h < cap ∧ posH h < degH (endSelf h) ∧ adjH (endSelf h * betaScan + posH h) = h + 1

/-- Bundled header pointers, pairwise array disjointness, and word-width bounds for one side's
`H`-adjacency arrays (`degH`, `posH`, `adjH`, `act`, `actPos`, `scanDeg`, and `actCnt`). -/
structure AdjMemSpec (w base degPtr posPtr adjPtr actPtr actPosPtr actCntSlot scanPtr
    cap maxE betaScan dB pB adjB aB apB scB : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Header pointer slots resolve to the six array bases. -/
  ptrs : mem (base + degPtr) = dB ∧ mem (base + posPtr) = pB ∧
    mem (base + adjPtr) = adjB ∧ mem (base + actPtr) = aB ∧
    mem (base + actPosPtr) = apB ∧ mem (base + scanPtr) = scB
  /-- All seven header slots are disjoint from all six arrays. -/
  disj_hdr : ∀ s, s ∈ ({degPtr, posPtr, adjPtr, actPtr, actPosPtr, scanPtr,
    actCntSlot} : Finset ℕ) →
    (∀ u < cap, base + s ≠ dB + u ∧ base + s ≠ aB + u ∧ base + s ≠ apB + u ∧ base + s ≠ scB + u) ∧
    (∀ k < maxE, base + s ≠ pB + k) ∧
    (∀ t < cap * betaScan, base + s ≠ adjB + t)
  /-- The active-count header slot is distinct from all six pointer header slots. -/
  cnt_ne_ptrs : ∀ s, s ∈ ({degPtr, posPtr, adjPtr, actPtr, actPosPtr, scanPtr} : Finset ℕ) →
    base + actCntSlot ≠ base + s
  /-- All six arrays are pairwise disjoint. -/
  disj_arr :
    (∀ u < cap, ∀ k < maxE,
      dB + u ≠ pB + k ∧ aB + u ≠ pB + k ∧ apB + u ≠ pB + k ∧ scB + u ≠ pB + k) ∧
    (∀ u < cap, ∀ t < cap * betaScan, dB + u ≠ adjB + t ∧ aB + u ≠ adjB + t ∧
      apB + u ≠ adjB + t ∧ scB + u ≠ adjB + t) ∧
    (∀ k < maxE, ∀ t < cap * betaScan, pB + k ≠ adjB + t) ∧
    (∀ u₁ < cap, ∀ u₂ < cap, dB + u₁ ≠ aB + u₂ ∧ dB + u₁ ≠ apB + u₂ ∧ dB + u₁ ≠ scB + u₂ ∧
      aB + u₁ ≠ apB + u₂ ∧ aB + u₁ ≠ scB + u₂ ∧ apB + u₁ ≠ scB + u₂)
  /-- All seven header-slot addresses fit in a `w`-bit word. -/
  fit_s : ∀ s, s ∈ ({degPtr, posPtr, adjPtr, actPtr, actPosPtr, scanPtr,
    actCntSlot} : Finset ℕ) → Fits w (base + s)
  /-- All six array end addresses and value bounds fit in a `w`-bit word. -/
  fit_a : Fits w (dB + cap) ∧ Fits w (pB + maxE) ∧ Fits w (adjB + cap * betaScan) ∧
    Fits w (aB + cap) ∧ Fits w (apB + cap) ∧ Fits w (scB + cap) ∧
    Fits w (maxE + 1) ∧ Fits w (betaScan + 1)

private theorem ActInv.of_pos_iff {cap cnt cnt' : ℕ} {a a' p p' d d' : ℕ → ℕ}
    (h : ActInv cap cnt a p d) (hc : cnt' = cnt)
    (ha : ∀ i < cap, a' i = a i) (hp : ∀ u < cap, p' u = p u)
    (hd : ∀ u < cap, (d' u = 0 ↔ d u = 0)) : ActInv cap cnt' a' p' d' where
  cnt_le := hc ▸ h.cnt_le
  act_valid i hi := by
    rw [hc] at hi
    have hv := h.act_valid i hi
    rw [ha i (lt_of_lt_of_le hi h.cnt_le), hp _ hv.1]
    refine ⟨hv.1, hv.2.1, ?_⟩
    have hiff := hd _ hv.1
    have := hv.2.2
    omega
  pos_valid u hu := by
    rw [hp u hu]
    have hiff := hd u hu
    refine ⟨fun h0 => (h.pos_valid u hu).1 (hiff.mp h0), fun hpos => ?_⟩
    obtain ⟨i, hi, h1, h2⟩ := (h.pos_valid u hu).2 (by omega)
    exact ⟨i, hc ▸ hi, h1, (ha i (lt_of_lt_of_le hi h.cnt_le)).trans h2⟩

/-- Pointwise congruence for `ActInv`. -/
theorem ActInv.of_eq {cap cnt cnt' : ℕ} {a a' p p' d d' : ℕ → ℕ}
    (h : ActInv cap cnt a p d) (hc : cnt' = cnt)
    (ha : ∀ i < cap, a' i = a i) (hp : ∀ u < cap, p' u = p u)
    (hd : ∀ u < cap, d' u = d u) : ActInv cap cnt' a' p' d' :=
  h.of_pos_iff hc ha hp fun u hu => by rw [hd u hu]

/-- Pointwise congruence for `AdjSideInv`. -/
theorem AdjSideInv.of_eq {cap maxE bs : ℕ} {aj aj' p p' d d' sc sc' e e' ih ih' : ℕ → ℕ}
    (h : AdjSideInv cap maxE bs aj p d sc e ih)
    (haj : ∀ t < cap * bs, aj' t = aj t) (hp : ∀ k < maxE, p' k = p k)
    (hd : ∀ u < cap, d' u = d u) (hsc : ∀ u < cap, sc' u = sc u)
    (he : ∀ k < maxE, e' k = e k) (hih : ∀ k < maxE, ih' k = ih k) :
    AdjSideInv cap maxE bs aj' p' d' sc' e' ih' where
  deg_le u hu := (hd u hu).symm ▸ h.deg_le u hu
  scan_ge u hu := by
    rw [hd u hu, hsc u hu]
    exact h.scan_ge u hu
  scan_le u hu := (hsc u hu).symm ▸ h.scan_le u hu
  adj_valid u hu q hq := by
    rw [hd u hu] at hq
    obtain ⟨k, hk, h1, h2, h3, h4⟩ := h.adj_valid u hu q hq
    have hlt : u * bs + q < cap * bs := by
      have := h.deg_le u hu
      stride_omega
    exact ⟨k, hk, (haj _ hlt).trans h1, (hih k hk).trans h2, (he k hk).trans h3,
      (hp k hk).trans h4⟩
  pos_valid k hk hkin := by
    rw [hih k hk] at hkin
    obtain ⟨he1, he2, he3⟩ := h.pos_valid k hk hkin
    have hlt : e k * bs + p k < cap * bs := by
      have := h.deg_le _ he1
      stride_omega
    rw [he k hk, hp k hk, hd _ he1, haj _ hlt]
    exact ⟨he1, he2, he3⟩

/-- Add edge handle `rH` to one side's `adjH`, `posH`, `degH`, `act`, and `scanDeg` (`≤ 66` insts).
-/
def adjHAddSideCode (degPtr posPtr adjPtr actPtr actPosPtr actCntSlot scanPtr : ℕ)
    (vReg : Fin 48) : Code .standard 48 :=
  .seq (loadArr rVal degPtr vReg)
    (.seq (storeArr posPtr rH rVal)
      (.seq (ram[ rVal2 ← vReg * rBetaScan; rVal2 ← rVal2 + rVal; rVal3 ← rH + rOne ])
        (.seq (storeArr adjPtr rVal2 rVal3)
          (.seq (ram[ rVal ← rVal + rOne ])
            (.seq (storeArr degPtr vReg rVal)
              (.seq (.branch (.eq rVal rOne)
                  (actAddCode actPtr actPosPtr actCntSlot vReg)
                  (ram[ rVal ← rVal ]))
                (.seq (loadArr rVal degPtr vReg)
                  (.seq (loadArr rVal2 scanPtr vReg)
                    (.branch (.lt rVal2 rVal)
                      (storeArr scanPtr vReg rVal)
                      (ram[ rVal2 ← rVal2 ]))))))))))

/-- Swap-with-last remove edge handle `rH` from one side's `adjH`, `posH`, `degH`, and `act`
(`≤ 75` insts). -/
def adjHRemSideCode (degPtr posPtr adjPtr actPtr actPosPtr actCntSlot : ℕ)
    (vReg : Fin 48) : Code .standard 48 :=
  .seq (loadArr rVal degPtr vReg)
    (.seq (ram[ rVal ← rVal - rOne ])
      (.seq (storeArr degPtr vReg rVal)
        (.seq (loadArr rVal2 posPtr rH)
          (.seq (ram[ rVal3 ← vReg * rBetaScan; rTmp1 ← rVal3 + rVal ])
            (.seq (loadArr rVal4 adjPtr rTmp1)
              (.seq (ram[ rTmp1 ← rVal3 + rVal2 ])
                (.seq (storeArr adjPtr rTmp1 rVal4)
                  (.seq (ram[ rVal4 ← rVal4 - rOne ])
                    (.seq (storeArr posPtr rVal4 rVal2)
                      (.branch (.eq rVal rZero)
                        (actRemCode actPtr actPosPtr actCntSlot vReg)
                        (ram[ rVal ← rVal ])))))))))))

/-- Conditionally push `vReg` onto `scStack` when `scanDeg[vReg] - degH[vReg] > rGamma`. -/
def maybePushScCode (scanPtr degPtr flagPtr stackPtr lenSlot : ℕ)
    (vReg : Fin 48) : Code .standard 48 :=
  .seq (loadArr rVal scanPtr vReg)
    (.seq (loadArr rVal2 degPtr vReg)
      (.seq (ram[ rVal ← rVal - rVal2 ])
        (.branch (.lt rGamma rVal)
          (pushStackCode flagPtr stackPtr lenSlot vReg)
          (ram[ rVal ← rVal ]))))

/-- Two-instruction multiply-and-add stride index step `dst1 ← vReg * rBetaScan;
dst2 ← dst1 + offReg`. -/
theorem exec_mulAdd_step {w v bs off : ℕ} {vReg offReg dst1 dst2 : Fin 48} {x : Data 48}
    (hv : x.regs vReg = v) (hbs : x.regs rBetaScan = bs) (hoff : x.regs offReg = off)
    (hne : offReg ≠ dst1) (hf1 : Fits w (v * bs)) (hf2 : Fits w (v * bs + off)) :
    ExecWithin w (ram[ dst1 ← vReg * rBetaScan; dst2 ← dst1 + offReg ] : Code .standard 48) x
      ((x.set dst1 (v * bs)).set dst2 (v * bs + off)) 2 := by
  refine WP.execWithin ?_
  wram_exec [hv, hbs, hoff, hne, hf1, hf2]
  rfl

private theorem AdjMemSpec.eq_of_frame3 {w base degPtr posPtr adjPtr actPtr actPosPtr actCntSlot
    scanPtr cap maxE betaScan dB pB adjB aB apB scB v slot k0 : ℕ} {m0 m1 : ℕ → ℕ}
    (hspec : AdjMemSpec w base degPtr posPtr adjPtr actPtr actPosPtr actCntSlot scanPtr
      cap maxE betaScan dB pB adjB aB apB scB m0)
    (hv_lt : v < cap) (hslot_lt : slot < cap * betaScan) (hk0_lt : k0 < maxE)
    (hfm : ∀ a, a ≠ dB + v → a ≠ adjB + slot → a ≠ pB + k0 → m1 a = m0 a) :
    (∀ s, s ∈ ({degPtr, posPtr, adjPtr, actPtr, actPosPtr, scanPtr, actCntSlot} : Finset ℕ) →
      m1 (base + s) = m0 (base + s)) ∧
    (∀ i < cap, m1 (aB + i) = m0 (aB + i)) ∧
    (∀ u < cap, m1 (apB + u) = m0 (apB + u)) ∧
    (∀ u < cap, m1 (scB + u) = m0 (scB + u)) ∧
    (∀ u < cap, u ≠ v → m1 (dB + u) = m0 (dB + u)) :=
  ⟨fun s hs => hfm _ ((hspec.disj_hdr s hs).1 v hv_lt).1 ((hspec.disj_hdr s hs).2.2 _ hslot_lt)
      ((hspec.disj_hdr s hs).2.1 k0 hk0_lt),
    fun i hi => hfm _ (hspec.disj_arr.2.2.2 v hv_lt i hi).1.symm
      (hspec.disj_arr.2.1 i hi _ hslot_lt).2.1 (hspec.disj_arr.1 i hi k0 hk0_lt).2.1,
    fun u hu => hfm _ (hspec.disj_arr.2.2.2 v hv_lt u hu).2.1.symm
      (hspec.disj_arr.2.1 u hu _ hslot_lt).2.2.1 (hspec.disj_arr.1 u hu k0 hk0_lt).2.2.1,
    fun u hu => hfm _ (hspec.disj_arr.2.2.2 v hv_lt u hu).2.2.1.symm
      (hspec.disj_arr.2.1 u hu _ hslot_lt).2.2.2 (hspec.disj_arr.1 u hu k0 hk0_lt).2.2.2,
    fun u hu hne => hfm _ (by omega) (hspec.disj_arr.2.1 u hu _ hslot_lt).1
      (hspec.disj_arr.1 u hu k0 hk0_lt).1⟩

private theorem AdjMemSpec.eq_of_actFrame {w base degPtr posPtr adjPtr actPtr actPosPtr actCntSlot
    scanPtr cap maxE betaScan dB pB adjB aB apB scB : ℕ} {m0 m1 m2 : ℕ → ℕ}
    (hspec : AdjMemSpec w base degPtr posPtr adjPtr actPtr actPosPtr actCntSlot scanPtr
      cap maxE betaScan dB pB adjB aB apB scB m0)
    (fm : ∀ a, a ≠ base + actCntSlot → (∀ i < cap, a ≠ aB + i) → (∀ u < cap, a ≠ apB + u) →
      m2 a = m1 a) :
    (∀ s, s ∈ ({degPtr, posPtr, adjPtr, actPtr, actPosPtr, scanPtr} : Finset ℕ) →
      m2 (base + s) = m1 (base + s)) ∧
    (∀ u < cap, m2 (dB + u) = m1 (dB + u)) ∧
    (∀ u < cap, m2 (scB + u) = m1 (scB + u)) ∧
    (∀ k < maxE, m2 (pB + k) = m1 (pB + k)) ∧
    (∀ t < cap * betaScan, m2 (adjB + t) = m1 (adjB + t)) :=
  ⟨fun s hs =>
      let hs' : s ∈ ({degPtr, posPtr, adjPtr, actPtr, actPosPtr, scanPtr,
          actCntSlot} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      fm _ (hspec.cnt_ne_ptrs s hs).symm
        (fun i hi => ((hspec.disj_hdr s hs').1 i hi).2.1)
        (fun u hu => ((hspec.disj_hdr s hs').1 u hu).2.2.1),
    fun u hu => fm _ ((hspec.disj_hdr actCntSlot (by simp)).1 u hu).1.symm
      (fun i hi => (hspec.disj_arr.2.2.2 u hu i hi).1)
      (fun u' hu' => (hspec.disj_arr.2.2.2 u hu u' hu').2.1),
    fun u hu => fm _ ((hspec.disj_hdr actCntSlot (by simp)).1 u hu).2.2.2.symm
      (fun i hi => (hspec.disj_arr.2.2.2 i hi u hu).2.2.2.2.1.symm)
      (fun u' hu' => (hspec.disj_arr.2.2.2 u' hu' u hu).2.2.2.2.2.symm),
    fun k hk => fm _ ((hspec.disj_hdr actCntSlot (by simp)).2.1 k hk).symm
      (fun i hi => (hspec.disj_arr.1 i hi k hk).2.1.symm)
      (fun u hu => (hspec.disj_arr.1 u hu k hk).2.2.1.symm),
    fun t ht => fm _ ((hspec.disj_hdr actCntSlot (by simp)).2.2 t ht).symm
      (fun i hi => (hspec.disj_arr.2.1 i hi t ht).2.1.symm)
      (fun u hu => (hspec.disj_arr.2.1 u hu t ht).2.2.1.symm)⟩

private theorem exec_adjH_actBranch (isAdd : Bool)
    {w base degPtr posPtr adjPtr actPtr actPosPtr actCntSlot scanPtr
      cap maxE betaScan v dOld dNew dB pB adjB aB apB scB : ℕ}
    {vReg : Fin 48} {m0 : ℕ → ℕ} {x : Data 48}
    (hspec : AdjMemSpec w base degPtr posPtr adjPtr actPtr actPosPtr actCntSlot scanPtr
      cap maxE betaScan dB pB adjB aB apB scB m0)
    (hv_ne : vReg ≠ rPtr ∧ vReg ≠ rVal ∧ vReg ≠ rVal2 ∧ vReg ≠ rVal3 ∧
      vReg ≠ rBase ∧ vReg ≠ rZero ∧ vReg ≠ rOne)
    (hb : x.regs rBase = base) (h0 : isAdd = false → x.regs rZero = 0)
    (h1 : x.regs rOne = 1) (hv_reg : x.regs vReg = v) (hv_lt : v < cap)
    (hrv : x.regs rVal = dNew) (hdv : x.mem (dB + v) = dNew)
    (hdRel : if isAdd then dNew = dOld + 1 else 1 ≤ dOld ∧ dNew = dOld - 1)
    (hdOld : m0 (dB + v) = dOld)
    (hact_old : ActInv cap (m0 (base + actCntSlot)) (fun i => m0 (aB + i))
      (fun u => m0 (apB + u)) (fun u => m0 (dB + u)))
    (hcnt_eq : x.mem (base + actCntSlot) = m0 (base + actCntSlot))
    (ha_eq : ∀ i < cap, x.mem (aB + i) = m0 (aB + i))
    (hap_eq : ∀ u < cap, x.mem (apB + u) = m0 (apB + u))
    (hd_other : ∀ u < cap, u ≠ v → x.mem (dB + u) = m0 (dB + u))
    (hpa : x.mem (base + actPtr) = aB) (hpap : x.mem (base + actPosPtr) = apB) :
    ∃ y : Data 48,
      ExecWithin w
        (if isAdd then
          .branch (.eq rVal rOne) (actAddCode actPtr actPosPtr actCntSlot vReg) (ram[ rVal ← rVal ])
        else
          .branch (.eq rVal rZero) (actRemCode actPtr actPosPtr actCntSlot vReg)
            (ram[ rVal ← rVal ]))
        x y (if isAdd then 22 else 38) ∧
      y.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → y.regs i = x.regs i) ∧
      ActInv cap (y.mem (base + actCntSlot)) (fun i => y.mem (aB + i))
        (fun u => y.mem (apB + u)) (fun u => x.mem (dB + u)) ∧
      (∀ a, a ≠ base + actCntSlot → (∀ i < cap, a ≠ aB + i) → (∀ u < cap, a ≠ apB + u) →
        y.mem a = x.mem a) := by
  have hd_ap : ∀ a b, a < cap → b < cap → aB + a ≠ apB + b :=
    fun a b ha hb => (hspec.disj_arr.2.2.2 a ha b hb).2.2.2.1
  have hd_cnt : ∀ a < cap, base + actCntSlot ≠ aB + a ∧ base + actCntSlot ≠ apB + a :=
    fun a ha => ⟨((hspec.disj_hdr actCntSlot (by simp)).1 a ha).2.1,
      ((hspec.disj_hdr actCntSlot (by simp)).1 a ha).2.2.1⟩
  have hd_ptrs : ∀ a < cap, base + actPtr ≠ aB + a ∧ base + actPosPtr ≠ aB + a ∧
      base + actPtr ≠ apB + a ∧ base + actPosPtr ≠ apB + a ∧
      base + actCntSlot ≠ base + actPtr ∧ base + actCntSlot ≠ base + actPosPtr :=
    fun a ha => ⟨((hspec.disj_hdr actPtr (by simp)).1 a ha).2.1,
      ((hspec.disj_hdr actPosPtr (by simp)).1 a ha).2.1,
      ((hspec.disj_hdr actPtr (by simp)).1 a ha).2.2.1,
      ((hspec.disj_hdr actPosPtr (by simp)).1 a ha).2.2.1,
      hspec.cnt_ne_ptrs actPtr (by simp), hspec.cnt_ne_ptrs actPosPtr (by simp)⟩
  have hfs : Fits w (base + actPtr) ∧ Fits w (base + actPosPtr) ∧ Fits w (base + actCntSlot) :=
    ⟨hspec.fit_s actPtr (by simp), hspec.fit_s actPosPtr (by simp),
      hspec.fit_s actCntSlot (by simp)⟩
  have hfa : Fits w (aB + cap) ∧ Fits w (apB + cap) := ⟨hspec.fit_a.2.2.2.1, hspec.fit_a.2.2.2.2.1⟩
  cases isAdd with
  | true =>
    simp only [↓reduceIte] at hdRel ⊢
    by_cases hd0 : dOld = 0
    · have hc : (Cond.eq rVal rOne).Holds x := by rw [Cond.holds_eq, hrv, hdRel, hd0, h1]
      have hcnt_lt : m0 (base + actCntSlot) < cap :=
        hact_old.cnt_lt_of_pos_zero hv_lt ((hact_old.pos_valid v hv_lt).1 (hdOld.trans hd0))
      have hact_pre := hact_old.of_eq hcnt_eq ha_eq hap_eq (d' := fun u =>
        if u = v then 0 else x.mem (dB + u)) fun u hu => by
          by_cases huv : u = v
          · subst huv
            simp [hdOld, hd0]
          · simp [huv, hd_other u hu huv]
      obtain ⟨y, ey, by_, rry, hacty, fmy⟩ := exec_actAddCode (w := w) (base := base)
        (actPtr := actPtr) (posPtr := actPosPtr) (cntSlot := actCntSlot) (cap := cap) (v := v)
        (aBase := aB) (pBase := apB) (vReg := vReg) ⟨hv_ne.1, hv_ne.2.1, hv_ne.2.2.2.2.1,
        hv_ne.2.2.2.2.2.2⟩ hb h1 hv_reg hv_lt hpa hpap hd_ap hd_cnt hd_ptrs hact_pre
        (by omega) hfs hfa
      rw [hcnt_eq] at fmy
      exact ⟨y, (ey.branch_pos hc).mono (by omega), by_, fun i h1' h2' _ _ => rry i h1' h2', hacty,
        fun a h1' h2' h3' => fmy a h1' (h2' _ hcnt_lt) (h3' v hv_lt)⟩
    · have hnc : ¬(Cond.eq rVal rOne).Holds x := by
        rw [Cond.holds_eq, hrv, h1]
        omega
      refine ⟨x, ((exec_nop_step (w := w) rVal x).branch_neg hnc).mono (by omega), hb,
        fun _ _ _ _ _ => rfl, hact_old.of_pos_iff hcnt_eq ha_eq hap_eq fun u hu => ?_,
        fun _ _ _ _ => rfl⟩
      by_cases huv : u = v
      · subst huv
        rw [hdv, hdOld]
        omega
      · rw [hd_other u hu huv]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hdRel ⊢
    have h0' := h0 rfl
    by_cases hd'0 : dNew = 0
    · have hc : (Cond.eq rVal rZero).Holds x := by rw [Cond.holds_eq, hrv, hd'0, h0']
      have hact_pre := hact_old.of_eq hcnt_eq ha_eq hap_eq (d' := fun u =>
        if u = v then 1 else x.mem (dB + u)) fun u hu => by
          by_cases huv : u = v
          · subst huv
            simp [hdOld]
            omega
          · simp [huv, hd_other u hu huv]
      obtain ⟨y, ey, by_, rry, hacty, fmy⟩ := exec_actRemCode (w := w) (base := base)
        (actPtr := actPtr) (posPtr := actPosPtr) (cntSlot := actCntSlot) (cap := cap) (v := v)
        (aBase := aB) (pBase := apB) (vReg := vReg) hv_ne hb h0' h1 hv_reg hv_lt hpa hpap
        hd_ap hd_cnt hd_ptrs hact_pre (hdv.trans hd'0) hfs hfa
      exact ⟨y, (ey.branch_pos hc).mono (by omega), by_, rry, hacty, fmy⟩
    · have hnc : ¬(Cond.eq rVal rZero).Holds x := by
        rw [Cond.holds_eq, hrv, h0']
        omega
      refine ⟨x, ((exec_nop_step (w := w) rVal x).branch_neg hnc).mono (by omega), hb,
        fun _ _ _ _ _ => rfl, hact_old.of_pos_iff hcnt_eq ha_eq hap_eq fun u hu => ?_,
        fun _ _ _ _ => rfl⟩
      by_cases huv : u = v
      · subst huv
        rw [hdv, hdOld]
        omega
      · rw [hd_other u hu huv]

private theorem AdjSideInv.update_slot (isAdd : Bool) {cap maxE betaScan v h kNew q0 dNew : ℕ}
    {adj0 pos0 deg0 sc0 adj1 pos1 deg1 sc1 endSelf inH0 : ℕ → ℕ}
    (hadj_old : AdjSideInv cap maxE betaScan adj0 pos0 deg0 sc0 endSelf inH0)
    (hv_lt : v < cap) (hh_lt : h < maxE) (hkNew_lt : kNew < maxE)
    (hend_h : endSelf h = v) (hend_kNew : endSelf kNew = v)
    (hdv : deg1 v = dNew) (hd_oth : ∀ u < cap, u ≠ v → deg1 u = deg0 u)
    (hsc_ge : deg1 v ≤ sc1 v) (hsc_le : sc1 v ≤ betaScan)
    (hsc_oth : ∀ u < cap, u ≠ v → sc1 u = sc0 u)
    (hadj_at : adj1 (v * betaScan + q0) = kNew + 1)
    (hadj_oth : ∀ t < cap * betaScan, t ≠ v * betaScan + q0 → adj1 t = adj0 t)
    (hpos_at : pos1 kNew = q0) (hpos_oth : ∀ k < maxE, k ≠ kNew → pos1 k = pos0 k)
    (hmode : if isAdd then
        deg0 v < betaScan ∧ dNew = deg0 v + 1 ∧ q0 = deg0 v ∧ kNew = h ∧ inH0 h = 0
      else
        1 ≤ deg0 v ∧ dNew = deg0 v - 1 ∧ q0 = pos0 h ∧ inH0 h = 1 ∧ inH0 kNew = 1 ∧
        adj0 (v * betaScan + dNew) = kNew + 1 ∧ pos0 kNew = dNew) :
    AdjSideInv cap maxE betaScan adj1 pos1 deg1 sc1 endSelf
      (Function.update inH0 h (if isAdd then 1 else 0)) := by
  have hd_le_b : deg0 v ≤ betaScan := hadj_old.deg_le v hv_lt
  have hq0_lt_b : q0 < betaScan := by
    cases isAdd
    · simp only [Bool.false_eq_true, ↓reduceIte] at hmode
      have hp := hadj_old.pos_valid h hh_lt hmode.2.2.2.1
      rw [hend_h] at hp
      omega
    · simp only [↓reduceIte] at hmode
      omega
  refine {
    deg_le := fun u hu => by
      by_cases huv : u = v
      · subst huv
        rw [hdv]
        cases isAdd <;> simp only [Bool.false_eq_true, ↓reduceIte] at hmode <;> omega
      · rw [hd_oth u hu huv]
        exact hadj_old.deg_le u hu
    scan_ge := fun u hu => by
      by_cases huv : u = v
      · subst huv
        exact hsc_ge
      · rw [hd_oth u hu huv, hsc_oth u hu huv]
        exact hadj_old.scan_ge u hu
    scan_le := fun u hu => by
      by_cases huv : u = v
      · subst huv
        exact hsc_le
      · rw [hsc_oth u hu huv]
        exact hadj_old.scan_le u hu
    adj_valid := fun u hu q hq => by
      by_cases hcase : u = v ∧ q = q0
      · rcases hcase with ⟨rfl, rfl⟩
        refine ⟨kNew, hkNew_lt, hadj_at, ?_, hend_kNew, hpos_at⟩
        cases isAdd
        · simp only [Bool.false_eq_true, ↓reduceIte] at hmode ⊢
          have hne : kNew ≠ h := fun heq => by
            subst heq
            rw [hdv] at hq
            omega
          simp [hne, hmode.2.2.2.2.1]
        · simp only [↓reduceIte] at hmode ⊢
          simp [hmode.2.2.2.1]
      · have hq_old : q < deg0 u := by
          by_cases huv : u = v
          · subst huv
            rw [hdv] at hq
            cases isAdd
            · simp only [Bool.false_eq_true, ↓reduceIte] at hmode
              omega
            · simp only [↓reduceIte] at hmode
              have hne : q ≠ q0 := fun heq => hcase ⟨rfl, heq⟩
              omega
          · rwa [hd_oth u hu huv] at hq
        have hdeg_u := hadj_old.deg_le u hu
        have huq_lt : u * betaScan + q < cap * betaScan := by stride_omega
        have hidx_ne : u * betaScan + q ≠ v * betaScan + q0 := fun heq =>
          hcase (Nat.mul_add_inj_right (lt_of_lt_of_le hq_old hdeg_u) hq0_lt_b heq)
        obtain ⟨k, hk_lt, hadj_k, hin_k, hend_k, hpos_k⟩ := hadj_old.adj_valid u hu q hq_old
        have hk_ne_h : k ≠ h := fun heq => by
          subst heq
          cases isAdd
          · simp only [Bool.false_eq_true, ↓reduceIte] at hmode
            exact hcase ⟨hend_k.symm.trans hend_h, hpos_k.symm.trans hmode.2.2.1.symm⟩
          · simp only [↓reduceIte] at hmode
            rw [hmode.2.2.2.2] at hin_k
            exact absurd hin_k (by decide)
        have hk_ne_kNew : k ≠ kNew := fun heq => by
          subst heq
          cases isAdd
          · simp only [Bool.false_eq_true, ↓reduceIte] at hmode
            have huv : u = v := hend_k.symm.trans hend_kNew
            subst huv
            rw [hdv] at hq
            omega
          · simp only [↓reduceIte] at hmode
            exact hk_ne_h hmode.2.2.2.1
        exact ⟨k, hk_lt, (hadj_oth _ huq_lt hidx_ne).trans hadj_k, by simp [hk_ne_h, hin_k],
          hend_k, (hpos_oth k hk_lt hk_ne_kNew).trans hpos_k⟩
    pos_valid := fun k hk_lt hin_k => by
      by_cases hkl : k = kNew
      · rw [hkl, hend_kNew, hpos_at, hdv, hadj_at]
        refine ⟨hv_lt, ?_, rfl⟩
        cases isAdd
        · simp only [Bool.false_eq_true, ↓reduceIte] at hmode hin_k
          have hne : kNew ≠ h := fun heq => by
            subst hkl
            rw [heq, Function.update_self] at hin_k
            exact absurd hin_k (by decide)
          have hp := hadj_old.pos_valid h hh_lt hmode.2.2.2.1
          rw [hend_h] at hp
          by_contra hge
          have hpeq : pos0 h = dNew := by omega
          have : kNew + 1 = h + 1 := by rw [← hmode.2.2.2.2.2.1, ← hpeq, hp.2.2]
          exact hne (by omega)
        · simp only [↓reduceIte] at hmode
          omega
      · have hk_ne_h : k ≠ h := fun heq => by
          subst heq
          cases isAdd
          · simp at hin_k
          · simp only [↓reduceIte] at hmode
            exact hkl hmode.2.2.2.1.symm
        simp only [Function.update_of_ne hk_ne_h] at hin_k
        obtain ⟨he_lt, hp_lt, hadj_k⟩ := hadj_old.pos_valid k hk_lt hin_k
        have hdeg_e := hadj_old.deg_le _ he_lt
        have hidx_lt : endSelf k * betaScan + pos0 k < cap * betaScan := by stride_omega
        have hidx_ne : endSelf k * betaScan + pos0 k ≠ v * betaScan + q0 := fun heq => by
          cases isAdd
          · simp only [Bool.false_eq_true, ↓reduceIte] at hmode
            have hp := hadj_old.pos_valid h hh_lt hmode.2.2.2.1
            rw [hend_h] at hp
            have : k + 1 = h + 1 := by rw [← hadj_k, heq, hmode.2.2.1, hp.2.2]
            exact hk_ne_h (by omega)
          · simp only [↓reduceIte] at hmode
            have ⟨hev, hpeq⟩ := Nat.mul_add_inj_right (lt_of_lt_of_le hp_lt hdeg_e) hq0_lt_b heq
            rw [hev, hpeq, hmode.2.2.1] at hp_lt
            exact Nat.lt_irrefl _ hp_lt
        rw [hpos_oth k hk_lt hkl, hadj_oth _ hidx_lt hidx_ne]
        refine ⟨he_lt, ?_, hadj_k⟩
        by_cases hev : endSelf k = v
        · rw [hev, hdv]
          rw [hev] at hp_lt
          cases isAdd
          · simp only [Bool.false_eq_true, ↓reduceIte] at hmode
            have hp_ne : pos0 k ≠ dNew := fun heq => by
              have : k + 1 = kNew + 1 := by rw [← hadj_k, hev, heq, hmode.2.2.2.2.2.1]
              exact hkl (by omega)
            omega
          · simp only [↓reduceIte] at hmode
            omega
        · rw [hd_oth _ he_lt hev]
          exact hp_lt
  }

/-- Execution, frame, and invariant preservation for `adjHAddSideCode`. -/
theorem exec_adjHAddSideCode
    {w base degPtr posPtr adjPtr actPtr actPosPtr actCntSlot scanPtr
      cap maxE betaScan v h dB pB adjB aB apB scB : ℕ}
    {vReg : Fin 48}
    (hv_ne : vReg ≠ rPtr ∧ vReg ≠ rVal ∧ vReg ≠ rVal2 ∧ vReg ≠ rVal3 ∧ vReg ≠ rBase ∧
      vReg ≠ rH ∧ vReg ≠ rZero ∧ vReg ≠ rOne ∧ vReg ≠ rBetaScan)
    {endSelf inH : ℕ → ℕ} {x : Data 48}
    (hb : x.regs rBase = base) (h1 : x.regs rOne = 1)
    (hv_reg : x.regs vReg = v) (hh_reg : x.regs rH = h) (hbs_reg : x.regs rBetaScan = betaScan)
    (hv_lt : v < cap) (hh_lt : h < maxE) (hd_lt : x.mem (dB + v) < betaScan)
    (hend_h : endSelf h = v) (hinH_old : inH h = 0)
    (hspec : AdjMemSpec w base degPtr posPtr adjPtr actPtr actPosPtr actCntSlot scanPtr
      cap maxE betaScan dB pB adjB aB apB scB x.mem)
    (hadj_old : AdjSideInv cap maxE betaScan (fun t => x.mem (adjB + t)) (fun k => x.mem (pB + k))
      (fun u => x.mem (dB + u)) (fun u => x.mem (scB + u)) endSelf inH)
    (hact_old : ActInv cap (x.mem (base + actCntSlot)) (fun i => x.mem (aB + i))
      (fun u => x.mem (apB + u)) (fun u => x.mem (dB + u))) :
    ∃ y : Data 48,
      ExecWithin w (adjHAddSideCode degPtr posPtr adjPtr actPtr actPosPtr actCntSlot scanPtr vReg)
        x y 68 ∧
      y.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → y.regs i = x.regs i) ∧
      AdjSideInv cap maxE betaScan (fun t => y.mem (adjB + t)) (fun k => y.mem (pB + k))
        (fun u => y.mem (dB + u)) (fun u => y.mem (scB + u)) endSelf (Function.update inH h 1) ∧
      ActInv cap (y.mem (base + actCntSlot)) (fun i => y.mem (aB + i))
        (fun u => y.mem (apB + u)) (fun u => y.mem (dB + u)) ∧
      y.mem (dB + v) = x.mem (dB + v) + 1 ∧
      y.mem (scB + v) = max (x.mem (scB + v)) (x.mem (dB + v) + 1) ∧
      (∀ u < cap, u ≠ v → y.mem (dB + u) = x.mem (dB + u) ∧ y.mem (scB + u) = x.mem (scB + u)) ∧
      (∀ a, a ≠ base + actCntSlot → a ≠ pB + h → a ≠ adjB + (v * betaScan + x.mem (dB + v)) →
        a ≠ dB + v → a ≠ scB + v → (∀ i < cap, a ≠ aB + i) → (∀ u < cap, a ≠ apB + u) →
        y.mem a = x.mem a) := by
  obtain ⟨hpd, hpp, hpadj, hpa, hpap, hpsc⟩ := hspec.ptrs
  obtain ⟨hf_d, hf_p, hf_adj, hf_a, hf_ap, hf_sc, hf_m1, hf_b1⟩ := hspec.fit_a
  have hslot_lt : v * betaScan + x.mem (dB + v) < cap * betaScan := by stride_omega
  set d := x.mem (dB + v) with hd_def
  obtain ⟨x1, e1, m1, b1, rv1, rr1⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := degPtr) (idxVal := v) (dst := rVal) (idx := vReg)
    (by decide) hv_ne.1 hb hv_reg (hspec.fit_s degPtr (by simp)) (hpd.symm ▸ by fits)
  rw [hpd] at rv1
  have hh1 : x1.regs rH = h := (rr1 rH (by decide) (by decide)).trans hh_reg
  obtain ⟨x2, e2, b2, rr2, mp2, fm2⟩ := exec_storeArr_step (w := w) (base := base)
    (ptrSlot := posPtr) (idxVal := h) (val := d) (idx := rH) (src := rVal)
    (by decide) (by decide) b1 hh1 rv1 (hspec.fit_s posPtr (by simp))
    ((m1 ▸ hpp).symm ▸ by fits)
  rw [m1, hpp] at mp2 fm2
  have hrr2 : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → x2.regs i = x.regs i :=
    fun i h1' h2' => (rr2 i h1').trans (rr1 i h1' h2')
  have hv2 : x2.regs vReg = v := (hrr2 vReg hv_ne.1 hv_ne.2.1).trans hv_reg
  have hbs2 : x2.regs rBetaScan = betaScan := (hrr2 rBetaScan (by decide) (by decide)).trans hbs_reg
  have hrv2 : x2.regs rVal = d := (rr2 rVal (by decide)).trans rv1
  have hh2 : x2.regs rH = h := (rr2 rH (by decide)).trans hh1
  have h1_2 : x2.regs rOne = 1 := (hrr2 rOne (by decide) (by decide)).trans h1
  let x3 := ((x2.set rVal2 (v * betaScan)).set rVal2 (v * betaScan + d)).set rVal3 (h + 1)
  have e3 : ExecWithin w
      (ram[ rVal2 ← vReg * rBetaScan; rVal2 ← rVal2 + rVal; rVal3 ← rH + rOne ] : Code .standard 48)
      x2 x3 3 := by
    refine WP.execWithin ?_
    have hf1 : Fits w (v * betaScan) := by fits
    have hf2 : Fits w (v * betaScan + d) := by fits
    have hf3 : Fits w (h + 1) := by fits
    wram_exec [hv2, hbs2, hrv2, hh2, h1_2, hf1, hf2, hf3, hv_ne.2.2.1, hv_ne.2.2.2.1]
    rfl
  have hpadj3 : x3.mem (base + adjPtr) = adjB :=
    (fm2 _ ((hspec.disj_hdr adjPtr (by simp)).2.1 h hh_lt)).trans hpadj
  obtain ⟨x4, e4, b4, rr4, madj4, fm4⟩ := exec_storeArr_step (w := w) (base := base)
    (ptrSlot := adjPtr) (idxVal := v * betaScan + d) (val := h + 1) (idx := rVal2) (src := rVal3)
    (x := x3) (by decide) (by decide) (by wram_simp [x3, b2]) (by wram_simp [x3])
    (by wram_simp [x3]) (hspec.fit_s adjPtr (by simp)) (hpadj3.symm ▸ by fits)
  rw [hpadj3] at madj4 fm4
  have e5 : ExecWithin w (ram[ rVal ← rVal + rOne ] : Code .standard 48) x4
      (x4.set rVal (d + 1)) 1 :=
    exec_addOne_step ((rr4 rVal (by decide)).trans (by wram_simp [x3, hrv2]))
      ((rr4 rOne (by decide)).trans (by wram_simp [x3, h1_2])) (by fits)
  have hrr5 : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 →
      (x4.set rVal (d + 1)).regs i = x.regs i := fun i h1' h2' h3' h4' => by
    dsimp only [Data.set]
    rw [Function.update_of_ne h2', rr4 i h1']
    dsimp only [x3, Data.set]
    update_simp
    exact hrr2 i h1' h2'
  have hpd5 : (x4.set rVal (d + 1)).mem (base + degPtr) = dB :=
    (fm4 _ ((hspec.disj_hdr degPtr (by simp)).2.2 _ hslot_lt)).trans
      ((fm2 _ ((hspec.disj_hdr degPtr (by simp)).2.1 h hh_lt)).trans hpd)
  obtain ⟨x6, e6, b6, rr6, md6, fm6⟩ := exec_storeArr_step (w := w) (base := base)
    (ptrSlot := degPtr) (idxVal := v) (val := d + 1) (idx := vReg) (src := rVal)
    (x := x4.set rVal (d + 1)) hv_ne.1 (by decide) (by wram_simp [b4])
    ((hrr5 vReg hv_ne.1 hv_ne.2.1 hv_ne.2.2.1 hv_ne.2.2.2.1).trans hv_reg) (by wram_simp)
    (hspec.fit_s degPtr (by simp)) (hpd5.symm ▸ by fits)
  rw [hpd5] at md6 fm6
  have hfm6 : ∀ a, a ≠ dB + v → a ≠ adjB + (v * betaScan + d) → a ≠ pB + h →
      x6.mem a = x.mem a := fun a h1' h2' h3' => (fm6 a h1').trans ((fm4 a h2').trans (fm2 a h3'))
  have hrr6 : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → x6.regs i = x.regs i :=
    fun i h1' h2' h3' h4' => (rr6 i h1').trans (hrr5 i h1' h2' h3' h4')
  obtain ⟨hhs6, ha6, hap6, hsc6, hd_oth6⟩ := hspec.eq_of_frame3 hv_lt hslot_lt hh_lt hfm6
  obtain ⟨x7, e7, b7, rr7, hact7, fm7⟩ := exec_adjH_actBranch true hspec
    ⟨hv_ne.1, hv_ne.2.1, hv_ne.2.2.1, hv_ne.2.2.2.1, hv_ne.2.2.2.2.1, hv_ne.2.2.2.2.2.2.1,
      hv_ne.2.2.2.2.2.2.2.1⟩
    b6 (by simp) ((hrr6 rOne (by decide) (by decide) (by decide) (by decide)).trans h1)
    ((hrr6 vReg hv_ne.1 hv_ne.2.1 hv_ne.2.2.1 hv_ne.2.2.2.1).trans hv_reg) hv_lt
    ((rr6 rVal (by decide)).trans (by wram_simp)) md6 rfl rfl hact_old
    (hhs6 actCntSlot (by simp)) ha6 hap6 hd_oth6
    ((hhs6 actPtr (by simp)).trans hpa) ((hhs6 actPosPtr (by simp)).trans hpap)
  simp only [↓reduceIte] at e7
  obtain ⟨hhs7, hd7, hsc7, hp7, hadj7⟩ := hspec.eq_of_actFrame fm7
  have hpd7 : x7.mem (base + degPtr) = dB :=
    (hhs7 degPtr (by simp)).trans ((hhs6 degPtr (by simp)).trans hpd)
  have hpsc7 : x7.mem (base + scanPtr) = scB :=
    (hhs7 scanPtr (by simp)).trans ((hhs6 scanPtr (by simp)).trans hpsc)
  have hdv7 : x7.mem (dB + v) = d + 1 := (hd7 v hv_lt).trans md6
  have hscv7 : x7.mem (scB + v) = x.mem (scB + v) := (hsc7 v hv_lt).trans (hsc6 v hv_lt)
  have hv7 : x7.regs vReg = v :=
    ((rr7 vReg hv_ne.1 hv_ne.2.1 hv_ne.2.2.1 hv_ne.2.2.2.1).trans
      (hrr6 vReg hv_ne.1 hv_ne.2.1 hv_ne.2.2.1 hv_ne.2.2.2.1)).trans hv_reg
  obtain ⟨x8, e8, m8, b8, rv8, rr8⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := degPtr) (idxVal := v) (dst := rVal) (idx := vReg)
    (by decide) hv_ne.1 b7 hv7 (hspec.fit_s degPtr (by simp)) (hpd7.symm ▸ by fits)
  rw [hpd7, hdv7] at rv8
  obtain ⟨x9, e9, m9, b9, rv9, rr9⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := scanPtr) (idxVal := v) (dst := rVal2) (idx := vReg)
    (by decide) hv_ne.1 b8 ((rr8 vReg hv_ne.1 hv_ne.2.1).trans hv7)
    (hspec.fit_s scanPtr (by simp)) ((m8 ▸ hpsc7).symm ▸ by fits)
  rw [m8, hpsc7, hscv7] at rv9
  have hrv9 : x9.regs rVal = d + 1 := (rr9 rVal (by decide) (by decide)).trans rv8
  have hsc_br : ∃ y, ExecWithin w
      (.branch (.lt rVal2 rVal) (storeArr scanPtr vReg rVal) (ram[ rVal2 ← rVal2 ])) x9 y 7 ∧
      y.regs rBase = base ∧ (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal2 → y.regs i = x9.regs i) ∧
      y.mem (scB + v) = max (x.mem (scB + v)) (d + 1) ∧
      (∀ a, a ≠ scB + v → y.mem a = x7.mem a) := by
    by_cases hlt : x.mem (scB + v) < d + 1
    · have hc : (Cond.lt rVal2 rVal).Holds x9 := by
        rw [Cond.holds_lt, rv9, hrv9]
        exact hlt
      obtain ⟨y, e10, by_, rry, msc, fmy⟩ := exec_storeArr_step (w := w) (base := base)
        (ptrSlot := scanPtr) (idxVal := v) (val := d + 1) (idx := vReg) (src := rVal)
        hv_ne.1 (by decide) b9
        ((rr9 vReg hv_ne.1 hv_ne.2.2.1).trans ((rr8 vReg hv_ne.1 hv_ne.2.1).trans hv7))
        hrv9 (hspec.fit_s scanPtr (by simp)) ((m9 ▸ m8 ▸ hpsc7).symm ▸ by fits)
      rw [m9, m8, hpsc7] at msc fmy
      exact ⟨y, (e10.branch_pos hc).mono (by omega), by_, fun i hi _ => rry i hi,
        msc.trans (Nat.max_eq_right (le_of_lt hlt)).symm, fmy⟩
    · have hnc : ¬(Cond.lt rVal2 rVal).Holds x9 := by
        rw [Cond.holds_lt, rv9, hrv9]
        exact hlt
      exact ⟨x9, ((exec_nop_step (w := w) rVal2 x9).branch_neg hnc).mono (by omega), b9,
        fun _ _ _ => rfl, by rw [m9, m8, hscv7, Nat.max_eq_left (by omega)],
        fun a _ => by rw [m9, m8]⟩
  obtain ⟨y, e10, by_, rry, hscv_y, fmy⟩ := hsc_br
  have he_exec : ExecWithin w
      (adjHAddSideCode degPtr posPtr adjPtr actPtr actPosPtr actCntSlot scanPtr vReg) x y 68 :=
    (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq e10))))))))).mono
      (by omega)
  clear e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  have hdv_y : y.mem (dB + v) = d + 1 :=
    (fmy _ (hspec.disj_arr.2.2.2 v hv_lt v hv_lt).2.2.1).trans hdv7
  have hd_other : ∀ u < cap, u ≠ v → y.mem (dB + u) = x.mem (dB + u) := fun u hu hne =>
    (fmy _ (hspec.disj_arr.2.2.2 u hu v hv_lt).2.2.1).trans ((hd7 u hu).trans (hd_oth6 u hu hne))
  have hsc_other : ∀ u < cap, u ≠ v → y.mem (scB + u) = x.mem (scB + u) := fun u hu hne =>
    (fmy _ (by omega)).trans ((hsc7 u hu).trans (hsc6 u hu))
  have hpos_h_y : y.mem (pB + h) = d :=
    (fmy _ (hspec.disj_arr.1 v hv_lt h hh_lt).2.2.2.symm).trans
      ((hp7 h hh_lt).trans ((fm6 _ (hspec.disj_arr.1 v hv_lt h hh_lt).1.symm).trans
        ((fm4 _ (hspec.disj_arr.2.2.1 h hh_lt _ hslot_lt)).trans mp2)))
  have hadj_new_y : y.mem (adjB + (v * betaScan + d)) = h + 1 :=
    (fmy _ (hspec.disj_arr.2.1 v hv_lt _ hslot_lt).2.2.2.symm).trans
      ((hadj7 _ hslot_lt).trans ((fm6 _ (hspec.disj_arr.2.1 v hv_lt _ hslot_lt).1.symm).trans
        madj4))
  have hadj_other : ∀ t < cap * betaScan, t ≠ v * betaScan + d →
      y.mem (adjB + t) = x.mem (adjB + t) := fun t ht hne =>
    (fmy _ (hspec.disj_arr.2.1 v hv_lt t ht).2.2.2.symm).trans
      ((hadj7 t ht).trans (hfm6 _ (hspec.disj_arr.2.1 v hv_lt t ht).1.symm (by omega)
        (hspec.disj_arr.2.2.1 h hh_lt t ht).symm))
  have hpos_other : ∀ k < maxE, k ≠ h → y.mem (pB + k) = x.mem (pB + k) := fun k hk hne =>
    (fmy _ (hspec.disj_arr.1 v hv_lt k hk).2.2.2.symm).trans
      ((hp7 k hk).trans (hfm6 _ (hspec.disj_arr.1 v hv_lt k hk).1.symm
        (hspec.disj_arr.2.2.1 k hk _ hslot_lt) (by omega)))
  have hadj_y := hadj_old.update_slot true hv_lt hh_lt hh_lt hend_h hend_h hdv_y hd_other
    (by
      rw [hdv_y, hscv_y]
      exact le_max_right _ _)
    (by
      rw [hscv_y]
      exact max_le (hadj_old.scan_le v hv_lt) (Nat.succ_le_of_lt hd_lt))
    hsc_other hadj_new_y hadj_other hpos_h_y hpos_other ⟨hd_lt, rfl, rfl, rfl, hinH_old⟩
  simp only [↓reduceIte] at hadj_y
  refine ⟨y, he_exec, by_, fun i hi1 hi2 hi3 hi4 =>
      (rry i hi1 hi3).trans ((rr9 i hi1 hi3).trans ((rr8 i hi1 hi2).trans
        ((rr7 i hi1 hi2 hi3 hi4).trans (hrr6 i hi1 hi2 hi3 hi4)))),
    hadj_y,
    hact7.of_eq (fmy _ ((hspec.disj_hdr actCntSlot (by simp)).1 v hv_lt).2.2.2)
      (fun i hi => fmy _ (hspec.disj_arr.2.2.2 i hi v hv_lt).2.2.2.2.1)
      (fun u hu => fmy _ (hspec.disj_arr.2.2.2 u hu v hv_lt).2.2.2.2.2)
      (fun u hu => (fmy _ (hspec.disj_arr.2.2.2 u hu v hv_lt).2.2.1).trans (hd7 u hu)),
    hdv_y, hscv_y, fun u hu hne => ⟨hd_other u hu hne, hsc_other u hu hne⟩,
    fun a h1' h2' h3' h4' h5' h6' h7' => (fmy a h5').trans ((fm7 a h1' h6' h7').trans
      (hfm6 a h4' h3' h2'))⟩

/-- Execution, frame, and invariant preservation for `adjHRemSideCode`. -/
theorem exec_adjHRemSideCode
    {w base degPtr posPtr adjPtr actPtr actPosPtr actCntSlot scanPtr
      cap maxE betaScan v h dB pB adjB aB apB scB : ℕ}
    {vReg : Fin 48}
    (hv_ne : vReg ≠ rPtr ∧ vReg ≠ rVal ∧ vReg ≠ rVal2 ∧ vReg ≠ rVal3 ∧ vReg ≠ rVal4 ∧
      vReg ≠ rTmp1 ∧ vReg ≠ rBase ∧ vReg ≠ rH ∧ vReg ≠ rZero ∧ vReg ≠ rOne ∧ vReg ≠ rBetaScan)
    {endSelf inH : ℕ → ℕ} {x : Data 48}
    (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hv_reg : x.regs vReg = v) (hh_reg : x.regs rH = h) (hbs_reg : x.regs rBetaScan = betaScan)
    (hv_lt : v < cap) (hh_lt : h < maxE)
    (hend_h : endSelf h = v) (hinH_old : inH h = 1)
    (hspec : AdjMemSpec w base degPtr posPtr adjPtr actPtr actPosPtr actCntSlot scanPtr
      cap maxE betaScan dB pB adjB aB apB scB x.mem)
    (hadj_old : AdjSideInv cap maxE betaScan (fun t => x.mem (adjB + t)) (fun k => x.mem (pB + k))
      (fun u => x.mem (dB + u)) (fun u => x.mem (scB + u)) endSelf inH)
    (hact_old : ActInv cap (x.mem (base + actCntSlot)) (fun i => x.mem (aB + i))
      (fun u => x.mem (apB + u)) (fun u => x.mem (dB + u))) :
    ∃ y : Data 48,
      ExecWithin w (adjHRemSideCode degPtr posPtr adjPtr actPtr actPosPtr actCntSlot vReg) x y 78 ∧
      y.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → i ≠ rVal4 → i ≠ rTmp1 →
        y.regs i = x.regs i) ∧
      AdjSideInv cap maxE betaScan (fun t => y.mem (adjB + t)) (fun k => y.mem (pB + k))
        (fun u => y.mem (dB + u)) (fun u => y.mem (scB + u)) endSelf (Function.update inH h 0) ∧
      ActInv cap (y.mem (base + actCntSlot)) (fun i => y.mem (aB + i))
        (fun u => y.mem (apB + u)) (fun u => y.mem (dB + u)) ∧
      1 ≤ x.mem (dB + v) ∧
      y.mem (dB + v) = x.mem (dB + v) - 1 ∧
      (∀ u < cap, u ≠ v → y.mem (dB + u) = x.mem (dB + u)) ∧
      (∀ q < x.mem (pB + h),
        y.mem (adjB + (v * betaScan + q)) = x.mem (adjB + (v * betaScan + q))) ∧
      (∀ a, a ≠ base + actCntSlot → a ≠ dB + v →
        (∀ k < maxE, a ≠ pB + k) → (∀ t < cap * betaScan, a ≠ adjB + t) →
        (∀ i < cap, a ≠ aB + i) → (∀ u < cap, a ≠ apB + u) → y.mem a = x.mem a) := by
  obtain ⟨hpd, hpp, hpadj, hpa, hpap, _⟩ := hspec.ptrs
  obtain ⟨hf_d, hf_p, hf_adj, hf_a, hf_ap, _, hf_m1, hf_b1⟩ := hspec.fit_a
  have hpos_h := hadj_old.pos_valid h hh_lt hinH_old
  rw [hend_h] at hpos_h
  set d := x.mem (dB + v) with hd_def
  set p := x.mem (pB + h) with hp_def
  have hd_pos : 1 ≤ d := by omega
  have hd_le_b : d ≤ betaScan := hadj_old.deg_le v hv_lt
  set d' := d - 1 with hd'_def
  have hlast_slot_lt : v * betaScan + d' < cap * betaScan := by stride_omega
  have hp_slot_lt : v * betaScan + p < cap * betaScan := by stride_omega
  obtain ⟨hLast, hhLast_lt, hadj_last, hin_last, hend_last, hpos_last⟩ :=
    hadj_old.adj_valid v hv_lt d' (by omega)
  obtain ⟨x1, e1, m1, b1, rv1, rr1⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := degPtr) (idxVal := v) (dst := rVal) (idx := vReg)
    (by decide) hv_ne.1 hb hv_reg (hspec.fit_s degPtr (by simp)) (hpd.symm ▸ by fits)
  rw [hpd] at rv1
  have e2 : ExecWithin w (ram[ rVal ← rVal - rOne ] : Code .standard 48) x1
      (x1.set rVal d') 1 :=
    exec_subOne_step rv1 ((rr1 rOne (by decide) (by decide)).trans h1) (by fits)
  have hrr2 : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → (x1.set rVal d').regs i = x.regs i :=
    fun i h1' h2' => by
      dsimp only [Data.set]
      rw [Function.update_of_ne h2']
      exact rr1 i h1' h2'
  obtain ⟨x3, e3, b3, rr3, md3, fm3⟩ := exec_storeArr_step (w := w) (base := base)
    (ptrSlot := degPtr) (idxVal := v) (val := d') (idx := vReg) (src := rVal)
    (x := x1.set rVal d') hv_ne.1 (by decide) (by wram_simp [b1])
    ((hrr2 vReg hv_ne.1 hv_ne.2.1).trans hv_reg) (by wram_simp)
    (hspec.fit_s degPtr (by simp)) ((m1 ▸ hpd).symm ▸ by fits)
  rw [Data.set_mem, m1, hpd] at md3 fm3
  have hrr3 : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → x3.regs i = x.regs i :=
    fun i h1' h2' => (rr3 i h1').trans (hrr2 i h1' h2')
  have hpp3 : x3.mem (base + posPtr) = pB :=
    (fm3 _ ((hspec.disj_hdr posPtr (by simp)).1 v hv_lt).1).trans hpp
  obtain ⟨x4, e4, m4, b4, rv4, rr4⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := posPtr) (idxVal := h) (dst := rVal2) (idx := rH)
    (by decide) (by decide) b3 ((hrr3 rH (by decide) (by decide)).trans hh_reg)
    (hspec.fit_s posPtr (by simp)) (hpp3.symm ▸ by fits)
  rw [hpp3, fm3 _ (hspec.disj_arr.1 v hv_lt h hh_lt).1.symm] at rv4
  have hrv4 : x4.regs rVal = d' :=
    (rr4 rVal (by decide) (by decide)).trans ((rr3 rVal (by decide)).trans (by wram_simp))
  let x5 := (x4.set rVal3 (v * betaScan)).set rTmp1 (v * betaScan + d')
  have e5 : ExecWithin w (ram[ rVal3 ← vReg * rBetaScan; rTmp1 ← rVal3 + rVal ] : Code .standard 48)
      x4 x5 2 :=
    exec_mulAdd_step ((rr4 vReg hv_ne.1 hv_ne.2.2.1).trans ((hrr3 vReg hv_ne.1 hv_ne.2.1).trans
        hv_reg))
      ((rr4 rBetaScan (by decide) (by decide)).trans
        ((hrr3 rBetaScan (by decide) (by decide)).trans hbs_reg))
      hrv4 (by decide) (by fits) (by fits)
  have hpadj5 : x5.mem (base + adjPtr) = adjB :=
    (congrFun m4 _).trans ((fm3 _ ((hspec.disj_hdr adjPtr (by simp)).1 v hv_lt).1).trans hpadj)
  obtain ⟨x6, e6, m6, b6, rv6, rr6⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := adjPtr) (idxVal := v * betaScan + d') (dst := rVal4) (idx := rTmp1)
    (x := x5) (by decide) (by decide) (by wram_simp [x5, b4]) (by wram_simp [x5])
    (hspec.fit_s adjPtr (by simp)) (hpadj5.symm ▸ by fits)
  have hlast_eq6 : x5.mem (adjB + (v * betaScan + d')) = hLast + 1 :=
    (congrFun m4 _).trans ((fm3 _ (hspec.disj_arr.2.1 v hv_lt _ hlast_slot_lt).1.symm).trans
      hadj_last)
  rw [hpadj5, hlast_eq6] at rv6
  have hrv2_6 : x6.regs rVal2 = p :=
    (rr6 rVal2 (by decide) (by decide)).trans (by wram_simp [x5, rv4, hp_def])
  have e7 : ExecWithin w (ram[ rTmp1 ← rVal3 + rVal2 ] : Code .standard 48) x6
      (x6.set rTmp1 (v * betaScan + p)) 1 := by
    refine WP.execWithin ?_
    have hrv3_6 : x6.regs rVal3 = v * betaScan :=
      (rr6 rVal3 (by decide) (by decide)).trans (by wram_simp [x5])
    have hf : Fits w (v * betaScan + p) := by fits
    wram_exec [hrv3_6, hrv2_6, hf]
    rfl
  have hpadj7 : (x6.set rTmp1 (v * betaScan + p)).mem (base + adjPtr) = adjB :=
    (congrFun m6 _).trans hpadj5
  obtain ⟨x8, e8, b8, rr8, madj8, fm8⟩ := exec_storeArr_step (w := w) (base := base)
    (ptrSlot := adjPtr) (idxVal := v * betaScan + p) (val := hLast + 1) (idx := rTmp1)
    (src := rVal4) (x := x6.set rTmp1 (v * betaScan + p)) (by decide) (by decide)
    (by wram_simp [b6]) (by wram_simp) (by wram_simp [rv6])
    (hspec.fit_s adjPtr (by simp)) (hpadj7.symm ▸ by fits)
  rw [hpadj7] at madj8 fm8
  have hrr8 : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → i ≠ rVal4 → i ≠ rTmp1 →
      x8.regs i = x.regs i := fun i h1' h2' h3' h4' h5' h6' => by
    rw [rr8 i h1']
    dsimp only [Data.set]
    rw [Function.update_of_ne h6', rr6 i h1' h5']
    dsimp only [x5, Data.set]
    rw [Function.update_of_ne h6', Function.update_of_ne h4', rr4 i h1' h3']
    exact hrr3 i h1' h2'
  have e9 : ExecWithin w (ram[ rVal4 ← rVal4 - rOne ] : Code .standard 48) x8
      (x8.set rVal4 hLast) 1 :=
    exec_subOne_step (v := hLast + 1) ((rr8 rVal4 (by decide)).trans (by wram_simp [rv6]))
      ((hrr8 rOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1)
      (by fits)
  have hpp9 : (x8.set rVal4 hLast).mem (base + posPtr) = pB :=
    (fm8 _ ((hspec.disj_hdr posPtr (by simp)).2.2 _ hp_slot_lt)).trans
      ((congrFun m6 _).trans ((congrFun m4 _).trans hpp3))
  obtain ⟨x10, e10, b10, rr10, mp10, fm10⟩ := exec_storeArr_step (w := w) (base := base)
    (ptrSlot := posPtr) (idxVal := hLast) (val := p) (idx := rVal4) (src := rVal2)
    (x := x8.set rVal4 hLast) (by decide) (by decide) (by wram_simp [b8]) (by wram_simp)
    (by wram_simp [rr8 rVal2 (by decide), hrv2_6])
    (hspec.fit_s posPtr (by simp)) (hpp9.symm ▸ by fits)
  rw [hpp9] at mp10 fm10
  have hfm10 : ∀ a, a ≠ dB + v → a ≠ adjB + (v * betaScan + p) → a ≠ pB + hLast →
      x10.mem a = x.mem a := fun a h1' h2' h3' =>
    (fm10 a h3').trans ((fm8 a h2').trans ((congrFun m6 a).trans ((congrFun m4 a).trans
      (fm3 a h1'))))
  have hrr10 : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → i ≠ rVal4 → i ≠ rTmp1 →
      x10.regs i = x.regs i := fun i h1' h2' h3' h4' h5' h6' => by
    rw [rr10 i h1']
    dsimp only [Data.set]
    rw [Function.update_of_ne h5']
    exact hrr8 i h1' h2' h3' h4' h5' h6'
  have hrv10 : x10.regs rVal = d' := by
    rw [rr10 rVal (by decide)]
    dsimp only [Data.set]
    rw [Function.update_of_ne (by decide), rr8 rVal (by decide)]
    dsimp only [Data.set]
    rw [Function.update_of_ne (by decide), rr6 rVal (by decide) (by decide)]
    dsimp only [x5, Data.set]
    update_simp
    exact hrv4
  have hdv10 : x10.mem (dB + v) = d' :=
    (fm10 _ (hspec.disj_arr.1 v hv_lt hLast hhLast_lt).1).trans
      ((fm8 _ (hspec.disj_arr.2.1 v hv_lt _ hp_slot_lt).1).trans
        ((congrFun m6 _).trans ((congrFun m4 _).trans md3)))
  obtain ⟨hhs10, ha10, hap10, hsc10, hd_oth10⟩ :=
    hspec.eq_of_frame3 hv_lt hp_slot_lt hhLast_lt hfm10
  obtain ⟨y, e11, by_, rry, hact_y10, fmy⟩ := exec_adjH_actBranch false hspec
    ⟨hv_ne.1, hv_ne.2.1, hv_ne.2.2.1, hv_ne.2.2.2.1, hv_ne.2.2.2.2.2.2.1,
      hv_ne.2.2.2.2.2.2.2.2.1, hv_ne.2.2.2.2.2.2.2.2.2.1⟩
    b10 (fun _ => (hrr10 rZero (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h0)
    ((hrr10 rOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1)
    ((hrr10 vReg hv_ne.1 hv_ne.2.1 hv_ne.2.2.1 hv_ne.2.2.2.1 hv_ne.2.2.2.2.1
      hv_ne.2.2.2.2.2.1).trans hv_reg)
    hv_lt hrv10 hdv10 ⟨hd_pos, rfl⟩ rfl hact_old (hhs10 actCntSlot (by simp)) ha10 hap10 hd_oth10
    ((hhs10 actPtr (by simp)).trans hpa) ((hhs10 actPosPtr (by simp)).trans hpap)
  simp only [Bool.false_eq_true, ↓reduceIte] at e11
  have he_exec : ExecWithin w
      (adjHRemSideCode degPtr posPtr adjPtr actPtr actPosPtr actCntSlot vReg) x y 78 :=
    (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq
      (e10.seq e11)))))))))).mono (by omega)
  clear e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
  obtain ⟨_, hd_eq10, hsc_eq10, hp_eq10, hadj_eq10⟩ := hspec.eq_of_actFrame fmy
  have hdv_y : y.mem (dB + v) = d' := (hd_eq10 v hv_lt).trans hdv10
  have hd_other : ∀ u < cap, u ≠ v → y.mem (dB + u) = x.mem (dB + u) := fun u hu hne =>
    (hd_eq10 u hu).trans (hd_oth10 u hu hne)
  have hsc_eq : ∀ u < cap, y.mem (scB + u) = x.mem (scB + u) := fun u hu =>
    (hsc_eq10 u hu).trans (hsc10 u hu)
  have hadj_vp_y : y.mem (adjB + (v * betaScan + p)) = hLast + 1 :=
    (hadj_eq10 _ hp_slot_lt).trans
      ((fm10 _ (hspec.disj_arr.2.2.1 hLast hhLast_lt _ hp_slot_lt).symm).trans madj8)
  have hpos_last_y : y.mem (pB + hLast) = p := (hp_eq10 hLast hhLast_lt).trans mp10
  have hadj_other : ∀ t < cap * betaScan, t ≠ v * betaScan + p →
      y.mem (adjB + t) = x.mem (adjB + t) := fun t ht hne =>
    (hadj_eq10 t ht).trans (hfm10 _ (hspec.disj_arr.2.1 v hv_lt t ht).1.symm (by omega)
      (hspec.disj_arr.2.2.1 hLast hhLast_lt t ht).symm)
  have hpos_other : ∀ k < maxE, k ≠ hLast → y.mem (pB + k) = x.mem (pB + k) := fun k hk hne =>
    (hp_eq10 k hk).trans (hfm10 _ (hspec.disj_arr.1 v hv_lt k hk).1.symm
      (hspec.disj_arr.2.2.1 k hk _ hp_slot_lt) (by omega))
  have hadj_y := hadj_old.update_slot false hv_lt hh_lt hhLast_lt hend_h hend_last hdv_y hd_other
    (by
      rw [hsc_eq v hv_lt, hdv_y]
      have := hadj_old.scan_ge v hv_lt
      omega)
    ((hsc_eq v hv_lt).symm ▸ hadj_old.scan_le v hv_lt)
    (fun u hu _ => hsc_eq u hu) hadj_vp_y hadj_other hpos_last_y hpos_other
    ⟨hd_pos, rfl, rfl, hinH_old, hin_last, hadj_last, hpos_last⟩
  simp only [Bool.false_eq_true, ↓reduceIte] at hadj_y
  exact ⟨y, he_exec, by_, fun i hi1 hi2 hi3 hi4 hi5 hi6 =>
      (rry i hi1 hi2 hi3 hi4).trans (hrr10 i hi1 hi2 hi3 hi4 hi5 hi6),
    hadj_y, hact_y10.of_eq rfl (fun _ _ => rfl) (fun _ _ => rfl) hd_eq10,
    hd_pos, hdv_y, hd_other, fun q hq => hadj_other _ (by omega) (by omega),
    fun a h1' h2' h3' h4' h5' h6' =>
      (fmy a h1' h5' h6').trans (hfm10 a h2' (h4' _ hp_slot_lt) (h3' hLast hhLast_lt))⟩

private theorem mk_adjSideInv {cap maxE bs adjB posB degB scB endB inHB : ℕ} {mem : ℕ → ℕ}
    (hdeg : ∀ u : Fin cap, mem (degB + u.val) ≤ bs)
    (hsg : ∀ u : Fin cap, mem (degB + u.val) ≤ mem (scB + u.val))
    (hsl : ∀ u : Fin cap, mem (scB + u.val) ≤ bs)
    (hadj : ∀ u : Fin cap, ∀ p < mem (degB + u.val),
      ∃ h : Fin maxE, mem (adjB + u.val * bs + p) = h.val + 1 ∧
        mem (inHB + h.val) = 1 ∧ mem (endB + h.val) = u.val ∧ mem (posB + h.val) = p)
    (hpos : ∀ h : Fin maxE, mem (inHB + h.val) = 1 →
      mem (endB + h.val) < cap ∧ mem (posB + h.val) < mem (degB + mem (endB + h.val)) ∧
        mem (adjB + mem (endB + h.val) * bs + mem (posB + h.val)) = h.val + 1) :
    AdjSideInv cap maxE bs (fun t => mem (adjB + t)) (fun k => mem (posB + k))
      (fun u => mem (degB + u)) (fun u => mem (scB + u))
      (fun k => mem (endB + k)) (fun k => mem (inHB + k)) where
  deg_le u hu := hdeg ⟨u, hu⟩
  scan_ge u hu := hsg ⟨u, hu⟩
  scan_le u hu := hsl ⟨u, hu⟩
  adj_valid u hu p hlt := by
    obtain ⟨h, ha, hi, he, hp'⟩ := hadj ⟨u, hu⟩ p hlt
    exact ⟨h.val, h.isLt, by simpa only [Nat.add_assoc] using ha, hi, he, hp'⟩
  pos_valid h hh hi := by
    obtain ⟨he, hp1, hp2⟩ := hpos ⟨h, hh⟩ hi
    exact ⟨he, hp1, by simpa only [Nat.add_assoc] using hp2⟩

/-- Extract the left-side `AdjSideInv` from `PoolInv` and `SubgraphInv`. -/
theorem SubgraphInv.adjLeft {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (hp : PoolInv P base mem) (hs : SubgraphInv P base mem) :
    AdjSideInv P.nL P.maxEdges P.betaScan
      (fun t => mem (aAdjHL P base + t)) (fun k => mem (aPosHL P base + k))
      (fun u => mem (aDegHL P base + u)) (fun u => mem (aScanDegL P base + u))
      (fun k => mem (aUEnd P base + k)) (fun k => mem (aInH P base + k)) :=
  mk_adjSideInv hs.degHL_le hs.scanDegL_ge hs.scanDegL_le hs.adjHL_valid fun h hi =>
    ⟨(hp.ends_lt h (hs.inH_alive h hi)).1, (hs.posHL_valid h hi).1, (hs.posHL_valid h hi).2⟩

/-- Extract the right-side `AdjSideInv` from `PoolInv` and `SubgraphInv`. -/
theorem SubgraphInv.adjRight {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (hp : PoolInv P base mem) (hs : SubgraphInv P base mem) :
    AdjSideInv P.nR P.maxEdges P.betaScan
      (fun t => mem (aAdjHR P base + t)) (fun k => mem (aPosHR P base + k))
      (fun v => mem (aDegHR P base + v)) (fun v => mem (aScanDegR P base + v))
      (fun k => mem (aVEnd P base + k)) (fun k => mem (aInH P base + k)) :=
  mk_adjSideInv hs.degHR_le hs.scanDegR_ge hs.scanDegR_le hs.adjHR_valid fun h hi =>
    ⟨(hp.ends_lt h (hs.inH_alive h hi)).2, (hs.posHR_valid h hi).1, (hs.posHR_valid h hi).2⟩

/-- Extract the left-side `ActInv` from `SubgraphInv`. -/
theorem SubgraphInv.actLeft {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (hs : SubgraphInv P base mem) :
    ActInv P.nL (mem (base + sActLCnt)) (fun i => mem (aActL P base + i))
      (fun u => mem (aActLPos P base + u)) (fun u => mem (aDegHL P base + u)) where
  cnt_le := hs.actLCnt_le
  act_valid i hi := by
    obtain ⟨u, h1, h2, h3⟩ := hs.actL_valid i hi
    exact ⟨h1.symm ▸ u.isLt, h1.symm ▸ h2, h1.symm ▸ h3⟩
  pos_valid u hu := hs.actLPos_valid ⟨u, hu⟩

/-- Extract the right-side `ActInv` from `SubgraphInv`. -/
theorem SubgraphInv.actRight {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (hs : SubgraphInv P base mem) :
    ActInv P.nR (mem (base + sActRCnt)) (fun i => mem (aActR P base + i))
      (fun v => mem (aActRPos P base + v)) (fun v => mem (aDegHR P base + v)) where
  cnt_le := hs.actRCnt_le
  act_valid i hi := by
    obtain ⟨v, h1, h2, h3⟩ := hs.actR_valid i hi
    exact ⟨h1.symm ▸ v.isLt, h1.symm ▸ h2, h1.symm ▸ h3⟩
  pos_valid v hv := hs.actRPos_valid ⟨v, hv⟩

/-- Extract the left overfull work-stack invariant from `SubgraphInv`. -/
theorem SubgraphInv.ovLStack {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (hs : SubgraphInv P base mem) :
    StackInv P.nL (mem (base + sOvLLen)) (fun i => mem (aOvStackL P base + i))
      (fun u => mem (aInOvL P base + u)) :=
  ⟨hs.ovLLen_le, hs.ovL_mem, hs.ovL_nodup, fun u hu => hs.inOvL_iff ⟨u, hu⟩⟩

/-- Extract the right overfull work-stack invariant from `SubgraphInv`. -/
theorem SubgraphInv.ovRStack {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (hs : SubgraphInv P base mem) :
    StackInv P.nR (mem (base + sOvRLen)) (fun i => mem (aOvStackR P base + i))
      (fun v => mem (aInOvR P base + v)) :=
  ⟨hs.ovRLen_le, hs.ovR_mem, hs.ovR_nodup, fun v hv => hs.inOvR_iff ⟨v, hv⟩⟩

/-- Extract the left lazy-scan work-stack invariant from `SubgraphInv`. -/
theorem SubgraphInv.scLStack {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (hs : SubgraphInv P base mem) :
    StackInv P.nL (mem (base + sScLLen)) (fun i => mem (aScStackL P base + i))
      (fun u => mem (aInScL P base + u)) :=
  ⟨hs.scLLen_le, hs.scL_mem, hs.scL_nodup, fun u hu => hs.inScL_iff ⟨u, hu⟩⟩

/-- Extract the right lazy-scan work-stack invariant from `SubgraphInv`. -/
theorem SubgraphInv.scRStack {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (hs : SubgraphInv P base mem) :
    StackInv P.nR (mem (base + sScRLen)) (fun i => mem (aScStackR P base + i))
      (fun v => mem (aInScR P base + v)) :=
  ⟨hs.scRLen_le, hs.scR_mem, hs.scR_nodup, fun v hv => hs.inScR_iff ⟨v, hv⟩⟩

/-- Extract the left (`isLeft = true`) or right (`isLeft = false`) `AdjSideInv` from
`SubgraphInv`. -/
theorem SubgraphInv.adjSide (isLeft : Bool) {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (hs : SubgraphInv P base mem) (hp : PoolInv P base mem) :
    AdjSideInv (if isLeft then P.nL else P.nR) P.maxEdges P.betaScan
      (fun t => mem ((if isLeft then aAdjHL P base else aAdjHR P base) + t))
      (fun k => mem ((if isLeft then aPosHL P base else aPosHR P base) + k))
      (fun u => mem ((if isLeft then aDegHL P base else aDegHR P base) + u))
      (fun u => mem ((if isLeft then aScanDegL P base else aScanDegR P base) + u))
      (fun k => mem ((if isLeft then aUEnd P base else aVEnd P base) + k))
      (fun k => mem (aInH P base + k)) := by
  cases isLeft
  · exact hs.adjRight hp
  · exact hs.adjLeft hp

attribute [local wram_arith]
  sOvLLen sOvRLen sScLLen sScRLen aLeftBase aRightBase aAdjHL
  aOvStackL aInOvL aScStackL aInScL aOvStackR aInOvR aScStackR aInScR

/-- Transport any of the four EDCS work-stack invariants across memories agreeing on that stack's
length slot and stack/flag region. -/
theorem edcs_stackInv_of_eq (isOv isLeft : Bool) {P : Params} {base : ℕ} {mx ms : ℕ → ℕ}
    (hs : SubgraphInv P base mx)
    (hreg_eq : ∀ a, (base + (if isOv then (if isLeft then sOvLLen else sOvRLen)
        else (if isLeft then sScLLen else sScRLen)) = a ∨
      ((if isOv then (if isLeft then aOvStackL P base else aOvStackR P base)
        else (if isLeft then aScStackL P base else aScStackR P base)) ≤ a ∧
        a < (if isOv then (if isLeft then aScStackL P base else aScStackR P base)
          else (if isLeft then aRightBase P base else aAdjHL P base)))) → ms a = mx a) :
    StackInv (if isLeft then P.nL else P.nR)
      (ms (base + if isOv then (if isLeft then sOvLLen else sOvRLen)
        else (if isLeft then sScLLen else sScRLen)))
      (fun i => ms ((if isOv then (if isLeft then aOvStackL P base else aOvStackR P base)
        else (if isLeft then aScStackL P base else aScStackR P base)) + i))
      (fun w' => ms ((if isOv then (if isLeft then aInOvL P base else aInOvR P base)
        else (if isLeft then aInScL P base else aInScR P base)) + w')) := by
  have _ := hs.ovLLen_le
  have _ := hs.ovRLen_le
  have _ := hs.scLLen_le
  have _ := hs.scRLen_le
  cases isOv <;> cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hreg_eq ⊢
  · exact hs.scRStack.of_eq (hreg_eq _ (Or.inl rfl))
      (fun _ _ => hreg_eq _ (by wram_omega)) (fun _ _ => hreg_eq _ (by wram_omega))
  · exact hs.scLStack.of_eq (hreg_eq _ (Or.inl rfl))
      (fun _ _ => hreg_eq _ (by wram_omega)) (fun _ _ => hreg_eq _ (by wram_omega))
  · exact hs.ovRStack.of_eq (hreg_eq _ (Or.inl rfl))
      (fun _ _ => hreg_eq _ (by wram_omega)) (fun _ _ => hreg_eq _ (by wram_omega))
  · exact hs.ovLStack.of_eq (hreg_eq _ (Or.inl rfl))
      (fun _ _ => hreg_eq _ (by wram_omega)) (fun _ _ => hreg_eq _ (by wram_omega))

/-- Reassemble `SubgraphInv` from its decomposed `AdjSideInv`, `ActInv`, and `StackInv` parts. -/
theorem SubgraphInv.of_parts {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (hbool : ∀ h : Fin P.maxEdges, mem (aInH P base + h.val) = 0 ∨ mem (aInH P base + h.val) = 1)
    (hal : ∀ h : Fin P.maxEdges, mem (aInH P base + h.val) = 1 → mem (aAlive P base + h.val) = 1)
    (hnum : mem (base + sNumH) = (Finset.univ.filter fun h : Fin P.maxEdges =>
      mem (aInH P base + h.val) = 1).card)
    (hL : AdjSideInv P.nL P.maxEdges P.betaScan (fun t => mem (aAdjHL P base + t))
      (fun k => mem (aPosHL P base + k)) (fun u => mem (aDegHL P base + u))
      (fun u => mem (aScanDegL P base + u)) (fun k => mem (aUEnd P base + k))
      (fun k => mem (aInH P base + k)))
    (hR : AdjSideInv P.nR P.maxEdges P.betaScan (fun t => mem (aAdjHR P base + t))
      (fun k => mem (aPosHR P base + k)) (fun v => mem (aDegHR P base + v))
      (fun v => mem (aScanDegR P base + v)) (fun k => mem (aVEnd P base + k))
      (fun k => mem (aInH P base + k)))
    (haL : ActInv P.nL (mem (base + sActLCnt)) (fun i => mem (aActL P base + i))
      (fun u => mem (aActLPos P base + u)) (fun u => mem (aDegHL P base + u)))
    (haR : ActInv P.nR (mem (base + sActRCnt)) (fun i => mem (aActR P base + i))
      (fun v => mem (aActRPos P base + v)) (fun v => mem (aDegHR P base + v)))
    (hoL : StackInv P.nL (mem (base + sOvLLen)) (fun i => mem (aOvStackL P base + i))
      (fun u => mem (aInOvL P base + u)))
    (hoR : StackInv P.nR (mem (base + sOvRLen)) (fun i => mem (aOvStackR P base + i))
      (fun v => mem (aInOvR P base + v)))
    (hsL : StackInv P.nL (mem (base + sScLLen)) (fun i => mem (aScStackL P base + i))
      (fun u => mem (aInScL P base + u)))
    (hsR : StackInv P.nR (mem (base + sScRLen)) (fun i => mem (aScStackR P base + i))
      (fun v => mem (aInScR P base + v))) :
    SubgraphInv P base mem where
  inH_bool := hbool
  inH_alive := hal
  numH_eq := hnum
  degHL_le u := hL.deg_le u.val u.isLt
  degHR_le v := hR.deg_le v.val v.isLt
  scanDegL_ge u := hL.scan_ge u.val u.isLt
  scanDegL_le u := hL.scan_le u.val u.isLt
  scanDegR_ge v := hR.scan_ge v.val v.isLt
  scanDegR_le v := hR.scan_le v.val v.isLt
  adjHL_valid u p hp := by
    obtain ⟨h, hh, h1, h2, h3, h4⟩ := hL.adj_valid u.val u.isLt p hp
    exact ⟨⟨h, hh⟩, by simpa only [Nat.add_assoc] using h1, h2, h3, h4⟩
  posHL_valid h hh :=
    let p := hL.pos_valid h.val h.isLt hh
    ⟨p.2.1, by simpa only [Nat.add_assoc] using p.2.2⟩
  adjHR_valid v p hp := by
    obtain ⟨h, hh, h1, h2, h3, h4⟩ := hR.adj_valid v.val v.isLt p hp
    exact ⟨⟨h, hh⟩, by simpa only [Nat.add_assoc] using h1, h2, h3, h4⟩
  posHR_valid h hh :=
    let p := hR.pos_valid h.val h.isLt hh
    ⟨p.2.1, by simpa only [Nat.add_assoc] using p.2.2⟩
  actLCnt_le := haL.cnt_le
  actL_valid i hi := by
    obtain ⟨h1, h2, h3⟩ := haL.act_valid i hi
    exact ⟨⟨_, h1⟩, rfl, h2, h3⟩
  actLPos_valid u := haL.pos_valid u.val u.isLt
  actRCnt_le := haR.cnt_le
  actR_valid j hj := by
    obtain ⟨h1, h2, h3⟩ := haR.act_valid j hj
    exact ⟨⟨_, h1⟩, rfl, h2, h3⟩
  actRPos_valid v := haR.pos_valid v.val v.isLt
  ovLLen_le := hoL.len_le
  ovL_mem := hoL.mem_valid
  ovL_nodup := hoL.nodup
  inOvL_iff u := hoL.flag_iff u.val u.isLt
  ovRLen_le := hoR.len_le
  ovR_mem := hoR.mem_valid
  ovR_nodup := hoR.nodup
  inOvR_iff v := hoR.flag_iff v.val v.isLt
  scLLen_le := hsL.len_le
  scL_mem := hsL.mem_valid
  scL_nodup := hsL.nodup
  inScL_iff u := hsL.flag_iff u.val u.isLt
  scRLen_le := hsR.len_le
  scR_mem := hsR.mem_valid
  scR_nodup := hsR.nodup
  inScR_iff v := hsR.flag_iff v.val v.isLt

/-- Execution, frame, and stack invariant preservation for `maybePushScCode`. -/
theorem exec_maybePushScCode
    {w base scanPtr degPtr flagPtr stackPtr lenSlot cap v gamma scB dB fB sB : ℕ}
    {vReg : Fin 48}
    (hv_ne : vReg ≠ rPtr ∧ vReg ≠ rVal ∧ vReg ≠ rVal2 ∧ vReg ≠ rBase ∧ vReg ≠ rZero ∧
      vReg ≠ rOne ∧ vReg ≠ rGamma)
    {x : Data 48} (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hv_reg : x.regs vReg = v) (hg_reg : x.regs rGamma = gamma) (hv_lt : v < cap)
    (hptrs : x.mem (base + scanPtr) = scB ∧ x.mem (base + degPtr) = dB ∧
      x.mem (base + flagPtr) = fB ∧ x.mem (base + stackPtr) = sB)
    (hdisj_sf : ∀ a b, a < cap → b < cap → sB + a ≠ fB + b)
    (hdisj_len : ∀ a < cap, base + lenSlot ≠ sB + a ∧ base + lenSlot ≠ fB + a)
    (hdisj_ptrs : ∀ a < cap, base + flagPtr ≠ fB + a ∧ base + stackPtr ≠ fB + a ∧
      base + flagPtr ≠ sB + a ∧ base + stackPtr ≠ sB + a ∧
      base + lenSlot ≠ base + flagPtr ∧ base + lenSlot ≠ base + stackPtr)
    (hs : StackInv cap (x.mem (base + lenSlot)) (fun i => x.mem (sB + i)) (fun u => x.mem (fB + u)))
    (hfit_s : Fits w (base + scanPtr) ∧ Fits w (base + degPtr) ∧ Fits w (base + flagPtr) ∧
      Fits w (base + stackPtr) ∧ Fits w (base + lenSlot))
    (hfit_a : Fits w (scB + cap) ∧ Fits w (dB + cap) ∧ Fits w (fB + cap) ∧ Fits w (sB + cap))
    (hfit_diff : Fits w (x.mem (scB + v) - x.mem (dB + v))) :
    ∃ y : Data 48,
      ExecWithin w (maybePushScCode scanPtr degPtr flagPtr stackPtr lenSlot vReg) x y 40 ∧
      y.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → y.regs i = x.regs i) ∧
      StackInv cap (y.mem (base + lenSlot)) (fun i => y.mem (sB + i)) (fun u => y.mem (fB + u)) ∧
      (gamma < x.mem (scB + v) - x.mem (dB + v) → y.mem (fB + v) = 1) ∧
      (x.mem (fB + v) = 1 → y.mem (fB + v) = 1) ∧
      y.mem (base + lenSlot) ≤ x.mem (base + lenSlot) + 1 ∧
      (∀ a, a ≠ base + lenSlot → a ≠ fB + v → (∀ i < cap, a ≠ sB + i) →
        y.mem a = x.mem a) := by
  obtain ⟨hpsc, hpd, hpf, hps⟩ := hptrs
  obtain ⟨hf_sc, hf_d, hf_f, hf_s, hf_l⟩ := hfit_s
  obtain ⟨ha_sc, ha_d, ha_f, ha_s⟩ := hfit_a
  obtain ⟨x1, e1, m1, b1, rv1, rr1⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := scanPtr) (idxVal := v) (dst := rVal) (idx := vReg)
    (by decide) hv_ne.1 hb hv_reg hf_sc (hpsc.symm ▸ by fits)
  rw [hpsc] at rv1
  have hv1 : x1.regs vReg = v := (rr1 vReg hv_ne.1 hv_ne.2.1).trans hv_reg
  obtain ⟨x2, e2, m2, b2, rv2, rr2⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := degPtr) (idxVal := v) (dst := rVal2) (idx := vReg)
    (by decide) hv_ne.1 b1 hv1 hf_d ((m1 ▸ hpd).symm ▸ by fits)
  rw [m1, hpd] at rv2
  have hrv1_2 : x2.regs rVal = x.mem (scB + v) := (rr2 rVal (by decide) (by decide)).trans rv1
  let x3 := x2.set rVal (x.mem (scB + v) - x.mem (dB + v))
  have e3 : ExecWithin w (ram[ rVal ← rVal - rVal2 ] : Code .standard 48) x2 x3 1 := by
    refine WP.execWithin ?_
    wram_exec [hrv1_2, rv2, hfit_diff]
    rfl
  have hrr3 : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → x3.regs i = x.regs i :=
    fun i h1' h2' h3' => by
      dsimp only [x3, Data.set]
      rw [Function.update_of_ne h2']
      exact (rr2 i h1' h3').trans (rr1 i h1' h2')
  have hg3 : x3.regs rGamma = gamma :=
    (hrr3 rGamma (by decide) (by decide) (by decide)).trans hg_reg
  have hm3 : x3.mem = x.mem := m2.trans m1
  by_cases hgt : gamma < x.mem (scB + v) - x.mem (dB + v)
  · have hc : (Cond.lt rGamma rVal).Holds x3 := by
      rw [Cond.holds_lt, hg3]
      simpa [x3] using hgt
    obtain ⟨y, e4, by_, rry, hsy, hfv1, hlen_le, fmy⟩ := exec_pushStackCode (w := w) (base := base)
      (flagPtrSlot := flagPtr) (stackPtrSlot := stackPtr) (lenSlot := lenSlot) (cap := cap) (v := v)
      (sBase := sB) (fBase := fB) (vReg := vReg)
      ⟨hv_ne.1, hv_ne.2.1, hv_ne.2.2.2.1, hv_ne.2.2.2.2.1, hv_ne.2.2.2.2.2.1⟩
      (by wram_simp [x3, b2])
      ((hrr3 rZero (by decide) (by decide) (by decide)).trans h0)
      ((hrr3 rOne (by decide) (by decide) (by decide)).trans h1)
      ((hrr3 vReg hv_ne.1 hv_ne.2.1 hv_ne.2.2.1).trans hv_reg)
      hv_lt (hm3 ▸ hps) (hm3 ▸ hpf)
      hdisj_sf hdisj_len hdisj_ptrs (hm3 ▸ hs) ⟨hf_f, hf_s, hf_l⟩ ⟨ha_f, ha_s⟩
    rw [hm3] at hlen_le fmy
    refine ⟨y, (e1.seq (e2.seq (e3.seq (e4.branch_pos hc)))).mono (by omega), by_,
      fun i hi1 hi2 hi3 => (rry i hi1 hi2).trans (hrr3 i hi1 hi2 hi3),
      hsy, fun _ => hfv1, fun _ => hfv1, hlen_le, fmy⟩
  · have hnc : ¬(Cond.lt rGamma rVal).Holds x3 := by
      rw [Cond.holds_lt, hg3]
      simpa [x3] using hgt
    have e4 := exec_nop_step (w := w) rVal x3
    refine ⟨x3, (e1.seq (e2.seq (e3.seq (e4.branch_neg hnc)))).mono (by omega),
      by wram_simp [x3, b2], hrr3,
      hm3 ▸ hs, fun hc => absurd hc hgt, fun h1' => hm3 ▸ h1',
      hm3 ▸ Nat.le_succ _, fun _ _ _ _ => congrFun hm3 _⟩

end Cslib.Algorithms.WordRAM.DynamicMatching.EDCS

end
