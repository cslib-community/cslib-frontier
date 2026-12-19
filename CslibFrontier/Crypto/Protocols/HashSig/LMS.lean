/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.HashSig.LMOTS
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD

/-!
# Leighton-Micali Signatures and Hierarchical Signatures (LMS / HSS, RFC 8554 Sections 5–6)

This module formalizes the RFC 8554 stateful hash-based signature schemes `LMS` (Section 5) and
multi-tree `HSS` (Section 6) on top of `LMOTS.lean`, together with a concrete stateful `EUF-CMA`
security reduction and fixed-parameter strict-PPT efficiency certificates:

1. **LMS 1-indexed Merkle tree and domain separation (RFC 8554 Section 5.3):** `LMSParams`,
   `lmsLeafHash` (`D_LEAF = 0x8282`), `lmsInternalHash` (`D_INTR = 0x8383`), domain-separation
   theorems (`lmsLeafHashInput_ne_internal`), recursive tree construction (`lmsNode`,
   `lmsTreeRoot`), authentication paths (`lmsAuthPath`, `lmsRootFromLeaf`), exact path
   completeness (`lmsRootFromLeaf_authPath`), and deterministic Merkle collision extraction
   (`extractLMSMerkleCollision`, `extractLMSMerkleCollision_spec`).
2. **Stateful LMS signer and HSS multi-tree certification (RFC 8554 Sections 5–6):**
   `LMSSecretKey` with explicit leaf index `idx`, exhaustion guard (`lmsSign_exhausted`),
   monotonic state transition `idx ↦ idx + 1` (`lmsSign_idx_succ`), honest completeness for every
   leaf `idx < 2 ^ h` (`lmsVerify_lmsSign`), and multi-level `HSS` certification (`hssSign`,
   `hssVerify`, `hssVerify_hssSign`).
3. **Stateful `q`-query `EUF-CMA` reduction:** adaptive stateful game (`lmsEufCmaGame`) signing
   sequentially on unused leaves `0, …, q - 1` (`q ≤ 2 ^ h`), explicit Merkle collision reduction
   (`lmsTCRFinder`), explicit per-leaf LM-OTS reduction (`lmsOTSForgerAt`), concrete bounds
   (`lms_eufCma_bound` and end-to-end `lms_eufCma_concrete_bound` chaining
   `lmots_oneTime_eufCma_bound`), and strict-PPT certificates (`isPPTOn_lmsTCRFinder`,
   `isPPT_lmsOTSForgerAt`).

## References

* D. McGrew, M. Curcio, and S. Fluhrer, *Leighton-Micali Hash-Based Signatures*, IETF RFC 8554
  (April 2019), Sections 5 and 6.
-/

public section

namespace Cslib.Crypto.Protocols.HashSig

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. RFC 8554 Section 5 LMS Merkle tree, domain separation, and collision extraction -/

/-- RFC 8554 Section 5.1 LMS parameter set: an underlying `LMOTSParams` and tree height `h` with
`2 ^ h < 2 ^ 31` so all 1-indexed heap node numbers `1, …, 2^(h+1) - 1` fit in `u32str(r)`. -/
structure LMSParams where
  /-- Underlying LM-OTS one-time signature parameter set. -/
  ots : LMOTSParams
  /-- Merkle tree height `h` (`2 ^ h` one-time keys). -/
  h : ℕ
  /-- `2 ^ h < 2 ^ 31`, guaranteeing every 1-indexed tree node fits in 32 bits. -/
  h_lt : 2 ^ h < 2 ^ 31

namespace LMSParams

/-- Number of leaves `2 ^ h` fits strictly below `2 ^ 32`. -/
theorem two_pow_h_lt (p : LMSParams) : 2 ^ p.h < 2 ^ 32 :=
  lt_trans p.h_lt (by decide)

/-- Every 1-indexed heap node `2 ^ (h - l) + pos` (with `pos < 2 ^ (h - l)`) fits in 32 bits. -/
theorem node_lt (p : LMSParams) {l pos : ℕ} (hpos : pos < 2 ^ (p.h - l)) :
    2 ^ (p.h - l) + pos < 2 ^ 32 := by
  have hle : 2 ^ (p.h - l) ≤ 2 ^ p.h := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have hlt := p.h_lt
  omega

/-- Standard RFC 8554 Table 2 `LMS_SHA256_M32_H5` paired with `LMOTS_SHA256_N32_W4`. -/
@[expose] def sha256M32H5 : LMSParams :=
  ⟨LMOTSParams.sha256N32W4, 5, by decide⟩

/-- Standard RFC 8554 Table 2 `LMS_SHA256_M32_H10` paired with `LMOTS_SHA256_N32_W4`. -/
@[expose] def sha256M32H10 : LMSParams :=
  ⟨LMOTSParams.sha256N32W4, 10, by decide⟩

end LMSParams

private example :
    2 ^ LMSParams.sha256M32H5.h = 32 ∧ 2 ^ LMSParams.sha256M32H10.h = 1024 := by
  decide

/-- RFC 8554 Section 5.3 leaf hash preimage `I || u32str(r) || D_LEAF || OTS_PUB`. -/
@[expose] def lmsLeafHashInput (ident : List Byte) (r : Fin (2 ^ 32)) (otsPK : List Byte) :
    List Byte :=
  ident ++ u32Bytes r ++ lmsDLeaf ++ otsPK

/-- RFC 8554 Section 5.3 internal node hash preimage
`I || u32str(r) || D_INTR || left || right`. -/
@[expose] def lmsInternalHashInput (ident : List Byte) (r : Fin (2 ^ 32))
    (left right : List Byte) : List Byte :=
  ident ++ u32Bytes r ++ lmsDIntr ++ left ++ right

/-- RFC 8554 Section 5.3 leaf hash `T[r] = H(I || u32str(r) || D_LEAF || OTS_PUB)`. -/
@[expose] def lmsLeafHash (spec : LMOTSHashSpec) (ident : List Byte) (r : Fin (2 ^ 32))
    (otsPK : List Byte) : List Byte :=
  spec.h (lmsLeafHashInput ident r otsPK)

/-- RFC 8554 Section 5.3 internal node hash
`T[r] = H(I || u32str(r) || D_INTR || left || right)`. -/
@[expose] def lmsInternalHash (spec : LMOTSHashSpec) (ident : List Byte) (r : Fin (2 ^ 32))
    (left right : List Byte) : List Byte :=
  spec.h (lmsInternalHashInput ident r left right)

/-- **LMS leaf vs. internal domain separation**: on 16-byte identifiers `I`, leaf hash inputs
(`D_LEAF = 0x8282`) are disjoint from internal node hash inputs (`D_INTR = 0x8383`). -/
theorem lmsLeafHashInput_ne_internal {ident₁ ident₂ otsPK left right : List Byte}
    (hI₁ : ident₁.length = 16) (hI₂ : ident₂.length = 16)
    (r₁ r₂ : Fin (2 ^ 32)) :
    lmsLeafHashInput ident₁ r₁ otsPK ≠ lmsInternalHashInput ident₂ r₂ left right := by
  intro h
  unfold lmsLeafHashInput lmsInternalHashInput at h
  have htake := congrArg (List.take 22) h
  have h1 : (ident₁ ++ u32Bytes r₁ ++ lmsDLeaf).length = 22 := by
    simp [hI₁, lmsDLeaf]
  have h2 : (ident₂ ++ u32Bytes r₂ ++ lmsDIntr).length = 22 := by
    simp [hI₂, lmsDIntr]
  rw [List.append_assoc (ident₂ ++ u32Bytes r₂ ++ lmsDIntr),
    List.take_left' h1, List.take_left' h2] at htake
  have hd : lmsDLeaf = lmsDIntr := (List.append_inj' htake (by simp [lmsDLeaf, lmsDIntr])).2
  exact absurd hd (by decide)

/-- Bottom-up 1-indexed LMS Merkle tree node at height `level` (`0` = leaves, `h` = root) and
0-based horizontal index `pos < 2 ^ (h - level)`, carrying RFC 8554 node number
`r = 2 ^ (h - level) + pos`. -/
@[expose] def lmsNode (spec : LMOTSHashSpec) (params : LMSParams) (ident : List Byte)
    (leaves : Fin (2 ^ params.h) → List Byte) :
    (level : ℕ) → (pos : ℕ) → level ≤ params.h → pos < 2 ^ (params.h - level) → List Byte
  | 0, pos, _, hpos =>
      let r : Fin (2 ^ 32) := ⟨2 ^ params.h + pos, params.node_lt (l := 0) hpos⟩
      lmsLeafHash spec ident r (leaves ⟨pos, by simpa using hpos⟩)
  | l + 1, pos, hle, hpos =>
      let r : Fin (2 ^ 32) := ⟨2 ^ (params.h - (l + 1)) + pos, params.node_lt hpos⟩
      let hchild := two_mul_lt_pow_sub hle hpos
      let left := lmsNode spec params ident leaves l (2 * pos) (by omega) (by omega)
      let right := lmsNode spec params ident leaves l (2 * pos + 1) (by omega) hchild
      lmsInternalHash spec ident r left right

/-- Every LMS Merkle tree node has exact byte length `spec.n`. -/
@[simp, scoped grind =] theorem lmsNode_length (spec : LMOTSHashSpec) (params : LMSParams)
    (ident : List Byte) (leaves : Fin (2 ^ params.h) → List Byte)
    (level pos : ℕ) (hle : level ≤ params.h) (hpos : pos < 2 ^ (params.h - level)) :
    (lmsNode spec params ident leaves level pos hle hpos).length = spec.n := by
  cases level <;> simp [lmsNode, lmsLeafHash, lmsInternalHash]

/-- RFC 8554 Section 5.3 LMS Merkle root `T[1]`. -/
@[expose] def lmsTreeRoot (spec : LMOTSHashSpec) (params : LMSParams) (ident : List Byte)
    (leaves : Fin (2 ^ params.h) → List Byte) : List Byte :=
  lmsNode spec params ident leaves params.h 0 (le_refl _) (by simp)

/-- Every LMS Merkle root has exact byte length `spec.n`. -/
@[simp, scoped grind =] theorem lmsTreeRoot_length (spec : LMOTSHashSpec) (params : LMSParams)
    (ident : List Byte) (leaves : Fin (2 ^ params.h) → List Byte) :
    (lmsTreeRoot spec params ident leaves).length = spec.n :=
  lmsNode_length ..

/-- RFC 8554 Section 5.4 authentication path for leaf `q`: sibling nodes at heights
`0, …, h - 1`. -/
@[expose] def lmsAuthPath (spec : LMOTSHashSpec) (params : LMSParams) (ident : List Byte)
    (leaves : Fin (2 ^ params.h) → List Byte) (q : Fin (2 ^ params.h)) :
    Fin params.h → List Byte := fun l =>
  lmsNode spec params ident leaves l.val (merkleSiblingPos (q.val / 2 ^ l.val))
    (Nat.le_of_lt l.isLt) (merkleSiblingPos_lt l.isLt (div_two_pow_lt q.isLt))

/-- Climb `k` levels up an LMS Merkle authentication path starting from leaf digest `leafHash`. -/
@[expose] def lmsClimb (spec : LMOTSHashSpec) (params : LMSParams) (ident : List Byte)
    (q : Fin (2 ^ params.h)) (leafHash : List Byte) (path : Fin params.h → List Byte) :
    (k : ℕ) → k ≤ params.h → List Byte
  | 0, _ => leafHash
  | l + 1, hle =>
      let cur := lmsClimb spec params ident q leafHash path l (by omega)
      let pos := q.val / 2 ^ l
      let parentPos := q.val / 2 ^ (l + 1)
      let r : Fin (2 ^ 32) := ⟨2 ^ (params.h - (l + 1)) + parentPos,
        params.node_lt (div_two_pow_lt q.isLt)⟩
      let sib := path ⟨l, by omega⟩
      if pos % 2 = 0 then lmsInternalHash spec ident r cur sib
      else lmsInternalHash spec ident r sib cur

/-- Reconstruct the LMS root from leaf index `q`, candidate LM-OTS public key `otsPK`, and
authentication path `path` (RFC 8554 Algorithm 6b). -/
@[expose] def lmsRootFromLeaf (spec : LMOTSHashSpec) (params : LMSParams) (ident : List Byte)
    (q : Fin (2 ^ params.h)) (otsPK : List Byte) (path : Fin params.h → List Byte) : List Byte :=
  let leafR : Fin (2 ^ 32) :=
    ⟨2 ^ params.h + q.val, params.node_lt (l := 0) (by simp)⟩
  lmsClimb spec params ident q (lmsLeafHash spec ident leafR otsPK) path params.h (le_refl _)

private theorem lmsClimb_length (spec : LMOTSHashSpec) (params : LMSParams) (ident : List Byte)
    (q : Fin (2 ^ params.h)) {leafHash : List Byte} (hleaf : leafHash.length = spec.n)
    (path : Fin params.h → List Byte) (k : ℕ) (hk : k ≤ params.h) :
    (lmsClimb spec params ident q leafHash path k hk).length = spec.n := by
  cases k with
  | zero => exact hleaf
  | succ l =>
    simp only [lmsClimb]
    split_ifs <;> simp [lmsInternalHash]

private theorem lmsNode_congr_pos (spec : LMOTSHashSpec) (params : LMSParams) (ident : List Byte)
    (leaves : Fin (2 ^ params.h) → List Byte) (level : ℕ) {p₁ p₂ : ℕ} (hp : p₁ = p₂)
    (hle : level ≤ params.h) (h₁ : p₁ < 2 ^ (params.h - level))
    (h₂ : p₂ < 2 ^ (params.h - level)) :
    lmsNode spec params ident leaves level p₁ hle h₁ =
      lmsNode spec params ident leaves level p₂ hle h₂ := by
  subst hp; rfl

private theorem lmsClimb_authPath (spec : LMOTSHashSpec) (params : LMSParams) (ident : List Byte)
    (leaves : Fin (2 ^ params.h) → List Byte) (q : Fin (2 ^ params.h)) (k : ℕ)
    (hk : k ≤ params.h) :
    let leafR : Fin (2 ^ 32) :=
      ⟨2 ^ params.h + q.val, params.node_lt (l := 0) (by simp)⟩
    lmsClimb spec params ident q (lmsLeafHash spec ident leafR (leaves q))
      (lmsAuthPath spec params ident leaves q) k hk =
      lmsNode spec params ident leaves k (q.val / 2 ^ k) hk (div_two_pow_lt q.isLt) := by
  induction k with
  | zero =>
    simp only [lmsClimb, lmsNode, Nat.pow_zero, Nat.div_one]
  | succ l ih =>
    simp only [lmsClimb, lmsNode, lmsAuthPath]
    rw [ih (by omega)]
    have hdiv : q.val / 2 ^ l / 2 = q.val / 2 ^ (l + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
    by_cases heven : (q.val / 2 ^ l) % 2 = 0
    · have hlEq : q.val / 2 ^ l = 2 * (q.val / 2 ^ (l + 1)) := by omega
      have hrEq : merkleSiblingPos (q.val / 2 ^ l) = 2 * (q.val / 2 ^ (l + 1)) + 1 := by
        simp only [merkleSiblingPos, heven, ↓reduceIte]; omega
      simp only [heven, ↓reduceIte]
      rw [lmsNode_congr_pos _ _ _ _ _ hlEq, lmsNode_congr_pos _ _ _ _ _ hrEq]
    · have hlEq : merkleSiblingPos (q.val / 2 ^ l) = 2 * (q.val / 2 ^ (l + 1)) := by
        simp only [merkleSiblingPos, heven, ↓reduceIte]; omega
      have hrEq : q.val / 2 ^ l = 2 * (q.val / 2 ^ (l + 1)) + 1 := by omega
      simp only [heven, ↓reduceIte]
      rw [lmsNode_congr_pos _ _ _ _ _ hlEq, lmsNode_congr_pos _ _ _ _ _ hrEq]

/-- **LMS authentication path completeness**: climbing from any honest leaf `leaves q` along
`lmsAuthPath` recovers `lmsTreeRoot`. -/
theorem lmsRootFromLeaf_authPath (spec : LMOTSHashSpec) (params : LMSParams) (ident : List Byte)
    (leaves : Fin (2 ^ params.h) → List Byte) (q : Fin (2 ^ params.h)) :
    lmsRootFromLeaf spec params ident q (leaves q) (lmsAuthPath spec params ident leaves q) =
      lmsTreeRoot spec params ident leaves := by
  have h := lmsClimb_authPath spec params ident leaves q params.h (le_refl _)
  have hzero : q.val / 2 ^ params.h = 0 := Nat.div_eq_of_lt q.isLt
  simpa only [lmsRootFromLeaf, lmsTreeRoot] using
    h.trans (lmsNode_congr_pos spec params ident leaves params.h hzero _ _ _)

private def findLMSClimbCollision (spec : LMOTSHashSpec) (params : LMSParams) (ident : List Byte)
    (leaves : Fin (2 ^ params.h) → List Byte) (q : Fin (2 ^ params.h)) (leafHash : List Byte)
    (path : Fin params.h → List Byte) : (k : ℕ) → k ≤ params.h → LMOTSHashCollision
  | 0, _ => ⟨[], []⟩
  | l + 1, hle =>
      let curL := lmsClimb spec params ident q leafHash path l (by omega)
      let honL := lmsNode spec params ident leaves l (q.val / 2 ^ l) (by omega)
        (div_two_pow_lt q.isLt)
      if curL = honL then
        findLMSClimbCollision spec params ident leaves q leafHash path l (by omega)
      else
        let parentPos := q.val / 2 ^ (l + 1)
        let r : Fin (2 ^ 32) := ⟨2 ^ (params.h - (l + 1)) + parentPos,
          params.node_lt (div_two_pow_lt q.isLt)⟩
        let sib := path ⟨l, by omega⟩
        let honSib := lmsAuthPath spec params ident leaves q ⟨l, by omega⟩
        if (q.val / 2 ^ l) % 2 = 0 then
          ⟨lmsInternalHashInput ident r curL sib, lmsInternalHashInput ident r honL honSib⟩
        else
          ⟨lmsInternalHashInput ident r sib curL, lmsInternalHashInput ident r honSib honL⟩

private theorem findLMSClimbCollision_spec (spec : LMOTSHashSpec) (params : LMSParams)
    (ident : List Byte) (leaves : Fin (2 ^ params.h) → List Byte) (q : Fin (2 ^ params.h))
    {leafHash : List Byte} (hleaf : leafHash.length = spec.n)
    (path : Fin params.h → List Byte) (hpath : ∀ l, (path l).length = spec.n)
    (k : ℕ) (hk : k ≤ params.h)
    (hdiff0 : leafHash ≠ lmsNode spec params ident leaves 0 q.val (Nat.zero_le _) (by simp))
    (hsame : lmsClimb spec params ident q leafHash path k hk =
      lmsNode spec params ident leaves k (q.val / 2 ^ k) hk (div_two_pow_lt q.isLt)) :
    let col := findLMSClimbCollision spec params ident leaves q leafHash path k hk
    col.first ≠ col.second ∧ spec.h col.first = spec.h col.second := by
  induction k with
  | zero =>
    exact absurd (by simpa only [lmsClimb, Nat.pow_zero, Nat.div_one] using hsame) hdiff0
  | succ l ih =>
    simp only [findLMSClimbCollision]
    set curL := lmsClimb spec params ident q leafHash path l (by omega)
    set honL := lmsNode spec params ident leaves l (q.val / 2 ^ l) (by omega)
      (div_two_pow_lt q.isLt)
    by_cases hcur : curL = honL
    · simp only [hcur, ↓reduceIte]
      exact ih (by omega) hcur
    · simp only [hcur, ↓reduceIte]
      have hhonStep := lmsClimb_authPath spec params ident leaves q (l + 1) hk
      simp only [lmsClimb] at hhonStep hsame
      rw [lmsClimb_authPath spec params ident leaves q l (by omega)] at hhonStep
      have hcurLen : curL.length = spec.n := lmsClimb_length spec params ident q hleaf path l _
      have hhonLen : honL.length = spec.n := lmsNode_length ..
      have hsibLen : (path ⟨l, by omega⟩).length = spec.n := hpath _
      have hhonSibLen : (lmsAuthPath spec params ident leaves q ⟨l, by omega⟩).length = spec.n :=
        lmsNode_length ..
      by_cases heven : (q.val / 2 ^ l) % 2 = 0
      · simp only [heven, ↓reduceIte] at hsame hhonStep ⊢
        refine ⟨fun heq => hcur ?_, hsame.trans hhonStep.symm⟩
        unfold lmsInternalHashInput at heq
        rw [List.append_assoc (ident ++ u32Bytes _ ++ lmsDIntr),
          List.append_assoc (ident ++ u32Bytes _ ++ lmsDIntr)] at heq
        exact (List.append_inj (List.append_cancel_left heq) (hcurLen.trans hhonLen.symm)).1
      · simp only [heven, ↓reduceIte] at hsame hhonStep ⊢
        refine ⟨fun heq => hcur ?_, hsame.trans hhonStep.symm⟩
        unfold lmsInternalHashInput at heq
        rw [List.append_assoc (ident ++ u32Bytes _ ++ lmsDIntr),
          List.append_assoc (ident ++ u32Bytes _ ++ lmsDIntr)] at heq
        exact (List.append_inj (List.append_cancel_left heq) (hsibLen.trans hhonSibLen.symm)).2

/-- Deterministic LMS Merkle collision extractor: given a candidate `(q, otsPK', path)` with
`otsPK' ≠ leaves q` whose reconstructed root equals `lmsTreeRoot`, returns two distinct `spec.h`
inputs with equal digest. -/
def extractLMSMerkleCollision (spec : LMOTSHashSpec) (params : LMSParams)
    (ident : List Byte) (leaves : Fin (2 ^ params.h) → List Byte) (q : Fin (2 ^ params.h))
    (otsPK : List Byte) (path : Fin params.h → List Byte) : LMOTSHashCollision :=
  let leafR : Fin (2 ^ 32) := ⟨2 ^ params.h + q.val, params.node_lt (l := 0) (by simp)⟩
  let candLeaf := lmsLeafHash spec ident leafR otsPK
  let honLeaf := lmsLeafHash spec ident leafR (leaves q)
  if candLeaf = honLeaf then
    ⟨lmsLeafHashInput ident leafR otsPK, lmsLeafHashInput ident leafR (leaves q)⟩
  else
    findLMSClimbCollision spec params ident leaves q candLeaf path params.h (le_refl _)

/-- **LMS Merkle binding / collision extraction**: any forged leaf opening `(q, otsPK, path)` with
`otsPK ≠ leaves q` that reconstructs `lmsTreeRoot` yields an explicit `spec.h` collision. -/
theorem extractLMSMerkleCollision_spec (spec : LMOTSHashSpec) (params : LMSParams)
    (ident : List Byte) (leaves : Fin (2 ^ params.h) → List Byte) (q : Fin (2 ^ params.h))
    (otsPK : List Byte) (path : Fin params.h → List Byte)
    (hpath : ∀ l, (path l).length = spec.n)
    (hne : otsPK ≠ leaves q)
    (hroot : lmsRootFromLeaf spec params ident q otsPK path =
      lmsTreeRoot spec params ident leaves) :
    let col := extractLMSMerkleCollision spec params ident leaves q otsPK path
    col.first ≠ col.second ∧ spec.h col.first = spec.h col.second := by
  set leafR : Fin (2 ^ 32) := ⟨2 ^ params.h + q.val, params.node_lt (l := 0) (by simp)⟩
  unfold extractLMSMerkleCollision
  by_cases hleaf : lmsLeafHash spec ident leafR otsPK = lmsLeafHash spec ident leafR (leaves q)
  · dsimp only [leafR] at hleaf ⊢
    simp only [hleaf, ↓reduceIte]
    exact ⟨fun heq => hne (List.append_cancel_left heq), hleaf⟩
  · dsimp only [leafR] at hleaf ⊢
    simp only [hleaf, ↓reduceIte]
    have hzero : q.val / 2 ^ params.h = 0 := Nat.div_eq_of_lt q.isLt
    have hsame : lmsClimb spec params ident q (lmsLeafHash spec ident leafR otsPK) path params.h
        (le_refl _) = lmsNode spec params ident leaves params.h (q.val / 2 ^ params.h)
        (le_refl _) (div_two_pow_lt q.isLt) := by
      simpa only [lmsRootFromLeaf, lmsTreeRoot] using
        hroot.trans (lmsNode_congr_pos spec params ident leaves params.h hzero.symm _ _ _)
    exact findLMSClimbCollision_spec spec params ident leaves q (spec.h_length _) path hpath
      params.h (le_refl _) hleaf hsame

/-! ### 2. Stateful LMS signer, exhaustion guard, completeness, and HSS certification -/

/-- RFC 8554 Section 5.3 LMS public key `(I, T[1])`. -/
@[ext]
structure LMSPublicKey where
  /-- 16-byte tree identifier `I`. -/
  ident : List Byte
  /-- `n`-byte Merkle root `T[1]`. -/
  root : List Byte
  deriving DecidableEq

/-- RFC 8554 Section 5.4 LMS signature `(q, lmots_signature, path)`. -/
structure LMSSignature (params : LMSParams) where
  /-- Leaf index `q < 2 ^ h`. -/
  q : ℕ
  /-- Underlying LM-OTS signature at `(I, q)`. -/
  otsSig : LMOTSSignature params.ots
  /-- Authentication path of length `h`. -/
  authPath : Fin params.h → List Byte

/-- Explicit stateful LMS secret key tracking the next unused leaf index `idx` (strictly monotonic
`idx ↦ idx + 1`, exhausted once `idx ≥ 2 ^ h`). -/
structure LMSSecretKey (params : LMSParams) where
  /-- 16-byte tree identifier `I`. -/
  ident : FixedBytes 16
  /-- Next unused leaf index `q` (`0 ≤ idx ≤ 2 ^ h`). -/
  idx : ℕ
  /-- Per-leaf LM-OTS secret keys (`2 ^ h` keys of `p` `n`-byte chains each). -/
  leafSKs : Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n

/-- Honest vector of LM-OTS public keys `K_0, …, K_{2^h - 1}` derived from `leafSKs`. -/
@[expose] def lmsHonestLeaves (spec : LMOTSHashSpec) (params : LMSParams) (ident : List Byte)
    (leafSKs : Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n) :
    Fin (2 ^ params.h) → List Byte := fun q =>
  lmotsGenPK spec params.ots ident ⟨q.val, lt_trans q.isLt params.two_pow_h_lt⟩
    (toByteListVec (leafSKs q))

/-- Derive the RFC 8554 LMS public key `(I, T[1])` from `(ident, leafSKs)`. -/
@[expose] def lmsGenPK (spec : LMOTSHashSpec) (params : LMSParams) (ident : List Byte)
    (leafSKs : Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n) :
    LMSPublicKey :=
  ⟨ident, lmsTreeRoot spec params ident (lmsHonestLeaves spec params ident leafSKs)⟩

/-- Stateful RFC 8554 Algorithm 5 LMS signing: returns `none` when `sk.idx ≥ 2 ^ h` (key
exhaustion), otherwise signs `msg` with leaf `q = sk.idx` and randomizer `C` and advances
`idx ↦ idx + 1`. -/
@[expose] def lmsSign (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) (sk : LMSSecretKey params) (C : FixedBytes params.ots.n)
    (msg : List Byte) : Option (LMSSignature params × LMSSecretKey params) :=
  if hq : sk.idx < 2 ^ params.h then
    let qIdx : Fin (2 ^ params.h) := ⟨sk.idx, hq⟩
    let q32 : Fin (2 ^ 32) := ⟨sk.idx, lt_trans hq params.two_pow_h_lt⟩
    let otsSig :=
      (lmotsSignFixed spec params.ots hspec sk.ident.toList q32 (sk.leafSKs qIdx) C msg).toByteSig
    let leaves := lmsHonestLeaves spec params sk.ident.toList sk.leafSKs
    let sig : LMSSignature params :=
      ⟨sk.idx, otsSig, lmsAuthPath spec params sk.ident.toList leaves qIdx⟩
    some (sig, { sk with idx := sk.idx + 1 })
  else
    none

/-- **LMS exhaustion guard**: signing fails (`none`) whenever `sk.idx ≥ 2 ^ params.h`. -/
theorem lmsSign_exhausted (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) (sk : LMSSecretKey params) (C : FixedBytes params.ots.n)
    (msg : List Byte) (hexh : 2 ^ params.h ≤ sk.idx) :
    lmsSign spec params hspec sk C msg = none := by
  have hnot : ¬ sk.idx < 2 ^ params.h := by omega
  simp only [lmsSign, hnot, ↓reduceDIte]

/-- **LMS monotonic state update**: whenever `sk.idx < 2 ^ params.h`, signing succeeds at leaf
`q = sk.idx` and advances the secret-key counter to `sk.idx + 1`. -/
theorem lmsSign_idx_succ (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) (sk : LMSSecretKey params) (C : FixedBytes params.ots.n)
    (msg : List Byte) (hq : sk.idx < 2 ^ params.h) :
    ∃ sig sk', lmsSign spec params hspec sk C msg = some (sig, sk') ∧
      sig.q = sk.idx ∧ sk'.idx = sk.idx + 1 := by
  refine ⟨⟨sk.idx,
      (lmotsSignFixed spec params.ots hspec sk.ident.toList
        ⟨sk.idx, lt_trans hq params.two_pow_h_lt⟩ (sk.leafSKs ⟨sk.idx, hq⟩) C msg).toByteSig,
      lmsAuthPath spec params sk.ident.toList
        (lmsHonestLeaves spec params sk.ident.toList sk.leafSKs) ⟨sk.idx, hq⟩⟩,
    { sk with idx := sk.idx + 1 }, ?_, rfl, rfl⟩
  simp only [lmsSign, hq, ↓reduceDIte]

/-- RFC 8554 Algorithm 6 LMS signature verification. -/
@[expose] def lmsVerify (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) (pk : LMSPublicKey) (msg : List Byte)
    (sig : LMSSignature params) : Bool :=
  if hq : sig.q < 2 ^ params.h then
    let qIdx : Fin (2 ^ params.h) := ⟨sig.q, hq⟩
    let q32 : Fin (2 ^ 32) := ⟨sig.q, lt_trans hq params.two_pow_h_lt⟩
    let otsPK := lmotsPKFromSig spec params.ots hspec pk.ident q32 sig.otsSig msg
    decide (sig.otsSig.c.length = params.ots.n ∧
      (∀ i, (sig.otsSig.y i).length = params.ots.n) ∧
      (∀ l, (sig.authPath l).length = params.ots.n) ∧
      lmsRootFromLeaf spec params pk.ident qIdx otsPK sig.authPath = pk.root)
  else
    false

/-- **LMS honest completeness**: for every secret key with `sk.idx < 2 ^ params.h`, randomizer `C`,
and arbitrary message `msg`, `lmsSign` produces a signature accepted by `lmsVerify` under
`lmsGenPK`. -/
theorem lmsVerify_lmsSign (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) (sk : LMSSecretKey params) (C : FixedBytes params.ots.n)
    (msg : List Byte) (hq : sk.idx < 2 ^ params.h) :
    ∃ sig sk', lmsSign spec params hspec sk C msg = some (sig, sk') ∧
      sk'.idx = sk.idx + 1 ∧
      lmsVerify spec params hspec (lmsGenPK spec params sk.ident.toList sk.leafSKs) msg sig =
        true := by
  let qIdx : Fin (2 ^ params.h) := ⟨sk.idx, hq⟩
  let q32 : Fin (2 ^ 32) := ⟨sk.idx, lt_trans hq params.two_pow_h_lt⟩
  let otsSig :=
    (lmotsSignFixed spec params.ots hspec sk.ident.toList q32 (sk.leafSKs qIdx) C msg).toByteSig
  refine ⟨⟨sk.idx, otsSig, lmsAuthPath spec params sk.ident.toList
      (lmsHonestLeaves spec params sk.ident.toList sk.leafSKs) qIdx⟩,
    { sk with idx := sk.idx + 1 }, by simp only [lmsSign, hq, ↓reduceDIte, otsSig, qIdx, q32],
    rfl, ?_⟩
  have hotsEq : otsSig = lmotsSign spec params.ots hspec sk.ident.toList q32
      (toByteListVec (sk.leafSKs qIdx)) C.toList msg := by
    simp only [otsSig, LMOTSFixedSig.toByteSig, lmotsSignFixed, lmotsSign, toByteListVec]
    congr 1
    funext i
    exact toList_lmotsChainFixed ..
  have hpkRec : lmotsPKFromSig spec params.ots hspec sk.ident.toList q32 otsSig msg =
      lmsHonestLeaves spec params sk.ident.toList sk.leafSKs qIdx := by
    rw [hotsEq]
    have hv := lmotsVerify_lmotsSign spec params.ots hspec sk.ident.toList q32
      (sk := toByteListVec (sk.leafSKs qIdx)) (fun i => FixedBytes.length_toList _)
      (FixedBytes.length_toList C) msg
    simp only [lmotsVerify, decide_eq_true_eq] at hv
    exact hv.2.2
  simp only [lmsVerify, lmsGenPK, hq, ↓reduceDIte]
  refine decide_eq_true ⟨FixedBytes.length_toList C, fun i => FixedBytes.length_toList _,
    fun l => (lmsNode_length ..).trans hspec, ?_⟩
  rw [hpkRec]
  exact lmsRootFromLeaf_authPath spec params sk.ident.toList
    (lmsHonestLeaves spec params sk.ident.toList sk.leafSKs) qIdx

/-- Canonical byte serialization of an LMS public key (`I || T[1]`) signed by parent levels in
RFC 8554 Section 6 HSS. -/
@[expose] def encodeLMSPublicKey (pk : LMSPublicKey) : List Byte :=
  pk.ident ++ pk.root

/-- One parent-level delegation entry `(sig, pk)` certifying child LMS public key `pk` in HSS
(RFC 8554 Section 6.2). -/
structure HSSSignedPublicKey (params : LMSParams) where
  /-- Parent LMS signature over `encodeLMSPublicKey pk`. -/
  sig : LMSSignature params
  /-- Certified child LMS public key. -/
  pk : LMSPublicKey

/-- RFC 8554 Section 6.2 `L`-level HSS signature (`L = extraLevels + 1`): a chain of `extraLevels`
signed intermediate public keys followed by the bottom-level LMS signature on the message. -/
inductive HSSSignature (params : LMSParams) : ℕ → Type where
  /-- Single-level (`L = 1`) leaf LMS signature on the message. -/
  | leaf (sig : LMSSignature params) : HSSSignature params 0
  /-- Delegation step certifying a child LMS public key, followed by a `k`-level sub-signature. -/
  | step {k : ℕ} (deleg : HSSSignedPublicKey params) (rest : HSSSignature params k) :
      HSSSignature params (k + 1)

/-- RFC 8554 Section 6.2 Algorithm 8 HSS verification over a `(k + 1)`-level certificate chain. -/
@[expose] def hssVerify (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) :
    {k : ℕ} → LMSPublicKey → List Byte → HSSSignature params k → Bool
  | 0, rootPK, msg, .leaf sig => lmsVerify spec params hspec rootPK msg sig
  | _ + 1, rootPK, msg, .step deleg rest =>
      lmsVerify spec params hspec rootPK (encodeLMSPublicKey deleg.pk) deleg.sig &&
        hssVerify spec params hspec deleg.pk msg rest

/-- Sign a message through a `(k + 1)`-level HSS key chain `keys : Fin (k + 1) → LMSSecretKey`
using per-level randomizers `Cs`, returning the HSS signature when every active level has an unused
leaf (`(keys j).idx < 2 ^ params.h`). -/
@[expose] def hssSign (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) :
    {k : ℕ} → (Fin (k + 1) → LMSSecretKey params) → (Fin (k + 1) → FixedBytes params.ots.n) →
    List Byte → Option (HSSSignature params k)
  | 0, keys, Cs, msg =>
      match lmsSign spec params hspec (keys 0) (Cs 0) msg with
      | some (sig, _) => some (.leaf sig)
      | none => none
  | _ + 1, keys, Cs, msg =>
      let childPK := lmsGenPK spec params (keys 1).ident.toList (keys 1).leafSKs
      match lmsSign spec params hspec (keys 0) (Cs 0) (encodeLMSPublicKey childPK),
            hssSign spec params hspec (fun j => keys j.succ) (fun j => Cs j.succ) msg with
      | some (topSig, _), some restSig => some (.step ⟨topSig, childPK⟩ restSig)
      | _, _ => none

/-- **HSS multi-tree completeness (RFC 8554 Section 6)**: for any `(k + 1)`-level HSS key chain
whose active keys are unexhausted, `hssSign` produces an `HSSSignature` accepted by `hssVerify`
against the top-level root public key. -/
theorem hssVerify_hssSign (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) {k : ℕ}
    (keys : Fin (k + 1) → LMSSecretKey params) (Cs : Fin (k + 1) → FixedBytes params.ots.n)
    (msg : List Byte) (hvalid : ∀ j : Fin (k + 1), (keys j).idx < 2 ^ params.h) :
    ∃ sig, hssSign spec params hspec keys Cs msg = some sig ∧
      hssVerify spec params hspec
        (lmsGenPK spec params (keys 0).ident.toList (keys 0).leafSKs) msg sig = true := by
  induction k with
  | zero =>
    obtain ⟨sig, sk', hsign, _, hver⟩ :=
      lmsVerify_lmsSign spec params hspec (keys 0) (Cs 0) msg (hvalid 0)
    exact ⟨.leaf sig, by simp only [hssSign, hsign], hver⟩
  | succ k ih =>
    set childPK := lmsGenPK spec params (keys 1).ident.toList (keys 1).leafSKs
    obtain ⟨topSig, _, htopSign, _, htopVer⟩ := lmsVerify_lmsSign spec params hspec (keys 0) (Cs 0)
      (encodeLMSPublicKey childPK) (hvalid 0)
    obtain ⟨restSig, hrestSign, hrestVer⟩ :=
      ih (fun j => keys j.succ) (fun j => Cs j.succ) (fun j => hvalid j.succ)
    have hsucc0 : (Fin.succ (0 : Fin (k + 1))) = 1 := rfl
    rw [hsucc0] at hrestVer
    refine ⟨.step ⟨topSig, childPK⟩ restSig, ?_, ?_⟩
    · simp only [hssSign]
      rw [htopSign, hrestSign]
    · simp only [hssVerify]
      rw [htopVer, hrestVer]
      rfl

/-! ### 3. Stateful `q`-query `EUF-CMA` reduction for LMS + PPT efficiency certificates -/

/-- Typed fixed-size LMS signature `(q, otsSig, authPath)` used in probabilistic security games. -/
@[ext]
structure LMSFixedSig (params : LMSParams) where
  /-- Leaf index `q : Fin (2 ^ h)`. -/
  q : Fin (2 ^ params.h)
  /-- Fixed-size LM-OTS signature at leaf `q`. -/
  otsSig : LMOTSFixedSig params.ots
  /-- Fixed-size authentication path (`h` blocks of `params.ots.n` bytes). -/
  authPath : Fin params.h → FixedBytes params.ots.n
  deriving DecidableEq

/-- Framed encoding of `LMSFixedSig`. -/
enc_structure encLMSFixedSig (params : LMSParams) : LMSFixedSig params where
  q : (encFinEnum (Fin (2 ^ params.h))),
  otsSig : (encLMOTSFixedSig params.ots),
  authPath : (encFixedBytesVec params.h params.ots.n)

private theorem finite_lmsFixedSig (params : LMSParams) : Finite (LMSFixedSig params) :=
  have : Finite (LMOTSFixedSig params.ots) := finite_lmotsFixedSig params.ots
  Finite.of_injective (fun s : LMSFixedSig params => (s.q, s.otsSig, s.authPath))
    fun a b h => by cases a; cases b; simp_all

/-- Convert an `LMSFixedSig` to a byte-list `LMSSignature`. -/
@[expose] def LMSFixedSig.toByteSig {params : LMSParams} (s : LMSFixedSig params) :
    LMSSignature params :=
  ⟨s.q.val, s.otsSig.toByteSig, toByteListVec s.authPath⟩

/-- Canonical encoding of all `2 ^ h` leaf LM-OTS secret keys of an LMS tree. -/
abbrev encLMSLeafSKs (params : LMSParams) :
    (Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n) ↪ List Bool :=
  encFinFn (2 ^ params.h) (encFixedBytesVec params.ots.chains params.ots.n)

/-- Sample `2 ^ h` independent uniform leaf LM-OTS secret keys. -/
@[expose] noncomputable def sampleLMSLeafSKs (params : LMSParams) :
    ProbComp (Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n) :=
  (fun xs (u : Fin (2 ^ params.h)) =>
      xs.getD u.val (fun _ => zeroFixedBytes params.ots.n)) <$>
    OracleComp.replicate (2 ^ params.h) (sampleFixedBytesVec params.ots.chains params.ots.n)

private theorem eval_sampleLMSLeafSKs_update (params : LMSParams) (u : Fin (2 ^ params.h)) :
    ProbComp.eval (do
      let skU ← sampleFixedBytesVec params.ots.chains params.ots.n
      let other ← sampleLMSLeafSKs params
      return Function.update other u skU) =
    ProbComp.eval (sampleLMSLeafSKs params) :=
  eval_sampleVec_update (sampleFixedBytesVec params.ots.chains params.ots.n)
    (fun _ => zeroFixedBytes params.ots.n) u

private theorem isPPTOn_sampleLMSLeafSKs {γ : Type} (encIn : γ ↪ List Bool) (params : LMSParams) :
    IsPPTOn encIn (encLMSLeafSKs params) (fun _ => sampleLMSLeafSKs params) := by
  have hrep : IsPPTOn encIn (encList (encFixedBytesVec params.ots.chains params.ots.n))
      (fun _ => OracleComp.replicate (2 ^ params.h)
        (sampleFixedBytesVec params.ots.chains params.ots.n)) :=
    (isPPTOn_sampleFixedBytesVec encIn params.ots.chains params.ots.n).replicate
      (ComputableInPolyTime.const (2 ^ params.h))
  have hvec : ComputableInPolyTime
      (fun (xs : List (Fin params.ots.chains → FixedBytes params.ots.n))
          (u : Fin (2 ^ params.h)) =>
        xs.getD u.val (fun _ => zeroFixedBytes params.ots.n))
      (encList (encFixedBytesVec params.ots.chains params.ots.n)) (encLMSLeafSKs params) :=
    ComputableInPolyTime.finFn fun _ => by realize_ppt
  exact hrep.map hvec

/-- Fixed-size LMS root `FixedBytes params.ots.n` from byte-list leaf public keys. -/
@[expose] def lmsTreeRootFixed (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) (ident : List Byte)
    (leaves : Fin (2 ^ params.h) → List Byte) : FixedBytes params.ots.n :=
  FixedBytes.ofListExact (lmsTreeRoot spec params ident leaves)
    ((lmsTreeRoot_length ..).trans hspec)

/-- Fixed-size LMS authentication path at leaf `q`. -/
@[expose] def lmsAuthPathFixed (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) (ident : List Byte)
    (leaves : Fin (2 ^ params.h) → List Byte) (q : Fin (2 ^ params.h)) :
    Fin params.h → FixedBytes params.ots.n := fun l =>
  FixedBytes.ofListExact (lmsAuthPath spec params ident leaves q l)
    ((lmsNode_length ..).trans hspec)

/-- Adaptive `q`-query stateful LMS forger: receives the Merkle root `T[1]`, iteratively submits
chosen messages to the stateful LMS signing oracle (which signs leaf `0, 1, …, q - 1` strictly in
order), and outputs a candidate forgery `(m*, sig*)`. -/
structure LMSStatefulForger (params : LMSParams) (State : Type) where
  /-- Initialize internal state from the LMS Merkle root `T[1]`. -/
  init : FixedBytes params.ots.n → ProbComp State
  /-- Produce the next chosen message `m_r` to sign. -/
  queryMsg : State → ProbComp (List Byte × State)
  /-- Absorb the returned LMS signature `sig_r`. -/
  receiveSig : State → LMSFixedSig params → ProbComp State
  /-- Output forgery `(m*, sig*)`. -/
  finish : State → ProbComp (List Byte × LMSFixedSig params)

/-- Uniform strict-PPT admissibility for an `LMSStatefulForger`. -/
structure LMSStatefulForger.IsPPT {params : LMSParams} {State : Type}
    (encState : State ↪ List Bool) (A : LMSStatefulForger params State) : Prop where
  /-- `init` is strict PPT. -/
  init : IsPPTOn (encFixedBytes params.ots.n) encState A.init
  /-- `queryMsg` is strict PPT. -/
  queryMsg : IsPPTOn encState (encProd encByteString encState) A.queryMsg
  /-- `receiveSig` is strict PPT. -/
  receiveSig : IsPPTOn (encProd encState (encLMSFixedSig params)) encState
    (fun p => A.receiveSig p.1 p.2)
  /-- `finish` is strict PPT. -/
  finish : IsPPTOn encState (encProd encByteString (encLMSFixedSig params)) A.finish

/-- Run `steps` sequential stateful LMS signing rounds starting at leaf `start`, recording all
queried messages in `queried`. -/
@[expose] noncomputable def runLMSRounds (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) (ident : List Byte)
    (leafSKs : Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n)
    (leaves : Fin (2 ^ params.h) → List Byte) {State : Type}
    (A : LMSStatefulForger params State) :
    (start steps : ℕ) → start + steps ≤ 2 ^ params.h →
    State → List (Fin (2 ^ params.h) × List Byte) →
    ProbComp (State × List (Fin (2 ^ params.h) × List Byte))
  | _, 0, _, st, log => pure (st, log)
  | start, s + 1, hbound, st, log => do
      let (msg, st₁) ← A.queryMsg st
      let C ← sampleFixedBytes params.ots.n
      let qIdx : Fin (2 ^ params.h) := ⟨start, by omega⟩
      let q32 : Fin (2 ^ 32) := ⟨start, lt_trans (by omega) params.two_pow_h_lt⟩
      let otsSig := lmotsSignFixed spec params.ots hspec ident q32 (leafSKs qIdx) C msg
      let authPath := lmsAuthPathFixed spec params hspec ident leaves qIdx
      let st₂ ← A.receiveSig st₁ ⟨qIdx, otsSig, authPath⟩
      runLMSRounds spec params hspec ident leafSKs leaves A (start + 1) s (by omega) st₂
        ((qIdx, msg) :: log)

private theorem eval_runLMSRounds_add (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) (ident : List Byte)
    (leafSKs : Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n)
    (leaves : Fin (2 ^ params.h) → List Byte) {State : Type}
    (A : LMSStatefulForger params State) (start s₁ s₂ : ℕ)
    (hbound : start + (s₁ + s₂) ≤ 2 ^ params.h)
    (st : State) (log : List (Fin (2 ^ params.h) × List Byte)) :
    ProbComp.eval (runLMSRounds spec params hspec ident leafSKs leaves A start (s₁ + s₂) hbound
        st log) =
      ProbComp.eval (do
        let (st₁, log₁) ←
          runLMSRounds spec params hspec ident leafSKs leaves A start s₁ (by omega) st log
        runLMSRounds spec params hspec ident leafSKs leaves A (start + s₁) s₂ (by omega)
          st₁ log₁) := by
  induction s₁ generalizing start st log with
  | zero => simp [runLMSRounds]
  | succ s₁ ih =>
    have hadd : s₁ + 1 + s₂ = (s₁ + s₂) + 1 := by omega
    conv_lhs => rw [show runLMSRounds spec params hspec ident leafSKs leaves A start (s₁ + 1 + s₂)
        hbound st log = runLMSRounds spec params hspec ident leafSKs leaves A start
        ((s₁ + s₂) + 1) (by omega) st log by congr 1]
    simp only [runLMSRounds, ProbComp.eval_bind, PMF.bind_bind]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨msg, st₁⟩ _ =>
      PMF.bind_congr_on_support _ _ _ fun C _ =>
        PMF.bind_congr_on_support _ _ _ fun st₂ _ => ?_
    simpa only [ProbComp.eval_bind, Nat.add_assoc, Nat.add_comm 1 s₁] using
      ih (start + 1) (by omega) st₂ ((⟨start, by omega⟩, msg) :: log)

private theorem runLMSRounds_update_of_not_mem (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) (ident : List Byte)
    (leafSKs : Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n)
    (leaves : Fin (2 ^ params.h) → List Byte) {State : Type}
    (A : LMSStatefulForger params State) (u : Fin (2 ^ params.h))
    (skU : Fin params.ots.chains → FixedBytes params.ots.n)
    (start steps : ℕ) (hbound : start + steps ≤ 2 ^ params.h)
    (hnot : u.val < start ∨ start + steps ≤ u.val)
    (st : State) (log : List (Fin (2 ^ params.h) × List Byte)) :
    runLMSRounds spec params hspec ident (Function.update leafSKs u skU) leaves A start steps
        hbound st log =
      runLMSRounds spec params hspec ident leafSKs leaves A start steps hbound st log := by
  induction steps generalizing start st log with
  | zero => rfl
  | succ s ih =>
    have hne : (⟨start, by omega⟩ : Fin (2 ^ params.h)) ≠ u := fun h => by
      have hv := congrArg Fin.val h; dsimp only at hv; omega
    simp only [runLMSRounds, Function.update_of_ne hne]
    congr 1; funext ⟨msg, st₁⟩; congr 1; funext C; congr 1; funext st₂
    exact ih (start + 1) (by omega) (by omega) st₂ _

private theorem mem_log_of_runLMSRounds_tail {spec : LMOTSHashSpec} {params : LMSParams}
    {hspec : spec.n = params.ots.n} {ident : List Byte}
    {leafSKs : Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n}
    {leaves : Fin (2 ^ params.h) → List Byte} {State : Type}
    {A : LMSStatefulForger params State} {start steps : ℕ} {hbound : start + steps ≤ 2 ^ params.h}
    {st st' : State} {log log' : List (Fin (2 ^ params.h) × List Byte)}
    (hsupp : (st', log') ∈ (ProbComp.eval (runLMSRounds spec params hspec ident leafSKs leaves A
      start steps hbound st log)).support) :
    ∀ x ∈ log, x ∈ log' := by
  induction steps generalizing start st log with
  | zero =>
    simp only [runLMSRounds, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hsupp
    intro x hx; rwa [hsupp.2]
  | succ s ih =>
    simp only [runLMSRounds, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hsupp
    obtain ⟨⟨msg, st₁⟩, _, C, _, st₂, _, hrest⟩ := hsupp
    intro x hx
    exact ih hrest x (List.mem_cons_of_mem _ hx)

/-- Stateful `q`-query `EUF-CMA` game for LMS (`q ≤ 2 ^ h` sequential signing queries on leaves
`0, …, q - 1`). `A` wins iff `m*` was never queried and `lmsVerify` accepts `(m*, sig*)`. -/
@[expose] noncomputable def lmsEufCmaGame (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) (ident : List Byte) (q : ℕ) (hq : q ≤ 2 ^ params.h)
    {State : Type} (A : LMSStatefulForger params State) : Game :=
  ProbComp.eval do
    let leafSKs ← sampleLMSLeafSKs params
    let leaves := lmsHonestLeaves spec params ident leafSKs
    let root := lmsTreeRootFixed spec params hspec ident leaves
    let st₀ ← A.init root
    let (st, log) ← runLMSRounds spec params hspec ident leafSKs leaves A 0 q (by omega) st₀ []
    let (mStar, sigStar) ← A.finish st
    let pk : LMSPublicKey := ⟨ident, root.toList⟩
    return decide (∀ e ∈ log, e.2 ≠ mStar) &&
      lmsVerify spec params hspec pk mStar sigStar.toByteSig

/-- LMS Merkle collision game: given sampled `leafSKs`, find `x₁ ≠ x₂` with
`spec.h x₁ = spec.h x₂`. -/
@[expose] noncomputable def lmsTCRGame (spec : LMOTSHashSpec) (params : LMSParams)
    (B : (Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n) →
      ProbComp LMOTSHashCollision) : Game :=
  ProbComp.eval do
    let leafSKs ← sampleLMSLeafSKs params
    let col ← B leafSKs
    return decide (col.first ≠ col.second ∧ spec.h col.first = spec.h col.second)

/-- Explicit LMS Merkle collision reduction `B_tcr(A)`: runs `A` in the stateful game and applies
`extractLMSMerkleCollision` to the forged signature's reconstructed LM-OTS public key. -/
@[expose] noncomputable def lmsTCRFinder (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) (ident : List Byte) (q : ℕ) (hq : q ≤ 2 ^ params.h)
    {State : Type} (A : LMSStatefulForger params State) :
    (Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n) →
      ProbComp LMOTSHashCollision := fun leafSKs => do
  let leaves := lmsHonestLeaves spec params ident leafSKs
  let root := lmsTreeRootFixed spec params hspec ident leaves
  let st₀ ← A.init root
  let (st, _) ← runLMSRounds spec params hspec ident leafSKs leaves A 0 q (by omega) st₀ []
  let (mStar, sigStar) ← A.finish st
  let q32 : Fin (2 ^ 32) := ⟨sigStar.q.val, lt_trans sigStar.q.isLt params.two_pow_h_lt⟩
  let otsPK := lmotsPKFromSig spec params.ots hspec ident q32 sigStar.otsSig.toByteSig mStar
  return extractLMSMerkleCollision spec params ident leaves sigStar.q otsPK
    (toByteListVec sigStar.authPath)

/-- Internal state carried between Stage 1 and Stage 2 of `lmsOTSForgerAt`. -/
structure LMSToOTSForgerState (params : LMSParams) (State : Type) where
  /-- Sampled sibling-leaf secret keys (`otherSKs`). -/
  otherSKs : Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n
  /-- Saved stateful adversary state after leaf `u`'s query (when `u < q`). -/
  advState : State
  /-- Pre-computed forged message `m*` (used when leaf `u ≥ q` is never queried). -/
  precomputedMsg : List Byte
  /-- Pre-computed LM-OTS signature `sig*.otsSig` (used when leaf `u ≥ q`). -/
  precomputedSig : LMOTSFixedSig params.ots

section
variable {State : Type}

/-- Framed encoding of `LMSToOTSForgerState`. -/
enc_structure encLMSToOTSForgerState (params : LMSParams)
    (encState : State ↪ List Bool) : LMSToOTSForgerState params State where
  otherSKs : (encLMSLeafSKs params),
  advState : encState,
  precomputedMsg : encByteString,
  precomputedSig : (encLMOTSFixedSig params.ots)

end

private def dummyLMOTSSig (params : LMOTSParams) : LMOTSFixedSig params :=
  ⟨zeroFixedBytes params.n, fun _ => zeroFixedBytes params.n⟩

/-- Explicit per-leaf LM-OTS one-time forger `B_ots(u, A)` reducing an LMS forgery at leaf `u` to
the one-time LM-OTS `EUF-CMA` game at `(ident, u)`. -/
@[expose] noncomputable def lmsOTSForgerAt (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) (ident : List Byte) (q : ℕ) (hq : q ≤ 2 ^ params.h)
    (u : Fin (2 ^ params.h)) {State : Type} (A : LMSStatefulForger params State) :
    LMOTSOneTimeForger params.ots (LMSToOTSForgerState params State) where
  chooseMsg pkU := do
    let otherSKs ← sampleLMSLeafSKs params
    let leaves := Function.update (lmsHonestLeaves spec params ident otherSKs) u pkU.toList
    let root := lmsTreeRootFixed spec params hspec ident leaves
    let st₀ ← A.init root
    if hu : u.val < q then
      let (stU, _) ←
        runLMSRounds spec params hspec ident otherSKs leaves A 0 u.val (by omega) st₀ []
      let (mU, stAfterQ) ← A.queryMsg stU
      return (mU, ⟨otherSKs, stAfterQ, [], ⟨zeroFixedBytes _, fun _ => zeroFixedBytes _⟩⟩)
    else
      let (stEnd, _) ←
        runLMSRounds spec params hspec ident otherSKs leaves A 0 q (by omega) st₀ []
      let (mStar, sigStar) ← A.finish stEnd
      return ((0 : Byte) :: mStar, ⟨otherSKs, stEnd, mStar, sigStar.otsSig⟩)
  forge pkU st σU :=
    if hu : u.val < q then do
      let leaves := Function.update (lmsHonestLeaves spec params ident st.otherSKs) u pkU.toList
      let authU := lmsAuthPathFixed spec params hspec ident leaves u
      let stNext ← A.receiveSig st.advState ⟨u, σU, authU⟩
      let (stEnd, _) ← runLMSRounds spec params hspec ident st.otherSKs leaves A (u.val + 1)
        (q - 1 - u.val) (by omega) stNext []
      let (mStar, sigStar) ← A.finish stEnd
      return (mStar, sigStar.otsSig)
    else
      pure (st.precomputedMsg, st.precomputedSig)

private theorem lmsHonestLeaves_update (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) (ident : List Byte)
    (otherSKs : Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n)
    (u : Fin (2 ^ params.h)) (skU : Fin params.ots.chains → FixedBytes params.ots.n) :
    Function.update (lmsHonestLeaves spec params ident otherSKs) u
        (lmotsGenPKFixed spec params.ots hspec ident
          ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩ skU).toList =
      lmsHonestLeaves spec params ident (Function.update otherSKs u skU) := by
  funext v
  by_cases hv : v = u
  · subst hv
    simp only [Function.update_self, lmsHonestLeaves, lmotsGenPKFixed]
    exact FixedBytes.toList_ofListExact _ _
  · simp only [Function.update_of_ne hv, lmsHonestLeaves]

private theorem eval_lmotsGame_lmsOTSForgerAt_lt (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) (ident : List Byte) (q : ℕ) (hq : q ≤ 2 ^ params.h)
    (u : Fin (2 ^ params.h)) (hu : u.val < q) {State : Type}
    (A : LMSStatefulForger params State) :
    lmotsOneTimeEufCmaGame spec params.ots hspec ident
        ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩
        (lmsOTSForgerAt spec params hspec ident q hq u A) =
      ProbComp.eval (do
        let leafSKs ← sampleLMSLeafSKs params
        let leaves := lmsHonestLeaves spec params ident leafSKs
        let root := lmsTreeRootFixed spec params hspec ident leaves
        let st₀ ← A.init root
        let (stU, _) ←
          runLMSRounds spec params hspec ident leafSKs leaves A 0 u.val (by omega) st₀ []
        let (mU, stAfterQ) ← A.queryMsg stU
        let C ← sampleFixedBytes params.ots.n
        let σU := lmotsSignFixed spec params.ots hspec ident
          ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩ (leafSKs u) C mU
        let stNext ← A.receiveSig stAfterQ
          ⟨u, σU, lmsAuthPathFixed spec params hspec ident leaves u⟩
        let (stEnd, _) ← runLMSRounds spec params hspec ident leafSKs leaves A (u.val + 1)
          (q - 1 - u.val) (by omega) stNext []
        let (mStar, sigStar) ← A.finish stEnd
        return decide (mStar ≠ mU) &&
          lmotsVerify spec params.ots hspec ident ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩
            (leaves u) mStar sigStar.otsSig.toByteSig) := by
  let q32 : Fin (2 ^ 32) := ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩
  let body : (Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n) →
      PMF Bool := fun leafSKs =>
    let leaves := lmsHonestLeaves spec params ident leafSKs
    let root := lmsTreeRootFixed spec params hspec ident leaves
    ProbComp.eval (do
      let st₀ ← A.init root
      let (stU, _) ←
        runLMSRounds spec params hspec ident leafSKs leaves A 0 u.val (by omega) st₀ []
      let (mU, stAfterQ) ← A.queryMsg stU
      let C ← sampleFixedBytes params.ots.n
      let σU := lmotsSignFixed spec params.ots hspec ident q32 (leafSKs u) C mU
      let stNext ← A.receiveSig stAfterQ
        ⟨u, σU, lmsAuthPathFixed spec params hspec ident leaves u⟩
      let (stEnd, _) ← runLMSRounds spec params hspec ident leafSKs leaves A (u.val + 1)
        (q - 1 - u.val) (by omega) stNext []
      let (mStar, sigStar) ← A.finish stEnd
      return decide (mStar ≠ mU) &&
        lmotsVerify spec params.ots hspec ident q32 (leaves u) mStar sigStar.otsSig.toByteSig)
  rw [ProbComp.eval_bind]
  change _ = (ProbComp.eval (sampleLMSLeafSKs params)).bind body
  rw [← eval_sampleLMSLeafSKs_update params u]
  simp only [lmotsOneTimeEufCmaGame, lmsOTSForgerAt, hu, ↓reduceDIte, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_congr_on_support _ _ _ fun skU _ => ?_
  calc (ProbComp.eval (sampleFixedBytes params.ots.n)).bind (fun C₁ =>
        (ProbComp.eval (sampleLMSLeafSKs params)).bind fun otherSKs => _)
      = (ProbComp.eval (sampleLMSLeafSKs params)).bind (fun otherSKs =>
        (ProbComp.eval (sampleFixedBytes params.ots.n)).bind fun C₁ => _) := PMF.bind_comm _ _ _
    _ = _ := by
        refine PMF.bind_congr_on_support _ _ _ fun otherSKs _ => ?_
        have hlv := lmsHonestLeaves_update spec params hspec ident otherSKs u skU
        have hpkU : (lmotsGenPKFixed spec params.ots hspec ident q32 skU).toList =
            lmsHonestLeaves spec params ident (Function.update otherSKs u skU) u := by
          simp only [lmsHonestLeaves, Function.update_self, lmotsGenPKFixed]
          exact FixedBytes.toList_ofListExact _ _
        simp only [body, hlv, Function.update_self, ProbComp.eval_bind, ProbComp.eval_pure]
        rw [PMF.bind_comm (ProbComp.eval (sampleFixedBytes params.ots.n))]
        refine PMF.bind_congr_on_support _ _ _ fun st₀ _ => ?_
        rw [runLMSRounds_update_of_not_mem spec params hspec ident otherSKs _ A u skU 0 u.val
          (by omega) (by omega)]
        rw [PMF.bind_comm (ProbComp.eval (sampleFixedBytes params.ots.n))]
        refine PMF.bind_congr_on_support _ _ _ fun ⟨stU, _⟩ _ => ?_
        rw [PMF.bind_comm (ProbComp.eval (sampleFixedBytes params.ots.n))]
        refine PMF.bind_congr_on_support _ _ _ fun ⟨mU, stAfterQ⟩ _ =>
          PMF.bind_congr_on_support _ _ _ fun C₁ _ =>
            PMF.bind_congr_on_support _ _ _ fun stNext _ => ?_
        rw [runLMSRounds_update_of_not_mem spec params hspec ident otherSKs _ A u skU (u.val + 1)
          (q - 1 - u.val) (by omega) (by omega)]
        refine PMF.bind_congr_on_support _ _ _ fun ⟨stEnd, _⟩ _ =>
          PMF.bind_congr_on_support _ _ _ fun ⟨mStar, sigStar⟩ _ => ?_
        rw [hpkU]

private theorem eval_lmotsGame_lmsOTSForgerAt_ge (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) (ident : List Byte) (q : ℕ) (hq : q ≤ 2 ^ params.h)
    (u : Fin (2 ^ params.h)) (hu : ¬ u.val < q) {State : Type}
    (A : LMSStatefulForger params State) :
    lmotsOneTimeEufCmaGame spec params.ots hspec ident
        ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩
        (lmsOTSForgerAt spec params hspec ident q hq u A) =
      ProbComp.eval (do
        let leafSKs ← sampleLMSLeafSKs params
        let leaves := lmsHonestLeaves spec params ident leafSKs
        let root := lmsTreeRootFixed spec params hspec ident leaves
        let st₀ ← A.init root
        let (stEnd, _) ←
          runLMSRounds spec params hspec ident leafSKs leaves A 0 q (by omega) st₀ []
        let (mStar, sigStar) ← A.finish stEnd
        return lmotsVerify spec params.ots hspec ident
          ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩
          (leaves u) mStar sigStar.otsSig.toByteSig) := by
  let q32 : Fin (2 ^ 32) := ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩
  let body : (Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n) →
      PMF Bool := fun leafSKs =>
    let leaves := lmsHonestLeaves spec params ident leafSKs
    let root := lmsTreeRootFixed spec params hspec ident leaves
    ProbComp.eval (do
      let st₀ ← A.init root
      let (stEnd, _) ← runLMSRounds spec params hspec ident leafSKs leaves A 0 q (by omega) st₀ []
      let (mStar, sigStar) ← A.finish stEnd
      return lmotsVerify spec params.ots hspec ident q32 (leaves u) mStar sigStar.otsSig.toByteSig)
  rw [ProbComp.eval_bind]
  change _ = (ProbComp.eval (sampleLMSLeafSKs params)).bind body
  rw [← eval_sampleLMSLeafSKs_update params u]
  simp only [lmotsOneTimeEufCmaGame, lmsOTSForgerAt, hu, ↓reduceDIte, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_congr_on_support _ _ _ fun skU _ => ?_
  rw [PMF.bind_const]
  refine PMF.bind_congr_on_support _ _ _ fun otherSKs _ => ?_
  have hlv := lmsHonestLeaves_update spec params hspec ident otherSKs u skU
  have hpkU : (lmotsGenPKFixed spec params.ots hspec ident q32 skU).toList =
      lmsHonestLeaves spec params ident (Function.update otherSKs u skU) u := by
    simp only [lmsHonestLeaves, Function.update_self, lmotsGenPKFixed]
    exact FixedBytes.toList_ofListExact _ _
  simp only [body, hlv, ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_congr_on_support _ _ _ fun st₀ _ => ?_
  rw [runLMSRounds_update_of_not_mem spec params hspec ident otherSKs _ A u skU 0 q
    (by omega) (by omega)]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨stEnd, _⟩ _ =>
    PMF.bind_congr_on_support _ _ _ fun ⟨mStar, sigStar⟩ _ => ?_
  have hne : mStar ≠ (0 : Byte) :: mStar := fun h => by
    have hl := congrArg List.length h
    simp only [List.length_cons] at hl
    omega
  rw [hpkU]
  simp only [hne, ne_eq, not_false_eq_true, decide_true, Bool.true_and]
  rfl

private theorem lms_leaf_prob_le_ots (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) (ident : List Byte) (q : ℕ) (hq : q ≤ 2 ^ params.h)
    {State : Type} (A : LMSStatefulForger params State) (u : Fin (2 ^ params.h)) :
    (ProbComp.eval (do
      let leafSKs ← sampleLMSLeafSKs params
      let leaves := lmsHonestLeaves spec params ident leafSKs
      let root := lmsTreeRootFixed spec params hspec ident leaves
      let st₀ ← A.init root
      let (st, log) ← runLMSRounds spec params hspec ident leafSKs leaves A 0 q (by omega) st₀ []
      let (mStar, sigStar) ← A.finish st
      let q32 : Fin (2 ^ 32) := ⟨sigStar.q.val, lt_trans sigStar.q.isLt params.two_pow_h_lt⟩
      return decide (sigStar.q = u ∧ (∀ e ∈ log, e.2 ≠ mStar) ∧
        lmotsPKFromSig spec params.ots hspec ident q32 sigStar.otsSig.toByteSig mStar =
          leaves sigStar.q))) true ≤
    lmotsOneTimeEufCmaGame spec params.ots hspec ident
      ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩
      (lmsOTSForgerAt spec params hspec ident q hq u A) true := by
  by_cases hu : u.val < q
  · rw [eval_lmotsGame_lmsOTSForgerAt_lt spec params hspec ident q hq u hu A]
    simp only [ProbComp.eval_bind]
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun leafSKs => mul_le_mul_of_nonneg_left ?_ zero_le
    set leaves := lmsHonestLeaves spec params ident leafSKs
    set root := lmsTreeRootFixed spec params hspec ident leaves
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun st₀ => mul_le_mul_of_nonneg_left ?_ zero_le
    have hsplit : q = u.val + (1 + (q - 1 - u.val)) := by omega
    have hr := eval_runLMSRounds_add spec params hspec ident leafSKs leaves A 0 u.val
      (1 + (q - 1 - u.val)) (by omega) st₀ []
    have hrr : ProbComp.eval (runLMSRounds spec params hspec ident leafSKs leaves A 0 q
        (by omega) st₀ []) =
        ProbComp.eval (do
          let (stU, logU) ←
            runLMSRounds spec params hspec ident leafSKs leaves A 0 u.val (by omega) st₀ []
          let (mU, stAfterQ) ← A.queryMsg stU
          let C ← sampleFixedBytes params.ots.n
          let σU := lmotsSignFixed spec params.ots hspec ident
            ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩ (leafSKs u) C mU
          let stNext ← A.receiveSig stAfterQ
            ⟨u, σU, lmsAuthPathFixed spec params hspec ident leaves u⟩
          runLMSRounds spec params hspec ident leafSKs leaves A (u.val + 1)
            (q - 1 - u.val) (by omega) stNext ((u, mU) :: logU)) := by
      have heq : runLMSRounds spec params hspec ident leafSKs leaves A 0 q (by omega) st₀ [] =
          runLMSRounds spec params hspec ident leafSKs leaves A 0 (u.val + (1 + (q - 1 - u.val)))
            (by omega) st₀ [] := by congr 1
      rw [heq, hr]
      simp only [ProbComp.eval_bind]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨stU, logU⟩ _ => ?_
      have hr2 := eval_runLMSRounds_add spec params hspec ident leafSKs leaves A u.val 1
        (q - 1 - u.val) (by omega) stU logU
      simpa only [Nat.zero_add, runLMSRounds, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
        PMF.pure_bind] using hr2
    rw [hrr]
    simp only [ProbComp.eval_bind, PMF.bind_bind]
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun ⟨stU, logU⟩ => mul_le_mul_of_nonneg_left ?_ zero_le
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun ⟨mU, stAfterQ⟩ => mul_le_mul_of_nonneg_left ?_ zero_le
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun C => mul_le_mul_of_nonneg_left ?_ zero_le
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun stNext => mul_le_mul_of_nonneg_left ?_ zero_le
    have hlogDrop : ∀ {start steps} {hb : start + steps ≤ 2 ^ params.h} {st}
        {log₁ log₂ : List (Fin (2 ^ params.h) × List Byte)},
        (ProbComp.eval (runLMSRounds spec params hspec ident leafSKs leaves A start steps hb
          st log₁)).map Prod.fst =
        (ProbComp.eval (runLMSRounds spec params hspec ident leafSKs leaves A start steps hb
          st log₂)).map Prod.fst := by
      intro start steps hb st log₁ log₂
      induction steps generalizing start st log₁ log₂ with
      | zero => simp [runLMSRounds]
      | succ s ih =>
        simp only [runLMSRounds, ProbComp.eval_bind, PMF.map_bind]
        refine PMF.bind_congr_on_support _ _ _ fun ⟨m, s₁⟩ _ =>
          PMF.bind_congr_on_support _ _ _ fun c _ =>
            PMF.bind_congr_on_support _ _ _ fun s₂ _ => ih
    have hrhsMap :
        (ProbComp.eval (runLMSRounds spec params hspec ident leafSKs leaves A (u.val + 1)
            (q - 1 - u.val) (by omega) stNext [])).bind
          (fun p => (ProbComp.eval (A.finish p.1)).bind fun q =>
            PMF.pure (decide (q.1 ≠ mU) &&
              lmotsVerify spec params.ots hspec ident
                ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩ (leaves u) q.1 q.2.otsSig.toByteSig)) =
        (ProbComp.eval (runLMSRounds spec params hspec ident leafSKs leaves A (u.val + 1)
            (q - 1 - u.val) (by omega) stNext ((u, mU) :: logU))).bind
          (fun p => (ProbComp.eval (A.finish p.1)).bind fun q =>
            PMF.pure (decide (q.1 ≠ mU) &&
              lmotsVerify spec params.ots hspec ident
                ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩
                (leaves u) q.1 q.2.otsSig.toByteSig)) := by
      have h1 := congrArg (fun d => d.bind fun stEnd =>
        (ProbComp.eval (A.finish stEnd)).bind fun q =>
          PMF.pure (decide (q.1 ≠ mU) &&
            lmotsVerify spec params.ots hspec ident
              ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩ (leaves u) q.1 q.2.otsSig.toByteSig))
        (hlogDrop (start := u.val + 1) (steps := q - 1 - u.val) (hb := by omega) (st := stNext)
          (log₁ := []) (log₂ := (u, mU) :: logU))
      simpa only [PMF.bind_map, Function.comp_def] using h1
    simp only [ProbComp.eval_pure]
    rw [hrhsMap, PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun ⟨stEnd, logEnd⟩ => ?_
    by_cases hsupp : (stEnd, logEnd) ∈
        (ProbComp.eval (runLMSRounds spec params hspec ident leafSKs leaves A (u.val + 1)
          (q - 1 - u.val) (by omega) stNext ((u, mU) :: logU))).support
    · refine mul_le_mul_of_nonneg_left ?_ zero_le
      have hmem : (u, mU) ∈ logEnd := mem_log_of_runLMSRounds_tail hsupp _ (List.mem_cons_self ..)
      simp only [PMF.bind_apply]
      refine tsum_le_tsum fun ⟨mStar, sigStar⟩ => mul_le_mul_of_nonneg_left ?_ zero_le
      by_cases hw : sigStar.q = u ∧ (∀ e ∈ logEnd, e.2 ≠ mStar) ∧
          lmotsPKFromSig spec params.ots hspec ident
            ⟨sigStar.q.val, lt_trans sigStar.q.isLt params.two_pow_h_lt⟩
            sigStar.otsSig.toByteSig mStar = leaves sigStar.q
      · rcases hw with ⟨hqEq, hfresh, hpkEq⟩
        have hne : mStar ≠ mU := (hfresh (u, mU) hmem).symm
        have hver : lmotsVerify spec params.ots hspec ident
            ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩
            (leaves u) mStar sigStar.otsSig.toByteSig = true := by
          simp only [lmotsVerify, LMOTSFixedSig.toByteSig, toByteListVec, FixedBytes.length_toList,
            implies_true, true_and, decide_eq_true_eq]
          simpa only [hqEq, LMOTSFixedSig.toByteSig] using hpkEq
        have hd : decide (sigStar.q = u ∧ (∀ e ∈ logEnd, e.2 ≠ mStar) ∧
            lmotsPKFromSig spec params.ots hspec ident
              ⟨sigStar.q.val, lt_trans sigStar.q.isLt params.two_pow_h_lt⟩
              sigStar.otsSig.toByteSig mStar = leaves sigStar.q) = true :=
          decide_eq_true ⟨hqEq, hfresh, hpkEq⟩
        rw [hd]
        simp only [hne, ne_eq, not_false_eq_true, decide_true, hver, Bool.and_self, le_refl]
      · simp only [hw, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
    · have h0 : ProbComp.eval (runLMSRounds spec params hspec ident leafSKs leaves A (u.val + 1)
          (q - 1 - u.val) (by omega) stNext ((u, mU) :: logU)) (stEnd, logEnd) = 0 := by
        simpa only [PMF.mem_support_iff, not_not] using hsupp
      simp only [h0, zero_mul, le_refl]
  · rw [eval_lmotsGame_lmsOTSForgerAt_ge spec params hspec ident q hq u hu A]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_apply]
    refine tsum_le_tsum fun leafSKs => mul_le_mul_of_nonneg_left ?_ zero_le
    refine tsum_le_tsum fun st₀ => mul_le_mul_of_nonneg_left ?_ zero_le
    refine tsum_le_tsum fun ⟨stEnd, logEnd⟩ => mul_le_mul_of_nonneg_left ?_ zero_le
    refine tsum_le_tsum fun ⟨mStar, sigStar⟩ => mul_le_mul_of_nonneg_left ?_ zero_le
    by_cases hw : sigStar.q = u ∧ (∀ e ∈ logEnd, e.2 ≠ mStar) ∧
        lmotsPKFromSig spec params.ots hspec ident
          ⟨sigStar.q.val, lt_trans sigStar.q.isLt params.two_pow_h_lt⟩
          sigStar.otsSig.toByteSig mStar = lmsHonestLeaves spec params ident leafSKs sigStar.q
    · rcases hw with ⟨hqEq, _, hpkEq⟩
      have hver : lmotsVerify spec params.ots hspec ident
          ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩
          (lmsHonestLeaves spec params ident leafSKs u) mStar sigStar.otsSig.toByteSig = true := by
        simp only [lmotsVerify, LMOTSFixedSig.toByteSig, toByteListVec, FixedBytes.length_toList,
          implies_true, true_and, decide_eq_true_eq]
        simpa only [hqEq, LMOTSFixedSig.toByteSig] using hpkEq
      simp only [hver, PMF.pure_apply_self, PMF.coe_le_one]
    · simp only [hw, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]

/-- **Stateful LMS `EUF-CMA` reduction theorem (RFC 8554 Section 5)**: the forgery probability of
any `q`-query adaptive stateful LMS adversary (`q ≤ 2 ^ h`) is bounded by the Merkle collision
probability of `lmsTCRFinder` plus the sum of the per-leaf one-time LM-OTS forgery probabilities of
`lmsOTSForgerAt`. -/
theorem lms_eufCma_bound (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) (ident : List Byte) (q : ℕ) (hq : q ≤ 2 ^ params.h)
    {State : Type} (A : LMSStatefulForger params State) :
    Game.succProbability (lmsEufCmaGame spec params hspec ident q hq A) ≤
      Game.succProbability (lmsTCRGame spec params (lmsTCRFinder spec params hspec ident q hq A)) +
      ∑ u : Fin (2 ^ params.h),
        Game.succProbability (lmotsOneTimeEufCmaGame spec params.ots hspec ident
          ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩
          (lmsOTSForgerAt spec params hspec ident q hq u A)) := by
  have hsum : (Game.succProbability (lmsEufCmaGame spec params hspec ident q hq A) : ℝ≥0∞) ≤
      (Game.succProbability
        (lmsTCRGame spec params (lmsTCRFinder spec params hspec ident q hq A)) : ℝ≥0∞) +
      ∑ u : Fin (2 ^ params.h),
        (Game.succProbability (lmotsOneTimeEufCmaGame spec params.ots hspec ident
          ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩
          (lmsOTSForgerAt spec params hspec ident q hq u A)) : ℝ≥0∞) := by
    simp only [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
    have hotsSum :
        (∑ u : Fin (2 ^ params.h), (ProbComp.eval (do
          let leafSKs ← sampleLMSLeafSKs params
          let leaves := lmsHonestLeaves spec params ident leafSKs
          let root := lmsTreeRootFixed spec params hspec ident leaves
          let st₀ ← A.init root
          let (st, log) ←
            runLMSRounds spec params hspec ident leafSKs leaves A 0 q (by omega) st₀ []
          let (mStar, sigStar) ← A.finish st
          let q32 : Fin (2 ^ 32) := ⟨sigStar.q.val, lt_trans sigStar.q.isLt params.two_pow_h_lt⟩
          return decide (sigStar.q = u ∧ (∀ e ∈ log, e.2 ≠ mStar) ∧
            lmotsPKFromSig spec params.ots hspec ident q32 sigStar.otsSig.toByteSig mStar =
              leaves sigStar.q))) true) ≤
        ∑ u : Fin (2 ^ params.h), lmotsOneTimeEufCmaGame spec params.ots hspec ident
          ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩
          (lmsOTSForgerAt spec params hspec ident q hq u A) true :=
      Finset.sum_le_sum fun u _ => lms_leaf_prob_le_ots spec params hspec ident q hq A u
    refine le_trans ?_ (add_le_add le_rfl hotsSum)
    have hswap : ∀ {α : Type} {k : ℕ} (f : Fin k → α → ℝ≥0∞),
        (∑ u : Fin k, ∑' x : α, f u x) = ∑' x : α, ∑ u : Fin k, f u x := fun f => by
      classical
      have h : ∀ (s : Finset (Fin _)),
          (∑ u ∈ s, ∑' x, f u x) = ∑' x, ∑ u ∈ s, f u x := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp only [Finset.sum_insert ha, ih, tsum_add]
      exact h Finset.univ
    simp only [lmsEufCmaGame, lmsTCRGame, lmsTCRFinder, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind, PMF.bind_apply]
    rw [hswap, ← tsum_add]
    refine tsum_le_tsum fun leafSKs => ?_
    simp_rw [← Finset.mul_sum, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rw [hswap, ← tsum_add]
    refine tsum_le_tsum fun st₀ => ?_
    simp_rw [← Finset.mul_sum, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rw [hswap, ← tsum_add]
    refine tsum_le_tsum fun ⟨st, log⟩ => ?_
    simp_rw [← Finset.mul_sum, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rw [hswap, ← tsum_add]
    refine tsum_le_tsum fun ⟨mStar, sigStar⟩ => ?_
    simp_rw [← Finset.mul_sum, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    set leaves := lmsHonestLeaves spec params ident leafSKs
    set root := lmsTreeRootFixed spec params hspec ident leaves
    set q32 : Fin (2 ^ 32) := ⟨sigStar.q.val, lt_trans sigStar.q.isLt params.two_pow_h_lt⟩
    set otsPK := lmotsPKFromSig spec params.ots hspec ident q32 sigStar.otsSig.toByteSig mStar
    by_cases hwin : (∀ e ∈ log, e.2 ≠ mStar) ∧
        lmsVerify spec params hspec ⟨ident, root.toList⟩ mStar sigStar.toByteSig = true
    · have hfD : decide (∀ e ∈ log, e.2 ≠ mStar) = true := decide_eq_true hwin.1
      simp only [hfD, hwin.2, Bool.and_self, PMF.pure_apply_self]
      by_cases hpk : otsPK = leaves sigStar.q
      · have h1 : (1 : ℝ≥0∞) ≤ ∑ u : Fin (2 ^ params.h),
            (PMF.pure (decide (sigStar.q = u ∧ (∀ e ∈ log, e.2 ≠ mStar) ∧
              otsPK = leaves sigStar.q))) true := by
          have hd : decide (sigStar.q = sigStar.q ∧ (∀ e ∈ log, e.2 ≠ mStar) ∧
              otsPK = leaves sigStar.q) = true := decide_eq_true ⟨rfl, hwin.1, hpk⟩
          calc (1 : ℝ≥0∞) = (PMF.pure (decide (sigStar.q = sigStar.q ∧ (∀ e ∈ log, e.2 ≠ mStar) ∧
                otsPK = leaves sigStar.q))) true := by rw [hd, PMF.pure_apply_self]
            _ ≤ _ := Finset.single_le_sum
                (f := fun u : Fin (2 ^ params.h) =>
                  (PMF.pure (decide (sigStar.q = u ∧ (∀ e ∈ log, e.2 ≠ mStar) ∧
                    otsPK = leaves sigStar.q))) true)
                (fun _ _ => zero_le) (Finset.mem_univ sigStar.q)
        exact h1.trans le_add_self
      · have hroot : lmsRootFromLeaf spec params ident sigStar.q otsPK
            (toByteListVec sigStar.authPath) = lmsTreeRoot spec params ident leaves := by
          have hv := of_decide_eq_true
            (by simpa only [lmsVerify, LMSFixedSig.toByteSig, sigStar.q.isLt, ↓reduceDIte]
              using hwin.2)
          exact hv.2.2.2.trans (FixedBytes.toList_ofListExact _ _)
        have hcol := extractLMSMerkleCollision_spec spec params ident leaves sigStar.q otsPK
          (toByteListVec sigStar.authPath)
          (fun l => by simp only [toByteListVec, FixedBytes.length_toList, hspec]) hpk hroot
        have hd : decide (
            let col := extractLMSMerkleCollision spec params ident leaves sigStar.q
              otsPK (toByteListVec sigStar.authPath)
            col.first ≠ col.second ∧ spec.h col.first = spec.h col.second) = true :=
          decide_eq_true hcol
        simp only [hd, PMF.pure_apply_self, le_self_add]
    · have hfalse : (decide (∀ e ∈ log, e.2 ≠ mStar) &&
          lmsVerify spec params hspec ⟨ident, root.toList⟩ mStar sigStar.toByteSig) = false := by
        cases hv : lmsVerify spec params hspec ⟨ident, root.toList⟩ mStar sigStar.toByteSig
        · simp
        · have hn : ¬ ∀ e ∈ log, e.2 ≠ mStar := fun h => hwin ⟨h, hv⟩
          have hfd : decide (∀ e ∈ log, e.2 ≠ mStar) = false := decide_eq_false hn
          simp only [hfd, Bool.false_and]
      simp only [hfalse, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
  exact_mod_cast hsum

/-- **End-to-end concrete LMS `EUF-CMA` security theorem**: chaining `lms_eufCma_bound` with
`lmots_oneTime_eufCma_bound` bounds LMS forgery probability directly by Merkle hash collisions,
per-leaf LM-OTS chain-step inversion (with factor `p * (2^w - 1)`), and per-leaf LM-OTS hash
collisions. -/
theorem lms_eufCma_concrete_bound (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) (ident : List Byte) (q : ℕ) (hq : q ≤ 2 ^ params.h)
    {State : Type} (A : LMSStatefulForger params State) :
    Game.succProbability (lmsEufCmaGame spec params hspec ident q hq A) ≤
      Game.succProbability (lmsTCRGame spec params (lmsTCRFinder spec params hspec ident q hq A)) +
      ∑ u : Fin (2 ^ params.h),
        (((params.ots.chains * (params.ots.base - 1) : ℕ) : ℝ≥0) *
            Game.succProbability (lmotsChainInversionGame spec params.ots hspec ident
              ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩
              (lmotsChainInverter spec params.ots hspec ident
                ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩
                (lmsOTSForgerAt spec params hspec ident q hq u A))) +
          Game.succProbability (lmotsTCRGame spec params.ots
            (lmotsTCRFinder spec params.ots hspec ident
              ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩
              (lmsOTSForgerAt spec params hspec ident q hq u A)))) :=
  (lms_eufCma_bound spec params hspec ident q hq A).trans
    (add_le_add le_rfl (Finset.sum_le_sum fun u _ =>
      lmots_oneTime_eufCma_bound spec params.ots hspec ident
        ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩
        (lmsOTSForgerAt spec params hspec ident q hq u A)))

private theorem isPPTOn_runLMSRounds (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) (ident : List Byte)
    (hH : ComputableInPolyTime spec.h encByteString encByteString)
    {State : Type} {encState : State ↪ List Bool}
    {A : LMSStatefulForger params State} (hA : A.IsPPT encState)
    (start steps : ℕ) (hbound : start + steps ≤ 2 ^ params.h) :
    IsPPTOn
      (encProd (encLMSLeafSKs params)
        (encProd (encFixedBytesVec (2 ^ params.h) params.ots.n)
          (encProd encState (encList (encProd (encFinEnum (Fin (2 ^ params.h))) encByteString)))))
      (encProd encState (encList (encProd (encFinEnum (Fin (2 ^ params.h))) encByteString)))
      (fun p => runLMSRounds spec params hspec ident p.1 (toByteListVec p.2.1) A start steps hbound
        p.2.2.1 p.2.2.2) := by
  have : Finite (LMSFixedSig params) := finite_lmsFixedSig params
  have : Finite (LMOTSFixedSig params.ots) := finite_lmotsFixedSig params.ots
  let encL := encLMSLeafSKs params
  let encLV := encFixedBytesVec (2 ^ params.h) params.ots.n
  let encLog := encList (encProd (encFinEnum (Fin (2 ^ params.h))) encByteString)
  have : Finite (LMSFixedSig params) := finite_lmsFixedSig params
  have : Finite (LMOTSFixedSig params.ots) := finite_lmotsFixedSig params.ots
  let encB := encFixedBytes params.ots.n
  let encSK := encFixedBytesVec params.ots.chains params.ots.n
  let encIn := encProd encL (encProd encLV (encProd encState encLog))
  induction steps generalizing start with
  | zero =>
    have hproj : ComputableInPolyTime
        (fun p : (Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n) ×
            (Fin (2 ^ params.h) → FixedBytes params.ots.n) ×
            State × List (Fin (2 ^ params.h) × List Byte) => (p.2.2.1, p.2.2.2))
        encIn (encProd encState encLog) :=
      (ComputableInPolyTime.snd encLV (encProd encState encLog)).comp
        (ComputableInPolyTime.snd encL (encProd encLV (encProd encState encLog)))
    exact hproj.isPPTOn
  | succ s ih =>
    let qIdx : Fin (2 ^ params.h) := ⟨start, by omega⟩
    let q32 : Fin (2 ^ 32) := ⟨start, lt_trans (by omega) params.two_pow_h_lt⟩
    let encS1 := encProd encIn (encProd encByteString encState)
    let encS2 := encProd encS1 encB
    let encS3 := encProd encS2 encState
    have hInL := ComputableInPolyTime.fst encL (encProd encLV (encProd encState encLog))
    have hInR := ComputableInPolyTime.snd encL (encProd encLV (encProd encState encLog))
    have hInLV := (ComputableInPolyTime.fst encLV (encProd encState encLog)).comp hInR
    have hInStLog := (ComputableInPolyTime.snd encLV (encProd encState encLog)).comp hInR
    have hInSt := (ComputableInPolyTime.fst encState encLog).comp hInStLog
    have hInLog := (ComputableInPolyTime.snd encState encLog).comp hInStLog
    have hS2toS1 := ComputableInPolyTime.fst encS1 encB
    have hS2toIn := (ComputableInPolyTime.fst encIn (encProd encByteString encState)).comp hS2toS1
    have hS2toQ := (ComputableInPolyTime.snd encIn (encProd encByteString encState)).comp hS2toS1
    have hS2toMsg := (ComputableInPolyTime.fst encByteString encState).comp hS2toQ
    have hS2toSt1 := (ComputableInPolyTime.snd encByteString encState).comp hS2toQ
    have hS2toC := ComputableInPolyTime.snd encS1 encB
    have hSign := computableInPolyTime_lmotsSignFixed spec params.ots hspec ident q32 hH
    have hPickSK : ComputableInPolyTime
        (fun l : Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n => l qIdx)
        encL encSK := ComputableInPolyTime.of_finite _
    have hPath : ComputableInPolyTime
        (fun lv : Fin (2 ^ params.h) → FixedBytes params.ots.n =>
          lmsAuthPathFixed spec params hspec ident (toByteListVec lv) qIdx)
        encLV (encFixedBytesVec params.h params.ots.n) := ComputableInPolyTime.of_finite _
    have hMkSig : ComputableInPolyTime
        (fun t : LMOTSFixedSig params.ots × (Fin params.h → FixedBytes params.ots.n) =>
          (⟨qIdx, t.1, t.2⟩ : LMSFixedSig params))
        (encProd (encLMOTSFixedSig params.ots) (encFixedBytesVec params.h params.ots.n))
        (encLMSFixedSig params) := ComputableInPolyTime.of_finite _
    have hRecvIn : ComputableInPolyTime
        (fun p : (((Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n) ×
            (Fin (2 ^ params.h) → FixedBytes params.ots.n) ×
            State × List (Fin (2 ^ params.h) × List Byte)) × (List Byte × State)) ×
            FixedBytes params.ots.n =>
          (p.1.2.2, (⟨qIdx, lmotsSignFixed spec params.ots hspec ident q32 (p.1.1.1 qIdx) p.2
            p.1.2.1, lmsAuthPathFixed spec params hspec ident (toByteListVec p.1.1.2.1) qIdx⟩ :
            LMSFixedSig params)))
        encS2 (encProd encState (encLMSFixedSig params)) :=
      hS2toSt1.prod (hMkSig.comp
        ((hSign.comp (((hPickSK.comp (hInL.comp hS2toIn)).prod hS2toC).prod hS2toMsg)).prod
          (hPath.comp (hInLV.comp hS2toIn))))
    have hNextIn : ComputableInPolyTime
        (fun p : ((((Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n) ×
            (Fin (2 ^ params.h) → FixedBytes params.ots.n) ×
            State × List (Fin (2 ^ params.h) × List Byte)) × (List Byte × State)) ×
            FixedBytes params.ots.n) × State =>
          (p.1.1.1.1, p.1.1.1.2.1, p.2, (qIdx, p.1.1.2.1) :: p.1.1.1.2.2.2))
        encS3 encIn := by
      have h3to2 := ComputableInPolyTime.fst encS2 encState
      have h3toIn := hS2toIn.comp h3to2
      have h3toMsg := hS2toMsg.comp h3to2
      have h3toLog := hInLog.comp h3toIn
      have h3toSt2 := ComputableInPolyTime.snd encS2 encState
      have hCons : ComputableInPolyTime
          (fun r : List Byte × List (Fin (2 ^ params.h) × List Byte) => (qIdx, r.1) :: r.2)
          (encProd encByteString encLog) encLog := by realize_ppt
      exact (hInL.comp h3toIn).prod
        ((hInLV.comp h3toIn).prod (h3toSt2.prod (hCons.comp (h3toMsg.prod h3toLog))))
    have hrun := (hA.queryMsg.preprocess hInSt).keep_input.bind
      ((isPPTOn_sampleFixedBytes encS1 params.ots.n).keep_input.bind
        ((hA.receiveSig.preprocess hRecvIn).keep_input.bind
          ((ih (start + 1) (by omega)).preprocess hNextIn)))
    refine hrun.congr fun p => ?_
    simp only [runLMSRounds, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map,
      Function.comp_def]
    rfl

private theorem computableInPolyTime_lmsExtractCollision (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) (ident : List Byte)
    (hH : ComputableInPolyTime spec.h encByteString encByteString) :
    ComputableInPolyTime
      (fun r : (Fin (2 ^ params.h) → FixedBytes params.ots.n) ×
          (List Byte × LMSFixedSig params) =>
        let q32 : Fin (2 ^ 32) := ⟨r.2.2.q.val, lt_trans r.2.2.q.isLt params.two_pow_h_lt⟩
        let otsPK := lmotsPKFromSig spec params.ots hspec ident q32 r.2.2.otsSig.toByteSig r.2.1
        extractLMSMerkleCollision spec params ident (toByteListVec r.1) r.2.2.q otsPK
          (toByteListVec r.2.2.authPath))
      (encProd (encFixedBytesVec (2 ^ params.h) params.ots.n)
        (encProd encByteString (encLMSFixedSig params))) encLMOTSHashCollision := by
  have : Finite (LMSFixedSig params) := finite_lmsFixedSig params
  have : Finite (LMOTSFixedSig params.ots) := finite_lmotsFixedSig params.ots
  let encLV := encFixedBytesVec (2 ^ params.h) params.ots.n
  have : Finite (LMSFixedSig params) := finite_lmsFixedSig params
  have : Finite (LMOTSFixedSig params.ots) := finite_lmotsFixedSig params.ots
  let encB := encFixedBytes params.ots.n
  let encSig := encLMSFixedSig params
  let encDom := encProd encLV (encProd encByteString encSig)
  have hDomLV := ComputableInPolyTime.fst encLV (encProd encByteString encSig)
  have hDomOut := ComputableInPolyTime.snd encLV (encProd encByteString encSig)
  have hDomMsg := (ComputableInPolyTime.fst encByteString encSig).comp hDomOut
  have hDomSig := (ComputableInPolyTime.snd encByteString encSig).comp hDomOut
  have hPrefix : ComputableInPolyTime
      (fun s : LMSFixedSig params =>
        ident ++ u32Bytes ⟨s.q.val, lt_trans s.q.isLt params.two_pow_h_lt⟩ ++ lmotsDMesg ++
          s.otsSig.c.toList)
      encSig encByteString := ComputableInPolyTime.of_finite _
  have hQRaw : ComputableInPolyTime
      (fun r : (Fin (2 ^ params.h) → FixedBytes params.ots.n) ×
          (List Byte × LMSFixedSig params) =>
        lmotsMessageHash spec ident ⟨r.2.2.q.val, lt_trans r.2.2.q.isLt params.two_pow_h_lt⟩
          r.2.2.otsSig.c.toList r.2.1)
      encDom encByteString := by
    have hApp : ComputableInPolyTime (fun p : List Byte × List Byte => p.1 ++ p.2)
        (encProd encByteString encByteString) encByteString := by realize_ppt
    exact hH.comp (hApp.comp ((hPrefix.comp hDomSig).prod hDomMsg))
  have hQFixed : ComputableInPolyTime
      (fun r : (Fin (2 ^ params.h) → FixedBytes params.ots.n) ×
          (List Byte × LMSFixedSig params) =>
        FixedBytes.ofListExact
          (lmotsMessageHash spec ident ⟨r.2.2.q.val, lt_trans r.2.2.q.isLt params.two_pow_h_lt⟩
            r.2.2.otsSig.c.toList r.2.1)
          ((lmotsMessageHash_length ..).trans hspec))
      encDom encB := by
    refine ComputableInPolyTime.finFn fun i => ?_
    have hget : ComputableInPolyTime
        (fun r : (Fin (2 ^ params.h) → FixedBytes params.ots.n) ×
            (List Byte × LMSFixedSig params) =>
          (lmotsMessageHash spec ident ⟨r.2.2.q.val, lt_trans r.2.2.q.isLt params.two_pow_h_lt⟩
            r.2.2.otsSig.c.toList r.2.1).getD i.val 0)
        encDom (encFinEnum Byte) := by realize_ppt
    exact hget.of_enc_eq fun r => congrArg (encFinEnum Byte) (by
      have hlen := (lmotsMessageHash_length spec ident
        ⟨r.2.2.q.val, lt_trans r.2.2.q.isLt params.two_pow_h_lt⟩
        r.2.2.otsSig.c.toList r.2.1).trans hspec
      have h2 : (FixedBytes.ofListExact _ hlen).toList.getD i.val 0 =
          FixedBytes.ofListExact _ hlen i := by
        rw [List.getD_eq_getElem _ _ (by rw [FixedBytes.length_toList]; exact i.isLt)]
        simp [FixedBytes.toList]
      rw [← h2, FixedBytes.toList_ofListExact])
  have hFin : ComputableInPolyTime
      (fun t : (Fin (2 ^ params.h) → FixedBytes params.ots.n) ×
          LMSFixedSig params × FixedBytes params.ots.n =>
        let q32 : Fin (2 ^ 32) := ⟨t.2.1.q.val, lt_trans t.2.1.q.isLt params.two_pow_h_lt⟩
        let d := lmotsMsgWithChecksum params.ots t.2.2.toList (FixedBytes.length_toList t.2.2)
        let ends : Fin params.ots.chains → List Byte := fun i =>
          let a := (d i).val
          lmotsChain spec ident q32 ⟨i.val, lt_trans i.isLt params.ots.p_lt⟩
            (t.2.1.otsSig.y i).toList a (params.ots.base - 1 - a)
            (params.ots.chain_bound (by have := (d i).isLt; omega))
        let otsPK := lmotsPublicKeyHash spec params.ots ident q32 ends
        extractLMSMerkleCollision spec params ident (toByteListVec t.1) t.2.1.q otsPK
          (toByteListVec t.2.1.authPath))
      (encProd encLV (encProd encSig encB)) encLMOTSHashCollision :=
    ComputableInPolyTime.of_finite _
  exact (hFin.comp (hDomLV.prod (hDomSig.prod hQFixed))).of_enc_eq fun r =>
    congrArg encLMOTSHashCollision (by
      simp only [Function.comp_def, lmotsPKFromSig, lmotsReconstructEnds, LMOTSFixedSig.toByteSig,
        toByteListVec]
      congr 1
      congr 1
      funext i
      have hcongr : ∀ {Q₁ Q₂ : List Byte} (h₁ : Q₁.length = params.ots.n)
          (h₂ : Q₂.length = params.ots.n), Q₁ = Q₂ →
          lmotsMsgWithChecksum params.ots Q₁ h₁ = lmotsMsgWithChecksum params.ots Q₂ h₂ :=
        fun _ _ h => by subst h; rfl
      have hdig := congrArg (fun f => (f i).val) (hcongr (FixedBytes.length_toList _)
        ((spec.h_length _).trans hspec) (FixedBytes.toList_ofListExact
          (lmotsMessageHash spec ident ⟨r.2.2.q.val, lt_trans r.2.2.q.isLt params.two_pow_h_lt⟩
            r.2.2.otsSig.c.toList r.2.1)
          ((lmotsMessageHash_length ..).trans hspec)))
      have hch : ∀ {s₁ s₂ t₁ t₂ : ℕ} (hs : s₁ = s₂) (ht : t₁ = t₂)
          (h₁ : s₁ + t₁ < 2 ^ 8) (h₂ : s₂ + t₂ < 2 ^ 8),
          lmotsChain spec ident ⟨r.2.2.q.val, lt_trans r.2.2.q.isLt params.two_pow_h_lt⟩
            ⟨i.val, lt_trans i.isLt params.ots.p_lt⟩ (r.2.2.otsSig.y i).toList s₁ t₁ h₁ =
          lmotsChain spec ident ⟨r.2.2.q.val, lt_trans r.2.2.q.isLt params.two_pow_h_lt⟩
            ⟨i.val, lt_trans i.isLt params.ots.p_lt⟩ (r.2.2.otsSig.y i).toList s₂ t₂ h₂ :=
        fun hs ht _ _ => by subst hs; subst ht; rfl
      exact hch hdig.symm (congrArg (params.ots.base - 1 - ·) hdig.symm) _ _)

/-- **Fixed-parameter strict-PPT efficiency certificate for `lmsTCRFinder`**. -/
theorem isPPTOn_lmsTCRFinder (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) (ident : List Byte) (q : ℕ) (hq : q ≤ 2 ^ params.h)
    (hH : ComputableInPolyTime spec.h encByteString encByteString)
    {State : Type} {encState : State ↪ List Bool}
    {A : LMSStatefulForger params State} (hA : A.IsPPT encState) :
    IsPPTOn (encLMSLeafSKs params) encLMOTSHashCollision
      (lmsTCRFinder spec params hspec ident q hq A) := by
  let encL := encLMSLeafSKs params
  let encLV := encFixedBytesVec (2 ^ params.h) params.ots.n
  have : Finite (LMSFixedSig params) := finite_lmsFixedSig params
  have : Finite (LMOTSFixedSig params.ots) := finite_lmotsFixedSig params.ots
  let encB := encFixedBytes params.ots.n
  let encLog := encList (encProd (encFinEnum (Fin (2 ^ params.h))) encByteString)
  let encSig := encLMSFixedSig params
  let encS1 := encProd encL encState
  let encS2 := encProd encS1 (encProd encState encLog)
  have hLeavesFixed : ComputableInPolyTime
      (fun l : Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n =>
        fun u : Fin (2 ^ params.h) =>
          lmotsGenPKFixed spec params.ots hspec ident
            ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩ (l u))
      encL encLV := ComputableInPolyTime.of_finite _
  have hRoot : ComputableInPolyTime
      (fun l : Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n =>
        lmsTreeRootFixed spec params hspec ident (lmsHonestLeaves spec params ident l))
      encL encB := ComputableInPolyTime.of_finite _
  have hRunIn : ComputableInPolyTime
      (fun p : (Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n) × State =>
        (p.1, fun u : Fin (2 ^ params.h) =>
          lmotsGenPKFixed spec params.ots hspec ident
            ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩ (p.1 u),
          p.2, ([] : List (Fin (2 ^ params.h) × List Byte))))
      encS1 (encProd encL (encProd encLV (encProd encState encLog))) :=
    (ComputableInPolyTime.fst encL encState).prod
      ((hLeavesFixed.comp (ComputableInPolyTime.fst encL encState)).prod
        ((ComputableInPolyTime.snd encL encState).prod
          (ComputableInPolyTime.const (encIn := encS1) (encOut := encLog) [])))
  have hFinIn : ComputableInPolyTime
      (fun p : ((Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n) × State) ×
          (State × List (Fin (2 ^ params.h) × List Byte)) => p.2.1)
      encS2 encState :=
    (ComputableInPolyTime.fst encState encLog).comp
      (ComputableInPolyTime.snd encS1 (encProd encState encLog))
  have hCol := computableInPolyTime_lmsExtractCollision spec params hspec ident hH
  let fPost : (((Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n) × State) ×
        (State × List (Fin (2 ^ params.h) × List Byte))) →
      (List Byte × LMSFixedSig params) → LMOTSHashCollision := fun s out =>
    let lv := fun u : Fin (2 ^ params.h) =>
      lmotsGenPKFixed spec params.ots hspec ident
        ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩ (s.1.1 u)
    let q32 : Fin (2 ^ 32) := ⟨out.2.q.val, lt_trans out.2.q.isLt params.two_pow_h_lt⟩
    let otsPK := lmotsPKFromSig spec params.ots hspec ident q32 out.2.otsSig.toByteSig out.1
    extractLMSMerkleCollision spec params ident (toByteListVec lv) out.2.q otsPK
      (toByteListVec out.2.authPath)
  have hPost : ComputableInPolyTime (fun p => fPost p.1 p.2)
      (encProd encS2 (encProd encByteString encSig)) encLMOTSHashCollision :=
    (hCol.comp
      ((hLeavesFixed.comp ((ComputableInPolyTime.fst encL encState).comp
          ((ComputableInPolyTime.fst encS1 (encProd encState encLog)).comp
            (ComputableInPolyTime.fst encS2 (encProd encByteString encSig))))).prod
        (ComputableInPolyTime.snd encS2 (encProd encByteString encSig)))).of_enc_eq fun _ => rfl
  have hrun := (hA.init.preprocess hRoot).keep_input.bind
    (((isPPTOn_runLMSRounds spec params hspec ident hH hA 0 q (by omega)).preprocess
        hRunIn).keep_input.bind
      ((hA.finish.preprocess hFinIn).map_with (f := fPost) hPost))
  refine hrun.congr fun leafSKs => ?_
  have hlvEq : toByteListVec (fun u : Fin (2 ^ params.h) =>
      lmotsGenPKFixed spec params.ots hspec ident
        ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩ (leafSKs u)) =
      lmsHonestLeaves spec params ident leafSKs := by
    funext u
    simp only [toByteListVec, lmotsGenPKFixed, lmsHonestLeaves]
    exact FixedBytes.toList_ofListExact _ _
  simp only [lmsTCRFinder, fPost, hlvEq, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map,
    Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun st₀ _ =>
    PMF.bind_congr_on_support _ _ _ fun ⟨st, log⟩ _ => ?_
  rw [PMF.map]
  simp only [ProbComp.eval_pure, Function.comp_def]

/-- **Fixed-parameter strict-PPT efficiency certificate for `lmsOTSForgerAt`**. -/
theorem isPPT_lmsOTSForgerAt (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) (ident : List Byte) (q : ℕ) (hq : q ≤ 2 ^ params.h)
    (u : Fin (2 ^ params.h)) (hH : ComputableInPolyTime spec.h encByteString encByteString)
    {State : Type} {encState : State ↪ List Bool}
    {A : LMSStatefulForger params State} (hA : A.IsPPT encState) :
    (lmsOTSForgerAt spec params hspec ident q hq u A).IsPPT
      (encLMSToOTSForgerState params encState) := by
  have : Finite (LMSFixedSig params) := finite_lmsFixedSig params
  have : Finite (LMOTSFixedSig params.ots) := finite_lmotsFixedSig params.ots
  let B := FixedBytes params.ots.n
  let L := Fin (2 ^ params.h) → Fin params.ots.chains → B
  let Log := List (Fin (2 ^ params.h) × List Byte)
  let OtsSig := LMOTSFixedSig params.ots
  let St := LMSToOTSForgerState params State
  let encB := encFixedBytes params.ots.n
  let encL := encLMSLeafSKs params
  let encLV := encFixedBytesVec (2 ^ params.h) params.ots.n
  let encLog := encList (encProd (encFinEnum (Fin (2 ^ params.h))) encByteString)
  let encSig := encLMSFixedSig params
  let encOts := encLMOTSFixedSig params.ots
  let encSt := encLMSToOTSForgerState params encState
  have hLeavesUpd : ComputableInPolyTime
      (fun p : B × L => Function.update (fun v : Fin (2 ^ params.h) =>
        lmotsGenPKFixed spec params.ots hspec ident
          ⟨v.val, lt_trans v.isLt params.two_pow_h_lt⟩ (p.2 v)) u p.1)
      (encProd encB encL) encLV := ComputableInPolyTime.of_finite _
  have hLvEq : ∀ (pkU : B) (otherSKs : L),
      toByteListVec (Function.update (fun v : Fin (2 ^ params.h) =>
          lmotsGenPKFixed spec params.ots hspec ident
            ⟨v.val, lt_trans v.isLt params.two_pow_h_lt⟩ (otherSKs v)) u pkU) =
        Function.update (lmsHonestLeaves spec params ident otherSKs) u pkU.toList := by
    intro pkU otherSKs
    funext v
    by_cases hv : v = u
    · subst hv
      simp [toByteListVec]
    · simp only [toByteListVec, Function.update_of_ne hv, lmotsGenPKFixed, lmsHonestLeaves]
      exact FixedBytes.toList_ofListExact _ _
  refine ⟨?_, ?_⟩
  · -- Stage 1: chooseMsg
    let encS1 := encProd encB encL
    let encS2 := encProd encS1 encState
    let encS3 := encProd encS2 (encProd encState encLog)
    have hRoot : ComputableInPolyTime
        (fun p : B × L => lmsTreeRootFixed spec params hspec ident
          (Function.update (lmsHonestLeaves spec params ident p.2) u p.1.toList))
        encS1 encB := ComputableInPolyTime.of_finite _
    have hRunIn : ComputableInPolyTime
        (fun p : (B × L) × State =>
          (p.1.2, Function.update (fun v : Fin (2 ^ params.h) =>
            lmotsGenPKFixed spec params.ots hspec ident
              ⟨v.val, lt_trans v.isLt params.two_pow_h_lt⟩ (p.1.2 v)) u p.1.1,
            p.2, ([] : Log)))
        encS2 (encProd encL (encProd encLV (encProd encState encLog))) :=
      ((ComputableInPolyTime.snd encB encL).comp (ComputableInPolyTime.fst encS1 encState)).prod
        ((hLeavesUpd.comp (ComputableInPolyTime.fst encS1 encState)).prod
          ((ComputableInPolyTime.snd encS1 encState).prod
            (ComputableInPolyTime.const (encIn := encS2) (encOut := encLog) [])))
    have hStEnd := (ComputableInPolyTime.fst encState encLog).comp
      (ComputableInPolyTime.snd encS2 (encProd encState encLog))
    by_cases hu : u.val < q
    · let fPost : (((B × L) × State) × (State × Log)) → (List Byte × State) → List Byte × St :=
        fun s out => (out.1, ⟨s.1.1.2, out.2, [], dummyLMOTSSig params.ots⟩)
      have hPost : ComputableInPolyTime (fun p => fPost p.1 p.2)
          (encProd encS3 (encProd encByteString encState)) (encProd encByteString encSt) := by
        have hWrap : ComputableInPolyTime
            (fun r : L × State => (⟨r.1, r.2, [], dummyLMOTSSig params.ots⟩ : St))
            (encProd encL encState) encSt := by realize_ppt
        have hOut := ComputableInPolyTime.snd encS3 (encProd encByteString encState)
        have hOther := (ComputableInPolyTime.snd encB encL).comp
          ((ComputableInPolyTime.fst encS1 encState).comp
            ((ComputableInPolyTime.fst encS2 (encProd encState encLog)).comp
              (ComputableInPolyTime.fst encS3 (encProd encByteString encState))))
        exact (((ComputableInPolyTime.fst encByteString encState).comp hOut).prod
          (hWrap.comp (hOther.prod ((ComputableInPolyTime.snd encByteString encState).comp hOut))))
          |>.of_enc_eq fun _ => rfl
      have hrun := (isPPTOn_sampleLMSLeafSKs encB params).keep_input.bind
        ((hA.init.preprocess hRoot).keep_input.bind
          (((isPPTOn_runLMSRounds spec params hspec ident hH hA 0 u.val (by omega)).preprocess
              hRunIn).keep_input.bind
            ((hA.queryMsg.preprocess hStEnd).map_with (f := fPost) hPost)))
      refine hrun.congr fun pkU => ?_
      simp only [lmsOTSForgerAt, hu, ↓reduceDIte, hLvEq, fPost, dummyLMOTSSig, ProbComp.eval_bind,
        ProbComp.eval_map, PMF.bind_map, Function.comp_def]
      refine PMF.bind_congr_on_support _ _ _ fun otherSKs _ =>
        PMF.bind_congr_on_support _ _ _ fun st₀ _ =>
          PMF.bind_congr_on_support _ _ _ fun ⟨stU, _⟩ _ => ?_
      rw [PMF.map]
      simp only [ProbComp.eval_pure, Function.comp_def]
    · let fPost : (((B × L) × State) × (State × Log)) → (List Byte × LMSFixedSig params) →
          List Byte × St :=
        fun s out => ((0 : Byte) :: out.1, ⟨s.1.1.2, s.2.1, out.1, out.2.otsSig⟩)
      have hPost : ComputableInPolyTime (fun p => fPost p.1 p.2)
          (encProd encS3 (encProd encByteString encSig)) (encProd encByteString encSt) := by
        have hCons0 : ComputableInPolyTime (fun m : List Byte => (0 : Byte) :: m)
            encByteString encByteString := by realize_ppt
        have hOts : ComputableInPolyTime (fun s : LMSFixedSig params => s.otsSig)
            encSig encOts := ComputableInPolyTime.of_finite _
        have hWrap : ComputableInPolyTime
            (fun r : L × State × List Byte × OtsSig => (⟨r.1, r.2.1, r.2.2.1, r.2.2.2⟩ : St))
            (encProd encL (encProd encState (encProd encByteString encOts))) encSt := by realize_ppt
        have hOut := ComputableInPolyTime.snd encS3 (encProd encByteString encSig)
        have h3 := ComputableInPolyTime.fst encS3 (encProd encByteString encSig)
        have hOther := (ComputableInPolyTime.snd encB encL).comp
          ((ComputableInPolyTime.fst encS1 encState).comp
            ((ComputableInPolyTime.fst encS2 (encProd encState encLog)).comp h3))
        have hMStar := (ComputableInPolyTime.fst encByteString encSig).comp hOut
        have hOtsSig := hOts.comp ((ComputableInPolyTime.snd encByteString encSig).comp hOut)
        exact ((hCons0.comp hMStar).prod
          (hWrap.comp (hOther.prod ((hStEnd.comp h3).prod (hMStar.prod hOtsSig))))).of_enc_eq
          fun _ => rfl
      have hrun := (isPPTOn_sampleLMSLeafSKs encB params).keep_input.bind
        ((hA.init.preprocess hRoot).keep_input.bind
          (((isPPTOn_runLMSRounds spec params hspec ident hH hA 0 q (by omega)).preprocess
              hRunIn).keep_input.bind
            ((hA.finish.preprocess hStEnd).map_with (f := fPost) hPost)))
      refine hrun.congr fun pkU => ?_
      simp only [lmsOTSForgerAt, hu, ↓reduceDIte, hLvEq, fPost, ProbComp.eval_bind,
        ProbComp.eval_map, PMF.bind_map, Function.comp_def]
      refine PMF.bind_congr_on_support _ _ _ fun otherSKs _ =>
        PMF.bind_congr_on_support _ _ _ fun st₀ _ =>
          PMF.bind_congr_on_support _ _ _ fun ⟨stEnd, _⟩ _ => ?_
      rw [PMF.map]
      simp only [ProbComp.eval_pure, Function.comp_def]
  · -- Stage 2: forge
    let encIn := encProd encB (encProd encSt encOts)
    by_cases hu : u.val < q
    · have hInPk := ComputableInPolyTime.fst encB (encProd encSt encOts)
      have hInR := ComputableInPolyTime.snd encB (encProd encSt encOts)
      have hInSt := (ComputableInPolyTime.fst encSt encOts).comp hInR
      have hInSig := (ComputableInPolyTime.snd encSt encOts).comp hInR
      have hGetOther : ComputableInPolyTime (fun s : St => s.otherSKs) encSt encL := by realize_ppt
      have hGetAdv : ComputableInPolyTime (fun s : St => s.advState) encSt encState := by
        realize_ppt
      have hMkSigU : ComputableInPolyTime
          (fun t : (B × L) × OtsSig =>
            let leaves := Function.update (lmsHonestLeaves spec params ident t.1.2) u t.1.1.toList
            (⟨u, t.2, lmsAuthPathFixed spec params hspec ident leaves u⟩ : LMSFixedSig params))
          (encProd (encProd encB encL) encOts) encSig := ComputableInPolyTime.of_finite _
      have hRecvIn := (hGetAdv.comp hInSt).prod
        (hMkSigU.comp ((hInPk.prod (hGetOther.comp hInSt)).prod hInSig))
      let encS1 := encProd encIn encState
      have hRunIn : ComputableInPolyTime
          (fun p : (B × St × OtsSig) × State =>
            (p.1.2.1.otherSKs, Function.update (fun v : Fin (2 ^ params.h) =>
              lmotsGenPKFixed spec params.ots hspec ident
                ⟨v.val, lt_trans v.isLt params.two_pow_h_lt⟩ (p.1.2.1.otherSKs v)) u p.1.1,
              p.2, ([] : Log)))
          encS1 (encProd encL (encProd encLV (encProd encState encLog))) := by
        have h1 := ComputableInPolyTime.fst encIn encState
        have hOther := hGetOther.comp (hInSt.comp h1)
        exact hOther.prod ((hLeavesUpd.comp ((hInPk.comp h1).prod hOther)).prod
          ((ComputableInPolyTime.snd encIn encState).prod
            (ComputableInPolyTime.const (encIn := encS1) (encOut := encLog) [])))
      have hOts : ComputableInPolyTime (fun s : LMSFixedSig params => s.otsSig) encSig encOts :=
        ComputableInPolyTime.of_finite _
      have hStrip := (ComputableInPolyTime.fst encByteString encSig).prod
        (hOts.comp (ComputableInPolyTime.snd encByteString encSig))
      have hrun := (hA.receiveSig.preprocess hRecvIn).keep_input.bind
        (((isPPTOn_runLMSRounds spec params hspec ident hH hA (u.val + 1)
            (q - 1 - u.val) (by omega)).preprocess hRunIn).bind
          ((hA.finish.preprocess (ComputableInPolyTime.fst encState encLog)).map hStrip))
      refine hrun.congr fun ⟨pkU, st, σU⟩ => ?_
      simp only [lmsOTSForgerAt, hu, ↓reduceDIte, hLvEq, ProbComp.eval_bind, ProbComp.eval_map,
        PMF.bind_map, Function.comp_def]
      refine PMF.bind_congr_on_support _ _ _ fun stNext _ =>
        PMF.bind_congr_on_support _ _ _ fun ⟨stEnd, _⟩ _ => ?_
      rw [PMF.map]
      simp only [ProbComp.eval_pure, Function.comp_def]
    · have hDet : ComputableInPolyTime
          (fun p : B × St × OtsSig => (p.2.1.precomputedMsg, p.2.1.precomputedSig))
          encIn (encProd encByteString encOts) := by realize_ppt
      refine hDet.isPPTOn.congr fun ⟨pkU, st, σU⟩ => ?_
      simp only [lmsOTSForgerAt, hu, ↓reduceDIte]

end Cslib.Crypto.Protocols.HashSig
