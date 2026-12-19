/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Hash.Blake3PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.OptionMatch
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-Time Collision Extraction and Word-Level Certificates for BLAKE3

Uniform `ComputableInPolyTime` certificates for deterministic BLAKE3 tree collision extraction
(`extractChunkCollision`, `extractSubtreeCollisionOpt`, `extractTreeCollisionOpt`) and the
canonical word-level validity, root-input, and collision-extraction maps consumed by
`Blake3Security`.

## References

* [J. O'Connor, J.-P. Aumasson, S. Neves, Z. Wilcox-O'Hearn, *The BLAKE3 Hashing
  Framework*][C2SPBLAKE3], Sections 1.1–1.3, 2.4, 3.1, 4.1–4.3, and 5.1.
-/

public section

namespace Cslib.Crypto.Protocols.Hash.Blake3

open Cslib Cslib.Crypto.Protocols.Hash Cslib.Crypto.Protocols.Hash.Blake3Tree Turing.MultiTapeTM

/-! ### Private extraction parameter/state structures and fold equivalence -/

private structure ExtractPar (Param CV : Type) where
  param : Param
  key₁ : CV
  key₂ : CV
  mode : Mode

private enc_structure encExtractPar (Param : Type) (CV : Type) (encParam : Param ↪ List Bool)
    (encCV : CV ↪ List Bool) : ExtractPar Param CV where
  param : encParam, key₁ : encCV, key₂ : encCV, mode : encMode

private structure ExtractState (CV Block : Type) where
  base : ℕ
  isRoot : Bool
  chunks₁ : List (Chunk Block)
  chunks₂ : List (Chunk Block)
  found : Option (CompressInput CV Block × CompressInput CV Block)

private enc_structure encExtractState (CV : Type) (Block : Type) (encCV : CV ↪ List Bool)
    (encBlock : Block ↪ List Bool) : ExtractState CV Block where
  base : encUnary, isRoot : encBool, chunks₁ : (encChunks encBlock), chunks₂ : (encChunks encBlock),
  found : (encSilentOption (encProd (encCompressInput CV Block encCV encBlock)
    (encCompressInput CV Block encCV encBlock)))

private structure ChunkColReq (Param CV Block : Type) where
  param : Param
  key₁ : CV
  key₂ : CV
  idx : ℕ
  mode : Mode
  isRoot : Bool
  c₁ : Chunk Block
  c₂ : Chunk Block

private enc_structure encChunkColReq (Param : Type) (CV : Type) (Block : Type)
    (encParam : Param ↪ List Bool) (encCV : CV ↪ List Bool) (encBlock : Block ↪ List Bool) :
    ChunkColReq Param CV Block where
  param : encParam, key₁ : encCV, key₂ : encCV, idx : encUnary, mode : encMode, isRoot : encBool,
  c₁ : (encChunk Block encBlock), c₂ : (encChunk Block encBlock)

private structure SubtreeColReq (Param CV Block : Type) where
  param : Param
  key₁ : CV
  key₂ : CV
  mode : Mode
  isRoot : Bool
  chunks₁ : List (Chunk Block)
  chunks₂ : List (Chunk Block)

private enc_structure encSubtreeColReq (Param : Type) (CV : Type) (Block : Type)
    (encParam : Param ↪ List Bool) (encCV : CV ↪ List Bool) (encBlock : Block ↪ List Bool) :
    SubtreeColReq Param CV Block where
  param : encParam, key₁ : encCV, key₂ : encCV, mode : encMode, isRoot : encBool,
  chunks₁ : (encChunks encBlock), chunks₂ : (encChunks encBlock)

private structure TreeColReq (Param CV Block : Type) where
  param : Param
  q₁ : TreeQuery CV Block
  q₂ : TreeQuery CV Block

private enc_structure encTreeColReq (Param : Type) (CV : Type) (Block : Type)
    (encParam : Param ↪ List Bool) (encCV : CV ↪ List Bool) (encBlock : Block ↪ List Bool) :
    TreeColReq Param CV Block where
  param : encParam, q₁ : (encTreeQuery CV Block encCV encBlock),
  q₂ : (encTreeQuery CV Block encCV encBlock)

section ExtractFold

variable {CV Block : Type} [DecidableEq CV] [DecidableEq Block]

private def extractStep (c : CompressInput CV Block → CV) (p : CV → CV → Block)
    (key₁ key₂ : CV) (mode : Mode) (st : ExtractState CV Block) (_ : Unit) :
    ExtractState CV Block :=
  match st.found with
  | some res => ⟨0, false, [], [], some res⟩
  | none =>
    match st.chunks₁.head?, st.chunks₂.head? with
    | some c₁, some c₂ =>
      if st.chunks₁.length = 1 ∧ st.chunks₂.length = 1 then
        ⟨0, false, [], [], some (extractChunkCollision c key₁ key₂ st.base mode st.isRoot c₁ c₂)⟩
      else
        match subtreeOutputOpt c p key₁ mode st.base st.chunks₁,
          subtreeOutputOpt c p key₂ mode st.base st.chunks₂ with
        | some o₁, some o₂ =>
          let in₁ := if st.isRoot then o₁.toRootInput 0 else o₁.toInput
          let in₂ := if st.isRoot then o₂.toRootInput 0 else o₂.toInput
          if st.chunks₁.length = 1 ∨ st.chunks₂.length = 1 ∨ in₁ ≠ in₂ then
            ⟨0, false, [], [], some (in₁, in₂)⟩
          else
            let k₁ := largestPowerOfTwoLt st.chunks₁.length
            let k₂ := largestPowerOfTwoLt st.chunks₂.length
            let (l₁, l₂) := (st.chunks₁.take k₁, st.chunks₂.take k₂)
            if l₁ ≠ l₂ then ⟨st.base, false, l₁, l₂, none⟩
            else ⟨st.base + k₁, false, st.chunks₁.drop k₁, st.chunks₂.drop k₂, none⟩
        | _, _ => ⟨0, false, [], [], none⟩
    | _, _ => ⟨0, false, [], [], none⟩

private theorem extractStep_eq_of_some (c : CompressInput CV Block → CV) (p : CV → CV → Block)
    (k₁ k₂ : CV) (m : Mode) (st : ExtractState CV Block)
    (res : CompressInput CV Block × CompressInput CV Block)
    (h : (extractStep c p k₁ k₂ m st ()).found = some res) :
    extractStep c p k₁ k₂ m st () = ⟨0, false, [], [], some res⟩ := by
  dsimp only [extractStep] at h ⊢
  cases hf : st.found with
  | some r => simp only [hf] at h ⊢; cases h; rfl
  | none =>
    simp only [hf] at h ⊢
    cases h1 : st.chunks₁.head? with
    | none => simp [h1] at h
    | some c₁ =>
      cases h2 : st.chunks₂.head? with
      | none => simp [h1, h2] at h
      | some c₂ =>
        simp only [h1, h2] at h ⊢
        by_cases hlen : st.chunks₁.length = 1 ∧ st.chunks₂.length = 1
        · simp only [hlen] at h ⊢
          cases h
          rfl
        · simp only [hlen, ↓reduceIte] at h ⊢
          cases ho₁ : subtreeOutputOpt c p k₁ m st.base st.chunks₁ with
          | none => simp [ho₁] at h
          | some o₁ =>
            cases ho₂ : subtreeOutputOpt c p k₂ m st.base st.chunks₂ with
            | none => simp [ho₁, ho₂] at h
            | some o₂ =>
              simp only [ho₁, ho₂] at h ⊢
              by_cases hc : st.chunks₁.length = 1 ∨ st.chunks₂.length = 1 ∨
                  (if st.isRoot then o₁.toRootInput 0 else o₁.toInput) ≠
                    (if st.isRoot then o₂.toRootInput 0 else o₂.toInput)
              · simp only [hc, ↓reduceIte] at h ⊢; cases h; rfl
              · simp only [hc, ↓reduceIte] at h; split_ifs at h

private theorem extractStep_done (c : CompressInput CV Block → CV) (p : CV → CV → Block)
    (k₁ k₂ : CV) (m : Mode) (res : CompressInput CV Block × CompressInput CV Block) :
    ∀ j, ((List.replicate j ()).foldl (extractStep c p k₁ k₂ m)
        ⟨0, false, [], [], some res⟩).found = some res
  | 0 => rfl
  | j + 1 => by
    simp only [List.replicate_succ, List.foldl_cons, extractStep]
    exact extractStep_done c p k₁ k₂ m res j

private theorem extractSubtreeCollisionFuel_eq_foldl (c : CompressInput CV Block → CV)
    (p : CV → CV → Block) (k₁ k₂ : CV) (m : Mode) :
    ∀ fuel base isRoot (cs₁ : List (Chunk Block)) (h₁ : cs₁ ≠ [])
      (cs₂ : List (Chunk Block)) (h₂ : cs₂ ≠ []) (hle : cs₁.length + cs₂.length ≤ fuel),
      ((List.replicate fuel ()).foldl (extractStep c p k₁ k₂ m)
        ⟨base, isRoot, cs₁, cs₂, none⟩).found =
      some (extractSubtreeCollisionFuel c p k₁ k₂ m fuel base isRoot cs₁ h₁ cs₂ h₂ hle)
  | 0, _, _, cs₁, h₁, _, _, hle => absurd (List.length_pos_of_ne_nil h₁) (by omega)
  | fuel + 1, base, isRoot, cs₁, h₁, cs₂, h₂, hle => by
    match cs₁, h₁, cs₂, h₂ with
    | [], h, _, _ | _, _, [], h => exact absurd rfl h
    | [c₁], _, [c₂], _ =>
      simpa only [List.replicate_succ, List.foldl_cons, extractStep, List.head?_cons,
        List.length_singleton, and_self, ↓reduceIte, extractSubtreeCollisionFuel]
        using extractStep_done c p k₁ k₂ m _ fuel
    | [c₁], _, c₂₁ :: c₂₂ :: r₂, _ =>
      have hne2 : (c₂₁ :: c₂₂ :: r₂).length ≠ 1 := by simp
      cases isRoot <;>
        simpa only [List.replicate_succ, List.foldl_cons, extractStep, List.head?_cons,
          subtreeOutputOpt, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceDIte,
          List.length_singleton, hne2, and_false, true_or, ↓reduceIte, Bool.false_eq_true,
          extractSubtreeCollisionFuel, subtreeOutput_singleton]
          using extractStep_done c p k₁ k₂ m _ fuel
    | c₁₁ :: c₁₂ :: r₁, _, [c₂], _ =>
      have hne1 : (c₁₁ :: c₁₂ :: r₁).length ≠ 1 := by simp
      cases isRoot <;>
        simpa only [List.replicate_succ, List.foldl_cons, extractStep, List.head?_cons,
          subtreeOutputOpt, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceDIte,
          List.length_singleton, hne1, false_and, or_true, true_or, ↓reduceIte, Bool.false_eq_true,
          extractSubtreeCollisionFuel, subtreeOutput_singleton]
          using extractStep_done c p k₁ k₂ m _ fuel
    | c₁₁ :: c₁₂ :: r₁, _, c₂₁ :: c₂₂ :: r₂, _ =>
      have hne1 : (c₁₁ :: c₁₂ :: r₁).length ≠ 1 := by simp
      have hne2 : (c₂₁ :: c₂₂ :: r₂).length ≠ 1 := by simp
      cases isRoot <;>
        simp only [List.replicate_succ, List.foldl_cons, extractStep, List.head?_cons,
          subtreeOutputOpt, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceDIte, hne1, hne2,
          and_self, false_or, Bool.false_eq_true, ↓reduceIte, extractSubtreeCollisionFuel] <;>
        split_ifs
      · exact extractSubtreeCollisionFuel_eq_foldl c p k₁ k₂ m fuel _ false _ _ _ _ _
      · exact extractSubtreeCollisionFuel_eq_foldl c p k₁ k₂ m fuel base false _ _ _ _ _
      · exact extractStep_done c p k₁ k₂ m _ fuel
      · exact extractSubtreeCollisionFuel_eq_foldl c p k₁ k₂ m fuel _ false _ _ _ _ _
      · exact extractSubtreeCollisionFuel_eq_foldl c p k₁ k₂ m fuel base false _ _ _ _ _
      · exact extractStep_done c p k₁ k₂ m _ fuel

private theorem extractStep_inv_none {encBlock : Block ↪ List Bool}
    (c : CompressInput CV Block → CV) (p : CV → CV → Block) (k₁ k₂ : CV) (m : Mode)
    (cs₁₀ cs₂₀ : List (Chunk Block)) (st : ExtractState CV Block)
    (hnone : st.found = none) (hb : st.base + st.chunks₁.length ≤ cs₁₀.length)
    (h1 : (encChunks encBlock st.chunks₁).length ≤ (encChunks encBlock cs₁₀).length)
    (h2 : (encChunks encBlock st.chunks₂).length ≤ (encChunks encBlock cs₂₀).length)
    (hnext : (extractStep c p k₁ k₂ m st ()).found = none) :
    let st' := extractStep c p k₁ k₂ m st ()
    st'.base + st'.chunks₁.length ≤ cs₁₀.length ∧
      (encChunks encBlock st'.chunks₁).length ≤ (encChunks encBlock cs₁₀).length ∧
      (encChunks encBlock st'.chunks₂).length ≤ (encChunks encBlock cs₂₀).length := by
  have hsub (l : List (Chunk Block)) (k : ℕ) :
      (encChunks encBlock (l.take k)).length ≤ (encChunks encBlock l).length ∧
      (encChunks encBlock (l.drop k)).length ≤ (encChunks encBlock l).length := by
    have hlen : (encChunks encBlock l).length =
        (encChunks encBlock (l.take k)).length + (encChunks encBlock (l.drop k)).length := by
      conv_lhs => rw [← List.take_append_drop k l]
      simp only [encChunks, encList_append, List.length_append]
    omega
  dsimp only [extractStep] at hnext ⊢
  simp only [hnone] at hnext ⊢
  cases hhd1 : st.chunks₁.head? with
  | none => simp
  | some c₁ =>
    cases hhd2 : st.chunks₂.head? with
    | none => simp
    | some c₂ =>
      simp only [hhd1, hhd2] at hnext ⊢
      by_cases hlen : st.chunks₁.length = 1 ∧ st.chunks₂.length = 1
      · simp [hlen] at hnext
      · simp only [hlen, ↓reduceIte] at hnext ⊢
        cases ho₁ : subtreeOutputOpt c p k₁ m st.base st.chunks₁ with
        | none => simp
        | some o₁ =>
          cases ho₂ : subtreeOutputOpt c p k₂ m st.base st.chunks₂ with
          | none => simp
          | some o₂ =>
            simp only [ho₁, ho₂] at hnext ⊢
            by_cases hc : st.chunks₁.length = 1 ∨ st.chunks₂.length = 1 ∨
                (if st.isRoot then o₁.toRootInput 0 else o₁.toInput) ≠
                  (if st.isRoot then o₂.toRootInput 0 else o₂.toInput)
            · simp [hc] at hnext
            · simp only [hc, ↓reduceIte] at hnext ⊢
              have hpos : 1 ≤ st.chunks₁.length := by
                cases hcs : st.chunks₁ <;> simp [hcs] at hhd1 ⊢
              split_ifs
              · have htk1 := hsub st.chunks₁ (largestPowerOfTwoLt st.chunks₁.length)
                have htk2 := hsub st.chunks₂ (largestPowerOfTwoLt st.chunks₂.length)
                exact ⟨by simp only [List.length_take]; omega, htk1.1.trans h1, htk2.1.trans h2⟩
              · have hdp1 := hsub st.chunks₁ (largestPowerOfTwoLt st.chunks₁.length)
                have hdp2 := hsub st.chunks₂ (largestPowerOfTwoLt st.chunks₂.length)
                have hlt := largestPowerOfTwoLt_lt hpos
                exact ⟨by simp only [List.length_drop]; omega, hdp1.2.trans h1, hdp2.2.trans h2⟩

end ExtractFold

section ExtractPoly

variable {Param CV Block : Type} [DecidableEq CV] [DecidableEq Block]
  {encParam : Param ↪ List Bool} {encCV : CV ↪ List Bool} {encBlock : Block ↪ List Bool}
  {compress : Param → CompressInput CV Block → CV} {pairCV : Param → CV → CV → Block}
  {cvBound : Param → ℕ}
  (hCompress : ComputableInPolyTime (fun p : Param × CompressInput CV Block => compress p.1 p.2)
    (encParamCompress encParam encCV encBlock) encCV)
  (hPair : ComputableInPolyTime (fun p : Param × CV × CV => pairCV p.1 p.2.1 p.2.2)
    (encParamPairCV encParam encCV) encBlock)
  (hCVBound : ComputableInPolyTime cvBound encParam encUnary)
  (hCVLen : ∀ d inp, (encCV (compress d inp)).length ≤ cvBound d)
include hCompress hCVBound hCVLen
open ComputableInPolyTime

private theorem computableInPolyTime_extractChunkCollision :
    ComputableInPolyTime
      (fun r : ChunkColReq Param CV Block =>
        extractChunkCollision (compress r.param) r.key₁ r.key₂ r.idx r.mode r.isRoot r.c₁ r.c₂)
      (encChunkColReq Param CV Block encParam encCV encBlock)
      (encProd (encCompressInput CV Block encCV encBlock)
        (encCompressInput CV Block encCV encBlock)) := by
  let co (r : ChunkEvalReq Param CV Block) :=
    chunkOutput (compress r.param) r.key r.idx r.mode r.chunk
  let ct (r : ChunkTraceReq Param CV Block) :=
    chunkTrace (compress r.param) r.key r.idx r.mode r.isRoot r.chunk
  have _ : ComputableInPolyTime (fun f : BitVec 32 => f ||| flagRoot) encBitVec32 encBitVec32 :=
    of_finite _
  have _ : ComputableInPolyTime co (encChunkEvalReq Param CV Block encParam encCV encBlock)
      (encOutput CV Block encCV encBlock) :=
    computableInPolyTime_chunkOutput hCompress hCVBound hCVLen
  have _ : ComputableInPolyTime ct (encChunkTraceReq Param CV Block encParam encCV encBlock)
      (encList (encCompressInput CV Block encCV encBlock)) :=
    computableInPolyTime_chunkTrace hCompress hCVBound hCVLen
  change ComputableInPolyTime
    (fun r : ChunkColReq Param CV Block =>
      let t₁ := ct ⟨r.param, r.key₁, r.idx, r.mode, r.isRoot, r.c₁⟩
      let t₂ := ct ⟨r.param, r.key₂, r.idx, r.mode, r.isRoot, r.c₂⟩
      match (t₁.zip t₂).find? (fun p => decide (p.1 ≠ p.2)) with
      | some p => p
      | none =>
        let o₁ := co ⟨r.param, r.key₁, r.idx, r.mode, r.c₁⟩
        let o₂ := co ⟨r.param, r.key₂, r.idx, r.mode, r.c₂⟩
        if r.isRoot then (o₁.toRootInput 0, o₂.toRootInput 0) else (o₁.toInput, o₂.toInput)) _ _
  unfold Output.toRootInput Output.toInput
  option_match_to_elim
  polytime

include hPair

private theorem computableInPolyTime_extractStep :
    ComputableInPolyTime
      (fun q : (ExtractPar Param CV × ExtractState CV Block) × Unit =>
        extractStep (compress q.1.1.param) (pairCV q.1.1.param) q.1.1.key₁ q.1.1.key₂ q.1.1.mode
          q.1.2 q.2)
      (encProd (encProd (encExtractPar Param CV encParam encCV)
        (encExtractState CV Block encCV encBlock)) encUnit)
      (encExtractState CV Block encCV encBlock) := by
  let sub (r : SubtreeEvalReq Param CV Block) :=
    subtreeOutputOpt (compress r.param) (pairCV r.param) r.key r.mode r.base r.chunks
  let cc (r : ChunkColReq Param CV Block) :=
    extractChunkCollision (compress r.param) r.key₁ r.key₂ r.idx r.mode r.isRoot r.c₁ r.c₂
  have _ : ComputableInPolyTime (fun f : BitVec 32 => f ||| flagRoot) encBitVec32 encBitVec32 :=
    of_finite _
  have _ : ComputableInPolyTime (List.head? (α := Chunk Block)) (encChunks encBlock)
      (encSilentOption (encChunk Block encBlock)) := head? _
  have _ := computableInPolyTime_largestPowerOfTwoLt
  have _ : ComputableInPolyTime sub (encSubtreeEvalReq Param CV Block encParam encCV encBlock)
      (encSilentOption (encOutput CV Block encCV encBlock)) :=
    computableInPolyTime_subtreeOutputOpt hCompress hPair hCVBound hCVLen
  have _ : ComputableInPolyTime cc (encChunkColReq Param CV Block encParam encCV encBlock)
      (encProd (encCompressInput CV Block encCV encBlock)
        (encCompressInput CV Block encCV encBlock)) :=
    computableInPolyTime_extractChunkCollision hCompress hCVBound hCVLen
  change ComputableInPolyTime (fun q : (ExtractPar Param CV × ExtractState CV Block) × Unit =>
    match q.1.2.found with
    | some res => (⟨0, false, [], [], some res⟩ : ExtractState CV Block)
    | none =>
      match q.1.2.chunks₁.head?, q.1.2.chunks₂.head? with
      | some c₁, some c₂ =>
        if q.1.2.chunks₁.length = 1 ∧ q.1.2.chunks₂.length = 1 then
          ⟨0, false, [], [], some (cc ⟨q.1.1.param, q.1.1.key₁, q.1.1.key₂, q.1.2.base,
            q.1.1.mode, q.1.2.isRoot, c₁, c₂⟩)⟩
        else
          match sub ⟨q.1.1.param, q.1.1.key₁, q.1.1.mode, q.1.2.base, q.1.2.chunks₁⟩,
            sub ⟨q.1.1.param, q.1.1.key₂, q.1.1.mode, q.1.2.base, q.1.2.chunks₂⟩ with
          | some o₁, some o₂ =>
            let in₁ := if q.1.2.isRoot then o₁.toRootInput 0 else o₁.toInput
            let in₂ := if q.1.2.isRoot then o₂.toRootInput 0 else o₂.toInput
            if q.1.2.chunks₁.length = 1 ∨ q.1.2.chunks₂.length = 1 ∨ in₁ ≠ in₂ then
              ⟨0, false, [], [], some (in₁, in₂)⟩
            else
              let k₁ := largestPowerOfTwoLt q.1.2.chunks₁.length
              let k₂ := largestPowerOfTwoLt q.1.2.chunks₂.length
              let (l₁, l₂) := (q.1.2.chunks₁.take k₁, q.1.2.chunks₂.take k₂)
              if l₁ ≠ l₂ then ⟨q.1.2.base, false, l₁, l₂, none⟩
              else ⟨q.1.2.base + k₁, false, q.1.2.chunks₁.drop k₁, q.1.2.chunks₂.drop k₂, none⟩
          | _, _ => ⟨0, false, [], [], none⟩
      | _, _ => ⟨0, false, [], [], none⟩) _ _
  unfold Output.toRootInput Output.toInput
  option_match_to_elim
  polytime

omit [DecidableEq CV] [DecidableEq Block] hCompress hPair hCVBound hCVLen in
private theorem extractSubtree_base_len (r : SubtreeColReq Param CV Block)
    (st : ExtractState CV Block) (hnone : st.found = none)
    (hb : st.base + st.chunks₁.length ≤ r.chunks₁.length)
    (h1 : (encChunks encBlock st.chunks₁).length ≤ (encChunks encBlock r.chunks₁).length)
    (h2 : (encChunks encBlock st.chunks₂).length ≤ (encChunks encBlock r.chunks₂).length) :
    (encExtractState CV Block encCV encBlock st).length ≤
      6 * (encSubtreeColReq Param CV Block encParam encCV encBlock r).length + 12 := by
  let encIn := encSubtreeColReq Param CV Block encParam encCV encBlock
  rcases st with ⟨s1, s2, s3, s4, s5⟩
  dsimp only at hnone hb h1 h2
  have hbase : s1 ≤ (encIn r).length := (Nat.le_add_right _ _).trans
    (hb.trans ((Turing.MultiTapeTM.length_le_length_encList (encChunk Block encBlock)
        r.chunks₁).trans
      (by enc_len [encIn, encSubtreeColReq_apply, encSubtreeColReqFields, encChunks])))
  have hcs1 : (encChunks encBlock s3).length ≤ (encIn r).length :=
    h1.trans (by enc_len [encIn, encSubtreeColReq_apply, encSubtreeColReqFields])
  have hcs2 : (encChunks encBlock s4).length ≤ (encIn r).length :=
    h2.trans (by enc_len [encIn, encSubtreeColReq_apply, encSubtreeColReqFields])
  subst hnone
  dsimp only [encIn] at hbase hcs1 hcs2
  enc_len [encExtractState_apply, encExtractStateFields]

private theorem extractSubtree_fold_poly :
    ComputableInPolyTime
      (fun r : SubtreeColReq Param CV Block =>
        (List.replicate (r.chunks₁.length + r.chunks₂.length) ()).foldl
          (extractStep (compress r.param) (pairCV r.param) r.key₁ r.key₂ r.mode)
          ⟨0, r.isRoot, r.chunks₁, r.chunks₂, none⟩)
      (encSubtreeColReq Param CV Block encParam encCV encBlock)
      (encExtractState CV Block encCV encBlock) := by
  let encIn := encSubtreeColReq Param CV Block encParam encCV encBlock
  let encSt := encExtractState CV Block encCV encBlock
  have hstep := computableInPolyTime_extractStep hCompress hPair hCVBound hCVLen
  obtain ⟨cS, dS, hSpoly⟩ := hstep.polyBounded_length.exists_le
  let baseB (r : SubtreeColReq Param CV Block) : ℕ := 6 * (encIn r).length + 12
  let stepB (r : SubtreeColReq Param CV Block) : ℕ :=
    cS * (8 * (encIn r).length + 2 * baseB r + 24) ^ dS + baseB r + 8
  exact foldlWith_inv (encA := encUnit) (encL := encList encUnit)
    (step := fun (par : ExtractPar Param CV) st (_ : Unit) =>
      extractStep (compress par.param) (pairCV par.param) par.key₁ par.key₂ par.mode st ())
    (par := fun r : SubtreeColReq Param CV Block =>
      (⟨r.param, r.key₁, r.key₂, r.mode⟩ : ExtractPar Param CV))
    (list := fun r : SubtreeColReq Param CV Block =>
      List.replicate (r.chunks₁.length + r.chunks₂.length) ())
    (init := fun r : SubtreeColReq Param CV Block =>
      (⟨0, r.isRoot, r.chunks₁, r.chunks₂, none⟩ : ExtractState CV Block))
    (by polytime) (by polytime) (by polytime) hstep
    (inv := fun r st =>
      (st.found = none ∧ st.base + st.chunks₁.length ≤ r.chunks₁.length ∧
        (encChunks encBlock st.chunks₁).length ≤ (encChunks encBlock r.chunks₁).length ∧
        (encChunks encBlock st.chunks₂).length ≤ (encChunks encBlock r.chunks₂).length) ∨
      (∃ res, st = ⟨0, false, [], [], some res⟩ ∧ (encSt st).length ≤ stepB r))
    (fun _ => Or.inl ⟨rfl, by simp, le_rfl, le_rfl⟩)
    (fun r st _ _ hinv => by
      rcases hinv with ⟨hnone, hb, h1, h2⟩ | ⟨res, rfl, hlen⟩
      · cases hnext :
            (extractStep (compress r.param) (pairCV r.param) r.key₁ r.key₂ r.mode st ()).found with
        | some res =>
          have hstLen := extractSubtree_base_len (encParam := encParam) (encCV := encCV)
            (encBlock := encBlock) r st hnone hb h1 h2
          have hparLen : (encExtractPar Param CV encParam encCV
              ⟨r.param, r.key₁, r.key₂, r.mode⟩).length ≤ 2 * (encIn r).length + 4 := by
            enc_len [encIn, encExtractPar_apply, encExtractParFields, encSubtreeColReq_apply,
              encSubtreeColReqFields]
          have hargLen : (encProd (encProd (encExtractPar Param CV encParam encCV) encSt) encUnit
              ((⟨r.param, r.key₁, r.key₂, r.mode⟩, st), ())).length ≤
              8 * (encIn r).length + 2 * baseB r + 23 := by
            rw [length_encProd, length_encProd, encUnit_apply, List.length_nil]
            dsimp only [baseB, encSt, encIn] at hstLen hparLen ⊢; omega
          have hpow := Nat.mul_le_mul_left cS (Nat.pow_le_pow_left (by omega :
            (encProd (encProd (encExtractPar Param CV encParam encCV) encSt) encUnit
              ((⟨r.param, r.key₁, r.key₂, r.mode⟩, st), ())).length + 1 ≤
              8 * (encIn r).length + 2 * baseB r + 24) dS)
          exact Or.inr ⟨res, extractStep_eq_of_some _ _ _ _ _ st res hnext,
            (hSpoly ((⟨r.param, r.key₁, r.key₂, r.mode⟩, st), ())).trans
              (hpow.trans (by dsimp only [stepB]; omega))⟩
        | none =>
          exact Or.inl ⟨rfl,
            extractStep_inv_none _ _ _ _ _ r.chunks₁ r.chunks₂ st hnone hb h1 h2 hnext⟩
      · exact Or.inr ⟨res, rfl, hlen⟩)
    (size := stepB) (by dsimp only [stepB, baseB]; growth_poly) fun r st hinv => by
      rcases hinv with ⟨hnone, hb, h1, h2⟩ | ⟨_, _, hlen⟩
      · have hbl := extractSubtree_base_len (encParam := encParam) (encCV := encCV)
          (encBlock := encBlock) r st hnone hb h1 h2
        dsimp only [stepB, baseB, encSt, encIn] at hbl ⊢; omega
      · exact hlen

private theorem computableInPolyTime_extractSubtreeCollisionOpt :
    ComputableInPolyTime
      (fun r : SubtreeColReq Param CV Block =>
        extractSubtreeCollisionOpt (compress r.param) (pairCV r.param) r.key₁ r.key₂ r.mode
          r.isRoot r.chunks₁ r.chunks₂)
      (encSubtreeColReq Param CV Block encParam encCV encBlock)
      (encSilentOption (encProd (encCompressInput CV Block encCV encBlock)
        (encCompressInput CV Block encCV encBlock))) := by
  have _ := extractSubtree_fold_poly hCompress hPair hCVBound hCVLen
  exact (by polytime : ComputableInPolyTime (fun r : SubtreeColReq Param CV Block =>
      if ¬r.chunks₁.isEmpty ∧ ¬r.chunks₂.isEmpty then
        ((List.replicate (r.chunks₁.length + r.chunks₂.length) ()).foldl
          (extractStep (compress r.param) (pairCV r.param) r.key₁ r.key₂ r.mode)
          ⟨0, r.isRoot, r.chunks₁, r.chunks₂, none⟩).found
      else none)
      (encSubtreeColReq Param CV Block encParam encCV encBlock)
      (encSilentOption (encProd (encCompressInput CV Block encCV encBlock)
        (encCompressInput CV Block encCV encBlock)))).of_enc_eq
    fun ⟨d, k₁, k₂, m, r, cs₁, cs₂⟩ => by
    dsimp only [extractSubtreeCollisionOpt]
    by_cases h1 : cs₁ = []
    · simp [h1]
    · by_cases h2 : cs₂ = []
      · simp [h1, h2]
      · have h1' : cs₁.isEmpty = false := List.isEmpty_eq_false_iff.mpr h1
        have h2' : cs₂.isEmpty = false := List.isEmpty_eq_false_iff.mpr h2
        simp only [h1, h2, h1', h2', ne_eq, not_false_eq_true, ↓reduceDIte,
          Bool.false_eq_true, and_self, ↓reduceIte]
        exact congrArg (encSilentOption _)
          (extractSubtreeCollisionFuel_eq_foldl (compress d) (pairCV d) k₁ k₂ m
            (cs₁.length + cs₂.length) 0 r cs₁ h1 cs₂ h2 le_rfl).symm

private theorem computableInPolyTime_extractTreeCollisionOpt :
    ComputableInPolyTime
      (fun r : TreeColReq Param CV Block =>
        extractTreeCollisionOpt (compress r.param) (pairCV r.param) r.q₁ r.q₂)
      (encTreeColReq Param CV Block encParam encCV encBlock)
      (encSilentOption (encProd (encCompressInput CV Block encCV encBlock)
        (encCompressInput CV Block encCV encBlock))) := by
  let tr (r : TreeEvalReq Param CV Block) :=
    treeRootOutputOpt (compress r.param) (pairCV r.param) r.key r.mode r.chunks
  let es (r : SubtreeColReq Param CV Block) :=
    extractSubtreeCollisionOpt (compress r.param) (pairCV r.param) r.key₁ r.key₂ r.mode r.isRoot
      r.chunks₁ r.chunks₂
  have _ : ComputableInPolyTime (fun f : BitVec 32 => f ||| flagRoot) encBitVec32 encBitVec32 :=
    of_finite _
  have _ : ComputableInPolyTime tr (encTreeEvalReq Param CV Block encParam encCV encBlock)
      (encSilentOption (encOutput CV Block encCV encBlock)) :=
    computableInPolyTime_treeRootOutputOpt hCompress hPair hCVBound hCVLen
  have _ : ComputableInPolyTime es (encSubtreeColReq Param CV Block encParam encCV encBlock)
      (encSilentOption (encProd (encCompressInput CV Block encCV encBlock)
        (encCompressInput CV Block encCV encBlock))) :=
    computableInPolyTime_extractSubtreeCollisionOpt hCompress hPair hCVBound hCVLen
  exact (by unfold Output.toRootInput; option_match_to_elim; polytime :
    ComputableInPolyTime (fun r : TreeColReq Param CV Block =>
      if r.q₁.mode = r.q₂.mode then
        es ⟨r.param, r.q₁.key, r.q₂.key, r.q₁.mode, true, r.q₁.chunks, r.q₂.chunks⟩
      else
        match tr ⟨r.param, r.q₁.key, r.q₁.mode, r.q₁.chunks⟩,
          tr ⟨r.param, r.q₂.key, r.q₂.mode, r.q₂.chunks⟩ with
        | some o₁, some o₂ => some (o₁.toRootInput 0, o₂.toRootInput 0)
        | _, _ => none)
      (encTreeColReq Param CV Block encParam encCV encBlock)
      (encSilentOption (encProd (encCompressInput CV Block encCV encBlock)
        (encCompressInput CV Block encCV encBlock)))).of_enc_eq fun ⟨d, q₁, q₂⟩ => by
    by_cases h1 : q₁.chunks = []
    · simp [extractTreeCollisionOpt, es, tr, extractSubtreeCollisionOpt, treeRootOutputOpt, h1]
    · by_cases h2 : q₂.chunks = []
      · simp [extractTreeCollisionOpt, es, tr, extractSubtreeCollisionOpt, treeRootOutputOpt,
          h1, h2]
      · by_cases hm : q₁.mode = q₂.mode <;>
          simp [extractTreeCollisionOpt, extractTreeCollision, es, tr, extractSubtreeCollisionOpt,
            treeRootOutputOpt, h1, h2, hm]

end ExtractPoly

/-! ### Canonical word-level definitions and polynomial-time certificates -/

section WordDefs

variable {Param CV Block : Type} [DecidableEq CV] [DecidableEq Block]
  {encCV : CV ↪ List Bool} {encBlock : Block ↪ List Bool}
  (decCV : Decoder encCV) (decBlock : Decoder encBlock)

/-- Underlying compression function lifted to canonical `encCompressInput`-encoded words. -/
@[expose] def compressWord (compress : Param → CompressInput CV Block → CV)
    (d : Param) (w : List Bool) : Option CV :=
  ((partialDecCompressInput decCV decBlock).decode w).map (compress d)

/-- Validity test for canonical `encCompressInput`-encoded words. -/
@[expose] def validCompressWord (w : List Bool) : Bool :=
  ((partialDecCompressInput decCV decBlock).decode w).isSome

/-- BLAKE3 `treeRoot` lifted to canonical `encTreeQuery`-encoded words (`none` on empty chunks). -/
@[expose] def blake3TreeRootWord (compress : Param → CompressInput CV Block → CV)
    (pairCV : Param → CV → CV → Block) (d : Param) (w : List Bool) : Option CV :=
  ((partialDecTreeQuery decCV decBlock).decode w).bind fun q =>
    if h : q.chunks ≠ [] then some (treeRoot (compress d) (pairCV d) q.key q.mode q.chunks h)
    else none

/-- Validity test for multi-mode BLAKE3 `TreeQuery` words: canonical with non-empty chunks. -/
@[expose] def validBlake3TreeWord (_ : ℕ) (_ : Param) (w : List Bool) : Bool :=
  match (partialDecTreeQuery decCV decBlock).decode w with
  | some q => !q.chunks.isEmpty | none => false

/-- Validity test restricting `validBlake3TreeWord` to a fixed `(key d, mode)` pair. -/
@[expose] def validBlake3FixedModeWord (key : Param → CV) (mode : Mode) (_ : ℕ) (d : Param)
    (w : List Bool) : Bool :=
  match (partialDecTreeQuery decCV decBlock).decode w with
  | some q => !q.chunks.isEmpty && decide (q.key = key d ∧ q.mode = mode) | none => false

/-- Explicit collision-extraction map from two encoded `TreeQuery` words to encoded `CompressInput`
words. -/
@[expose] def extractBlake3CollisionWord (c : CompressInput CV Block → CV) (p : CV → CV → Block)
    (w₁ w₂ : List Bool) : List Bool × List Bool :=
  match (partialDecTreeQuery decCV decBlock).decode w₁,
    (partialDecTreeQuery decCV decBlock).decode w₂ with
  | some q₁, some q₂ =>
    match extractTreeCollisionOpt c p q₁ q₂ with
    | some r => (encCompressInput CV Block encCV encBlock r.1,
        encCompressInput CV Block encCV encBlock r.2)
    | none => ([], [])
  | _, _ => ([], [])

/-- Validity predicate for canonical `CompressInput` words whose `flagRoot` bit is set. -/
@[expose] def validRootCompressWord (w : List Bool) : Bool :=
  match (partialDecCompressInput decCV decBlock).decode w with
  | some inp => decide (inp.flags &&& flagRoot = flagRoot) | none => false

/-- Validity predicate for canonical `CompressInput` words whose `flagRoot` bit is clear
(`flags &&& flagRoot = 0#32`, strictly disjoint from every root call). -/
@[expose] def validNonRootCompressWord (w : List Bool) : Bool :=
  match (partialDecCompressInput decCV decBlock).decode w with
  | some inp => decide (inp.flags &&& flagRoot = 0#32) | none => false

end WordDefs

section KeyedWordDefs

variable {CV Block : Type} [DecidableEq CV] [DecidableEq Block]
  (encCV : CV ↪ List Bool) {encBlock : Block ↪ List Bool} (decBlock : Decoder encBlock)

/-- Validity predicate for single-mode keyed BLAKE3 (`Mode.keyedHash`): canonical non-empty chunk
list. -/
@[expose] def validBlake3KeyedWord (w : List Bool) : Bool :=
  match (partialDecChunks decBlock).decode w with
  | some cs => !cs.isEmpty | none => false

/-- Map a canonical non-empty chunk list to the encoded root compression input
`(treeRootOutput compressNonRoot pairCV keyInner .keyedHash cs hne).toRootInput 0`. -/
@[expose] def blake3KeyedRootInputWord (compressNonRoot : CompressInput CV Block → CV)
    (pairCV : CV → CV → Block) (keyInner : CV) (w : List Bool) : List Bool :=
  match (partialDecChunks decBlock).decode w with
  | some cs =>
    match treeRootOutputOpt compressNonRoot pairCV keyInner .keyedHash cs with
    | some o => encCompressInput CV Block encCV encBlock (o.toRootInput 0) | none => []
  | none => []

/-- Extract encoded non-root `compressNonRoot`-collision words from two colliding keyed-hash chunk
lists. -/
@[expose] def extractBlake3KeyedSubtreeWord (compressNonRoot : CompressInput CV Block → CV)
    (pairCV : CV → CV → Block) (keyInner : CV) (w₁ w₂ : List Bool) : List Bool × List Bool :=
  match (partialDecChunks decBlock).decode w₁, (partialDecChunks decBlock).decode w₂ with
  | some cs₁, some cs₂ =>
    match extractSubtreeCollisionOpt compressNonRoot pairCV keyInner keyInner .keyedHash false
        cs₁ cs₂ with
    | some p => (encCompressInput CV Block encCV encBlock p.1,
        encCompressInput CV Block encCV encBlock p.2)
    | none => ([], [])
  | _, _ => ([], [])

/-- Validity predicate for multi-mode BLAKE3 flag-separation queries (`ModeQuery`, non-empty). -/
@[expose] def validBlake3MultiModeWord (w : List Bool) : Bool :=
  match (partialDecModeQuery decBlock).decode w with
  | some q => !q.chunks.isEmpty | none => false

/-- Map a canonical `ModeQuery` to its encoded root compression input
`(treeRootOutput compressNonRoot pairCV keyInner q.mode q.chunks hne).toRootInput 0`. -/
@[expose] def blake3MultiModeRootInputWord (compressNonRoot : CompressInput CV Block → CV)
    (pairCV : CV → CV → Block) (keyInner : CV) (w : List Bool) : List Bool :=
  match (partialDecModeQuery decBlock).decode w with
  | some q =>
    match treeRootOutputOpt compressNonRoot pairCV keyInner q.mode q.chunks with
    | some o => encCompressInput CV Block encCV encBlock (o.toRootInput 0) | none => []
  | none => []

/-- Extract encoded non-root `compressNonRoot`-collision words from two colliding `ModeQuery`
words. -/
@[expose] def extractBlake3MultiModeSubtreeWord (compressNonRoot : CompressInput CV Block → CV)
    (pairCV : CV → CV → Block) (keyInner : CV) (w₁ w₂ : List Bool) : List Bool × List Bool :=
  match (partialDecModeQuery decBlock).decode w₁, (partialDecModeQuery decBlock).decode w₂ with
  | some q₁, some q₂ =>
    match extractSubtreeCollisionOpt compressNonRoot pairCV keyInner keyInner q₁.mode false
        q₁.chunks q₂.chunks with
    | some p => (encCompressInput CV Block encCV encBlock p.1,
        encCompressInput CV Block encCV encBlock p.2)
    | none => ([], [])
  | _, _ => ([], [])

end KeyedWordDefs

section WordPolyTime

open ComputableInPolyTime

/-- Polynomial-time certificate for `validBlake3KeyedWord`. -/
theorem computableInPolyTime_validBlake3KeyedWord {Block : Type} {encBlock : Block ↪ List Bool}
    (decBlock : Decoder encBlock) :
    ComputableInPolyTime (fun w : List Bool => validBlake3KeyedWord decBlock w)
      encBits encBool := by
  have _ := (partialDecChunks decBlock).computable
  unfold validBlake3KeyedWord
  option_match_to_elim
  polytime

/-- Polynomial-time certificate for `validBlake3MultiModeWord`. -/
theorem computableInPolyTime_validBlake3MultiModeWord {Block : Type} {encBlock : Block ↪ List Bool}
    (decBlock : Decoder encBlock) :
    ComputableInPolyTime (fun w : List Bool => validBlake3MultiModeWord decBlock w)
      encBits encBool := by
  have _ := (partialDecModeQuery decBlock).computable
  unfold validBlake3MultiModeWord
  option_match_to_elim
  polytime

/-- Polynomial-time certificate for `extractBlake3CollisionWord`. -/
theorem computableInPolyTime_extractBlake3CollisionWord {Param CV Block : Type}
    [DecidableEq CV] [DecidableEq Block]
    {encParam : Param ↪ List Bool} {encCV : CV ↪ List Bool} {encBlock : Block ↪ List Bool}
    (decCV : Decoder encCV) (decBlock : Decoder encBlock)
    {compress : Param → CompressInput CV Block → CV} {pairCV : Param → CV → CV → Block}
    {cvBound : Param → ℕ}
    (hCompress : ComputableInPolyTime (fun p : Param × CompressInput CV Block => compress p.1 p.2)
      (encParamCompress encParam encCV encBlock) encCV)
    (hPair : ComputableInPolyTime (fun p : Param × CV × CV => pairCV p.1 p.2.1 p.2.2)
      (encParamPairCV encParam encCV) encBlock)
    (hCVBound : ComputableInPolyTime cvBound encParam encUnary)
    (hCVLen : ∀ d inp, (encCV (compress d inp)).length ≤ cvBound d) :
    ComputableInPolyTime
      (fun x : (ℕ × Param) × (List Bool × List Bool) =>
        extractBlake3CollisionWord decCV decBlock (compress x.1.2) (pairCV x.1.2) x.2.1 x.2.2)
      (encProd (encParamWith encParam) encWordPair) encWordPair := by
  let et (r : TreeColReq Param CV Block) :=
    extractTreeCollisionOpt (compress r.param) (pairCV r.param) r.q₁ r.q₂
  have _ : ComputableInPolyTime (fun x : CompressInput CV Block =>
      encCompressInput CV Block encCV encBlock x)
      (encCompressInput CV Block encCV encBlock) encBits := id'.of_enc_eq fun _ => rfl
  have _ := (partialDecTreeQuery decCV decBlock).computable
  have _ : ComputableInPolyTime et (encTreeColReq Param CV Block encParam encCV encBlock)
      (encSilentOption (encProd (encCompressInput CV Block encCV encBlock)
        (encCompressInput CV Block encCV encBlock))) :=
    computableInPolyTime_extractTreeCollisionOpt hCompress hPair hCVBound hCVLen
  change ComputableInPolyTime (fun x : (ℕ × Param) × (List Bool × List Bool) =>
    match (partialDecTreeQuery decCV decBlock).decode x.2.1,
      (partialDecTreeQuery decCV decBlock).decode x.2.2 with
    | some q₁, some q₂ =>
      match et ⟨x.1.2, q₁, q₂⟩ with
      | some r => (encCompressInput CV Block encCV encBlock r.1,
          encCompressInput CV Block encCV encBlock r.2)
      | none => ([], [])
    | _, _ => ([], [])) _ _
  option_match_to_elim
  polytime

/-- Polynomial-time certificate for `blake3KeyedRootInputWord`. -/
theorem computableInPolyTime_blake3KeyedRootInputWord {α CV Block : Type}
    {encIn : α ↪ List Bool} (encCV : CV ↪ List Bool) {encBlock : Block ↪ List Bool}
    (decBlock : Decoder encBlock)
    {compressNonRoot : α → CompressInput CV Block → CV} {pairCV : α → CV → CV → Block}
    {keyInner : α → CV} {cvBound : α → ℕ}
    (hCompress : ComputableInPolyTime
      (fun p : α × CompressInput CV Block => compressNonRoot p.1 p.2)
      (encParamCompress encIn encCV encBlock) encCV)
    (hPair : ComputableInPolyTime (fun p : α × CV × CV => pairCV p.1 p.2.1 p.2.2)
      (encParamPairCV encIn encCV) encBlock)
    (hKey : ComputableInPolyTime keyInner encIn encCV)
    (hCVBound : ComputableInPolyTime cvBound encIn encUnary)
    (hCVLen : ∀ a inp, (encCV (compressNonRoot a inp)).length ≤ cvBound a) :
    ComputableInPolyTime (fun p : α × List Bool =>
      blake3KeyedRootInputWord encCV decBlock (compressNonRoot p.1) (pairCV p.1) (keyInner p.1) p.2)
      (encProd encIn encBits) encBits := by
  let tr (r : TreeEvalReq α CV Block) :=
    treeRootOutputOpt (compressNonRoot r.param) (pairCV r.param) r.key r.mode r.chunks
  have _ : ComputableInPolyTime (fun f : BitVec 32 => f ||| flagRoot) encBitVec32 encBitVec32 :=
    of_finite _
  have _ : ComputableInPolyTime (fun x : CompressInput CV Block =>
      encCompressInput CV Block encCV encBlock x)
      (encCompressInput CV Block encCV encBlock) encBits := id'.of_enc_eq fun _ => rfl
  have _ := (partialDecChunks decBlock).computable
  have _ : ComputableInPolyTime tr (encTreeEvalReq α CV Block encIn encCV encBlock)
      (encSilentOption (encOutput CV Block encCV encBlock)) :=
    computableInPolyTime_treeRootOutputOpt hCompress hPair hCVBound hCVLen
  have _ := hKey
  change ComputableInPolyTime (fun p : α × List Bool =>
    match (partialDecChunks decBlock).decode p.2 with
    | some cs =>
      match tr ⟨p.1, keyInner p.1, .keyedHash, cs⟩ with
      | some o => encCompressInput CV Block encCV encBlock (o.toRootInput 0)
      | none => []
    | none => []) _ _
  unfold Output.toRootInput
  option_match_to_elim
  polytime

/-- Polynomial-time certificate for `blake3MultiModeRootInputWord`. -/
theorem computableInPolyTime_blake3MultiModeRootInputWord {α CV Block : Type}
    {encIn : α ↪ List Bool} (encCV : CV ↪ List Bool) {encBlock : Block ↪ List Bool}
    (decBlock : Decoder encBlock)
    {compressNonRoot : α → CompressInput CV Block → CV} {pairCV : α → CV → CV → Block}
    {keyInner : α → CV} {cvBound : α → ℕ}
    (hCompress : ComputableInPolyTime
      (fun p : α × CompressInput CV Block => compressNonRoot p.1 p.2)
      (encParamCompress encIn encCV encBlock) encCV)
    (hPair : ComputableInPolyTime (fun p : α × CV × CV => pairCV p.1 p.2.1 p.2.2)
      (encParamPairCV encIn encCV) encBlock)
    (hKey : ComputableInPolyTime keyInner encIn encCV)
    (hCVBound : ComputableInPolyTime cvBound encIn encUnary)
    (hCVLen : ∀ a inp, (encCV (compressNonRoot a inp)).length ≤ cvBound a) :
    ComputableInPolyTime (fun p : α × List Bool =>
      blake3MultiModeRootInputWord encCV decBlock (compressNonRoot p.1) (pairCV p.1)
        (keyInner p.1) p.2) (encProd encIn encBits) encBits := by
  let tr (r : TreeEvalReq α CV Block) :=
    treeRootOutputOpt (compressNonRoot r.param) (pairCV r.param) r.key r.mode r.chunks
  have _ : ComputableInPolyTime (fun f : BitVec 32 => f ||| flagRoot) encBitVec32 encBitVec32 :=
    of_finite _
  have _ : ComputableInPolyTime (fun x : CompressInput CV Block =>
      encCompressInput CV Block encCV encBlock x)
      (encCompressInput CV Block encCV encBlock) encBits := id'.of_enc_eq fun _ => rfl
  have _ := (partialDecModeQuery decBlock).computable
  have _ : ComputableInPolyTime tr (encTreeEvalReq α CV Block encIn encCV encBlock)
      (encSilentOption (encOutput CV Block encCV encBlock)) :=
    computableInPolyTime_treeRootOutputOpt hCompress hPair hCVBound hCVLen
  have _ := hKey
  change ComputableInPolyTime (fun p : α × List Bool =>
    match (partialDecModeQuery decBlock).decode p.2 with
    | some q =>
      match tr ⟨p.1, keyInner p.1, q.mode, q.chunks⟩ with
      | some o => encCompressInput CV Block encCV encBlock (o.toRootInput 0)
      | none => []
    | none => []) _ _
  unfold Output.toRootInput
  option_match_to_elim
  polytime

/-- Polynomial-time certificate for `extractBlake3KeyedSubtreeWord`. -/
theorem computableInPolyTime_extractBlake3KeyedSubtreeWord {α CV Block : Type}
    [DecidableEq CV] [DecidableEq Block]
    {encIn : α ↪ List Bool} (encCV : CV ↪ List Bool) {encBlock : Block ↪ List Bool}
    (decBlock : Decoder encBlock)
    {compressNonRoot : α → CompressInput CV Block → CV} {pairCV : α → CV → CV → Block}
    {keyInner : α → CV} {cvBound : α → ℕ}
    (hCompress : ComputableInPolyTime
      (fun p : α × CompressInput CV Block => compressNonRoot p.1 p.2)
      (encParamCompress encIn encCV encBlock) encCV)
    (hPair : ComputableInPolyTime (fun p : α × CV × CV => pairCV p.1 p.2.1 p.2.2)
      (encParamPairCV encIn encCV) encBlock)
    (hKey : ComputableInPolyTime keyInner encIn encCV)
    (hCVBound : ComputableInPolyTime cvBound encIn encUnary)
    (hCVLen : ∀ a inp, (encCV (compressNonRoot a inp)).length ≤ cvBound a) :
    ComputableInPolyTime (fun p : α × List Bool × List Bool =>
      extractBlake3KeyedSubtreeWord encCV decBlock (compressNonRoot p.1) (pairCV p.1)
        (keyInner p.1) p.2.1 p.2.2) (encProd encIn encWordPair) encWordPair := by
  let es (r : SubtreeColReq α CV Block) :=
    extractSubtreeCollisionOpt (compressNonRoot r.param) (pairCV r.param) r.key₁ r.key₂ r.mode
      r.isRoot r.chunks₁ r.chunks₂
  have _ : ComputableInPolyTime (fun x : CompressInput CV Block =>
      encCompressInput CV Block encCV encBlock x)
      (encCompressInput CV Block encCV encBlock) encBits := id'.of_enc_eq fun _ => rfl
  have _ := (partialDecChunks decBlock).computable
  have _ : ComputableInPolyTime es (encSubtreeColReq α CV Block encIn encCV encBlock)
      (encSilentOption (encProd (encCompressInput CV Block encCV encBlock)
        (encCompressInput CV Block encCV encBlock))) :=
    computableInPolyTime_extractSubtreeCollisionOpt hCompress hPair hCVBound hCVLen
  have _ := hKey
  change ComputableInPolyTime (fun p : α × List Bool × List Bool =>
    match (partialDecChunks decBlock).decode p.2.1, (partialDecChunks decBlock).decode p.2.2 with
    | some cs₁, some cs₂ =>
      match es ⟨p.1, keyInner p.1, keyInner p.1, .keyedHash, false, cs₁, cs₂⟩ with
      | some q => (encCompressInput CV Block encCV encBlock q.1,
          encCompressInput CV Block encCV encBlock q.2)
      | none => ([], [])
    | _, _ => ([], [])) _ _
  option_match_to_elim
  polytime

/-- Polynomial-time certificate for `extractBlake3MultiModeSubtreeWord`. -/
theorem computableInPolyTime_extractBlake3MultiModeSubtreeWord {α CV Block : Type}
    [DecidableEq CV] [DecidableEq Block]
    {encIn : α ↪ List Bool} (encCV : CV ↪ List Bool) {encBlock : Block ↪ List Bool}
    (decBlock : Decoder encBlock)
    {compressNonRoot : α → CompressInput CV Block → CV} {pairCV : α → CV → CV → Block}
    {keyInner : α → CV} {cvBound : α → ℕ}
    (hCompress : ComputableInPolyTime
      (fun p : α × CompressInput CV Block => compressNonRoot p.1 p.2)
      (encParamCompress encIn encCV encBlock) encCV)
    (hPair : ComputableInPolyTime (fun p : α × CV × CV => pairCV p.1 p.2.1 p.2.2)
      (encParamPairCV encIn encCV) encBlock)
    (hKey : ComputableInPolyTime keyInner encIn encCV)
    (hCVBound : ComputableInPolyTime cvBound encIn encUnary)
    (hCVLen : ∀ a inp, (encCV (compressNonRoot a inp)).length ≤ cvBound a) :
    ComputableInPolyTime (fun p : α × List Bool × List Bool =>
      extractBlake3MultiModeSubtreeWord encCV decBlock (compressNonRoot p.1) (pairCV p.1)
        (keyInner p.1) p.2.1 p.2.2) (encProd encIn encWordPair) encWordPair := by
  let es (r : SubtreeColReq α CV Block) :=
    extractSubtreeCollisionOpt (compressNonRoot r.param) (pairCV r.param) r.key₁ r.key₂ r.mode
      r.isRoot r.chunks₁ r.chunks₂
  have _ : ComputableInPolyTime (fun x : CompressInput CV Block =>
      encCompressInput CV Block encCV encBlock x)
      (encCompressInput CV Block encCV encBlock) encBits := id'.of_enc_eq fun _ => rfl
  have _ := (partialDecModeQuery decBlock).computable
  have _ : ComputableInPolyTime es (encSubtreeColReq α CV Block encIn encCV encBlock)
      (encSilentOption (encProd (encCompressInput CV Block encCV encBlock)
        (encCompressInput CV Block encCV encBlock))) :=
    computableInPolyTime_extractSubtreeCollisionOpt hCompress hPair hCVBound hCVLen
  have _ := hKey
  change ComputableInPolyTime (fun p : α × List Bool × List Bool =>
    match (partialDecModeQuery decBlock).decode p.2.1,
      (partialDecModeQuery decBlock).decode p.2.2 with
    | some q₁, some q₂ =>
      match es ⟨p.1, keyInner p.1, keyInner p.1, q₁.mode, false, q₁.chunks, q₂.chunks⟩ with
      | some q => (encCompressInput CV Block encCV encBlock q.1,
          encCompressInput CV Block encCV encBlock q.2)
      | none => ([], [])
    | _, _ => ([], [])) _ _
  option_match_to_elim
  polytime

end WordPolyTime

end Cslib.Crypto.Protocols.Hash.Blake3
