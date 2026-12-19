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
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-Time Collision Extraction and Word-Level Certificates for BLAKE3

Uniform `ComputableInPolyTime` certificates for deterministic BLAKE3 tree collision extraction
(`extractChunkCollision`, `extractSubtreeCollisionOpt`, `extractTreeCollisionOpt`) and the
canonical word-level validity, root-input, and collision-extraction maps consumed by
`Blake3Security`.

## References

* [J. O'Connor, J.-P. Aumasson, S. Neves, Z. Wilcox-O'Hearn, *The BLAKE3 Hashing
  Framework*][C2SPBLAKE3], Sections 1.3, 2.4, 3.1, 4.1–4.4, and 5.1.
-/

public section

namespace Cslib.Crypto.Protocols.Hash.Blake3

open Cslib Cslib.Crypto.Protocols.Hash Cslib.Crypto.Protocols.Hash.Blake3Tree Turing.MultiTapeTM

section ExtractFold

variable {CV Block : Type} [DecidableEq CV] [DecidableEq Block]

private def extractStep (c : CompressInput CV Block → CV) (p : CV → CV → Block)
    (key₁ key₂ : CV) (mode : Mode)
    (st : ℕ × Bool × List (Chunk Block) × List (Chunk Block) ×
      Option (CompressInput CV Block × CompressInput CV Block)) (_ : Unit) :
    ℕ × Bool × List (Chunk Block) × List (Chunk Block) ×
      Option (CompressInput CV Block × CompressInput CV Block) :=
  match st.2.2.2.2 with
  | some res => (0, false, [], [], some res)
  | none =>
    let (base, isRoot, cs₁, cs₂) := (st.1, st.2.1, st.2.2.1, st.2.2.2.1)
    match cs₁, cs₂ with
    | [c₁], [c₂] =>
      (0, false, [], [], some (extractChunkCollision c key₁ key₂ base mode isRoot c₁ c₂))
    | _ :: _, _ :: _ =>
      match subtreeOutputOpt c p key₁ mode base cs₁, subtreeOutputOpt c p key₂ mode base cs₂ with
      | some o₁, some o₂ =>
        let in₁ := if isRoot then o₁.toRootInput 0 else o₁.toInput
        let in₂ := if isRoot then o₂.toRootInput 0 else o₂.toInput
        if cs₁.length = 1 ∨ cs₂.length = 1 ∨ in₁ ≠ in₂ then (0, false, [], [], some (in₁, in₂))
        else
          let k₁ := largestPowerOfTwoLt cs₁.length
          let k₂ := largestPowerOfTwoLt cs₂.length
          let (l₁, l₂) := (cs₁.take k₁, cs₂.take k₂)
          if l₁ ≠ l₂ then (base, false, l₁, l₂, none)
          else (base + k₁, false, cs₁.drop k₁, cs₂.drop k₂, none)
      | _, _ => (0, false, [], [], none)
    | _, _ => (0, false, [], [], none)

private theorem extractStep_eq_of_some (c : CompressInput CV Block → CV) (p : CV → CV → Block)
    (k₁ k₂ : CV) (m : Mode)
    (st : ℕ × Bool × List (Chunk Block) × List (Chunk Block) ×
      Option (CompressInput CV Block × CompressInput CV Block))
    (res : CompressInput CV Block × CompressInput CV Block)
    (h : (extractStep c p k₁ k₂ m st ()).2.2.2.2 = some res) :
    extractStep c p k₁ k₂ m st () = (0, false, [], [], some res) := by
  rcases st with ⟨base, isRoot, cs₁, cs₂, opt⟩
  dsimp only [extractStep] at h ⊢
  cases opt with
  | some r =>
    cases h
    rfl
  | none =>
    cases cs₁ with
    | nil => simp at h
    | cons a₁ r₁ =>
      cases cs₂ with
      | nil => simp at h
      | cons a₂ r₂ =>
        cases r₁ <;> cases r₂
        · cases h
          rfl
        all_goals
          dsimp only at h ⊢
          cases ho₁ : subtreeOutputOpt c p k₁ m base _ with
          | none => simp only [ho₁, reduceCtorEq] at h
          | some o₁ =>
            cases ho₂ : subtreeOutputOpt c p k₂ m base _ with
            | none => simp only [ho₁, ho₂, reduceCtorEq] at h
            | some o₂ =>
              simp only [ho₁, ho₂] at h ⊢
              split_ifs at h ⊢
              all_goals dsimp only at h
              all_goals cases h
              all_goals rfl

private theorem extractStep_done (c : CompressInput CV Block → CV) (p : CV → CV → Block)
    (k₁ k₂ : CV) (m : Mode) (res : CompressInput CV Block × CompressInput CV Block) :
    ∀ j,
      ((List.replicate j ()).foldl (extractStep c p k₁ k₂ m) (0, false, [], [], some res)).2.2.2.2
        = some res
  | 0 => rfl
  | j + 1 => by
    simp only [List.replicate_succ, List.foldl_cons, extractStep]
    exact extractStep_done c p k₁ k₂ m res j

private theorem extractSubtreeCollisionFuel_eq_foldl (c : CompressInput CV Block → CV)
    (p : CV → CV → Block) (k₁ k₂ : CV) (m : Mode) :
    ∀ fuel base isRoot (cs₁ : List (Chunk Block)) (h₁ : cs₁ ≠ [])
      (cs₂ : List (Chunk Block)) (h₂ : cs₂ ≠ []) (hle : cs₁.length + cs₂.length ≤ fuel),
      ((List.replicate fuel ()).foldl (extractStep c p k₁ k₂ m)
        (base, isRoot, cs₁, cs₂, none)).2.2.2.2 =
      some (extractSubtreeCollisionFuel c p k₁ k₂ m fuel base isRoot cs₁ h₁ cs₂ h₂ hle)
  | 0, _, _, cs₁, h₁, _, _, hle => absurd (List.length_pos_of_ne_nil h₁) (by omega)
  | fuel + 1, base, isRoot, cs₁, h₁, cs₂, h₂, hle => by
    match cs₁, h₁, cs₂, h₂ with
    | [], h, _, _ | _, _, [], h => exact absurd rfl h
    | [c₁], _, [c₂], _ =>
      simpa only [List.replicate_succ, List.foldl_cons, extractStep, extractSubtreeCollisionFuel]
        using extractStep_done c p k₁ k₂ m _ fuel
    | [c₁], _, c₂₁ :: c₂₂ :: r₂, _ =>
      cases isRoot <;>
        simpa only [List.replicate_succ, List.foldl_cons, extractStep, subtreeOutputOpt, ne_eq,
          reduceCtorEq, not_false_eq_true, ↓reduceDIte, List.length_singleton, true_or, ↓reduceIte,
          Bool.false_eq_true, extractSubtreeCollisionFuel, subtreeOutput_singleton]
          using extractStep_done c p k₁ k₂ m _ fuel
    | c₁₁ :: c₁₂ :: r₁, _, [c₂], _ =>
      cases isRoot <;>
        simpa only [List.replicate_succ, List.foldl_cons, extractStep, subtreeOutputOpt, ne_eq,
          reduceCtorEq, not_false_eq_true, ↓reduceDIte, List.length_singleton, or_true, true_or,
          ↓reduceIte, Bool.false_eq_true, extractSubtreeCollisionFuel, subtreeOutput_singleton]
          using extractStep_done c p k₁ k₂ m _ fuel
    | c₁₁ :: c₁₂ :: r₁, _, c₂₁ :: c₂₂ :: r₂, _ =>
      have hne1 : (c₁₁ :: c₁₂ :: r₁).length ≠ 1 := by simp
      have hne2 : (c₂₁ :: c₂₂ :: r₂).length ≠ 1 := by simp
      simp only [List.replicate_succ, List.foldl_cons, extractStep, subtreeOutputOpt, ne_eq,
        reduceCtorEq, not_false_eq_true, ↓reduceDIte, hne1, hne2, false_or,
        extractSubtreeCollisionFuel]
      by_cases hin : (if isRoot then
            (subtreeOutput c p k₁ m base (c₁₁ :: c₁₂ :: r₁) (List.cons_ne_nil _ _)).toRootInput 0
          else (subtreeOutput c p k₁ m base (c₁₁ :: c₁₂ :: r₁) (List.cons_ne_nil _ _)).toInput) ≠
          (if isRoot then
            (subtreeOutput c p k₂ m base (c₂₁ :: c₂₂ :: r₂) (List.cons_ne_nil _ _)).toRootInput 0
          else (subtreeOutput c p k₂ m base (c₂₁ :: c₂₂ :: r₂) (List.cons_ne_nil _ _)).toInput)
      · simp only [hin]
        exact extractStep_done c p k₁ k₂ m _ fuel
      · simp only [hin, ↓reduceIte]
        by_cases hl : (c₁₁ :: c₁₂ :: r₁).take (largestPowerOfTwoLt (c₁₁ :: c₁₂ :: r₁).length) ≠
            (c₂₁ :: c₂₂ :: r₂).take (largestPowerOfTwoLt (c₂₁ :: c₂₂ :: r₂).length)
        · simp only [hl]
          exact extractSubtreeCollisionFuel_eq_foldl c p k₁ k₂ m fuel base false _ _ _ _ _
        · simp only [hl, ↓reduceIte]
          exact extractSubtreeCollisionFuel_eq_foldl c p k₁ k₂ m fuel _ false _ _ _ _ _

private theorem extractStep_inv_none {encBlock : Block ↪ List Bool}
    (c : CompressInput CV Block → CV) (p : CV → CV → Block) (k₁ k₂ : CV) (m : Mode)
    (cs₁₀ cs₂₀ : List (Chunk Block))
    (st : ℕ × Bool × List (Chunk Block) × List (Chunk Block) ×
      Option (CompressInput CV Block × CompressInput CV Block))
    (hnone : st.2.2.2.2 = none) (hb : st.1 + st.2.2.1.length ≤ cs₁₀.length)
    (h1 : (encChunks encBlock st.2.2.1).length ≤ (encChunks encBlock cs₁₀).length)
    (h2 : (encChunks encBlock st.2.2.2.1).length ≤ (encChunks encBlock cs₂₀).length)
    (hnext : (extractStep c p k₁ k₂ m st ()).2.2.2.2 = none) :
    let st' := extractStep c p k₁ k₂ m st ()
    st'.1 + st'.2.2.1.length ≤ cs₁₀.length ∧
      (encChunks encBlock st'.2.2.1).length ≤ (encChunks encBlock cs₁₀).length ∧
      (encChunks encBlock st'.2.2.2.1).length ≤ (encChunks encBlock cs₂₀).length := by
  have hsub (l : List (Chunk Block)) (k : ℕ) :
      (encChunks encBlock (l.take k)).length ≤ (encChunks encBlock l).length ∧
      (encChunks encBlock (l.drop k)).length ≤ (encChunks encBlock l).length := by
    have hlen : (encChunks encBlock l).length =
        (encChunks encBlock (l.take k)).length + (encChunks encBlock (l.drop k)).length := by
      conv_lhs => rw [← List.take_append_drop k l]
      simp only [encChunks, encList_append, List.length_append]
    omega
  dsimp only [extractStep] at hnext ⊢
  rw [hnone] at hnext ⊢
  cases hcs₁ : st.2.2.1 with
  | nil => simp
  | cons a₁ r₁ =>
    cases hcs₂ : st.2.2.2.1 with
    | nil => simp
    | cons a₂ r₂ =>
      cases r₁ with
      | nil =>
        cases r₂ with
        | nil => simp [hcs₁, hcs₂] at hnext
        | cons _ _ =>
          cases ho₁ : subtreeOutputOpt c p k₁ m st.1 [a₁] <;>
            cases ho₂ : subtreeOutputOpt c p k₂ m st.1 _ <;>
            simp [hcs₁, hcs₂, ho₁, ho₂] at hnext ⊢
      | cons b₁ r₁' =>
        cases r₂ with
        | nil =>
          cases ho₁ : subtreeOutputOpt c p k₁ m st.1 _ <;>
            cases ho₂ : subtreeOutputOpt c p k₂ m st.1 [a₂] <;>
            simp [hcs₁, hcs₂, ho₁, ho₂] at hnext ⊢
        | cons b₂ r₂' =>
          cases ho₁ : subtreeOutputOpt c p k₁ m st.1 _ with
          | none => simp
          | some o₁ =>
            cases ho₂ : subtreeOutputOpt c p k₂ m st.1 _ with
            | none => simp
            | some o₂ =>
              simp only [hcs₁, hcs₂, ho₁, ho₂] at hnext ⊢
              by_cases hcond : (a₁ :: b₁ :: r₁').length = 1 ∨ (a₂ :: b₂ :: r₂').length = 1 ∨
                  (if st.2.1 then o₁.toRootInput 0 else o₁.toInput) ≠
                  (if st.2.1 then o₂.toRootInput 0 else o₂.toInput)
              · simp only [hcond, ↓reduceIte] at hnext
                simp at hnext
              · simp only [hcond, ↓reduceIte] at hnext ⊢
                rw [hcs₁] at hb
                split_ifs with hl
                · have htk := hsub (a₁ :: b₁ :: r₁') (largestPowerOfTwoLt (a₁ :: b₁ :: r₁').length)
                  have htk2 := hsub (a₂ :: b₂ :: r₂') (largestPowerOfTwoLt (a₂ :: b₂ :: r₂').length)
                  exact ⟨by simp only [List.length_take]; omega, htk.1.trans (hcs₁ ▸ h1),
                    htk2.1.trans (hcs₂ ▸ h2)⟩
                · have hdp := hsub (a₁ :: b₁ :: r₁') (largestPowerOfTwoLt (a₁ :: b₁ :: r₁').length)
                  have hdp2 := hsub (a₂ :: b₂ :: r₂') (largestPowerOfTwoLt (a₂ :: b₂ :: r₂').length)
                  have hlt := largestPowerOfTwoLt_lt (n := (a₁ :: b₁ :: r₁').length) (by simp)
                  exact ⟨by simp only [List.length_drop]; omega, hdp.2.trans (hcs₁ ▸ h1),
                    hdp2.2.trans (hcs₂ ▸ h2)⟩

end ExtractFold

private theorem computableInPolyTime_toRootOrInput {CV Block : Type}
    {encCV : CV ↪ List Bool} {encBlock : Block ↪ List Bool} :
    ComputableInPolyTime (fun q : Bool × Output CV Block =>
        if q.1 then q.2.toRootInput 0 else q.2.toInput)
      (encProd encBool (encOutput CV Block encCV encBlock))
      (encCompressInput CV Block encCV encBlock) := by
  have _ : ComputableInPolyTime (fun f : BitVec 32 => f ||| flagRoot) encBitVec32 encBitVec32 :=
    ComputableInPolyTime.of_finite _
  unfold Output.toRootInput Output.toInput
  polytime

private theorem computableInPolyTime_encCompressInputPair {CV Block : Type}
    {encCV : CV ↪ List Bool} {encBlock : Block ↪ List Bool} :
    let encCI := encCompressInput CV Block encCV encBlock
    ComputableInPolyTime (fun r : CompressInput CV Block × CompressInput CV Block =>
        (encCI r.1, encCI r.2)) (encProd encCI encCI) encWordPair := by
  intro encCI
  have hEncCI : ComputableInPolyTime (fun x : CompressInput CV Block => encCI x) encCI encBits :=
    ComputableInPolyTime.id'.of_enc_eq fun _ => rfl
  exact (hEncCI.comp (.fst encCI encCI)).prod (hEncCI.comp (.snd encCI encCI))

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
      (fun q : Param × CV × CV × ℕ × Mode × Bool × Chunk Block × Chunk Block =>
        extractChunkCollision (compress q.1) q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1
          q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2)
      (encProd encParam (encProd encCV (encProd encCV (encProd encUnary
        (encProd encMode (encProd encBool
          (encProd (encChunk Block encBlock) (encChunk Block encBlock))))))))
      (encProd (encCompressInput CV Block encCV encBlock)
        (encCompressInput CV Block encCV encBlock)) := by
  let encCI := encCompressInput CV Block encCV encBlock
  let encCIP := encProd encCI encCI
  let Q := Param × CV × CV × ℕ × Mode × Bool × Chunk Block × Chunk Block
  let encQ := encProd encParam (encProd encCV (encProd encCV (encProd encUnary
    (encProd encMode (encProd encBool
      (encProd (encChunk Block encBlock) (encChunk Block encBlock)))))))
  have hco := computableInPolyTime_chunkOutput hCompress hCVBound hCVLen
  have htr := computableInPolyTime_chunkTrace hCompress hCVBound hCVLen
  have hto := computableInPolyTime_toRootOrInput (encCV := encCV) (encBlock := encBlock)
  have qp : ComputableInPolyTime (fun q : Q => q.1) encQ encParam := fst _ _
  have qk1 : ComputableInPolyTime (fun q : Q => q.2.1) encQ encCV := (fst _ _).comp (snd _ _)
  have qk2 : ComputableInPolyTime (fun q : Q => q.2.2.1) encQ encCV :=
    (fst _ _).comp ((snd _ _).comp (snd _ _))
  have qrest : ComputableInPolyTime (fun q : Q => q.2.2.2) encQ
      (encProd encUnary (encProd encMode (encProd encBool
        (encProd (encChunk Block encBlock) (encChunk Block encBlock))))) :=
    (snd _ _).comp ((snd _ _).comp (snd _ _))
  have qidx : ComputableInPolyTime (fun q : Q => q.2.2.2.1) encQ encUnary := (fst _ _).comp qrest
  have qm : ComputableInPolyTime (fun q : Q => q.2.2.2.2.1) encQ encMode :=
    (fst _ _).comp ((snd _ _).comp qrest)
  have qr : ComputableInPolyTime (fun q : Q => q.2.2.2.2.2.1) encQ encBool :=
    (fst _ _).comp ((snd _ _).comp ((snd _ _).comp qrest))
  have qcs : ComputableInPolyTime (fun q : Q => q.2.2.2.2.2.2) encQ
      (encProd (encChunk Block encBlock) (encChunk Block encBlock)) :=
    (snd _ _).comp ((snd _ _).comp ((snd _ _).comp qrest))
  have qc1 : ComputableInPolyTime (fun q : Q => q.2.2.2.2.2.2.1) encQ (encChunk Block encBlock) :=
    (fst _ _).comp qcs
  have qc2 : ComputableInPolyTime (fun q : Q => q.2.2.2.2.2.2.2) encQ (encChunk Block encBlock) :=
    (snd _ _).comp qcs
  have hzip : ComputableInPolyTime (fun q : Q =>
      (chunkTrace (compress q.1) q.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1).zip
        (chunkTrace (compress q.1) q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.2))
      encQ (encList encCIP) :=
    (zip encCI encCI).comp
      ((htr.comp (qp.prod (qk1.prod (qidx.prod (qm.prod (qr.prod qc1)))))).prod
        (htr.comp (qp.prod (qk2.prod (qidx.prod (qm.prod (qr.prod qc2)))))))
  have hfind : ComputableInPolyTime (fun q : Q =>
      ((chunkTrace (compress q.1) q.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1).zip
        (chunkTrace (compress q.1) q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1
          q.2.2.2.2.2.2.2)).find? (fun p => decide (p.1 ≠ p.2)))
      encQ (encSilentOption encCIP) :=
    findWith (encA := encCIP) (encP := encUnit)
      (decide_ne ((fst encCI encCI).comp (snd encUnit encCIP))
        ((snd encCI encCI).comp (snd encUnit encCIP)))
      (const ()) hzip
  have hfb : ComputableInPolyTime (fun q : Q =>
      let o₁ := chunkOutput (compress q.1) q.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.2.1
      let o₂ := chunkOutput (compress q.1) q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.2.2
      (if q.2.2.2.2.2.1 then o₁.toRootInput 0 else o₁.toInput,
       if q.2.2.2.2.2.1 then o₂.toRootInput 0 else o₂.toInput)) encQ encCIP :=
    (hto.comp (qr.prod (hco.comp (qp.prod (qk1.prod (qidx.prod (qm.prod qc1))))))).prod
      (hto.comp (qr.prod (hco.comp (qp.prod (qk2.prod (qidx.prod (qm.prod qc2)))))))
  exact (hfind.optionElimWithInput (body := fun _ x => x) hfb (snd encQ encCIP)).of_enc_eq
    fun ⟨d, k₁, k₂, idx, m, r, c₁, c₂⟩ => by
      dsimp only [extractChunkCollision]
      cases ((chunkTrace (compress d) k₁ idx m r c₁).zip
        (chunkTrace (compress d) k₂ idx m r c₂)).find? (fun p => decide (p.1 ≠ p.2)) with
      | some p => rfl
      | none => cases r <;> rfl

include hPair

private def extractStepBoth (c : CompressInput CV Block → CV) (p : CV → CV → Block)
    (q : ((Param × CV × CV × Mode) ×
      (ℕ × Bool × List (Chunk Block) × List (Chunk Block) ×
        Option (CompressInput CV Block × CompressInput CV Block))) × Unit) :
    ℕ × Bool × List (Chunk Block) × List (Chunk Block) ×
      Option (CompressInput CV Block × CompressInput CV Block) :=
  (subtreeOutputOpt c p q.1.1.2.1 q.1.1.2.2.2 q.1.2.1 q.1.2.2.2.1).elim
    (0, false, [], [], none) fun o₁ =>
    (subtreeOutputOpt c p q.1.1.2.2.1 q.1.1.2.2.2 q.1.2.1 q.1.2.2.2.2.1).elim
      (0, false, [], [], none) fun o₂ =>
      let in₁ := if q.1.2.2.1 then o₁.toRootInput 0 else o₁.toInput
      let in₂ := if q.1.2.2.1 then o₂.toRootInput 0 else o₂.toInput
      if q.1.2.2.2.1.length = 1 ∨ q.1.2.2.2.2.1.length = 1 ∨ in₁ ≠ in₂ then
        (0, false, [], [], some (in₁, in₂))
      else
        let k₁ := largestPowerOfTwoLt q.1.2.2.2.1.length
        let k₂ := largestPowerOfTwoLt q.1.2.2.2.2.1.length
        let l₁ := q.1.2.2.2.1.take k₁
        let l₂ := q.1.2.2.2.2.1.take k₂
        if l₁ ≠ l₂ then (q.1.2.1, false, l₁, l₂, none)
        else (q.1.2.1 + k₁, false, q.1.2.2.2.1.drop k₁, q.1.2.2.2.2.1.drop k₂, none)

omit hCompress hPair hCVBound hCVLen in
private theorem extractStepBoth_body_poly :
    let encCI := encCompressInput CV Block encCV encBlock
    let encCIP := encProd encCI encCI
    let encOut := encOutput CV Block encCV encBlock
    let encSt := encProd encUnary (encProd encBool
      (encProd (encChunks encBlock) (encProd (encChunks encBlock) (encSilentOption encCIP))))
    let encQ := encProd (encProd (encProd encParam (encProd encCV (encProd encCV encMode))) encSt)
      encUnit
    let Q := ((Param × CV × CV × Mode) ×
      (ℕ × Bool × List (Chunk Block) × List (Chunk Block) ×
        Option (CompressInput CV Block × CompressInput CV Block))) × Unit
    ComputableInPolyTime (fun r : (Q × Output CV Block) × Output CV Block =>
      let in₁ := if r.1.1.1.2.2.1 then r.1.2.toRootInput 0 else r.1.2.toInput
      let in₂ := if r.1.1.1.2.2.1 then r.2.toRootInput 0 else r.2.toInput
      if r.1.1.1.2.2.2.1.length = 1 ∨ r.1.1.1.2.2.2.2.1.length = 1 ∨ in₁ ≠ in₂ then
        (0, false, [], [], some (in₁, in₂))
      else
        let k₁ := largestPowerOfTwoLt r.1.1.1.2.2.2.1.length
        let k₂ := largestPowerOfTwoLt r.1.1.1.2.2.2.2.1.length
        let l₁ := r.1.1.1.2.2.2.1.take k₁
        let l₂ := r.1.1.1.2.2.2.2.1.take k₂
        if l₁ ≠ l₂ then (r.1.1.1.2.1, false, l₁, l₂, none)
        else (r.1.1.1.2.1 + k₁, false, r.1.1.1.2.2.2.1.drop k₁, r.1.1.1.2.2.2.2.1.drop k₂, none))
      (encProd (encProd encQ encOut) encOut) encSt := by
  intro encCI encCIP encOut encSt encQ Q
  let encPar := encProd encParam (encProd encCV (encProd encCV encMode))
  let encR := encProd (encProd encQ encOut) encOut
  have hto := computableInPolyTime_toRootOrInput (encCV := encCV) (encBlock := encBlock)
  have hlp := computableInPolyTime_largestPowerOfTwoLt
  have rq : ComputableInPolyTime (fun r : (Q × Output CV Block) × Output CV Block => r.1.1)
      encR encQ := (fst _ _).comp (fst _ _)
  have rSt : ComputableInPolyTime (fun r : (Q × Output CV Block) × Output CV Block => r.1.1.1.2)
      encR encSt := ((snd encPar encSt).comp (fst (encProd encPar encSt) encUnit)).comp rq
  have rb := (fst _ _).comp rSt
  have rr := (fst _ _).comp ((snd _ _).comp rSt)
  have rcs1 := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp rSt))
  have rcs2 := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp rSt)))
  have rin1 := hto.comp (rr.prod ((snd _ _).comp (fst _ _)))
  have rin2 := hto.comp (rr.prod (snd _ _))
  have rlen1 := (length_list (encChunk Block encBlock)).comp rcs1
  have rlen2 := (length_list (encChunk Block encBlock)).comp rcs2
  have rk1 := hlp.comp rlen1; have rk2 := hlp.comp rlen2
  have rl1 := listTakeWithInput rcs1 rk1; have rl2 := listTakeWithInput rcs2 rk2
  have hrec : ComputableInPolyTime (fun r : (Q × Output CV Block) × Output CV Block =>
      let k₁ := largestPowerOfTwoLt r.1.1.1.2.2.2.1.length
      let k₂ := largestPowerOfTwoLt r.1.1.1.2.2.2.2.1.length
      let l₁ := r.1.1.1.2.2.2.1.take k₁; let l₂ := r.1.1.1.2.2.2.2.1.take k₂
      if l₁ ≠ l₂ then (r.1.1.1.2.1, false, l₁, l₂, (none : Option _))
      else (r.1.1.1.2.1 + k₁, false, r.1.1.1.2.2.2.1.drop k₁, r.1.1.1.2.2.2.2.1.drop k₂,
        (none : Option _))) encR encSt :=
    ite_decide (decide_ne rl1 rl2)
      (rb.prod ((const false).prod (rl1.prod (rl2.prod (const (none : Option _))))))
      ((unary_add' rb rk1).prod ((const false).prod
        ((listDropWithInput rcs1 rk1).prod
          ((listDropWithInput rcs2 rk2).prod (const (none : Option _))))))
  exact ite_decide
    (decide_or (decide_eq' rlen1 (const 1))
      (decide_or (decide_eq' rlen2 (const 1)) (decide_ne rin1 rin2)))
    ((const 0).prod ((const false).prod ((const []).prod ((const []).prod
      ((optionSome encCIP).comp (rin1.prod rin2)))))) hrec

private theorem computableInPolyTime_extractStep_both :
    let encCI := encCompressInput CV Block encCV encBlock
    let encCIP := encProd encCI encCI
    let encSt := encProd encUnary (encProd encBool
      (encProd (encChunks encBlock) (encProd (encChunks encBlock) (encSilentOption encCIP))))
    let encQ := encProd (encProd (encProd encParam (encProd encCV (encProd encCV encMode))) encSt)
      encUnit
    ComputableInPolyTime
      (fun q : ((Param × CV × CV × Mode) ×
        (ℕ × Bool × List (Chunk Block) × List (Chunk Block) ×
          Option (CompressInput CV Block × CompressInput CV Block))) × Unit =>
        extractStepBoth (compress q.1.1.1) (pairCV q.1.1.1) q) encQ encSt := by
  intro encCI encCIP encSt encQ
  let Q := ((Param × CV × CV × Mode) ×
    (ℕ × Bool × List (Chunk Block) × List (Chunk Block) ×
      Option (CompressInput CV Block × CompressInput CV Block))) × Unit
  let encOut := encOutput CV Block encCV encBlock
  let encPar := encProd encParam (encProd encCV (encProd encCV encMode))
  have hsub := computableInPolyTime_subtreeOutputOpt hCompress hPair hCVBound hCVLen
  have qPar : ComputableInPolyTime (fun q : Q => q.1.1) encQ encPar :=
    (fst encPar encSt).comp (fst (encProd encPar encSt) encUnit)
  have qSt : ComputableInPolyTime (fun q : Q => q.1.2) encQ encSt :=
    (snd encPar encSt).comp (fst (encProd encPar encSt) encUnit)
  have qp := (fst _ _).comp qPar
  have qk1 := (fst _ _).comp ((snd _ _).comp qPar)
  have qk2 := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp qPar))
  have qm := (snd _ _).comp ((snd _ _).comp ((snd _ _).comp qPar))
  have qb := (fst _ _).comp qSt
  have qcs1 := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp qSt))
  have qcs2 := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp qSt)))
  have h1 : ComputableInPolyTime (fun q : Q =>
      subtreeOutputOpt (compress q.1.1.1) (pairCV q.1.1.1) q.1.1.2.1 q.1.1.2.2.2 q.1.2.1
        q.1.2.2.2.1) encQ (encSilentOption encOut) :=
    hsub.comp (qp.prod (qk1.prod (qm.prod (qb.prod qcs1))))
  have h2 : ComputableInPolyTime (fun p : Q × Output CV Block =>
      subtreeOutputOpt (compress p.1.1.1.1) (pairCV p.1.1.1.1) p.1.1.1.2.2.1 p.1.1.1.2.2.2
        p.1.1.2.1 p.1.1.2.2.2.2.1) (encProd encQ encOut) (encSilentOption encOut) :=
    (hsub.comp (qp.prod (qk2.prod (qm.prod (qb.prod qcs2))))).comp (fst _ _)
  have hbody := extractStepBoth_body_poly (encParam := encParam) (encCV := encCV)
    (encBlock := encBlock)
  exact (h1.optionElimWithInput (const (0, false, [], [], none))
    (h2.optionElimWithInput (const (0, false, [], [], none)) hbody)).of_enc_eq fun _ => rfl

omit hPair in
private theorem extractStep_leaf_poly :
    let encCI := encCompressInput CV Block encCV encBlock
    let encCIP := encProd encCI encCI
    let encSt := encProd encUnary (encProd encBool
      (encProd (encChunks encBlock) (encProd (encChunks encBlock) (encSilentOption encCIP))))
    let encQ := encProd (encProd (encProd encParam (encProd encCV (encProd encCV encMode))) encSt)
      encUnit
    let Q := ((Param × CV × CV × Mode) ×
      (ℕ × Bool × List (Chunk Block) × List (Chunk Block) ×
        Option (CompressInput CV Block × CompressInput CV Block))) × Unit
    ComputableInPolyTime (fun r : (Q × Chunk Block) × Chunk Block =>
      (0, false, [], [], some (extractChunkCollision (compress r.1.1.1.1.1) r.1.1.1.1.2.1
        r.1.1.1.1.2.2.1 r.1.1.1.2.1 r.1.1.1.1.2.2.2 r.1.1.1.2.2.1 r.1.2 r.2)))
      (encProd (encProd encQ (encChunk Block encBlock)) (encChunk Block encBlock)) encSt := by
  intro encCI encCIP encSt encQ Q
  let encPar := encProd encParam (encProd encCV (encProd encCV encMode))
  let encR := encProd (encProd encQ (encChunk Block encBlock)) (encChunk Block encBlock)
  have hcc := computableInPolyTime_extractChunkCollision hCompress hCVBound hCVLen
  have rq : ComputableInPolyTime (fun r : (Q × Chunk Block) × Chunk Block => r.1.1) encR encQ :=
    (fst _ _).comp (fst _ _)
  have rPar := ((fst encPar encSt).comp (fst (encProd encPar encSt) encUnit)).comp rq
  have rSt := ((snd encPar encSt).comp (fst (encProd encPar encSt) encUnit)).comp rq
  have rp := (fst _ _).comp rPar
  have rk1 := (fst _ _).comp ((snd _ _).comp rPar)
  have rk2 := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp rPar))
  have rm := (snd _ _).comp ((snd _ _).comp ((snd _ _).comp rPar))
  have rbase := (fst _ _).comp rSt
  have rroot := (fst _ _).comp ((snd _ _).comp rSt)
  have rc1 : ComputableInPolyTime (fun r : (Q × Chunk Block) × Chunk Block => r.1.2)
      encR (encChunk Block encBlock) :=
    (snd encQ (encChunk Block encBlock)).comp
      (fst (encProd encQ (encChunk Block encBlock)) (encChunk Block encBlock))
  have rc2 : ComputableInPolyTime (fun r : (Q × Chunk Block) × Chunk Block => r.2)
      encR (encChunk Block encBlock) :=
    snd (encProd encQ (encChunk Block encBlock)) (encChunk Block encBlock)
  exact (const 0).prod ((const false).prod ((const []).prod ((const []).prod
    ((optionSome encCIP).comp (hcc.comp
      (rp.prod (rk1.prod (rk2.prod (rbase.prod (rm.prod (rroot.prod (rc1.prod rc2))))))))))))

private theorem extractStep_none_poly :
    let encCI := encCompressInput CV Block encCV encBlock
    let encCIP := encProd encCI encCI
    let encSt := encProd encUnary (encProd encBool
      (encProd (encChunks encBlock) (encProd (encChunks encBlock) (encSilentOption encCIP))))
    let encQ := encProd (encProd (encProd encParam (encProd encCV (encProd encCV encMode))) encSt)
      encUnit
    ComputableInPolyTime
      (fun q : ((Param × CV × CV × Mode) ×
        (ℕ × Bool × List (Chunk Block) × List (Chunk Block) ×
          Option (CompressInput CV Block × CompressInput CV Block))) × Unit =>
        q.1.2.2.2.1.head?.elim (0, false, [], [], none) fun c₁ =>
          q.1.2.2.2.2.1.head?.elim (0, false, [], [], none) fun c₂ =>
            if q.1.2.2.2.1.length = 1 ∧ q.1.2.2.2.2.1.length = 1 then
              (0, false, [], [], some (extractChunkCollision (compress q.1.1.1) q.1.1.2.1
                q.1.1.2.2.1 q.1.2.1 q.1.1.2.2.2 q.1.2.2.1 c₁ c₂))
            else extractStepBoth (compress q.1.1.1) (pairCV q.1.1.1) q) encQ encSt := by
  intro encCI encCIP encSt encQ
  let Q := ((Param × CV × CV × Mode) ×
    (ℕ × Bool × List (Chunk Block) × List (Chunk Block) ×
      Option (CompressInput CV Block × CompressInput CV Block))) × Unit
  let encPar := encProd encParam (encProd encCV (encProd encCV encMode))
  let encR := encProd (encProd encQ (encChunk Block encBlock)) (encChunk Block encBlock)
  have hboth := computableInPolyTime_extractStep_both hCompress hPair hCVBound hCVLen
  have hleaf := extractStep_leaf_poly hCompress hCVBound hCVLen
  have qSt : ComputableInPolyTime (fun q : Q => q.1.2) encQ encSt :=
    (snd encPar encSt).comp (fst (encProd encPar encSt) encUnit)
  have qcs1 : ComputableInPolyTime (fun q : Q => q.1.2.2.2.1) encQ (encChunks encBlock) :=
    (fst _ _).comp ((snd _ _).comp ((snd _ _).comp qSt))
  have qcs2 : ComputableInPolyTime (fun q : Q => q.1.2.2.2.2.1) encQ (encChunks encBlock) :=
    (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp qSt)))
  have hhd1 : ComputableInPolyTime (fun q : Q => q.1.2.2.2.1.head?) encQ
      (encSilentOption (encChunk Block encBlock)) := (head? (encChunk Block encBlock)).comp qcs1
  have hhd2 : ComputableInPolyTime (fun p : Q × Chunk Block => p.1.1.2.2.2.2.1.head?)
      (encProd encQ (encChunk Block encBlock)) (encSilentOption (encChunk Block encBlock)) :=
    ((head? (encChunk Block encBlock)).comp qcs2).comp (fst encQ (encChunk Block encBlock))
  have rq : ComputableInPolyTime (fun r : (Q × Chunk Block) × Chunk Block => r.1.1) encR encQ :=
    (fst _ _).comp (fst _ _)
  have hpair : ComputableInPolyTime (fun r : (Q × Chunk Block) × Chunk Block =>
      if r.1.1.1.2.2.2.1.length = 1 ∧ r.1.1.1.2.2.2.2.1.length = 1 then
        (0, false, [], [], some (extractChunkCollision (compress r.1.1.1.1.1) r.1.1.1.1.2.1
          r.1.1.1.1.2.2.1 r.1.1.1.2.1 r.1.1.1.1.2.2.2 r.1.1.1.2.2.1 r.1.2 r.2))
      else extractStepBoth (compress r.1.1.1.1.1) (pairCV r.1.1.1.1.1) r.1.1) encR encSt :=
    ite_decide (decide_and (decide_eq' ((length_list _).comp (qcs1.comp rq)) (const 1))
      (decide_eq' ((length_list _).comp (qcs2.comp rq)) (const 1))) hleaf (hboth.comp rq)
  have hnone2 : ComputableInPolyTime (fun p : Q × Chunk Block =>
      p.1.1.2.2.2.2.1.head?.elim (0, false, [], [], none) fun c₂ =>
        if p.1.1.2.2.2.1.length = 1 ∧ p.1.1.2.2.2.2.1.length = 1 then
          (0, false, [], [], some (extractChunkCollision (compress p.1.1.1.1) p.1.1.1.2.1
            p.1.1.1.2.2.1 p.1.1.2.1 p.1.1.1.2.2.2 p.1.1.2.2.1 p.2 c₂))
        else extractStepBoth (compress p.1.1.1.1) (pairCV p.1.1.1.1) p.1)
      (encProd encQ (encChunk Block encBlock)) encSt :=
    hhd2.optionElimWithInput (const (0, false, [], [], none)) hpair
  exact hhd1.optionElimWithInput (const (0, false, [], [], none)) hnone2

private theorem computableInPolyTime_extractStep :
    let encCI := encCompressInput CV Block encCV encBlock
    let encCIP := encProd encCI encCI
    let encSt := encProd encUnary (encProd encBool
      (encProd (encChunks encBlock) (encProd (encChunks encBlock) (encSilentOption encCIP))))
    let encQ := encProd (encProd (encProd encParam (encProd encCV (encProd encCV encMode))) encSt)
      encUnit
    ComputableInPolyTime
      (fun q : ((Param × CV × CV × Mode) ×
        (ℕ × Bool × List (Chunk Block) × List (Chunk Block) ×
          Option (CompressInput CV Block × CompressInput CV Block))) × Unit =>
        extractStep (compress q.1.1.1) (pairCV q.1.1.1) q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2 q.1.2 q.2)
      encQ encSt := by
  intro encCI encCIP encSt encQ
  let Q := ((Param × CV × CV × Mode) ×
    (ℕ × Bool × List (Chunk Block) × List (Chunk Block) ×
      Option (CompressInput CV Block × CompressInput CV Block))) × Unit
  let encPar := encProd encParam (encProd encCV (encProd encCV encMode))
  have qSt : ComputableInPolyTime (fun q : Q => q.1.2) encQ encSt :=
    (snd encPar encSt).comp (fst (encProd encPar encSt) encUnit)
  have qopt : ComputableInPolyTime (fun q : Q => q.1.2.2.2.2.2) encQ (encSilentOption encCIP) :=
    (snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp qSt)))
  have hnone := extractStep_none_poly hCompress hPair hCVBound hCVLen
  have hsome : ComputableInPolyTime
      (fun p : Q × (CompressInput CV Block × CompressInput CV Block) =>
        (0, false, [], [], some p.2)) (encProd encQ encCIP) encSt :=
    (const 0).prod ((const false).prod ((const []).prod ((const []).prod
      ((optionSome encCIP).comp (snd encQ encCIP)))))
  exact (qopt.optionElimWithInput (body := fun _ x => (0, false, [], [], some x))
    hnone hsome).of_enc_eq fun q => congrArg encSt <| by
    cases hopt : q.1.2.2.2.2.2 with
    | some _ => simp [extractStep, hopt]
    | none =>
      cases h1 : q.1.2.2.2.1 with
      | nil => simp [extractStep, hopt, h1]
      | cons a₁ r₁ =>
        cases h2 : q.1.2.2.2.2.1 with
        | nil => simp [extractStep, hopt, h1, h2]
        | cons a₂ r₂ =>
          cases r₁ <;> cases r₂ <;> simp [extractStep, extractStepBoth, hopt, h1, h2] <;>
            cases subtreeOutputOpt (compress q.1.1.1) (pairCV q.1.1.1) q.1.1.2.1 q.1.1.2.2.2
              q.1.2.1 _ <;>
            cases subtreeOutputOpt (compress q.1.1.1) (pairCV q.1.1.1) q.1.1.2.2.1 q.1.1.2.2.2
              q.1.2.1 _ <;> rfl

omit [DecidableEq CV] [DecidableEq Block] hCompress hPair hCVBound hCVLen in
private theorem extractSubtree_base_len
    (p : Param × CV × CV × Mode × Bool × List (Chunk Block) × List (Chunk Block))
    (st : ℕ × Bool × List (Chunk Block) × List (Chunk Block) ×
      Option (CompressInput CV Block × CompressInput CV Block))
    (hnone : st.2.2.2.2 = none) (hb : st.1 + st.2.2.1.length ≤ p.2.2.2.2.2.1.length)
    (h1 : (encChunks encBlock st.2.2.1).length ≤ (encChunks encBlock p.2.2.2.2.2.1).length)
    (h2 : (encChunks encBlock st.2.2.2.1).length ≤ (encChunks encBlock p.2.2.2.2.2.2).length) :
    let encCI := encCompressInput CV Block encCV encBlock
    let encSt := encProd encUnary (encProd encBool
      (encProd (encChunks encBlock) (encProd (encChunks encBlock)
        (encSilentOption (encProd encCI encCI)))))
    let encIn := encProd encParam (encProd encCV (encProd encCV (encProd encMode
      (encProd encBool (encProd (encChunks encBlock) (encChunks encBlock))))))
    (encSt st).length ≤ 6 * (encIn p).length + 12 := by
  intro encCI encSt encIn
  rcases p with ⟨d, k₁, k₂, m, r, cs₁, cs₂⟩
  rcases st with ⟨s1, s2, s3, s4, s5⟩
  dsimp only at hnone hb h1 h2
  have hbase : s1 ≤ (encIn (d, k₁, k₂, m, r, cs₁, cs₂)).length := (Nat.le_add_right _ _).trans
    (hb.trans ((length_le_length_encList (encChunk Block encBlock) cs₁).trans
      (by enc_len [encIn, encChunks])))
  have hcs1 : (encChunks encBlock s3).length ≤ (encIn (d, k₁, k₂, m, r, cs₁, cs₂)).length :=
    h1.trans (by enc_len [encIn])
  have hcs2 : (encChunks encBlock s4).length ≤ (encIn (d, k₁, k₂, m, r, cs₁, cs₂)).length :=
    h2.trans (by enc_len [encIn])
  subst hnone
  enc_len [encSt]

omit hCompress hPair hCVBound hCVLen in
private theorem extractSubtree_some_len {cS dS : ℕ}
    (d : Param) (k₁ k₂ : CV) (m : Mode) (r : Bool) (cs₁ cs₂ : List (Chunk Block))
    (st : ℕ × Bool × List (Chunk Block) × List (Chunk Block) ×
      Option (CompressInput CV Block × CompressInput CV Block))
    (hnone : st.2.2.2.2 = none) (hb : st.1 + st.2.2.1.length ≤ cs₁.length)
    (h1 : (encChunks encBlock st.2.2.1).length ≤ (encChunks encBlock cs₁).length)
    (h2 : (encChunks encBlock st.2.2.2.1).length ≤ (encChunks encBlock cs₂).length)
    (hstepLen :
      (encProd encUnary (encProd encBool (encProd (encChunks encBlock) (encProd (encChunks encBlock)
        (encSilentOption (encProd (encCompressInput CV Block encCV encBlock)
          (encCompressInput CV Block encCV encBlock))))))
        (extractStep (compress d) (pairCV d) k₁ k₂ m st ())).length ≤
      cS * ((encProd (encProd (encProd encParam (encProd encCV (encProd encCV encMode)))
        (encProd encUnary (encProd encBool (encProd (encChunks encBlock)
          (encProd (encChunks encBlock)
            (encSilentOption (encProd (encCompressInput CV Block encCV encBlock)
              (encCompressInput CV Block encCV encBlock)))))))) encUnit
        (((d, k₁, k₂, m), st), ())).length + 1) ^ dS) :
    let encCI := encCompressInput CV Block encCV encBlock
    let encSt := encProd encUnary (encProd encBool
      (encProd (encChunks encBlock) (encProd (encChunks encBlock)
        (encSilentOption (encProd encCI encCI)))))
    let encIn := encProd encParam (encProd encCV (encProd encCV (encProd encMode
      (encProd encBool (encProd (encChunks encBlock) (encChunks encBlock))))))
    let n := (encIn (d, k₁, k₂, m, r, cs₁, cs₂)).length
    let baseB := 6 * n + 12
    (encSt (extractStep (compress d) (pairCV d) k₁ k₂ m st ())).length ≤
      cS * (8 * n + 2 * baseB + 24) ^ dS + baseB + 8 := by
  intro encCI encSt encIn n baseB
  have hstLen := extractSubtree_base_len (encParam := encParam) (encCV := encCV)
    (encBlock := encBlock) (d, k₁, k₂, m, r, cs₁, cs₂) st hnone hb h1 h2
  have hparLen : (encProd encParam (encProd encCV (encProd encCV encMode))
      (d, k₁, k₂, m)).length ≤ 2 * n + 4 := by
    enc_len [n, encIn]
  have hargLen : (encProd (encProd (encProd encParam (encProd encCV (encProd encCV encMode))) encSt)
      encUnit (((d, k₁, k₂, m), st), ())).length ≤ 8 * n + 2 * baseB + 23 := by
    rw [length_encProd, length_encProd, encUnit_apply, List.length_nil]
    dsimp only [baseB, n, encIn, encSt, encCI] at hstLen hparLen ⊢
    omega
  have hpow : cS * ((encProd (encProd (encProd encParam (encProd encCV (encProd encCV encMode)))
      encSt) encUnit (((d, k₁, k₂, m), st), ())).length + 1) ^ dS ≤
      cS * (8 * n + 2 * baseB + 24) ^ dS :=
    Nat.mul_le_mul_left cS (Nat.pow_le_pow_left (by omega) dS)
  exact hstepLen.trans (hpow.trans (by omega))

private theorem extractSubtree_fold_poly :
    let encCI := encCompressInput CV Block encCV encBlock
    let encCIP := encProd encCI encCI
    let encSt := encProd encUnary (encProd encBool
      (encProd (encChunks encBlock) (encProd (encChunks encBlock) (encSilentOption encCIP))))
    let encIn := encProd encParam (encProd encCV (encProd encCV (encProd encMode
      (encProd encBool (encProd (encChunks encBlock) (encChunks encBlock))))))
    ComputableInPolyTime
      (fun p : Param × CV × CV × Mode × Bool × List (Chunk Block) × List (Chunk Block) =>
        (List.replicate (p.2.2.2.2.2.1.length + p.2.2.2.2.2.2.length) ()).foldl
          (extractStep (compress p.1) (pairCV p.1) p.2.1 p.2.2.1 p.2.2.2.1)
          (0, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2, none)) encIn encSt := by
  intro encCI encCIP encSt encIn
  have hstep := computableInPolyTime_extractStep hCompress hPair hCVBound hCVLen
  obtain ⟨_, dS, _, cS, hSpoly⟩ := hstep.exists_degree
  let baseB (p : Param × CV × CV × Mode × Bool × List (Chunk Block) × List (Chunk Block)) : ℕ :=
    6 * (encIn p).length + 12
  let stepB (p : Param × CV × CV × Mode × Bool × List (Chunk Block) × List (Chunk Block)) : ℕ :=
    cS * (8 * (encIn p).length + 2 * baseB p + 24) ^ dS + baseB p + 8
  exact foldlWith_inv (encA := encUnit) (encL := encList encUnit)
    (step := fun (par : Param × CV × CV × Mode) st (_ : Unit) =>
      extractStep (compress par.1) (pairCV par.1) par.2.1 par.2.2.1 par.2.2.2 st ())
    (par := fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.1))
    (list := fun p => List.replicate (p.2.2.2.2.2.1.length + p.2.2.2.2.2.2.length) ())
    (init := fun p => (0, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2, none))
    (by polytime) (by polytime) (by polytime) hstep
    (inv := fun p st =>
      (st.2.2.2.2 = none ∧ st.1 + st.2.2.1.length ≤ p.2.2.2.2.2.1.length ∧
        (encChunks encBlock st.2.2.1).length ≤ (encChunks encBlock p.2.2.2.2.2.1).length ∧
        (encChunks encBlock st.2.2.2.1).length ≤ (encChunks encBlock p.2.2.2.2.2.2).length) ∨
      (∃ res, st = (0, false, [], [], some res) ∧ (encSt st).length ≤ stepB p))
    (fun _ => Or.inl ⟨rfl, by simp, le_rfl, le_rfl⟩)
    (fun ⟨d, k₁, k₂, m, r, cs₁, cs₂⟩ st _ _ hinv => by
      rcases hinv with ⟨hnone, hb, h1, h2⟩ | ⟨res, rfl, hlen⟩
      · cases hnext : (extractStep (compress d) (pairCV d) k₁ k₂ m st ()).2.2.2.2 with
        | some res =>
          exact Or.inr ⟨res, extractStep_eq_of_some (compress d) (pairCV d) k₁ k₂ m st res hnext,
            extractSubtree_some_len d k₁ k₂ m r cs₁ cs₂ st hnone hb h1 h2
              (hSpoly (((d, k₁, k₂, m), st), ()))⟩
        | none =>
          exact Or.inl ⟨rfl, extractStep_inv_none (compress d) (pairCV d) k₁ k₂ m cs₁ cs₂ st
            hnone hb h1 h2 hnext⟩
      · exact Or.inr ⟨res, rfl, hlen⟩)
    (size := stepB) (by dsimp only [stepB, baseB]; growth_poly)
    fun p st hinv => by
      rcases hinv with ⟨hnone, hb, h1, h2⟩ | ⟨_, _, hlen⟩
      · have hbl := extractSubtree_base_len (encParam := encParam) (encCV := encCV)
          (encBlock := encBlock) p st hnone hb h1 h2
        dsimp only [stepB, baseB, encIn, encSt, encCIP, encCI] at hbl ⊢
        omega
      · exact hlen

/-- Polynomial-time certificate for `extractSubtreeCollisionOpt`. -/
theorem computableInPolyTime_extractSubtreeCollisionOpt :
    ComputableInPolyTime
      (fun p : Param × CV × CV × Mode × Bool × List (Chunk Block) × List (Chunk Block) =>
        extractSubtreeCollisionOpt (compress p.1) (pairCV p.1) p.2.1 p.2.2.1 p.2.2.2.1
          p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2)
      (encProd encParam (encProd encCV (encProd encCV (encProd encMode
        (encProd encBool (encProd (encChunks encBlock) (encChunks encBlock)))))))
      (encSilentOption (encProd (encCompressInput CV Block encCV encBlock)
        (encCompressInput CV Block encCV encBlock))) := by
  let encCI := encCompressInput CV Block encCV encBlock
  let encCIP := encProd encCI encCI
  let encIn := encProd encParam (encProd encCV (encProd encCV (encProd encMode
    (encProd encBool (encProd (encChunks encBlock) (encChunks encBlock))))))
  have pTail : ComputableInPolyTime
      (fun p : Param × CV × CV × Mode × Bool × List (Chunk Block) × List (Chunk Block) => p.2.2.2.2)
      encIn (encProd encBool (encProd (encChunks encBlock) (encChunks encBlock))) :=
    (snd _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _)))
  have pCs1 : ComputableInPolyTime
      (fun p : Param × CV × CV × Mode × Bool × List (Chunk Block) × List (Chunk Block) =>
        p.2.2.2.2.2.1) encIn (encChunks encBlock) := (fst _ _).comp ((snd _ _).comp pTail)
  have pCs2 : ComputableInPolyTime
      (fun p : Param × CV × CV × Mode × Bool × List (Chunk Block) × List (Chunk Block) =>
        p.2.2.2.2.2.2) encIn (encChunks encBlock) := (snd _ _).comp ((snd _ _).comp pTail)
  have hfold := extractSubtree_fold_poly hCompress hPair hCVBound hCVLen
  have hcond := decide_and (decide_ne pCs1 (const [])) (decide_ne pCs2 (const []))
  have hout := (snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp hfold)))
  exact (ite_decide hcond hout (const none)).of_enc_eq fun ⟨d, k₁, k₂, m, r, cs₁, cs₂⟩ => by
    dsimp only [extractSubtreeCollisionOpt, Function.comp_apply]
    by_cases h1 : cs₁ = []
    · simp only [h1, ne_eq, not_true_eq_false, ↓reduceDIte, false_and, ↓reduceIte]
    · by_cases h2 : cs₂ = []
      · simp only [h1, h2, ne_eq, not_false_eq_true, not_true_eq_false, ↓reduceDIte,
          and_false, ↓reduceIte]
      · simp only [h1, h2, ne_eq, not_false_eq_true, ↓reduceDIte, and_self, ↓reduceIte]
        exact congrArg (encSilentOption encCIP)
          (extractSubtreeCollisionFuel_eq_foldl (compress d) (pairCV d) k₁ k₂ m
            (cs₁.length + cs₂.length) 0 r cs₁ h1 cs₂ h2 le_rfl).symm

/-- Polynomial-time certificate for `extractTreeCollisionOpt`. -/
theorem computableInPolyTime_extractTreeCollisionOpt :
    ComputableInPolyTime
      (fun p : Param × TreeQuery CV Block × TreeQuery CV Block =>
        extractTreeCollisionOpt (compress p.1) (pairCV p.1) p.2.1 p.2.2)
      (encProd encParam (encProd (encTreeQuery CV Block encCV encBlock)
        (encTreeQuery CV Block encCV encBlock)))
      (encSilentOption (encProd (encCompressInput CV Block encCV encBlock)
        (encCompressInput CV Block encCV encBlock))) := by
  let encCI := encCompressInput CV Block encCV encBlock
  let encCIP := encProd encCI encCI
  let encOut := encOutput CV Block encCV encBlock
  let Q := Param × TreeQuery CV Block × TreeQuery CV Block
  let encQ := encProd encParam (encProd (encTreeQuery CV Block encCV encBlock)
    (encTreeQuery CV Block encCV encBlock))
  have hsub := computableInPolyTime_extractSubtreeCollisionOpt hCompress hPair hCVBound hCVLen
  have htree := computableInPolyTime_treeRootOutputOpt hCompress hPair hCVBound hCVLen
  have hroot : ComputableInPolyTime (fun o : Output CV Block => o.toRootInput 0) encOut encCI := by
    have _ : ComputableInPolyTime (fun f : BitVec 32 => f ||| flagRoot) encBitVec32 encBitVec32 :=
      of_finite _
    unfold Output.toRootInput
    polytime
  have qp : ComputableInPolyTime (fun p : Q => p.1) encQ encParam := fst _ _
  have qq1 : ComputableInPolyTime (fun p : Q => p.2.1)
      encQ (encTreeQuery CV Block encCV encBlock) := (fst _ _).comp (snd _ _)
  have qq2 : ComputableInPolyTime (fun p : Q => p.2.2)
      encQ (encTreeQuery CV Block encCV encBlock) := (snd _ _).comp (snd _ _)
  have q1k := (by polytime : ComputableInPolyTime TreeQuery.key _ _).comp qq1
  have q1m := (by polytime : ComputableInPolyTime TreeQuery.mode _ _).comp qq1
  have q1c := (by polytime : ComputableInPolyTime TreeQuery.chunks _ _).comp qq1
  have q2k := (by polytime : ComputableInPolyTime TreeQuery.key _ _).comp qq2
  have q2m := (by polytime : ComputableInPolyTime TreeQuery.mode _ _).comp qq2
  have q2c := (by polytime : ComputableInPolyTime TreeQuery.chunks _ _).comp qq2
  have ho1 : ComputableInPolyTime (fun p : Q =>
      treeRootOutputOpt (compress p.1) (pairCV p.1) p.2.1.key p.2.1.mode p.2.1.chunks)
      encQ (encSilentOption encOut) := htree.comp (qp.prod (q1k.prod (q1m.prod q1c)))
  have ho2 : ComputableInPolyTime (fun p : Q × Output CV Block =>
      treeRootOutputOpt (compress p.1.1) (pairCV p.1.1) p.1.2.2.key p.1.2.2.mode p.1.2.2.chunks)
      (encProd encQ encOut) (encSilentOption encOut) :=
    (htree.comp (qp.prod (q2k.prod (q2m.prod q2c)))).comp (fst encQ encOut)
  have hpairRoot : ComputableInPolyTime (fun p : (Q × Output CV Block) × Output CV Block =>
      some (p.1.2.toRootInput 0, p.2.toRootInput 0))
      (encProd (encProd encQ encOut) encOut) (encSilentOption encCIP) :=
    (optionSome encCIP).comp
      ((hroot.comp ((snd encQ encOut).comp (fst (encProd encQ encOut) encOut))).prod
        (hroot.comp (snd (encProd encQ encOut) encOut)))
  have hdiff2 : ComputableInPolyTime (fun p : Q × Output CV Block =>
      (treeRootOutputOpt (compress p.1.1) (pairCV p.1.1) p.1.2.2.key p.1.2.2.mode
        p.1.2.2.chunks).elim none fun o₂ => some (p.2.toRootInput 0, o₂.toRootInput 0))
      (encProd encQ encOut) (encSilentOption encCIP) :=
    ho2.optionElimWithInput (const none) hpairRoot
  have hdiff : ComputableInPolyTime (fun p : Q =>
      (treeRootOutputOpt (compress p.1) (pairCV p.1) p.2.1.key p.2.1.mode p.2.1.chunks).elim none
        fun o₁ => (treeRootOutputOpt (compress p.1) (pairCV p.1) p.2.2.key p.2.2.mode
          p.2.2.chunks).elim none fun o₂ => some (o₁.toRootInput 0, o₂.toRootInput 0))
      encQ (encSilentOption encCIP) :=
    ho1.optionElimWithInput (const none) hdiff2
  have hsame := hsub.comp
    (qp.prod (q1k.prod (q2k.prod (q1m.prod ((const true).prod (q1c.prod q2c))))))
  exact (ite_decide (decide_eq' q1m q2m) hsame hdiff).of_enc_eq fun ⟨d, q₁, q₂⟩ => by
    by_cases h1 : q₁.chunks = []
    · simp [extractTreeCollisionOpt, extractSubtreeCollisionOpt, treeRootOutputOpt, h1]
    · by_cases h2 : q₂.chunks = []
      · simp [extractTreeCollisionOpt, extractSubtreeCollisionOpt, treeRootOutputOpt, h1, h2]
      · by_cases hm : q₁.mode = q₂.mode <;>
          simp [extractTreeCollisionOpt, extractTreeCollision, extractSubtreeCollisionOpt,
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

/-- Validity predicate for multi-mode keyed BLAKE3 queries (`KeyedModeQuery`, non-empty). -/
@[expose] def validBlake3MultiModeWord (w : List Bool) : Bool :=
  match (partialDecKeyedModeQuery decBlock).decode w with
  | some q => !q.chunks.isEmpty | none => false

/-- Map a canonical `KeyedModeQuery` to its encoded root compression input
`(treeRootOutput compressNonRoot pairCV keyInner q.mode.toMode q.chunks hne).toRootInput 0`. -/
@[expose] def blake3MultiModeRootInputWord (compressNonRoot : CompressInput CV Block → CV)
    (pairCV : CV → CV → Block) (keyInner : CV) (w : List Bool) : List Bool :=
  match (partialDecKeyedModeQuery decBlock).decode w with
  | some q =>
    match treeRootOutputOpt compressNonRoot pairCV keyInner q.mode.toMode q.chunks with
    | some o => encCompressInput CV Block encCV encBlock (o.toRootInput 0) | none => []
  | none => []

/-- Extract encoded non-root `compressNonRoot`-collision words from two colliding `KeyedModeQuery`
words. -/
@[expose] def extractBlake3MultiModeSubtreeWord (compressNonRoot : CompressInput CV Block → CV)
    (pairCV : CV → CV → Block) (keyInner : CV) (w₁ w₂ : List Bool) : List Bool × List Bool :=
  match (partialDecKeyedModeQuery decBlock).decode w₁,
    (partialDecKeyedModeQuery decBlock).decode w₂ with
  | some q₁, some q₂ =>
    match extractSubtreeCollisionOpt compressNonRoot pairCV keyInner keyInner q₁.mode.toMode false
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
  have h : ComputableInPolyTime (fun w : List Bool =>
      ((partialDecChunks decBlock).decode w).elim false fun cs => !cs.isEmpty) encBits encBool :=
    (partialDecChunks decBlock).computable.optionElimWithInput (const false) (by polytime)
  exact h.of_enc_eq fun w => by
    dsimp only [validBlake3KeyedWord]
    cases (partialDecChunks decBlock).decode w <;> rfl

/-- Polynomial-time certificate for `validBlake3MultiModeWord`. -/
theorem computableInPolyTime_validBlake3MultiModeWord {Block : Type} {encBlock : Block ↪ List Bool}
    (decBlock : Decoder encBlock) :
    ComputableInPolyTime (fun w : List Bool => validBlake3MultiModeWord decBlock w)
      encBits encBool := by
  have h : ComputableInPolyTime (fun w : List Bool =>
      ((partialDecKeyedModeQuery decBlock).decode w).elim false fun q => !q.chunks.isEmpty)
      encBits encBool :=
    (partialDecKeyedModeQuery decBlock).computable.optionElimWithInput (const false) (by polytime)
  exact h.of_enc_eq fun w => by
    dsimp only [validBlake3MultiModeWord]
    cases (partialDecKeyedModeQuery decBlock).decode w <;> rfl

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
  let encCI := encCompressInput CV Block encCV encBlock
  let encTQ := encTreeQuery CV Block encCV encBlock
  let encX := encProd (encParamWith encParam) encWordPair
  let encR := encProd (encProd encX encTQ) encTQ
  let X := (ℕ × Param) × (List Bool × List Bool)
  have hExt := computableInPolyTime_extractTreeCollisionOpt hCompress hPair hCVBound hCVLen
  have hDec := (partialDecTreeQuery decCV decBlock).computable
  have hEncPair := computableInPolyTime_encCompressInputPair (encCV := encCV) (encBlock := encBlock)
  have rX : ComputableInPolyTime (fun r : (X × TreeQuery CV Block) × TreeQuery CV Block => r.1.1)
      encR encX := (fst encX encTQ).comp (fst (encProd encX encTQ) encTQ)
  have rParam := (snd encUnary encParam).comp ((fst (encParamWith encParam) encWordPair).comp rX)
  have rq1 := (snd encX encTQ).comp (fst (encProd encX encTQ) encTQ)
  have rq2 := snd (encProd encX encTQ) encTQ
  have hEncPairR : ComputableInPolyTime
      (fun p : ((X × TreeQuery CV Block) × TreeQuery CV Block) ×
        (CompressInput CV Block × CompressInput CV Block) => (encCI p.2.1, encCI p.2.2))
      (encProd encR (encProd encCI encCI)) encWordPair :=
    hEncPair.comp (snd encR (encProd encCI encCI))
  have hpair : ComputableInPolyTime (fun r : (X × TreeQuery CV Block) × TreeQuery CV Block =>
      (extractTreeCollisionOpt (compress r.1.1.1.2) (pairCV r.1.1.1.2) r.1.2 r.2).elim ([], [])
        fun p => (encCI p.1, encCI p.2)) encR encWordPair :=
    (hExt.comp (rParam.prod (rq1.prod rq2))).optionElimWithInput
      (body := fun _ (p : CompressInput CV Block × CompressInput CV Block) =>
        (encCI p.1, encCI p.2))
      (const ([], [])) hEncPairR
  have hq1 : ComputableInPolyTime (fun x : X => (partialDecTreeQuery decCV decBlock).decode x.2.1)
      encX (encSilentOption encTQ) :=
    hDec.comp ((fst encBits encBits).comp (snd (encParamWith encParam) encWordPair))
  have hq2 : ComputableInPolyTime
      (fun r : X × TreeQuery CV Block => (partialDecTreeQuery decCV decBlock).decode r.1.2.2)
      (encProd encX encTQ) (encSilentOption encTQ) :=
    hDec.comp ((snd encBits encBits).comp
      ((snd (encParamWith encParam) encWordPair).comp (fst encX encTQ)))
  have hstep2 : ComputableInPolyTime (fun r : X × TreeQuery CV Block =>
      ((partialDecTreeQuery decCV decBlock).decode r.1.2.2).elim ([], []) fun q₂ =>
        (extractTreeCollisionOpt (compress r.1.1.2) (pairCV r.1.1.2) r.2 q₂).elim ([], [])
          fun p => (encCI p.1, encCI p.2)) (encProd encX encTQ) encWordPair :=
    hq2.optionElimWithInput (const ([], [])) hpair
  have hmap0 : ComputableInPolyTime (fun x : X =>
      ((partialDecTreeQuery decCV decBlock).decode x.2.1).elim ([], []) fun q₁ =>
        ((partialDecTreeQuery decCV decBlock).decode x.2.2).elim ([], []) fun q₂ =>
          (extractTreeCollisionOpt (compress x.1.2) (pairCV x.1.2) q₁ q₂).elim ([], [])
            fun p => (encCI p.1, encCI p.2)) encX encWordPair :=
    hq1.optionElimWithInput (const ([], [])) hstep2
  exact hmap0.of_enc_eq fun x => by
    dsimp only [extractBlake3CollisionWord]
    cases (partialDecTreeQuery decCV decBlock).decode x.2.1 with
    | none => rfl
    | some q₁ =>
      cases (partialDecTreeQuery decCV decBlock).decode x.2.2 with
      | none => rfl
      | some q₂ =>
        simp only [Option.elim_some]
        cases extractTreeCollisionOpt (compress x.1.2) (pairCV x.1.2) q₁ q₂ <;> rfl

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
  let encCI := encCompressInput CV Block encCV encBlock
  let encOut := encOutput CV Block encCV encBlock
  let encR := encProd (encProd encIn encBits) (encChunks encBlock)
  have htree := computableInPolyTime_treeRootOutputOpt hCompress hPair hCVBound hCVLen
  have _ : ComputableInPolyTime (fun f : BitVec 32 => f ||| flagRoot) encBitVec32 encBitVec32 :=
    of_finite _
  have hroot : ComputableInPolyTime (fun o : Output CV Block => o.toRootInput 0) encOut encCI := by
    unfold Output.toRootInput; polytime
  have hEncCI : ComputableInPolyTime (fun x : CompressInput CV Block => encCI x) encCI encBits :=
    id'.of_enc_eq fun _ => rfl
  have hEncRootR : ComputableInPolyTime
      (fun p : ((α × List Bool) × List (Chunk Block)) × Output CV Block =>
        encCI (p.2.toRootInput 0)) (encProd encR encOut) encBits :=
    (hEncCI.comp hroot).comp (snd encR encOut)
  have rA := (fst encIn encBits).comp (fst (encProd encIn encBits) (encChunks encBlock))
  have rCs := snd (encProd encIn encBits) (encChunks encBlock)
  have hcs : ComputableInPolyTime (fun r : (α × List Bool) × List (Chunk Block) =>
      (treeRootOutputOpt (compressNonRoot r.1.1) (pairCV r.1.1) (keyInner r.1.1) .keyedHash
        r.2).elim [] fun o => encCI (o.toRootInput 0)) encR encBits :=
    (htree.comp (rA.prod ((hKey.comp rA).prod ((const Mode.keyedHash).prod
      rCs)))).optionElimWithInput
      (body := fun _ (o : Output CV Block) => encCI (o.toRootInput 0)) (const []) hEncRootR
  have hmap0 : ComputableInPolyTime (fun p : α × List Bool =>
      ((partialDecChunks decBlock).decode p.2).elim [] fun cs =>
        (treeRootOutputOpt (compressNonRoot p.1) (pairCV p.1) (keyInner p.1) .keyedHash cs).elim []
          fun o => encCI (o.toRootInput 0)) (encProd encIn encBits) encBits :=
    ((partialDecChunks decBlock).computable.comp (snd encIn encBits)).optionElimWithInput
      (const []) hcs
  exact hmap0.of_enc_eq fun p => by
    dsimp only [blake3KeyedRootInputWord]
    cases (partialDecChunks decBlock).decode p.2 with
    | none => rfl
    | some cs =>
      simp only [Option.elim_some]
      cases treeRootOutputOpt (compressNonRoot p.1) (pairCV p.1) (keyInner p.1) .keyedHash cs <;>
        rfl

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
        (keyInner p.1) p.2)
      (encProd encIn encBits) encBits := by
  let encCI := encCompressInput CV Block encCV encBlock
  let encOut := encOutput CV Block encCV encBlock
  let encQ := encKeyedModeQuery Block encBlock
  let encR := encProd (encProd encIn encBits) encQ
  have htree := computableInPolyTime_treeRootOutputOpt hCompress hPair hCVBound hCVLen
  have _ : Finite KeyedMode := Finite.of_equiv (Option Bool) keyedModeEquivOptionBool.symm
  have htoMode : ComputableInPolyTime KeyedMode.toMode encKeyedMode encMode := of_finite _
  have _ : ComputableInPolyTime (fun f : BitVec 32 => f ||| flagRoot) encBitVec32 encBitVec32 :=
    of_finite _
  have hroot : ComputableInPolyTime (fun o : Output CV Block => o.toRootInput 0) encOut encCI := by
    unfold Output.toRootInput; polytime
  have hEncCI : ComputableInPolyTime (fun x : CompressInput CV Block => encCI x) encCI encBits :=
    id'.of_enc_eq fun _ => rfl
  have hEncRootR : ComputableInPolyTime
      (fun p : ((α × List Bool) × KeyedModeQuery Block) × Output CV Block =>
        encCI (p.2.toRootInput 0)) (encProd encR encOut) encBits :=
    (hEncCI.comp hroot).comp (snd encR encOut)
  have rA := (fst encIn encBits).comp (fst (encProd encIn encBits) encQ)
  have rQ := snd (encProd encIn encBits) encQ
  have rM := htoMode.comp ((by polytime : ComputableInPolyTime KeyedModeQuery.mode encQ _).comp rQ)
  have rC := (by polytime : ComputableInPolyTime KeyedModeQuery.chunks encQ _).comp rQ
  have hq : ComputableInPolyTime (fun r : (α × List Bool) × KeyedModeQuery Block =>
      (treeRootOutputOpt (compressNonRoot r.1.1) (pairCV r.1.1) (keyInner r.1.1)
        r.2.mode.toMode r.2.chunks).elim [] fun o => encCI (o.toRootInput 0)) encR encBits :=
    (htree.comp (rA.prod ((hKey.comp rA).prod (rM.prod rC)))).optionElimWithInput
      (body := fun _ (o : Output CV Block) => encCI (o.toRootInput 0)) (const []) hEncRootR
  have hmap0 : ComputableInPolyTime (fun p : α × List Bool =>
      ((partialDecKeyedModeQuery decBlock).decode p.2).elim [] fun q =>
        (treeRootOutputOpt (compressNonRoot p.1) (pairCV p.1) (keyInner p.1) q.mode.toMode
          q.chunks).elim [] fun o => encCI (o.toRootInput 0)) (encProd encIn encBits) encBits :=
    ((partialDecKeyedModeQuery decBlock).computable.comp (snd encIn encBits)).optionElimWithInput
      (const []) hq
  exact hmap0.of_enc_eq fun p => by
    dsimp only [blake3MultiModeRootInputWord]
    cases (partialDecKeyedModeQuery decBlock).decode p.2 with
    | none => rfl
    | some q =>
      simp only [Option.elim_some]
      cases treeRootOutputOpt (compressNonRoot p.1) (pairCV p.1) (keyInner p.1) q.mode.toMode
        q.chunks <;> rfl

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
  let encCI := encCompressInput CV Block encCV encBlock
  let encCs := encChunks encBlock
  let encX := encProd encIn encWordPair
  let encR := encProd (encProd encX encCs) encCs
  let X := α × (List Bool × List Bool)
  have hSub := computableInPolyTime_extractSubtreeCollisionOpt hCompress hPair hCVBound hCVLen
  have hEncPair := computableInPolyTime_encCompressInputPair (encCV := encCV) (encBlock := encBlock)
  have rA := (fst encIn encWordPair).comp ((fst encX encCs).comp (fst (encProd encX encCs) encCs))
  have rK := hKey.comp rA
  have rCs1 := (snd encX encCs).comp (fst (encProd encX encCs) encCs)
  have rCs2 := snd (encProd encX encCs) encCs
  have hEncPairR : ComputableInPolyTime
      (fun p : ((X × List (Chunk Block)) × List (Chunk Block)) ×
        (CompressInput CV Block × CompressInput CV Block) => (encCI p.2.1, encCI p.2.2))
      (encProd encR (encProd encCI encCI)) encWordPair :=
    hEncPair.comp (snd encR (encProd encCI encCI))
  have hpair : ComputableInPolyTime (fun r : (X × List (Chunk Block)) × List (Chunk Block) =>
      (extractSubtreeCollisionOpt (compressNonRoot r.1.1.1) (pairCV r.1.1.1) (keyInner r.1.1.1)
        (keyInner r.1.1.1) .keyedHash false r.1.2 r.2).elim ([], [])
        fun p => (encCI p.1, encCI p.2)) encR encWordPair :=
    (hSub.comp (rA.prod (rK.prod (rK.prod ((const Mode.keyedHash).prod
      ((const false).prod (rCs1.prod rCs2))))))).optionElimWithInput
      (body := fun _ (p : CompressInput CV Block × CompressInput CV Block) =>
        (encCI p.1, encCI p.2))
      (const ([], [])) hEncPairR
  have hdec1 : ComputableInPolyTime (fun x : X => (partialDecChunks decBlock).decode x.2.1)
      encX (encSilentOption encCs) :=
    (partialDecChunks decBlock).computable.comp ((fst encBits encBits).comp (snd encIn encWordPair))
  have hdec2 : ComputableInPolyTime
      (fun r : X × List (Chunk Block) => (partialDecChunks decBlock).decode r.1.2.2)
      (encProd encX encCs) (encSilentOption encCs) :=
    (partialDecChunks decBlock).computable.comp
      ((snd encBits encBits).comp ((snd encIn encWordPair).comp (fst encX encCs)))
  have hstep2 : ComputableInPolyTime (fun r : X × List (Chunk Block) =>
      ((partialDecChunks decBlock).decode r.1.2.2).elim ([], []) fun cs₂ =>
        (extractSubtreeCollisionOpt (compressNonRoot r.1.1) (pairCV r.1.1) (keyInner r.1.1)
          (keyInner r.1.1) .keyedHash false r.2 cs₂).elim ([], [])
          fun p => (encCI p.1, encCI p.2)) (encProd encX encCs) encWordPair :=
    hdec2.optionElimWithInput (const ([], [])) hpair
  have hExt0 : ComputableInPolyTime (fun p : X =>
      ((partialDecChunks decBlock).decode p.2.1).elim ([], []) fun cs₁ =>
        ((partialDecChunks decBlock).decode p.2.2).elim ([], []) fun cs₂ =>
          (extractSubtreeCollisionOpt (compressNonRoot p.1) (pairCV p.1) (keyInner p.1)
            (keyInner p.1) .keyedHash false cs₁ cs₂).elim ([], [])
            fun p => (encCI p.1, encCI p.2)) encX encWordPair :=
    hdec1.optionElimWithInput (const ([], [])) hstep2
  exact hExt0.of_enc_eq fun p => by
    dsimp only [extractBlake3KeyedSubtreeWord]
    cases (partialDecChunks decBlock).decode p.2.1 with
    | none => rfl
    | some cs₁ =>
      cases (partialDecChunks decBlock).decode p.2.2 with
      | none => rfl
      | some cs₂ =>
        simp only [Option.elim_some]
        cases extractSubtreeCollisionOpt (compressNonRoot p.1) (pairCV p.1) (keyInner p.1)
          (keyInner p.1) .keyedHash false cs₁ cs₂ <;> rfl

private theorem extractBlake3MultiModeSubtreeWord_pair_poly {α CV Block : Type}
    [DecidableEq CV] [DecidableEq Block]
    {encIn : α ↪ List Bool} (encCV : CV ↪ List Bool) {encBlock : Block ↪ List Bool}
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
    let encCI := encCompressInput CV Block encCV encBlock
    let encQ := encKeyedModeQuery Block encBlock
    let encX := encProd encIn encWordPair
    ComputableInPolyTime
      (fun r : ((α × (List Bool × List Bool)) × KeyedModeQuery Block) × KeyedModeQuery Block =>
        (extractSubtreeCollisionOpt (compressNonRoot r.1.1.1) (pairCV r.1.1.1) (keyInner r.1.1.1)
          (keyInner r.1.1.1) r.1.2.mode.toMode false r.1.2.chunks r.2.chunks).elim ([], [])
          fun p => (encCI p.1, encCI p.2)) (encProd (encProd encX encQ) encQ) encWordPair := by
  intro encCI encQ encX
  let encR := encProd (encProd encX encQ) encQ
  have hSub := computableInPolyTime_extractSubtreeCollisionOpt hCompress hPair hCVBound hCVLen
  have _ : Finite KeyedMode := Finite.of_equiv (Option Bool) keyedModeEquivOptionBool.symm
  have htoMode : ComputableInPolyTime KeyedMode.toMode encKeyedMode encMode := of_finite _
  have hEncPair := computableInPolyTime_encCompressInputPair (encCV := encCV) (encBlock := encBlock)
  have rA := (fst encIn encWordPair).comp ((fst encX encQ).comp (fst (encProd encX encQ) encQ))
  have rK := hKey.comp rA
  have rQ1 := (snd encX encQ).comp (fst (encProd encX encQ) encQ)
  have rQ2 := snd (encProd encX encQ) encQ
  have rM1 :=
    htoMode.comp ((by polytime : ComputableInPolyTime KeyedModeQuery.mode encQ _).comp rQ1)
  have rC1 := (by polytime : ComputableInPolyTime KeyedModeQuery.chunks encQ _).comp rQ1
  have rC2 := (by polytime : ComputableInPolyTime KeyedModeQuery.chunks encQ _).comp rQ2
  have hEncPairR : ComputableInPolyTime
      (fun p : (((α × (List Bool × List Bool)) × KeyedModeQuery Block) × KeyedModeQuery Block) ×
        (CompressInput CV Block × CompressInput CV Block) => (encCI p.2.1, encCI p.2.2))
      (encProd encR (encProd encCI encCI)) encWordPair :=
    hEncPair.comp (snd encR (encProd encCI encCI))
  exact (hSub.comp (rA.prod (rK.prod (rK.prod (rM1.prod ((const false).prod
    (rC1.prod rC2))))))).optionElimWithInput
    (body := fun _ (p : CompressInput CV Block × CompressInput CV Block) => (encCI p.1, encCI p.2))
    (const ([], [])) hEncPairR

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
  let encCI := encCompressInput CV Block encCV encBlock
  let encQ := encKeyedModeQuery Block encBlock
  let encX := encProd encIn encWordPair
  let X := α × (List Bool × List Bool)
  have hpair := extractBlake3MultiModeSubtreeWord_pair_poly encCV hCompress hPair hKey hCVBound
    hCVLen
  have hdec1 : ComputableInPolyTime (fun x : X => (partialDecKeyedModeQuery decBlock).decode x.2.1)
      encX (encSilentOption encQ) :=
    (partialDecKeyedModeQuery decBlock).computable.comp
      ((fst encBits encBits).comp (snd encIn encWordPair))
  have hdec2 : ComputableInPolyTime
      (fun r : X × KeyedModeQuery Block => (partialDecKeyedModeQuery decBlock).decode r.1.2.2)
      (encProd encX encQ) (encSilentOption encQ) :=
    (partialDecKeyedModeQuery decBlock).computable.comp
      ((snd encBits encBits).comp ((snd encIn encWordPair).comp (fst encX encQ)))
  have hstep2 : ComputableInPolyTime (fun r : X × KeyedModeQuery Block =>
      ((partialDecKeyedModeQuery decBlock).decode r.1.2.2).elim ([], []) fun q₂ =>
        (extractSubtreeCollisionOpt (compressNonRoot r.1.1) (pairCV r.1.1) (keyInner r.1.1)
          (keyInner r.1.1) r.2.mode.toMode false r.2.chunks q₂.chunks).elim ([], [])
          fun p => (encCI p.1, encCI p.2)) (encProd encX encQ) encWordPair :=
    hdec2.optionElimWithInput (const ([], [])) hpair
  have hExt0 : ComputableInPolyTime (fun p : X =>
      ((partialDecKeyedModeQuery decBlock).decode p.2.1).elim ([], []) fun q₁ =>
        ((partialDecKeyedModeQuery decBlock).decode p.2.2).elim ([], []) fun q₂ =>
          (extractSubtreeCollisionOpt (compressNonRoot p.1) (pairCV p.1) (keyInner p.1)
            (keyInner p.1) q₁.mode.toMode false q₁.chunks q₂.chunks).elim ([], [])
            fun p => (encCI p.1, encCI p.2)) encX encWordPair :=
    hdec1.optionElimWithInput (const ([], [])) hstep2
  exact hExt0.of_enc_eq fun p => by
    dsimp only [extractBlake3MultiModeSubtreeWord]
    cases (partialDecKeyedModeQuery decBlock).decode p.2.1 with
    | none => rfl
    | some q₁ =>
      cases (partialDecKeyedModeQuery decBlock).decode p.2.2 with
      | none => rfl
      | some q₂ =>
        simp only [Option.elim_some]
        cases extractSubtreeCollisionOpt (compressNonRoot p.1) (pairCV p.1) (keyInner p.1)
          (keyInner p.1) q₁.mode.toMode false q₁.chunks q₂.chunks <;> rfl

end WordPolyTime

end Cslib.Crypto.Protocols.Hash.Blake3
