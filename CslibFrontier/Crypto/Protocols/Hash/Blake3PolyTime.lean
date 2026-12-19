/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Crypto.Protocols.Hash.Blake3Encoding
public import CslibFrontier.Crypto.Protocols.Hash.Blake3Tree
public import CslibFrontier.Crypto.Protocols.Hash.HashThenPRFWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-Time Certificates for BLAKE3 Tree Mode

Uniform `ComputableInPolyTime` certificates for BLAKE3 tree-mode evaluation (`chunkOutput`,
`chunkTrace`, `mergeWhileEven`, `finalizeStack`, `treeRootOutputOpt`, `subtreeOutputOpt`) over the
canonical encodings in `Blake3Encoding`.

## References

* [J. O'Connor, J.-P. Aumasson, S. Neves, Z. Wilcox-O'Hearn, *The BLAKE3 Hashing
  Framework*][C2SPBLAKE3], Sections 2.4, 3.1, 4.1–4.4, and 5.1.
-/

public section

namespace Cslib.Crypto.Protocols.Hash.Blake3

open Cslib Cslib.Crypto.Protocols.Hash Cslib.Crypto.Protocols.Hash.Blake3Tree Turing.MultiTapeTM

/-! ### Total option wrappers and shift-compression equivalence -/

/-- Shift non-parent chunk counters in a `CompressInput` by `+ base` while preserving parent nodes
(`flags &&& flagParent ≠ 0#32`). -/
@[expose] def shiftCompress {CV Block : Type*} (base : ℕ)
    (compress : CompressInput CV Block → CV) (inp : CompressInput CV Block) : CV :=
  compress ⟨inp.cv, inp.block,
    if inp.flags &&& flagParent = 0#32 then inp.counter + base else inp.counter,
    inp.blockLen, inp.flags⟩

private theorem chunkTail_shiftCompress {CV Block : Type*} (compress : CompressInput CV Block → CV)
    (base idx : ℕ) (mode : Mode) :
    ∀ (cv : CV) (cur : BlockInput Block) (rest : List (BlockInput Block)),
      let o := chunkTail (shiftCompress base compress) idx mode cv cur rest
      (⟨o.inputCV, o.block, idx + base, o.blockLen, o.flags⟩ : Output CV Block) =
        chunkTail compress (idx + base) mode cv cur rest
  | _, _, [] => rfl
  | cv, cur, next :: more => by
    have hp : mode.flag &&& flagParent = 0#32 := by cases mode <;> decide
    simpa only [chunkTail, shiftCompress, hp, ↓reduceIte] using
      chunkTail_shiftCompress compress base idx mode _ next more

private theorem chunkOutput_shiftCompress {CV Block : Type*}
    (compress : CompressInput CV Block → CV) (base : ℕ) (key : CV) (idx : ℕ) (mode : Mode)
    (c : Chunk Block) :
    let o := chunkOutput (shiftCompress base compress) key idx mode c
    (⟨o.inputCV, o.block, idx + base, o.blockLen, o.flags⟩ : Output CV Block) =
      chunkOutput compress key (idx + base) mode c := by
  cases hrest : c.rest with
  | nil => simp only [chunkOutput, hrest]
  | cons next more =>
    have hp : (flagChunkStart ||| mode.flag) &&& flagParent = 0#32 := by cases mode <;> decide
    simpa only [chunkOutput, hrest, shiftCompress, hp, ↓reduceIte] using
      chunkTail_shiftCompress compress base idx mode _ next more

private theorem subtreeOutputFuel_shiftCompress {CV Block : Type*}
    (compress : CompressInput CV Block → CV) (pairCV : CV → CV → Block) (base : ℕ)
    (key : CV) (mode : Mode) :
    ∀ (fuel idx : ℕ) (cs : List (Chunk Block)) (hne : cs ≠ []) (hle : cs.length ≤ fuel),
      (subtreeOutputFuel (shiftCompress base compress) pairCV key mode fuel idx cs hne hle
          ).chainingValue (shiftCompress base compress) =
        (subtreeOutputFuel compress pairCV key mode fuel (idx + base) cs hne hle
          ).chainingValue compress ∧
      (2 ≤ cs.length →
        subtreeOutputFuel (shiftCompress base compress) pairCV key mode fuel idx cs hne hle =
          subtreeOutputFuel compress pairCV key mode fuel (idx + base) cs hne hle)
  | _, _, [], hne, _ => absurd rfl hne
  | _, idx, [c], _, _ => by
    refine ⟨?_, fun h => by simp at h⟩
    have ho := chunkOutput_shiftCompress compress base key idx mode c
    have hp : (chunkOutput (shiftCompress base compress) key idx mode c).flags &&& flagParent =
        0#32 := by
      rw [chunkOutput_flags]
      cases c.rest.isEmpty <;> cases mode <;> decide
    simp only [subtreeOutputFuel, Output.chainingValue_eq, shiftCompress, Output.toInput, hp,
      ↓reduceIte, chunkOutput_counter]
    simpa only [Output.toInput, chunkOutput_counter] using congrArg (fun o => compress o.toInput) ho
  | 0, _, _ :: _ :: _, _, hle => absurd hle (by simp)
  | fuel + 1, idx, c₁ :: c₂ :: r, _, hle => by
    have hk_pos : 0 < largestPowerOfTwoLt (c₁ :: c₂ :: r).length :=
      largestPowerOfTwoLt_pos (by simp)
    have hk_lt : largestPowerOfTwoLt (c₁ :: c₂ :: r).length < (c₁ :: c₂ :: r).length :=
      largestPowerOfTwoLt_lt (by simp)
    have hL := (subtreeOutputFuel_shiftCompress compress pairCV base key mode fuel idx
      ((c₁ :: c₂ :: r).take (largestPowerOfTwoLt (c₁ :: c₂ :: r).length))
      (List.ne_nil_of_length_pos (by simp only [List.length_take]; omega))
      (by simp only [List.length_take]; omega)).1
    have hR := (subtreeOutputFuel_shiftCompress compress pairCV base key mode fuel
      (idx + largestPowerOfTwoLt (c₁ :: c₂ :: r).length)
      ((c₁ :: c₂ :: r).drop (largestPowerOfTwoLt (c₁ :: c₂ :: r).length))
      (List.ne_nil_of_length_pos (by simp only [List.length_drop]; omega))
      (by simp only [List.length_drop]; omega)).1
    have hadd : idx + largestPowerOfTwoLt (c₁ :: c₂ :: r).length + base =
        idx + base + largestPowerOfTwoLt (c₁ :: c₂ :: r).length := by omega
    rw [hadd] at hR
    have hout : subtreeOutputFuel (shiftCompress base compress) pairCV key mode (fuel + 1) idx
          (c₁ :: c₂ :: r) (List.cons_ne_nil _ _) hle =
        subtreeOutputFuel compress pairCV key mode (fuel + 1) (idx + base)
          (c₁ :: c₂ :: r) (List.cons_ne_nil _ _) hle := by
      simp only [subtreeOutputFuel, hL, hR]
    refine ⟨?_, fun _ => hout⟩
    have hp : ¬((flagParent ||| mode.flag) &&& flagParent = 0#32) := by cases mode <;> decide
    rw [Output.chainingValue_eq, Output.chainingValue_eq, hout]
    simp only [shiftCompress, Output.toInput, subtreeOutputFuel, parentOutput, hp, ↓reduceIte]

/-- For every subtree of at least two chunks, `subtreeOutput` at offset `base` equals
`treeRootOutput` under `shiftCompress base compress`. -/
theorem subtreeOutput_eq_treeRootOutput_shift {CV Block : Type*}
    (compress : CompressInput CV Block → CV) (pairCV : CV → CV → Block) (base : ℕ)
    (key : CV) (mode : Mode) {cs : List (Chunk Block)} (hne : cs ≠ []) (hge : 2 ≤ cs.length) :
    subtreeOutput compress pairCV key mode base cs hne =
      treeRootOutput (shiftCompress base compress) pairCV key mode cs hne := by
  simpa only [treeRootOutput, subtreeOutput, Nat.zero_add] using
    (subtreeOutputFuel_shiftCompress compress pairCV base key mode cs.length 0 cs hne le_rfl).2
      hge |>.symm

/-- Total option-wrapped `treeRootOutput` returning `none` on empty chunk lists. -/
@[expose] def treeRootOutputOpt {CV Block : Type*} (compress : CompressInput CV Block → CV)
    (pairCV : CV → CV → Block) (key : CV) (mode : Mode) (chunks : List (Chunk Block)) :
    Option (Output CV Block) :=
  if h : chunks ≠ [] then some (treeRootOutput compress pairCV key mode chunks h) else none

/-- Total option-wrapped `subtreeOutput` returning `none` on empty chunk lists. -/
@[expose] def subtreeOutputOpt {CV Block : Type*} (compress : CompressInput CV Block → CV)
    (pairCV : CV → CV → Block) (key : CV) (mode : Mode) (base : ℕ) (chunks : List (Chunk Block)) :
    Option (Output CV Block) :=
  if h : chunks ≠ [] then some (subtreeOutput compress pairCV key mode base chunks h) else none

/-- Total option-wrapped `extractSubtreeCollisionFuel` returning `none` if either list is empty. -/
@[expose] def extractSubtreeCollisionOpt {CV Block : Type*} [DecidableEq CV] [DecidableEq Block]
    (compress : CompressInput CV Block → CV) (pairCV : CV → CV → Block)
    (key₁ key₂ : CV) (mode : Mode) (isRoot : Bool)
    (cs₁ cs₂ : List (Chunk Block)) : Option (CompressInput CV Block × CompressInput CV Block) :=
  if h₁ : cs₁ ≠ [] then
    if h₂ : cs₂ ≠ [] then
      some (extractSubtreeCollisionFuel compress pairCV key₁ key₂ mode
        (cs₁.length + cs₂.length) 0 isRoot cs₁ h₁ cs₂ h₂ le_rfl)
    else none
  else none

/-- Total option-wrapped `extractTreeCollision` returning `none` if either list is empty. -/
@[expose] def extractTreeCollisionOpt {CV Block : Type} [DecidableEq CV] [DecidableEq Block]
    (compress : CompressInput CV Block → CV) (pairCV : CV → CV → Block)
    (q₁ q₂ : TreeQuery CV Block) : Option (CompressInput CV Block × CompressInput CV Block) :=
  if h₁ : q₁.chunks ≠ [] then
    if h₂ : q₂.chunks ≠ [] then
      some (extractTreeCollision compress pairCV q₁.key q₁.mode q₁.chunks h₁
        q₂.key q₂.mode q₂.chunks h₂)
    else none
  else none

/-! ### Polynomial-time certificates for BLAKE3 primitives -/

private local instance : Finite Mode := Finite.of_equiv (Bool × Bool) modeEquivBoolProd.symm

private theorem poly_output_len {α β : Type} {f : α → β} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} (h : ComputableInPolyTime f encIn encOut) :
    ∃ c d : ℕ, ∀ a, (encOut (f a)).length ≤ c * ((encIn a).length + 1) ^ d := by
  obtain ⟨_, e, _, c, hc⟩ := h.exists_degree
  exact ⟨c, e, hc⟩

private theorem encBitVec32_length (bv : BitVec 32) : (encBitVec32 bv).length = 32 := by
  simp only [encBitVec32, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, encBitString_apply,
    List.length_ofFn]

private theorem encCompressInput_length_le {CV Block : Type} {encCV : CV ↪ List Bool}
    {encBlock : Block ↪ List Bool} (inp : CompressInput CV Block) :
    (encCompressInput CV Block encCV encBlock inp).length ≤
      2 * (encCV inp.cv).length + 2 * (encBlock inp.block).length +
        2 * inp.counter + 2 * inp.blockLen + 40 := by
  have hbv := encBitVec32_length inp.flags
  simp only [encCompressInput_apply, encCompressInputFields]
  enc_len

private theorem largestPowerOfTwoLt_fold_eq (n : ℕ) (hn : 2 ≤ n) :
    (List.replicate n ()).foldl (fun acc _ => if 2 * acc < n then 2 * acc else acc) 1 =
      largestPowerOfTwoLt n := by
  have hpow : ∀ k a,
      (List.replicate k ()).foldl (fun acc _ => if 2 * acc < n then 2 * acc else acc) (2 ^ a) =
        2 ^ (a + min k (Nat.log2 (n - 1) - a)) := by
    intro k
    induction k with
    | zero => intro a; simp
    | succ k ih =>
      intro a
      simp only [List.replicate_succ, List.foldl_cons]
      by_cases hlt : 2 * 2 ^ a < n
      · simp only [hlt, ↓reduceIte]
        rw [show 2 * 2 ^ a = 2 ^ (a + 1) by rw [Nat.pow_succ, Nat.mul_comm], ih]
        have ha : a + 1 ≤ Nat.log2 (n - 1) := by
          rw [Nat.log2_eq_log_two]
          exact Nat.le_log_of_pow_le (by decide) (by omega)
        congr 1; omega
      · simp only [hlt, ↓reduceIte]
        rw [ih]
        have ha : Nat.log2 (n - 1) ≤ a := by
          by_contra h
          have h1 : 2 ^ (a + 1) ≤ 2 ^ Nat.log2 (n - 1) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          have h2 : 2 ^ Nat.log2 (n - 1) ≤ n - 1 := Nat.log2_self_le (by omega)
          rw [Nat.pow_succ, Nat.mul_comm] at h1
          omega
        congr 1; omega
  have hlog_le : Nat.log2 (n - 1) ≤ n :=
    (Nat.lt_two_pow_self (n := Nat.log2 (n - 1))).le.trans
      ((Nat.log2_self_le (by omega)).trans (by omega))
  have h0 := hpow n 0
  simp only [Nat.pow_zero, Nat.zero_add, Nat.sub_zero, min_eq_right hlog_le] at h0
  rw [h0, largestPowerOfTwoLt]
  simp only [show ¬(n ≤ 1) by omega, ↓reduceIte]

/-- `largestPowerOfTwoLt` is computable in polynomial time in unary. -/
theorem computableInPolyTime_largestPowerOfTwoLt :
    ComputableInPolyTime largestPowerOfTwoLt encUnary encUnary := by
  let step : ℕ → ℕ → Unit → ℕ := fun n acc _ => if 2 * acc < n then 2 * acc else acc
  have hstep : ComputableInPolyTime (fun p : (ℕ × ℕ) × Unit => step p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encUnit) encUnary := by
    dsimp only [step]
    polytime
  have hfold : ComputableInPolyTime (fun n : ℕ => (List.replicate n ()).foldl (step n) 1)
      encUnary encUnary :=
    ComputableInPolyTime.foldlWith_inv (encA := encUnit) (encL := encList encUnit)
      (encP := encUnary) (encB := encUnary) .id'
      (ComputableInPolyTime.replicate .id' (.const ())) (.const 1) hstep
      (inv := fun n acc => acc ≤ max n 1) (fun _ => Nat.le_max_right _ _)
      (fun n acc _ _ hacc => by dsimp only [step]; split_ifs <;> omega)
      (size := fun n => (encUnary n).length + 1) (by growth_poly) fun n acc hacc => by
        enc_len
  exact (ComputableInPolyTime.ite_decide
    (by polytime : ComputableInPolyTime (fun n : ℕ => decide (n ≤ 1)) encUnary encBool)
    (.const 0) hfold).of_enc_eq fun n => by
      by_cases h : n ≤ 1
      · simp [largestPowerOfTwoLt, h]
      · simp only [h, ↓reduceIte]
        exact congrArg encUnary (largestPowerOfTwoLt_fold_eq n (by omega)).symm

section WithCompress

variable {Param CV Block : Type} {encParam : Param ↪ List Bool}
  {encCV : CV ↪ List Bool} {encBlock : Block ↪ List Bool}
  {compress : Param → CompressInput CV Block → CV} {pairCV : Param → CV → CV → Block}
  {cvBound : Param → ℕ}
  (hCompress : ComputableInPolyTime (fun p : Param × CompressInput CV Block => compress p.1 p.2)
    (encParamCompress encParam encCV encBlock) encCV)
  (hPair : ComputableInPolyTime (fun p : Param × CV × CV => pairCV p.1 p.2.1 p.2.2)
    (encParamPairCV encParam encCV) encBlock)
  (hCVBound : ComputableInPolyTime cvBound encParam encUnary)
  (hCVLen : ∀ d inp, (encCV (compress d inp)).length ≤ cvBound d)

private theorem chunkTail_eq_foldl (c : CompressInput CV Block → CV) (idx : ℕ) (m : Mode)
    (cv : CV) (cur : BlockInput Block) (rest : List (BlockInput Block)) :
    let res := rest.foldl (fun acc next =>
      (c ⟨acc.1, acc.2.block, idx, acc.2.blockLen, m.flag⟩, next)) (cv, cur)
    chunkTail c idx m cv cur rest =
      ⟨res.1, res.2.block, idx, res.2.blockLen, flagChunkEnd ||| m.flag⟩ := by
  induction rest generalizing cv cur with
  | nil => rfl
  | cons next more ih => exact ih _ next

private theorem chunkTraceTail_eq_foldl (c : CompressInput CV Block → CV) (idx ec : ℕ) (m : Mode)
    (ef : BitVec 32) (cv : CV) (cur : BlockInput Block) (rest : List (BlockInput Block))
    (acc : List (CompressInput CV Block)) :
    let r := rest.foldl (fun st next =>
      let inp : CompressInput CV Block := ⟨st.1, st.2.1.block, idx, st.2.1.blockLen, m.flag⟩
      (c inp, next, inp :: st.2.2)) (cv, cur, acc)
    chunkTraceTail c idx ec m ef cv cur rest acc =
      ⟨r.1, r.2.1.block, ec, r.2.1.blockLen, ef⟩ :: r.2.2 := by
  induction rest generalizing cv cur acc with
  | nil => rfl
  | cons next more ih => exact ih _ next _

private def mergeStep (c : CompressInput CV Block → CV) (p : CV → CV → Block)
    (key : CV) (m : Mode) (st : ℕ × CV × List CV) (_ : Unit) : ℕ × CV × List CV :=
  if 0 < st.1 ∧ st.1 % 2 = 0 then
    match st.2.2 with
    | [] => (0, st.2.1, [])
    | leftCV :: rest =>
      (st.1 / 2, (parentOutput p key m leftCV st.2.1).chainingValue c, rest)
  else st

private theorem mergeWhileEven_eq_foldl (c : CompressInput CV Block → CV) (p : CV → CV → Block)
    (key : CV) (m : Mode) :
    ∀ k tot cv stk, stk.length ≤ k →
      let r := (List.replicate k ()).foldl (mergeStep c p key m) (tot, cv, stk)
      r.2.1 :: r.2.2 = mergeWhileEven c p key m tot cv stk
  | 0, tot, cv, stk, hle => by
    obtain rfl : stk = [] := List.eq_nil_of_length_eq_zero (by omega)
    cases tot with
    | zero => rfl
    | succ _ => simp only [List.replicate_zero, List.foldl_nil, mergeWhileEven]; split_ifs <;> rfl
  | k + 1, 0, cv, stk, _ => by
    have hfix : ∀ j, (List.replicate j ()).foldl (mergeStep c p key m) (0, cv, stk) =
        (0, cv, stk) := fun j => by
      induction j with
      | zero => rfl
      | succ j ih => simp only [List.replicate_succ, List.foldl_cons, mergeStep]; simp [ih]
    simp [hfix, mergeWhileEven]
  | k + 1, tot + 1, cv, stk, hle => by
    simp only [List.replicate_succ, List.foldl_cons, mergeStep]
    by_cases hev : (tot + 1) % 2 = 0
    · simp only [Nat.zero_lt_succ, hev, and_self, ↓reduceIte]
      rw [mergeWhileEven.eq_def]
      simp only [hev, ↓reduceIte]
      cases stk with
      | nil =>
        have hfix : ∀ j, (List.replicate j ()).foldl (mergeStep c p key m) (0, cv, []) =
            (0, cv, []) := fun j => by
          induction j with
          | zero => rfl
          | succ j ih => simp only [List.replicate_succ, List.foldl_cons, mergeStep]; simp [ih]
        simp [hfix]
      | cons leftCV rest =>
        simp only [List.length_cons] at hle
        exact mergeWhileEven_eq_foldl c p key m k ((tot + 1) / 2) _ rest (by omega)
    · have hfix : ∀ j, (List.replicate j ()).foldl (mergeStep c p key m) (tot + 1, cv, stk) =
          (tot + 1, cv, stk) := fun j => by
        induction j with
        | zero => rfl
        | succ j ih =>
          simp only [List.replicate_succ, List.foldl_cons, mergeStep, Nat.zero_lt_succ, hev,
            and_false, ↓reduceIte, ih]
      rw [mergeWhileEven.eq_def]
      simp [hev, hfix]

private theorem finalizeStack_eq_foldl (c : CompressInput CV Block → CV) (p : CV → CV → Block)
    (key : CV) (m : Mode) (out : Output CV Block) (stk : List CV) :
    stk.foldl (fun o l => parentOutput p key m l (o.chainingValue c)) out =
      finalizeStack c p key m out stk := by
  induction stk generalizing out with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem streamLoop_eq_foldl (c : CompressInput CV Block → CV) (p : CV → CV → Block)
    (key : CV) (m : Mode) (idx : ℕ) (stk : List CV) (cur : Chunk Block)
    (rest : List (Chunk Block)) :
    let r := rest.foldl (fun st next =>
      (st.1 + 1, mergeWhileEven c p key m (st.1 + 1)
        ((chunkOutput c key st.1 m st.2.2).chainingValue c) st.2.1, next)) (idx, stk, cur)
    finalizeStack c p key m (chunkOutput c key r.1 m r.2.2) r.2.1 =
      streamLoop c p key m idx stk cur rest := by
  induction rest generalizing idx stk cur with
  | nil => rfl
  | cons next more ih => exact ih _ _ next

include hCompress hCVBound hCVLen
open ComputableInPolyTime

omit hCVBound hCVLen in
private theorem chunkOutput_foldl_init_poly :
    ComputableInPolyTime
      (fun p : Param × CV × ℕ × Mode × Chunk Block =>
        match p.2.2.2.2.rest with
        | [] => (p.2.1, p.2.2.2.2.first)
        | next :: _ => (compress p.1 ⟨p.2.1, p.2.2.2.2.first.block, p.2.2.1,
            p.2.2.2.2.first.blockLen, flagChunkStart ||| p.2.2.2.1.flag⟩, next))
      (encProd encParam (encProd encCV (encProd encUnary
        (encProd encMode (encChunk Block encBlock)))))
      (encProd encCV (encBlockInput Block encBlock)) := by
  let encIn := encProd encParam (encProd encCV (encProd encUnary
    (encProd encMode (encChunk Block encBlock))))
  have _ : ComputableInPolyTime (fun m : Mode => flagChunkStart ||| m.flag) encMode encBitVec32 :=
    of_finite _
  have _ := hCompress
  have hhd : ComputableInPolyTime (fun p : Param × CV × ℕ × Mode × Chunk Block =>
      p.2.2.2.2.rest.headD p.2.2.2.2.first) encIn (encBlockInput Block encBlock) :=
    listHeadDWithInput (by polytime) (by polytime)
  exact (ite
    (by polytime : ComputableInPolyTime (fun p : Param × CV × ℕ × Mode × Chunk Block =>
      p.2.2.2.2.rest.isEmpty) encIn encBool)
    (by polytime : ComputableInPolyTime (fun p : Param × CV × ℕ × Mode × Chunk Block =>
      (p.2.1, p.2.2.2.2.first)) encIn (encProd encCV (encBlockInput Block encBlock)))
    ((by polytime : ComputableInPolyTime (fun p : Param × CV × ℕ × Mode × Chunk Block =>
        compress p.1 ⟨p.2.1, p.2.2.2.2.first.block, p.2.2.1, p.2.2.2.2.first.blockLen,
        flagChunkStart ||| p.2.2.2.1.flag⟩) encIn encCV).prod hhd)
    ).of_enc_eq fun p => by cases p.2.2.2.2.rest <;> rfl

private theorem chunkOutput_foldl_poly :
    let step : (Param × ℕ × Mode) → (CV × BlockInput Block) → BlockInput Block →
        (CV × BlockInput Block) :=
      fun par acc next =>
        (compress par.1 ⟨acc.1, acc.2.block, par.2.1, acc.2.blockLen, par.2.2.flag⟩, next)
    ComputableInPolyTime
      (fun p : Param × CV × ℕ × Mode × Chunk Block =>
        match p.2.2.2.2.rest with
        | [] => (p.2.1, p.2.2.2.2.first)
        | next :: more => more.foldl (step (p.1, p.2.2.1, p.2.2.2.1))
            (compress p.1 ⟨p.2.1, p.2.2.2.2.first.block, p.2.2.1,
              p.2.2.2.2.first.blockLen, flagChunkStart ||| p.2.2.2.1.flag⟩, next))
      (encProd encParam (encProd encCV (encProd encUnary
        (encProd encMode (encChunk Block encBlock)))))
      (encProd encCV (encBlockInput Block encBlock)) := by
  intro step
  let encIn := encProd encParam (encProd encCV (encProd encUnary
    (encProd encMode (encChunk Block encBlock))))
  have _ : ComputableInPolyTime Mode.flag encMode encBitVec32 := of_finite _
  have _ := hCompress
  obtain ⟨cB, dB, hBpoly⟩ := poly_output_len hCVBound
  have hstep : ComputableInPolyTime
      (fun q : ((Param × ℕ × Mode) × CV × BlockInput Block) × BlockInput Block =>
        step q.1.1 q.1.2 q.2)
      (encProd (encProd (encProd encParam (encProd encUnary encMode))
        (encProd encCV (encBlockInput Block encBlock))) (encBlockInput Block encBlock))
      (encProd encCV (encBlockInput Block encBlock)) := by
    dsimp only [step]
    polytime
  exact (foldlWith_inv
    (par := fun p : Param × CV × ℕ × Mode × Chunk Block => (p.1, p.2.2.1, p.2.2.2.1))
    (list := fun p : Param × CV × ℕ × Mode × Chunk Block => p.2.2.2.2.rest.tail)
    (by polytime) (by polytime) (chunkOutput_foldl_init_poly hCompress) hstep
    (inv := fun p acc => (encCV acc.1).length ≤ max (encCV p.2.1).length (cvBound p.1) ∧
      (acc.2 = p.2.2.2.2.first ∨ acc.2 ∈ p.2.2.2.2.rest))
    (fun p => by
      cases p.2.2.2.2.rest
      · exact ⟨Nat.le_max_left _ _, Or.inl rfl⟩
      · exact ⟨(hCVLen p.1 _).trans (Nat.le_max_right _ _), Or.inr List.mem_cons_self⟩)
    (fun p _ _ ha _ =>
      ⟨(hCVLen p.1 _).trans (Nat.le_max_right _ _), Or.inr (List.mem_of_mem_tail ha)⟩)
    (size := fun p =>
      2 * ((encIn p).length + cB * ((encIn p).length + 1) ^ dB) + (encIn p).length + 2)
    (by growth_poly) fun ⟨d, key, idx, mode, ⟨first, rest⟩⟩ ⟨cv, cur⟩ ⟨h1, h2⟩ => by
      dsimp only at h1 h2
      have hcb : cvBound d ≤ cB * ((encIn (d, key, idx, mode, ⟨first, rest⟩)).length + 1) ^ dB :=
        (by simpa only [encUnary_apply, List.length_replicate] using hBpoly d :
          cvBound d ≤ cB * ((encParam d).length + 1) ^ dB).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by enc_len [encIn]) _))
      have hb1 : (encCV cv).length ≤
          (encIn (d, key, idx, mode, ⟨first, rest⟩)).length +
          cB * ((encIn (d, key, idx, mode, ⟨first, rest⟩)).length + 1) ^ dB := by
        have : (encCV key).length ≤ (encIn (d, key, idx, mode, ⟨first, rest⟩)).length := by
          enc_len [encIn]
        omega
      have hb2 : (encBlockInput Block encBlock cur).length ≤
          (encIn (d, key, idx, mode, ⟨first, rest⟩)).length := by
        rcases h2 with rfl | hm
        · enc_len [encIn, encChunk_apply, encChunkFields]
        · exact (length_mem_le_length_encList (encBlockInput Block encBlock) hm).trans
            (by enc_len [encIn, encChunk_apply, encChunkFields])
      enc_len).of_enc_eq fun p => by cases p.2.2.2.2.rest <;> rfl

/-- Polynomial-time certificate for `chunkOutput`. -/
theorem computableInPolyTime_chunkOutput :
    ComputableInPolyTime
      (fun p : Param × CV × ℕ × Mode × Chunk Block =>
        chunkOutput (compress p.1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encProd encParam (encProd encCV (encProd encUnary
        (encProd encMode (encChunk Block encBlock)))))
      (encOutput CV Block encCV encBlock) := by
  let Inp := Param × CV × ℕ × Mode × Chunk Block
  let encIn : Inp ↪ List Bool := encProd encParam (encProd encCV (encProd encUnary
    (encProd encMode (encChunk Block encBlock))))
  have _ : ComputableInPolyTime (fun m : Mode => flagChunkStart ||| flagChunkEnd ||| m.flag)
      encMode encBitVec32 := ComputableInPolyTime.of_finite _
  have _ : ComputableInPolyTime (fun m : Mode => flagChunkEnd ||| m.flag) encMode encBitVec32 :=
    ComputableInPolyTime.of_finite _
  have _ := chunkOutput_foldl_poly hCompress hCVBound hCVLen
  have _ : ComputableInPolyTime (fun p : Inp =>
      (if p.2.2.2.2.rest.isEmpty then flagChunkStart ||| flagChunkEnd else flagChunkEnd) |||
        p.2.2.2.1.flag) encIn encBitVec32 :=
    (ComputableInPolyTime.ite
      (by polytime : ComputableInPolyTime (fun p : Inp => p.2.2.2.2.rest.isEmpty) encIn encBool)
      (by polytime : ComputableInPolyTime (fun p : Inp =>
        flagChunkStart ||| flagChunkEnd ||| p.2.2.2.1.flag) encIn encBitVec32)
      (by polytime : ComputableInPolyTime (fun p : Inp =>
        flagChunkEnd ||| p.2.2.2.1.flag) encIn encBitVec32)
      ).of_enc_eq fun p => by cases p.2.2.2.2.rest <;> rfl
  exact (by polytime : ComputableInPolyTime (fun p : Inp =>
      let res := match p.2.2.2.2.rest with
        | [] => (p.2.1, p.2.2.2.2.first)
        | next :: more => more.foldl (fun acc next =>
            (compress p.1 ⟨acc.1, acc.2.block, p.2.2.1, acc.2.blockLen, p.2.2.2.1.flag⟩, next))
            (compress p.1 ⟨p.2.1, p.2.2.2.2.first.block, p.2.2.1,
              p.2.2.2.2.first.blockLen, flagChunkStart ||| p.2.2.2.1.flag⟩, next)
      (⟨res.1, res.2.block, p.2.2.1, res.2.blockLen,
        (if p.2.2.2.2.rest.isEmpty then flagChunkStart ||| flagChunkEnd else flagChunkEnd) |||
          p.2.2.2.1.flag⟩ : Output CV Block)) encIn (encOutput CV Block encCV encBlock)
    ).of_enc_eq fun ⟨d, key, idx, mode, ⟨first, rest⟩⟩ => by
      cases rest with
      | nil => rfl
      | cons next more =>
        simpa only [chunkOutput, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] using
          congrArg (encOutput CV Block encCV encBlock)
            (chunkTail_eq_foldl (compress d) idx mode _ next more)

omit hCVBound hCVLen in
private theorem chunkTrace_init_poly :
    ComputableInPolyTime
      (fun p : Param × CV × ℕ × Mode × Bool × Chunk Block =>
        match p.2.2.2.2.2.rest with
        | [] => (p.2.1, p.2.2.2.2.2.first, ([] : List (CompressInput CV Block)))
        | next :: _ =>
          let inp₀ : CompressInput CV Block := ⟨p.2.1, p.2.2.2.2.2.first.block, p.2.2.1,
            p.2.2.2.2.2.first.blockLen, flagChunkStart ||| p.2.2.2.1.flag⟩
          (compress p.1 inp₀, next, [inp₀]))
      (encProd encParam (encProd encCV (encProd encUnary
        (encProd encMode (encProd encBool (encChunk Block encBlock))))))
      (encProd encCV (encProd (encBlockInput Block encBlock)
        (encList (encCompressInput CV Block encCV encBlock)))) := by
  let Inp := Param × CV × ℕ × Mode × Bool × Chunk Block
  let encIn : Inp ↪ List Bool := encProd encParam (encProd encCV (encProd encUnary
    (encProd encMode (encProd encBool (encChunk Block encBlock)))))
  have _ : ComputableInPolyTime (fun m : Mode => flagChunkStart ||| m.flag) encMode encBitVec32 :=
    ComputableInPolyTime.of_finite _
  have _ := hCompress
  have _ : ComputableInPolyTime (fun p : Inp => p.2.2.2.2.2.rest.headD p.2.2.2.2.2.first)
      encIn (encBlockInput Block encBlock) :=
    ComputableInPolyTime.listHeadDWithInput (by polytime) (by polytime)
  let encOut := encProd encCV (encProd (encBlockInput Block encBlock)
    (encList (encCompressInput CV Block encCV encBlock)))
  exact (ComputableInPolyTime.ite
    (by polytime : ComputableInPolyTime (fun p : Inp => p.2.2.2.2.2.rest.isEmpty) encIn encBool)
    (by polytime : ComputableInPolyTime (fun p : Inp =>
      (p.2.1, p.2.2.2.2.2.first, ([] : List (CompressInput CV Block)))) encIn encOut)
    (by polytime : ComputableInPolyTime (fun p : Inp =>
      let inp₀ : CompressInput CV Block := ⟨p.2.1, p.2.2.2.2.2.first.block, p.2.2.1,
        p.2.2.2.2.2.first.blockLen, flagChunkStart ||| p.2.2.2.1.flag⟩
      (compress p.1 inp₀, p.2.2.2.2.2.rest.headD p.2.2.2.2.2.first, [inp₀])) encIn encOut)
    ).of_enc_eq fun p => by cases p.2.2.2.2.2.rest <;> rfl

omit hCompress hCVBound hCVLen in
private theorem chunkTrace_foldl_step_len
    {d : Param} {key : CV} {idx : ℕ} {mode : Mode} {isRoot : Bool} {chunk : Chunk Block}
    {cv : CV} {cur : BlockInput Block} {cB dB : ℕ}
    (hcb : cvBound d ≤ cB * ((encProd encParam (encProd encCV (encProd encUnary
      (encProd encMode (encProd encBool (encChunk Block encBlock)))))
      (d, key, idx, mode, isRoot, chunk)).length + 1) ^ dB)
    (hcv : (encCV cv).length ≤ max (encCV key).length (cvBound d))
    (hcur : cur = chunk.first ∨ cur ∈ chunk.rest) :
    let len := (encProd encParam (encProd encCV (encProd encUnary
      (encProd encMode (encProd encBool (encChunk Block encBlock)))))
      (d, key, idx, mode, isRoot, chunk)).length
    (encCompressInput CV Block encCV encBlock
      ⟨cv, cur.block, idx, cur.blockLen, mode.flag⟩).length ≤
      2 * (len + cB * (len + 1) ^ dB) + 6 * len + 40 := by
  intro len
  rcases chunk with ⟨first, rest⟩
  rcases cur with ⟨blk, blen⟩
  have hle := encCompressInput_length_le (encCV := encCV) (encBlock := encBlock)
    ⟨cv, blk, idx, blen, mode.flag⟩
  have hcurLen : (encBlockInput Block encBlock ⟨blk, blen⟩).length ≤ len := by
    rcases hcur with hcur | hm
    · rw [hcur]; enc_len [len, encChunk_apply, encChunkFields]
    · exact (length_mem_le_length_encList (encBlockInput Block encBlock) hm).trans
        (by enc_len [len, encChunk_apply, encChunkFields])
  have : (encCV key).length ≤ len := by enc_len [len]
  have : (encBlock blk).length ≤ (encBlockInput Block encBlock ⟨blk, blen⟩).length := by
    enc_len [encBlockInput_apply, encBlockInputFields]
  have : blen ≤ (encBlockInput Block encBlock ⟨blk, blen⟩).length := by
    enc_len [encBlockInput_apply, encBlockInputFields]
  have : idx ≤ len := by enc_len [len]
  dsimp only [len] at hle hcb hcurLen ⊢
  omega

omit hCompress hCVBound hCVLen in
private theorem chunkTrace_foldl_first_len {cB dB : ℕ}
    (d : Param) (key : CV) (idx : ℕ) (mode : Mode) (isRoot : Bool)
    (fblk : Block) (fblen : ℕ) (a : BlockInput Block) (r : List (BlockInput Block)) :
    let encIn := encProd encParam (encProd encCV (encProd encUnary
      (encProd encMode (encProd encBool (encChunk Block encBlock)))))
    let n := (encIn (d, key, idx, mode, isRoot, ⟨⟨fblk, fblen⟩, a :: r⟩)).length
    (encCompressInput CV Block encCV encBlock
      ⟨key, fblk, idx, fblen, flagChunkStart ||| mode.flag⟩).length ≤
      2 * (n + cB * (n + 1) ^ dB) + 6 * n + 40 := by
  intro encIn n
  have hle := encCompressInput_length_le (encCV := encCV) (encBlock := encBlock)
    ⟨key, fblk, idx, fblen, flagChunkStart ||| mode.flag⟩
  have : (encCV key).length ≤ n := by enc_len [n, encIn]
  have : (encBlock fblk).length ≤ n := by
    enc_len [n, encIn, encChunk_apply, encChunkFields, encBlockInput_apply, encBlockInputFields]
  have : idx ≤ n := by enc_len [n, encIn]
  have : fblen ≤ n := by
    enc_len [n, encIn, encChunk_apply, encChunkFields, encBlockInput_apply, encBlockInputFields]
  dsimp only at hle; omega

omit hCompress hCVBound hCVLen in
private theorem chunkTrace_foldl_size_bound {cB dB : ℕ}
    {d : Param} {key : CV} {idx : ℕ} {mode : Mode} {isRoot : Bool}
    {first : BlockInput Block} {rest pre : List (BlockInput Block)}
    {cv : CV} {cur : BlockInput Block} {tr : List (CompressInput CV Block)}
    (hpre : pre <+: rest.tail)
    (hcb' : cvBound d ≤ cB * ((encProd encParam (encProd encCV (encProd encUnary
      (encProd encMode (encProd encBool (encChunk Block encBlock)))))
      (d, key, idx, mode, isRoot, ⟨first, rest⟩)).length + 1) ^ dB)
    (hcv : (encCV cv).length ≤ max (encCV key).length (cvBound d))
    (hcur : cur = first ∨ cur ∈ rest) (hlen : tr.length ≤ pre.length + 1)
    (hall : ∀ inp ∈ tr, (encCompressInput CV Block encCV encBlock inp).length ≤
      2 * ((encProd encParam (encProd encCV (encProd encUnary
        (encProd encMode (encProd encBool (encChunk Block encBlock)))))
        (d, key, idx, mode, isRoot, ⟨first, rest⟩)).length +
        cB * ((encProd encParam (encProd encCV (encProd encUnary
          (encProd encMode (encProd encBool (encChunk Block encBlock)))))
          (d, key, idx, mode, isRoot, ⟨first, rest⟩)).length + 1) ^ dB) +
        6 * (encProd encParam (encProd encCV (encProd encUnary
          (encProd encMode (encProd encBool (encChunk Block encBlock)))))
          (d, key, idx, mode, isRoot, ⟨first, rest⟩)).length + 40) :
    let encIn := encProd encParam (encProd encCV (encProd encUnary
      (encProd encMode (encProd encBool (encChunk Block encBlock)))))
    let n := (encIn (d, key, idx, mode, isRoot, ⟨first, rest⟩)).length
    let eB := 2 * (n + cB * (n + 1) ^ dB) + 6 * n + 40
    (encProd encCV (encProd (encBlockInput Block encBlock)
      (encList (encCompressInput CV Block encCV encBlock))) (cv, cur, tr)).length ≤
      2 * (n + cB * (n + 1) ^ dB) + 2 * n + (n + 1) * (2 * eB + 1) + 8 := by
  intro encIn n eB
  have hcv' : (encCV cv).length ≤ n + cB * (n + 1) ^ dB := by
    have : (encCV key).length ≤ n := by enc_len [n, encIn]
    dsimp only [n, encIn] at this ⊢
    omega
  have hcurLen : (encBlockInput Block encBlock cur).length ≤ n := by
    rcases hcur with rfl | hm
    · enc_len [n, encIn, encChunk_apply, encChunkFields]
    · exact (length_mem_le_length_encList (encBlockInput Block encBlock) hm).trans
        (by enc_len [n, encIn, encChunk_apply, encChunkFields])
  have hpreLen : pre.length ≤ n :=
    ((List.IsPrefix.length_le hpre).trans (by simp)).trans
      ((length_le_length_encList (encBlockInput Block encBlock) rest).trans
        (by enc_len [n, encIn, encChunk_apply, encChunkFields]))
  have hlistLen := length_encList_le_mul (encCompressInput CV Block encCV encBlock)
    (by omega : tr.length ≤ n + 1) hall
  dsimp only [eB, n, encIn] at hcv' hcurLen hpreLen hlistLen ⊢
  rw [length_encProd, length_encProd]
  dsimp only
  omega

private theorem chunkTrace_foldl_poly :
    let step : (Param × ℕ × Mode) → (CV × BlockInput Block × List (CompressInput CV Block)) →
        BlockInput Block → (CV × BlockInput Block × List (CompressInput CV Block)) :=
      fun par acc next =>
        let inp : CompressInput CV Block :=
          ⟨acc.1, acc.2.1.block, par.2.1, acc.2.1.blockLen, par.2.2.flag⟩
        (compress par.1 inp, next, inp :: acc.2.2)
    ComputableInPolyTime
      (fun p : Param × CV × ℕ × Mode × Bool × Chunk Block =>
        match p.2.2.2.2.2.rest with
        | [] => (p.2.1, p.2.2.2.2.2.first, ([] : List (CompressInput CV Block)))
        | next :: more =>
          let inp₀ : CompressInput CV Block := ⟨p.2.1, p.2.2.2.2.2.first.block, p.2.2.1,
            p.2.2.2.2.2.first.blockLen, flagChunkStart ||| p.2.2.2.1.flag⟩
          more.foldl (step (p.1, p.2.2.1, p.2.2.2.1)) (compress p.1 inp₀, next, [inp₀]))
      (encProd encParam (encProd encCV (encProd encUnary
        (encProd encMode (encProd encBool (encChunk Block encBlock))))))
      (encProd encCV (encProd (encBlockInput Block encBlock)
        (encList (encCompressInput CV Block encCV encBlock)))) := by
  intro step
  let encIn := encProd encParam (encProd encCV (encProd encUnary
    (encProd encMode (encProd encBool (encChunk Block encBlock)))))
  have _ : ComputableInPolyTime Mode.flag encMode encBitVec32 := of_finite _
  have _ := hCompress
  obtain ⟨cB, dB, hBpoly⟩ := poly_output_len hCVBound
  let elemB (p : Param × CV × ℕ × Mode × Bool × Chunk Block) : ℕ :=
    2 * ((encIn p).length + cB * ((encIn p).length + 1) ^ dB) + 6 * (encIn p).length + 40
  have hcb (p : Param × CV × ℕ × Mode × Bool × Chunk Block) :
      cvBound p.1 ≤ cB * ((encIn p).length + 1) ^ dB := by
    rcases p with ⟨d, key, idx, mode, isRoot, chunk⟩
    exact (by simpa only [encUnary_apply, List.length_replicate] using hBpoly d :
      cvBound d ≤ cB * ((encParam d).length + 1) ^ dB).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by enc_len [encIn]) _))
  have hstep : ComputableInPolyTime
      (fun q : ((Param × ℕ × Mode) × CV × BlockInput Block × List (CompressInput CV Block)) ×
          BlockInput Block => step q.1.1 q.1.2 q.2)
      (encProd (encProd (encProd encParam (encProd encUnary encMode))
        (encProd encCV (encProd (encBlockInput Block encBlock)
          (encList (encCompressInput CV Block encCV encBlock)))))
        (encBlockInput Block encBlock))
      (encProd encCV (encProd (encBlockInput Block encBlock)
        (encList (encCompressInput CV Block encCV encBlock)))) := by
    dsimp only [step]; polytime
  exact ((foldlWith_spec
    (par := fun p : Param × CV × ℕ × Mode × Bool × Chunk Block => (p.1, p.2.2.1, p.2.2.2.1))
    (list := fun p : Param × CV × ℕ × Mode × Bool × Chunk Block => p.2.2.2.2.2.rest.tail)
    (by polytime) (by polytime) (chunkTrace_init_poly hCompress) hstep
    (invariant := fun p pre acc =>
      (encCV acc.1).length ≤ max (encCV p.2.1).length (cvBound p.1) ∧
      (acc.2.1 = p.2.2.2.2.2.first ∨ acc.2.1 ∈ p.2.2.2.2.2.rest) ∧
      acc.2.2.length ≤ pre.length + 1 ∧
      ∀ inp ∈ acc.2.2, (encCompressInput CV Block encCV encBlock inp).length ≤ elemB p)
    (fun ⟨d, key, idx, mode, isRoot, ⟨⟨fblk, fblen⟩, rest⟩⟩ => by
      cases rest with
      | nil => exact ⟨Nat.le_max_left _ _, Or.inl rfl, by simp, fun _ h => by simp at h⟩
      | cons a r =>
        refine ⟨(hCVLen d _).trans (Nat.le_max_right _ _), Or.inr List.mem_cons_self, by simp,
          fun inp hinp => ?_⟩
        simp only [List.mem_singleton] at hinp; subst hinp
        exact chunkTrace_foldl_first_len d key idx mode isRoot fblk fblen a r)
    (fun p pre acc a hpre ⟨hcv, hcur, hlen, hall⟩ => by
      dsimp only [step]
      refine ⟨(hCVLen p.1 _).trans (Nat.le_max_right _ _),
        Or.inr (List.mem_of_mem_tail (hpre.subset (by simp))), by simp; omega, fun inp hinp => ?_⟩
      rcases List.mem_cons.mp hinp with rfl | htail
      · exact chunkTrace_foldl_step_len (hcb p) hcv hcur
      · exact hall inp htail)
    (size := fun p => 2 * ((encIn p).length + cB * ((encIn p).length + 1) ^ dB) +
      2 * (encIn p).length + ((encIn p).length + 1) * (2 * elemB p + 1) + 8)
    (by dsimp only [elemB]; growth_poly)
    fun ⟨d, key, idx, mode, isRoot, ⟨first, rest⟩⟩ pre ⟨cv, cur, tr⟩ hpre
      ⟨hcv, hcur, hlen, hall⟩ => by
      dsimp only at hpre hcv hcur hlen hall
      exact chunkTrace_foldl_size_bound hpre (hcb (d, key, idx, mode, isRoot, ⟨first, rest⟩))
        hcv hcur hlen hall).1).of_enc_eq
    fun p => by cases p.2.2.2.2.2.rest <;> rfl

/-- Polynomial-time certificate for `chunkTrace`. -/
theorem computableInPolyTime_chunkTrace :
    ComputableInPolyTime
      (fun p : Param × CV × ℕ × Mode × Bool × Chunk Block =>
        chunkTrace (compress p.1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (encProd encParam (encProd encCV (encProd encUnary
        (encProd encMode (encProd encBool (encChunk Block encBlock))))))
      (encList (encCompressInput CV Block encCV encBlock)) := by
  let Inp := Param × CV × ℕ × Mode × Bool × Chunk Block
  let encIn : Inp ↪ List Bool := encProd encParam (encProd encCV (encProd encUnary
    (encProd encMode (encProd encBool (encChunk Block encBlock)))))
  have _ : ComputableInPolyTime (fun q : Mode × Bool =>
      flagChunkEnd ||| q.1.flag ||| (if q.2 then flagRoot else 0#32))
      (encProd encMode encBool) encBitVec32 := ComputableInPolyTime.of_finite _
  have _ : ComputableInPolyTime (fun q : Mode × Bool =>
      flagChunkStart ||| (flagChunkEnd ||| q.1.flag ||| (if q.2 then flagRoot else 0#32)))
      (encProd encMode encBool) encBitVec32 := ComputableInPolyTime.of_finite _
  have _ := chunkTrace_foldl_poly hCompress hCVBound hCVLen
  have _ : ComputableInPolyTime (fun p : Inp =>
      let ef := flagChunkEnd ||| p.2.2.2.1.flag ||| (if p.2.2.2.2.1 then flagRoot else 0#32)
      if p.2.2.2.2.2.rest.isEmpty then flagChunkStart ||| ef else ef) encIn encBitVec32 :=
    (ComputableInPolyTime.ite
      (by polytime : ComputableInPolyTime (fun p : Inp => p.2.2.2.2.2.rest.isEmpty) encIn encBool)
      (by polytime : ComputableInPolyTime (fun p : Inp => flagChunkStart |||
        (flagChunkEnd ||| p.2.2.2.1.flag ||| (if p.2.2.2.2.1 then flagRoot else 0#32)))
        encIn encBitVec32)
      (by polytime : ComputableInPolyTime (fun p : Inp =>
        flagChunkEnd ||| p.2.2.2.1.flag ||| (if p.2.2.2.2.1 then flagRoot else 0#32))
        encIn encBitVec32)
      ).of_enc_eq fun p => by cases p.2.2.2.2.2.rest <;> rfl
  exact (by polytime : ComputableInPolyTime (fun p : Inp =>
      let r := match p.2.2.2.2.2.rest with
        | [] => (p.2.1, p.2.2.2.2.2.first, ([] : List (CompressInput CV Block)))
        | next :: more =>
          let inp₀ : CompressInput CV Block := ⟨p.2.1, p.2.2.2.2.2.first.block, p.2.2.1,
            p.2.2.2.2.2.first.blockLen, flagChunkStart ||| p.2.2.2.1.flag⟩
          more.foldl (fun acc next =>
            let inp : CompressInput CV Block :=
              ⟨acc.1, acc.2.1.block, p.2.2.1, acc.2.1.blockLen, p.2.2.2.1.flag⟩
            (compress p.1 inp, next, inp :: acc.2.2)) (compress p.1 inp₀, next, [inp₀])
      let ec := if p.2.2.2.2.1 then 0 else p.2.2.1
      let ef := flagChunkEnd ||| p.2.2.2.1.flag ||| (if p.2.2.2.2.1 then flagRoot else 0#32)
      let fl := if p.2.2.2.2.2.rest.isEmpty then flagChunkStart ||| ef else ef
      (⟨r.1, r.2.1.block, ec, r.2.1.blockLen, fl⟩ : CompressInput CV Block) :: r.2.2)
      encIn (encList (encCompressInput CV Block encCV encBlock))
    ).of_enc_eq fun ⟨d, key, idx, mode, isRoot, ⟨first, rest⟩⟩ => by
      cases rest with
      | nil => rfl
      | cons next more =>
        simpa only [chunkTrace, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] using
          congrArg (encList (encCompressInput CV Block encCV encBlock))
            (chunkTraceTail_eq_foldl (compress d) idx _ mode _ _ next more _)

include hPair

omit hCVBound hCVLen in
private theorem computableInPolyTime_mergeStep :
    ComputableInPolyTime
      (fun q : ((Param × CV × Mode) × (ℕ × CV × List CV)) × Unit =>
        mergeStep (compress q.1.1.1) (pairCV q.1.1.1) q.1.1.2.1 q.1.1.2.2 q.1.2 q.2)
      (encProd (encProd (encProd encParam (encProd encCV encMode))
        (encProd encUnary (encProd encCV (encList encCV)))) encUnit)
      (encProd encUnary (encProd encCV (encList encCV))) := by
  let encQ := encProd (encProd (encProd encParam (encProd encCV encMode))
    (encProd encUnary (encProd encCV (encList encCV)))) encUnit
  have _ := hCompress
  have _ := hPair
  have _ : ComputableInPolyTime (fun m : Mode => flagParent ||| m.flag) encMode encBitVec32 :=
    ComputableInPolyTime.of_finite _
  have _ := ComputableInPolyTime.unary_div'
    (by polytime : ComputableInPolyTime
      (fun q : ((Param × CV × Mode) × (ℕ × CV × List CV)) × Unit => q.1.2.1) encQ encUnary)
    (.const 2)
  have _ := ComputableInPolyTime.unary_mod'
    (by polytime : ComputableInPolyTime
      (fun q : ((Param × CV × Mode) × (ℕ × CV × List CV)) × Unit => q.1.2.1) encQ encUnary)
    (.const 2)
  have _ : ComputableInPolyTime
      (fun q : ((Param × CV × Mode) × (ℕ × CV × List CV)) × Unit => q.1.2.2.2.headD q.1.2.2.1)
      encQ encCV :=
    ComputableInPolyTime.listHeadDWithInput (by polytime) (by polytime)
  have hbr : ComputableInPolyTime
      (fun q : ((Param × CV × Mode) × (ℕ × CV × List CV)) × Unit =>
        if q.1.2.2.2.isEmpty then ((0 : ℕ), q.1.2.2.1, ([] : List CV))
        else (q.1.2.1 / 2, compress q.1.1.1 ⟨q.1.1.2.1,
          pairCV q.1.1.1 (q.1.2.2.2.headD q.1.2.2.1) q.1.2.2.1, 0, 64,
          flagParent ||| q.1.1.2.2.flag⟩, q.1.2.2.2.tail))
      encQ (encProd encUnary (encProd encCV (encList encCV))) :=
    ComputableInPolyTime.ite
      (by polytime : ComputableInPolyTime
        (fun q : ((Param × CV × Mode) × (ℕ × CV × List CV)) × Unit => q.1.2.2.2.isEmpty)
        encQ encBool)
      (by polytime) (by polytime)
  exact (ComputableInPolyTime.ite_decide
    (by polytime : ComputableInPolyTime
      (fun q : ((Param × CV × Mode) × (ℕ × CV × List CV)) × Unit =>
        decide (0 < q.1.2.1 ∧ q.1.2.1 % 2 = 0)) encQ encBool)
    hbr ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))).of_enc_eq fun q => by
    dsimp only [mergeStep, parentOutput, Output.chainingValue, Output.toInput]
    by_cases h1 : 0 < q.1.2.1 ∧ q.1.2.1 % 2 = 0
    · cases hs : q.1.2.2.2 <;> simp [h1]
    · simp [h1]

omit hCompress hPair hCVBound in
private theorem mergeStep_inv (p : Param × CV × Mode × ℕ × CV × List CV) (st : ℕ × CV × List CV)
    (h1 : st.1 ≤ p.2.2.2.1)
    (h2 : (encCV st.2.1).length ≤ max (encCV p.2.2.2.2.1).length (cvBound p.1))
    (h3 : (encList encCV st.2.2).length ≤ (encList encCV p.2.2.2.2.2).length) :
    let st' := mergeStep (compress p.1) (pairCV p.1) p.2.1 p.2.2.1 st ()
    st'.1 ≤ p.2.2.2.1 ∧
      (encCV st'.2.1).length ≤ max (encCV p.2.2.2.2.1).length (cvBound p.1) ∧
      (encList encCV st'.2.2).length ≤ (encList encCV p.2.2.2.2.2).length := by
  dsimp only [mergeStep]
  split_ifs
  · cases hs : st.2.2 with
    | nil => exact ⟨Nat.zero_le _, h2, by simp [hs] at h3 ⊢⟩
    | cons l r =>
      have hsub : (encList encCV r).length ≤ (encList encCV (l :: r)).length := by enc_len
      exact ⟨(Nat.div_le_self _ _).trans h1, (hCVLen p.1 _).trans (Nat.le_max_right _ _),
        hsub.trans (hs ▸ h3)⟩
  · exact ⟨h1, h2, h3⟩

/-- Polynomial-time certificate for `mergeWhileEven`. -/
theorem computableInPolyTime_mergeWhileEven :
    ComputableInPolyTime
      (fun p : Param × CV × Mode × ℕ × CV × List CV =>
        mergeWhileEven (compress p.1) (pairCV p.1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
          p.2.2.2.2.2)
      (encProd encParam (encProd encCV (encProd encMode
        (encProd encUnary (encProd encCV (encList encCV))))))
      (encList encCV) := by
  let encIn := encProd encParam (encProd encCV (encProd encMode
    (encProd encUnary (encProd encCV (encList encCV)))))
  obtain ⟨cB, dB, hBpoly⟩ := poly_output_len hCVBound
  have hpar : ComputableInPolyTime (fun p : Param × CV × Mode × ℕ × CV × List CV =>
      (p.1, p.2.1, p.2.2.1)) encIn (encProd encParam (encProd encCV encMode)) :=
    (fst _ _).prod (((fst _ _).comp (snd _ _)).prod ((fst _ _).comp ((snd _ _).comp (snd _ _))))
  have hinit : ComputableInPolyTime (fun p : Param × CV × Mode × ℕ × CV × List CV =>
      (p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2))
      encIn (encProd encUnary (encProd encCV (encList encCV))) :=
    (snd _ _).comp ((snd _ _).comp (snd _ _))
  have hlen : ComputableInPolyTime (fun p : Param × CV × Mode × ℕ × CV × List CV =>
      p.2.2.2.2.2.length) encIn encUnary :=
    (length_list encCV).comp ((snd _ _).comp ((snd _ _).comp hinit))
  have hfold : ComputableInPolyTime (fun p : Param × CV × Mode × ℕ × CV × List CV =>
      (List.replicate p.2.2.2.2.2.length ()).foldl
        (mergeStep (compress p.1) (pairCV p.1) p.2.1 p.2.2.1)
        (p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2)) encIn
      (encProd encUnary (encProd encCV (encList encCV))) :=
    foldlWith_inv (encA := encUnit) (encL := encList encUnit)
      (par := fun p : Param × CV × Mode × ℕ × CV × List CV => (p.1, p.2.1, p.2.2.1))
      (list := fun p : Param × CV × Mode × ℕ × CV × List CV => List.replicate p.2.2.2.2.2.length ())
      (step := fun (par : Param × CV × Mode) (st : ℕ × CV × List CV) (_ : Unit) =>
        mergeStep (compress par.1) (pairCV par.1) par.2.1 par.2.2 st ())
      (init := fun p : Param × CV × Mode × ℕ × CV × List CV =>
        (p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2))
      hpar (replicate hlen (const ())) hinit (computableInPolyTime_mergeStep hCompress hPair)
      (inv := fun p st => st.1 ≤ p.2.2.2.1 ∧
        (encCV st.2.1).length ≤ max (encCV p.2.2.2.2.1).length (cvBound p.1) ∧
        (encList encCV st.2.2).length ≤ (encList encCV p.2.2.2.2.2).length)
      (fun _ => ⟨le_rfl, Nat.le_max_left _ _, le_rfl⟩)
      (fun p st _ _ ⟨h1, h2, h3⟩ => mergeStep_inv (pairCV := pairCV) hCVLen p st h1 h2 h3)
      (size := fun p => 2 * (encIn p).length + 2 * ((encIn p).length +
        cB * ((encIn p).length + 1) ^ dB) + (encIn p).length + 6) (by growth_poly)
      fun ⟨d, key, mode, tot, cv0, stk0⟩ ⟨s1, s2, s3⟩ ⟨h1, h2, h3⟩ => by
        dsimp only at h1 h2 h3
        have hcb : cvBound d ≤ cB * ((encIn (d, key, mode, tot, cv0, stk0)).length + 1) ^ dB :=
          (by simpa only [encUnary_apply, List.length_replicate] using hBpoly d :
            cvBound d ≤ cB * ((encParam d).length + 1) ^ dB).trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by enc_len [encIn]) _))
        have : s1 ≤ (encIn (d, key, mode, tot, cv0, stk0)).length := h1.trans (by enc_len [encIn])
        have : (encCV s2).length ≤ (encIn (d, key, mode, tot, cv0, stk0)).length +
            cB * ((encIn (d, key, mode, tot, cv0, stk0)).length + 1) ^ dB := by
          have : (encCV cv0).length ≤ (encIn (d, key, mode, tot, cv0, stk0)).length := by
            enc_len [encIn]
          omega
        have : (encList encCV s3).length ≤ (encIn (d, key, mode, tot, cv0, stk0)).length :=
          h3.trans (by enc_len [encIn])
        enc_len
  exact ((cons encCV).comp
    (((fst _ _).comp ((snd _ _).comp hfold)).prod
      ((snd _ _).comp ((snd _ _).comp hfold)))).of_enc_eq fun p =>
    congrArg (encList encCV)
      (mergeWhileEven_eq_foldl (compress p.1) (pairCV p.1) p.2.1 p.2.2.1 _ p.2.2.2.1
        p.2.2.2.2.1 p.2.2.2.2.2 le_rfl).symm

omit hCVBound hCVLen in
private theorem finalizeStack_step_poly :
    ComputableInPolyTime
      (fun q : ((Param × CV × Mode) × Output CV Block) × CV =>
        parentOutput (pairCV q.1.1.1) q.1.1.2.1 q.1.1.2.2 q.2
          (q.1.2.chainingValue (compress q.1.1.1)))
      (encProd (encProd (encProd encParam (encProd encCV encMode))
        (encOutput CV Block encCV encBlock)) encCV) (encOutput CV Block encCV encBlock) := by
  have _ := hCompress
  have _ := hPair
  have _ : ComputableInPolyTime (fun m : Mode => flagParent ||| m.flag) encMode encBitVec32 :=
    of_finite _
  dsimp only [parentOutput, Output.chainingValue, Output.toInput]
  polytime

/-- Polynomial-time certificate for `finalizeStack`. -/
theorem computableInPolyTime_finalizeStack :
    ComputableInPolyTime
      (fun p : Param × CV × Mode × Output CV Block × List CV =>
        finalizeStack (compress p.1) (pairCV p.1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encProd encParam (encProd encCV (encProd encMode
        (encProd (encOutput CV Block encCV encBlock) (encList encCV)))))
      (encOutput CV Block encCV encBlock) := by
  let encIn := encProd encParam (encProd encCV (encProd encMode
    (encProd (encOutput CV Block encCV encBlock) (encList encCV))))
  obtain ⟨cB, dB, hBpoly⟩ := poly_output_len hCVBound
  obtain ⟨cP, dP, hPpoly⟩ := poly_output_len hPair
  let bCap (p : Param × CV × Mode × Output CV Block × List CV) : ℕ :=
    cP * (2 * ((encIn p).length + 2 * ((encIn p).length + cB * ((encIn p).length + 1) ^ dB) + 4) +
      1) ^ dP
  have hpar : ComputableInPolyTime (fun p : Param × CV × Mode × Output CV Block × List CV =>
      (p.1, p.2.1, p.2.2.1)) encIn (encProd encParam (encProd encCV encMode)) :=
    (fst _ _).prod (((fst _ _).comp (snd _ _)).prod ((fst _ _).comp ((snd _ _).comp (snd _ _))))
  have htail : ComputableInPolyTime (fun p : Param × CV × Mode × Output CV Block × List CV =>
      (p.2.2.2.1, p.2.2.2.2)) encIn (encProd (encOutput CV Block encCV encBlock) (encList encCV)) :=
    (snd _ _).comp ((snd _ _).comp (snd _ _))
  have hfold := foldlWith_inv (encA := encCV) (encL := encList encCV)
    (step := fun (par : Param × CV × Mode) (out : Output CV Block) (l : CV) =>
      parentOutput (pairCV par.1) par.2.1 par.2.2 l (out.chainingValue (compress par.1)))
    (par := fun p : Param × CV × Mode × Output CV Block × List CV => (p.1, p.2.1, p.2.2.1))
    (list := fun p : Param × CV × Mode × Output CV Block × List CV => p.2.2.2.2)
    (init := fun p : Param × CV × Mode × Output CV Block × List CV => p.2.2.2.1)
    hpar ((snd _ _).comp htail) ((fst _ _).comp htail) (finalizeStack_step_poly hCompress hPair)
    (inv := fun p out => out = p.2.2.2.1 ∨ (out.inputCV = p.2.1 ∧ out.counter = 0 ∧
      out.blockLen = 64 ∧ (encBlock out.block).length ≤ bCap p))
    (fun _ => Or.inl rfl)
    (fun ⟨d, key, mode, out0, stk0⟩ out l hl _ => Or.inr ⟨rfl, rfl, rfl, by
      have hcb : cvBound d ≤ cB * ((encIn (d, key, mode, out0, stk0)).length + 1) ^ dB :=
        (by simpa only [encUnary_apply, List.length_replicate] using hBpoly d :
          cvBound d ≤ cB * ((encParam d).length + 1) ^ dB).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by enc_len [encIn]) _))
      have hll : (encCV l).length ≤ (encIn (d, key, mode, out0, stk0)).length :=
        (length_mem_le_length_encList encCV hl).trans (by enc_len [encIn])
      have hrl : (encCV (out.chainingValue (compress d))).length ≤
          cB * ((encIn (d, key, mode, out0, stk0)).length + 1) ^ dB := (hCVLen d _).trans hcb
      have hpLen : (encParamPairCV encParam encCV (d, l, out.chainingValue (compress d))).length ≤
          2 * ((encIn (d, key, mode, out0, stk0)).length +
            2 * ((encIn (d, key, mode, out0, stk0)).length +
              cB * ((encIn (d, key, mode, out0, stk0)).length + 1) ^ dB) + 4) := by
        have : (encParam d).length ≤ (encIn (d, key, mode, out0, stk0)).length := by enc_len [encIn]
        enc_len
      exact (hPpoly (d, l, out.chainingValue (compress d))).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))⟩)
    (size := fun p => 2 * (encIn p).length + 2 * bCap p + 200) (by dsimp only [bCap]; growth_poly)
    fun ⟨d, key, mode, out0, stk0⟩ out hinv => by
      rcases hinv with rfl | ⟨hcv, hcnt, hbl, hblk⟩
      · enc_len [encIn]
      · have hbv := encBitVec32_length out.flags
        have : (encCV out.inputCV).length ≤ (encIn (d, key, mode, out0, stk0)).length := by
          rw [hcv]; enc_len [encIn]
        simp only [encOutput_apply, encOutputFields, hcnt, hbl]
        enc_len
  exact hfold.of_enc_eq fun p =>
    congrArg (encOutput CV Block encCV encBlock)
      (finalizeStack_eq_foldl (compress p.1) (pairCV p.1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2).symm

omit hCompress hPair hCVBound in
private theorem mergeWhileEven_bounds (d : Param) (key : CV) (mode : Mode) :
    ∀ tot cv stk,
      (mergeWhileEven (compress d) (pairCV d) key mode tot cv stk).length ≤ stk.length + 1 ∧
      ∀ c ∈ mergeWhileEven (compress d) (pairCV d) key mode tot cv stk,
        (encCV c).length ≤ max (encCV cv).length (cvBound d) ∨ c ∈ stk := by
  intro tot
  induction tot using Nat.strong_induction_on with
  | ind tot ih =>
    intro cv stk
    cases tot with
    | zero =>
      rw [mergeWhileEven.eq_def]
      exact ⟨by simp, fun c hc => by
        rcases List.mem_cons.mp hc with rfl | ht
        · exact Or.inl (Nat.le_max_left _ _)
        · exact Or.inr ht⟩
    | succ m =>
      rw [mergeWhileEven.eq_def]
      dsimp only
      split_ifs
      · cases stk with
        | nil =>
          exact ⟨by simp, fun c hc => by
            simp only [List.mem_singleton] at hc
            subst hc
            exact Or.inl (Nat.le_max_left _ _)⟩
        | cons l r =>
          obtain ⟨hl, hall⟩ := ih ((m + 1) / 2) (by omega)
            ((parentOutput (pairCV d) key mode l cv).chainingValue (compress d)) r
          refine ⟨by simp only [List.length_cons]; omega, fun c hc => ?_⟩
          rcases hall c hc with hle | hr
          · have := hCVLen d (parentOutput (pairCV d) key mode l cv).toInput
            exact Or.inl (hle.trans (by simp [Output.chainingValue]; omega))
          · exact Or.inr (List.mem_cons_of_mem _ hr)
      · exact ⟨by simp, fun c hc => by
          rcases List.mem_cons.mp hc with rfl | ht
          · exact Or.inl (Nat.le_max_left _ _)
          · exact Or.inr ht⟩

private theorem streamLoop_step_poly :
    let encPar := encProd encParam (encProd encCV encMode)
    let encSt := encProd encUnary (encProd (encList encCV) (encChunk Block encBlock))
    ComputableInPolyTime
      (fun q : ((Param × CV × Mode) × ℕ × List CV × Chunk Block) × Chunk Block =>
        (q.1.2.1 + 1, mergeWhileEven (compress q.1.1.1) (pairCV q.1.1.1) q.1.1.2.1 q.1.1.2.2
          (q.1.2.1 + 1) ((chunkOutput (compress q.1.1.1) q.1.1.2.1 q.1.2.1 q.1.1.2.2
            q.1.2.2.2).chainingValue (compress q.1.1.1)) q.1.2.2.1, q.2))
      (encProd (encProd encPar encSt) (encChunk Block encBlock)) encSt := by
  intro encPar encSt
  let encQ := encProd (encProd encPar encSt) (encChunk Block encBlock)
  have hco := computableInPolyTime_chunkOutput hCompress hCVBound hCVLen
  have hmw := computableInPolyTime_mergeWhileEven hCompress hPair hCVBound hCVLen
  have htoIn : ComputableInPolyTime (Output.toInput (CV := CV) (Block := Block))
      (encOutput CV Block encCV encBlock) (encCompressInput CV Block encCV encBlock) := by
    unfold Output.toInput; polytime
  have qPar : ComputableInPolyTime
      (fun q : ((Param × CV × Mode) × ℕ × List CV × Chunk Block) × Chunk Block => q.1.1)
      encQ encPar := (fst encPar encSt).comp (fst (encProd encPar encSt) (encChunk Block encBlock))
  have qSt : ComputableInPolyTime
      (fun q : ((Param × CV × Mode) × ℕ × List CV × Chunk Block) × Chunk Block => q.1.2)
      encQ encSt := (snd encPar encSt).comp (fst (encProd encPar encSt) (encChunk Block encBlock))
  have qd := (fst _ _).comp qPar
  have qk := (fst _ _).comp ((snd _ _).comp qPar)
  have qm := (snd _ _).comp ((snd _ _).comp qPar)
  have qidx := (fst _ _).comp qSt
  have qstk := (fst _ _).comp ((snd _ _).comp qSt)
  have qcur := (snd _ _).comp ((snd _ _).comp qSt)
  have qidx1 := unary_add' qidx (const 1)
  have qcv := hCompress.comp
    (qd.prod (htoIn.comp (hco.comp (qd.prod (qk.prod (qidx.prod (qm.prod qcur)))))))
  exact qidx1.prod
    ((hmw.comp (qd.prod (qk.prod (qm.prod (qidx1.prod (qcv.prod qstk)))))).prod (snd _ _))

private theorem streamLoop_fold_poly :
    let step : (Param × CV × Mode) → (ℕ × List CV × Chunk Block) → Chunk Block →
        (ℕ × List CV × Chunk Block) := fun par st next =>
      (st.1 + 1, mergeWhileEven (compress par.1) (pairCV par.1) par.2.1 par.2.2 (st.1 + 1)
        ((chunkOutput (compress par.1) par.2.1 st.1 par.2.2 st.2.2).chainingValue (compress par.1))
        st.2.1, next)
    ComputableInPolyTime
      (fun p : Param × CV × Mode × Chunk Block × List (Chunk Block) =>
        p.2.2.2.2.foldl (step (p.1, p.2.1, p.2.2.1)) (0, [], p.2.2.2.1))
      (encProd encParam (encProd encCV (encProd encMode
        (encProd (encChunk Block encBlock) (encChunks encBlock)))))
      (encProd encUnary (encProd (encList encCV) (encChunk Block encBlock))) := by
  intro step
  let encNe := encProd encParam (encProd encCV (encProd encMode
    (encProd (encChunk Block encBlock) (encChunks encBlock))))
  let encPar := encProd encParam (encProd encCV encMode)
  let encSt := encProd encUnary (encProd (encList encCV) (encChunk Block encBlock))
  obtain ⟨cB, dB, hBpoly⟩ := poly_output_len hCVBound
  have hpar : ComputableInPolyTime (fun p : Param × CV × Mode × Chunk Block × List (Chunk Block) =>
      (p.1, p.2.1, p.2.2.1)) encNe encPar :=
    (fst _ _).prod (((fst _ _).comp (snd _ _)).prod ((fst _ _).comp ((snd _ _).comp (snd _ _))))
  have htail : ComputableInPolyTime (fun p : Param × CV × Mode × Chunk Block × List (Chunk Block) =>
      (p.2.2.2.1, p.2.2.2.2)) encNe (encProd (encChunk Block encBlock) (encChunks encBlock)) :=
    (snd _ _).comp ((snd _ _).comp (snd _ _))
  have hinit : ComputableInPolyTime (fun p : Param × CV × Mode × Chunk Block × List (Chunk Block) =>
      ((0 : ℕ), ([] : List CV), p.2.2.2.1)) encNe encSt :=
    (const 0).prod ((const []).prod ((fst _ _).comp htail))
  exact (foldlWith_spec
    (par := fun p : Param × CV × Mode × Chunk Block × List (Chunk Block) => (p.1, p.2.1, p.2.2.1))
    (list := fun p : Param × CV × Mode × Chunk Block × List (Chunk Block) => p.2.2.2.2)
    (init := fun p : Param × CV × Mode × Chunk Block × List (Chunk Block) =>
      ((0 : ℕ), ([] : List CV), p.2.2.2.1))
    hpar ((snd _ _).comp htail) hinit (streamLoop_step_poly hCompress hPair hCVBound hCVLen)
    (invariant := fun p pre st => st.1 = pre.length ∧ st.2.1.length ≤ pre.length ∧
      (∀ c ∈ st.2.1, (encCV c).length ≤ cvBound p.1) ∧
      (st.2.2 = p.2.2.2.1 ∨ st.2.2 ∈ p.2.2.2.2))
    (fun _ => ⟨rfl, le_rfl, fun _ h => by simp at h, Or.inl rfl⟩)
    (fun p pre st a hpre ⟨h1, h2, h3, _⟩ => by
      dsimp only [step]
      obtain ⟨hl, hall⟩ := mergeWhileEven_bounds (pairCV := pairCV) hCVLen p.1 p.2.1 p.2.2.1
        (st.1 + 1)
        ((chunkOutput (compress p.1) p.2.1 st.1 p.2.2.1 st.2.2).chainingValue (compress p.1)) st.2.1
      refine ⟨by simp only [List.length_append, List.length_singleton]; omega,
        by simp only [List.length_append, List.length_singleton]; omega, fun c hc => ?_,
        Or.inr (hpre.subset (by simp))⟩
      rcases hall c hc with hle | hm
      · have := hCVLen p.1 (chunkOutput (compress p.1) p.2.1 st.1 p.2.2.1 st.2.2).toInput
        simp only [Output.chainingValue] at hle; omega
      · exact h3 c hm)
    (size := fun p => 2 * (encNe p).length +
      2 * ((encNe p).length * (2 * (cB * ((encNe p).length + 1) ^ dB) + 1)) +
      (encNe p).length + 8)
    (by growth_poly) fun ⟨d, key, mode, c0, cs⟩ pre ⟨s1, stk, cur⟩ hpre ⟨h1, h2, h3, h4⟩ => by
      dsimp only at h1 h2 h3 h4
      have hcb : cvBound d ≤ cB * ((encNe (d, key, mode, c0, cs)).length + 1) ^ dB :=
        (by simpa only [encUnary_apply, List.length_replicate] using hBpoly d :
          cvBound d ≤ cB * ((encParam d).length + 1) ^ dB).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by enc_len [encNe]) _))
      have hpreLen : pre.length ≤ (encNe (d, key, mode, c0, cs)).length :=
        (List.IsPrefix.length_le hpre).trans
          ((length_le_length_encList (encChunk Block encBlock) cs).trans
            (by enc_len [encNe, encChunks]))
      have hstkLen :=
        length_encList_le_mul encCV (h2.trans hpreLen) (fun c hc => (h3 c hc).trans hcb)
      have hcurLen : (encChunk Block encBlock cur).length ≤
          (encNe (d, key, mode, c0, cs)).length := by
        rcases h4 with rfl | hm
        · enc_len [encNe]
        · exact (length_mem_le_length_encList (encChunk Block encBlock) hm).trans
            (by enc_len [encNe, encChunks])
      have : s1 ≤ (encNe (d, key, mode, c0, cs)).length := h1 ▸ hpreLen
      enc_len [encSt]).1

/-- Polynomial-time certificate for `treeRootOutputOpt`. -/
theorem computableInPolyTime_treeRootOutputOpt :
    ComputableInPolyTime
      (fun p : Param × CV × Mode × List (Chunk Block) =>
        treeRootOutputOpt (compress p.1) (pairCV p.1) p.2.1 p.2.2.1 p.2.2.2)
      (encProd encParam (encProd encCV (encProd encMode (encChunks encBlock))))
      (encSilentOption (encOutput CV Block encCV encBlock)) := by
  let encIn := encProd encParam (encProd encCV (encProd encMode (encChunks encBlock)))
  let encNe := encProd encParam (encProd encCV (encProd encMode
    (encProd (encChunk Block encBlock) (encChunks encBlock))))
  have hco := computableInPolyTime_chunkOutput hCompress hCVBound hCVLen
  have hfin := computableInPolyTime_finalizeStack hCompress hPair hCVBound hCVLen
  have hrun := streamLoop_fold_poly hCompress hPair hCVBound hCVLen
  have hbody : ComputableInPolyTime (fun p : Param × CV × Mode × Chunk Block × List (Chunk Block) =>
      let r := p.2.2.2.2.foldl (fun st next =>
        (st.1 + 1, mergeWhileEven (compress p.1) (pairCV p.1) p.2.1 p.2.2.1 (st.1 + 1)
          ((chunkOutput (compress p.1) p.2.1 st.1 p.2.2.1 st.2.2).chainingValue (compress p.1))
          st.2.1, next)) (0, [], p.2.2.2.1)
      some (finalizeStack (compress p.1) (pairCV p.1) p.2.1 p.2.2.1
        (chunkOutput (compress p.1) p.2.1 r.1 p.2.2.1 r.2.2) r.2.1))
      encNe (encSilentOption (encOutput CV Block encCV encBlock)) := by
    have hp1 : ComputableInPolyTime
        (fun p : Param × CV × Mode × Chunk Block × List (Chunk Block) => p.1) encNe encParam :=
      fst _ _
    have hp2 : ComputableInPolyTime
        (fun p : Param × CV × Mode × Chunk Block × List (Chunk Block) => p.2.1) encNe encCV :=
      (fst _ _).comp (snd _ _)
    have hp3 : ComputableInPolyTime
        (fun p : Param × CV × Mode × Chunk Block × List (Chunk Block) => p.2.2.1) encNe encMode :=
      (fst _ _).comp ((snd _ _).comp (snd _ _))
    have hchk := hco.comp (hp1.prod (hp2.prod (((fst _ _).comp hrun).prod
      (hp3.prod ((snd _ _).comp ((snd _ _).comp hrun))))))
    exact (optionSome _).comp (hfin.comp
      (hp1.prod (hp2.prod (hp3.prod (hchk.prod ((fst _ _).comp ((snd _ _).comp hrun)))))))
  have hhd : ComputableInPolyTime (fun p : Param × CV × Mode × List (Chunk Block) => p.2.2.2.head?)
      encIn (encSilentOption (encChunk Block encBlock)) :=
    (head? (encChunk Block encBlock)).comp ((snd _ _).comp ((snd _ _).comp (snd _ _)))
  have hsplit : ComputableInPolyTime (fun p : Param × CV × Mode × List (Chunk Block) =>
      p.2.2.2.head?.elim none fun c => some (p.1, p.2.1, p.2.2.1, c, p.2.2.2.tail))
      encIn (encSilentOption encNe) :=
    hhd.optionElimWithInput (const none)
      ((optionSome encNe).comp
        (((fst _ _).comp (fst _ _)).prod (((fst _ _).comp ((snd _ _).comp (fst _ _))).prod
          (((fst _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _)))).prod
            ((snd _ _).prod ((listTail (encChunk Block encBlock)).comp
              ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _))))))))))
  have hall : ComputableInPolyTime (fun p : Param × CV × Mode × List (Chunk Block) =>
      (p.2.2.2.head?.elim none fun c => some (p.1, p.2.1, p.2.2.1, c, p.2.2.2.tail)).elim none
        fun q =>
          let r := q.2.2.2.2.foldl (fun st next =>
            (st.1 + 1, mergeWhileEven (compress q.1) (pairCV q.1) q.2.1 q.2.2.1 (st.1 + 1)
              ((chunkOutput (compress q.1) q.2.1 st.1 q.2.2.1 st.2.2).chainingValue (compress q.1))
              st.2.1, next)) (0, [], q.2.2.2.1)
          some (finalizeStack (compress q.1) (pairCV q.1) q.2.1 q.2.2.1
            (chunkOutput (compress q.1) q.2.1 r.1 q.2.2.1 r.2.2) r.2.1))
      encIn (encSilentOption (encOutput CV Block encCV encBlock)) :=
    hsplit.optionElimWithInput (const none) (hbody.comp (snd _ _))
  exact hall.of_enc_eq fun ⟨d, k, m, cs⟩ => by
    cases cs with
    | nil => rfl
    | cons c rest =>
      simp only [treeRootOutputOpt, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceDIte,
        List.head?_cons, List.tail_cons, Option.elim_some]
      rw [streamLoop_eq_foldl, ← streamRootOutput, streamRootOutput_eq_treeRootOutput]

omit hPair hCVBound hCVLen in
private theorem computableInPolyTime_shiftCompress :
    ComputableInPolyTime
      (fun q : (Param × ℕ) × CompressInput CV Block => shiftCompress q.1.2 (compress q.1.1) q.2)
      (encParamCompress (encProd encParam encUnary) encCV encBlock) encCV := by
  let encQ := encParamCompress (encProd encParam encUnary) encCV encBlock
  have hflag : ComputableInPolyTime (fun f : BitVec 32 => decide (f &&& flagParent = 0#32))
      encBitVec32 encBool := of_finite _
  have hcond : ComputableInPolyTime
      (fun q : (Param × ℕ) × CompressInput CV Block => decide (q.2.flags &&& flagParent = 0#32))
      encQ encBool := hflag.comp (by polytime)
  have hcnt : ComputableInPolyTime
      (fun q : (Param × ℕ) × CompressInput CV Block =>
        if q.2.flags &&& flagParent = 0#32 then q.2.counter + q.1.2 else q.2.counter)
      encQ encUnary :=
    ite_decide hcond (by polytime) (by polytime)
  have _ := hCompress
  have _ := hcnt
  unfold shiftCompress
  polytime

/-- Polynomial-time certificate for `subtreeOutputOpt` at arbitrary chunk index offset `base`. -/
theorem computableInPolyTime_subtreeOutputOpt :
    ComputableInPolyTime
      (fun p : Param × CV × Mode × ℕ × List (Chunk Block) =>
        subtreeOutputOpt (compress p.1) (pairCV p.1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encProd encParam (encProd encCV (encProd encMode (encProd encUnary (encChunks encBlock)))))
      (encSilentOption (encOutput CV Block encCV encBlock)) := by
  let encIn :=
    encProd encParam (encProd encCV (encProd encMode (encProd encUnary (encChunks encBlock))))
  have hpairShift : ComputableInPolyTime (fun q : (Param × ℕ) × CV × CV => pairCV q.1.1 q.2.1 q.2.2)
      (encParamPairCV (encProd encParam encUnary) encCV) encBlock :=
    hPair.comp (((fst encParam encUnary).comp (fst _ _)).prod (snd _ _))
  have htree := computableInPolyTime_treeRootOutputOpt
    (encParam := encProd encParam encUnary) (compress := fun q => shiftCompress q.2 (compress q.1))
    (pairCV := fun q => pairCV q.1) (cvBound := fun q => cvBound q.1)
    (computableInPolyTime_shiftCompress hCompress) hpairShift
    (hCVBound.comp (fst _ _)) (fun q inp => hCVLen q.1 _)
  have hco := computableInPolyTime_chunkOutput hCompress hCVBound hCVLen
  have hhd : ComputableInPolyTime (fun p : Param × CV × Mode × ℕ × List (Chunk Block) =>
      p.2.2.2.2.head?) encIn (encSilentOption (encChunk Block encBlock)) :=
    (head? (encChunk Block encBlock)).comp
      ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _))))
  have hsingle : ComputableInPolyTime (fun p : Param × CV × Mode × ℕ × List (Chunk Block) =>
      p.2.2.2.2.head?.elim none fun c =>
        some (chunkOutput (compress p.1) p.2.1 p.2.2.2.1 p.2.2.1 c))
      encIn (encSilentOption (encOutput CV Block encCV encBlock)) :=
    hhd.optionElimWithInput (const none)
      ((optionSome _).comp (hco.comp
        (((fst _ _).comp (fst _ _)).prod (((fst _ _).comp ((snd _ _).comp (fst _ _))).prod
          (((fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _))))).prod
            (((fst _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _)))).prod (snd _ _)))))))
  have hmulti : ComputableInPolyTime (fun p : Param × CV × Mode × ℕ × List (Chunk Block) =>
      treeRootOutputOpt (shiftCompress p.2.2.2.1 (compress p.1)) (pairCV p.1) p.2.1 p.2.2.1
        p.2.2.2.2) encIn (encSilentOption (encOutput CV Block encCV encBlock)) :=
    htree.comp (((fst _ _).prod ((fst _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _))))).prod
      (((fst _ _).comp (snd _ _)).prod (((fst _ _).comp ((snd _ _).comp (snd _ _))).prod
        ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _)))))))
  have hlen1 : ComputableInPolyTime (fun p : Param × CV × Mode × ℕ × List (Chunk Block) =>
      decide (p.2.2.2.2.length = 1)) encIn encBool :=
    decide_eq' ((length_list (encChunk Block encBlock)).comp
      ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _))))) (const 1)
  exact (ite_decide hlen1 hsingle hmulti).of_enc_eq fun ⟨d, k, m, base, cs⟩ => by
      cases cs with
      | nil => rfl
      | cons c rest =>
        cases rest with
        | nil => simp [subtreeOutputOpt]
        | cons c₂ r =>
          simp only [subtreeOutputOpt, treeRootOutputOpt, ne_eq, reduceCtorEq, not_false_eq_true,
            ↓reduceDIte, List.length_cons, Nat.add_eq_right, Nat.add_eq_zero_iff, one_ne_zero,
            and_false, ↓reduceIte]
          exact congrArg (encSilentOption (encOutput CV Block encCV encBlock))
            (congrArg some (subtreeOutput_eq_treeRootOutput_shift (compress d) (pairCV d) base k m
              (List.cons_ne_nil _ _) (by simp)))

end WithCompress

end Cslib.Crypto.Protocols.Hash.Blake3
