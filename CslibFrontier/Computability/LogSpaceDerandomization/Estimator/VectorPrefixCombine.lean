/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.VectorPrefixSum
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CallBudget
public import CslibFrontier.Computability.StreamArithmetic.ShiftClipProc
public import CslibFrontier.Computability.StreamArithmetic.RelativeRequest
import CslibFrontier.Computability.StreamArithmetic.Primitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.StreamArithmetic.FrameBounds

/-!
# Vector prefix digits and the final clamp

Group increments have different output scales. Delay each stream to a common
dyadic unit and add them with a two-operand scan for each group. The remainder
of the sum uses the preceding group with twice the slack. Each scan saves a
constant-size frame. The final shift and clamp then give
the vector estimate in unit scale. The common unit depends on the number of
groups and their bounds, with the original line unit applied at the clamp.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib Cslib.Probability Cslib.LogSpaceEstimation Cslib.RowCompression NormalizedMoments
open Cslib.SignedDigitStream Cslib.StreamArithmetic Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace
open Finset Matrix.FourthRootHierarchyParams
open scoped BigOperators

/-- The extra output scale for the sum of all groups when the lines have unit bound. -/
def vecPrefixScale (lines M : ℕ) : ℕ :=
  (groups M * (2 * lines * (M + 1))).size

/-- The extra place offset that puts an individual group in the full prefix's unit. -/
def vecPrefixDelay (lines M d : ℕ) : ℕ :=
  vecPrefixScale lines M - vecGroupScale lines d

/-- A request before the first aligned digit returns zero. All later requests give
the corresponding digit place in the group's own unit. -/
def vecPrefixGroupPlace (lines M d t : ℕ) : Option ℕ :=
  let delay := vecPrefixDelay lines M d
  if decide (t < delay) then none else some (t - delay)

/-- Compute the optional aligned place within the caller's register budget. -/
theorem budget_vecPrefixGroupPlace {α : Type} {enc : α ↪ List Bool} {S M d t : α → ℕ}
    (lines : ℕ) (hM : ComputableInSpace M enc encNat S) (hd : ComputableInSpace d enc encNat S)
    (ht : ComputableInSpace t enc encNat S) :
    ComputableInSpace (fun x => vecPrefixGroupPlace lines (M x) (d x) (t x))
      enc (encOption encNat) S := by
  let hg := budget_groupCount hM
  let hc := budget_const (encB := encNat) (2 * lines) (encIn := enc) (Bs := S)
  let hwhole := budget_comp_linear natSize (budget_natMul hg (budget_natMul hc (budget_natSucc hM)))
  let hgroup := budget_comp_linear natSize (budget_natMul hc hd)
  let hdelay := budget_natSub hwhole hgroup
  exact budget_ite (budget_natLt ht hdelay) (budget_const none)
    (budget_optionSome (budget_natSub ht hdelay))

/-- An admitted place accounts for the complete shift in dyadic scale. -/
theorem vecPrefixGroupPlace_eq_some_iff {lines M d t u : ℕ} :
    vecPrefixGroupPlace lines M d t = some u ↔ u + vecPrefixDelay lines M d = t := by
  unfold vecPrefixGroupPlace
  dsimp only
  by_cases ht : t < vecPrefixDelay lines M d
  · simp [ht, show u + vecPrefixDelay lines M d ≠ t by omega]
  · simp only [ht, decide_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
    omega

/-- The group operand aligned to the common scale of the prefix. -/
noncomputable def VecCallData.prefixOperand (a : VecCallData) (P m lines walk x j : ℕ)
    (read : ℕ → VecCallData → ℕ → Dig) (t : ℕ) : Dig :=
  let d := dyadicSlack (groups a.clock) j
  (vecPrefixGroupPlace lines a.clock d t).elim zeroDig (a.groupDigits P m lines walk d x read)

private theorem VecCallData.prefixOperand_eq_delay (a : VecCallData) (P m lines walk x j : ℕ)
    (read : ℕ → VecCallData → ℕ → Dig) (t : ℕ) :
    let d := dyadicSlack (groups a.clock) j
    a.prefixOperand P m lines walk x j read t =
      delayDigit (vecPrefixDelay lines a.clock d) (a.groupDigits P m lines walk d x read) t := by
  intro d
  by_cases ht : t < vecPrefixDelay lines a.clock (dyadicSlack (groups a.clock) j) <;>
    simp [prefixOperand, vecPrefixGroupPlace, delayDigit, ht, d]

/-- The arithmetic input for a group selected by an aligned prefix request. -/
structure VecGroupTarget where
  /-- Slack of the group. -/
  slack : ℕ
  /-- Digit place after removing the alignment delay. -/
  place : ℕ

/-- Frame the group's binary slack before its binary digit place. -/
enc_structure encVecGroupTarget : VecGroupTarget where
  slack : encNat, place : encNat

/-- The arithmetic input for a partial sum selected by a prefix request. -/
structure VecFoldTarget where
  /-- Number of groups in the requested partial sum. -/
  count : ℕ
  /-- Digit place in the common prefix scale. -/
  place : ℕ

/-- Frame the binary group count before the binary digit place. -/
enc_structure encVecFoldTarget : VecFoldTarget where
  count : encNat, place : encNat

/-- An empty request or a tagged target, with group on the left and partial sum on the right. -/
abbrev encVecPrefixTarget : Option (VecGroupTarget ⊕ VecFoldTarget) ↪ List Bool :=
  encOption (encSum encVecGroupTarget encVecFoldTarget)

/-- Interpret a two-operand addition request using the reconstructed group count.
At count zero there is no addition, and a request before the alignment delay gives zero. -/
@[expose] def vecPrefixTarget (lines M count : ℕ) (q : Option (ℕ × ℕ)) :
    Option (VecGroupTarget ⊕ VecFoldTarget) :=
  if count = 0 then none
  else q.bind fun (i, t) =>
    if i = 0 then
      let d := dyadicSlack (groups M) (count - 1)
      (vecPrefixGroupPlace lines M d t).map fun j => .inl ⟨d, j⟩
    else if i = 1 then some (.inr ⟨count - 1, t⟩)
    else none

/-- The saved relative request determines the child parameters in the register budget. -/
theorem budget_vecPrefixTarget {α : Type} {enc : α ↪ List Bool} {S M count : α → ℕ}
    {q : α → Option (ℕ × ℕ)} (lines : ℕ)
    (hM : ComputableInSpace M enc encNat S) (hc : ComputableInSpace count enc encNat S)
    (hq : ComputableInSpace q enc (encOption (encPair encNat encNat)) S) :
    ComputableInSpace (fun x => vecPrefixTarget lines (M x) (count x) (q x))
      enc encVecPrefixTarget S := by
  let someQ := budget_optionGetD (0, 0) hq
  let hn := budget_natPred hc
  let hd := budget_groupSlack hM hn
  let hp := budget_vecPrefixGroupPlace lines hM hd someQ.snd'
  let hg := budget_optionSome
    (budget_sumInl (encC := encVecFoldTarget)
      (encVecGroupTarget_mk_budget hd (budget_optionGetD 0 hp)))
  let hf := budget_optionSome
    (budget_sumInr (encB := encVecGroupTarget) (encVecFoldTarget_mk_budget hn someQ.snd'))
  refine (budget_ite (budget_natEq hc (budget_const 0)) (budget_const none)
    (budget_ite (budget_optionIsSome hq)
      (budget_ite (budget_natEq someQ.fst' (budget_const 0))
        (budget_ite (budget_optionIsSome hp) hg (budget_const none))
        (budget_ite (budget_natEq someQ.fst' (budget_const 1)) hf (budget_const none)))
      (budget_const none))).of_enc_eq ?_
  intro x
  cases q x with
  | none => simp [vecPrefixTarget]
  | some ij =>
    obtain ⟨i, t⟩ := ij
    cases hp' : vecPrefixGroupPlace lines (M x) (dyadicSlack (groups (M x)) (count x - 1)) t <;>
      simp [vecPrefixTarget, hp']

private def prefixPair (group earlier : ℕ → Dig) (i : ℕ) : ℕ → Dig :=
  if i = 0 then group else earlier

/-- Add the first `n` aligned groups, descending to larger slack in each recursive call. -/
noncomputable def prefixFoldDigits (operand : ℕ → ℕ → Dig) : ℕ → ℕ → Dig
  | 0 => fun _ => zeroDig
  | n + 1 => sumDigits (prefixPair (operand n) (prefixFoldDigits operand n)) 2 1 1

private theorem prefixPair_value (group earlier : ℕ → Dig) :
    (2 : ℝ) ^ 1 / 2 ^ 1 * ∑ i ∈ range 2, streamVal (fun t => (prefixPair group earlier i t).val) =
      (streamVal fun t => (earlier t).val) + streamVal (fun t => (group t).val) := by
  simp [prefixPair, Finset.sum_range_succ, add_comm]

private theorem prefixPair_bound (operand : ℕ → ℕ → Dig) (n : ℕ) (earlier : ℕ → Dig)
    (he : (streamVal fun t => (earlier t).val) =
      ∑ i ∈ range n, streamVal (fun t => (operand i t).val))
    (h : ∑ i ∈ range (n + 1), |streamVal (fun t => (operand i t).val)| ≤ 1) :
    |(2 : ℝ) ^ 1 / 2 ^ 1 * ∑ i ∈ range 2,
      streamVal (fun t => (prefixPair (operand n) earlier i t).val)| ≤ 1 := by
  rw [prefixPair_value, he, ← sum_range_succ]
  exact (abs_sum_le_sum_abs _ _).trans h

/-- The partial sums are all valid when the sum of the magnitudes of the group values fits. -/
theorem prefixFoldDigits_value (operand : ℕ → ℕ → Dig) (n : ℕ)
    (h : ∑ i ∈ range n, |streamVal (fun t => (operand i t).val)| ≤ 1) :
    (streamVal fun t => (prefixFoldDigits operand n t).val) =
      ∑ i ∈ range n, streamVal (fun t => (operand i t).val) := by
  induction n with
  | zero => simp [prefixFoldDigits, zeroDig, streamVal]
  | succ n ih =>
    have hn : ∑ i ∈ range n, |streamVal (fun t => (operand i t).val)| ≤ 1 := by
      rw [sum_range_succ] at h
      exact (le_add_of_nonneg_right (abs_nonneg _)).trans h
    have hs := ih hn
    have hpair := prefixPair_value (operand n) (prefixFoldDigits operand n)
    have hnorm := prefixPair_bound operand n (prefixFoldDigits operand n) hs h
    simp only [prefixFoldDigits]
    rw [streamVal_sumDigits _ (by decide : 2 ≤ 2 ^ 1) hnorm, hpair, hs, sum_range_succ]

/-- The full prefix, scaled by the line unit and the common prefix scale. -/
noncomputable def VecCallData.prefixDigits (a : VecCallData) (P m lines walk x : ℕ)
    (read : ℕ → VecCallData → ℕ → Dig) (t : ℕ) : Dig :=
  prefixFoldDigits (a.prefixOperand P m lines walk x · read) (groups a.clock) t

/-- Run one step of the vector prefix. The two requests are for the current aligned group
and the preceding partial sum, respectively. -/
theorem run_prefixFoldDigits_succ {encQ : Option (ℕ × ℕ) ↪ List Bool}
    (hQ : ComputableInSpace (fun q : ℕ × ℕ => some q)
      (encPair encNat encNat) encQ fun q => (encPair encNat encNat q).length)
    {S : Type} (operand : ℕ → ℕ → Dig) (n t : ℕ)
    (oracle : Option (ℕ × ℕ) → S → Dig × S) (s : S)
    (hgroup : ∀ j, oracle (some (0, j)) s = (operand n j, s))
    (hearlier : ∀ j, oracle (some (1, j)) s = (prefixFoldDigits operand n j, s))
    (hnoop : (oracle none s).2 = s)
    (hnorm : ∑ i ∈ range (n + 1), |streamVal (fun j => (operand i j).val)| ≤ 1) :
    ((sumProc encDig hQ).script (t, 1, 1, 2)).run oracle s =
      (prefixFoldDigits operand (n + 1) t, s) := by
  simp only [prefixFoldDigits]
  have hcount : (2 : ℕ) ≤ 2 ^ 1 := by decide
  refine run_sumProc encDig hQ (t, 1, 1, 2) (fun i hi j => ?_) hnoop hcount ?_
  · change i < 2 at hi
    have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl
    · exact hgroup j
    · exact hearlier j
  · have hn : ∑ i ∈ range n, |streamVal (fun j => (operand i j).val)| ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ n)) (fun _ _ _ =>
        abs_nonneg _)).trans hnorm
    exact prefixPair_bound operand n (prefixFoldDigits operand n)
      (prefixFoldDigits_value operand n hn) hnorm

/-- Each two-operand scan frame has a uniform bound, for any absolute digit place. -/
theorem prefixFold_frame_le {encQ : Option (ℕ × ℕ) ↪ List Bool}
    (hQ : ComputableInSpace (fun q : ℕ × ℕ => some q)
      (encPair encNat encNat) encQ fun q => (encPair encNat encNat q).length)
    {t : ℕ} {z : (sumProc encDig hQ).Z} {req : Option (ℕ × ℕ)}
    (h : (sumProc encDig hQ).Saves (t, 1, 1, 2) z req) :
    ((sumProc encDig hQ).enc z).length ≤ 134 :=
  (length_sumProc_le_width encDig hQ h).trans (by decide)

/-- The scan requests one of its two operands with at most five places of lookahead. -/
theorem prefixFold_request_bounds {encQ : Option (ℕ × ℕ) ↪ List Bool}
    (hQ : ComputableInSpace (fun q : ℕ × ℕ => some q)
      (encPair encNat encNat) encQ fun q => (encPair encNat encNat q).length)
    {t i j : ℕ} {z : (sumProc encDig hQ).Z}
    (h : (sumProc encDig hQ).Saves (t, 1, 1, 2) z (some (i, j))) :
    i < 2 ∧ j ≤ t + 5 ∧ t ≤ j + 4 := by
  obtain ⟨_, hi, hj, hj'⟩ := length_sumProc_le encDig hQ h
  change j ≤ t + 1 + 4 at hj
  change t + 1 ≤ j + 1 + 4 at hj'
  exact ⟨hi, by omega, by omega⟩

private theorem vectorSum_some_space :
    ComputableInSpace (some : ℕ × ℕ → Option (ℕ × ℕ)) (encPair encNat encNat)
      encIndexedDigitRequest fun q => (encPair encNat encNat q).length :=
  budget_optionSome (budget_id (.refl _))

/-- Recover a group operand plan from the saved relative request and the waiting place. -/
@[expose] noncomputable def vectorOperandPlan (M walk d t : ℕ) (q : Option IndexedDigitOffset) :
    Option VecGroupDigitPlan :=
  (IndexedDigitOffset.decodeRequest t q).bind fun (i, j) => vecGroupDigitPlan M walk d i j

/-- Reconstruct the operand context in the register budget, independently of the cursor. -/
theorem budget_vectorOperandPlan {α : Type} {enc : α ↪ List Bool} {S M d t : α → ℕ}
    {q : α → Option IndexedDigitOffset} (walk : ℕ)
    (hM : ComputableInSpace M enc encNat S) (hd : ComputableInSpace d enc encNat S)
    (ht : ComputableInSpace t enc encNat S)
    (hq : ComputableInSpace q enc (encOption encIndexedDigitOffset) S) (hslack : d ≼ S) :
    ComputableInSpace (fun x => vectorOperandPlan (M x) walk (d x) (t x) (q x))
      enc (encOption encVecGroupDigitPlan) S := by
  let r := IndexedDigitOffset.budget_decodeRequest ht hq
  let pair := budget_optionGetD (0, 0) r
  refine (budget_ite (budget_optionIsSome r)
    (budget_vecGroupDigitPlan walk hM hd pair.fst' pair.snd' hslack)
    (budget_const none)).of_enc_eq ?_
  intro x
  cases h : IndexedDigitOffset.decodeRequest (t x) (q x) with
  | none => simp [vectorOperandPlan, h]
  | some ij =>
    obtain ⟨i, j⟩ := ij
    simp [vectorOperandPlan, h]

/-- Decode the operand's clock, word and precision within the group and saved offset. -/
theorem vectorOperandPlan_bounds (M walk d t : ℕ) (q : Option IndexedDigitOffset)
    {p : VecGroupDigitPlan} (h : vectorOperandPlan M walk d t q = some p) :
    p.digit.walk.clock + d ≤ M ∧ p.digit.walk.word.length ≤ 4 * walk * d ∧
      (encNat p.digit.place).length ≤
        (encNat t).length + (encOption encIndexedDigitOffset q).length + 1 := by
  obtain ⟨⟨i, j⟩, decoded, hplan⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨clock, word, place⟩ := vecGroupDigitPlan_bounds M walk d i j hplan
  refine ⟨clock, word, ?_⟩
  simp only [length_encNat_eq_size]
  exact (Nat.size_le_size place).trans (IndexedDigitOffset.size_decodeRequest_le decoded)

private noncomputable def prefixSumProc : Proc encNat encIndexedDigitRequest encDig encDig :=
  (sumProc encDig vectorSum_some_space).comap (fun t => (t, 1, 1, 2))
    (budget_prod (budget_id (.refl _)) (budget_const (1, 1, 2)))

/-- The arithmetic procedure of one vector prefix addition. It reconstructs the absolute place
from its waiting context, and saves only the operand and displacement across a request. -/
noncomputable def vectorPrefixFoldProc :
    Proc encNat (encOption encIndexedDigitOffset) encDig encDig :=
  relativeDigitRequests prefixSumProc (budget_id (.refl _))

private noncomputable def groupSumProc (lines walk : ℕ) :
    Proc (encPair encUnary encNat) encIndexedDigitRequest encDig encDig :=
  (sumProc encDig vectorSum_some_space).comap (fun q => vecGroupPar lines walk q.1 q.2) (by
    have hu := fst encUnary encNat
    apply budget_vecGroupPar lines walk (budget_unaryToNat hu) (snd encUnary encNat)
    simpa only [encUnary_apply, List.length_replicate] using hu.length_le)

/-- The arithmetic procedure of one vector group. Its parameter contains the slack in unary
and the digit place in binary. Requests save only the operand and displacement. -/
noncomputable def vectorGroupProc (lines walk : ℕ) :
    Proc (encPair encUnary encNat) (encOption encIndexedDigitOffset) encDig encDig :=
  relativeDigitRequests (groupSumProc lines walk) (snd encUnary encNat)

/-- The native group scan saves a frame and an operand request linear in the slack. -/
theorem vectorGroupProc_saves {lines walk d t : ℕ} {z : (vectorGroupProc lines walk).Z}
    {q : Option IndexedDigitOffset} (h : (vectorGroupProc lines walk).Saves (d, t) z q) :
    ((vectorGroupProc lines walk).enc z).length ≤
        (12 * (80 * walk + lines + 2) + 132) * (d + 1) ∧
      (encOption encIndexedDigitOffset q).length ≤ 3 * (vecGroupCount lines walk d).size + 10 ∧
      (IndexedDigitOffset.decodeRequest t q = none ∨ ∃ i < vecGroupCount lines walk d, ∃ j,
        IndexedDigitOffset.decodeRequest t q = some (i, j) ∧
        j ≤ t + ((vecGroupCount lines walk d).size - vecGroupScale lines d) + 4 ∧
        t ≤ j + vecGroupScale lines d + 4) := by
  obtain ⟨req, hsave, rfl⟩ := h
  obtain ⟨hframe, hreq⟩ := vecGroupSum_saves vectorSum_some_space
    (lines := lines) (walk := walk) (d := d) (t := t) hsave
  rw [IndexedDigitOffset.decodeRequest_ofRequest]
  refine ⟨hframe, ?_, hreq⟩
  rcases hreq with rfl | ⟨i, hi, j, rfl, hj, hj'⟩
  · simp [IndexedDigitOffset.ofRequest]
  let W := (vecGroupCount lines walk d).size
  have hw : vecGroupScale lines d ≤ W := vecGroupScale_le_width lines walk d
  have hi' : i.size ≤ W := Nat.size_le_size hi.le
  have hj₁ : j ≤ t + (W + 4) := by omega
  have hj₂ : t ≤ j + (W + 4) := by omega
  apply (IndexedDigitOffset.length_ofRequest t i j (W + 4) hj₁ hj₂).trans
  have hw' : (W + 4).size ≤ W + 4 := Nat.size_le_self _
  omega

/-- The addition saves a constant-size frame and a constant-size request for one
of its two children, regardless of the absolute place of the digit. -/
theorem vectorPrefixFoldProc_saves {t : ℕ} {z : vectorPrefixFoldProc.Z}
    {q : Option IndexedDigitOffset} (h : vectorPrefixFoldProc.Saves t z q) :
    (vectorPrefixFoldProc.enc z).length ≤ 134 ∧
      (encOption encIndexedDigitOffset q).length ≤ 11 ∧
      (IndexedDigitOffset.decodeRequest t q = none ∨ ∃ i < 2, ∃ j,
        IndexedDigitOffset.decodeRequest t q = some (i, j) ∧ j ≤ t + 5 ∧ t ≤ j + 4) := by
  obtain ⟨req, hs, rfl⟩ := h
  have hs' : (sumProc encDig vectorSum_some_space).Saves (t, 1, 1, 2) z req := hs
  dsimp only [id]
  rw [IndexedDigitOffset.decodeRequest_ofRequest]
  refine ⟨prefixFold_frame_le vectorSum_some_space hs', ?_⟩
  obtain _ | ⟨i, j⟩ := req
  · refine ⟨?_, .inl rfl⟩
    change (encOption encIndexedDigitOffset none).length ≤ 11
    decide
  obtain ⟨hi, hj, hj'⟩ := prefixFold_request_bounds vectorSum_some_space hs'
  have hi' : i.size ≤ 1 := Nat.size_le_size (show i ≤ 1 by omega)
  have hlen := IndexedDigitOffset.length_ofRequest t i j 5 hj (by omega)
  have h5 : (5 : ℕ).size = 3 := by decide
  exact ⟨hlen.trans (by omega), .inr ⟨i, hi, j, rfl, hj, hj'⟩⟩

private theorem scale_group_le (lines M j : ℕ) :
    vecGroupScale lines (dyadicSlack (groups M) j) ≤ vecPrefixScale lines M := by
  apply Nat.size_le_size
  calc
    2 * lines * dyadicSlack (groups M) j ≤ 2 * lines * (M + 1) :=
      Nat.mul_le_mul_left _ (dyadicSlack_groups_le M j)
    _ = 1 * (2 * lines * (M + 1)) := (one_mul _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (by simp [groups])

/-- The common prefix scale cancels when a clamp request reaches an aligned group.
The bound allows the lookahead from each intervening addition. The clamp frame
depends on the local scale and the distance to the resulting group digit. -/
theorem vectorPrefix_clamp_group_bounds :
    ∃ C : ℕ, ∀ {lines M i lineScale t j j' u : ℕ} {z : shiftClipProc.Z},
      let d := dyadicSlack (groups M) i
      i < groups M →
      shiftClipProc.Saves (t, lineScale + vecPrefixScale lines M) z (some j) →
      j' ≤ j + 5 * (groups M - i) →
      vecPrefixGroupPlace lines M d j' = some u →
      u ≤ t + lineScale + vecGroupScale lines d + 4 + 5 * d ∧
        (shiftClipProc.enc z).length ≤
          2 * (t + lineScale + vecGroupScale lines d + 4 + 5 * d - u) + C := by
  obtain ⟨C, hC⟩ := shiftClipProc_frame
  refine ⟨C, ?_⟩
  intro lines M i lineScale t j j' u z d hi hframe hlook hplace
  obtain ⟨hj, hlen⟩ := hC hframe
  have he := vecPrefixGroupPlace_eq_some_iff.mp hplace
  have hscale : vecPrefixDelay lines M d + vecGroupScale lines d = vecPrefixScale lines M :=
    Nat.sub_add_cancel (scale_group_le lines M i)
  have hsteps : groups M - i ≤ d := by
    change groups M - i ≤ 2 ^ (groups M - (i + 1))
    rw [show groups M - i = groups M - (i + 1) + 1 by omega]
    exact Nat.succ_le_of_lt Nat.lt_two_pow_self
  exact ⟨by omega, hlen.trans (by omega)⟩

open Classical in
/-- The aligned operands have total value in the signed unit interval. Removing their
common scale recovers the full prefix of the normalized lines. -/
theorem prefixDigits_spec {P L : ℕ} [Fact P.Prime]
    {HP : FourthRootHierarchyParams 16 1 16 32 8}
    (v : VecTask P) (M walk : ℕ) (σ : Environment P 3) (x : ZMod P)
    (Z : Fin L → ℕ → Environment P 3 → ZMod P → ℝ)
    (read : ℕ → VecCallData → ℕ → Dig)
    (hread : ∀ (i : Fin L) b, b < M → ∀ env,
      (streamVal fun t => (read i ⟨.ofTask v, b, ofEnv env⟩ t).val) = Z i b env x)
    (hZ : ∀ i m env, |Z i m env x| ≤ 1) :
    let a : VecCallData := ⟨.ofTask v, M, ofEnv σ⟩
    (∑ j ∈ range (groups M),
        |streamVal (fun t => (a.prefixOperand P HP.m L walk x.val j read t).val)|) ≤ 1 ∧
      (2 : ℝ) ^ vecPrefixScale L M * streamVal
        (fun t => (a.prefixDigits P HP.m L walk x.val read t).val) =
          slackPrefix (v.frame.walk (copyBase P HP) 0) walk M 2 univ
            (fun _ => 0) (fun i b => vecTable (Z i b)) 1 σ x 0 := by
  intro a
  let R : ℝ := 2 ^ vecPrefixScale L M
  have hR : 0 < R := by dsimp [R]; positivity
  let f j := a.prefixOperand P HP.m L walk x.val j read
  let atSlack δ := slackPrefix (v.frame.walk (copyBase P HP) 0) walk M 2 univ
    (fun _ => 0) (fun i b => vecTable (Z i b)) δ σ x 0
  let increment j := let d := dyadicSlack (groups M) j; atSlack d - atSlack (2 * d)
  have hf (j : ℕ) : R * streamVal (fun t => (f j t).val) = increment j := by
    let d := dyadicSlack (groups M) j
    let s := vecGroupScale L d
    let e := vecPrefixDelay L M d
    let y := a.groupDigits P HP.m L walk d x.val read
    have hu : (2 : ℝ) ^ (e + s) = R := by
      change (2 : ℝ) ^ (vecPrefixDelay L M d + s) = R
      rw [vecPrefixDelay, Nat.sub_add_cancel (scale_group_le L M j)]
    simp only [f, VecCallData.prefixOperand_eq_delay]
    change R * streamVal (fun t => (delayDigit e y t).val) = _
    rw [streamVal_delayDigit, ← hu, pow_add]
    have hinv : (2 : ℝ) ^ e * (2 : ℝ) ^ s * ((2 : ℝ) ^ e)⁻¹ = (2 : ℝ) ^ s := by
      rw [mul_comm _ ((2 : ℝ) ^ s), mul_assoc]
      simp
    rw [← mul_assoc, hinv]
    exact (groupDigits_spec (HP := HP) v M walk d σ x Z read (fun i b env hb =>
      hread i b (by have := dyadicSlack_pos (groups M) j; omega) env) hZ).2
  have hs : R * (∑ j ∈ range (groups M), streamVal (fun t => (f j t).val)) =
      ∑ j ∈ range (groups M), increment j := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => hf j
  have hn : (∑ j ∈ range (groups M), |streamVal (fun t => (f j t).val)|) ≤ 1 := by
    refine (mul_le_mul_iff_right₀ hR).mp ?_
    rw [mul_one, mul_sum]
    calc
      _ = ∑ j ∈ range (groups M), |increment j| := by
        refine sum_congr rfl fun j _ => ?_
        rw [← abs_of_pos hR, ← abs_mul, hf]
      _ ≤ ∑ j ∈ range (groups M), (2 * (L : ℝ) * (M + 1)) := by
        refine sum_le_sum fun j _ => ?_
        refine (abs_vectorPrefixIncrement_le (HP := HP) v M walk
          (dyadicSlack (groups M) j) σ x Z hZ).trans ?_
        push_cast
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast dyadicSlack_groups_le M j)
          (by positivity)
      _ ≤ R := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        dsimp only [R, vecPrefixScale]
        exact_mod_cast (Nat.size_le.mp (le_refl (groups M * (2 * L * (M + 1))).size)).le
  refine ⟨hn, ?_⟩
  change R * streamVal (fun t => (prefixFoldDigits f (groups M) t).val) = atSlack 1
  rw [prefixFoldDigits_value f (groups M) hn, hs]
  exact sum_dyadic_slack_differences M atSlack
    (slackPrefix_eq_zero (v.frame.walk (copyBase P HP) 0) walk M univ _ _
      (groups_slack M).le σ x 0)

/-- Scan one vector group's signed operands at an aligned place. -/
@[expose] noncomputable def VecCallData.runVectorGroup {S : Type} (a : VecCallData)
    (P m lines walk x d t : ℕ) (line : VecGroupDigitCall → S → Dig × S) (s : S) : Dig × S :=
  ((vectorGroupProc lines walk).script (d, t)).run
    (fun saved => a.runGroupOperand P m x line (vectorOperandPlan a.clock walk d t saved)) s

/-- Route an absolute operand of the prefix addition. The group procedure reads guarded
line digits. The other branch asks for a smaller prefix of the same table. -/
@[expose] noncomputable def VecCallData.prefixReply {S : Type} (a : VecCallData)
    (P m lines walk x count : ℕ) (line : VecGroupDigitCall → S → Dig × S)
    (earlier : VecFoldTarget → S → Dig × S) (q : Option (ℕ × ℕ)) (s : S) : Dig × S :=
  match vecPrefixTarget lines a.clock count q with
  | none => (zeroDig, s)
  | some (.inl g) => a.runVectorGroup P m lines walk x g.slack g.place line s
  | some (.inr f) => earlier f s

open Classical in
/-- Each addition runs the aligned group scan and calls the preceding partial sum.
The bound for the actual vector lines certifies the normalizations of both scans. -/
theorem run_vectorPrefixFoldProc {P L : ℕ} [Fact P.Prime]
    {HP : FourthRootHierarchyParams 16 1 16 32 8}
    (v : VecTask P) (M walk n t : ℕ) (σ : Environment P 3) (x : ZMod P)
    (Z : Fin L → ℕ → Environment P 3 → ZMod P → ℝ)
    (read : ℕ → VecCallData → ℕ → Dig)
    (hread : ∀ (i : Fin L) b, b < M → ∀ env,
      (streamVal fun j => (read i ⟨.ofTask v, b, ofEnv env⟩ j).val) = Z i b env x)
    (hZ : ∀ i m env, |Z i m env x| ≤ 1) (hn : n < groups M) {S : Type}
    (line : VecGroupDigitCall → S → Dig × S) (earlier : VecFoldTarget → S → Dig × S) (s : S) :
    let a : VecCallData := ⟨.ofTask v, M, ofEnv σ⟩
    let d := dyadicSlack (groups M) n
    let operand i := a.prefixOperand P HP.m L walk x.val i read
    (∀ i < vecGroupCount L walk d, ∀ j b,
      a.groupDigitRequest P HP.m walk d x.val i j = some b →
        line b s = (read b.line b.request.context b.request.place, s)) →
    (∀ j, earlier ⟨n, j⟩ s = (prefixFoldDigits operand n j, s)) →
    (vectorPrefixFoldProc.script t).run
      (fun q => a.prefixReply P HP.m L walk x.val (n + 1) line earlier
        (IndexedDigitOffset.decodeRequest t q)) s =
      (prefixFoldDigits operand (n + 1) t, s) := by
  intro a d operand hline hearlier
  have htotal := (prefixDigits_spec (HP := HP) v M walk σ x Z read hread hZ).1
  have hnorm : (∑ i ∈ range (n + 1), |streamVal (fun j => (operand i j).val)|) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun _ _ _ => abs_nonneg _)).trans htotal
  have hgroupNorm := (groupDigits_spec (HP := HP) v M walk d σ x Z read (fun i b env hb =>
    hread i b (by have := dyadicSlack_pos (groups M) n; omega) env) hZ).1
  let oracle := a.prefixReply P HP.m L walk x.val (n + 1) line earlier
  change (vectorPrefixFoldProc.script t).run
    (fun q => oracle (IndexedDigitOffset.decodeRequest t q)) s = _
  refine (run_relativeDigitRequests prefixSumProc (budget_id (.refl _)) t oracle s).trans ?_
  rw [prefixSumProc, Proc.script_comap]
  refine run_prefixFoldDigits_succ vectorSum_some_space operand n t oracle s ?_
    (fun j => by simpa [oracle, VecCallData.prefixReply, vecPrefixTarget, a] using hearlier j)
    (by simp [oracle, VecCallData.prefixReply, vecPrefixTarget]) hnorm
  intro j
  simp only [oracle, VecCallData.prefixReply, a, vecPrefixTarget, Nat.succ_ne_zero, ↓reduceIte,
    Option.bind_some, Nat.add_sub_cancel]
  unfold operand VecCallData.prefixOperand
  dsimp only [a]
  cases vecPrefixGroupPlace L M d j with
  | none => rfl
  | some u =>
    simp only [Option.map_some, Option.elim_some, VecCallData.runVectorGroup]
    refine (run_relativeDigitRequests (groupSumProc L walk) (snd encUnary encNat) (d, u)
      (a.groupReply P HP.m walk d x.val line) s).trans ?_
    rw [groupSumProc, Proc.script_comap]
    exact a.run_groupDigits vectorSum_some_space P HP.m L walk d x.val u read
      line s hline hgroupNorm

/-- Run every prefix addition down to the empty sum, with supplied earlier line calls. -/
@[expose] noncomputable def VecCallData.runVectorPrefix {S : Type} (a : VecCallData)
    (P m lines walk x : ℕ) (line : VecGroupDigitCall → S → Dig × S) :
    ℕ → ℕ → S → Dig × S
  | 0, _, s => (zeroDig, s)
  | n + 1, t, s => (vectorPrefixFoldProc.script t).run
      (fun q => a.prefixReply P m lines walk x (n + 1) line
        (fun child => a.runVectorPrefix P m lines walk x line n child.place)
        (IndexedDigitOffset.decodeRequest t q)) s

open Classical in
/-- The complete prefix run returns the specified digit and restores the shared state
when all admitted earlier line calls do. -/
theorem run_vectorPrefix {P L : ℕ} [Fact P.Prime]
    {HP : FourthRootHierarchyParams 16 1 16 32 8}
    (v : VecTask P) (M walk : ℕ) (σ : Environment P 3) (x : ZMod P)
    (Z : Fin L → ℕ → Environment P 3 → ZMod P → ℝ)
    (read : ℕ → VecCallData → ℕ → Dig)
    (hread : ∀ (i : Fin L) b, b < M → ∀ env,
      (streamVal fun j => (read i ⟨.ofTask v, b, ofEnv env⟩ j).val) = Z i b env x)
    (hZ : ∀ i m env, |Z i m env x| ≤ 1) {S : Type}
    (line : VecGroupDigitCall → S → Dig × S) (s : S)
    (hline : ∀ b, b.request.context.clock < M →
      line b s = (read b.line b.request.context b.request.place, s))
    (n t : ℕ) (hn : n ≤ groups M) :
    let a : VecCallData := ⟨.ofTask v, M, ofEnv σ⟩
    let operand i := a.prefixOperand P HP.m L walk x.val i read
    a.runVectorPrefix P HP.m L walk x.val line n t s = (prefixFoldDigits operand n t, s) := by
  intro a operand
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [VecCallData.runVectorPrefix]
    refine run_vectorPrefixFoldProc (HP := HP) v M walk n t σ x Z read hread hZ (by omega)
      line (fun child => a.runVectorPrefix P HP.m L walk x.val line n child.place) s ?_ ?_
    · intro i _ j b hb
      apply hline
      have hd := dyadicSlack_pos (groups M) n
      have he := a.groupDigitRequest_clock_add_slack_le P HP.m walk (dyadicSlack (groups M) n)
        x.val i j hb
      change b.request.context.clock + dyadicSlack (groups M) n ≤ M at he
      omega
    · exact fun j => ih j (by omega)

open Classical in
private theorem slackPrefix_vecTable_mul {P L : ℕ} [Fact P.Prime]
    {HP : FourthRootHierarchyParams 16 1 16 32 8} (v : VecTask P)
    (M walk d : ℕ) (σ : Environment P 3) (x : ZMod P) (U : ℝ)
    (Z : Fin L → ℕ → Environment P 3 → ZMod P → ℝ) :
    slackPrefix (v.frame.walk (copyBase P HP) 0) walk M 2 univ (fun _ => 0)
      (fun i b => vecTable (fun env z => U * Z i b env z)) d σ x 0 =
      U * slackPrefix (v.frame.walk (copyBase P HP) 0) walk M 2 univ (fun _ => 0)
        (fun i b => vecTable (Z i b)) d σ x 0 := by
  simp only [slackPrefix, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun b _ => ?_
  have he :
      (fun env z w => vecTable (fun τ u => U * Z i (b + 1) τ u) env z w -
        vecTable (fun τ u => U * Z i b τ u) env z w) =
      U • (fun env z w => vecTable (Z i (b + 1)) env z w - vecTable (Z i b) env z w) := by
    funext env z w
    by_cases hw : w = 0 <;> simp [vecTable, hw, mul_sub]
  rw [he, conditionalWalk_smul]

/-- Empty request, or the framed finite operand index followed by the binary digit place. -/
noncomputable abbrev encVectorClampRequest : Option (Fin 2 × ℕ) ↪ List Bool :=
  encOption (encPair (encFinite (Fin 2)) encNat)

private theorem vectorClamp_some_space :
    ComputableInSpace (some : Fin 2 × ℕ → Option (Fin 2 × ℕ))
      (encPair (encFinite (Fin 2)) encNat) encVectorClampRequest fun q =>
        (encPair (encFinite (Fin 2)) encNat q).length :=
  budget_optionSome (budget_id (.refl _))

/-- The native maximum scan for the zero stream and the shifted prefix. -/
noncomputable def vectorClampProc : Proc encNat encVectorClampRequest encDig encDig :=
  maxAut.proc encVectorClampRequest encDig toDig zeroDig vectorClamp_some_space

private def vectorClampOperands (input : ℕ → Dig) (shift : ℕ) : Fin 2 → ℕ → Dig :=
  ![fun _ => zeroDig, shiftClipDigit shift input]

/-- Restore the input scale and clamp the stream to `[0, 1]`. -/
def vectorClampDigit (input : ℕ → Dig) (shift t : ℕ) : Dig :=
  toDig (maxAut.digit (vectorClampOperands input shift) t)

/-- The two native scans clamp the scaled stream to the ordinary unit interval. -/
theorem vectorClampDigit_value (input : ℕ → Dig) (shift : ℕ) :
    (streamVal fun t => (vectorClampDigit input shift t).val) =
      max 0 (min 1 ((2 : ℝ) ^ shift * streamVal (fun t => (input t).val))) := by
  let operands := vectorClampOperands input shift
  have hzero : (streamVal fun j => (operands 0 j).val) = 0 := by
    simp [operands, vectorClampOperands, streamVal, zeroDig]
  have hb : ∀ i, |streamVal (fun t => (operands i t).val)| ≤ 1 := by
    intro i
    fin_cases i
    · change |streamVal (fun j => (operands 0 j).val)| ≤ 1
      rw [hzero, abs_zero]
      exact zero_le_one
    · change |streamVal (fun t => (shiftClipDigit shift input t).val)| ≤ 1
      rw [shiftClipDigit_value]
      exact abs_shiftClipVal_le_one _ _
  obtain ⟨hdigits, hvalue⟩ := maxAut_spec operands hb
  change (streamVal fun t => (toDig (maxAut.digit operands t)).val) = _
  simp only [hdigits]
  rw [hvalue, hzero]
  change max (0 : ℝ) (streamVal fun t => (shiftClipDigit shift input t).val) = _
  rw [shiftClipDigit_value, shiftClipVal, zpow_natCast, ← max_assoc,
    max_eq_left (by norm_num : (-1 : ℝ) ≤ 0)]

/-- The nonzero operand of the maximum reads the prefix through the signed shift and clamp. -/
noncomputable def vectorClampReply {S : Type} (shift : ℕ) (oracle : Option ℕ → S → Dig × S)
    (q : Option (Fin 2 × ℕ)) (s : S) : Dig × S :=
  match q with
  | none => (zeroDig, s)
  | some (i, j) =>
    if i = 0 then (zeroDig, s)
    else (shiftClipProc.script (j, shift)).run oracle s

/-- The zero operand is local. The other operand is computed by running the signed
clamp on the prefix oracle, preserving the shared cursor through both scans. -/
theorem run_vectorClampProc {S : Type} (input : ℕ → Dig) (shift t : ℕ)
    (oracle : Option ℕ → S → Dig × S) (s : S)
    (hinput : ∀ j ≤ t + shift + 8, oracle (some j) s = (input j, s))
    (hnoop : (oracle none s).2 = s) :
    (vectorClampProc.script t).run (vectorClampReply shift oracle) s =
      (vectorClampDigit input shift t, s) := by
  let V := vectorClampOperands input shift
  let reply := vectorClampReply shift oracle
  let ideal (q : Option (Fin 2 × ℕ)) (state : S) :=
    (q.elim zeroDig (fun (i, j) => V i j), state)
  have hreply (z : vectorClampProc.Z) (q : Option (Fin 2 × ℕ))
      (h : vectorClampProc.Saves t z q) : reply q s = ideal q s := by
    obtain _ | ⟨i, j⟩ := q
    · rfl
    have hj := maxAut.place_le_of_saves encVectorClampRequest encDig toDig zeroDig
      vectorClamp_some_space h
    fin_cases i
    · rfl
    · exact run_shiftClipProc j shift (fun b hb => hinput b (by omega)) hnoop
  have hagree (p : Script (Option (Fin 2 × ℕ)) Dig Dig)
      (c : vectorClampProc.Z × Option Dig)
      (h : Script.Follows (fun a => vectorClampProc.view (t, a))
        (vectorClampProc.Saves t) p c) : p.run reply s = p.run ideal s := by
    induction p generalizing c with
    | pure _ => rfl
    | liftBind q next ih =>
      obtain ⟨z, -, hsave, hnext⟩ := h
      change Script.run reply (next (reply q s).1) (reply q s).2 =
        Script.run ideal (next (ideal q s).1) (ideal q s).2
      rw [hreply z q hsave]
      exact ih (ideal q s).1 _ (hnext _)
  change (vectorClampProc.script t).run reply s = _
  rw [hagree _ _ (vectorClampProc.follows t)]
  exact maxAut.run_proc encVectorClampRequest encDig toDig zeroDig vectorClamp_some_space
    V (fun _ _ => rfl) rfl t

/-- The maximum scan charges its saved frame to the distance from its last input place. -/
theorem vectorClampProc_frame :
    ∃ C : ℕ, ∀ {t j : ℕ} {i : Fin 2} {z : vectorClampProc.Z},
      vectorClampProc.Saves t z (some (i, j)) →
      j ≤ t + 4 ∧ (vectorClampProc.enc z).length ≤ 4 * (t + 4 - j) + C := by
  refine ⟨8 * Nat.card (DigitAutomaton.Store 2 Dig (Cmp × ZMod 256 × ZMod 256)) + 24, ?_⟩
  intro t j i z h
  have hj := maxAut.place_le_of_saves encVectorClampRequest encDig toDig zeroDig
    vectorClamp_some_space h
  have hlen := maxAut.length_saves_le encVectorClampRequest encDig toDig zeroDig
    vectorClamp_some_space t z i j h
  have hsize := length_encNat_le_self (t + 4 - j)
  exact ⟨hj, hlen.trans (by omega)⟩

/-- On a call through the maximum, signed clamp, and group alignment, the two
clamp frames are paid by the distance to the group digit and its local slack. -/
theorem vectorClamp_group_bounds :
    ∃ C : ℕ, ∀ {lines M i lineScale t j b b' u : ℕ}
      {z : vectorClampProc.Z} {w : shiftClipProc.Z},
      let d := dyadicSlack (groups M) i
      i < groups M →
      vectorClampProc.Saves t z (some (1, j)) →
      shiftClipProc.Saves (j, lineScale + vecPrefixScale lines M) w (some b) →
      b' ≤ b + 5 * (groups M - i) →
      vecPrefixGroupPlace lines M d b' = some u →
      u ≤ t + lineScale + vecGroupScale lines d + 8 + 5 * d ∧
        (vectorClampProc.enc z).length + (shiftClipProc.enc w).length ≤
          4 * (t + lineScale + vecGroupScale lines d + 8 + 5 * d - u) + C := by
  obtain ⟨C, hC⟩ := vectorClampProc_frame
  obtain ⟨D, hD⟩ := vectorPrefix_clamp_group_bounds
  refine ⟨C + D, ?_⟩
  intro lines M i lineScale t j b b' u z w d hi hz hw hlook halign
  obtain ⟨hj, hmax⟩ := hC hz
  obtain ⟨hu, hshift⟩ := hD hi hw hlook halign
  dsimp only [d]
  exact ⟨by omega, by omega⟩

/-- Restore the line and prefix scales and clamp the resulting vector entry to `[0, 1]`. -/
noncomputable def VecCallData.estimateDigits (a : VecCallData)
    (P m lines walk lineScale x : ℕ) (read : ℕ → VecCallData → ℕ → Dig) (t : ℕ) : Dig :=
  vectorClampDigit (a.prefixDigits P m lines walk x read)
    (lineScale + vecPrefixScale lines a.clock) t

/-- Run the vector prefix and final clamp from the guarded earlier line reads. -/
noncomputable def VecCallData.runVectorEstimatePrefix {S : Type} (a : VecCallData)
    (P m lines walk lineScale x t : ℕ) (line : VecGroupDigitCall → S → Dig × S)
    (s : S) : Dig × S :=
  let readPrefix (q : Option ℕ) (state : S) := match q with
    | none => (zeroDig, state)
    | some j => a.runVectorPrefix P m lines walk x line (groups a.clock) j state
  let shift := lineScale + vecPrefixScale lines a.clock
  (vectorClampProc.script t).run (vectorClampReply shift readPrefix) s

open Classical in
/-- The full prefix and clamp produce the vector estimate digit. The earlier line
callbacks must return the specified digits and restore the caller's state. -/
theorem run_vectorEstimatePrefix {P L : ℕ} [Fact P.Prime]
    {HP : FourthRootHierarchyParams 16 1 16 32 8}
    (v : VecTask P) (M walk lineScale t : ℕ) (σ : Environment P 3) (x : ZMod P)
    (Z : Fin L → ℕ → Environment P 3 → ZMod P → ℝ)
    (read : ℕ → VecCallData → ℕ → Dig)
    (hread : ∀ (i : Fin L) b, b < M → ∀ env,
      (streamVal fun j => (read i ⟨.ofTask v, b, ofEnv env⟩ j).val) = Z i b env x)
    (hZ : ∀ i m env, |Z i m env x| ≤ 1) {S : Type}
    (line : VecGroupDigitCall → S → Dig × S) (s : S)
    (hline : ∀ b, b.request.context.clock < M →
      line b s = (read b.line b.request.context b.request.place, s)) :
    let a : VecCallData := ⟨.ofTask v, M, ofEnv σ⟩
    a.runVectorEstimatePrefix P HP.m L walk lineScale x.val t line s =
      (a.estimateDigits P HP.m L walk lineScale x.val read t, s) := by
  intro a
  unfold VecCallData.runVectorEstimatePrefix VecCallData.estimateDigits
  refine run_vectorClampProc _ _ t _ s (fun j _ => ?_) rfl
  exact run_vectorPrefix (HP := HP) v M walk σ x Z read hread hZ line s hline (groups M) j le_rfl

open Classical in
/-- The digit stream equals the vector estimate for the original line unit. The reads
are the lines divided by `2 ^ lineScale`; each such normalized line has magnitude at most one. -/
theorem estimateDigits_value {P L : ℕ} [Fact P.Prime]
    {HP : FourthRootHierarchyParams 16 1 16 32 8}
    (v : VecTask P) (M walk lineScale : ℕ) (σ : Environment P 3) (x : ZMod P)
    (Z : Fin L → ℕ → Environment P 3 → ZMod P → ℝ) (read : ℕ → VecCallData → ℕ → Dig)
    (hread : ∀ (i : Fin L) b, b < M → ∀ env,
      (streamVal fun t => (read i ⟨.ofTask v, b, ofEnv env⟩ t).val) = Z i b env x)
    (hZ : ∀ i m env, |Z i m env x| ≤ 1) :
    let a : VecCallData := ⟨.ofTask v, M, ofEnv σ⟩
    (streamVal fun t => (a.estimateDigits P HP.m L walk lineScale x.val read t).val) =
      vecEstimate v.frame (copyBase P HP) walk M univ
        (fun i b env z => (2 : ℝ) ^ lineScale * Z i b env z) σ x := by
  intro a
  let y := a.prefixDigits P HP.m L walk x.val read
  let s := lineScale + vecPrefixScale L M
  let U : ℝ := 2 ^ lineScale
  let V := slackPrefix (v.frame.walk (copyBase P HP) 0) walk M 2 univ
    (fun _ => 0) (fun i b => vecTable (Z i b)) 1 σ x 0
  have hy : (2 : ℝ) ^ s * streamVal (fun t => (y t).val) = U * V := by
    rw [pow_add, mul_assoc]
    exact congrArg (U * ·) (prefixDigits_spec (HP := HP) v M walk σ x Z read hread hZ).2
  change (streamVal fun t => (vectorClampDigit y s t).val) = _
  rw [vectorClampDigit_value, hy, vecEstimate, slackPrefix_vecTable_mul]

end Matrix.HierarchyParams.H4RankEnvironment
