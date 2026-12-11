/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RetentionDigits
public import CslibFrontier.Computability.StreamArithmetic.ShiftClipProc
public import CslibFrontier.Computability.StreamArithmetic.RelativeRequest
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import Mathlib.Tactic.Ring

/-!
# Input digits of a group of the estimator row

An input entry adds an entry of the previous clamped row and a descriptor increment. The
increment is supplied in the current group's clamp unit, so its digit requests are delayed by
three times the slack before averaging. In the first group the previous row is zero and requests
for its digits are suppressed.

## Main results

* `run_retentionInputProc`: the digit procedure preserves the state and implements the sum.
* `retentionInputDigit_value` and `RetentionInputDigits.ofClamped_values`: the input streams
  represent the mathematical entry and default.
* `retentionInputProc_saves`: the frame length is constant, and the requests stay within
  bounded lookahead of the input clock.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib.RowCompression Cslib.SignedDigitStream Cslib.StreamArithmetic Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace

/-- Reconstructed parameters of one input digit at a fixed position and signal. -/
structure RetentionInputQuery where
  /-- Whether the row has no preceding group. -/
  first : Bool
  /-- The current group's slack. -/
  slack : ℕ
  /-- The digit place in the common input unit. -/
  place : ℕ

/-- The first-group flag, binary slack and binary digit place, in that order. -/
enc_structure encRetentionInputQuery : RetentionInputQuery where
  first : encBool, slack : encNat, place : encNat

/-- Translate an operand request of the sum. A left digit reads the previous group, and a
right digit reads the increment at its own place. The empty request returns a zero digit. -/
def retentionInputRequest (q : RetentionInputQuery) : Option (ℕ × ℕ) → Option (ℕ × ℕ)
  | none => none
  | some (0, t) => if q.first then none else some (0, t)
  | some (1, t) => if 3 * q.slack ≤ t then some (1, t - 3 * q.slack) else none
  | some (_, _) => none

private theorem retentionInputRequest_space :
    ComputableInSpace (fun x : RetentionInputQuery × Option (ℕ × ℕ) =>
      retentionInputRequest x.1 x.2) (encPair encRetentionInputQuery encIndexedDigitRequest)
      encIndexedDigitRequest
      fun x => (encPair encRetentionInputQuery encIndexedDigitRequest x).length := by
  have p := fst encRetentionInputQuery (encPair encNat encNat)
  have i := (snd encRetentionInputQuery (encPair encNat encNat)).fst'
  have t := (snd encRetentionInputQuery (encPair encNat encNat)).snd'
  have d := budget_natMul (budget_const 3) (encRetentionInputQuery_slack_budget p)
  refine (optionElimSnd (budget_const (encB := encIndexedDigitRequest) none)
    (budget_ite (budget_natEq i (budget_const 0))
      (budget_ite (encRetentionInputQuery_first_budget p) (budget_const none)
        (budget_optionSome (budget_prod (budget_const 0) t)))
      (budget_ite (budget_natEq i (budget_const 1))
        (budget_ite (budget_natLe d t)
          (budget_optionSome (budget_prod (budget_const 1) (budget_natSub t d)))
          (budget_const none)) (budget_const none)))).of_enc_eq ?_
  rintro ⟨q, _ | ⟨_ | _ | i, t⟩⟩ <;> simp [retentionInputRequest]

private theorem sumRequest_space :
    ComputableInSpace (some : ℕ × ℕ → Option (ℕ × ℕ)) (encPair encNat encNat) encIndexedDigitRequest
      fun x => (encPair encNat encNat x).length :=
  budget_optionSome (budget_id (.refl _))

private def sumParams (q : RetentionInputQuery) : SumDigPar := (q.place, 0, 1, 2)

private theorem sumParams_space : ComputableInSpace sumParams encRetentionInputQuery encSumDigPar
    fun q => (encRetentionInputQuery q).length :=
  budget_prod (encRetentionInputQuery_place_budget (budget_id (.refl _))) (budget_const (0, 1, 2))

private noncomputable def retentionInputAbsolute :
    Proc encRetentionInputQuery encIndexedDigitRequest encDig encDig :=
  ((sumProc encDig sumRequest_space).comap sumParams sumParams_space).mapAsk
    (fun x => retentionInputRequest x.1 x.2) retentionInputRequest_space

/-- A digit of the input entry, obtained by averaging the suitably scaled operands.
Operand places are saved relative to the requested digit. -/
noncomputable def retentionInputProc :
    Proc encRetentionInputQuery (encOption encIndexedDigitOffset) encDig encDig :=
  relativeDigitRequests retentionInputAbsolute
    (encRetentionInputQuery_place_budget (budget_id (.refl _)))

private def inputOperand (first : Bool) (d : ℕ) (previous increment : ℕ → Dig) (i t : ℕ) : Dig :=
  (retentionInputRequest ⟨first, d, 0⟩ (some (i, t))).elim zeroDig fun (b, j) =>
    if b = 1 then increment j else previous j

/-- The output stream of input digits with the supplied previous-entry and increment streams. -/
noncomputable def retentionInputDigit (first : Bool) (d : ℕ) (previous increment : ℕ → Dig)
    (t : ℕ) : Dig :=
  sumDigits (inputOperand first d previous increment) 2 0 1 t

private theorem streamVal_pad (d : ℕ) (x : ℕ → Dig) :
    (streamVal fun t => (if d ≤ t then x (t - d) else zeroDig).val) =
      ((2 : ℝ) ^ d)⁻¹ * streamVal (fun t => (x t).val) := by
  let y (t : ℕ) := if d ≤ t then x (t - d) else zeroDig
  have h := (isSignedStream_val y).summable.sum_add_tsum_nat_add d
  have hzero : ∑ t ∈ Finset.range d, ((y t).val : ℝ) / (2 : ℝ) ^ t = 0 :=
    Finset.sum_eq_zero fun t ht => by simp [y, not_le_of_gt (Finset.mem_range.mp ht), zeroDig]
  have htail (t : ℕ) : ((y (t + d)).val : ℝ) / (2 : ℝ) ^ (t + d) =
      ((2 : ℝ) ^ d)⁻¹ * ((x t).val : ℝ) / (2 : ℝ) ^ t := by
    simp only [y, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, pow_add]
    ring
  change (streamVal fun t => (y t).val) = _
  unfold streamVal
  rw [← h, hzero, zero_add]
  simp only [htail, mul_div_assoc, tsum_mul_left]

private theorem input_sum (first : Bool) (d : ℕ) (previous increment : ℕ → Dig) :
    (2 : ℝ) ^ 0 / 2 ^ 1 *
        ∑ i ∈ Finset.range 2,
          streamVal (fun t => (inputOperand first d previous increment i t).val) =
      ((if first then 0 else streamVal (fun t => (previous t).val)) +
        ((2 : ℝ) ^ (3 * d))⁻¹ * streamVal (fun t => (increment t).val)) / 2 := by
  have h₀ : (streamVal fun t => (inputOperand first d previous increment 0 t).val) =
      if first then 0 else streamVal (fun t => (previous t).val) := by
    cases first <;> simp [inputOperand, retentionInputRequest, streamVal, zeroDig]
  have h₁ : (streamVal fun t => (inputOperand first d previous increment 1 t).val) =
      ((2 : ℝ) ^ (3 * d))⁻¹ * streamVal (fun t => (increment t).val) := by
    rw [← streamVal_pad]
    congr 1
    funext t
    by_cases h : 3 * d ≤ t <;> simp [inputOperand, retentionInputRequest, h]
  norm_num [Finset.sum_range_succ, h₀, h₁, div_eq_mul_inv, mul_comm, add_comm]

private theorem input_sum_bound (first : Bool) (d : ℕ) (previous increment : ℕ → Dig)
    (hprev : first = false → |streamVal fun t => (previous t).val| ≤ 1)
    (hinc : |streamVal fun t => (increment t).val| ≤ 1) :
    |(2 : ℝ) ^ 0 / 2 ^ 1 *
        ∑ i ∈ Finset.range 2,
          streamVal (fun t => (inputOperand first d previous increment i t).val)| ≤ 1 := by
  rw [input_sum, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  have hp : |if first then (0 : ℝ) else streamVal (fun t => (previous t).val)| ≤ 1 := by
    cases first <;> simp_all
  have hc : ((2 : ℝ) ^ (3 * d))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hinv : 0 ≤ ((2 : ℝ) ^ (3 * d))⁻¹ := by positivity
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_of_nonneg hinv]
  linarith [mul_le_mul hc hinc (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)]

/-- The input stream has value in `[-1, 1]` when both numbered operands do. -/
theorem retentionInputDigit_norm (first : Bool) (d : ℕ) (previous increment : ℕ → Dig)
    (hprev : first = false → |streamVal fun t => (previous t).val| ≤ 1)
    (hinc : |streamVal fun t => (increment t).val| ≤ 1) :
    |streamVal (fun t => (retentionInputDigit first d previous increment t).val)| ≤ 1 := by
  have bound := input_sum_bound first d previous increment hprev hinc
  unfold retentionInputDigit
  rw [streamVal_sumDigits _ (by decide) bound]
  exact bound

/-- The input-digit procedure reads both streams in their clamp units and preserves the state.
The first group needs no previous-entry replies. -/
theorem run_retentionInputProc {S : Type} (q : RetentionInputQuery)
    (previous increment : ℕ → Dig) (oracle : Option IndexedDigitOffset → S → Dig × S) (s : S)
    (hprev : q.first = false → |streamVal fun t => (previous t).val| ≤ 1)
    (hinc : |streamVal fun t => (increment t).val| ≤ 1)
    (h₀ : q.first = false → ∀ t,
      oracle (IndexedDigitOffset.ofRequest q.place (some (0, t))) s = (previous t, s))
    (h₁ : ∀ t,
      oracle (IndexedDigitOffset.ofRequest q.place (some (1, t))) s = (increment t, s))
    (hn : oracle none s = (zeroDig, s)) :
    (retentionInputProc.script q).run oracle s =
      (retentionInputDigit q.first q.slack previous increment q.place, s) := by
  rw [retentionInputProc, run_relativeDigitRequests_encoded]
  dsimp only [retentionInputAbsolute, Proc.mapAsk]
  rw [Proc.script_comap, Proc.run_mapAsk _ _ (fun _ _ => rfl)]
  have hz : oracle (IndexedDigitOffset.ofRequest q.place none) s = (zeroDig, s) := hn
  have h (i t : ℕ) :
      oracle (IndexedDigitOffset.ofRequest q.place (retentionInputRequest q (some (i, t)))) s =
      (inputOperand q.first q.slack previous increment i t, s) := by
    rcases i with _ | _ | i
    · cases hq : q.first <;> simp [inputOperand, retentionInputRequest, hq, h₀, hz]
    · by_cases ht : 3 * q.slack ≤ t <;> simp [inputOperand, retentionInputRequest, ht, h₁, hz]
    · simp [inputOperand, retentionInputRequest, hz]
  have hnone :
      (oracle (IndexedDigitOffset.ofRequest q.place (retentionInputRequest q none)) s).2 = s :=
    congrArg Prod.snd hn
  exact run_sumProc encDig sumRequest_space (sumParams q) (fun i _ t => h i t) hnone
    (show 2 ≤ 2 ^ 1 by decide) (input_sum_bound q.first q.slack previous increment hprev hinc)

/-- The input digit stream represents the sum of the previous entry and the increment in the
common input unit. At group zero the previous entry is interpreted as zero. -/
theorem retentionInputDigit_value (b d : ℕ) (first : Bool) (previous increment : ℕ → Dig)
    {old δ : ℝ}
    (hprev : first = false → |streamVal fun t => (previous t).val| ≤ 1)
    (hinc : |streamVal fun t => (increment t).val| ≤ 1)
    (hold : (2 : ℝ) ^ (b + 6 * d) *
      (if first then 0 else streamVal (fun t => (previous t).val)) = old)
    (hδ : (2 : ℝ) ^ (b + 3 * d) * streamVal (fun t => (increment t).val) = δ) :
    (2 : ℝ) ^ retentionInputExp b d *
        streamVal (fun t => (retentionInputDigit first d previous increment t).val) = old + δ := by
  unfold retentionInputDigit
  rw [streamVal_sumDigits _ (by decide) (input_sum_bound first d previous increment hprev hinc),
    input_sum, retentionInputExp, ← hold, ← hδ]
  rw [pow_succ]
  have hpow : b + 6 * d = b + 3 * d + 3 * d := by omega
  rw [hpow, pow_add (2 : ℝ) (b + 3 * d) (3 * d)]
  field_simp

/-- The clamped digits of a selected entry in the current group's clamp unit.
The input stream may come from the row input or from the buffered default calculation. -/
theorem clampRetentionInputDigit_value (b d : ℕ) {input : ℕ → Dig} {x : ℝ}
    (hx : (2 : ℝ) ^ retentionInputExp b d * streamVal (fun t => (input t).val) = x) :
    let R : ℝ := 2 ^ (b + 3 * d)
    R * streamVal (fun t => (shiftClipDigit (3 * d + 1) input t).val) =
      max (-R) (min R x) := by
  intro R
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hscale : R * (2 : ℝ) ^ (3 * d + 1) = (2 : ℝ) ^ retentionInputExp b d := by
    dsimp only [R]
    rw [← pow_add]
    congr 1
    unfold retentionInputExp
    omega
  exact shiftClipDigit_value_mul _ hR (hscale ▸ hx)

/-- Construct the comparison operands from streams in their respective clamp units.
The old default is a stream in the previous group's unit, half of the new input unit. -/
@[expose]
noncomputable def RetentionInputDigits.ofClamped {ι : Type} (j d : ℕ)
    (previous increment : ι → Fin 2 → ℕ → Dig) (default : ℕ → Dig) : RetentionInputDigits ι where
  entry y i := retentionInputDigit (decide (j = 0)) d (previous y i) (increment y i)
  oldDefault t := if j ≠ 0 ∧ 1 ≤ t then default (t - 1) else zeroDig

/-- The clamped-row streams supply the mathematical entry and old-default operands of the
retention test. The first group requires only increment streams. -/
theorem RetentionInputDigits.ofClamped_values {ι : Type} {mask : Finset ι}
    {n K : ℕ → ℕ} {ρ : ℕ → ℝ} {Δ : ℕ → ι → Fin 2 → ℝ} {b M j : ℕ}
    (hj : j < groups M) (previous increment : ι → Fin 2 → ℕ → Dig) (default : ℕ → Dig)
    (hΔ : ∀ y i, |Δ j y i| ≤ clampRange b M j) :
    let d := dyadicSlack (groups M) j
    let R := clampRange b M
    let U : ℝ := 2 ^ retentionInputExp b d
    let a := CandidateRow.state mask n K ρ R Δ j
    let x := ofClamped j d previous increment default
    (j ≠ 0 → ∀ y i, R (j - 1) * streamVal (fun t => (previous y i t).val) = a.row y i) →
    (j ≠ 0 → R (j - 1) * streamVal (fun t => (default t).val) = a.defaultValue) →
    (∀ y i, R j * streamVal (fun t => (increment y i t).val) = Δ j y i) →
    (∀ y i, U * streamVal (fun t => (x.entry y i t).val) =
      CandidateRow.input mask n K ρ R Δ j y i) ∧
      U * streamVal (fun t => (x.oldDefault t).val) = a.defaultValue := by
  intro d R U a x hprev hz hinc
  have hpos k : 0 < R k := by unfold R clampRange; positivity
  have hnorm {u v w : ℝ} (hu : 0 < u) (h : u * v = w) (hw : |w| ≤ u) : |v| ≤ 1 := by
    rw [← h, abs_mul, abs_of_pos hu] at hw
    exact (mul_le_mul_iff_right₀ hu).mp (by simpa only [mul_one] using hw)
  have hscale (h : j ≠ 0) : R (j - 1) = (2 : ℝ) ^ (b + 6 * d) := by
    have hs : dyadicSlack (groups M) (j - 1) = 2 * d := by
      have he : j - 1 + 1 = j := by omega
      have hh := dyadicSlack_succ (m := groups M) (show j - 1 + 1 < groups M by omega)
      simpa only [he, d] using hh
    simp only [R, clampRange, hs]
    congr 1
    omega
  constructor
  · intro y i
    apply retentionInputDigit_value
    · intro h
      have hne : j ≠ 0 := of_decide_eq_false h
      refine hnorm (hpos _) (hprev hne y i) ?_
      have he : j - 1 + 1 = j := by omega
      simpa only [he] using abs_clampedIterate_le (s := mask) (n := n) (K := K) (ρ := ρ)
        (Δ := Δ) (⟨0, 0⟩ : State ι) (j - 1) (hpos _).le y i
    · exact hnorm (hpos _) (hinc y i) (hΔ y i)
    · by_cases h : j = 0
      · subst j
        simp [clampedIterate]
      · simpa only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, ← hscale h] using hprev h y i
    · exact hinc y i
  · by_cases h : j = 0
    · subst j
      simp [x, ofClamped, streamVal, zeroDig, a, clampedIterate]
    · have hpad : (streamVal fun t => (x.oldDefault t).val) =
          ((2 : ℝ) ^ (1 : ℕ))⁻¹ * streamVal (fun t => (default t).val) := by
        simpa only [x, ofClamped, and_iff_right h] using streamVal_pad 1 default
      rw [hpad, ← hz h, hscale h]
      dsimp only [U, retentionInputExp]
      rw [pow_succ]
      norm_num
      ring

private theorem retentionInputAbsolute_saves {q : RetentionInputQuery}
    {z : retentionInputAbsolute.Z} {r : Option (ℕ × ℕ)} (h : retentionInputAbsolute.Saves q z r) :
    (retentionInputAbsolute.enc z).length ≤ 134 ∧
      (r = none ∨
        (∃ t ≤ q.place + 4, q.place ≤ t + 5 ∧ q.first = false ∧ r = some (0, t)) ∨
        ∃ t, t + 3 * q.slack ≤ q.place + 4 ∧ q.place ≤ t + 3 * q.slack + 5 ∧
          r = some (1, t)) := by
  obtain ⟨req, hs, hr⟩ := h
  have hw := length_sumProc_le_width encDig sumRequest_space (t := q.place) (v := 0) (r := 1)
    (N := 2) hs
  refine ⟨hw.trans (by decide), ?_⟩
  obtain _ | ⟨i, t⟩ := req
  · exact .inl hr
  have hb := length_sumProc_le encDig sumRequest_space (c := sumParams q) hs
  have hi : i < 2 := hb.2.1
  have ht : t ≤ q.place + 4 := by simpa [sumParams] using hb.2.2.1
  have ht' : q.place ≤ t + 5 := by simpa [sumParams] using hb.2.2.2
  interval_cases i
  · cases hq : q.first with
    | false => exact .inr (.inl ⟨t, ht, ht', rfl, by simpa [retentionInputRequest, hq] using hr⟩)
    | true => exact .inl (by simpa [retentionInputRequest, hq] using hr)
  · by_cases hd : 3 * q.slack ≤ t
    · exact .inr (.inr ⟨t - 3 * q.slack, by omega, by omega,
        by simpa [retentionInputRequest, hd] using hr⟩)
    · exact .inl (by simpa [retentionInputRequest, hd] using hr)

/-- The saved frame and relative request fit in space linear in slack. The decoded request
either reads the preceding group or asks for the increment at the place before the delay. -/
theorem retentionInputProc_saves {q : RetentionInputQuery} {z : retentionInputProc.Z}
    {r : Option IndexedDigitOffset} (h : retentionInputProc.Saves q z r) :
    (retentionInputProc.enc z).length + ((encOption encIndexedDigitOffset) r).length + 1 ≤
        3 * q.slack + 147 ∧
      (r = none ∨
        (∃ t ≤ q.place + 4, q.place ≤ t + 5 ∧ q.first = false ∧
          IndexedDigitOffset.decodeRequest q.place r = some (0, t)) ∨
        ∃ t, t + 3 * q.slack ≤ q.place + 4 ∧ q.place ≤ t + 3 * q.slack + 5 ∧
          IndexedDigitOffset.decodeRequest q.place r = some (1, t)) := by
  obtain ⟨absolute, ha, rfl⟩ := h
  obtain ⟨hlen, hr⟩ := retentionInputAbsolute_saves ha
  change (retentionInputProc.enc z).length ≤ 134 at hlen
  have hframe (i t : ℕ) (hi : i.size ≤ 1) (h₁ : t ≤ q.place + (3 * q.slack + 5))
      (h₂ : q.place ≤ t + (3 * q.slack + 5)) :
      (retentionInputProc.enc z).length + ((encOption encIndexedDigitOffset)
        (IndexedDigitOffset.ofRequest q.place (some (i, t)))).length + 1 ≤
        3 * q.slack + 147 := by
    have hr := IndexedDigitOffset.length_ofRequest q.place i t _ h₁ h₂
    have hd : (3 * q.slack + 5).size ≤ 3 * q.slack + 5 := by
      rw [← length_encNat_eq_size]
      exact length_encNat_le_self _
    omega
  rcases hr with rfl | ⟨t, h₁, h₂, hf, rfl⟩ | ⟨t, h₁, h₂, rfl⟩
  · have hq : ((encOption encIndexedDigitOffset)
        (IndexedDigitOffset.ofRequest q.place none)).length = 0 := rfl
    refine ⟨?_, .inl rfl⟩
    change (retentionInputProc.enc z).length + ((encOption encIndexedDigitOffset)
      (IndexedDigitOffset.ofRequest q.place none)).length + 1 ≤ _
    omega
  · exact ⟨hframe 0 t (by decide) (by omega) (by omega),
      .inr (.inl ⟨t, h₁, h₂, hf, IndexedDigitOffset.decodeRequest_ofRequest _ _⟩)⟩
  · exact ⟨hframe 1 t (by decide) (by omega) (by omega),
      .inr (.inr ⟨t, h₁, h₂, IndexedDigitOffset.decodeRequest_ofRequest _ _⟩)⟩

end Matrix.HierarchyParams.H4RankEnvironment
