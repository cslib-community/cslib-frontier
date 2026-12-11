/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorSpace
public import CslibFrontier.Computability.StreamArithmetic.NumProc
public import CslibFrontier.Computability.StreamArithmetic.RelativeRequest
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Summing descriptors for a group of an estimator row

To obtain an increment at a position, the digit procedure asks for each descriptor's
contribution at that position. The descriptor oracle supplies zero when the term does not end
there. All streams are in the current group's clamp unit, so there is no net scaling in the sum.

## Main results

* `run_descriptorIncrementProc`: computing the sum preserves the shared state.
* `descriptorIncrementDigit_value`: the output stream represents the group's increment.
* `descriptorIncrementProc_saves`: the frame length and digit lookahead are linear in the slack.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Finset Cslib.RowCompression NormalizedMoments Cslib.SignedDigitStream Cslib.StreamArithmetic
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

/-- The reconstructed parameters for an increment at a fixed row position and signal. -/
structure DescriptorIncrementQuery where
  /-- The slack of the group. -/
  slack : ℕ
  /-- The place of the digit. -/
  place : ℕ

/-- Frame unary group slack followed by the binary digit place. -/
enc_structure encDescriptorIncrementQuery : DescriptorIncrementQuery where
  slack : encUnary, place : encNat

/-- A width for the sum residue that covers the logarithm of the descriptor count. -/
@[expose] def descriptorSumWidth (m l N d : ℕ) : ℕ :=
  (80 * l + 2 * N + kindCount m + 2) * (d + 1)

/-- The sum width at positive group slack scales at most linearly from slack one. -/
theorem descriptorSumWidth_le_mul (m l N : ℕ) {d : ℕ} (hd : 0 < d) :
    descriptorSumWidth m l N d ≤ descriptorSumWidth m l N 1 * d := by
  unfold descriptorSumWidth
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem descCount_le_width (m l N d : ℕ) : descCount m l N d ≤
    2 ^ descriptorSumWidth m l N d := by
  simpa only [descriptorSumWidth, Nat.mul_succ] using descCount_le m l N d

private def sumParams (m l N : ℕ) (q : DescriptorIncrementQuery) : SumDigPar :=
  (q.place, descriptorSumWidth m l N q.slack, descriptorSumWidth m l N q.slack,
    descCount m l N q.slack)

private theorem sumParams_space (m l N : ℕ) :
    ComputableInSpace (sumParams m l N) encDescriptorIncrementQuery encSumDigPar
      fun q => (encDescriptorIncrementQuery q).length := by
  let base := budget_id (enc := encDescriptorIncrementQuery) (BigOLe.refl _)
  have hu := encDescriptorIncrementQuery_slack_budget base
  have hd := budget_unaryToNat hu
  have hdb : (fun q : DescriptorIncrementQuery => q.slack) ≼
      fun q => (encDescriptorIncrementQuery q).length := by
    simpa only [encUnary_apply, List.length_replicate] using hu.length_le
  let c := 80 * l + 2 * N + kindCount m + 2
  have hr := budget_natMul (budget_const c) (budget_natSucc hd)
  have hrb : (fun q : DescriptorIncrementQuery => descriptorSumWidth m l N q.slack) ≼
      fun q => (encDescriptorIncrementQuery q).length :=
    .const_mul c (.add hdb (.const 1 _))
  have hru : ComputableInSpace (fun q => descriptorSumWidth m l N q.slack)
      encDescriptorIncrementQuery encUnary fun q => (encDescriptorIncrementQuery q).length :=
    budget_comp (g := fun n : ℕ => n) (of_inO ComputableInO.natToUnary) hr hrb
  exact budget_prod (encDescriptorIncrementQuery_place_budget base) (budget_prod hr
    (budget_prod hru (budget_descCount m l N hd hdb)))

private theorem some_space :
    ComputableInSpace (some : ℕ × ℕ → Option (ℕ × ℕ)) (encPair encNat encNat)
      encIndexedDigitRequest fun q => (encPair encNat encNat q).length :=
  budget_optionSome (budget_id (.refl _))

/-- Sum the contribution digits of the descriptors below the group's count. -/
noncomputable def descriptorIncrementProc (m l N : ℕ) :
    Proc encDescriptorIncrementQuery (encOption encIndexedDigitOffset) encDig encDig :=
  relativeDigitRequests
    ((sumProc encDig some_space).comap (sumParams m l N) (sumParams_space m l N))
    (encDescriptorIncrementQuery_place_budget (budget_id (.refl _)))

/-- The digit of the sum of the contributions, in the same unit as its operands. -/
def descriptorIncrementDigit (m l N d : ℕ) (term : ℕ → ℕ → Dig) (t : ℕ) : Dig :=
  let r := descriptorSumWidth m l N d
  sumDigits term (descCount m l N d) r r t

/-- The sum procedure computes the increment digit when the aggregate is in the unit range.
Only descriptor numbers below the count need answers. -/
theorem run_descriptorIncrementProc (m l N : ℕ) (q : DescriptorIncrementQuery)
    (term : ℕ → ℕ → Dig) {S : Type} (oracle : Option IndexedDigitOffset → S → Dig × S) (s : S)
    (hterm : ∀ i < descCount m l N q.slack, ∀ t,
      oracle (IndexedDigitOffset.ofRequest q.place (some (i, t))) s = (term i t, s))
    (hn : (oracle none s).2 = s)
    (hnorm : |∑ i ∈ range (descCount m l N q.slack), streamVal (fun t => (term i t).val)| ≤ 1) :
    ((descriptorIncrementProc m l N).script q).run oracle s =
      (descriptorIncrementDigit m l N q.slack term q.place, s) := by
  rw [descriptorIncrementProc, run_relativeDigitRequests_encoded, Proc.script_comap]
  refine run_sumProc encDig some_space (sumParams m l N q) hterm hn (descCount_le_width ..) ?_
  simpa [sumParams, div_self (by positivity : (2 : ℝ) ^ descriptorSumWidth m l N q.slack ≠ 0)]
    using hnorm

/-- The sum digit stream represents the sum of the contribution streams in their shared unit. -/
theorem descriptorIncrementDigit_sum (m l N d : ℕ) (term : ℕ → ℕ → Dig)
    (hnorm : |∑ i ∈ range (descCount m l N d), streamVal (fun t => (term i t).val)| ≤ 1) :
    (streamVal fun t => (descriptorIncrementDigit m l N d term t).val) =
      ∑ i ∈ range (descCount m l N d), streamVal (fun t => (term i t).val) := by
  have h : (2 : ℝ) ^ descriptorSumWidth m l N d ≠ 0 := by positivity
  simpa only [descriptorIncrementDigit, div_self h, one_mul] using
    streamVal_sumDigits term (descCount_le_width m l N d) (v := descriptorSumWidth m l N d)
      (by simpa only [div_self h, one_mul] using hnorm)

open Classical in
/-- If each descriptor stream represents its contribution at `y`, the sum stream represents the
increment in the group's clamp unit. The normalization follows from the actual increment bound. -/
theorem descriptorIncrementDigit_value {HP : FourthRootHierarchyParams 16 1 16 32 8}
    {P N : ℕ} [Fact P.Prime] [NeZero N] {B : HierarchyBase HP} {E : ℕ → Estimates P HP}
    (ports : PortSystem B E N) (p : EstimatorParams) (τ : RowTask P HP) {M j b : ℕ}
    (σ : Environment P 3) (x y : ZMod P) (ν : Fin 2) (term : ℕ → ℕ → Dig)
    (hcover : ∀ {m}, m < M → ports.CoversRowsAt m) (hj : j < groups M)
    (hb : 32 * (scaleCount HP + 1) * lineCap HP ≤ 2 ^ b) (hζ0 : 0 ≤ p.ζ) (hζ : p.ζ ≤ 1)
    (hE : ∀ m, (E m).Shaped) :
    let d := dyadicSlack (groups M) j
    let count := descCount HP.m p.walk N d
    let U := clampRange b M j
    (∀ i < count, U * streamVal (fun t => (term i t).val) =
      if descPos ports p τ M σ x j i = some y then descVal ports p τ M σ x j i ν else 0) →
    |∑ i ∈ range count, streamVal (fun t => (term i t).val)| ≤ 1 ∧
      U * streamVal (fun t => (descriptorIncrementDigit HP.m p.walk N d term t).val) =
        rowIncrement τ.frame (copyBase P HP) p.walk p.ζ (lineSet p.roof p.pad τ)
          (lineOf B p.roof E τ) (prepEst E τ) M σ x j y ν := by
  intro d count U hterm
  have hsum : U * (∑ i ∈ range count, streamVal (fun t => (term i t).val)) =
      rowIncrement τ.frame (copyBase P HP) p.walk p.ζ (lineSet p.roof p.pad τ)
        (lineOf B p.roof E τ) (prepEst E τ) M σ x j y ν := by
    have hs := sparse_rowIncrement ports p τ σ x hcover hj ν y
    dsimp only at hs
    rw [hs, Fin.sum_univ_eq_sum_range (fun i =>
        if descPos ports p τ M σ x j i = some y then descVal ports p τ M σ x j i ν else 0) count,
      mul_sum]
    exact sum_congr rfl fun i hi => hterm i (mem_range.mp hi)
  have hbound := abs_taskRowIncrement_le_clampRange (B := B) hb hζ0 hζ hE τ σ x y hj ν
  have hU : 0 < U := by unfold U clampRange; positivity
  have hnorm : |∑ i ∈ range count, streamVal (fun t => (term i t).val)| ≤ 1 := by
    rw [← hsum, abs_mul, abs_of_pos hU] at hbound
    exact (mul_le_mul_iff_right₀ hU).mp (by simpa only [mul_one] using hbound)
  have hv := descriptorIncrementDigit_sum HP.m p.walk N d term hnorm
  exact ⟨hnorm, (congrArg (U * ·) hv).trans hsum⟩

/-- The sum saves a frame and a relative request of total length linear in group slack.
A decoded request selects an in-range descriptor and a place at most the sum width plus
four beyond the output place. It can go at most four places below the output place. -/
theorem descriptorIncrementProc_saves (m l N : ℕ) :
    ∃ C : ℕ, ∀ {q : DescriptorIncrementQuery} {z : (descriptorIncrementProc m l N).Z}
      {req : Option IndexedDigitOffset}, (descriptorIncrementProc m l N).Saves q z req →
      ((descriptorIncrementProc m l N).enc z).length +
          ((encOption encIndexedDigitOffset) req).length + 1 ≤ C * (q.slack + 1) ∧
        (req = none ∨ ∃ i < descCount m l N q.slack, ∃ t,
          IndexedDigitOffset.decodeRequest q.place req = some (i, t) ∧
            t ≤ q.place + descriptorSumWidth m l N q.slack + 4 ∧ q.place ≤ t + 4) := by
  let c := 80 * l + 2 * N + kindCount m + 2
  refine ⟨15 * c + 132, fun {q z req} h => ?_⟩
  let r := descriptorSumWidth m l N q.slack
  let count := descCount m l N q.slack
  obtain ⟨absolute, hsave, rfl⟩ := h
  have h' : (sumProc encDig some_space).Saves (q.place, r, r, count) z absolute := hsave
  have hcount : (encNat count).length ≤ r + 1 :=
    length_encNat_le_of_lt_two_pow ((descCount_le_width m l N q.slack).trans_lt
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self r)))
  have hlen := length_sumProc_le_width encDig some_space h'
  have hsize : 15 * r + 132 ≤ (15 * c + 132) * (q.slack + 1) := by
    change 15 * (c * (q.slack + 1)) + 132 ≤ (15 * c + 132) * (q.slack + 1)
    rw [← Nat.mul_assoc, Nat.add_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right 132 (Nat.succ_pos q.slack)) _
  have hframe : ((descriptorIncrementProc m l N).enc z).length ≤ 12 * r + 122 := by
    change ((sumProc encDig some_space).enc z).length ≤ _
    exact hlen.trans (by omega)
  obtain _ | ⟨i, t⟩ := absolute
  · have hs : ((encOption encIndexedDigitOffset)
        (IndexedDigitOffset.ofRequest q.place none)).length = 0 := rfl
    refine ⟨le_trans ?_ hsize, .inl rfl⟩
    change ((descriptorIncrementProc m l N).enc z).length +
      ((encOption encIndexedDigitOffset) (IndexedDigitOffset.ofRequest q.place none)).length + 1 ≤ _
    omega
  · obtain ⟨-, hi, ht, ht'⟩ := length_sumProc_le encDig some_space h'
    change q.place + r ≤ t + r + 4 at ht'
    have hwidth : i.size ≤ r := Nat.size_le.2 (hi.trans_le (descCount_le_width m l N q.slack))
    have hdist : (r + 4).size ≤ r + 4 := by
      rw [← length_encNat_eq_size]
      exact length_encNat_le_self _
    have hrequest := IndexedDigitOffset.length_ofRequest q.place i t (r + 4) (by omega) (by omega)
    refine ⟨le_trans ?_ hsize, .inr ⟨i, hi, t, ?_, ht, by omega⟩⟩
    · change ((descriptorIncrementProc m l N).enc z).length +
        ((encOption encIndexedDigitOffset)
          (IndexedDigitOffset.ofRequest q.place (some (i, t)))).length + 1 ≤ _
      omega
    · exact IndexedDigitOffset.decodeRequest_ofRequest q.place (some (i, t))

end Matrix.HierarchyParams.H4RankEnvironment
