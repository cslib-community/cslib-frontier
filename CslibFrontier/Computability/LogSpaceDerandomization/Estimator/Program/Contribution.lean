/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorDigits
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.PortDigits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Line

/-!
# The contribution of a descriptor in the shape of a gated term

The digits of the contribution of a descriptor (`Desc.contributionDigits`) are those of a gated
term (`Turing.CounterProgram.WithCalls.Digits.gateBody`,
`Turing.CounterProgram.WithCalls.Digits.termBody`): the test is whether the descriptor ends at
the requested endpoint with the requested signal, the coefficient is
`Desc.scaleNum / Desc.scaleDen` with the sign `Desc.negativeTerm`, and the operand is the value
operand `Desc.portDigits`. This is the leaf of the increment sum of a group
(`DescriptorRead.incrementDigits`, `Turing.CounterProgram.WithCalls.Digits.SumHyp`).

## Main results

* `exactBinDigit_val`, `productDigits_val`: the digits of exact and product lines in the shape
  of `Turing.CounterProgram.WithCalls.Digits.unitVarBody` and
  `Turing.CounterProgram.WithCalls.Digits.scaleBody`.
* `termExpr_digits_val`: the digits of a term as the product digits of its coefficient and its
  operand, negated for a negative term.
* `Desc.contributionDigits_of_ends`, `Desc.contributionDigits_of_not_ends`: the contribution
  digits are the digits of the term or zero, according to the endpoint test.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Cslib.SignedDigitStream Turing.CounterProgram.WithCalls.Digits

/-- **The digits of a term.** The digits of `termExpr negative num den` on a normalized operand
`z` are the product digits of `num / den` and `z`, negated if `negative`. -/
theorem termExpr_digits_val {negative : Bool} {num den : ℕ} (hnd : num ≤ den) (z : ℕ → Dig)
    (hz : |streamVal fun j => (z j).val| ≤ 1) (t : ℕ) :
    ((termExpr negative num den).digits (fun _ => z) t).val =
      (if negative then -1 else 1) *
        diffDigit (mulApprox (ratStream ((num : ℚ) / (den : ℕ))) fun j => (z j).val) t := by
  cases negative
  · simp only [termExpr, Bool.false_eq_true, ↓reduceIte, one_mul]
    exact NumExpr.digits_mul_const_val (fun _ => z) hnd (.leaf ()) hz t
  · simp only [termExpr, ↓reduceIte, neg_one_mul]
    rw [NumExpr.digits_neg_val, NumExpr.digits_mul_const_val (fun _ => z) hnd (.leaf ()) hz]
    rfl

/-- **The digits of an exact line** are those of `unitVarBody` with the flag set exactly for the
base entries `k = 0, n = 2` and `k = 1, n = 1`, and the place `c` or `c - 3`. -/
theorem exactBinDigit_val (c k n t : ℕ) :
    (exactBinDigit c k n t).val =
      unitVarX 0 1 [if k = 0 ∧ n = 2 ∨ k = 1 ∧ n = 1 then 1 else 0, if k = 0 then c else c - 3]
        t := by
  have h1 : (toDig 1).val = 1 := toDig_val (isSignedDigit_iff_le.2 (by norm_num))
  by_cases h₀ : k = 0 ∧ n = 2
  · obtain ⟨rfl, rfl⟩ := h₀
    by_cases ht : t = c <;> simp [exactBinDigit, unitBitDigit, unitVarX, ht, zeroDig, h1]
  by_cases h₁ : k = 1 ∧ n = 1
  · obtain ⟨rfl, rfl⟩ := h₁
    by_cases ht : t = c - 3 <;> simp [exactBinDigit, unitBitDigit, unitVarX, ht, zeroDig, h1]
  · simp [exactBinDigit, unitVarX, h₀, h₁, zeroDig]

/-- **The digits of a product line** are those of `scaleBody` with the shift `c + 1`, the
constant `P ^ 4 / (2 ^ l * side P l) ^ 4` and the product of the two rows as operand. -/
theorem productDigits_val (c P l : ℕ) (hmid : P ^ 4 ≤ (2 ^ l * sideData P l) ^ 4)
    (left right : ℕ → Dig)
    (he : |streamVal fun j => ((NumExpr.mul (.leaf false) (.leaf true)).digits
      (fun b => if b then right else left) j).val| ≤ 1) (t : ℕ) :
    (productDigits c P l left right t).val =
      diffDigit (shiftClipApprox (c + 1) (diffDigit (pairAvgApprox
        (diffDigit (mulApprox (ratStream (((P ^ 4 : ℕ) : ℚ) / ((2 ^ l * sideData P l) ^ 4 : ℕ)))
          fun j => ((NumExpr.mul (.leaf false) (.leaf true)).digits
            (fun b => if b then right else left) j).val))
        (ratStream ((0 : ℕ) / (1 : ℕ) : ℚ))))) t :=
  digits_scale_val _ hmid _ he (c + 1) t

namespace Desc

variable {m : ℕ}

/-- The contribution digits of a descriptor ending at `y` with the signal `ν` are the digits of
its term. -/
theorem contributionDigits_of_ends (D : Desc m) (read : DescriptorRead m) (p : EstimatorParams)
    (τ : RowTaskData m) (rounds N M d P ζBits c margin : ℕ) (σ : EnvData 3) (x y : ℕ)
    (ν : Fin 2)
    (h : D.encodedEndpoint read.basePort p τ rounds N M d P σ read.position x = some y ∧
      ν = D.kind.signal) :
    D.contributionDigits read p τ rounds N M d P ζBits c margin σ x y ν =
      (termExpr (D.negativeTerm τ.frame.a d) (D.scaleNum P τ.frame.a d)
        (D.scaleDen ζBits margin P τ.frame.a p.walk M d)).digits
        fun _ => D.portDigits read c p τ rounds N M d P σ x :=
  ite_eq_left h

/-- The contribution digits of a descriptor not ending at `y` with the signal `ν` are zero. -/
theorem contributionDigits_of_not_ends (D : Desc m) (read : DescriptorRead m)
    (p : EstimatorParams) (τ : RowTaskData m) (rounds N M d P ζBits c margin : ℕ)
    (σ : EnvData 3) (x y : ℕ) (ν : Fin 2)
    (h : ¬(D.encodedEndpoint read.basePort p τ rounds N M d P σ read.position x = some y ∧
      ν = D.kind.signal)) :
    D.contributionDigits read p τ rounds N M d P ζBits c margin σ x y ν = fun _ => zeroDig :=
  ite_eq_right h

end Desc

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
