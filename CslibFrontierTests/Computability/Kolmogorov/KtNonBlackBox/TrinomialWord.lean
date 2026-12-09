/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Kolmogorov.KtNonBlackBox.TrinomialWord

/-!
# Tests for `CslibFrontier.Computability.Kolmogorov.KtNonBlackBox.TrinomialWord`

Concrete `GF(4)` (`r_tr = 3 ^ 0 = 1`) evaluation, edge-case, correspondence, and polynomial-time
certificate checks for trinomial field word arithmetic and `kernelVecWord`.
-/

public section

namespace CslibFrontierTests.Computability.Kolmogorov.KtNonBlackBox.TrinomialWord

open Cslib Cslib.Kolmogorov.KtNonBlackBox Turing.MultiTapeTM

/-- Concrete `GF(4)` (`r_tr = 1`, `X^2 + X + 1`) arithmetic, inversion (including `r_tr = 0` and
`a = 0`), dot product, and Horner evaluation. -/
example :
    gfAddWord 2 3 = 1 ∧
      gfPowWord 1 2 2 = 3 ∧ gfPowWord 1 2 3 = 1 ∧
      gfInvWord 0 3 = 0 ∧ gfInvWord 1 0 = 0 ∧ gfInvWord 1 2 = 3 ∧ gfInvWord 1 3 = 2 ∧
      dotGFWord 1 [2, 3] [3, 2] = 0 ∧
      evalPolyGFWord 1 [1, 1, 1] 2 = 0 := by
  decide

/-- Concrete `kernelVecWord` computes a nonzero kernel vector for a rank-1 `GF(4)` system and the
zero vector for a full-rank system, respecting length and word-width bounds. -/
example :
    kernelVecWord 1 2 [[1, 2]] = [2, 1] ∧
      dotGFWord 1 [1, 2] (kernelVecWord 1 2 [[1, 2]]) = 0 ∧
      kernelVecWord 1 2 [[1, 0], [0, 1]] = [0, 0] ∧
      (kernelVecWord 1 2 [[1, 2]]).length = 2 :=
  ⟨by decide, by decide, by decide, length_kernelVecWord [[1, 2]]⟩

/-- Enumeration and algebraic correspondence with `TrinomialField t` and
`LinearAlgebra.kernelVec`. -/
example (t R cols : ℕ) (x : TrinomialField t)
    (A : Matrix (Fin R) (Fin cols) (TrinomialField t)) :
    (enumTrinomialField t).length = 2 ^ (2 * 3 ^ t) ∧
      (enumTrinomialField t).Nodup ∧ x ∈ enumTrinomialField t ∧
      gfInvWord (3 ^ t) (TrinomialField.equivFin t x).val = (TrinomialField.equivFin t x⁻¹).val ∧
      gfPowWord (3 ^ t) (TrinomialField.equivFin t x).val 3 =
        (TrinomialField.equivFin t (x ^ 3)).val ∧
      kernelVecWord (3 ^ t) cols
          (List.ofFn fun i : Fin R => List.ofFn fun j : Fin cols =>
            (TrinomialField.equivFin t (A i j)).val) =
        List.ofFn fun col : Fin cols =>
          (TrinomialField.equivFin t (LinearAlgebra.kernelVec A col)).val :=
  ⟨length_enumTrinomialField t, nodup_enumTrinomialField t, mem_enumTrinomialField t x,
    gfInvWord_equivFin t x, gfPowWord_equivFin t x 3, kernelVecWord_equivFin A⟩

/-- Polynomial-time certificates for `gfAddWord`, `gfPowWord`, `gfInvWord`, `dotGFWord`,
`evalPolyGFWord`, `kernelStepWord`, and `kernelVecWord`. -/
example :
    Nonempty (ComputableInPolyTime (fun p : ℕ × ℕ => gfAddWord p.1 p.2)
      (encProd encNat encNat) encNat) ∧
    Nonempty (ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => gfPowWord p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encNat) encUnary) encNat) ∧
    Nonempty (ComputableInPolyTime (fun p : ℕ × ℕ => gfInvWord p.1 p.2)
      (encProd encUnary encNat) encNat) ∧
    Nonempty (ComputableInPolyTime (fun p : ℕ × (List ℕ × List ℕ) => dotGFWord p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd (encList encNat) (encList encNat))) encNat) ∧
    Nonempty (ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => evalPolyGFWord p.1.1 p.2 p.1.2)
      (encProd (encProd encUnary encNat) (encList encNat)) encNat) ∧
    Nonempty (ComputableInPolyTime (fun p : (ℕ × List (List ℕ)) × List ℕ =>
        kernelStepWord p.1.1 p.2 p.1.2)
      (encProd (encProd encUnary (encList (encList encNat))) (encList encNat))
      (encList (encList encNat))) ∧
    Nonempty (ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℕ) =>
        kernelVecWord p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) (encList (encList encNat))) (encList encNat)) :=
  ⟨⟨computableInPolyTime_gfAddWord⟩, ⟨computableInPolyTime_gfPowWord⟩,
    ⟨computableInPolyTime_gfInvWord⟩, ⟨computableInPolyTime_dotGFWord⟩,
    ⟨computableInPolyTime_evalPolyGFWord⟩, ⟨computableInPolyTime_kernelStepWord⟩,
    ⟨computableInPolyTime_kernelVecWord⟩⟩

end CslibFrontierTests.Computability.Kolmogorov.KtNonBlackBox.TrinomialWord
