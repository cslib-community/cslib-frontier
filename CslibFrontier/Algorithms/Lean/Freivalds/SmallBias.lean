/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Freivalds
public import CslibFrontier.Probability.Freivalds.SmallBias

/-!
# Freivalds verification with a jointly small-bias block of probes

`verifySeeded` samples one seed and expands it into an entire block of probe vectors. It checks
each vector using `A *ᵥ (B *ᵥ x) = C *ᵥ x`, without constructing the matrix product. The probes
need not be independent. If the whole block is `ε`-biased and `A`, `B`, `C` are over `ZMod 2`,
the acceptance probability differs from `2^(-k * rank (A * B - C))` by at most
`(1 - 2^(-k * rank (A * B - C))) * ε`.

The rank is used only in the analysis; the checker does not compute it. Correct products are
always accepted, including with no probes or zero-dimensional matrices. An executable powering
generator instantiation is in `CslibFrontier.Algorithms.Lean.Freivalds.Powering`.

Small-bias matrix verification is classical [NaorNaor1993], Section 7.1. The theorem here is a
rank-sensitive consequence for a jointly sampled block, derived from the library's pointwise
small-bias bound. It does not assert a new asymptotic verification bound. These are correctness
and distributional theorems; no machine running-time bound is asserted for this seeded variant.

## Main definitions

* `checkBlock`: executable conjunction of the matrix-vector checks in a block.
* `verifySeeded`: randomized verification using a supplied seed-to-probe function.

## Main results

* `eval_verifySeeded_of_mul_eq`: perfect completeness for every seed-to-probe function.
* `eval_verifySeeded_true_le`: rank-sensitive soundness from joint small bias, without an
  independence assumption between probes.
-/

public section

namespace Cslib.Algorithms.Lean.Freivalds

open Cslib.Probability
open scoped Matrix ENNReal

variable {R : Type} [Ring R] [DecidableEq R] {l m n k : ℕ}

/-- Check all probe vectors using three matrix-vector products each. The product `A * B` and
its rank are not computed. -/
@[expose]
def checkBlock (A : Matrix (Fin l) (Fin m) R) (B : Matrix (Fin m) (Fin n) R)
    (C : Matrix (Fin l) (Fin n) R) (x : Fin k × Fin n → R) : Bool :=
  decide (∀ t : Fin k, check A B C (fun j => x (t, j)) = true)

/-- The block checker accepts exactly when all probe vectors give equal measurements. -/
theorem checkBlock_eq_true_iff (A : Matrix (Fin l) (Fin m) R)
    (B : Matrix (Fin m) (Fin n) R) (C : Matrix (Fin l) (Fin n) R)
    (x : Fin k × Fin n → R) :
    checkBlock A B C x = true ↔
      ∀ t : Fin k, (A * B) *ᵥ (fun j => x (t, j)) = C *ᵥ (fun j => x (t, j)) := by
  simp [checkBlock]

/-- Draw one uniform seed, expand the entire block of bits, and perform all Freivalds checks.
The finite uniform draw uses the same `ProbComp` semantics as `verify`. -/
noncomputable def verifySeeded {σ : Type} [Fintype σ] [Nonempty σ]
    (g : σ → Fin k × Fin n → Bool) (A : Matrix (Fin l) (Fin m) R)
    (B : Matrix (Fin m) (Fin n) R) (C : Matrix (Fin l) (Fin n) R) : ProbComp Bool := do
  let seed ← ProbComp.uniform σ
  pure (checkBlock A B C (fun p => bit (g seed p)))

/-- The exact law of the seeded verifier. -/
theorem eval_verifySeeded {σ : Type} [Fintype σ] [Nonempty σ]
    (g : σ → Fin k × Fin n → Bool) (A : Matrix (Fin l) (Fin m) R)
    (B : Matrix (Fin m) (Fin n) R) (C : Matrix (Fin l) (Fin n) R) :
    ProbComp.eval (verifySeeded g A B C) =
      (PMF.uniformOfFintype σ).map (fun seed =>
        checkBlock A B C (fun p => bit (g seed p))) := by
  rw [verifySeeded, ProbComp.eval_bind, ProbComp.eval_uniform]
  simp only [ProbComp.eval_pure]
  rfl

/-- Every correct product is accepted, for any seed function and any number of probes. -/
theorem eval_verifySeeded_of_mul_eq {σ : Type} [Fintype σ] [Nonempty σ]
    (g : σ → Fin k × Fin n → Bool) {A : Matrix (Fin l) (Fin m) R}
    {B : Matrix (Fin m) (Fin n) R} {C : Matrix (Fin l) (Fin n) R} (h : A * B = C) :
    ProbComp.eval (verifySeeded g A B C) = PMF.pure true := by
  rw [eval_verifySeeded]
  have hc (seed : σ) : checkBlock A B C (fun p => bit (g seed p)) = true :=
    (checkBlock_eq_true_iff _ _ _ _).mpr (fun _ => by rw [h])
  simp only [hc]
  exact PMF.map_const _ _

/-- Jointly `ε`-biased probe blocks have false-acceptance probability at most
`2^(-k*r) + (1 - 2^(-k*r))*ε`, where `r = rank (A*B-C)`. This bound also covers a correct
product (`r = 0`) and zero probes. No independence of individual probes is assumed. -/
theorem eval_verifySeeded_true_le {σ : Type} [Fintype σ] [Nonempty σ]
    (g : σ → Fin k × Fin n → Bool) {ε : ℝ}
    (hg : Cslib.BitString.IsSmallBias ε ((PMF.uniformOfFintype σ).map g))
    (A : Matrix (Fin l) (Fin m) (ZMod 2)) (B : Matrix (Fin m) (Fin n) (ZMod 2))
    (C : Matrix (Fin l) (Fin n) (ZMod 2)) :
    (ProbComp.eval (verifySeeded g A B C) true).toReal ≤
      (1 + (2 ^ (k * (A * B - C).rank) - 1) * ε) /
        (2 : ℝ) ^ (k * (A * B - C).rank) := by
  have h := prob_forall_mulVec_eq_le_of_smallBias hg (A * B) C
  rw [Fintype.card_fin, PMF.toOuterMeasure_map_apply] at h
  rw [eval_verifySeeded, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply]
  convert h using 2
  ext seed
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
    checkBlock_eq_true_iff]

end Cslib.Algorithms.Lean.Freivalds
