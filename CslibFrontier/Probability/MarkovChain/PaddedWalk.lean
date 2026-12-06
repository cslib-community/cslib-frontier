/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.Entropy.Continuity
import Mathlib.Probability.Distributions.Uniform

/-!
# Padding a walk with diagonal steps

For Lemma 7.3 of [OpenAI2026HamiltonianPermanent], mix a pair law with the diagonal law
of another walk's first marginal. The two orders have the same first marginal, and
concavity preserves at least half of the original conditional entropy.
-/

public section

namespace Cslib.Probability.MarkovChain.Padded

open Cslib.Probability.PMF

variable {W : Type*}

/-- Choose with equal probability between a step of `μ` and staying at the first vertex of `ν`. -/
@[expose] noncomputable def pad (μ ν : PMF (W × W)) : PMF (W × W) :=
  (PMF.uniformOfFintype Bool).bind fun b => cond b μ (ν.map fun p => (p.1, p.1))

/-- The two orders of padding have the same first marginal. -/
theorem map_fst_pad_comm (μ ν : PMF (W × W)) :
    (pad μ ν).map Prod.fst = (pad ν μ).map Prod.fst := by
  classical
  ext x
  simp only [pad, PMF.map_bind, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
    Bool.cond_true, Bool.cond_false, PMF.map_comp, Function.comp_def,
    PMF.uniformOfFintype_apply]
  exact add_comm _ _

/-- Padding a symmetric law by diagonal steps preserves symmetry. -/
theorem pad_symm (μ ν : PMF (W × W)) (hμ : ∀ x y, μ (x, y) = μ (y, x)) (x y : W) :
    pad μ ν (x, y) = pad μ ν (y, x) := by
  classical
  simp only [pad, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
    Bool.cond_true, Bool.cond_false, PMF.map_apply]
  simp [hμ x y, Prod.ext_iff, and_comm]

/-- At least half the step law's conditional entropy survives padding. -/
theorem conditionalEntropy_pad_ge [Finite W] (μ ν : PMF (W × W)) :
    conditionalEntropy μ / 2 ≤ conditionalEntropy (pad μ ν) := by
  let δ := ν.map fun p => (p.1, p.1)
  have h := sum_mul_conditionalEntropy_le_conditionalEntropy_bind
    (PMF.uniformOfFintype Bool) (fun b => cond b μ δ)
  simp only [Fintype.sum_bool, PMF.uniformOfFintype_apply, Fintype.card_bool,
    Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat, Bool.cond_true, Bool.cond_false] at h
  change _ ≤ conditionalEntropy ((PMF.uniformOfFintype Bool).bind fun b => cond b μ δ)
  linarith [conditionalEntropy_nonneg δ]

end Cslib.Probability.MarkovChain.Padded
