/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module

public import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.Verifier

/-! Tests for the verifier of Section 11: its value and length on three vertices, and the Section 11
transfer from the bound of Theorem 1, with Lemma 3.4 proved. -/

public section

namespace CslibFrontierTests.IncidenceCNFVerifier

open Cslib Cslib.Circuits Cslib.Circuits.IncidenceCNF BitString Filter

-- On three vertices (`N = 6` bits) the verifier's value is `P_3` and its length is at most `93`.
example : (incidenceVerifier 3 ℚ).value = multilinearExtension
    fun z => bitVal ℚ (fn 3 z) :=
  value_incidenceVerifier ℚ

example : (incidenceVerifier 3 ℚ).length ≤ 93 :=
  (length_incidenceVerifier_le ℚ).trans (by decide)

-- With Lemma 3.4 proved, the bound of Theorem 1 alone gives the transfer to the single-cycle
-- predicate.
example (F : Type) [Field F] (hT : SMLBound F (1 / 4)) :
    ∀ᶠ m : ℕ in atTop, ∀ A : Circuit (arithSignature F) (m * m) 1,
      A.IsSyntacticallyMultilinear → A.ComputesMultilinear (cycleFn m) →
        (2 : ℝ) ^ (((m * m : ℕ) : ℝ) ^ (1 / 10 : ℝ)) ≤ A.size :=
  rpow_le_size_cycleFn_of_smlBound hT (by norm_num) (by norm_num)

example : VerifierProjection ℚ := verifierProjection ℚ

end CslibFrontierTests.IncidenceCNFVerifier
