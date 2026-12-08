/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Probabilistic.ExpectReal
import Mathlib.Tactic.NormNum

open Cslib

/-- A fair two-point draw gives scores `-3` and `1` after the continuation. -/
example :
    ProbComp.expectReal
      (do
        let i ← ProbComp.unifFin 1
        pure (i == 0))
      (fun b => if b then -3 else 1) = -1 := by
  rw [ProbComp.expectReal_bind]
  simp only [ProbComp.expectReal_pure]
  rw [ProbComp.expectReal_eq_tsum, tsum_fintype, Fin.sum_univ_two, ProbComp.eval_unifFin]
  norm_num [Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
