/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: local-only (tests for the bounded-degree F2-polynomial MCSP barrier)

import CslibFrontier.Computability.MCSP.PolynomialBarrier

/-!
# Tests for fixed-degree Reed–Muller test and linear-size circuits

Module-encapsulated client tests exercising `isDegFn`, `isDeg`, `rmDim`, `AGL` / duality
invariance, sparsity and linear circuit/formula bounds at `m = 32`, and separation witnesses
against `mcspSquare`.
-/

set_option linter.privateModule false

namespace Cslib.MCSP.Tests.PolynomialBarrier

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.MCSP.Restrictions Cslib.MCSP.PolynomialBarrier

/-! ### Computable degree tests and Reed–Muller dimensions -/

example : isDegFn 1 3 (fun z => z 0 ^^ z 1 ^^ z 2) = true := by
  decide

example : isDegFn 2 3 (fun z => (z 0 && z 1) ^^ z 2) = true := by
  decide

example : isDegFn 2 3 (monomial3 3 (by decide)) = false := by
  decide

example : rmDim 2 32 = 529 := by
  decide

example (f : BooleanFunction 3) :
    isDegFn 2 3 f = true ↔
      (fun x : Fin 3 → ZMod 2 => bitEquiv.symm (f (bitEquiv ∘ x))) ∈
        Cslib.Code.reedMuller (ZMod 2) 3 2 :=
  isDegFn_eq_true_iff_mem_reedMuller

example (T : BitString (2 ^ 3)) :
    isDeg 2 3 T = true ↔
      (fun x : Fin 3 → ZMod 2 => bitEquiv.symm ((MCSP.truthTable 3).symm T (bitEquiv ∘ x))) ∈
        Cslib.Code.reedMuller (ZMod 2) 3 2 :=
  isDeg_eq_true_iff_mem_reedMuller

/-! ### Sparsity, linear complexity, and formula size at `m = 32` -/

example : (acceptingTables (isDeg 2 32)).card ≤ 2 ^ descriptionBitBound 32 :=
  card_accepting_isDeg2_le_mcspBound 32

example : complexity interpretation (single (isDeg 2 32)) ≤ 42949673984 := by
  have h := complexity_isDeg2_le 32
  change complexity interpretation (single (isDeg 2 32)) ≤ 10 * 4294967296 + 1024 at h
  exact h

example : formulaSize (isDeg 2 32) ≤ 137438953472 := by
  have h := formulaSize_isDeg2_le 32
  change formulaSize (isDeg 2 32) ≤ 32 * 4294967296 at h
  exact h

/-! ### Symmetry invariance and `mcspSquare` separation witnesses -/

example (T : BitString (2 ^ 3)) :
    isDeg 2 3 (fun i => !(T (BitString.equivFin 3 (fun k => !((BitString.equivFin 3).symm i k))))) =
      isDeg 2 3 T :=
  isDeg_dualTable 2 3 T

example :
    mcspSquare 3 (MCSP.truthTable 3 (pointFn 3 0)) = true ∧
      isDeg 2 3 (MCSP.truthTable 3 (pointFn 3 0)) = false :=
  mcspSquare_ne_isDeg_of_pointFn (by decide) (by decide) 0

example : isDeg 2 4 (MCSP.truthTable 4 (monomial3 4 (by decide))) = false :=
  isDeg_monomial3_false (by decide)

example :
    mcspSquare 32 (Cslib.MCSP.CommunicationCut.probe 22 (pointFn 9 0)) = true ∧
      isDeg 2 32 (Cslib.MCSP.CommunicationCut.probe 22 (pointFn 9 0)) = false :=
  isDeg_prefix_probe_sep_32 2 (by decide)

end Cslib.MCSP.Tests.PolynomialBarrier
