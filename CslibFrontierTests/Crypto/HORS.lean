/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test suite)

public import CslibFrontier.Crypto.Primitives.HORS
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic

/-!
# Tests for HORS Few-Time Signature Subset-Resilience Core

Executable `decide` checks and boundary witnesses for `Cslib.Crypto.HORS`:

1. **`t = 8, k = 2, r = 2` (`(ZMod 11)` with injective `fAff`):**
   completeness, `revealedIndices H8 ![0, 1] = {0, 1, 2, 3}` of size `4`, computable forgery via
   `forgeOfSubset` on covered message `2` (`H8 2 = ![1, 2]`), `none` on uncovered message `3`
   (`H8 3 = ![2, 4]`), and rejection of a tampered signature coordinate.
2. **Negative boundaries:**
   exhausted budget `r * k ≥ t` (`t = 4, k = 2, r = 2`, `revealedIndices = univ`) enables trivial
   forgery, non-injective `fSq x = x ^ 2` over `ZMod 11` accepts a distinct signature
   `σ' ≠ sign sk H m`, and injective `pkGen fAff sk8` blocks any revealed-key signature on
   uncovered message `3`.
-/

namespace CslibFrontierTests.Crypto.HORS

open Cslib.Crypto.HORS

public section

/-- Injective affine map `x ↦ 2 * x + 1` on `ZMod 11`. -/
@[expose] def fAff (x : ZMod 11) : ZMod 11 := 2 * x + 1

/-- Non-injective squaring map `x ↦ x ^ 2` on `ZMod 11`. -/
@[expose] def fSq (x : ZMod 11) : ZMod 11 := x ^ 2

/-- Sample `8`-slot secret key over `ZMod 11`. -/
@[expose] def sk8 : Fin 8 → ZMod 11 := fun i => (i.val : ZMod 11) + 1

/-- Subset selector for `t = 8, k = 2` over four test messages `Fin 4`: messages `0` and `1`
reveal `{0, 1, 2, 3}`, message `2` lies inside `{0, 1, 2, 3}`, and message `3` touches `4`. -/
@[expose] def H8 : Fin 4 → Fin 2 → Fin 8
  | 0 => ![0, 1]
  | 1 => ![2, 3]
  | 2 => ![1, 2]
  | 3 => ![2, 4]

/-- Executable `decide` tests on `t = 8, k = 2, r = 2`: completeness, revealed-set cardinality `4`,
successful subset-covering forgery on `2`, uncovered rejection on `3`, and tampered rejection. -/
example :
    verify fAff (pkGen fAff sk8) H8 0 (sign sk8 H8 0) ∧
      verify fAff (pkGen fAff sk8) H8 1 (sign sk8 H8 1) ∧
      revealedIndices H8 ![0, 1] = ({0, 1, 2, 3} : Finset (Fin 8)) ∧
      (revealedIndices H8 ![0, 1]).card = 4 ∧
      forgeOfSubset H8 ![0, 1] ![sign sk8 H8 0, sign sk8 H8 1] 2 = some ![sk8 1, sk8 2] ∧
      verify fAff (pkGen fAff sk8) H8 2 ![sk8 1, sk8 2] ∧
      forgeOfSubset H8 ![0, 1] ![sign sk8 H8 0, sign sk8 H8 1] 3 = none ∧
      ¬ verify fAff (pkGen fAff sk8) H8 0 ![0, sk8 1] := by
  decide

/-- Exhausted-budget selector for `t = 4, k = 2`: `msgs = ![0, 1]` covers all of `Fin 4`. -/
@[expose] def H4Exhaust : Fin 3 → Fin 2 → Fin 4
  | 0 => ![0, 1]
  | 1 => ![2, 3]
  | 2 => ![3, 0]

/-- Budget-exhaustion boundary (`r * k = 4 = t`): `revealedIndices` covers `Finset.univ` and
`forgeOfSubset` forges message `2` cleanly. -/
theorem budget_exhausted_trivial_forgery :
    revealedIndices H4Exhaust ![0, 1] = Finset.univ ∧
      verify fAff (pkGen fAff ![1, 2, 3, 4]) H4Exhaust 2 ![4, 1] ∧
      forgeOfSubset H4Exhaust ![0, 1]
          ![sign ![1, 2, 3, 4] H4Exhaust 0, sign ![1, 2, 3, 4] H4Exhaust 1] 2 =
        some ![4, 1] := by
  decide

/-- Non-injective `fSq x = x ^ 2` boundary: `![(-1 : ZMod 11), -2]` differs from `sign sk8 H8 0`
(`![1, 2]`), yet passes verification against `pkGen fSq sk8`. -/
example :
    (![(-1 : ZMod 11), -2] : Fin 2 → ZMod 11) ≠ sign sk8 H8 0 ∧
      verify fSq (pkGen fSq sk8) H8 0 ![(-1 : ZMod 11), -2] := by
  decide

/-- Injectivity converse witness on `(fAff, sk8, H8)`: under `pkGen fAff sk8` injectivity, no valid
signature on uncovered message `3` can be formed solely from revealed keys
`sk8 '' revealedIndices H8 ![0, 1]`. -/
theorem zmod11_injective_pk_subset :
    ¬ ∃ σ : Fin 2 → ZMod 11,
      verify fAff (pkGen fAff sk8) H8 3 σ ∧
        ∀ i : Fin 2, ∃ idx ∈ revealedIndices H8 ![0, 1], σ i = sk8 idx := by
  have hfin : ∀ a b : Fin 8, pkGen fAff sk8 a = pkGen fAff sk8 b → a.val = b.val := by
    decide
  have hpk : Function.Injective (pkGen fAff sk8) := fun a b hab => Fin.ext (hfin a b hab)
  rintro ⟨σ, hver, hrev⟩
  have hcov := subset_of_verify_of_injective_pk hpk hver hrev 1
  revert hcov
  decide

end

end CslibFrontierTests.Crypto.HORS
