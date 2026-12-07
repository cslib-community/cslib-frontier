/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests of CslibFrontier.Foundations.Data.BitString.Sign.Parity)

public import CslibFrontier.Foundations.Data.BitString.Sign.Parity
import Mathlib.Algebra.BigOperators.Fin

/-! # Unit tests for `Cslib.BitString.signVal_parityOn` -/

namespace CslibFrontierTests.BitString.Sign.Parity

open Cslib Cslib.BitString

-- 1. Empty subset has parity `false` and sign product `1`.
example (f : Fin 3 → Bool) :
    signVal (parityOn ∅ f) = 1 ∧ (∏ a ∈ (∅ : Finset (Fin 3)), signVal (f a)) = 1 :=
  ⟨by rw [signVal_parityOn, Finset.prod_empty], Finset.prod_empty⟩

-- 2. Concrete evaluation on odd and even subsets of `Fin 3`.
example :
    signVal (parityOn ({0, 2} : Finset (Fin 3)) ![true, true, false]) = -1 ∧
    (∏ a ∈ ({0, 2} : Finset (Fin 3)), signVal (![true, true, false] a)) = -1 := by
  rw [signVal_parityOn]
  norm_num [Finset.prod_pair]

example :
    signVal (parityOn ({0, 1, 2} : Finset (Fin 3)) ![true, true, false]) = 1 ∧
    (∏ a ∈ ({0, 1, 2} : Finset (Fin 3)), signVal (![true, true, false] a)) = 1 := by
  rw [signVal_parityOn]
  norm_num [Finset.prod_insert]

-- 3. Unfolding `signVal (parity 3 f)` over `Fin 3` gives the product of the three signs.
example (f : Fin 3 → Bool) :
    signVal (parity 3 f) = signVal (f 0) * signVal (f 1) * signVal (f 2) := by
  rw [parity, signVal_parityOn, Fin.prod_univ_three]

-- 4. Flipping a bit inside `s` negates the product of signs via `parityOn_update_not`.
example {s : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ s) (f : Fin 4 → Bool) :
    (∏ a ∈ s, signVal (Function.update f i (!f i) a)) = -∏ a ∈ s, signVal (f a) := by
  rw [← signVal_parityOn, parityOn_update_not hi, signVal_not, signVal_parityOn]

end CslibFrontierTests.BitString.Sign.Parity
