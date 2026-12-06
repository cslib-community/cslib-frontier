/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.OneWay.CondEPPRG.Concrete
import CslibFrontier.Probability.BitString
import Mathlib.Tactic.NormNum

/-!
# Concrete tests for conditional PRGs

Substantive finite instantiations exercising:
* the concrete class `HeadZeroWithin` (admitting the fixed certified distinguisher
  `headZeroDistinguisher` by definition rather than quantifying `Within := IsPPT` over `Unit`);
* a proper conditioning set (singleton all-zero seed set on `id` at `n = 2, γ = 0` yielding `1 / 2`
  advantage and refuting `1 / 4`, contrasted with `0` advantage for unconditioned `Finset.univ`);
* opposite-head real-ensemble separation (`false :: z` against the empty output `[]` under
  `headD true`).
All declarations in this test module are `private` (`0` exported declarations).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteCondEpPrg

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-- Concrete singleton resource class admitting only `headZeroDistinguisher`. -/
private def HeadZeroWithin : ℕ → ℕ → Distinguisher → Prop :=
  fun _ _ adv => adv = headZeroDistinguisher

/-- Conditioning on the singleton all-zero seed set separates `id` from `condEPPRGIdealGame 0` at
`n = 2` (`advantage = 1 / 2`, refuting `1 / 4` under `HeadZeroWithin`), whereas the unconditioned
identity ensemble `Finset.univ` has zero distinguishing advantage against every distinguisher. -/
private theorem test_condEPPRG_singletonZero_vs_univ :
    let zeroSet : ∀ n, Finset (BitString n) := fun _ => {fun _ => false}
    let hZero : ∀ n, (zeroSet n).Nonempty := fun _ => Finset.singleton_nonempty _
    Game.advantage (condEPPRGRealGame id zeroSet hZero headZeroDistinguisher 2)
        (condEPPRGIdealGame 0 headZeroDistinguisher 2) = 1 / 2 ∧
      ¬ Game.IndistinguishableWithin (condEPPRGRealGame id zeroSet hZero) (condEPPRGIdealGame 0)
          HeadZeroWithin (fun _ _ => 1 / 4) ∧
      ∀ adv : Distinguisher,
        Game.advantage (condEPPRGRealGame id (fun _ => Finset.univ)
            (fun _ => Finset.univ_nonempty) adv 2)
          (condEPPRGIdealGame 0 adv 2) = 0 := by
  intro zeroSet hZero
  have hfalse : ∀ x ∈ zeroSet 2, (id (List.ofFn x)).headD true = false := by
    intro x hx
    rw [Finset.mem_singleton.mp hx]
    decide
  refine ⟨advantage_condEPPRG_headZeroDistinguisher_eq_half (by decide) hfalse,
    not_indistinguishableWithin_condEPPRG_of_head_false (r := 0) (by decide) hfalse rfl
      (by norm_num),
    fun adv => ?_⟩
  have heq :
      condEPPRGRealGame id (fun _ => Finset.univ) (fun _ => Finset.univ_nonempty) adv 2 =
        condEPPRGIdealGame 0 adv 2 := by
    have hfin :
        PMF.uniformOfFinset (Finset.univ : Finset (BitString 2)) Finset.univ_nonempty =
          PMF.uniformOfFintype (BitString 2) := by
      ext a
      simp only [PMF.uniformOfFinset_apply, Finset.mem_univ, ↓reduceIte,
        PMF.uniformOfFintype_apply, Finset.card_univ]
    simp only [condEPPRGRealGame, condEPPRGIdealGame, hfin, PMF.map_id]
    rfl
  rw [heq, Game.advantage_self]

/-- Zero-padded generator (`List.replicate (Nat.log 2 z.length) false ++ z`) has distinguishing
advantage `1 / 2` and refutes `1 / 4` under `HeadZeroWithin` at `n = 2, γ = 1`. -/
private theorem test_condEPPRG_headZero_zeroPad :
    let zeroPad (z : List Bool) : List Bool := List.replicate (Nat.log 2 z.length) false ++ z
    Game.advantage (condEPPRGRealGame zeroPad (fun _ => Finset.univ)
        (fun _ => Finset.univ_nonempty) headZeroDistinguisher 2)
      (condEPPRGIdealGame 1 headZeroDistinguisher 2) = 1 / 2 ∧
      ¬ Game.IndistinguishableWithin
        (condEPPRGRealGame zeroPad (fun _ => Finset.univ) (fun _ => Finset.univ_nonempty))
        (condEPPRGIdealGame 1) HeadZeroWithin (fun _ _ => 1 / 4) := by
  intro zeroPad
  have hhead : ∀ x ∈ (Finset.univ : Finset (BitString 2)),
      (zeroPad (List.ofFn x)).headD true = false := by
    intro x _
    simp only [zeroPad, List.length_ofFn, show Nat.log 2 2 = 1 by decide,
      List.replicate_one, List.cons_append, List.headD_cons]
  exact ⟨advantage_condEPPRG_headZeroDistinguisher_eq_half (by decide) hhead,
    not_indistinguishableWithin_condEPPRG_of_head_false (r := 0) (by decide) hhead rfl
      (by norm_num)⟩

/-- Opposite-head real-ensemble refutation at `n = 2` under `HeadZeroWithin`: `false :: z`
(`headD true = false`) is separated from the empty-output generator `fun _ => []` (`headD true =
true`). -/
private theorem test_condEPPRG_oppositeHead_emptyOutput :
    ¬ Game.IndistinguishableWithin
      (condEPPRGRealGame (fun z => false :: z) (fun _ => Finset.univ)
        (fun _ => Finset.univ_nonempty))
      (condEPPRGRealGame (fun _ => []) (fun _ => Finset.univ)
        (fun _ => Finset.univ_nonempty))
      HeadZeroWithin (fun _ _ => 1 / 2) :=
  not_indistinguishableWithin_condEPPRG_oppositeHead
    (fun _ _ => rfl) (fun _ _ => rfl) (n := 2) (r := 0) rfl (by norm_num)

end CslibFrontierTests.Crypto.ConcreteCondEpPrg
