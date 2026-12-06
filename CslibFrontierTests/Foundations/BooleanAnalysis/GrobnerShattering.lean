/-
Copyright (c) 2026 Abhradeep Thakurta, Daniel M. Roy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhradeep Thakurta, Daniel M. Roy
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.BooleanAnalysis.GrobnerShattering
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Rat.Defs

/-!
# Client tests for `GrobnerShattering`

Concrete finite witnesses instantiating `glexOrder`, `normalDownset_shattered`,
`normalDownset_downward_closed`, `normalDownset_card_and_interpolation`, and
`shatters_image_supportEquiv_iff` over `ZMod 2` and `ℚ`, including empty-set and singleton
boundary cases.
-/

public section

namespace CslibFrontierTests.Foundations.BooleanAnalysis.GrobnerShattering

open Cslib Cslib.BitString Cslib.BooleanAnalysis.GrobnerShattering

/-- Non-vacuous finite witness for `normalDownset_shattered`, `normalDownset_downward_closed`,
and `normalDownset_card_and_interpolation` over `ZMod 2` on a 3-point subset of `{0, 1}^3`. -/
example :
    let S : Finset (BitString 3) :=
      {![false, false, false], ![true, false, false], ![false, true, false]}
    (normalDownset (glexOrder 3) (ZMod 2) S).card = 3 ∧
    (∀ T ∈ normalDownset (glexOrder 3) (ZMod 2) S,
      (S.image supportEquiv).Shatters T ∧ T.card ≤ 1) ∧
    (∀ T ∈ normalDownset (glexOrder 3) (ZMod 2) S,
      ∅ ∈ normalDownset (glexOrder 3) (ZMod 2) S) ∧
    (∃! c : Finset (Fin 3) → ZMod 2,
      (∀ U : Finset (Fin 3), U ∉ normalDownset (glexOrder 3) (ZMod 2) S → c U = 0) ∧
      (∀ x ∈ S, MvPolynomial.eval (bitPoint x) (multilinFromCoeffs c) =
        if x 0 then (1 : ZMod 2) else 0) ∧
      (multilinFromCoeffs c).totalDegree ≤ 1) := by
  intro S
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hne12 : (![false, false, false] : BitString 3) ≠ ![true, false, false] := fun h => by
    cases congrArg (fun f => f 0) h
  have hne13 : (![false, false, false] : BitString 3) ≠ ![false, true, false] := fun h => by
    cases congrArg (fun f => f 1) h
  have hne23 : (![true, false, false] : BitString 3) ≠ ![false, true, false] := fun h => by
    cases congrArg (fun f => f 0) h
  have hcardS : S.card = 3 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]),
      Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]
  have hsh := normalDownset_card_and_interpolation (glexOrder 3) (ZMod 2) S
  have hlog : Nat.log 2 3 = 1 := by decide
  refine ⟨hsh.1.trans hcardS, ?_, ?_, ?_⟩
  · intro T hT
    have hT_sh := normalDownset_shattered (glexOrder 3) (ZMod 2) S T hT
    refine ⟨hT_sh.1, ?_⟩
    have hle := hT_sh.2.2
    rwa [hcardS, hlog] at hle
  · intro T hT
    exact normalDownset_downward_closed (glexOrder 3) (ZMod 2) S (Finset.empty_subset T) hT
  · have hint := hsh.2 fun x => if x 0 then (1 : ZMod 2) else 0
    rwa [hcardS, hlog] at hint

/-- Characteristic-zero (`ℚ`) witness on a singleton subset: `normalDownset` has cardinality `1`
and excludes `{0}` (negative membership witness). -/
example :
    let S : Finset (BitString 2) := {![false, false]}
    (normalDownset (glexOrder 2) ℚ S).card = 1 ∧
      ({0} : Finset (Fin 2)) ∉ normalDownset (glexOrder 2) ℚ S := by
  intro S
  have hcard : (normalDownset (glexOrder 2) ℚ S).card = 1 := by
    simpa [S] using (normalDownset_card_and_interpolation (glexOrder 2) ℚ S).1
  refine ⟨hcard, fun hmem => ?_⟩
  have hpow := (normalDownset_shattered (glexOrder 2) ℚ S {0} hmem).2.1
  simp [S] at hpow

/-- Empty-set boundary witness (no `S.Nonempty` hypothesis required). -/
example :
    (normalDownset (glexOrder 2) (ZMod 2) (∅ : Finset (BitString 2))).card = 0 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  simpa using (normalDownset_card_and_interpolation (glexOrder 2) (ZMod 2) ∅).1

end CslibFrontierTests.Foundations.BooleanAnalysis.GrobnerShattering
