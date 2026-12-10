/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.QueryComplexity.PointerFunction

/-!
# Tests for Pointer Function

Concrete non-vacuity, boundary, and separation witnesses for `pointerFn` and
`unambiguousCertificateComplexityFor`:
* `m = 1` concrete true-input and false-input witnesses on `BitString 4`,
* `m = 2` non-degenerate row-pointer witness on `BitString 24` showing sensitivity to a row-pointer
  bit flip,
* strict `C₁ < UP₁` witness on 2-bit disjunction (`OR₂`), showing `IsUnambiguousCertificateCover`
  enforces subcube disjointness,
* strict concrete separation `UP₁(pointerFn 64) < D(pointerFn 64)` and
  `C(pointerFn 64) < D(pointerFn 64)`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.QueryComplexity.PointerFunction

open Cslib Cslib.QueryComplexity

/-- Build an `m = 1` input where cell `(0, 0)` has `(val = true, colPtr = 1)` and cell `(0, 1)`
has `(val = false, colPtr = 0)`: column `0` is uniquely valid. -/
private def witnessM1True : BitString (pointerBits 1) := fun idx =>
  match (pointerIndexEquiv 1).symm idx with
  | ((⟨0, _⟩, ⟨0, _⟩), ⟨0, _⟩) => true
  | ((⟨0, _⟩, ⟨0, _⟩), ⟨1, _⟩) => true
  | _ => false

private theorem witnessM1True_spec :
    pointerFn 1 witnessM1True = true ∧
      IsValidCol witnessM1True 0 ∧ ¬ IsValidCol witnessM1True 1 := by
  decide

private theorem witnessM1False_spec :
    pointerFn 1 (fun _ => false) = false := by
  decide

/-- Concrete `m = 2` input (`cellBits 2 = 4`, `pointerBits 2 = 24`) with valid column `0`:
* cell `(0, 0)` has `val = true`, `rowPtr = 0`, `colPtr = 1`;
* cell `(1, 0)` has `val = true`, `rowPtr = 1`, `colPtr = 2`;
* cell `(0, 1)` has `val = false` and `(1, 1)` has `val = true`;
* cell `(0, 2)` has `val = true` and `(1, 2)` has `val = false`. -/
private def witnessM2 (row00 : Bool) : BitString (pointerBits 2) := fun idx =>
  match (pointerIndexEquiv 2).symm idx with
  | ((⟨0, _⟩, ⟨0, _⟩), ⟨0, _⟩) => true
  | ((⟨0, _⟩, ⟨0, _⟩), ⟨1, _⟩) => row00
  | ((⟨0, _⟩, ⟨0, _⟩), ⟨2, _⟩) => true   -- colPtr = 1 (bit 0 = 1, bit 1 = 0)
  | ((⟨1, _⟩, ⟨0, _⟩), ⟨0, _⟩) => true
  | ((⟨1, _⟩, ⟨0, _⟩), ⟨1, _⟩) => true   -- rowPtr = 1
  | ((⟨1, _⟩, ⟨0, _⟩), ⟨3, _⟩) => true   -- colPtr = 2 (bit 0 = 0, bit 1 = 1)
  | ((⟨1, _⟩, ⟨1, _⟩), ⟨0, _⟩) => true   -- cell (1, 1) has val = true, while (0, 1) has val = false
  | ((⟨0, _⟩, ⟨2, _⟩), ⟨0, _⟩) => true   -- cell (0, 2) has val = true, while (1, 2) has val = false
  | _ => false

private theorem witnessM2_true_and_row_sensitive :
    pointerFn 2 (witnessM2 false) = true ∧ pointerFn 2 (witnessM2 true) = false := by
  decide

/-- 2-bit disjunction has `C₁ = 1` yet `UP₁ ≥ 2` (overlapping `1`-certificates `{0}` and `{1}`
cannot form a disjoint subcube partition of `OR₂⁻¹(true)`). -/
private theorem unambiguous_or2_ge_two :
    2 ≤ unambiguousCertificateComplexityFor (fun x : BitString 2 => x 0 || x 1) true := by
  let or2 : BooleanFunction 2 := fun x => x 0 || x 1
  by_contra hlt
  push Not at hlt
  obtain ⟨𝒞, hcov, huniq⟩ := exists_isUnambiguousCertificateCover_eq or2 true
  -- Any partial assignment of size `≤ 1` forcing `or2 = true` can only fix a bit to `true`,
  -- hence agrees with `![true, true]`.
  have hagrees11 : ∀ C ∈ 𝒞, Agrees C ![true, true] := fun C hC i b hb => by
    cases b
    · have hsz : (support C).card ≤ 1 := Nat.le_of_lt_succ ((hcov C hC).1.trans_lt hlt)
      have hA00 : Agrees C ![false, false] := fun j b' hb' => by
        by_cases hji : j = i
        · subst hji; simp [hb] at hb'; fin_cases j <;> simp [hb']
        · have hsub : ({i, j} : Finset (Fin 2)) ⊆ support C := fun k hk => by
            rcases Finset.mem_insert.1 hk with rfl | hk
            · simp [hb]
            · rw [Finset.mem_singleton.1 hk]; simp [hb']
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_pair (Ne.symm hji)] at hcard
          omega
      exact Bool.noConfusion
        (((hcov C hC).2 _ hA00).symm.trans (by decide : or2 ![false, false] = false))
    · fin_cases i <;> rfl
  obtain ⟨C₁, ⟨hC₁, hA₁⟩, -⟩ := huniq ![true, false] (by decide)
  obtain ⟨C₂, ⟨hC₂, hA₂⟩, -⟩ := huniq ![false, true] (by decide)
  obtain ⟨_, -, huniq11⟩ := huniq ![true, true] (by decide)
  have hCeq : C₁ = C₂ := (huniq11 C₁ ⟨hC₁, hagrees11 C₁ hC₁⟩).trans
    (huniq11 C₂ ⟨hC₂, hagrees11 C₂ hC₂⟩).symm
  subst hCeq
  have hA00 : Agrees C₁ ![false, false] := fun i b hb => by
    fin_cases i
    · simpa using hA₂ 0 b hb
    · simpa using hA₁ 1 b hb
  exact Bool.noConfusion
    (((hcov C₁ hC₁).2 _ hA00).symm.trans (by decide : or2 ![false, false] = false))

/-- Concrete strict separations `UP₁(pointerFn 64) < D(pointerFn 64)` and
`C(pointerFn 64) < D(pointerFn 64)`: `UP₁ ≤ 960`, `C ≤ 1820`, while `D ≥ 2144`. -/
private theorem concrete_separation_m64 :
    unambiguousCertificateComplexityFor (pointerFn 64) true <
      Cslib.DecisionTree.complexity (pointerFn 64) ∧
    certificateComplexity (pointerFn 64) <
      Cslib.DecisionTree.complexity (pointerFn 64) := by
  have hcb : cellBits 64 = 14 := by decide
  have hup := unambiguousCertificateComplexityFor_pointerFn_true_le 64
  have hc := certificateComplexity_pointerFn_le 64
  have hd := le_complexity_pointerFn 64
  rw [hcb] at hup hc
  omega

end CslibFrontierTests.Computability.QueryComplexity.PointerFunction
