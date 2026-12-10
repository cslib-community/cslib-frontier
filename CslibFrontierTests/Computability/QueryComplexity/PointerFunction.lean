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
  let x10 : BitString 2 := ![true, false]
  let x01 : BitString 2 := ![false, true]
  let x11 : BitString 2 := ![true, true]
  let x00 : BitString 2 := ![false, false]
  obtain ⟨C₁, ⟨hC₁, hA₁⟩, -⟩ := huniq x10 (by decide)
  obtain ⟨C₂, ⟨hC₂, hA₂⟩, -⟩ := huniq x01 (by decide)
  have hsz₁ : size C₁ ≤ 1 := Nat.le_of_lt_succ ((hcov C₁ hC₁).1.trans_lt hlt)
  have hsz₂ : size C₂ ≤ 1 := Nat.le_of_lt_succ ((hcov C₂ hC₂).1.trans_lt hlt)
  -- Neither `C₁` nor `C₂` can fix coordinate `1` to `false` or coordinate `0` to `false` alone,
  -- because `C₁` must exclude `x00` while agreeing with `x10`, forcing `C₁` to fix only `0 ↦ true`.
  have hC₁_none1 : C₁ 1 = none := by
    by_contra hne
    have h1 : (1 : Fin 2) ∈ support C₁ := by simp [Option.isSome_iff_ne_none, hne]
    have h0 : (0 : Fin 2) ∉ support C₁ := by
      intro h0
      have hcard : ({0, 1} : Finset (Fin 2)).card ≤ (support C₁).card :=
        Finset.card_le_card fun i hi => by
          rcases Finset.mem_insert.1 hi with rfl | hi
          · exact h0
          · rw [Finset.mem_singleton.1 hi]; exact h1
      have : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
      have : (support C₁).card ≤ 1 := hsz₁
      omega
    have hA00 : Agrees C₁ x00 := fun i b hb => by
      fin_cases i
      · change C₁ 0 = some b at hb
        exact absurd (by simp [hb] : (0 : Fin 2) ∈ support C₁) h0
      · have := hA₁ 1 b hb; simpa [x10, x00] using this
    exact Bool.noConfusion (((hcov C₁ hC₁).2 x00 hA00).symm.trans (by decide : or2 x00 = false))
  have hC₂_none0 : C₂ 0 = none := by
    by_contra hne
    have h0 : (0 : Fin 2) ∈ support C₂ := by simp [Option.isSome_iff_ne_none, hne]
    have h1 : (1 : Fin 2) ∉ support C₂ := by
      intro h1
      have hcard : ({0, 1} : Finset (Fin 2)).card ≤ (support C₂).card :=
        Finset.card_le_card fun i hi => by
          rcases Finset.mem_insert.1 hi with rfl | hi
          · exact h0
          · rw [Finset.mem_singleton.1 hi]; exact h1
      have : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
      have : (support C₂).card ≤ 1 := hsz₂
      omega
    have hA00 : Agrees C₂ x00 := fun i b hb => by
      fin_cases i
      · have := hA₂ 0 b hb; simpa [x01, x00] using this
      · change C₂ 1 = some b at hb
        exact absurd (by simp [hb] : (1 : Fin 2) ∈ support C₂) h1
    exact Bool.noConfusion (((hcov C₂ hC₂).2 x00 hA00).symm.trans (by decide : or2 x00 = false))
  -- Both `C₁` and `C₂` then agree with `x11`, contradicting uniqueness since `C₁ ≠ C₂`.
  have hA₁11 : Agrees C₁ x11 := fun i b hb => by
    fin_cases i
    · have := hA₁ 0 b hb; simpa [x10, x11] using this
    · simp [hC₁_none1] at hb
  have hA₂11 : Agrees C₂ x11 := fun i b hb => by
    fin_cases i
    · simp [hC₂_none0] at hb
    · have := hA₂ 1 b hb; simpa [x01, x11] using this
  obtain ⟨Cstar, -, huniq11⟩ := huniq x11 (by decide)
  have hCeq : C₁ = C₂ := (huniq11 C₁ ⟨hC₁, hA₁11⟩).trans (huniq11 C₂ ⟨hC₂, hA₂11⟩).symm
  have hA₁01 : Agrees C₁ x01 := hCeq ▸ hA₂
  have hC₁_none0 : C₁ 0 = none := hCeq ▸ hC₂_none0
  have hA00 : Agrees C₁ x00 := fun i b hb => by
    fin_cases i
    · simp [hC₁_none0] at hb
    · simp [hC₁_none1] at hb
  exact Bool.noConfusion (((hcov C₁ hC₁).2 x00 hA00).symm.trans (by decide : or2 x00 = false))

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
