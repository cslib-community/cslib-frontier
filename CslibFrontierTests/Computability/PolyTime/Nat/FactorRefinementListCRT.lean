/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.FactorRefinement
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListCRT

/-!
# Ordinary-Import Tests for Coprime-Basis Refinement and List CRT

Exercises `factorRefinement`, `natValuation`, `extractPerfectPower`, and `crtList` on concrete
composite and boundary inputs:
* Overlapping composite input `[12, 18, 30]` for `factorRefinement`, plus valuation/multiplicity
  and perfect-power extraction.
* A `crtList` instance containing a modulus of `1`: `[(0, 1), (2, 3), (3, 5)]`.
-/

open Turing.MultiTapeTM.ComputableInPolyTime

namespace CslibFrontierTests.Computability.PolyTime.Nat.FactorRefinementListCRT

/-- Overlapping composite input `[12, 18, 30]` produces a pairwise coprime basis `≥ 2` generating
each input multiplicatively (and every entry has `natValuation = multiplicity`). -/
example :
    let B := factorRefinement [12, 18, 30]
    (∀ x ∈ B, 2 ≤ x) ∧ B.Pairwise Nat.Coprime ∧
      InMulSpan B 12 ∧ InMulSpan B 18 ∧ InMulSpan B 30 := by
  obtain ⟨hge2, hcop, _, hspan⟩ := factorRefinement_spec [12, 18, 30]
  refine ⟨hge2, hcop, hspan 12 (by simp) (by omega),
    hspan 18 (by simp) (by omega), hspan 30 (by simp) (by omega)⟩

/-- `natValuation` agrees with Mathlib's `multiplicity`, including zero and small-base cases. -/
example : natValuation 72 2 = multiplicity 2 72 ∧
    natValuation 0 2 = multiplicity 2 0 ∧
    natValuation 72 1 = multiplicity 1 72 ∧
    natValuation 72 0 = multiplicity 0 72 :=
  ⟨natValuation_eq_multiplicity 72 2, natValuation_eq_multiplicity 0 2,
   natValuation_eq_multiplicity 72 1, natValuation_eq_multiplicity 72 0⟩

/-- `extractPerfectPower` on a composite perfect power (`36 = 6^2`) extracts a non-perfect-power
base under `Cslib.AKS.IsPerfectPower`. -/
example :
    let ng := extractPerfectPower 36
    2 ≤ ng.1 ∧ ng.1 ^ ng.2 = 36 ∧ ¬ Cslib.AKS.IsPerfectPower ng.1 := by
  have h := extractPerfectPower_spec (m := 36) (by omega)
  exact ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩

/-- `crtList` handles a modulus of `1` alongside nontrivial coprime moduli, agreeing with
`Nat.chineseRemainderOfList` modulo the product of the moduli. -/
example :
    let pairs : List (ℕ × ℕ) := [(0, 1), (2, 3), (3, 5)]
    (crtList pairs).2 = 15 ∧ (crtList pairs).1 < 15 ∧
      (crtList pairs).1 ≡ 0 [MOD 1] ∧ (crtList pairs).1 ≡ 2 [MOD 3] ∧
      (crtList pairs).1 ≡ 3 [MOD 5] := by
  have hpos : ∀ p ∈ ([(0, 1), (2, 3), (3, 5)] : List (ℕ × ℕ)), 0 < p.2 := by decide
  have hcop : ([(0, 1), (2, 3), (3, 5)] : List (ℕ × ℕ)).Pairwise
      fun p q => Nat.Coprime p.2 q.2 := by decide
  obtain ⟨hmod, hlt, hcong⟩ := crtList_spec [(0, 1), (2, 3), (3, 5)] hpos hcop
  have hprod : (([(0, 1), (2, 3), (3, 5)] : List (ℕ × ℕ)).map Prod.snd).prod = 15 := by decide
  rw [hprod] at hmod
  exact ⟨hmod, hmod ▸ hlt, hcong (0, 1) (by simp), hcong (2, 3) (by simp), hcong (3, 5) (by simp)⟩

/-- Agreement of `crtList` with `Nat.chineseRemainderOfList` on `[(0, 1), (2, 3), (3, 5)]`. -/
example :
    let pairs : List (ℕ × ℕ) := [(0, 1), (2, 3), (3, 5)]
    have hcop : pairs.Pairwise fun p q => Nat.Coprime p.2 q.2 := by decide
    (crtList pairs).1 =
      (Nat.chineseRemainderOfList Prod.fst Prod.snd pairs hcop).val %
        (pairs.map Prod.snd).prod := by
  have hpos : ∀ p ∈ ([(0, 1), (2, 3), (3, 5)] : List (ℕ × ℕ)), 0 < p.2 := by decide
  have hcop : ([(0, 1), (2, 3), (3, 5)] : List (ℕ × ℕ)).Pairwise
      fun p q => Nat.Coprime p.2 q.2 := by decide
  exact crtList_fst_eq_chineseRemainderOfList_mod [(0, 1), (2, 3), (3, 5)] hpos hcop

end CslibFrontierTests.Computability.PolyTime.Nat.FactorRefinementListCRT
