/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.TopDown.RoundHierarchy

/-!
# Tests for `CslibFrontier.Computability.Communication.TopDown.RoundHierarchy`

Concrete instances exercising `RoundKWPoly`, `RoundKWPoly_eq_AC0Depth`, the `(d + 1)`-vs-`d`
Karchmer–Wigderson Sipser tree bounds, and the strict polynomial-alphabet round hierarchy.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CslibFrontierTests.Computability.Communication.TopDown.RoundHierarchy

open Cslib Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Sipser Cslib.Communication

/-- The all-true language admits an explicit 1-round KW protocol over `Fin n` (Alice sends the
first `false` coordinate), placing it in `RoundKWPoly 1` and hence in `AC0Depth 1`. -/
example :
    let L : Language Bool := {w | ∀ b ∈ w, b = true}
    L ∈ RoundKWPoly 1 ∧ L ∈ AC0Depth 1 := by
  intro L
  have hmem : L ∈ RoundKWPoly 1 := by
    refine ⟨id, by fun_prop, fun n hn => ?_⟩
    let send : (Fin n → Bool) → Fin n := fun x =>
      ((List.finRange n).find? fun i => !x i).getD ⟨0, hn⟩
    refine ⟨.alice send fun i => .output i, fun x y hx hy => ?_⟩
    have hy' : ∀ i : Fin n, y i = true := fun i =>
      (Language.slice_eq_true_iff.1 hy) (y i) (List.mem_ofFn.2 ⟨i, rfl⟩)
    have hx' : ∃ i : Fin n, x i = false := by
      by_contra h
      push Not at h
      have htrue : L.slice n x = true := Language.slice_eq_true_iff.2 fun b hb => by
        rcases List.mem_ofFn.1 hb with ⟨i, rfl⟩
        exact Bool.eq_true_of_not_eq_false (h i)
      exact Bool.false_ne_true (hx.symm.trans htrue)
    rcases hx' with ⟨i₀, hi₀⟩
    cases hfind : (List.finRange n).find? (fun i => !x i) with
    | none =>
      have hnone := List.find?_eq_none.1 hfind i₀ (List.mem_finRange i₀)
      simp [hi₀] at hnone
    | some j =>
      have hj := List.find?_some hfind
      have hxj : x j = false := by simpa using hj
      simp [RoundProtocol.run_alice, send, hfind, DiffersAt, hxj, hy' j]
  exact ⟨hmem, (RoundKWPoly_eq_AC0Depth le_rfl).subset hmem⟩

/-- At `d = 1, s = 2`, the depth-2 Sipser tree `OR_2 ∘ AND_2` on `4` leaves has a 2-round KW
protocol over an alphabet of size at most `8`, whereas no 1-round protocol over an arbitrary
(even infinite, e.g. `ℕ`) alphabet solves it. -/
example :
    treeLeaves (sipserWidths 2 0) = 4 ∧
    (∃ (M : Type) (_ : Fintype M), Fintype.card M ≤ 8 ∧
      ∃ P : KWRoundProtocol (Fin (treeLeaves (sipserWidths 2 0))) M 2,
        P.SolvesKW (altTree true (sipserWidths 2 0))) ∧
    (∀ P : KWRoundProtocol (Fin (treeLeaves (sipserWidths 2 0))) ℕ 1,
      ¬ P.SolvesKW (altTree true (sipserWidths 2 0))) := by
  have hleaves : treeLeaves (sipserWidths 2 0) = 4 := by decide
  obtain ⟨M, inst, hcard, P, hP⟩ := exists_kwRoundProtocol_sipser_succ 1 2 le_rfl le_rfl
  refine ⟨hleaves, ⟨M, inst, by simpa [hleaves] using hcard, P, hP⟩,
    fun Q => not_solvesKW_sipser_one le_rfl Q⟩

/-- At `d = 2, s = 5`, `2 ^ 5 = 32 > 2 * (2 + 1) ^ 2 = 18`, so no 2-round KW protocol over `Bool`
solves the depth-3 Sipser tree; at `d = 2, s = 2`, the `Real.rpow` lower bound applies with
`sipserExp 1 = 8` and `sipserConst 1 = 160`. -/
example :
    (∀ P : KWRoundProtocol (Fin (treeLeaves (sipserWidths 5 1))) Bool 2,
      ¬ P.SolvesKW (altTree true (sipserWidths 5 1))) ∧
    (∀ {M : Type} [Fintype M] (P : KWRoundProtocol (Fin (treeLeaves (sipserWidths 2 1))) M 2),
      P.SolvesKW (altTree true (sipserWidths 2 1)) →
      (2 : ℝ) ^ ((treeLeaves (sipserWidths 2 1) : ℝ) ^ ((8 : ℝ)⁻¹) / 160) ≤
        2 * ((Fintype.card M + 1 : ℕ) : ℝ) ^ 2) := by
  refine ⟨fun P hP => ?_, fun {M} _ P hP => ?_⟩
  · have hlb := two_pow_le_card_alphabet_of_solvesKW_sipser (d := 2) (s := 5) le_rfl (by decide)
      P hP
    simp only [Fintype.card_bool] at hlb
    omega
  · have hlb := two_rpow_le_card_alphabet_of_solvesKW_sipser (d := 2) (s := 2) le_rfl le_rfl P hP
    simpa [sipserExp, sipserConst] using hlb

/-- The strict polynomial-alphabet round hierarchy yields separating languages at `d = 1` vs `2`
and `d = 1` vs `4`. -/
example :
    (∃ L, L ∈ RoundKWPoly 2 ∧ L ∉ RoundKWPoly 1) ∧
    (∃ L, L ∈ RoundKWPoly 4 ∧ L ∉ RoundKWPoly 1) := by
  obtain ⟨L₁, hL₁, hL₁'⟩ := Set.exists_of_ssubset (RoundKWPoly_ssubset_succ (d := 1) le_rfl)
  obtain ⟨L₂, hL₂, hL₂'⟩ :=
    Set.exists_of_ssubset (RoundKWPoly_ssubset_of_lt (d₁ := 1) (d₂ := 4) le_rfl (by decide))
  exact ⟨⟨L₁, hL₁, hL₁'⟩, ⟨L₂, hL₂, hL₂'⟩⟩

end CslibFrontierTests.Computability.Communication.TopDown.RoundHierarchy
