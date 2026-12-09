/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.BranchingProgram.SavickyZakAndJuknaSemanticRead
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for Semantic Read-`k` Branching Programs, Savický–Žák, and Jukna's Separation

Ordinary-`import` client tests (no `import all`, zero exported declarations, zero `native_decide`,
zero `sorry`) verifying:
* Concrete computable boundary evaluations of `savickyZakPointer` (`p = 5`) and
  `outDegOneHamMatrix` (`n = 1, 2, 3`);
* Non-vacuity witness for `card_pow_add_two_le_size_of_isSemanticReadOne` on an explicit `4`-bit
  `2`-subfunction-mixed Boolean function (`2 ^ 1 + 2 = 4 ≤ P.size`);
* Concrete prime `p = 251` and infinite-prime witnesses for
  `savickyZakPointer_semanticReadOne_separation` (`Q.size = 62752 < 2 ^ 61 + 2 ≤ P.size`);
* Concrete crossover (`n = 48`: `Q.size ≤ 5308418` and `Q.toNBP.wireCount ≤ 15925255 < 2 ^ 24`)
  and asymptotic `ε = 1 / 100` witnesses for `outDegOneHamMatrix_semantic_vs_syntactic_separation`.
-/

open Finset Cslib.BranchingPrograms

/-! ### Concrete computable boundary evaluations -/

/-- At `p = 5` (`m = 4`), `savickyZakPointer 5` returns `false` on `0000` (`s = 0`), `true` on
`1000` (`s = 1`, `x 0 = true`), `true` on `0100` (`s = 2`, `x 1 = true`), and `false` on `1100`
(`s = 3`, `x 2 = false`). -/
example :
    savickyZakPointer 5 (fun _ => false) = false ∧
    savickyZakPointer 5 (fun i => decide (i.val = 0)) = true ∧
    savickyZakPointer 5 (fun i => decide (i.val = 1)) = true ∧
    savickyZakPointer 5 (fun i => decide (i.val = 0 ∨ i.val = 1)) = false := by
  decide

/-- Model boundary checks for `outDegOneHamMatrix` at `n = 1, 2, 3`:
* `n = 1`: `< 2` guard returns `false`;
* `n = 2`: unique Hamiltonian path `0 → 1` with zero sink row (`01 / 00`) returns `true`, while
  self-loop `0 → 0` (`10 / 00`) and nonzero sink row (`01 / 10`) return `false`;
* `n = 3`: Hamiltonian path `0 → 1 → 2` (`010 / 001 / 000`) returns `true`, while premature sink
  hit `0 → 2` (`001 / 010 / 000`), `2`-cycle `0 ↔ 1` (`010 / 100 / 000`), and out-degree-`2` row
  (`011 / 001 / 000`) all return `false`. -/
example :
    outDegOneHamMatrix 1 (fun _ => false) = false ∧
    outDegOneHamMatrix 2 (fun idx => decide (idx.val = 1)) = true ∧
    outDegOneHamMatrix 2 (fun idx => decide (idx.val = 0)) = false ∧
    outDegOneHamMatrix 2 (fun idx => decide (idx.val = 1 ∨ idx.val = 2)) = false ∧
    outDegOneHamMatrix 3 (fun idx => decide (idx.val = 1 ∨ idx.val = 5)) = true ∧
    outDegOneHamMatrix 3 (fun idx => decide (idx.val = 2 ∨ idx.val = 4)) = false ∧
    outDegOneHamMatrix 3 (fun idx => decide (idx.val = 1 ∨ idx.val = 3)) = false ∧
    outDegOneHamMatrix 3 (fun idx => decide (idx.val = 1 ∨ idx.val = 2 ∨ idx.val = 5)) = false := by
  decide

/-! ### Non-vacuity witness for `card_pow_add_two_le_size_of_isSemanticReadOne` -/

/-- Explicit `4`-bit Boolean polynomial `(x₀ ∧ x₁) ⊕ (x₁ ∧ x₂) ⊕ (x₂ ∧ x₃) ⊕ (x₀ ∧ x₂ ∧ x₃) ⊕
x₀ ⊕ x₃` satisfies `IsSubfuncMixed 2`, so every semantic read-once deterministic branching program
computing it has at least `2 ^ 1 + 2 = 4` nodes. -/
example :
    let f : (Fin 4 → Bool) → Bool := fun x =>
      ((x 0 && x 1) ^^ (x 1 && x 2) ^^ (x 2 && x 3) ^^ (x 0 && x 2 && x 3) ^^ x 0 ^^ x 3)
    IsSubfuncMixed 2 f ∧
    ∀ P : BranchingProgram (Fin 4) Bool,
      P.IsSemanticReadK 1 → (∀ x, P.eval x = f x) → 4 ≤ P.size := by
  intro f
  have hcheck : ∀ U ∈ (univ : Finset (Finset (Fin 4))).filter (fun U => U.card ≤ 2),
      ∀ β₁ : Fin 4 → Bool, ∀ β₂ : Fin 4 → Bool,
        (∃ i ∈ U, β₁ i ≠ β₂ i) →
        ∃ γ : Fin 4 → Bool,
          f (fun i => if i ∈ U then β₁ i else γ i) ≠
            f (fun i => if i ∈ U then β₂ i else γ i) := by
    decide
  have hmix : IsSubfuncMixed (2 * 1) f := by
    intro U hU β₁ β₂ hdiff _
    exact hcheck U (mem_filter.mpr ⟨mem_univ U, hU⟩) β₁ β₂ hdiff
  refine ⟨hmix, fun P hsem hcomp => ?_⟩
  have h := card_pow_add_two_le_size_of_isSemanticReadOne
    (α := Bool) (t := 1) (m := 4) (by decide) le_rfl (by decide) hmix P hsem hcomp
  simpa using h

/-! ### Concrete and infinite-family witnesses for `savickyZakPointer_semanticReadOne_separation` -/

/-- Companion infinite-prime witness: infinitely many primes satisfy `251 ≤ p`. -/
example (N : ℕ) : ∃ p, N ≤ p ∧ 251 ≤ p ∧ Nat.Prime p := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max N 251)
  exact ⟨p, le_trans (le_max_left _ _) hp_ge, le_trans (le_max_right _ _) hp_ge, hp_prime⟩

/-- Concrete prime `p = 251` (`m = 250`): `savickyZakPointer 251` has a time-`251` semantic
read-`2` deterministic branching program `Q` of exact size `62752`, while every semantic read-`1`
deterministic branching program `P` computing it satisfies `2 ^ 61 + 2 ≤ P.size` (`Q.size <
P.size`). -/
example :
    ∃ Q : BranchingProgram (Fin 250) Bool,
      (∀ x, Q.eval x = savickyZakPointer 251 x) ∧
      Q.RunsInTime 251 ∧
      Q.IsSemanticReadK 2 ∧
      Q.size = 62752 ∧
      ∀ P : BranchingProgram (Fin 250) Bool,
        P.IsSemanticReadK 1 → (∀ x, P.eval x = savickyZakPointer 251 x) →
        2 ^ 61 + 2 ≤ P.size ∧ Q.size < P.size := by
  have : Fact (Nat.Prime 251) := ⟨by norm_num⟩
  obtain ⟨⟨Q, heval, htime, hsem2, hsize⟩, hlb⟩ :=
    savickyZakPointer_semanticReadOne_separation (p := 251) le_rfl
  refine ⟨Q, heval, htime, hsem2, by omega, fun P hsem1 hP => ?_⟩
  have hP_lb := hlb P hsem1 hP
  have hlt : 62752 < 2 ^ 61 + 2 := by norm_num
  exact ⟨hP_lb, by omega⟩

/-! ### Concrete crossover and asymptotic witnesses for Jukna's separation -/

/-- At `n = 48` (`m = 2304`), `outDegOneHamMatrix 48` has an accepting-semantic-read-`1`
deterministic branching program `Q` running in time `2304` with `Q.size ≤ 5308418` and compiled
nondeterministic wire count `Q.toNBP.wireCount ≤ 15925255`, strictly smaller than the `2 ^ 24 =
16777216` wire lower bound on any syntactic read-once `NBP` recognizing `outDegOneHamMatrix 48`. -/
example :
    ∃ Q : BranchingProgram (Fin (48 * 48)) Bool,
      Q.IsAcceptSemanticReadK 1 ∧
      Q.RunsInTime (48 * 48) ∧
      Q.size ≤ 5308418 ∧
      Q.toNBP.wireCount ≤ 15925255 ∧
      (∀ x, Q.eval x = outDegOneHamMatrix 48 x) ∧
      ∀ {s : ℕ} (P : NBP (Fin (48 * 48)) Bool s),
        P.IsReadK 1 → (∀ x, P.Accepts x ↔ outDegOneHamMatrix 48 x = true) →
        16777216 ≤ P.wireCount ∧ Q.toNBP.wireCount < P.wireCount := by
  obtain ⟨⟨Q, hsem, htime, hsize, heval⟩, hlb⟩ :=
    outDegOneHamMatrix_semantic_vs_syntactic_separation.1 48 (by omega)
  have hsize_num : Q.size ≤ 5308418 := hsize.trans (by norm_num)
  have hwire : Q.toNBP.wireCount ≤ 15925255 := by
    have hw := Q.wireCount_toNBP_le_card_add_one
    simp only [Fintype.card_bool] at hw
    omega
  refine ⟨Q, hsem, htime, hsize_num, hwire, heval, fun P hread hcomp => ?_⟩
  have hP := hlb P hread hcomp
  have h24 : (2 : ℕ) ^ (48 / 2) = 16777216 := by norm_num
  rw [h24] at hP
  exact ⟨hP, by omega⟩

/-- Non-vacuity of the asymptotic Brégman–Minc exponent at `ε = 1 / 100`: extracts an explicit
threshold `N₀` above which every syntactic read-once `NBP` recognizing `outDegOneHamMatrix n`
satisfies `(2 : ℝ) ^ ((Real.binEntropy (1 - 1 / √2) / Real.log 2 - 1 / 100) * n) ≤ P.wireCount`. -/
example :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ {s : ℕ} (P : NBP (Fin (n * n)) Bool s),
      P.IsReadK 1 → (∀ x, P.Accepts x ↔ outDegOneHamMatrix n x = true) →
      (2 : ℝ) ^ ((Real.binEntropy (1 - 1 / Real.sqrt 2) / Real.log 2 - 1 / 100) * n) ≤
        P.wireCount := by
  have hev := outDegOneHamMatrix_semantic_vs_syntactic_separation.2 (ε := 1 / 100) (by norm_num)
  exact Filter.eventually_atTop.mp hev
