/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Quantum.SymSubspace
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Client Witnesses for `SymSubspace`

Concrete finite-dimensional witnesses exercising `permMatrix`, `symProj`, `symIsometry`,
`tensorPowerState`, and the strict separation between `IsPermInvariant` and `IsBoseSymmetric`
(via the 2-qubit singlet state).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Quantum.SymSubspace

open Cslib.Quantum Matrix
open scoped ComplexOrder

/-- On two qubits (`k = 2`, `ι = Fin 2`), the symmetric subspace has dimension `3`, `symIsometry`
is an isometry onto `symProj 2 (Fin 2)`, and concrete entries of `symProj 2 (Fin 2)` match
`Π_sym^{(2)} = (I + SWAP) / 2`. -/
example :
    Fintype.card (Sym (Fin 2) 2) = 3 ∧
    (symIsometry 2 (Fin 2))ᴴ * symIsometry 2 (Fin 2) = 1 ∧
    symIsometry 2 (Fin 2) * (symIsometry 2 (Fin 2))ᴴ = symProj 2 (Fin 2) ∧
    symProj 2 (Fin 2) ![0, 0] ![0, 0] = 1 ∧
    symProj 2 (Fin 2) ![0, 1] ![1, 0] = (2 : ℂ)⁻¹ ∧
    symProj 2 (Fin 2) ![0, 0] ![0, 1] = 0 := by
  refine ⟨?_, symIsometry_conjTranspose_mul 2,
    symIsometry_mul_conjTranspose 2, ?_, ?_, ?_⟩
  · rw [Sym.card_sym_eq_choose]
    decide
  · rw [symProj_apply]
    have hcard : (Finset.univ.filter
        (fun π : Equiv.Perm (Fin 2) => (![0, 0] : Fin 2 → Fin 2) ∘ π = ![0, 0])).card = 2 := by
      decide
    rw [hcard]
    norm_num
  · rw [symProj_apply]
    have hcard : (Finset.univ.filter
        (fun π : Equiv.Perm (Fin 2) => (![0, 1] : Fin 2 → Fin 2) ∘ π = ![1, 0])).card = 1 := by
      decide
    rw [hcard]
    norm_num
  · rw [symProj_apply]
    have hcard : (Finset.univ.filter
        (fun π : Equiv.Perm (Fin 2) => (![0, 0] : Fin 2 → Fin 2) ∘ π = ![0, 1])).card = 0 := by
      decide
    rw [hcard]
    norm_num

/-- Positive witness: `|0⟩^{⊗ 2}` has unit norm, is Bose-symmetric (hence permutation-invariant),
compresses via `symIsometry` to a density matrix on `Sym (Fin 2) 2`, and lifts back identically. -/
example :
    let ψ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let ρ := pureState (tensorPowerState 2 ψ)
    ‖tensorPowerState 2 ψ‖ = 1 ∧
    IsBoseSymmetric 2 ρ ∧
    IsPermInvariant 2 ρ ∧
    IsDensityMatrix ((symIsometry 2 (Fin 2))ᴴ * ρ * symIsometry 2 (Fin 2)) ∧
    symIsometry 2 (Fin 2) * ((symIsometry 2 (Fin 2))ᴴ * ρ * symIsometry 2 (Fin 2)) *
      (symIsometry 2 (Fin 2))ᴴ = ρ := by
  intro ψ ρ
  have hψ : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [ψ]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hbose : IsBoseSymmetric 2 ρ := isBoseSymmetric_pureState_tensorPowerState 2 ψ
  exact ⟨by rw [norm_tensorPowerState, hψ, one_pow],
    hbose,
    hbose.isPermInvariant (posSemidef_pureState _).isHermitian,
    isDensityMatrix_symCompress_tensorPowerState hψ,
    symIsometry_conj_symCompress_tensorPowerState 2 ψ⟩

/-- Negative / separation witness: the antisymmetric singlet projector `|Ψ⁻⟩⟨Ψ⁻|` (on unnormalized
`|01⟩ - |10⟩`) is permutation-invariant (`IsPermInvariant 2`) yet NOT Bose-symmetric
(`¬ IsBoseSymmetric 2`). -/
example :
    let ψ : EuclideanSpace ℂ (Fin 2 → Fin 2) :=
      WithLp.toLp 2 fun u => if u = ![0, 1] then 1 else if u = ![1, 0] then -1 else 0
    IsPermInvariant 2 (pureState ψ) ∧ ¬ IsBoseSymmetric 2 (pureState ψ) := by
  intro ψ
  have hswap : ∀ π : Equiv.Perm (Fin 2), ∀ u : Fin 2 → Fin 2,
      ψ.ofLp (u ∘ π) = (if π = 1 then (1 : ℂ) else -1) * ψ.ofLp u := by
    intro π u
    have hcases : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1 := by decide
    rcases hcases π with rfl | rfl
    · simp
    · have hneq : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by decide
      simp only [hneq, ↓reduceIte, ψ]
      by_cases h1 : u = ![0, 1]
      · subst h1
        have hc : ((![0, 1] : Fin 2 → Fin 2) ∘ Equiv.swap 0 1) = ![1, 0] := by
          funext j
          fin_cases j <;> rfl
        have hne : (![1, 0] : Fin 2 → Fin 2) ≠ ![0, 1] := by decide
        rw [hc]
        simp [hne]
      · by_cases h2 : u = ![1, 0]
        · subst h2
          have hc : ((![1, 0] : Fin 2 → Fin 2) ∘ Equiv.swap 0 1) = ![0, 1] := by
            funext j
            fin_cases j <;> rfl
          rw [hc]
          simp [h1]
        · have hc1 : u ∘ Equiv.swap 0 1 ≠ ![0, 1] := fun h => h2 (by
            funext j
            have := congrFun h (Equiv.swap 0 1 j)
            fin_cases j <;> simpa using this)
          have hc2 : u ∘ Equiv.swap 0 1 ≠ ![1, 0] := fun h => h1 (by
            funext j
            have := congrFun h (Equiv.swap 0 1 j)
            fin_cases j <;> simpa using this)
          simp [h1, h2, hc1, hc2]
  constructor
  · intro π
    have hmul : permMatrix π * pureState ψ = (if π = 1 then (1 : ℂ) else -1) • pureState ψ := by
      ext u v
      rw [permMatrix_mul_apply]
      simp only [Matrix.smul_apply, pureState_apply, smul_eq_mul, hswap π u, mul_assoc]
    have hH : (pureState ψ).IsHermitian := (posSemidef_pureState ψ).isHermitian
    have hright : pureState ψ * (permMatrix π)ᴴ =
        (if π = 1 then (1 : ℂ) else -1) • pureState ψ := by
      have h1 := congrArg Matrix.conjTranspose hmul
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hH.eq] at h1
      have hstar : star (if π = 1 then (1 : ℂ) else -1) = if π = 1 then (1 : ℂ) else -1 := by
        split_ifs <;> simp
      rwa [hstar] at h1
    rw [Matrix.mul_assoc, hright, Matrix.mul_smul, hmul, smul_smul]
    split_ifs <;> simp
  · intro hbose
    have h := congrFun (congrFun (hbose (Equiv.swap 0 1)) ![0, 1]) ![0, 1]
    rw [permMatrix_mul_apply] at h
    have hc : ((![0, 1] : Fin 2 → Fin 2) ∘ Equiv.swap 0 1) = ![1, 0] := by
      funext j
      fin_cases j <;> rfl
    have hne : (![1, 0] : Fin 2 → Fin 2) ≠ ![0, 1] := by decide
    rw [hc] at h
    simp only [pureState_apply, ψ, hne, ↓reduceIte, star_one, mul_one] at h
    norm_num at h

/-- Boundary witness at `k = 0`: `symProj 0 (Fin 2) = 1` and `Fintype.card (Sym (Fin 2) 0) = 1`. -/
example : symProj 0 (Fin 2) = 1 ∧ Fintype.card (Sym (Fin 2) 0) = 1 := by
  refine ⟨?_, ?_⟩
  · ext u v
    rw [symProj_apply, Matrix.one_apply]
    have huv : u = v := funext fun i => i.elim0
    subst huv
    have hcard : (Finset.univ.filter
        (fun π : Equiv.Perm (Fin 0) => u ∘ π = u)).card = 1 := by
      have hall : Finset.univ.filter (fun π : Equiv.Perm (Fin 0) => u ∘ π = u) = Finset.univ := by
        ext π
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact funext fun i => i.elim0
      rw [hall, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      rfl
    rw [hcard]
    simp
  · rw [Sym.card_sym_eq_choose]
    decide

end CslibFrontierTests.Foundations.Quantum.SymSubspace
