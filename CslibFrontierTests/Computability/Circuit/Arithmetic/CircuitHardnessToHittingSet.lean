/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.CircuitHardnessToHittingSet

/-!
# Arithmetic root circuits and Kabanets–Impagliazzo hitting sets

Client checks exercising `NWDesign`, `RootCircuit`, and `CircuitHardnessToHittingSet` over `ℚ`:

* `nwDesign 2 4` forms a `(2, 2)`-design in a universe of at most `12` points, and the boundary
  case `nwDesign 0 1` forms a `(0, 0)`-design.
* Applying `exists_circuit_of_root` to `y - (x₀ * x₁ + 1)` recovers a circuit for `x₀ * x₁ + 1`,
  and applying it to `y - x₀` in `3 + 1` variables (with two inactive variables) preserves the
  variable-free `(s + D + 2) ^ 18` size bound.
* Applying `exists_circuit_root_of_generator_vanishing` to `x₀ - x₁` on two copies of a single
  seed variable produces a nonzero root-vanishing circuit for `X 0`.
* Instantiating `eventually_isHittingSet_kiHittingSet_of_permanentHard` and
  `frequently_isHittingSet_kiHittingSet_of_not_mem_VP` at `ε = 1 / 2` over `ℚ` hits the concrete
  nonzero polynomial `x₀ + x₁` with a hitting set of size at most `2 ^ √s`.
-/

@[expose] public section

namespace CslibFrontierTests.CircuitHardnessToHittingSet

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic Filter Finset MvPolynomial

/-! ### `NWDesign` witnesses -/

theorem designPrime_two_bounds :
    (designPrime 2).Prime ∧ 2 < designPrime 2 ∧ designPrime 2 ≤ 6 :=
  ⟨designPrime_prime 2, lt_designPrime 2, designPrime_le 2⟩

theorem card_designUniverse_two :
    Fintype.card (DesignUniverse 2) ≤ 12 :=
  card_designUniverse_le 2

theorem isDesign_nwDesign_two_four :
    IsDesign (fun i => univ.map (nwDesign 2 4 i)) 2 2 := by
  have hlog : Nat.log 2 4 = 2 := by decide
  rw [← hlog]
  exact isDesign_nwDesign 2 4

/-- Boundary case with empty blocks (`m = 0`, `n = 1`). -/
theorem isDesign_nwDesign_zero :
    IsDesign (fun i => univ.map (nwDesign 0 1 i)) 0 0 := by
  simpa using isDesign_nwDesign 0 1

/-! ### `RootCircuit` witnesses -/

/-- The polynomial `y - (x₀ * x₁ + 1)` over `ℚ`, with `y = X 2`. -/
noncomputable def sampleQ : MvPolynomial (Fin 3) ℚ :=
  X 2 + C (-1 : ℚ) * (X 0 * X 1 + 1)

theorem hasCircuit_sampleQ : HasCircuit sampleQ 7 := by
  have h01 : HasCircuit (X 0 * X 1 : MvPolynomial (Fin 3) ℚ) 1 :=
    HasCircuit.mul (HasCircuit.X 0) (HasCircuit.X 1)
  have h011 : HasCircuit (X 0 * X 1 + 1 : MvPolynomial (Fin 3) ℚ) 3 := by
    simpa only [map_one] using HasCircuit.add h01 (HasCircuit.C 1)
  have hneg : HasCircuit (C (-1 : ℚ) * (X 0 * X 1 + 1) : MvPolynomial (Fin 3) ℚ) 5 :=
    (HasCircuit.mul (HasCircuit.C (-1)) h011).mono (by omega)
  exact (HasCircuit.add (HasCircuit.X 2) hneg).mono (by omega)

theorem exists_circuit_root_sampleQ :
    HasCircuit (X 0 * X 1 + 1 : MvPolynomial (Fin 2) ℚ) ((7 + 2 + 2) ^ 18) := by
  refine exists_circuit_of_root (Q := sampleQ) ?_ hasCircuit_sampleQ ?_ ?_
  · intro h
    have h1 := congrArg (eval ![0, 0, 0]) h
    simp [sampleQ] at h1
  · have hmul : (X 0 * X 1 : MvPolynomial (Fin 3) ℚ).totalDegree ≤ 2 :=
      (totalDegree_mul _ _).trans (by simp [totalDegree_X])
    have hadd : (X 0 * X 1 + 1 : MvPolynomial (Fin 3) ℚ).totalDegree ≤ 2 :=
      (totalDegree_add _ _).trans (max_le hmul (by simp))
    have hprod : (C (-1 : ℚ) * (X 0 * X 1 + 1) : MvPolynomial (Fin 3) ℚ).totalDegree ≤ 2 :=
      (totalDegree_mul _ _).trans (by simpa using hadd)
    exact (totalDegree_add _ _).trans (max_le (by simp [totalDegree_X]) hprod)
  · have h2 : (Fin.lastCases (X 0 * X 1 + 1) X : Fin 3 → MvPolynomial (Fin 2) ℚ) 2 =
        X 0 * X 1 + 1 := Fin.lastCases_last (n := 2)
    have h0 : (Fin.lastCases (X 0 * X 1 + 1) X : Fin 3 → MvPolynomial (Fin 2) ℚ) 0 = X 0 :=
      Fin.lastCases_castSucc (n := 2) 0
    have h1 : (Fin.lastCases (X 0 * X 1 + 1) X : Fin 3 → MvPolynomial (Fin 2) ℚ) 1 = X 1 :=
      Fin.lastCases_castSucc (n := 2) 1
    simp [sampleQ, h0, h1, h2]

/-- Boundary witness with inactive variables (`x₁`, `x₂` unused in `y - x₀` on `Fin 4`): the size
bound `(3 + 1 + 2) ^ 18` does not depend on the ambient variable count. -/
theorem exists_circuit_root_inactive :
    HasCircuit (X 0 : MvPolynomial (Fin 3) ℚ) ((3 + 1 + 2) ^ 18) := by
  let Q : MvPolynomial (Fin 4) ℚ := X 3 + C (-1 : ℚ) * X 0
  have hQ0 : Q ≠ 0 := by
    intro h
    have h1 := congrArg (eval ![0, 0, 0, 1]) h
    simp [Q] at h1
  have hQc : HasCircuit Q 3 := by
    have hneg : HasCircuit (C (-1 : ℚ) * X 0 : MvPolynomial (Fin 4) ℚ) 2 :=
      HasCircuit.mul (HasCircuit.C (-1)) (HasCircuit.X 0)
    exact HasCircuit.add (HasCircuit.X 3) hneg
  have hQd : Q.totalDegree ≤ 1 := by
    have hprod : (C (-1 : ℚ) * X 0 : MvPolynomial (Fin 4) ℚ).totalDegree ≤ 1 :=
      (totalDegree_mul _ _).trans (by simp [totalDegree_X])
    exact (totalDegree_add _ _).trans (max_le (by simp [totalDegree_X]) hprod)
  refine exists_circuit_of_root hQ0 hQc hQd ?_
  have h3 : (Fin.lastCases (X 0) X : Fin 4 → MvPolynomial (Fin 3) ℚ) 3 = X 0 :=
    Fin.lastCases_last (n := 3)
  have h0 : (Fin.lastCases (X 0) X : Fin 4 → MvPolynomial (Fin 3) ℚ) 0 = X 0 :=
    Fin.lastCases_castSucc (n := 3) 0
  simp [Q, h0, h3]

/-! ### `CircuitHardnessToHittingSet` witnesses -/

/-- The `2 × 2` generic permanent over `ℚ` has individual degree at most `1` in every entry. -/
theorem degreeOf_perm_two (k : Fin 4) :
    ((genericMatrix ℚ 2).permanent).degreeOf k ≤ 1 :=
  degreeOf_permanent_genericMatrix_le 2 k

/-- Hybrid-argument witness: `x₀ - x₁` vanishes on `nwGenerator (X 0)` with two copies of a single
seed variable, yielding a nonzero circuit polynomial with `X 0` as a root. -/
theorem exists_circuit_root_difference :
    ∃ Q : MvPolynomial (Fin 2) ℚ, Q ≠ 0 ∧ HasCircuit Q (3 + 2 * (2 ^ 1 * (1 + 2))) ∧
      Q.totalDegree ≤ 1 * (1 + 1) ∧
      aeval (Fin.lastCases (X 0) X : Fin 2 → MvPolynomial (Fin 1) ℚ) Q = 0 := by
  let P : MvPolynomial (Fin 2) ℚ := X 0 + C (-1 : ℚ) * X 1
  have hP0 : P ≠ 0 := by
    intro h
    have h1 := congrArg (eval ![1, 0]) h
    simp [P] at h1
  have hPc : HasCircuit P 3 :=
    HasCircuit.add (HasCircuit.X 0) (HasCircuit.mul (HasCircuit.C (-1)) (HasCircuit.X 1))
  have hPd : P.totalDegree ≤ 1 := by
    have h1 : (C (-1 : ℚ) * X 1 : MvPolynomial (Fin 2) ℚ).totalDegree ≤ 1 :=
      (totalDegree_mul _ _).trans (by simp [totalDegree_X])
    exact (totalDegree_add _ _).trans (max_le (by simp [totalDegree_X]) h1)
  refine exists_circuit_root_of_generator_vanishing
    (L := Fin 1) (S := fun _ : Fin 2 => Function.Embedding.refl (Fin 1))
    (fun i => by rw [degreeOf_X]; split_ifs <;> simp) (by simp [totalDegree_X])
    (fun _ _ _ => (Finset.card_le_univ _).trans (by simp)) hP0 hPc hPd ?_
  simp [P]

/-- The concrete nonzero polynomial `x₀ + x₁` in `n ≥ 2` variables. -/
noncomputable def sumPoly {n : ℕ} (hn : 2 ≤ n) : MvPolynomial (Fin n) ℚ :=
  X ⟨0, by omega⟩ + X ⟨1, by omega⟩

theorem sumPoly_ne_zero {n : ℕ} (hn : 2 ≤ n) : sumPoly hn ≠ 0 := by
  intro h
  have h1 := congrArg (eval fun _ => (1 : ℚ)) h
  norm_num [sumPoly] at h1

theorem hasCircuit_sumPoly {n : ℕ} (hn : 2 ≤ n) : HasCircuit (sumPoly hn) 1 :=
  HasCircuit.add (HasCircuit.X ⟨0, by omega⟩) (HasCircuit.X ⟨1, by omega⟩)

theorem totalDegree_sumPoly_le {n : ℕ} (hn : 2 ≤ n) : (sumPoly hn).totalDegree ≤ 1 :=
  (totalDegree_add _ _).trans (max_le (by simp [totalDegree_X]) (by simp [totalDegree_X]))

/-- Under `PermanentHard ℚ`, for all sufficiently large `s`, `kiHittingSet ℚ (1 / 2) s s` has size
at most `2 ^ √s` and contains a point where `x₀ + x₁` does not vanish. -/
theorem eventually_kiHittingSet_hits_sumPoly (hP : PermanentHard ℚ) :
    ∀ᶠ s : ℕ in atTop, ∃ hs : 2 ≤ s,
      (#(kiHittingSet ℚ (1 / 2) s s) : ℝ) ≤ 2 ^ ((s : ℝ) ^ (1 / 2 : ℝ)) ∧
      ∃ x ∈ kiHittingSet ℚ (1 / 2) s s, eval x (sumPoly hs) ≠ 0 := by
  filter_upwards [eventually_isHittingSet_kiHittingSet_of_permanentHard hP
    (by norm_num : (0 : ℝ) < 1 / 2), eventually_ge_atTop 2] with s hH hs
  obtain ⟨hhit, hcard⟩ := hH s le_rfl
  refine ⟨hs, hcard, hhit (sumPoly hs)
    ⟨(hasCircuit_sumPoly hs).mono (by omega), (totalDegree_sumPoly_le hs).trans (by omega)⟩
    (sumPoly_ne_zero hs)⟩

/-- Under `permFamily ℚ ∉ VP ℚ`, for infinitely many `s`, `kiHittingSet ℚ (1 / 2) s s` has size at
most `2 ^ √s` and contains a point where `x₀ + x₁` does not vanish. -/
theorem frequently_kiHittingSet_hits_sumPoly (hVP : permFamily ℚ ∉ VP ℚ) :
    ∃ᶠ s : ℕ in atTop, ∃ hs : 2 ≤ s,
      (#(kiHittingSet ℚ (1 / 2) s s) : ℝ) ≤ 2 ^ ((s : ℝ) ^ (1 / 2 : ℝ)) ∧
      ∃ x ∈ kiHittingSet ℚ (1 / 2) s s, eval x (sumPoly hs) ≠ 0 := by
  have hfreq := (frequently_isHittingSet_kiHittingSet_of_not_mem_VP hVP
    (by norm_num : (0 : ℝ) < 1 / 2)).and_eventually (eventually_ge_atTop 2)
  refine hfreq.mono fun s ⟨hH, hs⟩ => ?_
  obtain ⟨hhit, hcard⟩ := hH s le_rfl
  refine ⟨hs, hcard, hhit (sumPoly hs)
    ⟨(hasCircuit_sumPoly hs).mono (by omega), (totalDegree_sumPoly_le hs).trans (by omega)⟩
    (sumPoly_ne_zero hs)⟩

end CslibFrontierTests.CircuitHardnessToHittingSet
