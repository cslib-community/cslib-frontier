/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Algebraic.LovaszSchrijver

/-!
# Tests for Lovász–Schrijver (`LS`, `LS_+`) and Dynamic Positivstellensatz

Exercises concrete witnesses and separations across `boxLift`, `LS`, `LS_+`, `DynamicPsatz`, and
`SOS.Psatz`: half-cube corner exact rank `n` and `boxLift ⊊ LS`, `Resolution ≤_p LS`, degree-`2`
`DynamicPsatz` strict separation from degree-`2` static `SOS.Psatz`, `PHP^4_3` linear rank
separation `LS ⊊ LS_+` (`≥ 2` vs `1`), `Resolution ⊊ LS_+`, and the Tseitin `Ω(n)` formal-degree
lower bound.
-/

namespace CslibFrontierTests.LovaszSchrijver

open Cslib.Logic.PL MvPolynomial Finset

/-! ## Concrete `boxLift ⊊ LS ⊊ LS_+` and half-cube corner rank `= n` witnesses -/

example :
    LS.InRound .ls (halfCubeCornerSysPolys (R := ℝ) 2) 2 (-1) ∧
      ¬ LS.InRound .lsPlus (halfCubeCornerSysPolys (R := ℝ) 2) 1 (-1) ∧
      ¬ LS.InRound .lsPlus (halfCubeCornerSysPolys (R := ℝ) 2) 0 (-1) :=
  ⟨(halfCubeCornerSysPolys_rank_exact_n (R := ℝ) (k := .ls) rfl 2).1,
    (halfCubeCornerSysPolys_rank_exact_n (R := ℝ) (k := .lsPlus) rfl 2).2 1 (by omega),
    (halfCubeCornerSysPolys_rank_exact_n (R := ℝ) (k := .lsPlus) rfl 2).2 0 (by omega)⟩

example :
    LS.InRound .ls (halfCubeCornerSysPolys (R := ℤ) 1) 1 (-1) ∧
      ¬ ∃ s, LS.RefutableInSize .boxLift (halfCubeCornerSysPolys (R := ℚ) 1) s :=
  ⟨halfCubeCornerSysPolys_inRound (R := ℤ) (k := .ls) rfl 1,
    halfCubeCornerSysPolys_not_refutable_boxLift (R := ℚ) (by omega)⟩

/-! ## Resolution simulation and completeness over `ℤ` and `ℝ` -/

example :
    let φ : CNF (Fin 1) := [[(0, true)], [(0, false)]]
    ∃ s, LS.RefutableInSize .ls (SOS.Psatz.cnfIneqs φ : Set (MvPolynomial (Fin 1) ℤ)) s := by
  intro φ
  refine (LS.exists_refutableInSize_iff_not_satisfiable (R := ℤ) (k := .ls) rfl φ).2 ?_
  rintro ⟨σ, hσ⟩
  rw [CNF.eval_eq_true_iff] at hσ
  have h1 := hσ [(0, true)] (by simp [φ])
  have h2 := hσ [(0, false)] (by simp [φ])
  simp only [Clause.eval_eq_true_iff, List.mem_singleton, exists_eq_left] at h1 h2
  cases hσ0 : σ 0 <;> simp_all

example :
    let φ : CNF (Fin 1) := [[(0, true)], [(0, false)]]
    DynamicPsatz.RefutableInDegree
      (SOS.Psatz.cnfIneqs φ : Set (MvPolynomial (Fin 1) ℝ))
      (SOS.Psatz.booleanAxioms (Fin 1) ℝ) 2 := by
  intro φ
  refine (DynamicPsatz.refutableInDegree_two_iff_not_satisfiable (R := ℝ) φ).2 ?_
  rintro ⟨σ, hσ⟩
  rw [CNF.eval_eq_true_iff] at hσ
  have h1 := hσ [(0, true)] (by simp [φ])
  have h2 := hσ [(0, false)] (by simp [φ])
  simp only [Clause.eval_eq_true_iff, List.mem_singleton, exists_eq_left] at h1 h2
  cases hσ0 : σ 0 <;> simp_all

/-! ## Dynamic vs. Static Positivstellensatz separation and `Ω(n)` Tseitin bound -/

example :
    ∃ I : Set (MvPolynomial (Fin 2) ℤ),
      DynamicPsatz.RefutableInDegree I ∅ 2 ∧ ¬ SOS.Psatz.RefutableInDegree I ∅ 2 :=
  DynamicPsatz.exists_dynamicPsatz_two_and_not_static_two (R := ℤ)

example :
    ∃ I : Set (MvPolynomial (Fin 2) ℝ),
      DynamicPsatz.RefutableInDegree I ∅ 2 ∧ ¬ SOS.Psatz.RefutableInDegree I ∅ 2 :=
  DynamicPsatz.exists_dynamicPsatz_two_and_not_static_two (R := ℝ)

example :
    ∀ (I E : Set (MvPolynomial (Fin 2) ℝ)) (d : ℕ),
      DynamicPsatz.FormalRefutable I E d ↔ SOS.Psatz.RefutableInDegree I E d :=
  DynamicPsatz.formalRefutable_iff_static

example :
    ∃ m ≤ 120 * 2, ∃ P : ParitySystem (Fin m),
      P.length = 2 ∧ (∀ e ∈ P, #e.vars ≤ 120) ∧ (∀ a, ¬ P.Holds a) ∧
      ∀ d : ℕ, DynamicPsatz.FormalRefutable
        (∅ : Set (MvPolynomial (Fin m) ℝ)) {g | g ∈ P.toPolys ℝ} d → 2 ≤ 18000 * d := by
  obtain ⟨m, hm, P, hlen, hvars, hunsat, hb⟩ :=
    DynamicPsatz.exists_forall_dynamicPsatz_formalRefutable_le 2 (by omega)
  exact ⟨m, hm, P, hlen, hvars, hunsat, hb ℝ⟩

/-! ## `PHP^4_3` (`LS_+` round `1` vs `LS` rank `≥ 2`) and `Resolution ⊊ LS_+` -/

example :
    LS.InRound .lsPlus (SOS.Psatz.cnfIneqs (CNF.pigeonhole 4 3) :
        Set (MvPolynomial (Fin 4 × Fin 3) ℝ)) 1 (-1) ∧
      LS.RefutableInSize .lsPlus (SOS.Psatz.cnfIneqs (CNF.pigeonhole 4 3) :
        Set (MvPolynomial (Fin 4 × Fin 3) ℝ)) (6 * (3 + 1) * (4 + 1) ^ 2) ∧
      ¬ LS.InRound .ls (SOS.Psatz.cnfIneqs (CNF.pigeonhole 4 3) :
        Set (MvPolynomial (Fin 4 × Fin 3) ℝ)) 1 (-1) :=
  ⟨pigeonhole_inRound_lsPlus_one (R := ℝ) (by omega),
    pigeonhole_lsPlus_refutableInSize (R := ℝ) (by omega),
    pigeonhole_ls_rank_ge (n := 3) (by omega) (R := ℝ) (by omega)⟩

example :
    ¬ ∃ f : ℕ → ℕ, Cslib.PolynomiallyBounded f ∧
      ∀ n s, LS.RefutableInSize .lsPlus
        (SOS.Psatz.cnfIneqs (CNF.pigeonhole (n + 1) n) :
          Set (MvPolynomial (Fin (n + 1) × Fin n) ℝ)) s →
        (CNF.pigeonhole (n + 1) n).RefutableInSize (f s) :=
  not_exists_polynomiallyBounded_resolution_of_lsPlus

end CslibFrontierTests.LovaszSchrijver
