/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

import CslibFrontier.Logics.Propositional.ExtendedFrege.Pigeonhole

namespace CslibFrontierTests.ExtendedFregePigeonhole

open Cslib.Logic.PL

/-- Base instance `n = 0`: `PHP^1_0` has a constant-size Extended Frege refutation. -/
example :
    EF.RefutableInSize
      (((CNF.pigeonhole 1 0).relabel
          (Sum.inl : Fin 1 × Fin 0 → (Fin 1 × Fin 0) ⊕ ℕ)).map
        Clause.toFormula)
      (EF.cookSizeBound 0) :=
  EF.refutableInSize_pigeonhole_succ 0

/-- Concrete instance `n = 1`: `PHP^2_1` is refuted directly at the base pyramid level. -/
example :
    EF.RefutableInSize
      (((CNF.pigeonhole 2 1).relabel
          (Sum.inl : Fin 2 × Fin 1 → (Fin 2 × Fin 1) ⊕ ℕ)).map
        Clause.toFormula)
      (EF.cookSizeBound 1) :=
  EF.refutableInSize_pigeonhole_succ 1

/-- Concrete instance `n = 3`: `PHP^4_3` exercises multiple Cook extension pyramid levels. -/
example :
    EF.RefutableInSize
      (((CNF.pigeonhole 4 3).relabel
          (Sum.inl : Fin 4 × Fin 3 → (Fin 4 × Fin 3) ⊕ ℕ)).map
        Clause.toFormula)
      (EF.cookSizeBound 3) :=
  EF.refutableInSize_pigeonhole_succ 3

/-- Soundness witness: Cook's `EF` refutation certifies unsatisfiability of relabelled `PHP^3_2`. -/
example :
    ¬ ((CNF.pigeonhole 3 2).relabel
        (Sum.inl : Fin 3 × Fin 2 → (Fin 3 × Fin 2) ⊕ ℕ)).Satisfiable :=
  CNF.not_satisfiable_of_ef (EF.refutableInSize_pigeonhole_succ 2)

/-- Polynomially bounded Extended Frege refutation family for `PHP^{n+1}_n`. -/
example :
    ∃ p : ℕ → ℕ, Cslib.PolynomiallyBounded p ∧
      ∀ n, EF.RefutableInSize
        (((CNF.pigeonhole (n + 1) n).relabel
            (Sum.inl : Fin (n + 1) × Fin n → (Fin (n + 1) × Fin n) ⊕ ℕ)).map
          Clause.toFormula)
        (p n) :=
  EF.exists_polynomiallyBounded_refutableInSize_pigeonhole

/-- Concrete quantitative separation witness at `n = 240`: `2 ^ 10 ≤ f (cookSizeBound 240)`. -/
example {f : ℕ → ℕ}
    (hf : ∀ s, EF.RefutableInSize
        (((CNF.pigeonhole 241 240).relabel
            (Sum.inl : Fin 241 × Fin 240 → (Fin 241 × Fin 240) ⊕ ℕ)).map
          Clause.toFormula) s →
      ((CNF.pigeonhole 241 240).relabel
          (Sum.inl : Fin 241 × Fin 240 → (Fin 241 × Fin 240) ⊕ ℕ)).RefutableInSize (f s)) :
    2 ^ 10 ≤ f (EF.cookSizeBound 240) :=
  EF.two_pow_le_of_forall_refutableInSize_pigeonhole hf

/-- Asymptotic separation: resolution does not polynomially simulate Extended Frege. -/
example :
    ¬ ∃ f : ℕ → ℕ, Cslib.PolynomiallyBounded f ∧ ∀ n s,
      EF.RefutableInSize
        (((CNF.pigeonhole (n + 1) n).relabel
            (Sum.inl : Fin (n + 1) × Fin n → (Fin (n + 1) × Fin n) ⊕ ℕ)).map
          Clause.toFormula) s →
      ((CNF.pigeonhole (n + 1) n).relabel
          (Sum.inl : Fin (n + 1) × Fin n → (Fin (n + 1) × Fin n) ⊕ ℕ)).RefutableInSize (f s) :=
  EF.not_exists_polynomiallyBounded_resolution_simulates_pigeonhole

end CslibFrontierTests.ExtendedFregePigeonhole
