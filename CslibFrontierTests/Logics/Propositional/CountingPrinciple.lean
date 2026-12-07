/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.CountingPrinciple

/-!
# Tests for the odd-set `MOD₂` counting principle (`Count₂`)

Concrete sanity checks for `Cslib.Logic.PL.countEdgeOfNe`, `Cslib.Logic.PL.CNF.countTwo`,
satisfiability/unsatisfiability on small vertex sets (`m = 0, 1, 2, 3, 4`), clause bounds, and
semantic evaluation.
-/

namespace CslibFrontierTests.Logics.Propositional.CountingPrinciple

open Cslib.Logic.PL Cslib.Logic.PL.CNF

example :
    countEdgeOfNe (0 : Fin 3) 2 (by decide) = countEdgeOfNe (2 : Fin 3) 0 (by decide) ∧
    (countEdgeOfNe (1 : Fin 3) 0 (by decide)).fst = 0 ∧
    (countEdgeOfNe (1 : Fin 3) 0 (by decide)).snd = 1 :=
  ⟨countEdgeOfNe_comm (by decide), rfl, rfl⟩

example : ¬ (countTwo 1).Satisfiable ∧ ¬ (countTwo 3).Satisfiable :=
  ⟨not_satisfiable_countTwo 0, not_satisfiable_countTwo 1⟩

example : (countTwo 0).Satisfiable ∧ (countTwo 2).Satisfiable ∧ (countTwo 4).Satisfiable :=
  ⟨(satisfiable_countTwo_iff 0).mpr ⟨0, rfl⟩,
    satisfiable_countTwo_two_mul 1,
    satisfiable_countTwo_two_mul 2⟩

example :
    (countTwo 2).eval (fun _ => true) = true ∧
    (countTwo 4).eval (fun e => decide (e.fst.val % 2 = 0 ∧ e.snd.val = e.fst.val + 1)) = true := by
  refine ⟨?_, by decide⟩
  rw [eval_countTwo_eq_true_iff]
  refine ⟨fun u => ⟨⟨1 - u.val, by omega⟩, Fin.ne_of_val_ne (by dsimp; omega), rfl⟩,
    fun u v w huv huw _ _ => Fin.ext (by
      have := Fin.val_ne_of_ne huv
      have := Fin.val_ne_of_ne huw
      omega)⟩

example :
    (countTwo 3).length ≤ 3 + 3 ^ 3 ∧
    ∀ c ∈ countTwo 3, c.length ≤ max 3 2 :=
  ⟨length_countTwo_le 3, fun _ hc => length_le_of_mem_countTwo hc⟩

end CslibFrontierTests.Logics.Propositional.CountingPrinciple
