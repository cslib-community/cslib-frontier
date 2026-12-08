/-
Copyright (c) 2026 Nissan Hajaj, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj, Samuel Schlesinger
-/

module
-- upstream: local-only (regression tests)

import CslibFrontier.Computability.Communication.UniversalRelation
import Mathlib.Data.Fin.VecNotation

/-!
# Tests: Universal Relation and Monotone Universal Relation

Concrete boundary, tightness, and positive/negative relation witnesses for `UniversalRel`,
`MonotoneUniversalRel`, `universalRelUpperProtocol`, and the Karchmer–Wigderson formula-depth
bridges.
-/

namespace CslibFrontierTests.Computability.Communication.UniversalRelation

open Cslib Cslib.Communication

/-! ### Positive and negative relation witnesses -/

example :
    let x : BitString 2 := ![true, false]
    let y : BitString 2 := ![false, false]
    UniversalRel (Fin 2) x y 0 ∧ ¬ UniversalRel (Fin 2) x y 1 ∧
      MonotoneUniversalRel (Fin 2) x y 0 ∧ ¬ MonotoneUniversalRel (Fin 2) x y 1 := by
  intro x y
  have hne : x ≠ y := fun h => Bool.noConfusion (congrFun h 0)
  refine ⟨universalRel_iff.mpr fun _ => differsAt_iff.mpr (by decide),
    fun h => absurd (differsAt_iff.mp (universalRel_iff.mp h hne)) (by decide),
    monotoneUniversalRel_iff.mpr fun _ => ⟨rfl, rfl⟩,
    fun h => Bool.false_ne_true (monotoneUniversalRel_iff.mp h ⟨0, rfl, rfl⟩).1⟩

/-- Equal inputs vacuously satisfy `UniversalRel` and `MonotoneUniversalRel`; pointwise ordered
distinct inputs vacuously satisfy `MonotoneUniversalRel`. -/
example :
    let x : BitString 2 := ![false, false]
    let y : BitString 2 := ![true, false]
    UniversalRel (Fin 2) x x 0 ∧ MonotoneUniversalRel (Fin 2) x y 1 := by
  intro x y
  refine ⟨universalRel_iff.mpr fun h => absurd rfl h,
    monotoneUniversalRel_iff.mpr fun ⟨j, hj⟩ => ?_⟩
  match j with
  | ⟨0, _⟩ => exact absurd hj.1 Bool.false_ne_true
  | ⟨1, _⟩ => exact absurd hj.1 Bool.false_ne_true

/-! ### Exact boundaries (`n = 0, 1, 2`) and `n = 4` sandwich -/

example : Protocol.ecomplexity (UniversalRel (Fin 0)) Set.univ Set.univ = ⊤ :=
  ecomplexity_universalRel_zero

example : Protocol.ecomplexity (UniversalRel (Fin 1)) Set.univ Set.univ = 0 :=
  ecomplexity_universalRel_one

/-- For `n = 2`, the lower bound `2` and upper bound `(2 - 1) + Nat.clog 2 2 = 2` match exactly. -/
example : Protocol.ecomplexity (UniversalRel (Fin 2)) Set.univ Set.univ = 2 := by
  refine le_antisymm ?_ (le_ecomplexity_universalRel (by decide))
  have hle : 2 - 1 + Nat.clog 2 2 ≤ 2 := by decide
  exact (ecomplexity_universalRel_le (n := 2) (by decide)).trans (by exact_mod_cast hle)

example :
    ((4 : ℕ) : ℕ∞) ≤ Protocol.ecomplexity (UniversalRel (Fin 4)) Set.univ Set.univ ∧
      Protocol.ecomplexity (UniversalRel (Fin 4)) Set.univ Set.univ ≤ ((5 : ℕ) : ℕ∞) := by
  refine ⟨le_ecomplexity_universalRel (by decide), ?_⟩
  have hle : 4 - 1 + Nat.clog 2 4 ≤ 5 := by decide
  exact (ecomplexity_universalRel_le (n := 4) (by decide)).trans (by exact_mod_cast hle)

example :
    ((3 : ℕ) : ℕ∞) ≤ Protocol.ecomplexity (MonotoneUniversalRel (Fin 4)) Set.univ Set.univ := by
  have h := clog_choose_le_ecomplexity_monotoneUniversalRel 4
  have hchoose : 3 ≤ Nat.clog 2 (Nat.choose 4 2) := by decide
  exact (by exact_mod_cast hchoose : ((3 : ℕ) : ℕ∞) ≤ _).trans h

example :
    (universalRelUpperProtocol 3 (by decide)).depth ≤ 4 ∧
      (universalRelUpperProtocol 3 (by decide)).Solves (UniversalRel (Fin 3)) Set.univ Set.univ :=
  ⟨(depth_universalRelUpperProtocol_le (n := 3) (by decide)).trans (by decide),
    solves_universalRelUpperProtocol (by decide)⟩

/-! ### Formula-depth bridges (including `n = 0` without `NeZero`) -/

example :
    (Cslib.Circuits.Boolean.formulaDepth (fun _ : BitString 0 => false) : ℕ∞) ≤
      Protocol.ecomplexity (UniversalRel (Fin 0)) Set.univ Set.univ :=
  formulaDepth_le_ecomplexity_universalRel _

example :
    Cslib.Circuits.Monotone.eformulaDepth (fun x : BitString 2 => x 0 && x 1) ≤
      Protocol.ecomplexity (MonotoneUniversalRel (Fin 2)) Set.univ Set.univ :=
  eformulaDepth_le_ecomplexity_monotoneUniversalRel fun x y h => by
    have h0 := h 0
    have h1 := h 1
    cases hx0 : x 0 <;> cases hy0 : y 0 <;> cases hx1 : x 1 <;> cases hy1 : y 1 <;> simp_all

end CslibFrontierTests.Computability.Communication.UniversalRelation
