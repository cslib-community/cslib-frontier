/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Logics.FirstOrder.FiniteVariable.CFI.LinearWidth

/-!
# Linear-width and torus Cai–Fürer–Immerman lower bounds: concrete checks

* **Concrete small-`n` torus non-vacuity.**
  * Explicit membership in `(torusHaven 5 _).β S` for the diagonal `4`-vertex separator
    `S = {(0, 0), (1, 1), (2, 2), (3, 3)}` on the `5 × 5` torus, verifying `(4, 4)` lies in the
    haven component while avoiding `S`.
  * Concrete `Ω(√N)` separations on `torusGraph 3` (`126` vertices, `0`-WL / `C¹`),
    `torusGraph 5` (`350` vertices, `1`-WL / `C²`), and `torusGraph 7` (`686` vertices,
    `2`-WL / `C³`).
* **Linear-width headline instantiation.** Instantiates `exists_nonisomorphic_linear_width` at
  `n = 1000`.
-/

open FirstOrder Language Structure SimpleGraph Cslib.Logic.FO

namespace CslibFrontierTests.Logics.FirstOrder.FiniteVariable.CFI.LinearWidth

/-! ### Concrete small-`n` torus non-vacuity -/

/-- Explicit non-vacuity of `torusHaven 5`: after removing the four diagonal vertices
`{(0, 0), (1, 1), (2, 2), (3, 3)}`, row `4` and column `4` remain untouched and `(4, 4)` lies in
the haven component. -/
example :
    let S : Finset (ZMod 5 × ZMod 5) := {(0, 0), (1, 1), (2, 2), (3, 3)}
    S.card ≤ 4 ∧ ((4 : ZMod 5), (4 : ZMod 5)) ∈ (torusHaven 5 (by omega)).β S := by
  intro S
  refine ⟨by decide, (mem_torusHaven_β (by omega) S (4, 4)).2
    ⟨(4 : ZMod 5), (4 : ZMod 5), ?_, ?_, Walk.nil, ?_⟩⟩
  · intro c hc
    have : (4 : ZMod 5) = 0 ∨ (4 : ZMod 5) = 1 ∨ (4 : ZMod 5) = 2 ∨ (4 : ZMod 5) = 3 := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hc
      tauto
    revert this
    decide
  · intro r hr
    have : (4 : ZMod 5) = 0 ∨ (4 : ZMod 5) = 1 ∨ (4 : ZMod 5) = 2 ∨ (4 : ZMod 5) = 3 := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hr
      tauto
    revert this
    decide
  · intro x hx
    rw [Walk.support_nil, List.mem_singleton] at hx
    subst hx
    decide

/-- Concrete `3 × 3` torus separation (`126` vertices): non-isomorphic yet `0`-WL and
`C¹`-indistinguishable. -/
example :
    ∃ G G' : SimpleGraph (Fin 126),
      IsEmpty (G ≃g G') ∧
        (∀ r, G.wlHistogram 0 r = G'.wlHistogram 0 r) ∧
        ∀ φ : FiniteVariable.CountingFormula Language.graph 1,
          φ.freeVars = ∅ →
            ∀ a b : Fin 1 → Fin 126,
              ((letI := G.structure; φ.Realize a) ↔ (letI := G'.structure; φ.Realize b)) := by
  obtain ⟨G, G', hnoniso, -, hwl, hC⟩ := exists_nonisomorphic_torus (n := 3) (d := 0) (by omega)
  exact ⟨G, G', hnoniso, hwl, hC⟩

/-- Concrete `5 × 5` torus separation (`350` vertices): non-isomorphic yet `1`-WL and
`C²`-indistinguishable. -/
example :
    ∃ G G' : SimpleGraph (Fin 350),
      IsEmpty (G ≃g G') ∧
        (∀ r, G.wlHistogram 1 r = G'.wlHistogram 1 r) ∧
        ∀ φ : FiniteVariable.CountingFormula Language.graph 2,
          φ.freeVars = ∅ →
            ∀ a b : Fin 2 → Fin 350,
              ((letI := G.structure; φ.Realize a) ↔ (letI := G'.structure; φ.Realize b)) := by
  obtain ⟨G, G', hnoniso, -, hwl, hC⟩ := exists_nonisomorphic_torus (n := 5) (d := 1) (by omega)
  exact ⟨G, G', hnoniso, hwl, hC⟩

/-- Concrete `7 × 7` torus separation (`686` vertices): non-isomorphic yet `2`-WL and
`C³`-indistinguishable. -/
example :
    ∃ G G' : SimpleGraph (Fin 686),
      IsEmpty (G ≃g G') ∧
        (∀ r, G.wlHistogram 2 r = G'.wlHistogram 2 r) ∧
        ∀ φ : FiniteVariable.CountingFormula Language.graph 3,
          φ.freeVars = ∅ →
            ∀ a b : Fin 3 → Fin 686,
              ((letI := G.structure; φ.Realize a) ↔ (letI := G'.structure; φ.Realize b)) := by
  obtain ⟨G, G', hnoniso, -, hwl, hC⟩ := exists_nonisomorphic_torus (n := 7) (d := 2) (by omega)
  exact ⟨G, G', hnoniso, hwl, hC⟩

/-- Instantiating the linear-width theorem at `n = 1000`. -/
example :
    ∃ c : ℝ, 0 < c ∧ ∃ (N : ℕ) (G H : SimpleGraph (Fin N)),
      1000 ≤ N ∧ IsEmpty (G ≃g H) ∧
        (∀ r, G.wlHistogram ⌊c * (N : ℝ)⌋₊ r = H.wlHistogram ⌊c * (N : ℝ)⌋₊ r) := by
  obtain ⟨c, hc, hlin⟩ := exists_nonisomorphic_linear_width
  obtain ⟨N, G, H, hN, hnoniso, -, hwl, -⟩ := hlin 1000
  exact ⟨c, hc, N, G, H, hN, hnoniso, hwl⟩

end CslibFrontierTests.Logics.FirstOrder.FiniteVariable.CFI.LinearWidth
