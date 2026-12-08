/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Logics.Propositional.Resolution.ResLin

/-!
# Tests for `Res(lin_R)`, `Res(⊕)` Tseitin upper bounds, and Part–Tzameret Subset-Sum lower bounds

Exercises `CslibFrontier.Logics.Propositional.Resolution.ResLin` as a strict `module` client on
concrete `Res(lin_ℚ)` refutations and soundness, `Res(⊕)` Tseitin refutations (on a 2-vertex
odd-charge multigraph and on `grid3TseitinCNF 0`), and `BVP_0(n)` bit-size lower/upper bounds.
-/

public section

open Cslib Cslib.Logic.PL

namespace CslibFrontierTests.Logics.Propositional.Resolution.ResLin

/-- A concrete `Res(lin_ℚ)` refutation of `[x₀] ∧ [¬x₀]` via `toResLin_of_resolution`. -/
theorem witness_resLin_refutation :
    ResLin.RefutableInSize (R := ℚ)
      (ResLin.cnfToLinClauses
        ([[((0 : Fin 1), true)], [((0 : Fin 1), false)]] : CNF (Fin 1))) 6 := by
  let φ : CNF (Fin 1) := [[((0 : Fin 1), true)], [((0 : Fin 1), false)]]
  have h1 : CNF.IsProof φ [[((0 : Fin 1), true)]] :=
    CNF.IsProof.nil.mem (by simp [φ])
  have h2 : CNF.IsProof φ [[((0 : Fin 1), false)], [((0 : Fin 1), true)]] :=
    h1.mem (by simp [φ])
  have h3 : CNF.IsProof φ ([] :: [[((0 : Fin 1), false)], [((0 : Fin 1), true)]]) := by
    have hr := h2.resolvent (c₁ := [(0, true)]) (c₂ := [(0, false)]) (v := (0 : Fin 1))
      (by simp) (by simp) (by simp) (by simp)
    simpa [Clause.resolvent] using hr
  exact ResLin.toResLin_of_resolution (s := 3) ⟨_, h3, by simp, by decide⟩

/-- Soundness rules out a `Res(lin_ℚ)` refutation of the satisfiable formula `[x₀]`. -/
theorem witness_sound_satisfiable :
    ¬ ResLin.RefutableInSize (R := ℚ)
      (ResLin.cnfToLinClauses ([[((0 : Fin 1), true)]] : CNF (Fin 1))) 10 := by
  intro href
  exact href.not_satisfiable ⟨fun _ => true, by decide⟩

/-- Concrete `Res(⊕)` Cook–Reckhow bit-size refutation of a 2-vertex, 1-edge odd-charge Tseitin
multigraph. -/
theorem witness_resXor_two_vertex_tseitin :
    let ends : Fin 1 → Sym2 (Fin 2) := fun _ => s((0 : Fin 2), (1 : Fin 2))
    let χ : Fin 2 → Bool := fun v => decide (v = 0)
    ResLin.ResXorRefutableInBitSize (CNF.tseitinFormula ends χ) 306 := by
  intro ends χ
  have hdeg : ∀ v : Fin 2, (Multigraph.incidence ends v).card ≤ 1 := fun v =>
    (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
  have hodd : parityOn (Finset.univ : Finset (Fin 2)) χ = true := by decide
  simpa using ResLin.refutableInBitSize_resXor_tseitin ends χ (Δ := 1) hdeg hodd

/-- Concrete `Res(⊕)` Cook–Reckhow bit-size refutation of `grid3TseitinCNF 0` in at most
`2006` bits. -/
theorem witness_resXor_grid3Tseitin_zero :
    ResLin.ResXorRefutableInBitSize (Tseitin.grid3TseitinCNF 0) 2006 := by
  simpa using ResLin.refutableInBitSize_resXor_grid3Tseitin 0

/-- Concrete `BVP_0(4)` Part–Tzameret bit-size lower bound (`8 ≤ 24 * (proofBitSize ls) ^ 2`),
paired with the `84`-bit Cutting Planes refutation of `bvpIneqs 2` and `ratBitLen 0 = 2`. -/
theorem witness_bvp_bounds :
    ResLin.ratBitLen (0 : ℚ) = 2 ∧
      CuttingPlanes.RefutableInBitSize (ResLin.bvpIneqs 2) 84 ∧
      ∀ ls : List (ResLin.LinClause (Fin 4) ℚ),
        ResLin.IsProof (ResLin.bvpClauses 4) ls → (∅ : ResLin.LinClause (Fin 4) ℚ) ∈ ls →
        8 ≤ 24 * (ResLin.proofBitSize ls) ^ 2 := by
  refine ⟨by simp [ResLin.ratBitLen], by simpa using ResLin.refutableInBitSize_bvp 2,
    fun ls hls hbot => ?_⟩
  simpa using ResLin.two_pow_le_bitSize_sq_bvp (n := 4) (by decide) hls hbot

end CslibFrontierTests.Logics.Propositional.Resolution.ResLin
