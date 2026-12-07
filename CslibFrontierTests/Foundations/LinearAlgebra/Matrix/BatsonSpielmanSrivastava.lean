/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.LinearAlgebra.Matrix.BatsonSpielmanSrivastava
import Mathlib.Tactic.NormNum

set_option linter.privateModule false

/-!
# Tests for `CslibFrontier.Foundations.LinearAlgebra.Matrix.BatsonSpielmanSrivastava`

Concrete witnesses for Twice-Ramanujan isotropic sparsification (`d = 1, T = 2` and `d = 2, T = 3`
over a 4-vector isotropic frame), `(1 ± ε)` isotropic and PSD rank-1 sum sparsification (including
rank-0 and empty-index edge cases), strict-edge-reduction `K_6` (`15` edges → `≤ 10` edges at
`d = 2`), weighted and unweighted `K_4` `(1 ± 1/2)` Laplacian sparsification on Mathlib's
`SimpleGraph.lapMatrix ℝ`, and the edgeless `⊥` graph edge case.
-/

open Matrix Finset

namespace CslibFrontierTests.Foundations.LinearAlgebra.Matrix.BatsonSpielmanSrivastava

/-- Concrete witness: `d = 1, T = 2` isotropic frame of two vectors `![1 / √2]` and `![1 / √2]`
admits a Twice-Ramanujan sparsifier of support `≤ 2` with condition number
`((√2 + 1) / (√2 - 1))²`. -/
example :
    let v : Fin 2 → (Fin 1 → ℝ) := fun _ _ => 1 / Real.sqrt 2
    ∃ s : Fin 2 → ℝ,
      (∀ i, 0 ≤ s i) ∧
      #{i : Fin 2 | s i ≠ 0} ≤ 2 ∧
      (∑ i : Fin 2, s i • vecMulVec (v i) (v i) - 1).PosSemidef ∧
      ((((Real.sqrt ((2 : ℝ) / Fintype.card (Fin 1)) + 1) /
          (Real.sqrt ((2 : ℝ) / Fintype.card (Fin 1)) - 1)) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
        ∑ i : Fin 2, s i • vecMulVec (v i) (v i)).PosSemidef := by
  intro v
  have hv : ∑ i : Fin 2, vecMulVec (v i) (v i) = 1 := by
    ext a b
    fin_cases a
    fin_cases b
    simp only [Matrix.sum_apply, Fin.sum_univ_two, vecMulVec_apply, v, Matrix.one_apply_eq]
    have h2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    linarith
  exact batsonSpielmanSrivastava_isotropic v hv (by decide) (by decide)

/-- Concrete witness: `d = 2, T = 3` isotropic frame of `4` vectors in `ℝ²` (`±e₀/√2, ±e₁/√2`)
sparsifies to at most `3` vectors with the exact Twice-Ramanujan bound, and also admits a
`(1 ± 1/2)` isotropic sparsifier. -/
example :
    let v : Fin 4 → (Fin 2 → ℝ) := ![
      ![1 / Real.sqrt 2, 0],
      ![-1 / Real.sqrt 2, 0],
      ![0, 1 / Real.sqrt 2],
      ![0, -1 / Real.sqrt 2]
    ]
    (∃ s : Fin 4 → ℝ,
      (∀ i, 0 ≤ s i) ∧
      #{i : Fin 4 | s i ≠ 0} ≤ 3 ∧
      (∑ i : Fin 4, s i • vecMulVec (v i) (v i) - 1).PosSemidef ∧
      ((((Real.sqrt ((3 : ℝ) / Fintype.card (Fin 2)) + 1) /
          (Real.sqrt ((3 : ℝ) / Fintype.card (Fin 2)) - 1)) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        ∑ i : Fin 4, s i • vecMulVec (v i) (v i)).PosSemidef) ∧
    (∃ s : Fin 4 → ℝ,
      (∀ i, 0 ≤ s i) ∧
      #{i : Fin 4 | s i ≠ 0} ≤ ⌈4 * (Fintype.card (Fin 2) : ℝ) / (1 / 2 : ℝ) ^ 2⌉₊ ∧
      (∑ i : Fin 4, s i • vecMulVec (v i) (v i) - (1 - 1 / 2 : ℝ) • 1).PosSemidef ∧
      ((1 + 1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        ∑ i : Fin 4, s i • vecMulVec (v i) (v i)).PosSemidef) := by
  intro v
  have hv : ∑ i : Fin 4, vecMulVec (v i) (v i) = 1 := by
    have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.sum_apply, Fin.sum_univ_four, vecMulVec_apply, v,
        div_eq_mul_inv] <;> linarith
  exact ⟨batsonSpielmanSrivastava_isotropic v hv (by decide) (by decide),
    batsonSpielmanSrivastava_isotropic_eps v hv (by norm_num) (by norm_num)⟩

/-- Concrete PSD rank-1 sum witnesses (both Twice-Ramanujan and `(1 ± ε)`), including a rank-0
zero family. -/
example (b : Fin 3 → (Fin 2 → ℝ)) :
    let L : Matrix (Fin 2) (Fin 2) ℝ := ∑ i : Fin 3, vecMulVec (b i) (b i)
    (∃ s : Fin 3 → ℝ,
      (∀ i, 0 ≤ s i) ∧
      #{i : Fin 3 | s i ≠ 0} ≤ ⌈(2 : ℝ) * (L.rank : ℝ)⌉₊ ∧
      (∑ i : Fin 3, s i • vecMulVec (b i) (b i) - L).PosSemidef ∧
      ((((Real.sqrt 2 + 1) / (Real.sqrt 2 - 1)) ^ 2) • L -
        ∑ i : Fin 3, s i • vecMulVec (b i) (b i)).PosSemidef) ∧
    (∃ s : Fin 3 → ℝ,
      (∀ i, 0 ≤ s i) ∧
      #{i : Fin 3 | s i ≠ 0} ≤ ⌈4 * (L.rank : ℝ) / (1 / 2 : ℝ) ^ 2⌉₊ ∧
      (∑ i : Fin 3, s i • vecMulVec (b i) (b i) - (1 - 1 / 2 : ℝ) • L).PosSemidef ∧
      ((1 + 1 / 2 : ℝ) • L - ∑ i : Fin 3, s i • vecMulVec (b i) (b i)).PosSemidef) :=
  ⟨batsonSpielmanSrivastava_posSemidef_sum_twiceRamanujan b (d := 2) (by norm_num),
    batsonSpielmanSrivastava_posSemidef_sum b (ε := 1 / 2) (by norm_num) (by norm_num)⟩

/-- Concrete strict-edge-reduction witness: `K_6` (`⊤ : SimpleGraph (Fin 6)`, `15` edges) admits a
Twice-Ramanujan sparsifier at `d = 2` with at most `⌈2 * 5⌉₊ = 10 < 15` edges and exact upper
factor `((√2 + 1) / (√2 - 1))²`. -/
example :
    let G : SimpleGraph (Fin 6) := ⊤
    G.edgeFinset.card = 15 ∧
    ∃ w : Sym2 (Fin 6) → ℝ,
      (∀ e, 0 ≤ w e) ∧
      (∀ e, e ∉ G.edgeFinset → w e = 0) ∧
      #{e ∈ G.edgeFinset | w e ≠ 0} ≤ 10 ∧
      (∑ e ∈ G.edgeFinset, w e • edgeLaplacian e - G.lapMatrix ℝ).PosSemidef ∧
      ((((Real.sqrt 2 + 1) / (Real.sqrt 2 - 1)) ^ 2) • G.lapMatrix ℝ -
        ∑ e ∈ G.edgeFinset, w e • edgeLaplacian e).PosSemidef := by
  intro G
  have hcardG : G.edgeFinset.card = 15 := by decide
  obtain ⟨w, hw0, hwout, hcard, hlo, hhi⟩ :=
    batsonSpielmanSrivastava_lapMatrix_twiceRamanujan G (d := 2) (by norm_num)
  have hceil : ⌈(2 : ℝ) * ((Fintype.card (Fin 6) - 1 : ℕ) : ℝ)⌉₊ = 10 := by
    have : (2 : ℝ) * ((Fintype.card (Fin 6) - 1 : ℕ) : ℝ) = (10 : ℕ) := by norm_num
    rw [this, Nat.ceil_natCast]
  exact ⟨hcardG, w, hw0, hwout, hceil ▸ hcard, hlo, hhi⟩

/-- Concrete weighted-graph witnesses (`K_4` with edge weight `2`) for both
`batsonSpielmanSrivastava_weightedLaplacian_twiceRamanujan` and
`batsonSpielmanSrivastava_weightedLaplacian`. -/
example :
    let G : SimpleGraph (Fin 4) := ⊤
    let L : Matrix (Fin 4) (Fin 4) ℝ := ∑ e ∈ G.edgeFinset, (2 : ℝ) • edgeLaplacian e
    (∃ w : Sym2 (Fin 4) → ℝ,
      (∀ e, 0 ≤ w e) ∧
      (∀ e, e ∉ G.edgeFinset → w e = 0) ∧
      #{e ∈ G.edgeFinset | w e ≠ 0} ≤ 6 ∧
      (∑ e ∈ G.edgeFinset, w e • edgeLaplacian e - L).PosSemidef ∧
      ((((Real.sqrt 2 + 1) / (Real.sqrt 2 - 1)) ^ 2) • L -
        ∑ e ∈ G.edgeFinset, w e • edgeLaplacian e).PosSemidef) ∧
    (∃ w : Sym2 (Fin 4) → ℝ,
      (∀ e, 0 ≤ w e) ∧
      (∀ e, e ∉ G.edgeFinset → w e = 0) ∧
      #{e ∈ G.edgeFinset | w e ≠ 0} ≤ 48 ∧
      (∑ e ∈ G.edgeFinset, w e • edgeLaplacian e - (1 - 1 / 2 : ℝ) • L).PosSemidef ∧
      ((1 + 1 / 2 : ℝ) • L - ∑ e ∈ G.edgeFinset, w e • edgeLaplacian e).PosSemidef) := by
  intro G L
  obtain ⟨w₁, hw₁0, hw₁out, hc₁, hlo₁, hhi₁⟩ :=
    batsonSpielmanSrivastava_weightedLaplacian_twiceRamanujan G (fun _ => 2)
      (fun _ _ => by norm_num) (d := 2) (by norm_num)
  obtain ⟨w₂, hw₂0, hw₂out, hc₂, hlo₂, hhi₂⟩ :=
    batsonSpielmanSrivastava_weightedLaplacian G (fun _ => 2)
      (fun _ _ => by norm_num) (ε := 1 / 2) (by norm_num) (by norm_num)
  have hceil₁ : ⌈(2 : ℝ) * ((Fintype.card (Fin 4) - 1 : ℕ) : ℝ)⌉₊ = 6 := by
    have : (2 : ℝ) * ((Fintype.card (Fin 4) - 1 : ℕ) : ℝ) = (6 : ℕ) := by norm_num
    rw [this, Nat.ceil_natCast]
  have hceil₂ : ⌈4 * ((Fintype.card (Fin 4) - 1 : ℕ) : ℝ) / (1 / 2 : ℝ) ^ 2⌉₊ = 48 := by
    have : 4 * ((Fintype.card (Fin 4) - 1 : ℕ) : ℝ) / (1 / 2 : ℝ) ^ 2 = (48 : ℕ) := by
      norm_num
    rw [this, Nat.ceil_natCast]
  exact ⟨⟨w₁, hw₁0, hw₁out, hceil₁ ▸ hc₁, hlo₁, hhi₁⟩,
    ⟨w₂, hw₂0, hw₂out, hceil₂ ▸ hc₂, hlo₂, hhi₂⟩⟩

/-- Concrete witness: `K_4` (`⊤ : SimpleGraph (Fin 4)`) admits a `(1 ± 1/2)` spectral sparsifier
on Mathlib's `SimpleGraph.lapMatrix ℝ` with at most `⌈4 * 3 / (1/2)²⌉₊ = 48` edges. -/
example :
    let G : SimpleGraph (Fin 4) := ⊤
    ∃ w : Sym2 (Fin 4) → ℝ,
      (∀ e, 0 ≤ w e) ∧
      (∀ e, e ∉ G.edgeFinset → w e = 0) ∧
      #{e ∈ G.edgeFinset | w e ≠ 0} ≤ 48 ∧
      (∑ e ∈ G.edgeFinset, w e • edgeLaplacian e - (1 - 1 / 2 : ℝ) • G.lapMatrix ℝ).PosSemidef ∧
      ((1 + 1 / 2 : ℝ) • G.lapMatrix ℝ - ∑ e ∈ G.edgeFinset, w e • edgeLaplacian e).PosSemidef := by
  intro G
  obtain ⟨w, hw0, hwout, hcard, hlo, hhi⟩ :=
    batsonSpielmanSrivastava_lapMatrix G (ε := 1 / 2) (by norm_num) (by norm_num)
  have hceil : ⌈4 * ((Fintype.card (Fin 4) - 1 : ℕ) : ℝ) / (1 / 2 : ℝ) ^ 2⌉₊ = 48 := by
    have : 4 * ((Fintype.card (Fin 4) - 1 : ℕ) : ℝ) / (1 / 2 : ℝ) ^ 2 = (48 : ℕ) := by
      norm_num
    rw [this, Nat.ceil_natCast]
  exact ⟨w, hw0, hwout, hceil ▸ hcard, hlo, hhi⟩

/-- Concrete edgeless (`r = 0`) witness: `⊥ : SimpleGraph (Fin 5)` sparsifies cleanly with `0`
edges. -/
example :
    let G : SimpleGraph (Fin 5) := ⊥
    ∃ w : Sym2 (Fin 5) → ℝ,
      (∀ e, 0 ≤ w e) ∧
      #{e ∈ G.edgeFinset | w e ≠ 0} = 0 ∧
      (∑ e ∈ G.edgeFinset, w e • edgeLaplacian e - (1 - 1 / 2 : ℝ) • G.lapMatrix ℝ).PosSemidef := by
  intro G
  obtain ⟨w, hw0, _, _, hlo, _⟩ :=
    batsonSpielmanSrivastava_lapMatrix G (ε := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨w, hw0, by simp [G], by convert hlo⟩

/-- Concrete witness: `edgeLaplacian_mk` evaluates cleanly without exposing `Sym2.lift`, and
`sum_smul_edgeLaplacian_eq_laplacian_weightedAdjMatrix` bridges directly to `Matrix.laplacian`. -/
example (u v : Fin 3) :
    edgeLaplacian s(u, v) =
      vecMulVec (Pi.single u (1 : ℝ) - Pi.single v 1) (Pi.single u 1 - Pi.single v 1) := by
  simp

example (w : Sym2 (Fin 4) → ℝ) :
    ∑ e ∈ (⊤ : SimpleGraph (Fin 4)).edgeFinset, w e • edgeLaplacian e =
      ((⊤ : SimpleGraph (Fin 4)).weightedAdjMatrix w).laplacian :=
  sum_smul_edgeLaplacian_eq_laplacian_weightedAdjMatrix ⊤ w

end CslibFrontierTests.Foundations.LinearAlgebra.Matrix.BatsonSpielmanSrivastava
