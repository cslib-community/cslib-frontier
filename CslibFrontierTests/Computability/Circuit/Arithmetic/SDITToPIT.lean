/-
Copyright (c) 2026 Samuel Schlesinger, Alexey Cherepanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Alexey Cherepanov
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Arithmetic.SDITToPIT
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Client and boundary tests for `SDIT`, `PIT`, and `SDITToPIT`
-/

set_option linter.privateModule false

open Cslib.Circuits Cslib.Circuits.Arithmetic Cslib.Complexity Turing.MultiTapeTM

namespace CslibFrontierTests.ArithmeticSDITToPIT

/-! ### `compileSDITCircuit` on `0 × 0` and `2 × 2` symbolic matrices -/

/-- Asymmetric `2 × 2` symbolic matrix `[[2 X₅, 3 X₂], [0, X₅]]` (with `2 X₅` split into two
additive terms at `(0, 0)`): `det = 2 X₅² ≠ 0`. -/
private def nonsingularMat2 : SymbolicLinearMatrix where
  dim := 2
  terms := [⟨0, 0, 5, 1⟩, ⟨0, 0, 5, 1⟩, ⟨0, 1, 2, 3⟩, ⟨1, 1, 5, 1⟩]

/-- Rank-1 `2 × 2` symbolic matrix `[[X₄, 2 X₄], [3 X₉, 6 X₉]]`: all four cells are nonzero, yet
`det = X₄ (6 X₉) - (2 X₄) (3 X₉) = 0`. -/
private def singularMat2 : SymbolicLinearMatrix where
  dim := 2
  terms := [⟨0, 0, 4, 1⟩, ⟨0, 1, 4, 2⟩, ⟨1, 0, 9, 3⟩, ⟨1, 1, 9, 6⟩]

/-- Boundary check: the `0 × 0` empty matrix has determinant `1 ≠ 0`, so its compiled circuit
evaluates to `1` and lies outside `PIT`. -/
theorem compileSDITCircuit_empty_notMem_PIT :
    (compileSDITCircuit ⟨0, []⟩).2.eval (arithInterpretation ℚ) Fin.elim0 0 = 1 ∧
    compileSDITCircuit ⟨0, []⟩ ∉ PIT := by
  have heval :
      (compileSDITCircuit ⟨0, []⟩).2.eval (arithInterpretation ℚ) Fin.elim0 0 = 1 := by
    let x : Fin (compileSDITCircuit ⟨0, []⟩).1 → ℚ := Fin.elim0
    change (compileSDITCircuit ⟨0, []⟩).2.eval (arithInterpretation ℚ) x 0 = 1
    rw [eval_compileSDITCircuit]
    simp
  refine ⟨heval, fun hmem => ?_⟩
  have h0 := (mem_PIT_iff_forall_eval_zero (compileSDITCircuit ⟨0, []⟩).2).1 hmem Fin.elim0
  rw [heval] at h0
  norm_num at h0

/-- Concrete check: `compileSDITCircuit nonsingularMat2` has `2` deduplicated input variables and
evaluates to `2 * 3² = 18` at `(X₅, X₂) = (3, 7)`, hence lies outside `PIT` (`nonsingularMat2 ∈
SDIT`). -/
theorem compileSDITCircuit_nonsingularMat2_notMem_PIT :
    (compileSDITCircuit nonsingularMat2).1 = 2 ∧
    (compileSDITCircuit nonsingularMat2).2.eval (arithInterpretation ℚ) ![3, 7] 0 = 18 ∧
    compileSDITCircuit nonsingularMat2 ∉ PIT ∧
    nonsingularMat2 ∈ SDIT := by
  have heval :
      (compileSDITCircuit nonsingularMat2).2.eval (arithInterpretation ℚ) ![3, 7] 0 = 18 := by
    let x : Fin (compileSDITCircuit nonsingularMat2).1 → ℚ := ![3, 7]
    change (compileSDITCircuit nonsingularMat2).2.eval (arithInterpretation ℚ) x 0 = 18
    rw [eval_compileSDITCircuit]
    let M : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j : Fin 2 =>
      (nonsingularMat2.terms.map fun t =>
        if t.row = i.val ∧ t.col = j.val then
          if h : nonsingularMat2.vars.idxOf t.var < (compileSDITCircuit nonsingularMat2).1 then
            (t.coeff : ℚ) * x ⟨nonsingularMat2.vars.idxOf t.var, h⟩
          else 0
        else 0).sum
    refine (Matrix.det_fin_two M).trans ?_
    have hterms : nonsingularMat2.terms =
        [⟨0, 0, 5, 1⟩, ⟨0, 0, 5, 1⟩, ⟨0, 1, 2, 3⟩, ⟨1, 1, 5, 1⟩] := rfl
    have hv0 : nonsingularMat2.vars.idxOf 5 = 0 := rfl
    have hv1 : nonsingularMat2.vars.idxOf 2 = 1 := rfl
    have hlen : (compileSDITCircuit nonsingularMat2).1 = 2 := rfl
    have hx0 : ∀ h, x ⟨0, h⟩ = 3 := fun _ => rfl
    have hx1 : ∀ h, x ⟨1, h⟩ = 7 := fun _ => rfl
    simp [M, hterms, hv0, hv1, hlen, hx0, hx1]
    norm_num
  have hnotPIT : compileSDITCircuit nonsingularMat2 ∉ PIT := by
    intro hmem
    have h0 := (mem_PIT_iff_forall_eval_zero (compileSDITCircuit nonsingularMat2).2).1 hmem ![3, 7]
    rw [heval] at h0
    norm_num at h0
  have hSDIT : nonsingularMat2 ∈ SDIT := by
    have hnotSing : nonsingularMat2 ∉ SDITSingular :=
      mt (compileSDITCircuit_mem_PIT_iff nonsingularMat2).2 hnotPIT
    simpa only [← compl_SDIT, Set.mem_compl_iff, not_not] using hnotSing
  exact ⟨rfl, heval, hnotPIT, hSDIT⟩

/-- Concrete check: `compileSDITCircuit singularMat2` lies in `PIT` and evaluates to `0` at every
rational assignment, even though every entry of `singularMat2` is nonzero. -/
theorem compileSDITCircuit_singularMat2_mem_PIT :
    compileSDITCircuit singularMat2 ∈ PIT ∧
    singularMat2 ∈ SDITSingular ∧
    ∀ x : Fin singularMat2.vars.length → ℚ,
      (compileSDITCircuit singularMat2).2.eval (arithInterpretation ℚ) x 0 = 0 := by
  have hsing : singularMat2 ∈ SDITSingular := by
    by_contra hnot
    have hmem : singularMat2 ∈ SDIT := by
      simpa only [← compl_SDIT, Set.mem_compl_iff, not_not] using hnot
    obtain ⟨α, hne⟩ := (mem_SDIT_iff_exists_det_evalMatrix_ne_zero singularMat2).1 hmem
    apply hne
    let M : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j : Fin 2 =>
      (singularMat2.terms.map fun t =>
        if t.row = i.val ∧ t.col = j.val then t.coeff * α t.var else 0).sum
    refine (Matrix.det_fin_two M).trans ?_
    simp [M, singularMat2]
    ring
  have hPIT : compileSDITCircuit singularMat2 ∈ PIT :=
    (compileSDITCircuit_mem_PIT_iff singularMat2).2 hsing
  exact ⟨hPIT, hsing, (mem_PIT_iff_forall_eval_zero _).1 hPIT⟩

/-! ### `SymbolicLinearMatrix.ofGraph` on `K₂` and `E₂` -/

/-- `K₂` on declared vertices `[10, 20, 10]` with duplicate declaration, reversed edge `(20, 10)`,
self-loop `(10, 10)`, and undeclared edge `(10, 99)`. -/
private def messyK2 : Graph where
  vertices := [10, 20, 10]
  edges := [(10, 20), (20, 10), (10, 10), (10, 99)]

/-- Edgeless graph `E₂` on two distinct vertices `[10, 20]`. -/
private def edgeless2 : Graph where
  vertices := [10, 20]
  edges := []

private theorem messyK2_unique_neighbor {a : ℕ} (b : ℕ) (hab : a ≠ b)
    (he : (a, b) ∈ messyK2.edges ∨ (b, a) ∈ messyK2.edges)
    (ha : a ∈ messyK2.vertices) (hb : b ∈ messyK2.vertices)
    (hother : ∀ w ∈ messyK2.vertices, a ≠ w → w = b) :
    ∃! v : {u // u ∈ messyK2.vertices}, (⊤ : messyK2.induced.Subgraph).Adj ⟨a, ha⟩ v := by
  refine ⟨⟨b, hb⟩, ?_, fun ⟨w, hw⟩ hadj => Subtype.ext (hother w hw ?_)⟩
  · dsimp only
    rw [SimpleGraph.Subgraph.top_adj, Graph.induced_adj, Graph.toSimpleGraph_adj]
    exact ⟨hab, he⟩
  · exact Subtype.coe_ne_coe.2 ((⊤ : messyK2.induced.Subgraph).adj_sub hadj).ne

/-- `ofGraph messyK2 ∈ SDIT` while `ofGraph edgeless2 ∉ SDIT`. -/
theorem ofGraph_messyK2_mem_SDIT_and_edgeless2_notMem_SDIT :
    SymbolicLinearMatrix.ofGraph messyK2 ∈ SDIT ∧
    SymbolicLinearMatrix.ofGraph edgeless2 ∉ SDIT := by
  rw [SymbolicLinearMatrix.ofGraph_mem_SDIT_iff, SymbolicLinearMatrix.ofGraph_mem_SDIT_iff]
  refine ⟨⟨⊤, SimpleGraph.Subgraph.isPerfectMatching_iff.2 fun ⟨u, hu⟩ => ?_⟩, ?_⟩
  · have hu12 : u = 10 ∨ u = 20 := by
      simp only [messyK2, List.mem_cons, List.not_mem_nil, or_false] at hu
      omega
    rcases hu12 with rfl | rfl
    · exact messyK2_unique_neighbor 20 (by decide) (by decide) hu (by decide) fun w hw hne => by
        simp only [messyK2, List.mem_cons, List.not_mem_nil, or_false] at hw; omega
    · exact messyK2_unique_neighbor 10 (by decide) (by decide) hu (by decide) fun w hw hne => by
        simp only [messyK2, List.mem_cons, List.not_mem_nil, or_false] at hw; omega
  · rintro ⟨M, hM⟩
    obtain ⟨w, hw, _⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.1 hM ⟨10, by decide⟩
    have hadj := M.adj_sub hw
    rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at hadj
    simp [edgeless2] at hadj

/-! ### Client reduction and complexity-hypothesis checks -/

/-- Client check: `PITInP → SDITInP`, all three polynomial-time Karp reductions, and deduction of
`Graph.perfectMatchingProblem ∈ P encGraph` via Tutte's reduction alongside unconditional
`Graph.perfectMatchingProblem_mem_P`. -/
example (hPIT : PITInP) :
    SDITInP ∧
    PolyTimeReducible encSymbolicLinearMatrix (encRatArithCircuit 1) SDITSingular PIT ∧
    PolyTimeReducible encGraph encSymbolicLinearMatrix Graph.perfectMatchingProblem SDIT ∧
    PolyTimeReducible encGraph (encRatArithCircuit 1) Graph.perfectMatchingProblemᶜ PIT ∧
    Graph.perfectMatchingProblem ∈ P encGraph :=
  ⟨hPIT.sditInP,
   polyTimeReducible_SDITSingular_PIT,
   polyTimeReducible_perfectMatchingProblem_SDIT,
   polyTimeReducible_compl_perfectMatchingProblem_PIT,
   polyTimeReducible_perfectMatchingProblem_SDIT.mem_P hPIT.sditInP⟩

end CslibFrontierTests.ArithmeticSDITToPIT

namespace CslibFrontierTests.ArithmeticSDIT

/-- Asymmetric `2 × 2` symbolic matrix `[[2 X₅, 3 X₂], [0, X₅]]`, with `2 X₅` split across two
additive terms at `(0, 0)` and an out-of-range term at `(5, 0)` ignored by `evalMatrix`. -/
private def nonsingularMat2 : SymbolicLinearMatrix where
  dim := 2
  terms := [⟨0, 0, 5, 1⟩, ⟨0, 0, 5, 1⟩, ⟨0, 1, 2, 3⟩, ⟨1, 1, 5, 1⟩, ⟨5, 0, 7, 99⟩]

/-- Rank-1 `2 × 2` symbolic matrix `[[X₄, 2 X₄], [3 X₉, 6 X₉]]`: all four cells are nonzero, yet
`det = X₄ (6 X₉) - (2 X₄) (3 X₉) = 0`. -/
private def singularMat2 : SymbolicLinearMatrix where
  dim := 2
  terms := [⟨0, 0, 4, 1⟩, ⟨0, 1, 4, 2⟩, ⟨1, 0, 9, 3⟩, ⟨1, 1, 9, 6⟩]

theorem empty_mem_SDIT : (⟨0, []⟩ : SymbolicLinearMatrix) ∈ SDIT := by
  rw [mem_SDIT_iff_exists_det_evalMatrix_ne_zero]
  exact ⟨fun _ => 0, by simp⟩

theorem nonsingularMat2_mem_SDIT :
    nonsingularMat2 ∈ SDIT ∧
    HasDeterminantalRepresentation nonsingularMat2.toMatrix.det 2 := by
  refine ⟨?_, nonsingularMat2.hasDeterminantalRepresentation_det_toMatrix⟩
  rw [mem_SDIT_iff_exists_det_evalMatrix_ne_zero]
  refine ⟨fun k => if k = 5 then 3 else 7, ?_⟩
  let M : Matrix (Fin 2) (Fin 2) ℤ := nonsingularMat2.evalMatrix fun k => if k = 5 then 3 else 7
  change M.det ≠ 0
  have hdet : M.det = 18 := by
    rw [Matrix.det_fin_two]
    decide
  rw [hdet]
  decide

theorem nonsingularMat2_ignores_outOfRange (α : ℕ → ℤ) :
    nonsingularMat2.evalMatrix α =
      ({ dim := 2, terms := [⟨0, 0, 5, 1⟩, ⟨0, 0, 5, 1⟩, ⟨0, 1, 2, 3⟩, ⟨1, 1, 5, 1⟩] } :
        SymbolicLinearMatrix).evalMatrix α := by
  refine Matrix.ext fun i j => ?_
  dsimp only [nonsingularMat2] at i j ⊢
  fin_cases i <;> fin_cases j <;>
    simp [SymbolicLinearMatrix.evalMatrix]

theorem singularMat2_mem_SDITSingular :
    singularMat2 ∈ SDITSingular ∧ singularMat2 ∉ SDIT := by
  have hnot : singularMat2 ∉ SDIT := by
    rw [mem_SDIT_iff_exists_det_evalMatrix_ne_zero]
    rintro ⟨α, hne⟩
    apply hne
    let M : Matrix (Fin 2) (Fin 2) ℤ := singularMat2.evalMatrix α
    change M.det = 0
    rw [Matrix.det_fin_two]
    dsimp only [M, singularMat2, SymbolicLinearMatrix.evalMatrix]
    simp only [Matrix.of_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num
    ring
  exact ⟨by simpa [← compl_SDIT] using hnot, hnot⟩

theorem ofTutte_fin0_mem_SDIT :
    SymbolicLinearMatrix.ofTutte (⊥ : SimpleGraph (Fin 0)) ∈ SDIT := by
  rw [SymbolicLinearMatrix.ofTutte_mem_SDIT_iff]
  exact ⟨⊥, SimpleGraph.Subgraph.isPerfectMatching_iff.2 fun v => v.elim0⟩

theorem ofTutte_K2_mem_SDIT :
    SymbolicLinearMatrix.ofTutte (⊤ : SimpleGraph (Fin 2)) ∈ SDIT := by
  rw [SymbolicLinearMatrix.ofTutte_mem_SDIT_iff]
  refine ⟨⊤, SimpleGraph.Subgraph.isPerfectMatching_iff.2 fun v => ?_⟩
  fin_cases v
  · exact ⟨1, by simp, fun w hw => by fin_cases w <;> simp_all⟩
  · exact ⟨0, by simp, fun w hw => by fin_cases w <;> simp_all⟩

theorem ofTutte_E2_notMem_SDIT :
    SymbolicLinearMatrix.ofTutte (⊥ : SimpleGraph (Fin 2)) ∉ SDIT := by
  rw [SymbolicLinearMatrix.ofTutte_mem_SDIT_iff]
  rintro ⟨M, hM⟩
  obtain ⟨w, hw, _⟩ := (SimpleGraph.Subgraph.isPerfectMatching_iff.1 hM) 0
  exact M.adj_sub hw

theorem ofTutte_K3_notMem_SDIT :
    SymbolicLinearMatrix.ofTutte (⊤ : SimpleGraph (Fin 3)) ∉ SDIT := by
  rw [SymbolicLinearMatrix.ofTutte_mem_SDIT_iff]
  rintro ⟨M, hM⟩
  have heven := hM.even_card
  simp only [Fintype.card_fin] at heven
  exact absurd heven (by decide)

end CslibFrontierTests.ArithmeticSDIT
