/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Circuit.Arithmetic.PoweringCircuit
import Mathlib.Data.ZMod.Basic

/-!
# Plain-`import` client tests for `PoweringCircuit`

Ordinary-`import` client checks (no `import all`, zero exported declarations, zero `native_decide`,
zero `sorry`) exercising `Cslib.Circuits.Arithmetic.PoweringCircuit`:
1. Concrete powering circuit computing `5 + (x₀ + 2 x₁)³`, verifying formal `eval`, pointwise
   `evalAt`, node/gate/wire counts, `depth`, `prodDepth`, `altDepth`, `altFanIn`,
   `totalDegreeBound`, `totalDegree_eval_le`, `HasPosExponents`, `IsSimple`, and `IsStrictAlt`.
2. Nontrivial base change `mapRing` along `ℤ →+* ZMod 2`, checking formal reduction to `1 + x₀³`,
   two separating pointwise evaluations, and structural measure preservation.
3. Variable renaming (`renameVars`) and simultaneous partial specialization (`assignVars`),
   checking exact polynomial agreement, pointwise evaluations, and measure preservation.
4. Positive and negative separation witnesses for `IsStandardSumProd` (specifically isolating a
   cubic exponent `3 ≠ 1` violation against unit exponents).
5. Positive and negative separation witnesses for `IsStrictAlt` (including stacked `.sum` gates
   witnessing `altDepth = 1 < 2 = depth`).
6. Concrete non-topologically-ordered DAG compiled via `ofAcyclic`, verifying exact polynomial
   equivalence, measure preservation, and rank-based depth bound.
7. Concrete `SPCircuit` bridge witness via `ofSPCircuit`, verifying exact polynomial equivalence,
   exact `prodDepth`, `wireCount`, `internalGateCount`, `IsStandardSumProd`, `HasPosExponents`,
   and simplicity transfer.
8. Variable-free (`σ = Empty`) constant-only circuit witnesses (`constCircuit` and a 2-node
   powering constant circuit).
9. Standard-axiom `#guard_msgs in #print axioms` guards.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.PoweringCircuit

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

/-! ### 1. Concrete powering circuit `5 + (x₀ + 2 x₁)³` -/

/-- Five-node powering circuit computing `5 + (x₀ + 2 x₁)³` over `ℤ[x₀, x₁]`. -/
private def cubicCirc : PoweringCircuit ℤ (Fin 2) where
  numNodes := 5
  gates k :=
    match k with
    | ⟨0, _⟩ => .var 0
    | ⟨1, _⟩ => .var 1
    | ⟨2, _⟩ => .sum 0 [((0 : Fin 2), 1), ((1 : Fin 2), 2)]
    | ⟨3, _⟩ => .prodPow 1 [((2 : Fin 3), 3)]
    | ⟨4, _⟩ => .sum 5 [((3 : Fin 4), 1)]
  output := ⟨4, by decide⟩

private theorem cubicCirc_eval :
    cubicCirc.eval = C 5 + (X (0 : Fin 2) + C 2 * X 1) ^ 3 := by
  have h0 : cubicCirc.evalNode ⟨0, by decide⟩ = X 0 := cubicCirc.evalNode_var rfl
  have h1 : cubicCirc.evalNode ⟨1, by decide⟩ = X 1 := cubicCirc.evalNode_var rfl
  have h2 : cubicCirc.evalNode ⟨2, by decide⟩ = X 0 + C 2 * X 1 := by
    rw [cubicCirc.evalNode_sum (k := ⟨2, by decide⟩) rfl]
    simp [h0, h1]
  have h3 : cubicCirc.evalNode ⟨3, by decide⟩ = (X 0 + C 2 * X 1) ^ 3 := by
    rw [cubicCirc.evalNode_prodPow (k := ⟨3, by decide⟩) rfl]
    simp [h2]
  rw [cubicCirc.eval_eq]
  change cubicCirc.evalNode ⟨4, by decide⟩ = _
  rw [cubicCirc.evalNode_sum (k := ⟨4, by decide⟩) rfl]
  simp [h3]

private theorem cubicCirc_depth : cubicCirc.depth = 3 := by
  have h0 : cubicCirc.nodeDepth ⟨0, by decide⟩ = 0 := cubicCirc.nodeDepth_var rfl
  have h1 : cubicCirc.nodeDepth ⟨1, by decide⟩ = 0 := cubicCirc.nodeDepth_var rfl
  have h2 : cubicCirc.nodeDepth ⟨2, by decide⟩ = 1 := by
    rw [cubicCirc.nodeDepth_sum (k := ⟨2, by decide⟩) rfl]
    simp [h0, h1]
  have h3 : cubicCirc.nodeDepth ⟨3, by decide⟩ = 2 := by
    rw [cubicCirc.nodeDepth_prodPow (k := ⟨3, by decide⟩) rfl]
    simp [h2]
  rw [cubicCirc.depth_eq]
  change cubicCirc.nodeDepth ⟨4, by decide⟩ = 3
  rw [cubicCirc.nodeDepth_sum (k := ⟨4, by decide⟩) rfl]
  simp [h3]

private theorem cubicCirc_prodDepth : cubicCirc.prodDepth = 1 := by
  have h0 : cubicCirc.nodeProdDepth ⟨0, by decide⟩ = 0 := cubicCirc.nodeProdDepth_var rfl
  have h1 : cubicCirc.nodeProdDepth ⟨1, by decide⟩ = 0 := cubicCirc.nodeProdDepth_var rfl
  have h2 : cubicCirc.nodeProdDepth ⟨2, by decide⟩ = 0 := by
    rw [cubicCirc.nodeProdDepth_sum (k := ⟨2, by decide⟩) rfl]
    simp [h0, h1]
  have h3 : cubicCirc.nodeProdDepth ⟨3, by decide⟩ = 1 := by
    rw [cubicCirc.nodeProdDepth_prodPow (k := ⟨3, by decide⟩) rfl]
    simp [h2]
  rw [cubicCirc.prodDepth_eq]
  change cubicCirc.nodeProdDepth ⟨4, by decide⟩ = 1
  rw [cubicCirc.nodeProdDepth_sum (k := ⟨4, by decide⟩) rfl]
  simp [h3]

private theorem cubicCirc_altDepth : cubicCirc.altDepth = 3 := by
  have h0 : cubicCirc.nodeAltDepth ⟨0, by decide⟩ = 0 := cubicCirc.nodeAltDepth_var rfl
  have h1 : cubicCirc.nodeAltDepth ⟨1, by decide⟩ = 0 := cubicCirc.nodeAltDepth_var rfl
  have hg0 : (cubicCirc.gates ⟨0, by decide⟩).isSum = false := by simp [cubicCirc]
  have hg1 : (cubicCirc.gates ⟨1, by decide⟩).isSum = false := by simp [cubicCirc]
  have hg2 : (cubicCirc.gates ⟨2, by decide⟩).isProdPow = false := by simp [cubicCirc]
  have hg3 : (cubicCirc.gates ⟨3, by decide⟩).isSum = false := by simp [cubicCirc]
  have h2 : cubicCirc.nodeAltDepth ⟨2, by decide⟩ = 1 := by
    rw [cubicCirc.nodeAltDepth_sum (k := ⟨2, by decide⟩) rfl]
    simp [h0, h1, hg0, hg1]
  have h3 : cubicCirc.nodeAltDepth ⟨3, by decide⟩ = 2 := by
    rw [cubicCirc.nodeAltDepth_prodPow (k := ⟨3, by decide⟩) rfl]
    simp [h2, hg2]
  rw [cubicCirc.altDepth_eq]
  change cubicCirc.nodeAltDepth ⟨4, by decide⟩ = 3
  rw [cubicCirc.nodeAltDepth_sum (k := ⟨4, by decide⟩) rfl]
  simp [h3, hg3]

private theorem cubicCirc_totalDegreeBound : cubicCirc.totalDegreeBound = 3 := by
  have h0 : cubicCirc.nodeDegreeBound ⟨0, by decide⟩ = 1 := cubicCirc.nodeDegreeBound_var rfl
  have h1 : cubicCirc.nodeDegreeBound ⟨1, by decide⟩ = 1 := cubicCirc.nodeDegreeBound_var rfl
  have h2 : cubicCirc.nodeDegreeBound ⟨2, by decide⟩ = 1 := by
    rw [cubicCirc.nodeDegreeBound_sum (k := ⟨2, by decide⟩) rfl]
    simp [h0, h1]
  have h3 : cubicCirc.nodeDegreeBound ⟨3, by decide⟩ = 3 := by
    rw [cubicCirc.nodeDegreeBound_prodPow (k := ⟨3, by decide⟩) rfl]
    simp [h2]
  rw [cubicCirc.totalDegreeBound_eq]
  change cubicCirc.nodeDegreeBound ⟨4, by decide⟩ = 3
  rw [cubicCirc.nodeDegreeBound_sum (k := ⟨4, by decide⟩) rfl]
  simp [h3]

private theorem cubicCirc_wireCount : cubicCirc.wireCount = 4 := by
  rw [cubicCirc.wireCount_eq]
  change ∑ k : Fin 5, (cubicCirc.gates k).wireCount = 4
  rw [Fin.sum_univ_five]
  simp [cubicCirc]

private theorem cubicCirc_isStrictAlt : cubicCirc.IsStrictAlt := by
  rw [PoweringCircuit.isStrictAlt_iff]
  refine ⟨fun k c ws hk p hp => ?_, fun k s ws hk p hp => ?_⟩
  · fin_cases k <;> simp only [cubicCirc, PoweringGate.sum.injEq, reduceCtorEq] at hk
    · rcases hk with ⟨_, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp [cubicCirc]
    · rcases hk with ⟨_, rfl⟩
      rcases List.mem_singleton.mp hp with rfl
      simp [cubicCirc]
  · fin_cases k <;> simp only [cubicCirc, PoweringGate.prodPow.injEq, reduceCtorEq] at hk
    rcases hk with ⟨_, rfl⟩
    rcases List.mem_singleton.mp hp with rfl
    simp [cubicCirc]

example :
    cubicCirc.evalAt ![1, 2] = 130 ∧
    MvPolynomial.eval ![1, 2] cubicCirc.eval = 130 ∧
    cubicCirc.evalAt ![0, 0] = 5 := by
  have hev1 : MvPolynomial.eval ![1, 2] cubicCirc.eval = 130 := by
    rw [cubicCirc_eval]
    simp [map_add, map_pow]
  have hev0 : MvPolynomial.eval ![0, 0] cubicCirc.eval = 5 := by
    rw [cubicCirc_eval]
    simp [map_add, map_pow]
  exact ⟨by rw [← cubicCirc.eval_eval, hev1], hev1, by rw [← cubicCirc.eval_eval, hev0]⟩

example :
    cubicCirc.numNodes = 5 ∧
    cubicCirc.internalGateCount = 3 ∧
    cubicCirc.nonSumGateCount = 1 ∧
    cubicCirc.nonAddSize = 3 ∧
    cubicCirc.wireCount = 4 ∧
    cubicCirc.altFanIn = 3 ∧
    cubicCirc.eval.totalDegree ≤ 3 := by
  have hint : cubicCirc.internalGateCount = 3 := by
    rw [cubicCirc.internalGateCount_eq, Finset.card_filter]
    change ∑ k : Fin 5, (if (cubicCirc.gates k).isInternal = true then 1 else 0) = 3
    rw [Fin.sum_univ_five]
    simp [cubicCirc]
  have hns : cubicCirc.nonSumGateCount = 1 := by
    rw [cubicCirc.nonSumGateCount_eq, Finset.card_filter]
    change ∑ k : Fin 5, (if (cubicCirc.gates k).isProdPow = true then 1 else 0) = 1
    rw [Fin.sum_univ_five]
    simp [cubicCirc]
  have hna : cubicCirc.nonAddSize = 3 := by
    rw [cubicCirc.nonAddSize_eq, Finset.card_filter]
    change ∑ k : Fin 5, (if (!(cubicCirc.gates k).isSum) = true then 1 else 0) = 3
    rw [Fin.sum_univ_five]
    simp [cubicCirc]
  have hfan : cubicCirc.altFanIn = 3 := by
    rw [cubicCirc.altFanIn_eq]
    refine le_antisymm (Finset.sup_le fun k _ => ?_) ?_
    · fin_cases k <;> simp [cubicCirc]
    · exact le_trans (by simp [cubicCirc])
        (Finset.le_sup (f := fun k : Fin 5 => (cubicCirc.gates k).effFanIn)
          (Finset.mem_univ (3 : Fin 5)))
  have hdeg : cubicCirc.eval.totalDegree ≤ 3 :=
    cubicCirc_totalDegreeBound ▸ cubicCirc.totalDegree_eval_le
  exact ⟨rfl, hint, hns, hna, cubicCirc_wireCount, hfan, hdeg⟩

example : cubicCirc.HasPosExponents ∧ cubicCirc.IsSimple := by
  refine ⟨(PoweringCircuit.hasPosExponents_iff _).mpr fun k s ws hk p hp => ?_,
    (PoweringCircuit.isSimple_iff _).mpr fun k => ?_⟩
  · fin_cases k <;> simp only [cubicCirc, PoweringGate.prodPow.injEq, reduceCtorEq] at hk
    rcases hk with ⟨_, rfl⟩
    rcases List.mem_singleton.mp hp with rfl
    decide
  · fin_cases k <;> simp [cubicCirc]

/-! ### 2. Base change `mapRing` (`ℤ →+* ZMod 2`) -/

private def cubicMod2 : PoweringCircuit (ZMod 2) (Fin 2) :=
  cubicCirc.mapRing (Int.castRingHom (ZMod 2))

private theorem cubicMod2_eval :
    cubicMod2.eval = C (1 : ZMod 2) + X (0 : Fin 2) ^ 3 := by
  rw [cubicMod2, ← cubicCirc.eval_mapRing (Int.castRingHom (ZMod 2)), cubicCirc_eval]
  simp only [map_add, map_pow, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]
  have h5 : Int.castRingHom (ZMod 2) 5 = 1 := by decide
  have h2 : Int.castRingHom (ZMod 2) 2 = 0 := by decide
  rw [h5, h2]
  simp

example :
    cubicMod2.evalAt ![0, 1] = (1 : ZMod 2) ∧
    cubicMod2.evalAt ![1, 1] = (0 : ZMod 2) ∧
    cubicMod2.numNodes = 5 ∧
    cubicMod2.wireCount = 4 ∧
    cubicMod2.depth = 3 ∧
    cubicMod2.prodDepth = 1 ∧
    cubicMod2.altDepth = 3 ∧
    cubicMod2.totalDegreeBound = 3 := by
  have hv0 : cubicMod2.evalAt ![0, 1] = 1 := by
    rw [← cubicMod2.eval_eval, cubicMod2_eval]
    simp
  have hv1 : cubicMod2.evalAt ![1, 1] = 0 := by
    rw [← cubicMod2.eval_eval, cubicMod2_eval]
    simp only [map_add, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero,
      one_pow]
    decide
  exact ⟨hv0, hv1, rfl, by simp [cubicMod2, cubicCirc_wireCount],
    by simp [cubicMod2, cubicCirc_depth], by simp [cubicMod2, cubicCirc_prodDepth],
    by simp [cubicMod2, cubicCirc_altDepth], by simp [cubicMod2, cubicCirc_totalDegreeBound]⟩

/-! ### 3. Variable renaming (`renameVars`) and partial specialization (`assignVars`) -/

private def swapFin2 : Fin 2 → Fin 2
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0

private def partialSpec : Fin 2 → ℤ ⊕ Unit
  | ⟨0, _⟩ => Sum.inr ()
  | ⟨1, _⟩ => Sum.inl 3

example :
    (cubicCirc.renameVars swapFin2).eval = C 5 + (X (1 : Fin 2) + C 2 * X 0) ^ 3 ∧
    (cubicCirc.renameVars swapFin2).numNodes = 5 ∧
    (cubicCirc.renameVars swapFin2).depth = 3 ∧
    (cubicCirc.renameVars swapFin2).prodDepth = 1 ∧
    (cubicCirc.renameVars swapFin2).wireCount = 4 := by
  have hev : (cubicCirc.renameVars swapFin2).eval = C 5 + (X (1 : Fin 2) + C 2 * X 0) ^ 3 := by
    rw [← cubicCirc.eval_renameVars swapFin2, cubicCirc_eval]
    simp only [map_add, map_pow, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X, swapFin2]
  exact ⟨hev, rfl, by simp [cubicCirc_depth], by simp [cubicCirc_prodDepth],
    by simp [cubicCirc_wireCount]⟩

example :
    (cubicCirc.assignVars partialSpec).eval = C 5 + (X () + C 6) ^ 3 ∧
    (cubicCirc.assignVars partialSpec).evalAt (fun _ => 1) = 348 ∧
    (cubicCirc.assignVars partialSpec).evalAt (fun _ => -6) = 5 ∧
    (cubicCirc.assignVars partialSpec).numNodes = 5 ∧
    (cubicCirc.assignVars partialSpec).depth = 3 ∧
    (cubicCirc.assignVars partialSpec).prodDepth = 1 ∧
    (cubicCirc.assignVars partialSpec).wireCount = 4 ∧
    (cubicCirc.assignVars partialSpec).totalDegreeBound ≤ 3 := by
  have hev : (cubicCirc.assignVars partialSpec).eval = C 5 + (X () + C 6) ^ 3 := by
    rw [← cubicCirc.eval_assignVars partialSpec, cubicCirc_eval]
    simp only [map_add, map_pow, map_mul, aeval_C, aeval_X, Function.comp_apply, partialSpec,
      Sum.elim_inr, Sum.elim_inl, MvPolynomial.algebraMap_eq]
    have h6 : (C 2 * C 3 : MvPolynomial Unit ℤ) = C 6 := by
      rw [← map_mul]
      norm_num
    rw [h6]
  have hv1 : (cubicCirc.assignVars partialSpec).evalAt (fun _ => 1) = 348 := by
    rw [← PoweringCircuit.eval_eval, hev]
    simp
  have hv2 : (cubicCirc.assignVars partialSpec).evalAt (fun _ => -6) = 5 := by
    rw [← PoweringCircuit.eval_eval, hev]
    simp
  have hdeg : (cubicCirc.assignVars partialSpec).totalDegreeBound ≤ 3 :=
    (cubicCirc.totalDegreeBound_assignVars_le partialSpec).trans_eq cubicCirc_totalDegreeBound
  exact ⟨hev, hv1, hv2, rfl, by simp [cubicCirc_depth], by simp [cubicCirc_prodDepth],
    by simp [cubicCirc_wireCount], hdeg⟩

/-! ### 4. `IsStandardSumProd` positive and negative separation -/

/-- Standard sum-product circuit (`constTerm = 0`, `scale = 1`, unit exponents `1`) computing
`x₀ * (x₀ + 2 x₁)`. -/
private def stdCirc : PoweringCircuit ℤ (Fin 2) where
  numNodes := 4
  gates k :=
    match k with
    | ⟨0, _⟩ => .var 0
    | ⟨1, _⟩ => .var 1
    | ⟨2, _⟩ => .sum 0 [((0 : Fin 2), 1), ((1 : Fin 2), 2)]
    | ⟨3, _⟩ => .prodPow 1 [((0 : Fin 3), 1), ((2 : Fin 3), 1)]
  output := ⟨3, by decide⟩

/-- Powering circuit whose sole violation of `IsStandardSumProd` is exponent `3 ≠ 1`. -/
private def pow3Circ : PoweringCircuit ℤ (Fin 1) where
  numNodes := 2
  gates k :=
    match k with
    | ⟨0, _⟩ => .var 0
    | ⟨1, _⟩ => .prodPow 1 [((0 : Fin 1), 3)]
  output := ⟨1, by decide⟩

example :
    stdCirc.IsStandardSumProd ∧
    stdCirc.HasPosExponents ∧
    (stdCirc.mapRing (Int.castRingHom (ZMod 2))).IsStandardSumProd ∧
    stdCirc.eval = X (0 : Fin 2) * (X 0 + C 2 * X 1) := by
  have hstd : stdCirc.IsStandardSumProd := by
    rw [PoweringCircuit.isStandardSumProd_iff]
    refine ⟨fun k c ws hk => ?_, fun k s ws hk => ?_⟩
    · fin_cases k <;> simp only [stdCirc, PoweringGate.sum.injEq, reduceCtorEq] at hk
      exact hk.left.symm
    · fin_cases k <;> simp only [stdCirc, PoweringGate.prodPow.injEq, reduceCtorEq] at hk
      rcases hk with ⟨rfl, rfl⟩
      refine ⟨rfl, fun p hp => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> rfl
  have hev : stdCirc.eval = X (0 : Fin 2) * (X 0 + C 2 * X 1) := by
    have h0 : stdCirc.evalNode ⟨0, by decide⟩ = X 0 := stdCirc.evalNode_var rfl
    have h1 : stdCirc.evalNode ⟨1, by decide⟩ = X 1 := stdCirc.evalNode_var rfl
    have h2 : stdCirc.evalNode ⟨2, by decide⟩ = X 0 + C 2 * X 1 := by
      rw [stdCirc.evalNode_sum (k := ⟨2, by decide⟩) rfl]
      simp [h0, h1]
    rw [stdCirc.eval_eq]
    change stdCirc.evalNode ⟨3, by decide⟩ = _
    rw [stdCirc.evalNode_prodPow (k := ⟨3, by decide⟩) rfl]
    simp [h0, h2]
  exact ⟨hstd, hstd.hasPosExponents, hstd.mapRing (Int.castRingHom (ZMod 2)), hev⟩

example : ¬ pow3Circ.IsStandardSumProd ∧ pow3Circ.HasPosExponents ∧ ¬ cubicCirc.IsStandardSumProd :=
by
  have hnot3 : ¬ pow3Circ.IsStandardSumProd := by
    intro h
    have h1 := ((PoweringCircuit.isStandardSumProd_iff _).mp h).right ⟨1, by decide⟩ 1
      [(⟨0, by decide⟩, 3)] rfl
    have h31 : (3 : ℕ) = 1 := h1.right (⟨0, by decide⟩, 3) (by simp)
    omega
  have hpos3 : pow3Circ.HasPosExponents := by
    rw [PoweringCircuit.hasPosExponents_iff]
    intro k s ws hk p hp
    fin_cases k <;> simp only [pow3Circ, PoweringGate.prodPow.injEq, reduceCtorEq] at hk
    rcases hk with ⟨_, rfl⟩
    rcases List.mem_singleton.mp hp with rfl
    decide
  have hnotc : ¬ cubicCirc.IsStandardSumProd := by
    intro h
    have h4 := ((PoweringCircuit.isStandardSumProd_iff _).mp h).left ⟨4, by decide⟩ 5
      [(⟨3, by decide⟩, 1)] rfl
    omega
  exact ⟨hnot3, hpos3, hnotc⟩

/-! ### 5. `IsStrictAlt` positive and negative separation (`altDepth < depth`) -/

/-- Circuit with two stacked `.sum` gates: `depth = 2`, `altDepth = 1`, `prodDepth = 0`. -/
private def stackedSumCirc : PoweringCircuit ℤ (Fin 2) where
  numNodes := 4
  gates k :=
    match k with
    | ⟨0, _⟩ => .var 0
    | ⟨1, _⟩ => .var 1
    | ⟨2, _⟩ => .sum 0 [((0 : Fin 2), 1), ((1 : Fin 2), 1)]
    | ⟨3, _⟩ => .sum 4 [((2 : Fin 3), 2)]
  output := ⟨3, by decide⟩

example :
    cubicCirc.IsStrictAlt ∧
    cubicCirc.altDepth = cubicCirc.depth ∧
    ¬ stackedSumCirc.IsStrictAlt ∧
    stackedSumCirc.depth = 2 ∧
    stackedSumCirc.altDepth = 1 ∧
    stackedSumCirc.prodDepth = 0 := by
  have hnot : ¬ stackedSumCirc.IsStrictAlt := by
    intro h
    have h3 := ((PoweringCircuit.isStrictAlt_iff _).mp h).left ⟨3, by decide⟩ 4
      [(⟨2, by decide⟩, 2)] rfl (⟨2, by decide⟩, 2) (by simp)
    simp [stackedSumCirc] at h3
  have hd : stackedSumCirc.depth = 2 := by
    have h0 : stackedSumCirc.nodeDepth ⟨0, by decide⟩ = 0 := stackedSumCirc.nodeDepth_var rfl
    have h1 : stackedSumCirc.nodeDepth ⟨1, by decide⟩ = 0 := stackedSumCirc.nodeDepth_var rfl
    have h2 : stackedSumCirc.nodeDepth ⟨2, by decide⟩ = 1 := by
      rw [stackedSumCirc.nodeDepth_sum (k := ⟨2, by decide⟩) rfl]
      simp [h0, h1]
    rw [stackedSumCirc.depth_eq]
    change stackedSumCirc.nodeDepth ⟨3, by decide⟩ = 2
    rw [stackedSumCirc.nodeDepth_sum (k := ⟨3, by decide⟩) rfl]
    simp [h2]
  have ha : stackedSumCirc.altDepth = 1 := by
    have h0 : stackedSumCirc.nodeAltDepth ⟨0, by decide⟩ = 0 := stackedSumCirc.nodeAltDepth_var rfl
    have h1 : stackedSumCirc.nodeAltDepth ⟨1, by decide⟩ = 0 := stackedSumCirc.nodeAltDepth_var rfl
    have hg0 : (stackedSumCirc.gates ⟨0, by decide⟩).isSum = false := by simp [stackedSumCirc]
    have hg1 : (stackedSumCirc.gates ⟨1, by decide⟩).isSum = false := by simp [stackedSumCirc]
    have hg2 : (stackedSumCirc.gates ⟨2, by decide⟩).isSum = true := by simp [stackedSumCirc]
    have h2 : stackedSumCirc.nodeAltDepth ⟨2, by decide⟩ = 1 := by
      rw [stackedSumCirc.nodeAltDepth_sum (k := ⟨2, by decide⟩) rfl]
      simp [h0, h1, hg0, hg1]
    rw [stackedSumCirc.altDepth_eq]
    change stackedSumCirc.nodeAltDepth ⟨3, by decide⟩ = 1
    rw [stackedSumCirc.nodeAltDepth_sum (k := ⟨3, by decide⟩) rfl]
    simp [h2, hg2]
  have hp : stackedSumCirc.prodDepth = 0 := by
    have h0 : stackedSumCirc.nodeProdDepth ⟨0, by decide⟩ = 0 :=
      stackedSumCirc.nodeProdDepth_var rfl
    have h1 : stackedSumCirc.nodeProdDepth ⟨1, by decide⟩ = 0 :=
      stackedSumCirc.nodeProdDepth_var rfl
    have h2 : stackedSumCirc.nodeProdDepth ⟨2, by decide⟩ = 0 := by
      rw [stackedSumCirc.nodeProdDepth_sum (k := ⟨2, by decide⟩) rfl]
      simp [h0, h1]
    rw [stackedSumCirc.prodDepth_eq]
    change stackedSumCirc.nodeProdDepth ⟨3, by decide⟩ = 0
    rw [stackedSumCirc.nodeProdDepth_sum (k := ⟨3, by decide⟩) rfl]
    simp [h2]
  exact ⟨cubicCirc_isStrictAlt, cubicCirc.altDepth_eq_depth_of_isStrictAlt cubicCirc_isStrictAlt,
    hnot, hd, ha, hp⟩

/-! ### 6. Non-topologically-ordered acyclic DAG compiled via `ofAcyclic` -/

/-- Reverse-ordered DAG on `Fin 4`: output `0` (rank 2) reads `1` (rank 1), which reads leaves `2`
and `3` (rank 0), computing `(1 + x₀ + x₁)²`. -/
private def revGates : Fin 4 → PoweringGate ℤ (Fin 2) 4
  | ⟨0, _⟩ => .prodPow 1 [((1 : Fin 4), 2)]
  | ⟨1, _⟩ => .sum 1 [((2 : Fin 4), 1), ((3 : Fin 4), 1)]
  | ⟨2, _⟩ => .var 0
  | ⟨3, _⟩ => .var 1

private def revRank : Fin 4 → ℕ := ![2, 1, 0, 0]

private theorem revAcyclic :
    ∀ v : Fin 4, ∀ u ∈ (revGates v).wireTargets, revRank u < revRank v := by
  intro v u hu
  fin_cases v <;>
    simp only [revGates, PoweringGate.wireTargets_prodPow, PoweringGate.wireTargets_sum,
      PoweringGate.wireTargets_var, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hu
  · rcases hu with rfl; decide
  · rcases hu with rfl | rfl <;> decide

private def revCirc : PoweringCircuit ℤ (Fin 2) :=
  PoweringCircuit.ofAcyclic 4 revGates 0 revRank revAcyclic

example :
    revCirc.eval = (C 1 + (X (0 : Fin 2) + X 1)) ^ 2 ∧
    revCirc.numNodes = 4 ∧
    revCirc.wireCount = 3 ∧
    revCirc.internalGateCount = 2 ∧
    revCirc.nonSumGateCount = 1 ∧
    revCirc.depth ≤ 2 := by
  let val : Fin 4 → MvPolynomial (Fin 2) ℤ :=
    ![(C 1 + (X 0 + X 1)) ^ 2, C 1 + (X 0 + X 1), X 0, X 1]
  have hval : ∀ v : Fin 4, val v = (revGates v).evalWith C X val := by
    intro v
    fin_cases v <;> simp [val, revGates]
  have hev : revCirc.eval = (C 1 + (X (0 : Fin 2) + X 1)) ^ 2 :=
    PoweringCircuit.eval_ofAcyclic_of_forall 4 revGates 0 revRank revAcyclic val hval
  have hw : revCirc.wireCount = 3 := by
    rw [revCirc, PoweringCircuit.wireCount_ofAcyclic, Fin.sum_univ_four]
    simp [revGates]
  have hint : revCirc.internalGateCount = 2 := by
    rw [revCirc, PoweringCircuit.internalGateCount_ofAcyclic, Finset.card_filter,
      Fin.sum_univ_four]
    simp [revGates]
  have hns : revCirc.nonSumGateCount = 1 := by
    rw [revCirc, PoweringCircuit.nonSumGateCount_ofAcyclic, Finset.card_filter, Fin.sum_univ_four]
    simp [revGates]
  have hpos : ∀ v : Fin 4, (revGates v).isInternal = true → 1 ≤ revRank v := by
    intro v hv
    fin_cases v <;> simp only [revGates, PoweringGate.isInternal_prodPow,
      PoweringGate.isInternal_sum, PoweringGate.isInternal_var, Bool.false_eq_true] at hv <;>
      decide
  have hdep : revCirc.depth ≤ 2 :=
    PoweringCircuit.depth_ofAcyclic_le_rank 4 revGates 0 revRank revAcyclic hpos
  exact ⟨hev, rfl, hw, hint, hns, hdep⟩

example :
    revCirc.HasPosExponents ∧ revCirc.IsSimple ∧ ¬ revCirc.IsStandardSumProd := by
  have hpos : revCirc.HasPosExponents := by
    rw [PoweringCircuit.hasPosExponents_iff]
    intro k s ws hk p hp
    have haux : ∀ (v : Fin 4)
        (hlt : ∀ u ∈ (revGates v).wireTargets, ((Tuple.sort revRank).symm u).val < k.val),
        (revGates v).reindex (Tuple.sort revRank).symm hlt = .prodPow s ws → 1 ≤ p.snd := by
      intro v hlt hk'
      fin_cases v <;> simp only [revGates, PoweringGate.reindex_prodPow, PoweringGate.reindex_sum,
        PoweringGate.reindex_var, PoweringGate.prodPow.injEq, reduceCtorEq] at hk'
      rcases hk' with ⟨_, rfl⟩
      simp only [List.attach_cons, List.attach_nil, List.map_cons, List.map_nil,
        List.mem_singleton] at hp
      rcases hp with rfl
      exact Nat.one_le_of_lt Nat.one_lt_two
    exact haux (Tuple.sort revRank k) _ hk
  have hsimp : revCirc.IsSimple := by
    rw [PoweringCircuit.isSimple_iff]
    intro k
    have haux : ∀ (v : Fin 4)
        (hlt : ∀ u ∈ (revGates v).wireTargets, ((Tuple.sort revRank).symm u).val < k.val),
        ((revGates v).reindex (Tuple.sort revRank).symm hlt).wireTargets.Nodup := by
      intro v hlt
      fin_cases v
      · simp [revGates]
      · simp only [revGates, PoweringGate.reindex_sum, PoweringGate.wireTargets_sum,
          List.attach_cons, List.attach_nil, List.map_cons, List.map_nil, List.nodup_cons,
          List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil,
          and_true, Fin.mk.injEq]
        intro heq
        have h23 : (2 : Fin 4) = 3 := (Tuple.sort revRank).symm.injective (Fin.ext heq)
        exact absurd h23 (by decide)
      · simp [revGates]
      · simp [revGates]
    exact haux (Tuple.sort revRank k) _
  have hnotstd : ¬ revCirc.IsStandardSumProd := by
    intro hstd
    let k0 : Fin revCirc.numNodes := (Tuple.sort revRank).symm 0
    have hk0 : Tuple.sort revRank k0 = 0 := Equiv.apply_symm_apply _ _
    have haux : ∀ (v : Fin 4)
        (hlt : ∀ u ∈ (revGates v).wireTargets, ((Tuple.sort revRank).symm u).val < k0.val),
        v = 0 → (revGates v).reindex (Tuple.sort revRank).symm hlt = revCirc.gates k0 → False := by
      intro v hlt hv hg
      subst hv
      simp only [revGates, PoweringGate.reindex_prodPow, List.attach_cons, List.attach_nil,
        List.map_cons, List.map_nil] at hg
      have h1 := ((PoweringCircuit.isStandardSumProd_iff _).mp hstd).right k0 1 _ hg.symm
      have h21 : (2 : ℕ) = 1 := h1.right _ List.mem_cons_self
      omega
    exact haux (Tuple.sort revRank k0) _ hk0 rfl
  exact ⟨hpos, hsimp, hnotstd⟩

example : revCirc.totalDegreeBound = 2 ∧ revCirc.eval.totalDegree ≤ 2 := by
  have hsort : ∀ (u : Fin 4) (h : ((Tuple.sort revRank).symm u).val < revCirc.numNodes),
      Tuple.sort revRank (⟨((Tuple.sort revRank).symm u).val, h⟩ : Fin revCirc.numNodes) = u :=
    fun u h => by
      have : (⟨((Tuple.sort revRank).symm u).val, h⟩ : Fin 4) = (Tuple.sort revRank).symm u :=
        Fin.ext rfl
      exact (congrArg (Tuple.sort revRank) this).trans (Equiv.apply_symm_apply _ _)
  have hdegNode : ∀ k : Fin revCirc.numNodes, revCirc.nodeDegreeBound k =
      (![2, 1, 1, 1] : Fin 4 → ℕ) (Tuple.sort revRank k) := by
    intro k
    induction k using revCirc.node_induction with
    | step k ih =>
      have haux : ∀ (v : Fin 4)
          (hlt : ∀ u ∈ (revGates v).wireTargets, ((Tuple.sort revRank).symm u).val < k.val),
          revCirc.gates k = (revGates v).reindex (Tuple.sort revRank).symm hlt →
          revCirc.nodeDegreeBound k = (![2, 1, 1, 1] : Fin 4 → ℕ) v := by
        intro v hlt hgate
        fin_cases v
        · simp only [revGates, PoweringGate.reindex_prodPow, List.attach_cons, List.attach_nil,
            List.map_cons, List.map_nil] at hgate
          rw [revCirc.nodeDegreeBound_prodPow hgate]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          rw [ih ⟨((Tuple.sort revRank).symm 1).val, hlt 1 (by simp [revGates])⟩]
          dsimp only
          rw [hsort 1]
          rfl
        · simp only [revGates, PoweringGate.reindex_sum, List.attach_cons, List.attach_nil,
            List.map_cons, List.map_nil] at hgate
          rw [revCirc.nodeDegreeBound_sum hgate]
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
          rw [ih ⟨((Tuple.sort revRank).symm 2).val, hlt 2 (by simp [revGates])⟩,
            ih ⟨((Tuple.sort revRank).symm 3).val, hlt 3 (by simp [revGates])⟩]
          dsimp only
          rw [hsort 2, hsort 3]
          rfl
        · simp only [revGates, PoweringGate.reindex_var] at hgate
          rw [revCirc.nodeDegreeBound_var hgate]
          rfl
        · simp only [revGates, PoweringGate.reindex_var] at hgate
          rw [revCirc.nodeDegreeBound_var hgate]
          rfl
      exact haux (Tuple.sort revRank k) _ rfl
  have hdeg : revCirc.totalDegreeBound = 2 := by
    rw [revCirc.totalDegreeBound_eq, hdegNode]
    change (![2, 1, 1, 1] : Fin 4 → ℕ) (Tuple.sort revRank ((Tuple.sort revRank).symm 0)) = 2
    rw [Equiv.apply_symm_apply]
    rfl
  exact ⟨hdeg, revCirc.totalDegree_eval_le.trans_eq hdeg⟩

/-! ### 7. Exact bridge from `SPCircuit` (`ofSPCircuit`) -/

private def spLine0 : Line (sigmaPiSignature ℤ) 2 0 :=
  ⟨.const 3, Fin.elim0⟩

private def spLine1 : Line (sigmaPiSignature ℤ) 2 1 :=
  ⟨.add 3 ![1, 2, 1], ![.input 0, .input 1, .gate 0]⟩

private def spLine2 : Line (sigmaPiSignature ℤ) 2 2 :=
  ⟨.mul 2, ![.input 0, .gate 1]⟩

/-- Three-gate simple `SPCircuit ℤ 2` computing `x₀ * (x₀ + 2 x₁ + 3)`. -/
private def spWitness : SPCircuit ℤ 2 where
  size := 3
  program := ((Program.empty.gate spLine0).gate spLine1).gate spLine2
  outputs _ := .gate ⟨2, by decide⟩

example :
    (PoweringCircuit.ofSPCircuit spWitness).eval = spWitness.polynomial ∧
    (PoweringCircuit.ofSPCircuit spWitness).eval =
      X (0 : Fin 2) * (X 0 + C 2 * X 1 + C 3) ∧
    (PoweringCircuit.ofSPCircuit spWitness).numNodes = 5 ∧
    (PoweringCircuit.ofSPCircuit spWitness).prodDepth = spWitness.productDepth ∧
    (PoweringCircuit.ofSPCircuit spWitness).prodDepth = 1 ∧
    (PoweringCircuit.ofSPCircuit spWitness).wireCount = 5 ∧
    (PoweringCircuit.ofSPCircuit spWitness).internalGateCount ≤ 3 ∧
    (PoweringCircuit.ofSPCircuit spWitness).IsStandardSumProd ∧
    (PoweringCircuit.ofSPCircuit spWitness).HasPosExponents := by
  have hpoly : spWitness.polynomial = X (0 : Fin 2) * (X 0 + C 2 * X 1 + C 3) := by
    let p0 := Program.empty.gate spLine0
    let p1 := p0.gate spLine1
    let p2 := p1.gate spLine2
    let interp := sigmaPiInterpretationWith ℤ (MvPolynomial.C (σ := Fin 2))
    have he0 : p0.eval interp X 0 = C 3 := by
      change (Program.empty.gate spLine0).eval interp X (Fin.last 0) = C 3
      rw [Program.eval_gate_last]
      simp [Line.eval, spLine0, interp]
    have he1 : p1.eval interp X 1 = X 0 + C 2 * X 1 + C 3 := by
      change (p0.gate spLine1).eval interp X (Fin.last 1) = _
      rw [Program.eval_gate_last]
      simp [Line.eval, spLine1, interp, Fin.sum_univ_three, he0, add_assoc]
    change p2.eval interp X (Fin.last 2) = _
    rw [Program.eval_gate_last]
    simp [Line.eval, spLine2, interp, Fin.prod_univ_two, he1]
  have hpd : spWitness.productDepth = 1 := by
    decide
  have hwc : (PoweringCircuit.ofSPCircuit spWitness).wireCount = 5 := by
    rw [PoweringCircuit.wireCount_ofSPCircuit]
    change ∑ g : Fin 3, (sigmaPiSignature ℤ).Arity (spWitness.program.lines g).op = 5
    rw [Fin.sum_univ_three]
    decide
  exact ⟨PoweringCircuit.eval_ofSPCircuit spWitness,
    (PoweringCircuit.eval_ofSPCircuit spWitness).trans hpoly,
    PoweringCircuit.numNodes_ofSPCircuit spWitness,
    PoweringCircuit.prodDepth_ofSPCircuit spWitness,
    (PoweringCircuit.prodDepth_ofSPCircuit spWitness).trans hpd,
    hwc,
    PoweringCircuit.internalGateCount_ofSPCircuit_le spWitness,
    PoweringCircuit.isStandardSumProd_ofSPCircuit spWitness,
    PoweringCircuit.hasPosExponents_ofSPCircuit spWitness⟩

example :
    ∀ k : Fin (PoweringCircuit.ofSPCircuit spWitness).numNodes,
      ((PoweringCircuit.ofSPCircuit spWitness).gates k).isProdPow = true →
      ((PoweringCircuit.ofSPCircuit spWitness).gates k).wireTargets.Nodup := by
  refine PoweringCircuit.prodPow_nodup_ofSPCircuit_of_isSimple ?_
  intro k m hm
  have h0 : (spWitness.program.lines ⟨0, by decide⟩).op = .const 3 := rfl
  have h1 : (spWitness.program.lines ⟨1, by decide⟩).op = .add 3 ![1, 2, 1] := rfl
  have h2 : (spWitness.program.lines ⟨2, by decide⟩).op = .mul 2 := rfl
  fin_cases k
  · simp [h0] at hm
  · simp [h1] at hm
  · simp only [h2, SigmaPiOp.mul.injEq] at hm
    subst hm
    intro a b hab
    have hw :
        ∀ i : Fin ((sigmaPiSignature ℤ).Arity (spWitness.program.lines ⟨2, by decide⟩).op),
          (spWitness.program.lines ⟨2, by decide⟩).wires i =
            (if i.val = 0 then Wire.input 0 else Wire.gate ⟨1, by decide⟩ : Wire 2 3) := by
      intro i
      fin_cases i <;> rfl
    rw [hw a, hw b] at hab
    fin_cases a <;> fin_cases b <;> simp at hab ⊢

/-! ### 8. Variable-free (`σ = Empty`) constant-only circuits -/

/-- Two-node constant-only powering circuit over `σ = Empty` computing `2 * 3² = 18`. -/
private def constPowCirc : PoweringCircuit ℤ Empty where
  numNodes := 2
  gates k :=
    match k with
    | ⟨0, _⟩ => .const 3
    | ⟨1, _⟩ => .prodPow 2 [((0 : Fin 1), 2)]
  output := ⟨1, by decide⟩

example :
    (PoweringCircuit.constCircuit (σ := Empty) (7 : ℤ)).eval = C 7 ∧
    (PoweringCircuit.constCircuit (σ := Empty) (7 : ℤ)).evalAt Empty.elim = 7 ∧
    (PoweringCircuit.constCircuit (σ := Empty) (7 : ℤ)).depth = 0 ∧
    (PoweringCircuit.constCircuit (σ := Empty) (7 : ℤ)).totalDegreeBound = 0 ∧
    constPowCirc.eval = C 18 ∧
    constPowCirc.evalAt Empty.elim = 18 ∧
    constPowCirc.prodDepth = 1 ∧
    constPowCirc.totalDegreeBound = 0 ∧
    constPowCirc.eval.totalDegree = 0 := by
  have hev : constPowCirc.eval = C 18 := by
    have h0 : constPowCirc.evalNode ⟨0, by decide⟩ = C 3 := constPowCirc.evalNode_const rfl
    rw [constPowCirc.eval_eq]
    change constPowCirc.evalNode ⟨1, by decide⟩ = C 18
    rw [constPowCirc.evalNode_prodPow (k := ⟨1, by decide⟩) rfl]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Fin.val_zero, h0]
    rw [← map_pow, ← map_mul]
    norm_num
  have hpd : constPowCirc.prodDepth = 1 := by
    have h0 : constPowCirc.nodeProdDepth ⟨0, by decide⟩ = 0 := constPowCirc.nodeProdDepth_const rfl
    rw [constPowCirc.prodDepth_eq]
    change constPowCirc.nodeProdDepth ⟨1, by decide⟩ = 1
    rw [constPowCirc.nodeProdDepth_prodPow (k := ⟨1, by decide⟩) rfl]
    simp [h0]
  have hdb : constPowCirc.totalDegreeBound = 0 := by
    have h0 : constPowCirc.nodeDegreeBound ⟨0, by decide⟩ = 0 :=
      constPowCirc.nodeDegreeBound_const rfl
    rw [constPowCirc.totalDegreeBound_eq]
    change constPowCirc.nodeDegreeBound ⟨1, by decide⟩ = 0
    rw [constPowCirc.nodeDegreeBound_prodPow (k := ⟨1, by decide⟩) rfl]
    simp [h0]
  have htd : constPowCirc.eval.totalDegree = 0 :=
    Nat.eq_zero_of_le_zero (hdb ▸ constPowCirc.totalDegree_eval_le)
  have h7 : (PoweringCircuit.constCircuit (σ := Empty) (7 : ℤ)).evalAt Empty.elim = 7 := by
    rw [← PoweringCircuit.eval_eval]
    simp
  have h18 : constPowCirc.evalAt Empty.elim = 18 := by
    rw [← PoweringCircuit.eval_eval, hev]
    simp
  exact ⟨by simp, h7, by simp, by simp, hev, h18, hpd, hdb, htd⟩

/-! ### 9. Standard-axiom guards -/

/--
info: 'Cslib.Circuits.Arithmetic.PoweringCircuit.eval_mapRing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PoweringCircuit.eval_mapRing

/--
info: 'Cslib.Circuits.Arithmetic.PoweringCircuit.eval_renameVars' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PoweringCircuit.eval_renameVars

/--
info: 'Cslib.Circuits.Arithmetic.PoweringCircuit.eval_assignVars' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PoweringCircuit.eval_assignVars

/--
info: 'Cslib.Circuits.Arithmetic.PoweringCircuit.eval_ofAcyclic_of_forall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PoweringCircuit.eval_ofAcyclic_of_forall

/--
info: 'Cslib.Circuits.Arithmetic.PoweringCircuit.eval_ofSPCircuit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PoweringCircuit.eval_ofSPCircuit

/--
info: 'Cslib.Circuits.Arithmetic.PoweringCircuit.prodDepth_ofSPCircuit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PoweringCircuit.prodDepth_ofSPCircuit

/--
info: 'Cslib.Circuits.Arithmetic.PoweringCircuit.totalDegree_eval_le_pow_prodDepth'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PoweringCircuit.totalDegree_eval_le_pow_prodDepth

/--
info: 'Cslib.Circuits.Arithmetic.PoweringCircuit.altDepth_le_two_mul_prodDepth_add_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PoweringCircuit.altDepth_le_two_mul_prodDepth_add_one

end CslibFrontierTests.PoweringCircuit
