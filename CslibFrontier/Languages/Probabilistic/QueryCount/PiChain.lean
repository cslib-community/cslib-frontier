/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.QueryCount.Expected
public import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Languages.Probabilistic.Retry
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum

/-!
# Expected-Cost Decoupling for Independent `OracleComp.pi` Chains

This module collects `OracleComp` expected-cost decomposition laws for coordinatewise
`OracleComp.pi` chains:

* `Cslib.OracleComp.runPiChain`, `Cslib.OracleComp.expectedCost_runPiChain`, and
  `Cslib.OracleComp.expectedCost_pi_bind_runPiChain`: folding a list of steps coordinatewise via
  `OracleComp.pi` and decomposing its expected cost as a sum of per-coordinate `List.foldlM`
  expected costs.

## Main definitions

* `Cslib.OracleComp.runPiChain`: coordinatewise `OracleComp.pi` fold over a step list.

## Main results

* `Cslib.OracleComp.expectedCost_runPiChain`, `Cslib.OracleComp.expectedCost_pi_bind_runPiChain`:
  coordinatewise expected-cost decomposition for `runPiChain`.
-/

public section

open scoped ENNReal

namespace Cslib.OracleComp

open Cslib.Probability

universe u v w

private theorem expectedCost_pi_bind_sum {ι : Type u} {spec : OracleSpec.{u, v} ι}
    (h : (q : ι) → PMF (spec q)) (cost : ι → ℝ≥0∞) {m : ℕ} {β δ : Fin m → Type v} {γ : Type v}
    (initC : (i : Fin m) → OracleComp spec (β i))
    (cont : ((i : Fin m) → β i) → OracleComp spec γ)
    (coordCont : (i : Fin m) → β i → OracleComp spec (δ i))
    (hcont : ∀ r, expectedCost h cost (cont r) =
      ∑ i : Fin m, expectedCost h cost (coordCont i (r i))) :
    expectedCost h cost (pi initC >>= cont) =
      ∑ i : Fin m, expectedCost h cost (initC i >>= coordCont i) := by
  rw [expectedCost_bind, expectedCost_pi]
  simp_rw [hcont, Finset.mul_sum]
  rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [expectedCost_bind]
  conv_lhs =>
    arg 2
    rw [← PMF.tsum_map_mul (evalWith h (pi initC)) (fun r => r i)
        (fun a => expectedCost h cost (coordCont i a)),
      evalWith_pi_eq_piFin, PMF.piFin_map_eval]

/-- Fold a list of steps across `m` independent coordinates via `OracleComp.pi`. -/
@[expose]
def runPiChain {ι : Type u} {Step : Type w} {spec : OracleSpec.{u, v} ι} {m : ℕ}
    {β : Fin m → Type v}
    (stepC : Step → (i : Fin m) → β i → OracleComp spec (β i))
    (tr : List Step) (b : (i : Fin m) → β i) : OracleComp spec ((i : Fin m) → β i) :=
  tr.foldlM (fun cur s => pi fun i => stepC s i (cur i)) b

/-- Expected cost of `runPiChain` decomposes as the sum of coordinatewise `List.foldlM` expected
costs. -/
theorem expectedCost_runPiChain {ι : Type u} {Step : Type w} {spec : OracleSpec.{u, v} ι}
    (h : (q : ι) → PMF (spec q)) (cost : ι → ℝ≥0∞) {m : ℕ} {β : Fin m → Type v}
    (stepC : Step → (i : Fin m) → β i → OracleComp spec (β i)) :
    ∀ (tr : List Step) (b : (i : Fin m) → β i),
      expectedCost h cost (runPiChain stepC tr b) =
        ∑ i : Fin m,
          expectedCost h cost (tr.foldlM (fun cur s => stepC s i cur) (b i))
  | [], b => by simp [runPiChain]
  | s :: ss, b => by
    simp only [runPiChain, List.foldlM_cons]
    exact expectedCost_pi_bind_sum h cost (fun i => stepC s i (b i)) _
      (fun i c => ss.foldlM (fun cur s' => stepC s' i cur) c)
      (fun b' => expectedCost_runPiChain h cost stepC ss b')

/-- Expected cost of initializing `m` independent coordinates with `OracleComp.pi initC` and
running `runPiChain stepC tr` decomposes as the sum of coordinatewise chains. -/
theorem expectedCost_pi_bind_runPiChain {ι : Type u} {Step : Type w} {spec : OracleSpec.{u, v} ι}
    (h : (q : ι) → PMF (spec q)) (cost : ι → ℝ≥0∞) {m : ℕ} {β : Fin m → Type v}
    (initC : (i : Fin m) → OracleComp spec (β i))
    (stepC : Step → (i : Fin m) → β i → OracleComp spec (β i)) (tr : List Step) :
    expectedCost h cost (pi initC >>= runPiChain stepC tr) =
      ∑ i : Fin m,
        expectedCost h cost
          (initC i >>= fun c => tr.foldlM (fun cur s => stepC s i cur) c) :=
  expectedCost_pi_bind_sum h cost initC (runPiChain stepC tr)
    (fun i c => tr.foldlM (fun cur s => stepC s i cur) c)
    (expectedCost_runPiChain h cost stepC tr)

end Cslib.OracleComp
