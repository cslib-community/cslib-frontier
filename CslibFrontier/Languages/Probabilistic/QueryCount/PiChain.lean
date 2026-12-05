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

This module collects general `OracleComp` expected-cost laws for commuting independent oracle
programs and decomposing coordinatewise `OracleComp.pi` chains:

* `Cslib.OracleComp.expectedCost_comm_independent`: swapping two independent oracle computations
  preserves `OracleComp.expectedCost`.
* `Cslib.OracleComp.runPiChain`, `Cslib.OracleComp.expectedCost_runPiChain`, and
  `Cslib.OracleComp.expectedCost_pi_bind_runPiChain`: folding a list of steps coordinatewise via
  `OracleComp.pi` and decomposing its expected cost as a sum of per-coordinate `List.foldlM`
  expected costs.

## Main definitions

* `Cslib.OracleComp.runPiChain`: coordinatewise `OracleComp.pi` fold over a step list.

## Main results

* `Cslib.OracleComp.expectedCost_comm_independent`: commutativity of independent oracle
  computations under `OracleComp.expectedCost`.
* `Cslib.OracleComp.expectedCost_runPiChain`, `Cslib.OracleComp.expectedCost_pi_bind_runPiChain`:
  coordinatewise expected-cost decomposition for `runPiChain`.
-/

public section

open scoped ENNReal

namespace Cslib.OracleComp

open Cslib.Probability

universe u v w

private theorem tsum_evalWith_pi_coord {ι : Type u} {spec : OracleSpec.{u, v} ι}
    (h : (q : ι) → PMF (spec q)) {m : ℕ} {β : Fin m → Type v}
    (programs : (i : Fin m) → OracleComp spec (β i)) (i : Fin m) (f : β i → ℝ≥0∞) :
    (∑' r, evalWith h (pi programs) r * f (r i)) =
      ∑' a, evalWith h (programs i) a * f a := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    revert f
    refine Fin.cases ?_ (fun j => ?_) i <;> intro f
    · rw [pi_succ, evalWith_bind, PMF.tsum_bind_mul]
      refine tsum_congr fun a0 => ?_
      rw [evalWith_map, PMF.tsum_map_mul]
      simp only [Fin.cons_zero, PMF.tsum_mul_const]
    · rw [pi_succ, evalWith_bind, PMF.tsum_bind_mul]
      have hinner (a0 : β 0) :
          (∑' r, evalWith h (Fin.cons a0 <$> pi fun k => programs k.succ) r *
              f (r j.succ)) =
            ∑' a, evalWith h (programs j.succ) a * f a := by
        rw [evalWith_map, PMF.tsum_map_mul]
        simpa only [Fin.cons_succ] using ih (fun k => programs k.succ) j f
      simp_rw [hinner]
      exact PMF.tsum_mul_const _ _

/-- Swapping two independent oracle computations `pB` and `pT` preserves `expectedCost`. -/
theorem expectedCost_comm_independent {ι : Type u} {τ β δ : Type v} {spec : OracleSpec.{u, v} ι}
    (h : (q : ι) → PMF (spec q)) (cost : ι → ℝ≥0∞)
    (pB : OracleComp spec β) (pT : OracleComp spec τ) (cont : τ → β → OracleComp spec δ) :
    expectedCost h cost (pB >>= fun b' => pT >>= fun tr => cont tr b') =
      expectedCost h cost (pT >>= fun tr => pB >>= cont tr) := by
  simp only [expectedCost_bind, mul_add, tsum_add, PMF.tsum_mul_const]
  rw [add_left_comm]
  congr 2
  simp only [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  exact tsum_congr fun _ => tsum_congr fun _ => mul_left_comm _ _ _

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
  exact congrArg _ (tsum_evalWith_pi_coord h initC i fun c =>
    expectedCost h cost (coordCont i c))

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
