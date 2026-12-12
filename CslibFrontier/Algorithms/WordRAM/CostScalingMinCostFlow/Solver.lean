/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Optimality
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.WordRAM.ListOutput
import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Internal.WordRAMSolve
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.WordRAM.Turing.ListOutput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cost-scaling solver, Word-RAM program, and polynomial-time Turing transfer

Defines the executable Goldberg–Tarjan integer cost-scaling solver (`refinePhase`, `costScale`,
`CostFlowInstance.solve`, `CostFlowInstance.answerWords`) and the compiled standard-basis Word-RAM
program (`program`), proving:
* `isMinCost_of_scaled_one_optimal` and `exists_compSlackness_of_scaled_one_optimal`: exact
  optimality and complementary slackness at `ε = 1` via Klein's negative-cycle criterion
  ([Klein1967]; [Schrijver2003], Section 12.2).
* `relabel_count_le_three_mul_n` and `refinePhase_spec`: sharp `3(n - 1)` per-vertex relabeling
  bound and `O(n³)` nonsaturating-push bound for one `refine(ε)` phase.
* `costScale_spec`: whole-algorithm exact optimality, complementary slackness, and geometric-series
  potential bounds `|π v| ≤ 12 n (n + 1) C`.
* `CostFlowInstance.solve_eq_none_iff` and `CostFlowInstance.solve_some_isMinCost`: exact
  two-phase feasibility and optimality characterization for arbitrary `CostFlowInstance`.
* `program_spec` and `computesListInTime_costScalingMinCostFlow`: unconditional
  `O(n³ log(n(C + 1) + 2))` Word-RAM execution certificate on `Basis.standard`.
* `not_readsWidth_program`, `isRandFree_program`, and `turingComputableInPolyTime_costScaling`:
  width-independence, determinism, and multi-tape Turing-machine polynomial-time transfer.

## Implementation notes

* All internal loop invariants, Phase-I helpers, and Word-RAM subroutine proofs live under
  `Internal/` and are imported privately here so the public module interface stays compact.
* `CostFlowInstance.answerWords` is `@[expose]` and depends only on `CostFlowInstance.solve`,
  allowing downstream callers (such as `MaxFlow`) to inspect the serialized output format.
-/

public section

namespace Cslib.Algorithms.WordRAM.CostScalingMinCostFlow

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Lean.MaxFlow.CostNetwork
open Cslib.WordRAM
open Cslib.WordRAM.Signed
open Turing.MultiTapeTM

/-! ### Exact optimality and complementary slackness at `ε = 1` -/

section ScaledOptimality

variable {V : Type*} [Fintype V]

private theorem resCost_scaledNetwork (M : CostNetwork V ℤ) (a : ResArc V) :
    (scaledNetwork M).resCost a = ((Fintype.card V + 1 : ℕ) : ℤ) * M.resCost a := by
  rcases a with ⟨u, v, b⟩
  cases b <;> simp [CostNetwork.resCost, scaledNetwork]

private theorem walkCost_scaledNetwork (M : CostNetwork V ℤ) :
    ∀ arcs : List (ResArc V),
      (scaledNetwork M).walkCost arcs = ((Fintype.card V + 1 : ℕ) : ℤ) * M.walkCost arcs
  | [] => by simp [CostNetwork.walkCost]
  | a :: rs => by
    rw [CostNetwork.walkCost_cons, CostNetwork.walkCost_cons, resCost_scaledNetwork,
      walkCost_scaledNetwork M rs]
    ring

/-- **Exact optimality at `ε = 1` via Klein's negative-cycle theorem** ([Klein1967]):
if a feasible flow `f` is `1`-optimal for `scaledNetwork M`, then `f` has minimum cost on `M`. -/
theorem isMinCost_of_scaled_one_optimal {M : CostNetwork V ℤ} {f : M.Flow} {π : V → ℤ}
    (hopt : ∀ a : ResArc V, 0 < f.resCap a → -1 ≤ resReducedCost (scaledNetwork M) π a) :
    f.IsMinCost := by
  rw [CostNetwork.isMinCost_iff_not_exists_negCycle]
  rintro ⟨arcs, hc, hneg⟩
  have hlen : arcs.length ≤ Fintype.card V := by
    cases arcs with
    | nil => exact hc.elim
    | cons a rest => simpa [List.length_map] using hc.2.length_le_card
  have hlb : (arcs.length : ℤ) * (-1) ≤ (arcs.map (resReducedCost (scaledNetwork M) π)).sum := by
    classical
    have hnd := Flow.isResCycle_nodup hc
    rw [← List.sum_toFinset _ hnd]
    calc (arcs.length : ℤ) * (-1)
        = (arcs.toFinset.card : ℤ) * (-1) := by rw [List.toFinset_card_of_nodup hnd]
      _ = ∑ _ ∈ arcs.toFinset, (-1 : ℤ) := by simp
      _ ≤ ∑ a ∈ arcs.toFinset, resReducedCost (scaledNetwork M) π a :=
          Finset.sum_le_sum fun a ha =>
            hopt a (Flow.pos_resCap_of_mem_isResCycle hc (List.mem_toFinset.mp ha))
  rw [sum_resReducedCost_isResCycle (scaledNetwork M) π hc, walkCost_scaledNetwork,
    mul_neg_one] at hlb
  have hlen_z : (arcs.length : ℤ) ≤ (Fintype.card V : ℤ) := Int.ofNat_le.mpr hlen
  have hle_neg1 : M.walkCost arcs ≤ -1 := by omega
  have hmul : ((Fintype.card V + 1 : ℕ) : ℤ) * M.walkCost arcs ≤
      -((Fintype.card V + 1 : ℕ) : ℤ) := by
    nlinarith
  push_cast at hlb hmul
  omega

/-- **Complementary slackness at `ε = 1`** ([Schrijver2003], Section 12.2, Corollary 12.1a):
any feasible flow `1`-optimal for `scaledNetwork M` admits exact complementary-slackness
potentials on `M`. -/
theorem exists_compSlackness_of_scaled_one_optimal {M : CostNetwork V ℤ} {f : M.Flow} {π : V → ℤ}
    (hopt : ∀ a : ResArc V, 0 < f.resCap a → -1 ≤ resReducedCost (scaledNetwork M) π a) :
    ∃ πStar : V → ℤ, M.CompSlackness f πStar :=
  (CostNetwork.isMinCost_iff_exists_compSlackness f).mp (isMinCost_of_scaled_one_optimal hopt)

end ScaledOptimality

/-! ### Pure `refine(ε)`, `costScale`, and two-phase `CostFlowInstance.solve` -/

section PureSolver

/-- Execute one full Goldberg–Tarjan `refine(ε)` phase starting from pseudoflow `f₀` and
potentials `π₀`. -/
def refinePhase {n : ℕ} (M : CostNetwork (Fin n) ℤ) (ε : ℕ) (f₀ : Pseudoflow M) (π₀ : Fin n → ℤ) :
    RefineState M :=
  Internal.refineLoop M ε (3 * n * n * n + n + 1) (Internal.initRefineState M f₀ π₀)

/-- Sharp per-vertex relabeling bound: every vertex is relabeled at most `3 * (n - 1)` times
during `refinePhase M ε (ofFlow f₀) π₀` when `(f₀, π₀)` is `(2ε)`-optimal. -/
theorem relabel_count_le_three_mul_n {n : ℕ} {M : CostNetwork (Fin n) ℤ} {ε : ℕ} (hε : 0 < ε)
    {f₀ : M.Flow} {π₀ : Fin n → ℤ} (hopt : IsEpsOptimal M f₀ π₀ (2 * (ε : ℤ))) (v : Fin n) :
    (refinePhase M ε (ofFlow f₀) π₀).relCount v ≤ 3 * (n - 1) :=
  (Internal.refinePhase_inv hε hopt).1.relBound v

/-- Complete phase specification for `refinePhase M ε (ofFlow f₀) π₀`:
produces a feasible `ε`-optimal flow with valid admissible-DAG topological order, at most
`3 * n * (n - 1)` total relabels, at most `3 * n ^ 3` nonsaturating pushes, and per-vertex
potential decrease at most `3 * (n - 1) * ε`. -/
theorem refinePhase_spec {n : ℕ} {M : CostNetwork (Fin n) ℤ} {ε : ℕ} (hε : 0 < ε)
    {f₀ : M.Flow} {π₀ : Fin n → ℤ} (hopt : IsEpsOptimal M f₀ π₀ (2 * (ε : ℤ))) :
    (∀ v, (refinePhase M ε (ofFlow f₀) π₀).flow.excess v = 0) ∧
      (refinePhase M ε (ofFlow f₀) π₀).flow.IsEpsOptimal
        (refinePhase M ε (ofFlow f₀) π₀).pi (ε : ℤ) ∧
      AdmissibleOrdered (refinePhase M ε (ofFlow f₀) π₀).flow
        (refinePhase M ε (ofFlow f₀) π₀).pi (refinePhase M ε (ofFlow f₀) π₀).ord ∧
      (∑ v : Fin n, (refinePhase M ε (ofFlow f₀) π₀).relCount v) ≤ 3 * n * (n - 1) ∧
      (refinePhase M ε (ofFlow f₀) π₀).nonsatPushes ≤ 3 * n ^ 3 ∧
      (∀ v, 0 ≤ π₀ v - (refinePhase M ε (ofFlow f₀) π₀).pi v ∧
        π₀ v - (refinePhase M ε (ofFlow f₀) π₀).pi v ≤ (3 * (n - 1) : ℕ) * (ε : ℤ)) :=
  Internal.refinePhase_core_bounds hε hopt

/-- Executable Goldberg–Tarjan integer cost-scaling algorithm on `M` starting from a pseudoflow
`f₀` (interpreted on `scaledNetwork M`, which shares capacities and balances with `M`). -/
def costScale {n : ℕ} (M : CostNetwork (Fin n) ℤ) (f₀ : Pseudoflow M) :
    Pseudoflow (scaledNetwork M) × (Fin n → ℤ) :=
  Internal.costScaleLoop (scaledNetwork M) (Internal.maxScaledCost M).size (Internal.initScale M)
    ⟨f₀.toFun, f₀.le_cap⟩ (fun _ => 0)

/-- **Whole-algorithm correctness & geometric-series potential bound for `costScale`:**
produces an optimal feasible flow `f` on `M` certified by `1`-optimal scaled potentials `π`
satisfying `|π v| ≤ 12 * n * (n + 1) * C` and `|c̃_π a| ≤ (24 * n + 1) * (n + 1) * C`. -/
theorem costScale_spec {n : ℕ} {M : CostNetwork (Fin n) ℤ} {C : ℕ}
    (hC : ∀ u v, (M.cost u v).natAbs ≤ C) (f₀ : M.Flow) :
    ∃ f : M.Flow,
      f.toFun = (costScale M (ofFlow f₀)).fst.toFun ∧
      f.IsMinCost ∧
      (∃ πStar : Fin n → ℤ, M.CompSlackness f πStar) ∧
      (∀ a : ResArc (Fin n), 0 < f.resCap a →
        -1 ≤ resReducedCost (scaledNetwork M) (costScale M (ofFlow f₀)).snd a) ∧
      (∀ v, ((costScale M (ofFlow f₀)).snd v).natAbs ≤ 12 * n * (n + 1) * C) ∧
      (∀ a : ResArc (Fin n),
        (resReducedCost (scaledNetwork M) (costScale M (ofFlow f₀)).snd a).natAbs ≤
          (24 * n + 1) * (n + 1) * C) := by
  let Msc := scaledNetwork M
  let f₀Sc : Msc.Flow := ⟨f₀.toFun, f₀.le_cap, f₀.balance_eq⟩
  have hmax_le : Internal.maxScaledCost M ≤ (n + 1) * C := by
    unfold Internal.maxScaledCost
    refine Finset.sup_le fun p _ => ?_
    simp only [scaledNetwork, Fintype.card_fin, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left (n + 1) (hC p.fst p.snd)
  have hpow_le : 2 ^ (Internal.maxScaledCost M).size - 1 ≤ 2 * Internal.maxScaledCost M :=
    Internal.two_pow_size_sub_one_le (Internal.maxScaledCost M)
  have hinit_opt := Internal.isEpsOptimal_init_zero_pi M f₀Sc
  obtain ⟨hex, hopt1, hpi_rng⟩ :=
    Internal.costScaleLoop_spec (M := Msc) (Internal.maxScaledCost M).size f₀Sc (fun _ => 0)
      hinit_opt
  set res := costScale M (ofFlow f₀)
  have hres_eq : res =
      Internal.costScaleLoop Msc (Internal.maxScaledCost M).size
        (2 ^ (Internal.maxScaledCost M).size) (ofFlow f₀Sc) (fun _ => 0) := rfl
  rw [← hres_eq] at hex hopt1 hpi_rng
  let f : M.Flow :=
    { toFun := res.fst.toFun
      le_cap := res.fst.le_cap
      balance_eq := fun v => by
        have hv := hex v
        unfold Pseudoflow.excess at hv
        simp only [Msc, scaledNetwork] at hv
        omega }
  have h1opt_f : ∀ a : ResArc (Fin n), 0 < f.resCap a →
      -1 ≤ resReducedCost (scaledNetwork M) res.snd a := fun a ha => hopt1 a ha
  have hpi_abs : ∀ v, (res.snd v).natAbs ≤ 6 * n * (n + 1) * C := fun v => by
    obtain ⟨hlo, hhi⟩ := hpi_rng v
    simp only [zero_sub] at hlo hhi
    have hnonpos : res.snd v ≤ 0 := by omega
    have hnat : (res.snd v).natAbs ≤ 3 * (n - 1) * (2 ^ (Internal.maxScaledCost M).size - 1) := by
      have habs : ((res.snd v).natAbs : ℤ) = -res.snd v := Int.ofNat_natAbs_of_nonpos hnonpos
      have hcast : ((3 * (n - 1) * (2 ^ (Internal.maxScaledCost M).size - 1) : ℕ) : ℤ) =
          ((3 * (n - 1) : ℕ) : ℤ) * ((2 ^ (Internal.maxScaledCost M).size - 1 : ℕ) : ℤ) := by
        push_cast
        ring
      exact Int.ofNat_le.mp (by rw [habs, hcast]; exact hhi)
    calc (res.snd v).natAbs
        ≤ 3 * (n - 1) * (2 ^ (Internal.maxScaledCost M).size - 1) := hnat
      _ ≤ 3 * n * (2 * ((n + 1) * C)) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 6 * n * (n + 1) * C := by ring
  refine ⟨f, rfl, isMinCost_of_scaled_one_optimal h1opt_f,
    exists_compSlackness_of_scaled_one_optimal h1opt_f, h1opt_f,
    fun v => (hpi_abs v).trans (by nlinarith), fun a => ?_⟩
  have hrc_cost : ((scaledNetwork M).resCost a).natAbs ≤ (n + 1) * C := by
    rcases a with ⟨u, v, b⟩
    cases b
    · simp only [CostNetwork.resCost, Bool.false_eq_true, ↓reduceIte, Int.natAbs_neg]
      simp only [scaledNetwork, Fintype.card_fin, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul_left (n + 1) (hC v u)
    · simp only [CostNetwork.resCost, ↓reduceIte, scaledNetwork, Fintype.card_fin, Int.natAbs_mul,
        Int.natAbs_natCast]
      exact Nat.mul_le_mul_left (n + 1) (hC u v)
  have h1 := Int.natAbs_sub_le ((scaledNetwork M).resCost a + res.snd a.src) (res.snd a.dst)
  have h2 := Int.natAbs_add_le ((scaledNetwork M).resCost a) (res.snd a.src)
  have hps := hpi_abs a.src
  have hpd := hpi_abs a.dst
  unfold resReducedCost
  nlinarith

/-- Complete two-phase executable solver on `inst : CostFlowInstance`: returns `none` if infeasible
and `some (f, π)` (optimal flow matrix and `1`-optimal scaled potentials) if feasible. -/
def CostFlowInstance.solve (inst : CostFlowInstance) :
    Option ((Fin inst.n → Fin inst.n → ℕ) × (Fin inst.n → ℤ)) :=
  if hn : inst.n = 0 then
    some (fun u _ => Fin.elim0 (hn ▸ u), fun u => Fin.elim0 (hn ▸ u))
  else if Internal.balanceCheck inst then
    let M₁ := Internal.phase1Network inst
    let fz : Pseudoflow M₁ := ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _⟩
    let res₁ := costScale M₁ fz
    if decide (Internal.Phase1Saturated inst res₁.fst.toFun) then
      let res₂ := costScale inst.toCostNetwork
        (Internal.restrictPhase1Pseudoflow inst ⟨res₁.fst.toFun, res₁.fst.le_cap⟩)
      some (res₂.fst.toFun, res₂.snd)
    else none
  else none

/-- Encoded Word-RAM output list: `[]` when infeasible, or
`1 :: flattenFlow ++ encodedScaledPotentials` (length `1 + n² + n`) when feasible. -/
@[expose] def CostFlowInstance.answerWords (inst : CostFlowInstance) : List ℕ :=
  match inst.solve with
  | none => []
  | some res =>
    1 :: (((List.finRange inst.n).flatMap fun u =>
            (List.finRange inst.n).map fun v => res.fst u v) ++
          ((List.finRange inst.n).map fun v => Signed.encode (res.snd v)))

theorem CostFlowInstance.solve_eq_none_iff (inst : CostFlowInstance) :
    inst.solve = none ↔ ¬ Nonempty inst.toCostNetwork.Flow := by
  unfold CostFlowInstance.solve
  by_cases hn : inst.n = 0
  · simp only [hn, ↓reduceDIte, reduceCtorEq, false_iff, not_not]
    exact ⟨⟨fun u _ => Fin.elim0 (hn ▸ u), fun u _ => Fin.elim0 (hn ▸ u),
      fun v => Fin.elim0 (hn ▸ v)⟩⟩
  · simp only [hn, ↓reduceDIte]
    by_cases hbc : Internal.balanceCheck inst = true
    · simp only [hbc, ↓reduceIte]
      let M₁ := Internal.phase1Network inst
      let fz : M₁.Flow := CostNetwork.Flow.zero M₁ fun _ => rfl
      have hfz : ofFlow fz = ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _⟩ := rfl
      obtain ⟨g, hgeq, hgmin, _, _, _, _⟩ := costScale_spec (Internal.phase1_cost_le_one inst) fz
      rw [hfz] at hgeq
      split_ifs with hsat
      · simp only [false_iff, not_not]
        have hsat' := of_decide_eq_true hsat
        exact ⟨Internal.restrictPhase1Flow inst g (hgeq.symm ▸ hsat')⟩
      · simp only [true_iff]
        rintro ⟨f⟩
        have hg_sat := Internal.phase1_saturated_of_feasible_minCost inst g hgmin f
        exact hsat (decide_eq_true (hgeq ▸ hg_sat))
    · simp only [hbc, Bool.false_eq_true, ↓reduceIte, true_iff]
      rintro ⟨f⟩
      exact hbc (Internal.balanceCheck_of_flow inst f)

theorem CostFlowInstance.solve_some_isMinCost {inst : CostFlowInstance}
    {res : (Fin inst.n → Fin inst.n → ℕ) × (Fin inst.n → ℤ)} (h : inst.solve = some res) :
    ∃ f : inst.toCostNetwork.Flow,
      f.toFun = res.fst ∧ f.IsMinCost ∧
      (∃ πStar : Fin inst.n → ℤ, inst.toCostNetwork.CompSlackness f πStar) ∧
      ∀ a : ResArc (Fin inst.n), 0 < f.resCap a →
        -1 ≤ resReducedCost (scaledNetwork inst.toCostNetwork) res.snd a := by
  unfold CostFlowInstance.solve at h
  by_cases hn : inst.n = 0
  · simp only [hn, ↓reduceDIte, Option.some.injEq] at h
    subst h
    refine ⟨⟨fun u _ => Fin.elim0 (hn ▸ u), fun u _ => Fin.elim0 (hn ▸ u),
      fun v => Fin.elim0 (hn ▸ v)⟩, rfl, fun g => ?_, ⟨fun v => Fin.elim0 (hn ▸ v),
      fun u _ => Fin.elim0 (hn ▸ u), fun u _ => Fin.elim0 (hn ▸ u)⟩,
      fun a _ => Fin.elim0 (hn ▸ a.src)⟩
    have h0 : ∀ x : inst.toCostNetwork.Flow, x.totalCost = 0 := fun x =>
      Finset.sum_eq_zero fun u _ => Fin.elim0 (hn ▸ u)
    rw [h0, h0]
  · simp only [hn, ↓reduceDIte] at h
    by_cases hbc : Internal.balanceCheck inst = true
    · simp only [hbc, ↓reduceIte] at h
      let M₁ := Internal.phase1Network inst
      let fz : M₁.Flow := CostNetwork.Flow.zero M₁ fun _ => rfl
      have hfz : ofFlow fz = ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _⟩ := rfl
      obtain ⟨g, hgeq, _, _, _, _, _⟩ := costScale_spec (Internal.phase1_cost_le_one inst) fz
      rw [hfz] at hgeq
      split_ifs at h with hsat
      · obtain ⟨rfl⟩ := Option.some.inj h
        have hsat' := of_decide_eq_true hsat
        let f₀ : inst.toCostNetwork.Flow :=
          Internal.restrictPhase1Flow inst g (hgeq.symm ▸ hsat')
        have hf₀_eq :
            Internal.restrictPhase1Pseudoflow inst
              ⟨(costScale M₁ ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _⟩).fst.toFun,
               (costScale M₁ ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _⟩).fst.le_cap⟩ = ofFlow f₀ := by
          apply Internal.pseudoflow_ext
          funext u v
          exact (congrFun (congrFun hgeq u.castSucc) v.castSucc).symm
        obtain ⟨f, hfeq, hfmin, hfcs, h1opt, _, _⟩ :=
          costScale_spec inst.cost_natAbs_le_maxAbsCost f₀
        refine ⟨f, ?_, hfmin, hfcs, ?_⟩
        · change f.toFun = (costScale inst.toCostNetwork _).fst.toFun
          rw [hf₀_eq, hfeq]
        · intro a ha
          change -1 ≤ resReducedCost (scaledNetwork inst.toCostNetwork)
            (costScale inst.toCostNetwork _).snd a
          rw [hf₀_eq]
          exact h1opt a ha
    · simp [hbc] at h

end PureSolver

/-! ### Compiled Word-RAM program and Turing-machine polynomial-time transfer -/

section WordRAMProgram

/-- Fixed deterministic standard-basis Word-RAM program solving minimum-cost flow. -/
def program : Program .standard 38 :=
  Internal.solver.program Internal.outBase

private theorem answerWords_eq_solveNonZeroOutput {inst : CostFlowInstance} (hn : 0 < inst.n) :
    inst.answerWords = Internal.solveNonZeroOutput inst := by
  have hne : inst.n ≠ 0 := Nat.ne_of_gt hn
  unfold CostFlowInstance.answerWords CostFlowInstance.solve Internal.solveNonZeroOutput costScale
  simp only [hne, ↓reduceDIte]
  cases hbc : Internal.balanceCheck inst
  · simp
  · simp only [↓reduceIte]
    split_ifs <;> rfl

/-- **`O(n³ log(n(C + 1) + 2))` Word-RAM execution certificate (`ExecutesList`).** -/
theorem program_spec (inst : CostFlowInstance) {w : ℕ}
    (hw : Fits w inst.wordBound) (hin : InputFits w inst.encode) :
    ∃ steps ≤ mcfTime inst.n inst.maxAbsCost,
      ExecutesList w program (.init inst.encode) inst.answerWords steps := by
  obtain ⟨x₁, hx₁_ex, hx₁_c⟩ := Internal.setupCode_spec inst hw
  have hsol : ∃ y, ExecWithin w Internal.solver (.init inst.encode) y
      (4000 * (inst.n + 1) ^ 3 * (Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) + 1) +
        500 * (inst.n + 1) ^ 3 + 25) ∧
      Internal.CtxInv inst y ∧ outputList y.mem (y.regs Internal.outBase) = inst.answerWords := by
    rcases Nat.eq_zero_or_pos inst.n with hn0 | hn_pos
    · obtain ⟨y, hy_ex, hy_c, hy_out⟩ := Internal.zeroNOutCode_spec inst hw hx₁_c
      have hbr := ExecWithin.branch_pos (cond := .eq Internal.rNOrig Internal.cZero)
        (neg := Internal.solveNonZeroCode)
        (by simp [Cond.holds_eq, hx₁_c.hrNOrig, hx₁_c.hcZero, hn0]) hy_ex
      have hans0 : inst.answerWords = [1] := by
        unfold CostFlowInstance.answerWords CostFlowInstance.solve
        simp [hn0]
      exact ⟨y, (hx₁_ex.seq hbr).mono (by omega), hy_c, hy_out.trans hans0.symm⟩
    · obtain ⟨y, hy_ex, hy_c, hy_out⟩ := Internal.solveNonZeroCode_spec inst hw hin hn_pos hx₁_c
      have hbr := ExecWithin.branch_neg (cond := .eq Internal.rNOrig Internal.cZero)
        (pos := Internal.zeroNOutCode)
        (by
          simp only [Cond.holds_eq, hx₁_c.hrNOrig, hx₁_c.hcZero]
          omega) hy_ex
      exact ⟨y, (hx₁_ex.seq hbr).mono (by omega), hy_c,
        hy_out.trans (answerWords_eq_solveNonZeroOutput hn_pos).symm⟩
  obtain ⟨y, ⟨steps, hsteps, hex⟩, hy_c, hy_out⟩ := hsol
  have hlen_ans : inst.answerWords.length ≤ 1 + inst.n * inst.n + inst.n := by
    unfold CostFlowInstance.answerWords
    cases inst.solve with
    | none => simp
    | some res =>
      simp only [List.length_cons, List.length_append, Internal.flatMap_finRange_length,
        List.length_map, List.length_finRange]
      omega
  have hfit :
      Fits w (y.regs Internal.outBase + (outputList y.mem (y.regs Internal.outBase)).length) := by
    rw [hy_out, hy_c.houtBase]
    exact Internal.fits_outAddr_add hw (by omega)
  have hexL : ExecutesList w program (.init inst.encode) inst.answerWords (steps + 1) := by
    have h := hex.executesList Internal.outBase hfit
    rw [hy_out] at h
    exact h
  have hle_mcf : steps + 1 ≤ mcfTime inst.n inst.maxAbsCost := by
    unfold mcfTime
    have hcub : 1 ≤ (inst.n + 1) ^ 3 := Nat.one_le_pow 3 _ (Nat.succ_pos _)
    have h4k : 4000 * (inst.n + 1) ^ 3 *
          (Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) + 1) ≤
        50000 * (inst.n + 1) ^ 3 *
          (Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) + 1) := by
      gcongr
      decide
    omega
  exact ⟨steps + 1, hle_mcf, hexL⟩

/-- Fixed-program `Program.ComputesListInTime` certificate for deterministic integer cost-scaling
minimum-cost flow on `Basis.standard`. -/
theorem computesListInTime_costScalingMinCostFlow :
    program.ComputesListInTime (fun _ inst => inst.encode)
      (fun inst _ => mcfTime inst.n inst.maxAbsCost)
      (fun inst w => Fits w inst.wordBound)
      CostFlowInstance.answerWords := by
  intro inst w hw hin
  obtain ⟨steps, hle, hex⟩ := program_spec inst hw hin
  exact ⟨steps, hex, hle⟩

/-- `program` does not inspect the word width (`width%`). -/
theorem not_readsWidth_program : ¬ program.ReadsWidth := by
  apply Code.not_readsWidth_program
  decide +kernel

/-- `program` is deterministic (`rand`-free). -/
theorem isRandFree_program : program.IsRandFree := by
  rw [program, Code.isRandFree_program]
  decide +kernel

private theorem mem_encode_cap (inst : CostFlowInstance) (u v : Fin inst.n) :
    inst.cap u v ∈ inst.encode := by
  unfold CostFlowInstance.encode
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  apply List.mem_append_left
  exact List.mem_flatMap.mpr
    ⟨u, List.mem_finRange u, List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩⟩

private theorem mem_encode_cost (inst : CostFlowInstance) (u v : Fin inst.n) :
    Signed.encode (inst.cost u v) ∈ inst.encode := by
  unfold CostFlowInstance.encode
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_flatMap.mpr
    ⟨u, List.mem_finRange u, List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩⟩

private theorem val_lt_two_pow_encLen {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    x < 2 ^ (encList encNat l).length := by
  have hsum :=
    (List.le_sum_of_mem (List.mem_map_of_mem (f := fun v => (encNat v).length) hx)).trans
      (sum_length_le_length_encList encNat l)
  have hsize : x.size ≤ (encList encNat l).length := by
    simpa only [encNat_apply, ← Nat.size_eq_bits_len] using hsum
  exact lt_of_lt_of_le (Nat.lt_size_self x) (Nat.pow_le_pow_right (by decide) hsize)

private theorem length_answerWords_le (inst : CostFlowInstance) :
    inst.answerWords.length ≤ 1 + inst.n * inst.n + inst.n := by
  unfold CostFlowInstance.answerWords
  cases inst.solve with
  | none => simp
  | some res =>
    simp only [List.length_cons, List.length_append, Internal.flatMap_finRange_length,
      List.length_map, List.length_finRange]
    omega

private theorem wordBound_lt_two_pow_encLen (inst : CostFlowInstance) :
    inst.wordBound < 2 ^ (3 * (encCostFlowInstance inst).length + 16) := by
  set L := (encCostFlowInstance inst).length
  set P := 2 ^ L
  have hlen : 1 + 2 * inst.n * inst.n + inst.n ≤ L := by
    rw [← inst.length_encode]
    exact length_le_length_encList encNat inst.encode
  have hn_le : inst.n ≤ L := by omega
  have h2pos : 1 ≤ P := Nat.one_le_two_pow
  have hn2 : inst.n ≤ P := hn_le.trans Nat.lt_two_pow_self.le
  have hU : inst.maxCap ≤ P :=
    Finset.sup_le fun p _ => (val_lt_two_pow_encLen (mem_encode_cap inst p.fst p.snd)).le
  have hC : inst.maxAbsCost ≤ P :=
    Finset.sup_le fun p _ => by
      have h1 : Signed.encode (inst.cost p.fst p.snd) < P :=
        val_lt_two_pow_encLen (mem_encode_cost inst p.fst p.snd)
      have h2 : (inst.cost p.fst p.snd).natAbs ≤ Signed.encode (inst.cost p.fst p.snd) := by
        unfold Signed.encode
        split_ifs <;> omega
      omega
  have ht1 : 8 * (24 * inst.n + 2) * (inst.n + 2) * (inst.maxAbsCost + 2) ≤
      8 * (26 * P) * (3 * P) * (3 * P) := by gcongr <;> omega
  have ht2 : 16 * (inst.n + 1) ^ 2 * (inst.maxCap + 2) ≤ 16 * (2 * P) ^ 2 * (3 * P) := by
    gcongr <;> omega
  have hpow : 2 ^ (3 * L + 16) = 65536 * P ^ 3 := by
    rw [pow_add, pow_mul']
    ring
  have hP3 : 1 ≤ P ^ 3 := Nat.one_le_pow 3 P h2pos
  unfold CostFlowInstance.wordBound
  rw [hpow]
  nlinarith only [ht1, ht2, hP3]

private theorem log_cost_le_encLen (inst : CostFlowInstance) :
    Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) ≤
      2 * (encCostFlowInstance inst).length + 3 := by
  set L := (encCostFlowInstance inst).length
  have hlen : 1 + 2 * inst.n * inst.n + inst.n ≤ L := by
    rw [← inst.length_encode]
    exact length_le_length_encList encNat inst.encode
  have hn : inst.n ≤ L := by omega
  have hC : inst.maxAbsCost ≤ 2 ^ L :=
    Finset.sup_le fun p _ => by
      have h1 : Signed.encode (inst.cost p.fst p.snd) < 2 ^ L :=
        val_lt_two_pow_encLen (mem_encode_cost inst p.fst p.snd)
      have h2 : (inst.cost p.fst p.snd).natAbs ≤ Signed.encode (inst.cost p.fst p.snd) := by
        unfold Signed.encode
        split_ifs <;> omega
      omega
  have hL1 : 1 ≤ L := by omega
  have h2ge2 : 2 ≤ 2 ^ L := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hL1
  have hn2 : inst.n ≤ 2 ^ L := hn.trans Nat.lt_two_pow_self.le
  have harg : (inst.n + 1) * (inst.maxAbsCost + 1) + 2 < 2 ^ (2 * L + 3) := by
    have hmul : (inst.n + 1) * (inst.maxAbsCost + 1) ≤ (2 * 2 ^ L) * (2 * 2 ^ L) := by
      gcongr <;> omega
    have hpow : 2 ^ (2 * L + 3) = 8 * (2 ^ L * 2 ^ L) := by
      rw [pow_add, two_mul, pow_add]
      ring
    rw [hpow]
    nlinarith only [hmul, h2ge2]
  exact (Nat.log_lt_of_lt_pow (by omega) harg).le

/-- **Unconditional multi-tape Turing-machine polynomial-time transfer:**
minimum-cost flow (`CostFlowInstance.answerWords`) is computable in polynomial time on a
deterministic multi-tape Turing machine via `WordRAM.Turing.ListOutput`. -/
theorem turingComputableInPolyTime_costScaling :
    Turing.MultiTapeTM.ComputableInPolyTime CostFlowInstance.answerWords
      encCostFlowInstance (encList encNat) := by
  let L : CostFlowInstance → ℕ := fun inst => (encCostFlowInstance inst).length
  have hn_le : ∀ inst : CostFlowInstance, inst.n ≤ L inst := fun inst => by
    have hlen : 1 + 2 * inst.n * inst.n + inst.n ≤ L inst := by
      rw [← inst.length_encode]
      exact length_le_length_encList encNat inst.encode
    omega
  obtain ⟨width, hwidth_tm, hwidth_ge⟩ := exists_unary_majorant
    (show PolyBounded L (fun inst => 3 * L inst + 16) by growth_poly)
  have hallowed : ∀ inst : CostFlowInstance, Fits (width inst) inst.wordBound := fun inst =>
    lt_of_lt_of_le (wordBound_lt_two_pow_encLen inst)
      (Nat.pow_le_pow_right (by decide) (hwidth_ge inst))
  have hfits : ∀ inst : CostFlowInstance, InputFits (width inst) inst.encode := fun inst =>
    inputFits_of_length_encList_le (by
      have hge : 3 * (encList encNat inst.encode).length + 16 ≤ width inst := hwidth_ge inst
      omega)
  have hencode : Turing.MultiTapeTM.ComputableInPolyTime CostFlowInstance.encode
      encCostFlowInstance (encList encNat) :=
    (Turing.MultiTapeTM.ComputableInPolyTime.id' (encIn := encCostFlowInstance)).of_enc_eq
      fun _ => rfl
  have htime : PolyBounded L (fun inst => mcfTime inst.n inst.maxAbsCost) := by
    unfold mcfTime
    growth_poly [hn_le, log_cost_le_encLen]
  have hlen : PolyBounded L (fun inst => inst.answerWords.length) := by
    growth_poly [length_answerWords_le, hn_le]
  exact computesListInTime_costScalingMinCostFlow.turingComputableInPolyTime_of_width
    Cslib.WordRAM.checkedOp_polyTime hwidth_tm hallowed hfits hencode htime hlen

end WordRAMProgram

end Cslib.Algorithms.WordRAM.CostScalingMinCostFlow
