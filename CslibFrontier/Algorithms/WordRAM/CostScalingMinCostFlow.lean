/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Encoding.Basic
public import CslibFrontier.Algorithms.Lean.MaxFlow.MinCostFlow
public import CslibFrontier.Algorithms.WordRAM.PushRelabel
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Signed.Encoding
import CslibFrontier.Computability.GenericRAM.Signed.Fits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.WordRAM.Allocation
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.Signed.Comparison
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.Turing.ListOutput
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Integer Cost-Scaling Minimum-Cost Flow on the Word RAM

Formalizes the Goldberg–Tarjan (1990) deterministic integer cost-scaling algorithm for minimum-cost
integral network flows on the canonical standard-basis word RAM (`Cslib.WordRAM.Basis.standard`),
proving an unconditional `O(n³ log(n(C + 1) + 2))` instruction bound (`Program.ComputesListInTime`),
polynomial-time multi-tape Turing-machine computability (`Turing.MultiTapeTM.ComputableInPolyTime`),
and an `O(n³ log(n + 2))` maximum-flow specialization.

## Model and algorithm

* **Exact integer cost scaling:** given a `CostFlowInstance` on `Fin n` with capacities `cap`,
  integer costs `cost` (maximum magnitude `C`), and integer vertex supply balances `balance`, arc
  costs are scaled by `n + 1` (`c̃ u v = (n + 1) * cost u v`) so that `1`-optimality with respect
  to `c̃` eliminates all negative-cost simple residual cycles and implies exact optimality by
  Klein's theorem ([Klein1967]; [Schrijver2003], Chapter 12).
* **Antiparallel arcs and self-loops:** matching `Cslib.Algorithms.Lean.MaxFlow.CostNetwork` and
  `ResArc`, antiparallel arcs `(u, v)` and `(v, u)` may carry independent costs and self-loops
  `(v, v)` are supported directly; each vertex scans `2 * n` residual arc slots (`0 .. n - 1`
  forward, `n .. 2 * n - 1` backward).
* **Relabel-to-front `refine(ε)` phase:** saturates all negative-reduced-cost residual arcs to form
  a `0`-optimal pseudoflow, then discharges active vertices (`excess u > 0`) along admissible arcs
  (`-ε ≤ c̃_π < 0`) and relabels `π u ↦ π u - ε` with move-to-front updates on a topological order
  of the admissible DAG. Path telescoping against the previous `(2ε)`-optimal flow yields the sharp
  bound of at most `3 * (n - 1)` relabels per vertex per phase (`relabel_count_le_three_mul_n`), at
  most `3 * n * (n - 1)` relabels and `3 * n ^ 3` nonsaturating pushes per phase.
* **Geometric-series word bound:** summing potential drops over halving power-of-two scales yields
  `|π v| ≤ 12 * n * (n + 1) * C` and `|c̃_π a| ≤ (24 * n + 1) * (n + 1) * C`. Every address,
  flow, excess, scaled potential, and `Signed.add`/`subtract` two-bit headroom fits below
  `CostFlowInstance.wordBound`.
* **Strongly polynomial arc fixing:** proves exact price-fixing above `(n - 1) * ε` (with a sharp
  `n`-cycle equality boundary witness) and cross-phase persistence at `≥ 2 * n * ε` (Tardos 1985;
  Goldberg and Tarjan 1990).
* **Phase-I feasibility and max-flow specialization:** Phase I uses the same integer cost-scaling
  engine on an `(n + 1)`-vertex unit-cost auxiliary circulation network (`C = 1`) to find a
  feasible initial flow or certify infeasibility in `O(n³ log(n + 2))` instructions. Specializing
  to an `s`–`t` network via a unit-cost return path through an auxiliary vertex yields exact
  maximum flow in `O(n³ log(n + 2))` instructions.

## Main definitions

* `Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.CostFlowInstance`,
  `CostFlowInstance.toCostNetwork`, `CostFlowInstance.encode`, `CostFlowInstance.wordBound`,
  `encCostFlowInstance`: problem instances and encodings.
* `Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.scaledNetwork`, `reducedCost`, `resReducedCost`,
  `IsEpsOptimal`, `PriceFixed`: scaled costs, `ε`-optimality, and arc fixing.
* `Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.Pseudoflow`, `Pseudoflow.IsAdmissible`,
  `AdmissibleOrdered`, `RefineState`, `refinePhase`, `costScale`, `CostFlowInstance.solve`,
  `CostFlowInstance.answerWords`: pure executable Goldberg–Tarjan integer cost-scaling algorithm.
* `Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.program`, `mcfTime`: standard-basis Word-RAM
  implementation and instruction budget.
* `Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.ofMaxFlowInstance`: max-flow reduction.

## Main results

* `Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.isMinCost_of_scaled_one_optimal`,
  `exists_compSlackness_of_scaled_one_optimal`: exact optimality and complementary slackness at
  `ε = 1` via Klein's negative-cycle criterion.
* `Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.priceFixed_of_abs_reducedCost_gt`,
  `epsOptimal_agree_of_abs_reducedCost_ge`, `sharpCycle_boundary_witness`: exact strongly
  polynomial arc-fixing theorems and sharp `n`-cycle boundary witness.
* `Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.relabel_count_le_three_mul_n`,
  `refinePhase_spec`, `costScale_spec`, `CostFlowInstance.solve_eq_none_iff`,
  `CostFlowInstance.solve_some_isMinCost`: per-phase and whole-algorithm correctness, relabeling,
  push, and geometric-series potential bounds.
* `Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.program_spec`,
  `computesListInTime_costScalingMinCostFlow`, `not_readsWidth_program`, `isRandFree_program`:
  deterministic width-independent `O(n³ log(n(C + 1) + 2))` Word-RAM certificate.
* `Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.turingComputableInPolyTime_costScaling`:
  unconditional multi-tape Turing-machine polynomial-time transfer.
* `Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.maxFlow_of_costScaling`:
  exact `O(n³ log(n + 2))` deterministic Word-RAM maximum-flow specialization.

## References

* [M. Klein, *A Primal Method for Minimal Cost Flows with Applications to the Assignment and
  Transportation Problems*][Klein1967]
* [A. V. Goldberg and R. E. Tarjan,
  *A New Approach to the Maximum-Flow Problem*][GoldbergTarjan1988]
* [A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*][Schrijver2003]
* [S. A. Cook and R. A. Reckhow, *Time bounded random access machines*][CookReckhow1973]
* [É. Tardos,
  *A Strongly Polynomial Minimum Cost Circulation Algorithm*][Tardos1985]
* [A. V. Goldberg and R. E. Tarjan,
  *Finding Minimum-Cost Circulations by Successive Approximation*][GoldbergTarjan1990]
-/

public section

namespace Cslib.Algorithms.WordRAM.CostScalingMinCostFlow

open Cslib.WordRAM
open Cslib.WordRAM.Signed
open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Lean.MaxFlow.CostNetwork
open Turing.MultiTapeTM

/-! ### Problem instances, encodings, and word-size envelope -/

/-- An integral minimum-cost flow instance on `Fin n` with nonnegative capacities `cap`,
integer arc costs `cost`, and integer vertex supply balances `balance`. -/
structure CostFlowInstance where
  /-- Number of vertices. -/
  n : ℕ
  /-- Nonnegative integral arc capacity matrix. -/
  cap : Fin n → Fin n → ℕ
  /-- Integral per-unit arc cost matrix. -/
  cost : Fin n → Fin n → ℤ
  /-- Required net vertex outflow (`balance v > 0` supply, `balance v < 0` demand). -/
  balance : Fin n → ℤ

namespace CostFlowInstance

/-- The underlying `CostNetwork (Fin inst.n) ℤ`. -/
@[expose] def toCostNetwork (inst : CostFlowInstance) : CostNetwork (Fin inst.n) ℤ where
  cap := inst.cap
  cost := inst.cost
  balance := inst.balance

/-- Maximum single-arc capacity `U` in `inst`. -/
@[expose] def maxCap (inst : CostFlowInstance) : ℕ :=
  Finset.univ.sup fun p : Fin inst.n × Fin inst.n => inst.cap p.fst p.snd

/-- Maximum absolute arc cost `C` in `inst`. -/
@[expose] def maxAbsCost (inst : CostFlowInstance) : ℕ :=
  Finset.univ.sup fun p : Fin inst.n × Fin inst.n => (inst.cost p.fst p.snd).natAbs

/-- Word-RAM input encoding: `n`, flattened `cap` (`n²` words), flattened signed-encoded `cost`
(`n²` words), and signed-encoded `balance` (`n` words), of length `1 + 2 * n * n + n`. -/
@[expose] def encode (inst : CostFlowInstance) : List ℕ :=
  inst.n ::
    (((List.finRange inst.n).flatMap fun u => (List.finRange inst.n).map fun v => inst.cap u v) ++
     ((List.finRange inst.n).flatMap fun u =>
        (List.finRange inst.n).map fun v => Signed.encode (inst.cost u v)) ++
     ((List.finRange inst.n).map fun v => Signed.encode (inst.balance v)))

/-- Exact word-size envelope covering all workspace addresses, capacities, excesses,
scaled costs, geometric-series potentials, and two-bit `Signed.add`/`subtract` headroom. -/
@[expose] def wordBound (inst : CostFlowInstance) : ℕ :=
  8 * (24 * inst.n + 2) * (inst.n + 2) * (inst.maxAbsCost + 2) +
    16 * (inst.n + 1) ^ 2 * (inst.maxCap + 2) + 32

private theorem flatMap_finRange_length {α : Type*} (n : ℕ) (f : Fin n → Fin n → α) :
    ((List.finRange n).flatMap fun u => (List.finRange n).map fun v => f u v).length = n * n := by
  simp [List.length_flatMap, List.map_const', List.sum_replicate]

private theorem getElem_flatMap_finRange {α : Type*} {n : ℕ} (f : Fin n → Fin n → α)
    (u v : Fin n)
    (h : u.val * n + v.val <
      ((List.finRange n).flatMap fun a => (List.finRange n).map (f a)).length) :
    ((List.finRange n).flatMap fun a => (List.finRange n).map (f a))[u.val * n + v.val]'h =
      f u v := by
  have hget := List.getD_flatMap_ofFn f (f u v) u v
  simp only [List.ofFn_eq_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h,
    Option.getD_some] at hget
  exact hget

theorem cap_le_maxCap (inst : CostFlowInstance) (u v : Fin inst.n) :
    inst.cap u v ≤ inst.maxCap :=
  Finset.le_sup (f := fun p : Fin inst.n × Fin inst.n => inst.cap p.fst p.snd)
    (Finset.mem_univ (u, v))

theorem cost_natAbs_le_maxAbsCost (inst : CostFlowInstance) (u v : Fin inst.n) :
    (inst.cost u v).natAbs ≤ inst.maxAbsCost :=
  Finset.le_sup (f := fun p : Fin inst.n × Fin inst.n => (inst.cost p.fst p.snd).natAbs)
    (Finset.mem_univ (u, v))

theorem length_encode (inst : CostFlowInstance) :
    inst.encode.length = 1 + 2 * inst.n * inst.n + inst.n := by
  simp only [encode, List.length_cons, List.length_append, flatMap_finRange_length,
    List.length_map, List.length_finRange]
  ring

theorem encode_injective : Function.Injective encode := by
  intro a b h
  rcases a with ⟨na, capa, costa, bala⟩
  rcases b with ⟨nb, capb, costb, balb⟩
  simp only [encode, List.cons.injEq] at h
  rcases h with ⟨rfl, hrest⟩
  have hlen1 :
      ((List.finRange na).flatMap fun u => (List.finRange na).map fun v => capa u v).length =
      ((List.finRange na).flatMap fun u => (List.finRange na).map fun v => capb u v).length := by
    simp
  have hlen12 :
      (((List.finRange na).flatMap fun u => (List.finRange na).map fun v => capa u v) ++
       ((List.finRange na).flatMap fun u =>
          (List.finRange na).map fun v => Signed.encode (costa u v))).length =
      (((List.finRange na).flatMap fun u => (List.finRange na).map fun v => capb u v) ++
       ((List.finRange na).flatMap fun u =>
          (List.finRange na).map fun v => Signed.encode (costb u v))).length := by
    simp
  obtain ⟨h12, hbal⟩ := List.append_inj hrest hlen12
  obtain ⟨hcap, hcost⟩ := List.append_inj h12 hlen1
  have hcap_eq : capa = capb := by
    funext u v
    have hlt : u.val * na + v.val < na * na := List.mul_add_lt_sq u.isLt v.isLt
    have ha := getElem_flatMap_finRange capa u v (by simpa [flatMap_finRange_length] using hlt)
    have hb := getElem_flatMap_finRange capb u v (by simpa [flatMap_finRange_length] using hlt)
    rw [← ha, ← hb]
    simp only [hcap]
  have hcost_eq : costa = costb := by
    funext u v
    have hlt : u.val * na + v.val < na * na := List.mul_add_lt_sq u.isLt v.isLt
    have ha := getElem_flatMap_finRange (fun x y => Signed.encode (costa x y)) u v
      (by simpa [flatMap_finRange_length] using hlt)
    have hb := getElem_flatMap_finRange (fun x y => Signed.encode (costb x y)) u v
      (by simpa [flatMap_finRange_length] using hlt)
    apply Signed.encode_injective
    rw [← ha, ← hb]
    simp only [hcost]
  have hbal_eq : bala = balb := by
    funext v
    have hget := congrArg (fun l : List ℕ => l[v.val]?) hbal
    rw [List.getElem?_map, List.getElem?_map,
      List.getElem?_eq_getElem (by simp [v.isLt] : v.val < (List.finRange na).length),
      List.getElem_finRange] at hget
    simp only [Option.map_some, Option.some.injEq] at hget
    exact Signed.encode_injective hget
  subst hcap_eq hcost_eq hbal_eq
  rfl

end CostFlowInstance

/-- Binary bit-string encoding of `CostFlowInstance` via `encList encNat ∘ encode`. -/
@[expose] noncomputable def encCostFlowInstance : CostFlowInstance ↪ List Bool :=
  ⟨fun inst => encList encNat inst.encode,
    (encList encNat).injective.comp CostFlowInstance.encode_injective⟩

@[simp] theorem encCostFlowInstance_apply (inst : CostFlowInstance) :
    encCostFlowInstance inst = encList encNat inst.encode :=
  rfl

/-! ### Scaled costs, `ε`-optimality, and exact optimality at `ε = 1` -/

section Optimality

variable {V : Type*}

/-- Scale every arc cost of `M` by `Fintype.card V + 1`. -/
@[expose] def scaledNetwork [Fintype V] (M : CostNetwork V ℤ) : CostNetwork V ℤ where
  cap := M.cap
  cost u v := ((Fintype.card V + 1 : ℕ) : ℤ) * M.cost u v
  balance := M.balance

/-- Reduced cost `M.cost u v + π u - π v` of directed arc `(u, v)`. -/
@[expose] def reducedCost (M : CostNetwork V ℤ) (π : V → ℤ) (u v : V) : ℤ :=
  M.cost u v + π u - π v

/-- Reduced cost `M.resCost a + π a.src - π a.dst` of a residual arc `a`. -/
@[expose] def resReducedCost (M : CostNetwork V ℤ) (π : V → ℤ) (a : ResArc V) : ℤ :=
  M.resCost a + π a.src - π a.dst

/-- A feasible flow `f` is `ε`-optimal with respect to potentials `π` if every positive-capacity
residual arc has reduced cost at least `-ε`. -/
@[expose] def IsEpsOptimal [Fintype V] (M : CostNetwork V ℤ) (f : M.Flow) (π : V → ℤ)
    (ε : ℤ) : Prop :=
  ∀ a : ResArc V, 0 < f.resCap a → -ε ≤ resReducedCost M π a

private theorem resCost_scaledNetwork [Fintype V] (M : CostNetwork V ℤ) (a : ResArc V) :
    (scaledNetwork M).resCost a = ((Fintype.card V + 1 : ℕ) : ℤ) * M.resCost a := by
  rcases a with ⟨u, v, b⟩
  cases b <;> simp [CostNetwork.resCost, scaledNetwork]

private theorem sum_resReducedCost_isResWalk [Fintype V] {M : CostNetwork V ℤ}
    {f : M.Flow} (π : V → ℤ) :
    ∀ {u v : V} {arcs : List (ResArc V)}, f.IsResWalk u v arcs →
      (arcs.map (resReducedCost M π)).sum = M.walkCost arcs + π u - π v
  | u, v, [], h => by
    have huv : u = v := h
    subst huv
    simp [CostNetwork.walkCost]
  | u, v, a :: rest, ⟨hsrc, _, hrest⟩ => by
    have ih := sum_resReducedCost_isResWalk π hrest
    simp only [List.map_cons, List.sum_cons, CostNetwork.walkCost_cons, resReducedCost, hsrc]
    omega

private theorem sum_resReducedCost_isResCycle [Fintype V] {M : CostNetwork V ℤ}
    {f : M.Flow} (π : V → ℤ) {arcs : List (ResArc V)} (hc : f.IsResCycle arcs) :
    (arcs.map (resReducedCost M π)).sum = M.walkCost arcs := by
  cases arcs with
  | nil => exact hc.elim
  | cons a rest =>
    have h := sum_resReducedCost_isResWalk π hc.1
    omega

private theorem sum_ge_of_forall_mem {α : Type*} {l : List α} {g : α → ℤ} {c : ℤ}
    (h : ∀ x ∈ l, c ≤ g x) : (l.length : ℤ) * c ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hxs := ih fun y hy => h y (List.mem_cons_of_mem x hy)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
    nlinarith

private theorem isResCycle_length_le_card [Fintype V] {M : CostNetwork V ℤ} {f : M.Flow}
    {arcs : List (ResArc V)} (hc : f.IsResCycle arcs) : arcs.length ≤ Fintype.card V := by
  cases arcs with
  | nil => exact hc.elim
  | cons a rest =>
    have hnd : ((a :: rest).map ResArc.src).Nodup := hc.2
    simpa [List.length_map] using hnd.length_le_card

private theorem sum_resReducedCost_scaled_isResWalk [Fintype V] {M : CostNetwork V ℤ}
    {f : M.Flow} (π : V → ℤ) :
    ∀ {u v : V} {arcs : List (ResArc V)}, f.IsResWalk u v arcs →
      (arcs.map (resReducedCost (scaledNetwork M) π)).sum =
        (scaledNetwork M).walkCost arcs + π u - π v
  | u, v, [], h => by
    have huv : u = v := h
    subst huv
    simp [CostNetwork.walkCost]
  | u, v, a :: rest, ⟨hsrc, _, hrest⟩ => by
    have ih := sum_resReducedCost_scaled_isResWalk π hrest
    simp only [List.map_cons, List.sum_cons, CostNetwork.walkCost_cons, resReducedCost, hsrc]
    omega

private theorem walkCost_scaledNetwork [Fintype V] (M : CostNetwork V ℤ) :
    ∀ arcs : List (ResArc V),
      (scaledNetwork M).walkCost arcs = ((Fintype.card V + 1 : ℕ) : ℤ) * M.walkCost arcs
  | [] => by simp [CostNetwork.walkCost]
  | a :: rs => by
    rw [CostNetwork.walkCost_cons, CostNetwork.walkCost_cons, resCost_scaledNetwork,
      walkCost_scaledNetwork M rs]
    ring

/-- **Exact optimality at `ε = 1` via Klein's negative-cycle theorem** ([Klein1967]):
if a feasible flow `f` is `1`-optimal for `scaledNetwork M`, then `f` has minimum cost on `M`. -/
theorem isMinCost_of_scaled_one_optimal [Fintype V] {M : CostNetwork V ℤ} {f : M.Flow}
    {π : V → ℤ}
    (hopt : ∀ a : ResArc V, 0 < f.resCap a → -1 ≤ resReducedCost (scaledNetwork M) π a) :
    f.IsMinCost := by
  rw [CostNetwork.isMinCost_iff_not_exists_negCycle]
  rintro ⟨arcs, hc, hneg⟩
  have hlen : arcs.length ≤ Fintype.card V := isResCycle_length_le_card hc
  have hlb : (arcs.length : ℤ) * (-1) ≤ (arcs.map (resReducedCost (scaledNetwork M) π)).sum :=
    sum_ge_of_forall_mem fun a ha => hopt a (Flow.pos_resCap_of_mem_isResCycle hc ha)
  have hsum_eq : (arcs.map (resReducedCost (scaledNetwork M) π)).sum =
      (scaledNetwork M).walkCost arcs := by
    cases arcs with
    | nil => exact hc.elim
    | cons a rest =>
      have h := sum_resReducedCost_scaled_isResWalk π hc.1
      omega
  rw [hsum_eq, walkCost_scaledNetwork, mul_neg_one] at hlb
  have hlen_z : (arcs.length : ℤ) ≤ (Fintype.card V : ℤ) := Int.ofNat_le.mpr hlen
  have hle_neg1 : M.walkCost arcs ≤ -1 := by omega
  have hmul : ((Fintype.card V + 1 : ℕ) : ℤ) * M.walkCost arcs ≤
      -((Fintype.card V + 1 : ℕ) : ℤ) := by nlinarith
  push_cast at hlb hmul
  omega

/-- **Complementary slackness at `ε = 1`** ([Schrijver2003], Chapter 12):
any feasible flow `1`-optimal for `scaledNetwork M` admits exact complementary-slackness
potentials on `M`. -/
theorem exists_compSlackness_of_scaled_one_optimal [Fintype V] {M : CostNetwork V ℤ} {f : M.Flow}
    {π : V → ℤ}
    (hopt : ∀ a : ResArc V, 0 < f.resCap a → -1 ≤ resReducedCost (scaledNetwork M) π a) :
    ∃ πStar : V → ℤ, M.CompSlackness f πStar :=
  (CostNetwork.isMinCost_iff_exists_compSlackness f).mp (isMinCost_of_scaled_one_optimal hopt)

/-! ### Strongly polynomial arc-fixing and sharp `n`-cycle boundary witness -/

/-- Arc `(u, v)` is price-fixed at flow value `f u v` if every minimum-cost flow agrees with `f`
on `(u, v)`. -/
@[expose] def PriceFixed [Fintype V] (M : CostNetwork V ℤ) (f : M.Flow) (u v : V) : Prop :=
  ∀ fStar : M.Flow, fStar.IsMinCost → fStar u v = f u v

/-- Reverse a residual step `(src, dst, isFwd) ↦ (dst, src, !isFwd)`. -/
private def flipArc (a : ResArc V) : ResArc V :=
  ⟨a.dst, a.src, !a.isFwd⟩

private theorem resReducedCost_flipArc (M : CostNetwork V ℤ) (π : V → ℤ) (a : ResArc V) :
    resReducedCost M π (flipArc a) = -resReducedCost M π a := by
  rcases a with ⟨u, v, b⟩
  cases b <;> simp [flipArc, resReducedCost, CostNetwork.resCost] <;> omega

private theorem sum_sdiff_antisymm {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (h : V → V → ℤ) :
    (∑ x ∈ S, ∑ y : V, (h x y - h y x)) =
      ∑ x ∈ S, ∑ y ∈ Finset.univ \ S, (h x y - h y x) := by
  have hsplit : ∀ x ∈ S, (∑ y : V, (h x y - h y x)) =
      (∑ y ∈ S, (h x y - h y x)) + ∑ y ∈ Finset.univ \ S, (h x y - h y x) := fun x _ => by
    rw [← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ S)]
  have hdiag : (∑ x ∈ S, ∑ y ∈ S, (h x y - h y x)) = 0 := by
    simp only [Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := S) (t := S) (f := fun x y => h y x), sub_self]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hdiag, zero_add]

private theorem cut_sum_flow_diff_eq_zero [Fintype V] [DecidableEq V] {M : CostNetwork V ℤ}
    (f g : M.Flow) (S : Finset V) :
    (∑ x ∈ S, ∑ y ∈ Finset.univ \ S,
      (((g x y : ℤ) - (f x y : ℤ)) - ((g y x : ℤ) - (f y x : ℤ)))) = 0 := by
  have htot : (∑ x ∈ S, ∑ y : V,
      (((g x y : ℤ) - (f x y : ℤ)) - ((g y x : ℤ) - (f y x : ℤ)))) = 0 :=
    Finset.sum_eq_zero fun x _ => by
      have h1 := g.balance_eq x; have h2 := f.balance_eq x
      simp only [Finset.sum_sub_distrib]; omega
  rw [← sum_sdiff_antisymm S (fun x y => (g x y : ℤ) - (f x y : ℤ))]
  exact htot

private def diffRel [Fintype V] {M : CostNetwork V ℤ} (f g : M.Flow) (x y : V) : Prop :=
  g x y < f x y ∨ f y x < g y x

private theorem exists_path_of_diffRel_rev [Fintype V] {M : CostNetwork V ℤ}
    {f g : M.Flow} {u v : V} (hrev : diffRel f g v u) :
    Relation.ReflTransGen (diffRel f g) u v := by
  by_contra hnr
  classical
  let S : Finset V := Finset.univ.filter fun z => Relation.ReflTransGen (diffRel f g) u z
  have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Relation.ReflTransGen.refl⟩
  have hvS : v ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by simp [S, hnr]⟩
  have hnonneg : ∀ x ∈ S, ∀ y ∈ Finset.univ \ S,
      0 ≤ ((g x y : ℤ) - (f x y : ℤ)) - ((g y x : ℤ) - (f y x : ℤ)) := fun x hx y hy => by
    have hnot : ¬ diffRel f g x y := fun hxy =>
      (Finset.mem_sdiff.mp hy).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hx).2.tail hxy⟩)
    unfold diffRel at hnot
    omega
  have hpos_uv : 0 < ((g u v : ℤ) - (f u v : ℤ)) - ((g v u : ℤ) - (f v u : ℤ)) := by
    have hnot : ¬ diffRel f g u v := fun huv =>
      (Finset.mem_sdiff.mp hvS).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp huS).2.tail huv⟩)
    unfold diffRel at hnot hrev
    omega
  have hsum_pos :
      0 < ∑ x ∈ S, ∑ y ∈ Finset.univ \ S,
        (((g x y : ℤ) - (f x y : ℤ)) - ((g y x : ℤ) - (f y x : ℤ))) :=
    Finset.sum_pos' (fun x hx => Finset.sum_nonneg fun y hy => hnonneg x hx y hy)
      ⟨u, huS, Finset.sum_pos' (fun y hy => hnonneg u huS y hy) ⟨v, hvS, hpos_uv⟩⟩
  have hzero := cut_sum_flow_diff_eq_zero f g S
  omega

private theorem exists_path_of_flow_diff_lt [Fintype V] {M : CostNetwork V ℤ}
    {f g : M.Flow} {u v : V} (hlt : f u v < g u v) :
    Relation.ReflTransGen (diffRel f g) u v :=
  exists_path_of_diffRel_rev (Or.inr hlt)

private theorem exists_path_of_flow_diff_gt [Fintype V] {M : CostNetwork V ℤ}
    {f g : M.Flow} {u v : V} (hlt : g u v < f u v) :
    Relation.ReflTransGen (diffRel f g) v u :=
  exists_path_of_diffRel_rev (Or.inl hlt)

private theorem lift_diffPath_to_resWalk [Fintype V] {M : CostNetwork V ℤ}
    {f g : M.Flow} :
    ∀ (p : List V) (x y : V),
      p.Nodup → p.head? = some x → p.getLast? = some y →
      (∀ e ∈ p.consecutivePairs, diffRel f g e.fst e.snd) →
      ∃ rest : List (ResArc V),
        g.IsResWalk x y rest ∧
        rest.map ResArc.src = p.dropLast ∧
        (∀ b ∈ rest, 0 < f.resCap (flipArc b))
  | [], _, _, _, hh, _, _ => by simp at hh
  | [z], x, y, _, hh, hl, _ => by
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hh hl
    subst hh hl
    exact ⟨[], rfl, rfl, fun _ h => by simp at h⟩
  | z :: w :: qs, x, y, hnd, hh, hl, harcs => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    obtain rfl : z = x := hh
    have hlast' : (w :: qs).getLast? = some y := by
      simpa [List.getLast?_cons_cons] using hl
    have hnd' : (w :: qs).Nodup := (List.nodup_cons.mp hnd).2
    have hstep : diffRel f g z w := harcs (z, w) (by simp)
    have hrest_arcs : ∀ e ∈ (w :: qs).consecutivePairs, diffRel f g e.fst e.snd := fun e he =>
      harcs e (List.mem_cons_of_mem _ he)
    obtain ⟨rest, hwalk, hsrcs, hfres⟩ := lift_diffPath_to_resWalk (w :: qs) w y hnd' rfl hlast'
      hrest_arcs
    rcases hstep with hlt | hlt
    · refine ⟨⟨z, w, true⟩ :: rest, ⟨rfl, ?_, hwalk⟩, by simpa using hsrcs, fun b hb => ?_⟩
      · have := f.le_cap z w; simp only [CostNetwork.Flow.resCap, ↓reduceIte]; omega
      · rcases List.mem_cons.mp hb with rfl | hb'
        · simp only [flipArc, Bool.not_true, CostNetwork.Flow.resCap, Bool.false_eq_true,
            ↓reduceIte]
          omega
        · exact hfres b hb'
    · refine ⟨⟨z, w, false⟩ :: rest, ⟨rfl, ?_, hwalk⟩, by simpa using hsrcs, fun b hb => ?_⟩
      · simp only [CostNetwork.Flow.resCap, Bool.false_eq_true, ↓reduceIte]; omega
      · rcases List.mem_cons.mp hb with rfl | hb'
        · have := g.le_cap w z
          simp only [flipArc, Bool.not_false, CostNetwork.Flow.resCap, ↓reduceIte]
          omega
        · exact hfres b hb'

private theorem dropLast_nodup_not_mem_last {α : Type*} {p : List α} {y : α}
    (hnd : p.Nodup) (hl : p.getLast? = some y) :
    (y :: p.dropLast).Nodup := by
  cases p with
  | nil => simp at hl
  | cons a rest =>
    have hne : a :: rest ≠ [] := List.cons_ne_nil a rest
    have hy : (a :: rest).getLast hne = y := by
      rw [List.getLast?_eq_some_getLast hne] at hl
      exact Option.some.inj hl
    have heq : (a :: rest).dropLast ++ [y] = a :: rest := hy ▸ List.dropLast_append_getLast hne
    rw [← heq] at hnd
    have hnd_app := List.nodup_append.mp hnd
    refine List.nodup_cons.mpr ⟨fun hmem => hnd_app.2.2 y hmem y (List.mem_singleton_self y) rfl,
      hnd_app.1⟩

private theorem exists_resCycle_of_flow_diff [Fintype V] {M : CostNetwork V ℤ}
    {f g : M.Flow} {u v : V} (hne : g u v ≠ f u v) :
    ∃ (a₀ : ResArc V) (rest : List (ResArc V)),
      g.IsResCycle (a₀ :: rest) ∧
      rest.length ≤ Fintype.card V - 1 ∧
      (∀ b ∈ rest, 0 < f.resCap (flipArc b)) ∧
      ((f u v < g u v ∧ a₀ = ⟨v, u, false⟩) ∨ (g u v < f u v ∧ a₀ = ⟨u, v, true⟩)) := by
  classical
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hreach := exists_path_of_flow_diff_gt hlt
    obtain ⟨p, hnd, hh, hl, harcs⟩ := exists_nodup_list_of_reflTransGen hreach
    obtain ⟨rest, hwalk, hsrcs, hfres⟩ := lift_diffPath_to_resWalk p v u hnd hh hl harcs
    have ha₀_cap : 0 < g.resCap ⟨u, v, true⟩ := by
      have := f.le_cap u v
      simp only [CostNetwork.Flow.resCap, ↓reduceIte]
      omega
    have hcyc : g.IsResCycle (⟨u, v, true⟩ :: rest) := by
      refine ⟨⟨rfl, ha₀_cap, hwalk⟩, ?_⟩
      simpa only [List.map_cons, hsrcs] using dropLast_nodup_not_mem_last hnd hl
    have hlen := isResCycle_length_le_card hcyc
    exact ⟨⟨u, v, true⟩, rest, hcyc, by simp at hlen; omega, hfres, Or.inr ⟨hlt, rfl⟩⟩
  · have hreach := exists_path_of_flow_diff_lt hgt
    obtain ⟨p, hnd, hh, hl, harcs⟩ := exists_nodup_list_of_reflTransGen hreach
    obtain ⟨rest, hwalk, hsrcs, hfres⟩ := lift_diffPath_to_resWalk p u v hnd hh hl harcs
    have ha₀_cap : 0 < g.resCap ⟨v, u, false⟩ := by
      simp only [CostNetwork.Flow.resCap, Bool.false_eq_true, ↓reduceIte]
      omega
    have hcyc : g.IsResCycle (⟨v, u, false⟩ :: rest) := by
      refine ⟨⟨rfl, ha₀_cap, hwalk⟩, ?_⟩
      simpa only [List.map_cons, hsrcs] using dropLast_nodup_not_mem_last hnd hl
    have hlen := isResCycle_length_le_card hcyc
    exact ⟨⟨v, u, false⟩, rest, hcyc, by simp at hlen; omega, hfres, Or.inl ⟨hgt, rfl⟩⟩

private theorem list_map_neg_sum {α : Type*} (g : α → ℤ) :
    ∀ l : List α, (l.map fun b => -g b).sum = -(l.map g).sum
  | [] => by simp
  | b :: bs => by
    simp only [List.map_cons, List.sum_cons, list_map_neg_sum g bs]
    omega

private theorem walkCost_le_of_epsOptimal_cycle [Fintype V] {M : CostNetwork V ℤ}
    {f g : M.Flow} {π : V → ℤ} {ε : ℤ} (hε : 0 ≤ ε) (hopt : IsEpsOptimal M f π ε)
    {a₀ : ResArc V} {rest : List (ResArc V)} (hcyc : g.IsResCycle (a₀ :: rest))
    (hfres : ∀ b ∈ rest, 0 < f.resCap (flipArc b)) :
    M.walkCost (a₀ :: rest) ≤
      resReducedCost M π a₀ + ((Fintype.card V - 1 : ℕ) : ℤ) * ε := by
  have hsum := sum_resReducedCost_isResCycle π hcyc
  have hlen : rest.length ≤ Fintype.card V - 1 := by
    have h := isResCycle_length_le_card hcyc
    simp only [List.length_cons] at h
    omega
  have hrest_le : (rest.map (resReducedCost M π)).sum ≤ (rest.length : ℤ) * ε := by
    have hneg : (rest.length : ℤ) * (-ε) ≤
        (rest.map (fun b => -resReducedCost M π b)).sum := by
      refine sum_ge_of_forall_mem fun b hb => ?_
      have h1 := hopt (flipArc b) (hfres b hb)
      rwa [resReducedCost_flipArc] at h1
    rw [list_map_neg_sum] at hneg
    nlinarith
  have hlen_mul : (rest.length : ℤ) * ε ≤ ((Fintype.card V - 1 : ℕ) : ℤ) * ε :=
    mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hlen) hε
  simp only [List.map_cons, List.sum_cons] at hsum
  linarith

private theorem epsOptimal_arc_extreme_of_abs_gt [Fintype V] {M : CostNetwork V ℤ}
    {f : M.Flow} {π : V → ℤ} {ε : ℤ} (hopt : IsEpsOptimal M f π ε) {u v : V}
    (hε_lt : ε < |reducedCost M π u v|) :
    (0 < reducedCost M π u v → f u v = 0) ∧
    (reducedCost M π u v < 0 → f u v = M.cap u v) := by
  refine ⟨fun hpos => ?_, fun hneg => ?_⟩
  · by_contra hne
    have hcap : 0 < f.resCap ⟨v, u, false⟩ := by
      simp only [CostNetwork.Flow.resCap, Bool.false_eq_true, ↓reduceIte]; omega
    have hle := hopt ⟨v, u, false⟩ hcap
    simp only [resReducedCost, CostNetwork.resCost, Bool.false_eq_true, ↓reduceIte] at hle
    unfold reducedCost at hpos hε_lt; rw [abs_of_pos hpos] at hε_lt; omega
  · by_contra hne
    have hfle := f.le_cap u v
    have hcap : 0 < f.resCap ⟨u, v, true⟩ := by
      simp only [CostNetwork.Flow.resCap, ↓reduceIte]; omega
    have hle := hopt ⟨u, v, true⟩ hcap
    simp only [resReducedCost, CostNetwork.resCost, ↓reduceIte] at hle
    unfold reducedCost at hneg hε_lt; rw [abs_of_neg hneg] at hε_lt; omega

private theorem resReducedCost_first_of_flow_diff [Fintype V] {M : CostNetwork V ℤ}
    {f g : M.Flow} {π : V → ℤ} {ε : ℤ} (hε : 0 ≤ ε)
    (hopt : IsEpsOptimal M f π ε) {u v : V}
    (hε_lt : ε < |reducedCost M π u v|) {a₀ : ResArc V}
    (hcase : (f u v < g u v ∧ a₀ = ⟨v, u, false⟩) ∨ (g u v < f u v ∧ a₀ = ⟨u, v, true⟩)) :
    resReducedCost M π a₀ = -|reducedCost M π u v| := by
  obtain ⟨hf0, hfcap⟩ := epsOptimal_arc_extreme_of_abs_gt hopt hε_lt
  rcases hcase with ⟨hlt, rfl⟩ | ⟨hgt_f, rfl⟩
  · have hrc_pos : 0 < reducedCost M π u v := by
      by_contra hle
      have hlt0 : reducedCost M π u v < 0 := by
        rcases lt_or_eq_of_le (not_lt.mp hle) with h | h
        · exact h
        · rw [h, abs_zero] at hε_lt; omega
      have := hfcap hlt0; have := g.le_cap u v; omega
    rw [abs_of_pos hrc_pos]
    simp only [resReducedCost, CostNetwork.resCost, Bool.false_eq_true, ↓reduceIte, reducedCost]
    omega
  · have hrc_neg : reducedCost M π u v < 0 := by
      by_contra hge
      have hgt0 : 0 < reducedCost M π u v := by
        rcases lt_or_eq_of_le (not_lt.mp hge) with h | h
        · exact h
        · rw [← h, abs_zero] at hε_lt; omega
      have := hf0 hgt0; omega
    rw [abs_of_neg hrc_neg]
    simp only [resReducedCost, CostNetwork.resCost, ↓reduceIte, reducedCost, neg_neg]

/-- **Exact strongly polynomial arc-fixing theorem** (Tardos 1985; Goldberg and Tarjan 1990):
on any network with at least two vertices, if `(f, π)` is `ε`-optimal (`0 ≤ ε`) and
`|reducedCost M π u v| > (|V| - 1) * ε`, then `(u, v)` is price-fixed at `f u v` (`0` if positive,
`M.cap u v` if negative). -/
theorem priceFixed_of_abs_reducedCost_gt [Fintype V] {M : CostNetwork V ℤ}
    (hn : 2 ≤ Fintype.card V) {f : M.Flow} {π : V → ℤ} {ε : ℤ} (hε : 0 ≤ ε)
    (hopt : IsEpsOptimal M f π ε) {u v : V}
    (hgt : ((Fintype.card V - 1 : ℕ) : ℤ) * ε < |reducedCost M π u v|) :
    PriceFixed M f u v ∧
      (0 < reducedCost M π u v → f u v = 0) ∧
      (reducedCost M π u v < 0 → f u v = M.cap u v) := by
  have hε_lt : ε < |reducedCost M π u v| := by
    have h1 : (1 : ℤ) ≤ ((Fintype.card V - 1 : ℕ) : ℤ) := by omega
    nlinarith
  obtain ⟨hf0, hfcap⟩ := epsOptimal_arc_extreme_of_abs_gt hopt hε_lt
  refine ⟨fun g hg => ?_, hf0, hfcap⟩
  by_contra hne
  obtain ⟨a₀, rest, hcyc, _, hfres, hcase⟩ := exists_resCycle_of_flow_diff hne
  have hwc := walkCost_le_of_epsOptimal_cycle hε hopt hcyc hfres
  have ha₀ := resReducedCost_first_of_flow_diff hε hopt hε_lt hcase
  exact ((CostNetwork.isMinCost_iff_not_exists_negCycle g).mp hg) ⟨a₀ :: rest, hcyc, by omega⟩

/-- **Cross-phase `2nε` persistence theorem** (Goldberg and Tarjan 1990):
if `(f, π)` is `ε`-optimal (`0 < ε`), `(g, π')` is `ε'`-optimal (`ε' ≤ ε`), and
`|reducedCost M π u v| ≥ 2 * |V| * ε`, then `g u v = f u v`. -/
theorem epsOptimal_agree_of_abs_reducedCost_ge [Fintype V] {M : CostNetwork V ℤ}
    {f g : M.Flow} {π π' : V → ℤ} {ε ε' : ℤ} (hε : 0 < ε) (hε'le : ε' ≤ ε)
    (hf : IsEpsOptimal M f π ε) (hg : IsEpsOptimal M g π' ε') {u v : V}
    (hge : 2 * (Fintype.card V : ℤ) * ε ≤ |reducedCost M π u v|) :
    g u v = f u v := by
  have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  have hε_lt : ε < |reducedCost M π u v| := by nlinarith
  by_contra hne
  obtain ⟨a₀, rest, hcyc, _, hfres, hcase⟩ := exists_resCycle_of_flow_diff hne
  have hwc_ub := walkCost_le_of_epsOptimal_cycle hε.le hf hcyc hfres
  have hwc_lb : -(Fintype.card V : ℤ) * ε ≤ M.walkCost (a₀ :: rest) := by
    have hsum := sum_resReducedCost_isResCycle π' hcyc
    have hlb := sum_ge_of_forall_mem (l := a₀ :: rest) (g := resReducedCost M π') (c := -ε')
      fun b hb => hg b (Flow.pos_resCap_of_mem_isResCycle hcyc hb)
    have hlen := isResCycle_length_le_card hcyc
    rw [hsum] at hlb
    have h1 : ((a₀ :: rest).length : ℤ) * (-ε) ≤ ((a₀ :: rest).length : ℤ) * (-ε') :=
      mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
    have h2 : (Fintype.card V : ℤ) * (-ε) ≤ ((a₀ :: rest).length : ℤ) * (-ε) := by
      nlinarith [Int.ofNat_le.mpr hlen]
    nlinarith
  have hcard_cast : ((Fintype.card V - 1 : ℕ) : ℤ) = (Fintype.card V : ℤ) - 1 := by omega
  rw [hcard_cast] at hwc_ub
  have ha₀ := resReducedCost_first_of_flow_diff hε.le hf hε_lt hcase
  nlinarith

/-- Directed `n`-cycle witness network (`n ≥ 2`): arc `(0, 1)` has cost `(n - 1) * ε`, remaining
cycle arcs `(i, (i + 1) % n)` have cost `-ε`, unit capacities, and zero balances. -/
@[expose] def sharpCycleNetwork (n : ℕ) (ε : ℤ) : CostNetwork (Fin n) ℤ where
  cap u v := if v.val = (u.val + 1) % n then 1 else 0
  cost u v :=
    if v.val = (u.val + 1) % n then (if u.val = 0 then ((n - 1 : ℕ) : ℤ) * ε else -ε) else 0
  balance _ := 0

/-- Zero circulation on `sharpCycleNetwork n ε`. -/
@[expose] def sharpCycleZeroFlow (n : ℕ) (ε : ℤ) : (sharpCycleNetwork n ε).Flow :=
  CostNetwork.Flow.zero (sharpCycleNetwork n ε) fun _ => rfl

/-- Unit circulation around the cycle of `sharpCycleNetwork n ε`. -/
@[expose] def sharpCycleUnitFlow (n : ℕ) (hn : 2 ≤ n) (ε : ℤ) : (sharpCycleNetwork n ε).Flow where
  toFun u v := if v.val = (u.val + 1) % n then 1 else 0
  le_cap u v := le_rfl
  balance_eq v := by
    have hn0 : 0 < n := by omega
    let nxt : Fin n := ⟨(v.val + 1) % n, Nat.mod_lt _ hn0⟩
    let prv : Fin n := ⟨(v.val + n - 1) % n, Nat.mod_lt _ hn0⟩
    have hout : (∑ w : Fin n, ((if w.val = (v.val + 1) % n then 1 else 0 : ℕ) : ℤ)) = 1 := by
      rw [Finset.sum_eq_single nxt]
      · simp [nxt]
      · intro w _ hne
        have hval : w.val ≠ (v.val + 1) % n := fun h => hne (Fin.ext h)
        simp [hval]
      · intro h; exact absurd (Finset.mem_univ nxt) h
    have hin : (∑ u : Fin n, ((if v.val = (u.val + 1) % n then 1 else 0 : ℕ) : ℤ)) = 1 := by
      rw [Finset.sum_eq_single prv]
      · have hmod : (prv.val + 1) % n = v.val := by
          dsimp only [prv]
          by_cases hv0 : v.val = 0
          · rw [hv0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n),
              Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
          · have h1 : (v.val + n - 1) % n = v.val - 1 := by
              rw [show v.val + n - 1 = (v.val - 1) + n by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt v.isLt]
        simp only [hmod, ↓reduceIte, Nat.cast_one]
      · intro u _ hne
        have hval : v.val ≠ (u.val + 1) % n := by
          intro heq
          apply hne
          apply Fin.ext
          dsimp only [prv]
          by_cases hu : u.val + 1 < n
          · rw [Nat.mod_eq_of_lt hu] at heq
            rw [heq, show u.val + 1 + n - 1 = u.val + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt u.isLt]
          · have hun : u.val = n - 1 := by omega
            rw [hun, Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self] at heq
            rw [heq, Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n), hun]
        simp only [hval, ↓reduceIte, Nat.cast_zero]
      · intro h; exact absurd (Finset.mem_univ prv) h
    change (∑ w : Fin n, ((if w.val = (v.val + 1) % n then 1 else 0 : ℕ) : ℤ)) -
      (∑ u : Fin n, ((if v.val = (u.val + 1) % n then 1 else 0 : ℕ) : ℤ)) = 0
    rw [hout, hin, sub_self]

/-- **Sharpness of the `(n - 1) * ε` arc-fixing threshold:** on `sharpCycleNetwork n ε`
(`n ≥ 2`, `0 < ε`), the zero flow is `ε`-optimal with `π = 0`, arc `(0, 1)` attains exact equality
`|reducedCost| = (n - 1) * ε`, and both the zero circulation and the unit circulation are
minimum-cost flows differing on `(0, 1)`. -/
theorem sharpCycle_boundary_witness (n : ℕ) (hn : 2 ≤ n) (ε : ℤ) (hε : 0 < ε) :
    let M := sharpCycleNetwork n ε
    let u₀ : Fin n := ⟨0, by omega⟩
    let v₁ : Fin n := ⟨1, by omega⟩
    let f₀ := sharpCycleZeroFlow n ε
    let f₁ := sharpCycleUnitFlow n hn ε
    IsEpsOptimal M f₀ (fun _ => 0) ε ∧
      |reducedCost M (fun _ => 0) u₀ v₁| = ((n - 1 : ℕ) : ℤ) * ε ∧
      f₀.IsMinCost ∧ f₁.IsMinCost ∧ f₁ u₀ v₁ ≠ f₀ u₀ v₁ := by
  dsimp only
  let M := sharpCycleNetwork n ε
  let u₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨1, by omega⟩
  let f₀ := sharpCycleZeroFlow n ε
  let f₁ := sharpCycleUnitFlow n hn ε
  let πStar : Fin n → ℤ := fun v => if v.val = 0 then 0 else ((n - v.val : ℕ) : ℤ) * ε
  have hcs_arc : ∀ u v : Fin n, v.val = (u.val + 1) % n → M.cost u v + πStar u - πStar v = 0 := by
    intro u v hv
    dsimp only [M, sharpCycleNetwork, πStar]
    rw [ite_eq_left hv]
    by_cases hu0 : u.val = 0
    · have hv1 : v.val = 1 := by rw [hv, hu0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      have hv1_ne : v.val ≠ 0 := by omega
      rw [ite_eq_left hu0, ite_eq_left hu0, ite_eq_right hv1_ne, hv1]
      ring
    · rw [ite_eq_right hu0, ite_eq_right hu0]
      by_cases hu1 : u.val + 1 < n
      · have hv_eq : v.val = u.val + 1 := by rwa [Nat.mod_eq_of_lt hu1] at hv
        have hv0 : v.val ≠ 0 := by omega
        rw [ite_eq_right hv0, hv_eq]
        have hcast : ((n - u.val : ℕ) : ℤ) = ((n - (u.val + 1) : ℕ) : ℤ) + 1 := by omega
        rw [hcast]
        ring
      · have hun : u.val = n - 1 := by omega
        have hv0 : v.val = 0 := by
          rw [hv, hun, Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
        rw [ite_eq_left hv0, hun]
        have hcast : ((n - (n - 1) : ℕ) : ℤ) = 1 := by omega
        rw [hcast]
        ring
  have hcs₀ : M.CompSlackness f₀ πStar := by
    refine ⟨fun u v hlt => ?_, fun u v hpos => ?_⟩
    · have hcap_pos : 0 < M.cap u v := by
        have : f₀ u v = 0 := rfl
        omega
      have hv : v.val = (u.val + 1) % n := by
        by_contra hne
        simp [M, sharpCycleNetwork, hne] at hcap_pos
      rw [hcs_arc u v hv]
    · exact absurd hpos (by decide : ¬ 0 < (0 : ℕ))
  have hcs₁ : M.CompSlackness f₁ πStar := by
    refine ⟨fun u v hlt => ?_, fun u v hpos => ?_⟩
    · exfalso
      have : f₁ u v = M.cap u v := rfl
      omega
    · have hv : v.val = (u.val + 1) % n := by
        by_contra hne
        simp [f₁, sharpCycleUnitFlow, hne] at hpos
      rw [hcs_arc u v hv]
  refine ⟨fun a ha => ?_, ?_, CostNetwork.isMinCost_of_compSlackness hcs₀,
    CostNetwork.isMinCost_of_compSlackness hcs₁, ?_⟩
  · rcases a with ⟨u, v, b⟩
    cases b
    · exfalso
      change 0 < f₀ v u at ha
      exact absurd ha (by decide : ¬ 0 < (0 : ℕ))
    · have hv : v.val = (u.val + 1) % n := by
        by_contra hne
        simp [CostNetwork.Flow.resCap, sharpCycleNetwork, hne] at ha
      simp only [resReducedCost, CostNetwork.resCost, ↓reduceIte, sharpCycleNetwork, hv,
        add_zero, sub_zero]
      split_ifs
      · have : (0 : ℤ) ≤ ((n - 1 : ℕ) : ℤ) * ε := by nlinarith
        omega
      · omega
  · have hv1 : v₁.val = (u₀.val + 1) % n := by
      simp [u₀, v₁, Nat.mod_eq_of_lt (by omega : 1 < n)]
    have hnonneg : (0 : ℤ) ≤ ((n - 1 : ℕ) : ℤ) * ε := by nlinarith
    have hu0 : u₀.val = 0 := rfl
    change |(if v₁.val = (u₀.val + 1) % n then
      if u₀.val = 0 then ((n - 1 : ℕ) : ℤ) * ε else -ε else 0) + 0 - 0| = _
    rw [ite_eq_left hv1, ite_eq_left hu0, add_zero, sub_zero, abs_of_nonneg hnonneg]
  · have hv1 : v₁.val = (u₀.val + 1) % n := by
      simp [u₀, v₁, Nat.mod_eq_of_lt (by omega : 1 < n)]
    change (if v₁.val = (u₀.val + 1) % n then 1 else 0) ≠ 0
    simp [hv1]

end Optimality

/-! ### Pure executable Goldberg–Tarjan integer cost-scaling algorithm -/

section PureAlgorithm

/-- A capacity-bounded integral pseudoflow on `M : CostNetwork (Fin n) ℤ`. -/
structure Pseudoflow {n : ℕ} (M : CostNetwork (Fin n) ℤ) where
  /-- Integral flow on each directed arc `(u, v)`. -/
  toFun : Fin n → Fin n → ℕ
  /-- Capacity bound `toFun u v ≤ M.cap u v`. -/
  le_cap : ∀ u v, toFun u v ≤ M.cap u v

/-- Net excess at vertex `v`: `M.balance v + inflow v - outflow v`. -/
@[expose] def Pseudoflow.excess {n : ℕ} {M : CostNetwork (Fin n) ℤ} (f : Pseudoflow M)
    (v : Fin n) : ℤ :=
  M.balance v + (∑ u : Fin n, (f.toFun u v : ℤ)) - (∑ w : Fin n, (f.toFun v w : ℤ))

/-- Residual capacity of `a : ResArc (Fin n)` with respect to pseudoflow `f`. -/
@[expose] def Pseudoflow.resCap {n : ℕ} {M : CostNetwork (Fin n) ℤ} (f : Pseudoflow M)
    (a : ResArc (Fin n)) : ℕ :=
  if a.isFwd then M.cap a.src a.dst - f.toFun a.src a.dst else f.toFun a.dst a.src

/-- `ε`-optimality of a pseudoflow `f` and potential `π` with respect to `M`. -/
@[expose] def Pseudoflow.IsEpsOptimal {n : ℕ} {M : CostNetwork (Fin n) ℤ} (f : Pseudoflow M)
    (π : Fin n → ℤ) (ε : ℤ) : Prop :=
  ∀ a : ResArc (Fin n), 0 < f.resCap a → -ε ≤ resReducedCost M π a

/-- Residual arc `a` is admissible if it has positive residual capacity and negative reduced
cost. -/
@[expose] def Pseudoflow.IsAdmissible {n : ℕ} {M : CostNetwork (Fin n) ℤ} (f : Pseudoflow M)
    (π : Fin n → ℤ) (a : ResArc (Fin n)) : Prop :=
  0 < f.resCap a ∧ resReducedCost M π a < 0

/-- Vertex list `ord` is a valid topological order of the admissible graph of `(f, π)` on `M`:
it is a permutation of `Fin n` and every admissible arc goes strictly forward in `ord`. -/
@[expose] def AdmissibleOrdered {n : ℕ} {M : CostNetwork (Fin n) ℤ} (f : Pseudoflow M)
    (π : Fin n → ℤ) (ord : List (Fin n)) : Prop :=
  ord.Nodup ∧ (∀ v : Fin n, v ∈ ord) ∧
    ∀ a : ResArc (Fin n), f.IsAdmissible π a → ord.idxOf a.src < ord.idxOf a.dst

/-- Characterization of `AdmissibleOrdered` as a permutation of `Fin n` respecting all admissible
residual arcs. -/
theorem admissibleOrdered_iff {n : ℕ} {M : CostNetwork (Fin n) ℤ} {f : Pseudoflow M}
    {π : Fin n → ℤ} {ord : List (Fin n)} :
    AdmissibleOrdered f π ord ↔
      ord.Nodup ∧ (∀ v : Fin n, v ∈ ord) ∧
        ∀ a : ResArc (Fin n), f.IsAdmissible π a → ord.idxOf a.src < ord.idxOf a.dst :=
  Iff.rfl

/-- Convert a zero-excess pseudoflow into a feasible `CostNetwork.Flow`. -/
private def Pseudoflow.toFlow {n : ℕ} {M : CostNetwork (Fin n) ℤ} (f : Pseudoflow M)
    (h0 : ∀ v, f.excess v = 0) : M.Flow where
  toFun := f.toFun
  le_cap := f.le_cap
  balance_eq v := by
    have hv := h0 v
    unfold Pseudoflow.excess at hv
    omega

/-- Residual arc corresponding to slot `idx < 2 * n` leaving vertex `u`. -/
private def slotArc {n : ℕ} (u : Fin n) (idx : ℕ) (hidx : idx < 2 * n) : ResArc (Fin n) :=
  if h : idx < n then ⟨u, ⟨idx, h⟩, true⟩
  else ⟨u, ⟨idx - n, by omega⟩, false⟩

/-- State of one relabel-to-front `refine(ε)` phase on `M : CostNetwork (Fin n) ℤ`. -/
structure RefineState {n : ℕ} (M : CostNetwork (Fin n) ℤ) where
  /-- Current pseudoflow. -/
  flow : Pseudoflow M
  /-- Current integer potentials. -/
  pi : Fin n → ℤ
  /-- Current residual-arc scan cursor per vertex (`0 .. 2 * n`). -/
  cur : Fin n → ℕ
  /-- Topological vertex order list `ord` (length `n`). -/
  ord : List (Fin n)
  /-- Current scan position in `ord` (`0 .. n`). -/
  pos : ℕ
  /-- Per-vertex relabel counter during this phase. -/
  relCount : Fin n → ℕ
  /-- Total nonsaturating pushes performed during this phase. -/
  nonsatPushes : ℕ

/-- Saturate every negative-reduced-cost residual arc of `(f, π)` on `M`, yielding a `0`-optimal
pseudoflow. -/
private def saturateNeg {n : ℕ} (M : CostNetwork (Fin n) ℤ) (f : Pseudoflow M) (π : Fin n → ℤ) :
    Pseudoflow M where
  toFun u v :=
    let rc := reducedCost M π u v
    if rc < 0 then M.cap u v
    else if 0 < rc then 0
    else f.toFun u v
  le_cap u v := by
    dsimp only
    split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
    · exact f.le_cap u v

/-- Move vertex at index `pos` to the head of `ord`. -/
private def moveToFront {α : Type*} (ord : List α) (pos : ℕ) : List α :=
  match ord[pos]? with
  | none => ord
  | some u => u :: ord.take pos ++ ord.drop (pos + 1)

/-- Push `δ` units along residual arc `a` (updating `flow` while keeping capacities valid). -/
private def pushArc {n : ℕ} {M : CostNetwork (Fin n) ℤ} (f : Pseudoflow M) (a : ResArc (Fin n))
    (δ : ℕ) (hδ : δ ≤ f.resCap a) : Pseudoflow M where
  toFun x y :=
    if a.isFwd then
      if x = a.src ∧ y = a.dst then f.toFun x y + δ else f.toFun x y
    else
      if x = a.dst ∧ y = a.src then f.toFun x y - δ else f.toFun x y
  le_cap x y := by
    split_ifs with hf hxy hxy'
    · rcases hxy with ⟨rfl, rfl⟩
      simp only [Pseudoflow.resCap, hf, ↓reduceIte] at hδ
      have hle := f.le_cap a.src a.dst
      omega
    · exact f.le_cap x y
    · exact (Nat.sub_le _ _).trans (f.le_cap x y)
    · exact f.le_cap x y

/-- Result of discharging a single active vertex `u` inside `refine(ε)`. -/
private structure DischargeResult {n : ℕ} (M : CostNetwork (Fin n) ℤ) where
  /-- Updated pseudoflow after discharging `u`. -/
  flow : Pseudoflow M
  /-- Updated integer node potentials. -/
  pi : Fin n → ℤ
  /-- Updated current-arc cursors. -/
  cur : Fin n → ℕ
  /-- Updated per-vertex relabel counters. -/
  relCount : Fin n → ℕ
  /-- Updated nonsaturating push counter. -/
  nonsatPushes : ℕ
  /-- Whether vertex `u` was relabeled during this discharge call. -/
  didRelabel : Bool

/-- Discharge loop on vertex `u` at scale `ε` with explicit fuel. -/
private def discharge {n : ℕ} (M : CostNetwork (Fin n) ℤ) (ε : ℕ) (u : Fin n) :
    ℕ → DischargeResult M → DischargeResult M
  | 0, r => r
  | fuel + 1, r =>
    if 0 < r.flow.excess u then
      if hlt : r.cur u < 2 * n then
        let a := slotArc u (r.cur u) hlt
        let rcCap := r.flow.resCap a
        if 0 < rcCap ∧ resReducedCost M r.pi a < 0 then
          let exNat := (r.flow.excess u).toNat
          let δ := min exNat rcCap
          let f' := pushArc r.flow a δ (Nat.min_le_right _ _)
          let cur' := if δ = rcCap then Function.update r.cur u (r.cur u + 1) else r.cur
          let nsp' := if δ < rcCap then r.nonsatPushes + 1 else r.nonsatPushes
          discharge M ε u fuel ⟨f', r.pi, cur', r.relCount, nsp', r.didRelabel⟩
        else
          discharge M ε u fuel
            ⟨r.flow, r.pi, Function.update r.cur u (r.cur u + 1), r.relCount,
              r.nonsatPushes, r.didRelabel⟩
      else
        let pi' := Function.update r.pi u (r.pi u - (ε : ℤ))
        let cur' := Function.update r.cur u 0
        let rels' := Function.update r.relCount u (r.relCount u + 1)
        discharge M ε u fuel ⟨r.flow, pi', cur', rels', r.nonsatPushes, true⟩
    else r

/-- Outer relabel-to-front loop for one `refine(ε)` phase with explicit fuel. -/
private def refineLoop {n : ℕ} (M : CostNetwork (Fin n) ℤ) (ε : ℕ) :
    ℕ → RefineState M → RefineState M
  | 0, st => st
  | fuel + 1, st =>
    if st.pos < n then
      match st.ord[st.pos]? with
      | none => st
      | some u =>
        let innerFuel := (3 * n + 1) * (2 * n + 1) + 2
        let res := discharge M ε u innerFuel
          ⟨st.flow, st.pi, st.cur, st.relCount, st.nonsatPushes, false⟩
        let st' : RefineState M :=
          if res.didRelabel then
            ⟨res.flow, res.pi, res.cur, moveToFront st.ord st.pos, 1,
              res.relCount, res.nonsatPushes⟩
          else
            ⟨res.flow, res.pi, res.cur, st.ord, st.pos + 1, res.relCount, res.nonsatPushes⟩
        refineLoop M ε fuel st'
    else st

/-- Execute one full Goldberg–Tarjan `refine(ε)` phase starting from pseudoflow `f₀` and
potentials `π₀`. -/
def refinePhase {n : ℕ} (M : CostNetwork (Fin n) ℤ) (ε : ℕ) (f₀ : Pseudoflow M) (π₀ : Fin n → ℤ) :
    RefineState M :=
  let initFlow : Pseudoflow M := saturateNeg M f₀ π₀
  let st₀ : RefineState M :=
    ⟨initFlow, π₀, fun _ => 0, List.finRange n, 0, fun _ => 0, 0⟩
  let outerFuel := 3 * n * n * n + n + 1
  refineLoop M ε outerFuel st₀

/-- View a feasible `CostNetwork.Flow` as a `Pseudoflow`. -/
@[expose] def ofFlow {n : ℕ} {M : CostNetwork (Fin n) ℤ} (f : M.Flow) : Pseudoflow M :=
  ⟨f.toFun, f.le_cap⟩

/-! #### Pure `refine(ε)` invariants and sharp `3(n - 1)` relabeling bound -/

private theorem saturateNeg_zero_optimal {n : ℕ} (M : CostNetwork (Fin n) ℤ) (f : Pseudoflow M)
    (π : Fin n → ℤ) : (saturateNeg M f π).IsEpsOptimal π 0 := by
  intro a ha
  rcases a with ⟨u, v, b⟩
  cases b
  · simp only [Pseudoflow.resCap, Bool.false_eq_true, ↓reduceIte, saturateNeg] at ha
    simp only [resReducedCost, CostNetwork.resCost, Bool.false_eq_true, ↓reduceIte, neg_zero]
    split_ifs at ha with hlt hgt
    · unfold reducedCost at hlt; omega
    · omega
    · unfold reducedCost at hlt hgt; omega
  · simp only [Pseudoflow.resCap, ↓reduceIte, saturateNeg] at ha
    simp only [resReducedCost, CostNetwork.resCost, ↓reduceIte, neg_zero]
    split_ifs at ha with hlt hgt
    · omega
    · unfold reducedCost at hgt; omega
    · unfold reducedCost at hlt hgt; omega

private theorem pseudoflow_sum_excess_eq_zero {n : ℕ} {M : CostNetwork (Fin n) ℤ}
    (f₀ : M.Flow) (f : Pseudoflow M) : (∑ v : Fin n, f.excess v) = 0 := by
  have hbal : (∑ v : Fin n, M.balance v) = 0 := by
    have h := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) => (f₀.balance_eq v).symm
    rw [h, Finset.sum_sub_distrib, Finset.sum_comm, sub_self]
  unfold Pseudoflow.excess
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hbal, zero_add, Finset.sum_comm (f := fun v u => (f.toFun u v : ℤ)), sub_self]

private theorem pseudoflow_excess_eq_zero_of_le_zero {n : ℕ} {M : CostNetwork (Fin n) ℤ}
    (f₀ : M.Flow) (f : Pseudoflow M) (hle : ∀ v, f.excess v ≤ 0) (v : Fin n) :
    f.excess v = 0 := by
  by_contra hne
  have hlt : f.excess v < 0 := lt_of_le_of_ne (hle v) hne
  have hneg : (∑ x : Fin n, f.excess x) < 0 := by
    have hpos : 0 < ∑ x : Fin n, (-f.excess x) :=
      Finset.sum_pos' (fun x _ => by have := hle x; omega) ⟨v, Finset.mem_univ v, by omega⟩
    rw [Finset.sum_neg_distrib] at hpos
    omega
  have h0 := pseudoflow_sum_excess_eq_zero f₀ f
  omega

private theorem sum_ite_and_fin_left {n : ℕ} (a b x : Fin n) (c : ℤ) :
    (∑ p : Fin n, if p = a ∧ x = b then c else 0) = if x = b then c else 0 := by
  by_cases h : x = b
  · subst h; simp only [and_true, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
  · simp [h]

private theorem sum_ite_and_fin_right {n : ℕ} (a b x : Fin n) (c : ℤ) :
    (∑ q : Fin n, if x = a ∧ q = b then c else 0) = if x = a then c else 0 := by
  by_cases h : x = a
  · subst h; simp only [true_and, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
  · simp [h]

private theorem pseudoflow_excess_pushArc {n : ℕ} {M : CostNetwork (Fin n) ℤ}
    (f : Pseudoflow M) {a : ResArc (Fin n)} (hne : a.src ≠ a.dst) (δ : ℕ)
    (hδ : δ ≤ f.resCap a) (x : Fin n) :
    (pushArc f a δ hδ).excess x =
      f.excess x - (if x = a.src then (δ : ℤ) else 0) + (if x = a.dst then (δ : ℤ) else 0) := by
  rcases a with ⟨u, v, b⟩
  dsimp only at hne ⊢
  cases b
  · have hle_f : δ ≤ f.toFun v u := by
      simpa [Pseudoflow.resCap] using hδ
    have hcoe : ∀ p q : Fin n, ((pushArc f ⟨u, v, false⟩ δ hδ).toFun p q : ℤ) =
        (f.toFun p q : ℤ) - (if p = v ∧ q = u then (δ : ℤ) else 0) := fun p q => by
      simp only [pushArc, Bool.false_eq_true, ↓reduceIte]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩; omega
      · omega
    unfold Pseudoflow.excess
    simp only [hcoe, Finset.sum_sub_distrib, sum_ite_and_fin_left, sum_ite_and_fin_right]
    omega
  · have hcoe : ∀ p q : Fin n, ((pushArc f ⟨u, v, true⟩ δ hδ).toFun p q : ℤ) =
        (f.toFun p q : ℤ) + (if p = u ∧ q = v then (δ : ℤ) else 0) := fun p q => by
      simp only [pushArc, ↓reduceIte]
      split_ifs <;> omega
    unfold Pseudoflow.excess
    simp only [hcoe, Finset.sum_add_distrib, sum_ite_and_fin_left, sum_ite_and_fin_right]
    omega

private theorem pushArc_resCap_pos_imp {n : ℕ} {M : CostNetwork (Fin n) ℤ}
    {f : Pseudoflow M} {a b : ResArc (Fin n)} {δ : ℕ} (hδ : δ ≤ f.resCap a)
    (hb : 0 < (pushArc f a δ hδ).resCap b) :
    0 < f.resCap b ∨ b = flipArc a := by
  rcases a with ⟨u, v, fa⟩
  rcases b with ⟨x, y, fb⟩
  cases fa <;> cases fb <;>
    simp only [Pseudoflow.resCap, pushArc, flipArc, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, ResArc.mk.injEq, and_true, and_false, or_false] at hb ⊢
  · split_ifs at hb with h
    · omega
    · omega
  · split_ifs at hb with h
    · rcases h with ⟨rfl, rfl⟩
      right; exact ⟨rfl, rfl⟩
    · left; omega
  · split_ifs at hb with h
    · rcases h with ⟨rfl, rfl⟩
      right; exact ⟨rfl, rfl⟩
    · left; omega
  · split_ifs at hb with h
    · omega
    · omega

private theorem pushArc_resCap_self {n : ℕ} {M : CostNetwork (Fin n) ℤ}
    {f : Pseudoflow M} {a : ResArc (Fin n)} {δ : ℕ} (hδ : δ ≤ f.resCap a) :
    (pushArc f a δ hδ).resCap a = f.resCap a - δ := by
  rcases a with ⟨u, v, b⟩
  cases b
  · simp [Pseudoflow.resCap, pushArc]
  · simp only [Pseudoflow.resCap, pushArc, ↓reduceIte, and_self]
    have hle := f.le_cap u v
    simp only [Pseudoflow.resCap, ↓reduceIte] at hδ
    omega

private theorem pushArc_preserves_epsOptimal {n : ℕ} {M : CostNetwork (Fin n) ℤ}
    {f : Pseudoflow M} {π : Fin n → ℤ} {ε : ℤ} (hε : 0 ≤ ε) (hopt : f.IsEpsOptimal π ε)
    {a : ResArc (Fin n)} (hadm : f.IsAdmissible π a) {δ : ℕ} (hδ : δ ≤ f.resCap a) :
    (pushArc f a δ hδ).IsEpsOptimal π ε := by
  intro b hb
  rcases pushArc_resCap_pos_imp hδ hb with hfb | rfl
  · exact hopt b hfb
  · rw [resReducedCost_flipArc]
    have := hadm.2
    omega

private theorem pushArc_preserves_not_admissible {n : ℕ} {M : CostNetwork (Fin n) ℤ}
    {f : Pseudoflow M} {π : Fin n → ℤ} {a b : ResArc (Fin n)} (hadm : f.IsAdmissible π a)
    {δ : ℕ} (hδ : δ ≤ f.resCap a) (hnb : ¬ f.IsAdmissible π b) :
    ¬ (pushArc f a δ hδ).IsAdmissible π b := by
  intro ⟨hbcap, hbrc⟩
  rcases pushArc_resCap_pos_imp hδ hbcap with hfb | rfl
  · exact hnb ⟨hfb, hbrc⟩
  · rw [resReducedCost_flipArc] at hbrc
    have := hadm.2
    omega

private theorem pushArc_preserves_admissibleOrdered {n : ℕ} {M : CostNetwork (Fin n) ℤ}
    {f : Pseudoflow M} {π : Fin n → ℤ} {ord : List (Fin n)}
    (hord : AdmissibleOrdered f π ord) {a : ResArc (Fin n)} (hadm : f.IsAdmissible π a)
    {δ : ℕ} (hδ : δ ≤ f.resCap a) :
    AdmissibleOrdered (pushArc f a δ hδ) π ord := by
  refine ⟨hord.1, hord.2.1, fun b hb => ?_⟩
  rcases pushArc_resCap_pos_imp hδ hb.1 with hfb | rfl
  · exact hord.2.2 b ⟨hfb, hb.2⟩
  · exfalso
    have h1 := hb.2
    rw [resReducedCost_flipArc] at h1
    have := hadm.2
    omega

private theorem mem_slotArc_iff {n : ℕ} {u : Fin n} (a : ResArc (Fin n)) (hsrc : a.src = u) :
    ∃ (j : ℕ) (hj : j < 2 * n), slotArc u j hj = a := by
  rcases a with ⟨s, v, b⟩
  dsimp only at hsrc
  subst hsrc
  cases b
  · refine ⟨n + v.val, by omega, ?_⟩
    have hnot : ¬ n + v.val < n := by omega
    simp only [slotArc, dite_eq_right hnot, Nat.add_sub_cancel_left, Fin.eta]
  · refine ⟨v.val, by omega, ?_⟩
    simp only [slotArc, dite_eq_left v.isLt, Fin.eta]

private theorem admissible_ne_endpoints {n : ℕ} {M : CostNetwork (Fin n) ℤ}
    {f : Pseudoflow M} {π : Fin n → ℤ} {ord : List (Fin n)}
    (hord : AdmissibleOrdered f π ord) {a : ResArc (Fin n)} (ha : f.IsAdmissible π a) :
    a.src ≠ a.dst := by
  intro heq
  have hlt := hord.2.2 a ha
  rw [heq] at hlt
  exact Nat.lt_irrefl _ hlt

private theorem ord_length_eq {n : ℕ} {ord : List (Fin n)} (hnd : ord.Nodup)
    (hmem : ∀ v : Fin n, v ∈ ord) : ord.length = n := by
  have hfs : ord.toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun v => List.mem_toFinset.mpr (hmem v)
  rw [← List.toFinset_card_of_nodup hnd, hfs, Finset.card_univ, Fintype.card_fin]

private theorem ord_split_at {α : Type*} {ord : List α} {pos : ℕ} {u : α}
    (hget : ord[pos]? = some u) :
    ord.take pos ++ u :: ord.drop (pos + 1) = ord := by
  have hlt : pos < ord.length := (List.getElem?_eq_some_iff.mp hget).1
  have hu : ord[pos]'hlt = u := (List.getElem?_eq_some_iff.mp hget).2
  have hdrop : ord.drop pos = u :: ord.drop (pos + 1) := by
    rw [List.drop_eq_getElem_cons hlt, hu]
  rw [← hdrop, List.take_append_drop]

private theorem moveToFront_eq_cons {α : Type*} {ord : List α} {pos : ℕ} {u : α}
    (hget : ord[pos]? = some u) :
    moveToFront ord pos = u :: (ord.take pos ++ ord.drop (pos + 1)) := by
  simp [moveToFront, hget]

private theorem moveToFront_nodup_mem {n : ℕ} {ord : List (Fin n)} (hnd : ord.Nodup)
    (hmem : ∀ v : Fin n, v ∈ ord) {pos : ℕ} {u : Fin n} (hget : ord[pos]? = some u) :
    (moveToFront ord pos).Nodup ∧ (∀ v : Fin n, v ∈ moveToFront ord pos) := by
  rw [moveToFront_eq_cons hget]
  have hsplit := ord_split_at hget
  rw [← hsplit] at hnd
  have h1 := List.nodup_append.mp hnd
  have h2 := List.nodup_cons.mp h1.2.1
  refine ⟨List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨h1.1, h2.2, fun a ha b hb =>
      h1.2.2 a ha b (List.mem_cons_of_mem u hb)⟩⟩, fun v => ?_⟩
  · intro hm
    rcases List.mem_append.mp hm with htake | hdrop
    · exact h1.2.2 u htake u List.mem_cons_self rfl
    · exact h2.1 hdrop
  · have hv := hmem v
    rw [← hsplit, List.mem_append, List.mem_cons] at hv
    simp only [List.mem_cons, List.mem_append]
    tauto

private theorem idxOf_append_left {α : Type*} [DecidableEq α] {l₁ l₂ : List α} {x : α}
    (hx : x ∈ l₁) : (l₁ ++ l₂).idxOf x = l₁.idxOf x := by
  induction l₁ with
  | nil => simp at hx
  | cons a t ih =>
    by_cases hax : a = x
    · subst hax
      simp [List.idxOf_cons_self]
    · have hxt : x ∈ t := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
      rw [List.cons_append, List.idxOf_cons_ne _ hax, List.idxOf_cons_ne _ hax, ih hxt]

private theorem idxOf_append_right {α : Type*} [DecidableEq α] {l₁ l₂ : List α} {x : α}
    (hx : x ∉ l₁) : (l₁ ++ l₂).idxOf x = l₁.length + l₂.idxOf x := by
  induction l₁ with
  | nil => simp
  | cons a t ih =>
    have hne : a ≠ x := fun h => hx (h ▸ List.mem_cons_self)
    have hnt : x ∉ t := fun h => hx (List.mem_cons_of_mem a h)
    rw [List.cons_append, List.idxOf_cons_ne _ hne, List.length_cons, ih hnt]
    omega

private theorem idxOf_getElem_of_nodup {α : Type*} [DecidableEq α] :
    ∀ {l : List α}, l.Nodup → ∀ (i : ℕ) (hi : i < l.length), l.idxOf (l[i]'hi) = i
  | [], _, _, hi => by simp at hi
  | a :: t, hnd, 0, _ => by simp [List.idxOf_cons_self]
  | a :: t, hnd, i + 1, hi => by
    have hnd' := List.nodup_cons.mp hnd
    have hlt : i < t.length := by simpa using hi
    have hne : a ≠ t[i]'hlt := fun heq => hnd'.1 (heq ▸ List.getElem_mem hlt)
    simp only [List.getElem_cons_succ, List.idxOf_cons_ne _ hne,
      idxOf_getElem_of_nodup hnd'.2 i hlt]

private theorem moveToFront_idxOf_lt {n : ℕ} {ord : List (Fin n)} (_hnd : ord.Nodup)
    {pos : ℕ} {u : Fin n} (hget : ord[pos]? = some u) {x y : Fin n}
    (hx : x ≠ u) (hy : y ≠ u) (hlt : ord.idxOf x < ord.idxOf y) :
    (moveToFront ord pos).idxOf x < (moveToFront ord pos).idxOf y := by
  rw [moveToFront_eq_cons hget]
  have hsplit := ord_split_at hget
  set A := ord.take pos
  set B := ord.drop (pos + 1)
  rw [← hsplit] at hlt
  rw [List.idxOf_cons_ne _ hx.symm, List.idxOf_cons_ne _ hy.symm]
  by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
  · rw [idxOf_append_left hxA, idxOf_append_left hyA] at hlt ⊢
    omega
  · rw [idxOf_append_left hxA, idxOf_append_right hyA]
    have hxlt : A.idxOf x < A.length := List.idxOf_lt_length_iff.mpr hxA
    omega
  · rw [idxOf_append_right hxA, idxOf_append_left hyA] at hlt
    have hylt : A.idxOf y < A.length := List.idxOf_lt_length_iff.mpr hyA
    omega
  · rw [idxOf_append_right hxA, idxOf_append_right hyA] at hlt ⊢
    rw [List.idxOf_cons_ne _ hx.symm, List.idxOf_cons_ne _ hy.symm] at hlt
    omega

private theorem relabel_preserves_invariants {n : ℕ} {M : CostNetwork (Fin n) ℤ} {ε : ℕ}
    {f : Pseudoflow M} {π : Fin n → ℤ} {ord : List (Fin n)} {pos : ℕ} {u : Fin n}
    (hopt : f.IsEpsOptimal π (ε : ℤ)) (hord : AdmissibleOrdered f π ord)
    (hget : ord[pos]? = some u)
    (hno_out : ∀ a : ResArc (Fin n), a.src = u → 0 < f.resCap a → 0 ≤ resReducedCost M π a) :
    let π' := Function.update π u (π u - (ε : ℤ))
    f.IsEpsOptimal π' (ε : ℤ) ∧
      AdmissibleOrdered f π' (moveToFront ord pos) ∧
      ∀ a : ResArc (Fin n), a.src ≠ u → ¬ f.IsAdmissible π a → ¬ f.IsAdmissible π' a := by
  dsimp only
  set π' := Function.update π u (π u - (ε : ℤ))
  have hrc : ∀ a : ResArc (Fin n),
      resReducedCost M π' a =
        resReducedCost M π a - (if a.src = u then (ε : ℤ) else 0) +
          (if a.dst = u then (ε : ℤ) else 0) := fun a => by
    unfold resReducedCost
    by_cases hs : a.src = u <;> by_cases hd : a.dst = u <;>
      simp [π', hs, hd] <;> omega
  have hopt' : f.IsEpsOptimal π' (ε : ℤ) := fun a ha => by
    rw [hrc a]
    by_cases hs : a.src = u <;> by_cases hd : a.dst = u
    · have := hopt a ha; simp [hs, hd]; omega
    · have := hno_out a hs ha; simp [hs, hd]; omega
    · have := hopt a ha; simp [hs, hd]; omega
    · have := hopt a ha; simp [hs, hd]; omega
  obtain ⟨hnd', hmem'⟩ := moveToFront_nodup_mem hord.1 hord.2.1 hget
  have hord' : AdmissibleOrdered f π' (moveToFront ord pos) := by
    refine ⟨hnd', hmem', fun a ⟨hacap, harc⟩ => ?_⟩
    rw [hrc a] at harc
    by_cases hd : a.dst = u
    · exfalso
      by_cases hs : a.src = u
      · have := hno_out a hs hacap; simp [hs, hd] at harc; omega
      · have := hopt a hacap; simp [hs, hd] at harc; omega
    · by_cases hs : a.src = u
      · rw [moveToFront_eq_cons hget, hs, List.idxOf_cons_self,
          List.idxOf_cons_ne _ (Ne.symm hd)]
        omega
      · simp only [hs, hd, ↓reduceIte, sub_zero, add_zero] at harc
        exact moveToFront_idxOf_lt hord.1 hget hs hd (hord.2.2 a ⟨hacap, harc⟩)
  refine ⟨hopt', hord', fun a hne hna ⟨hacap, harc⟩ => ?_⟩
  rw [hrc a] at harc
  by_cases hd : a.dst = u
  · have := hopt a hacap; simp [hne, hd] at harc; omega
  · simp only [hne, hd, ↓reduceIte, sub_zero, add_zero] at harc
    exact hna ⟨hacap, harc⟩

private def pseudoDiffRel {n : ℕ} {M : CostNetwork (Fin n) ℤ} (f₀ : M.Flow) (f : Pseudoflow M)
    (x y : Fin n) : Prop :=
  f.toFun x y < f₀ x y ∨ f₀ y x < f.toFun y x

private theorem exists_deficit_path {n : ℕ} {M : CostNetwork (Fin n) ℤ}
    {f₀ : M.Flow} {f : Pseudoflow M} {u : Fin n} (hpos : 0 < f.excess u) :
    ∃ w : Fin n, f.excess w < 0 ∧ Relation.ReflTransGen (pseudoDiffRel f₀ f) u w := by
  classical
  by_contra hnone
  push Not at hnone
  let S : Finset (Fin n) := Finset.univ.filter fun z =>
    Relation.ReflTransGen (pseudoDiffRel f₀ f) u z
  have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Relation.ReflTransGen.refl⟩
  have hsum_pos : 0 < ∑ x ∈ S, f.excess x :=
    Finset.sum_pos'
      (fun x hx => not_lt.mp fun hlt => hnone x hlt (Finset.mem_filter.mp hx).2) ⟨u, huS, hpos⟩
  have hex_diff : ∀ x : Fin n,
      f.excess x = ∑ y : Fin n,
        (((f.toFun y x : ℤ) - (f₀ y x : ℤ)) - ((f.toFun x y : ℤ) - (f₀ x y : ℤ))) := fun x => by
    have h0 := f₀.balance_eq x
    unfold Pseudoflow.excess
    simp only [Finset.sum_sub_distrib]
    omega
  have hcut : (∑ x ∈ S, f.excess x) =
      ∑ x ∈ S, ∑ y ∈ Finset.univ \ S,
        (((f.toFun y x : ℤ) - (f₀ y x : ℤ)) - ((f.toFun x y : ℤ) - (f₀ x y : ℤ))) := by
    rw [Finset.sum_congr rfl fun x _ => hex_diff x]
    exact sum_sdiff_antisymm S (fun x y => (f.toFun y x : ℤ) - (f₀ y x : ℤ))
  have hnonpos :
      (∑ x ∈ S, ∑ y ∈ Finset.univ \ S,
        (((f.toFun y x : ℤ) - (f₀ y x : ℤ)) - ((f.toFun x y : ℤ) - (f₀ x y : ℤ)))) ≤ 0 := by
    refine Finset.sum_nonpos fun x hx => Finset.sum_nonpos fun y hy => ?_
    have hnot : ¬ pseudoDiffRel f₀ f x y := fun hxy =>
      (Finset.mem_sdiff.mp hy).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hx).2.tail hxy⟩)
    unfold pseudoDiffRel at hnot
    omega
  omega

private theorem step_potential_diff_le {n : ℕ} {M : CostNetwork (Fin n) ℤ} {ε : ℕ}
    {f₀ : M.Flow} {π₀ : Fin n → ℤ} (hopt₀ : IsEpsOptimal M f₀ π₀ (2 * (ε : ℤ)))
    {f : Pseudoflow M} {π : Fin n → ℤ} {x y : Fin n} (hrel : pseudoDiffRel f₀ f x y)
    {c : ℤ} (hstep : ∀ a : ResArc (Fin n), a.src = x → a.dst = y → 0 < f.resCap a →
      c ≤ resReducedCost M π a) :
    (π₀ x - π x) - (π₀ y - π y) ≤ 2 * (ε : ℤ) - c := by
  rcases hrel with hlt | hlt
  · have hf_cap : 0 < f.resCap ⟨x, y, true⟩ := by
      have := f₀.le_cap x y; simp only [Pseudoflow.resCap, ↓reduceIte]; omega
    have hf0_cap : 0 < f₀.resCap ⟨y, x, false⟩ := by
      simp only [CostNetwork.Flow.resCap, Bool.false_eq_true, ↓reduceIte]; omega
    have h1 := hstep ⟨x, y, true⟩ rfl rfl hf_cap
    have h2 := hopt₀ ⟨y, x, false⟩ hf0_cap
    simp only [resReducedCost, CostNetwork.resCost, ↓reduceIte, Bool.false_eq_true] at h1 h2
    omega
  · have hf_cap : 0 < f.resCap ⟨x, y, false⟩ := by
      simp only [Pseudoflow.resCap, Bool.false_eq_true, ↓reduceIte]; omega
    have hf0_cap : 0 < f₀.resCap ⟨y, x, true⟩ := by
      have := f.le_cap y x; simp only [CostNetwork.Flow.resCap, ↓reduceIte]; omega
    have h1 := hstep ⟨x, y, false⟩ rfl rfl hf_cap
    have h2 := hopt₀ ⟨y, x, true⟩ hf0_cap
    simp only [resReducedCost, CostNetwork.resCost, ↓reduceIte, Bool.false_eq_true] at h1 h2
    omega

private theorem path_potential_telescope {n : ℕ} {M : CostNetwork (Fin n) ℤ} {ε : ℕ}
    {f₀ : M.Flow} {π₀ : Fin n → ℤ} (hopt₀ : IsEpsOptimal M f₀ π₀ (2 * (ε : ℤ)))
    {f : Pseudoflow M} {π : Fin n → ℤ} (hopt : f.IsEpsOptimal π (ε : ℤ)) :
    ∀ (p : List (Fin n)) (x y : Fin n),
      p.head? = some x → p.getLast? = some y →
      (∀ e ∈ p.consecutivePairs, pseudoDiffRel f₀ f e.fst e.snd) →
      (π₀ x - π x) - (π₀ y - π y) ≤ ((p.length - 1 : ℕ) : ℤ) * (3 * (ε : ℤ))
  | [], _, _, hh, _, _ => by simp at hh
  | [z], x, y, hh, hl, _ => by
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hh hl
    subst hh hl
    simp
  | z :: w :: qs, x, y, hh, hl, harcs => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    obtain rfl : z = x := hh
    have hlast' : (w :: qs).getLast? = some y := by simpa [List.getLast?_cons_cons] using hl
    have h1 := step_potential_diff_le hopt₀ (harcs (z, w) (by simp))
      (fun a _ _ ha => hopt a ha)
    have ih := path_potential_telescope hopt₀ hopt (w :: qs) w y rfl hlast'
      fun e he => harcs e (List.mem_cons_of_mem _ he)
    simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
    have hcast : ((qs.length + 1 : ℕ) : ℤ) = (qs.length : ℤ) + 1 := by omega
    rw [hcast]
    nlinarith

/-- Sharp first-arc path telescoping bound: right before relabeling active vertex `u`,
`π₀ u - π u + ε ≤ 3 * (n - 1) * ε`. -/
private theorem relabel_potential_drop_le {n : ℕ} {M : CostNetwork (Fin n) ℤ} {ε : ℕ}
    {f₀ : M.Flow} {π₀ : Fin n → ℤ} (hopt₀ : IsEpsOptimal M f₀ π₀ (2 * (ε : ℤ)))
    {f : Pseudoflow M} {π : Fin n → ℤ} (hopt : f.IsEpsOptimal π (ε : ℤ))
    (hdef : ∀ w, f.excess w < 0 → π w = π₀ w)
    {u : Fin n} (hpos : 0 < f.excess u)
    (hno_out : ∀ a : ResArc (Fin n), a.src = u → 0 < f.resCap a → 0 ≤ resReducedCost M π a) :
    π₀ u - π u + (ε : ℤ) ≤ (3 * (n - 1) : ℕ) * (ε : ℤ) := by
  obtain ⟨w, hw_neg, hreach⟩ := exists_deficit_path (f₀ := f₀) hpos
  obtain ⟨p, hnd, hh, hl, harcs⟩ := exists_nodup_list_of_reflTransGen hreach
  have huw : u ≠ w := fun heq => by subst heq; omega
  have hlen : p.length ≤ n := by
    simpa [Fintype.card_fin] using hnd.length_le_card
  cases p with
  | nil => simp at hh
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    obtain rfl : a = u := hh
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      exact absurd hl huw
    | cons v₁ qs =>
      have hlast' : (v₁ :: qs).getLast? = some w := by simpa [List.getLast?_cons_cons] using hl
      have hfirst := step_potential_diff_le hopt₀ (harcs (a, v₁) (by simp))
        (fun arc hs _ hcap => hno_out arc hs hcap)
      have htail := path_potential_telescope hopt₀ hopt (v₁ :: qs) v₁ w rfl hlast'
        fun e he => harcs e (List.mem_cons_of_mem _ he)
      have hpw : π w = π₀ w := hdef w hw_neg
      simp only [List.length_cons, Nat.add_sub_cancel] at htail hlen
      have hle_n : qs.length + 1 ≤ n - 1 := by omega
      have h1 : π₀ a - π a + (ε : ℤ) ≤ ((qs.length + 1 : ℕ) : ℤ) * (3 * (ε : ℤ)) := by
        push_cast
        linarith
      have h2 : ((qs.length + 1 : ℕ) : ℤ) * (3 * (ε : ℤ)) ≤
          ((n - 1 : ℕ) : ℤ) * (3 * (ε : ℤ)) :=
        mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hle_n) (by positivity)
      have h3 : ((n - 1 : ℕ) : ℤ) * (3 * (ε : ℤ)) = (3 * (n - 1) : ℕ) * (ε : ℤ) := by
        push_cast; ring
      omega

private structure DischargeInv {n : ℕ} (M : CostNetwork (Fin n) ℤ) (ε : ℕ) (f₀ : M.Flow)
    (π₀ : Fin n → ℤ) (ord₀ : List (Fin n)) (pos₀ : ℕ) (u : Fin n)
    (rel₀ : Fin n → ℕ) (nsp₀ : ℕ) (r : DischargeResult M) : Prop where
  epsOpt : r.flow.IsEpsOptimal r.pi (ε : ℤ)
  ordOk : AdmissibleOrdered r.flow r.pi (if r.didRelabel then moveToFront ord₀ pos₀ else ord₀)
  prefixInact : r.didRelabel = false →
    ∀ i < pos₀, ∀ x, ord₀[i]? = some x → r.flow.excess x ≤ 0
  curLe : ∀ x, r.cur x ≤ 2 * n
  curInv : ∀ x j (_hj : j < r.cur x) (hj2 : j < 2 * n),
    ¬ r.flow.IsAdmissible r.pi (slotArc x j hj2)
  deficitEq : ∀ w, r.flow.excess w < 0 → r.pi w = π₀ w
  piTrack : ∀ v, r.pi v = π₀ v - (r.relCount v : ℤ) * (ε : ℤ)
  relBound : ∀ v, r.relCount v ≤ 3 * (n - 1)
  relOther : ∀ v, v ≠ u → r.relCount v = rel₀ v
  relMono : rel₀ u ≤ r.relCount u
  relIf : r.didRelabel = true → rel₀ u + 1 ≤ r.relCount u
  relNot : r.didRelabel = false → r.relCount u = rel₀ u
  nspBound : r.nonsatPushes ≤ nsp₀ + (if r.flow.excess u ≤ 0 then 1 else 0)

private def uWork {n : ℕ} {M : CostNetwork (Fin n) ℤ} (u : Fin n)
    (r : DischargeResult M) : ℕ :=
  (3 * (n - 1) - r.relCount u) * (2 * n + 1) + (2 * n - r.cur u)

private def dischargeRank {n : ℕ} {M : CostNetwork (Fin n) ℤ} (u : Fin n)
    (r : DischargeResult M) : ℕ :=
  uWork u r + (if 0 < r.flow.excess u then 1 else 0)

private theorem discharge_of_not_pos {n : ℕ} (M : CostNetwork (Fin n) ℤ) (ε : ℕ) (u : Fin n)
    (r : DischargeResult M) (h : ¬ 0 < r.flow.excess u) :
    ∀ fuel, discharge M ε u fuel r = r
  | 0 => rfl
  | fuel + 1 => by simp [discharge, h]

private theorem discharge_succ_eq {n : ℕ} (M : CostNetwork (Fin n) ℤ) (ε : ℕ) (u : Fin n)
    (fuel : ℕ) (r : DischargeResult M) :
    discharge M ε u (fuel + 1) r = discharge M ε u fuel (discharge M ε u 1 r) := by
  conv_lhs => unfold discharge
  conv_rhs => rhs; unfold discharge
  by_cases hact : 0 < r.flow.excess u
  · simp only [hact, ↓reduceIte]
    by_cases hlt : r.cur u < 2 * n
    · simp only [hlt, ↓reduceDIte]
      split_ifs <;> rfl
    · simp only [hlt, ↓reduceDIte]; rfl
  · simp only [hact, ↓reduceIte]
    exact (discharge_of_not_pos M ε u r hact fuel).symm

private theorem curLe_update {n : ℕ} {cur : Fin n → ℕ} {u : Fin n} {val : ℕ}
    (hcur : ∀ x, cur x ≤ 2 * n) (hval : val ≤ 2 * n) (x : Fin n) :
    Function.update cur u val x ≤ 2 * n := by
  by_cases hxu : x = u
  · subst hxu; simpa using hval
  · simp [Function.update_of_ne hxu, hcur x]

private theorem idxOf_eq_of_getElem?_nodup {α : Type*} [DecidableEq α] {l : List α}
    (hnd : l.Nodup) {i : ℕ} {x : α} (hg : l[i]? = some x) : l.idxOf x = i := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hg
  exact idxOf_getElem_of_nodup hnd i hlt

private theorem discharge_push_step_inv {n : ℕ} {M : CostNetwork (Fin n) ℤ} {ε : ℕ}
    {f₀ : M.Flow} {π₀ : Fin n → ℤ}
    {ord₀ : List (Fin n)} {pos₀ : ℕ} {u : Fin n} (hget : ord₀[pos₀]? = some u)
    {rel₀ : Fin n → ℕ} {nsp₀ : ℕ} (r : DischargeResult M)
    (hinv : DischargeInv M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀ r) (hact : 0 < r.flow.excess u)
    (hlt : r.cur u < 2 * n)
    (hadm : 0 < r.flow.resCap (slotArc u (r.cur u) hlt) ∧
      resReducedCost M r.pi (slotArc u (r.cur u) hlt) < 0) :
    let r₁ := discharge M ε u 1 r
    DischargeInv M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀ r₁ ∧
    dischargeRank u r₁ < dischargeRank u r ∧
    (r₁.flow.excess u ≤ 0 ∨ uWork u r₁ + 1 ≤ uWork u r) ∧
    uWork u r₁ ≤ uWork u r ∧
    (∀ v, v ≠ u → r₁.cur v = r.cur v) := by
  set a := slotArc u (r.cur u) hlt
  set rcCap := r.flow.resCap a
  have ha_adm : r.flow.IsAdmissible r.pi a := hadm
  have hne_end : a.src ≠ a.dst := admissible_ne_endpoints hinv.ordOk ha_adm
  have ha_src : a.src = u := by simp only [a, slotArc]; split_ifs <;> rfl
  set exNat := (r.flow.excess u).toNat
  set δ := min exNat rcCap
  have hδ_pos : 0 < δ := lt_min (by omega) hadm.1
  set f' := pushArc r.flow a δ (Nat.min_le_right _ _)
  set cur' := if δ = rcCap then Function.update r.cur u (r.cur u + 1) else r.cur
  set nsp' := if δ < rcCap then r.nonsatPushes + 1 else r.nonsatPushes
  have hex_u : f'.excess u = r.flow.excess u - (δ : ℤ) := by
    simpa only [ha_src, ha_src ▸ hne_end, ↓reduceIte, add_zero] using
      pseudoflow_excess_pushArc r.flow hne_end δ (Nat.min_le_right _ _) u
  have hex_other : ∀ x, x ≠ u → r.flow.excess x ≤ f'.excess x := fun x hxu => by
    have hpush : f'.excess x = r.flow.excess x - (if x = a.src then (δ : ℤ) else 0) +
        (if x = a.dst then (δ : ℤ) else 0) :=
      pseudoflow_excess_pushArc r.flow hne_end δ (Nat.min_le_right _ _) x
    rw [ite_eq_right (ha_src.symm ▸ hxu), sub_zero] at hpush
    split_ifs at hpush <;> omega
  have hex_u_nonneg : 0 ≤ f'.excess u :=
    hex_u.symm ▸ sub_nonneg.mpr
      (le_trans (Int.ofNat_le.mpr (Nat.min_le_left exNat rcCap)) (by omega))
  have hinv' : DischargeInv M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀
      ⟨f', r.pi, cur', r.relCount, nsp', r.didRelabel⟩ :=
    { epsOpt := pushArc_preserves_epsOptimal (Int.natCast_nonneg ε) hinv.epsOpt ha_adm
        (Nat.min_le_right _ _)
      ordOk := pushArc_preserves_admissibleOrdered hinv.ordOk ha_adm (Nat.min_le_right _ _)
      prefixInact := fun (hrel : r.didRelabel = false) i hi x hgx => by
        have hord_raw : AdmissibleOrdered r.flow r.pi ord₀ := by
          simpa only [hrel, Bool.false_eq_true, ↓reduceIte] using hinv.ordOk
        have hord_u := idxOf_eq_of_getElem?_nodup hord_raw.1 hget
        have hord_x := idxOf_eq_of_getElem?_nodup hord_raw.1 hgx
        have hxa_dst : x ≠ a.dst := fun heq => by
          have := hord_raw.2.2 a ha_adm
          rw [ha_src, ← heq, hord_u, hord_x] at this
          omega
        have hxs : x ≠ a.src := ha_src.symm ▸ fun heq => by
          rw [heq, hord_u] at hord_x
          omega
        have hsame := pseudoflow_excess_pushArc r.flow hne_end δ (Nat.min_le_right _ _) x
        rw [ite_eq_right hxs, ite_eq_right hxa_dst, sub_zero, add_zero] at hsame
        exact hsame.symm ▸ hinv.prefixInact hrel i hi x hgx
      curLe := fun x => by
        by_cases hsat : δ = rcCap <;>
          simp [cur', hsat, curLe_update hinv.curLe (val := r.cur u + 1) (by omega), hinv.curLe]
      curInv := fun x j hj hj2 => by
        dsimp only [cur'] at hj
        split_ifs at hj with hsat
        · by_cases hxu : x = u
          · subst hxu
            simp only [Function.update_self] at hj
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
            · exact pushArc_preserves_not_admissible ha_adm (Nat.min_le_right _ _)
                (hinv.curInv x j hj' hj2)
            · intro ⟨hcap', _⟩
              have h0 : f'.resCap a = 0 := by
                rw [show f' = pushArc r.flow a δ _ from rfl, pushArc_resCap_self,
                  hsat, Nat.sub_self]
              rw [show slotArc x (r.cur x) hj2 = a from rfl, h0] at hcap'
              omega
          · exact pushArc_preserves_not_admissible ha_adm (Nat.min_le_right _ _)
              (hinv.curInv x j (by simpa only [Function.update_of_ne hxu] using hj) hj2)
        · exact pushArc_preserves_not_admissible ha_adm (Nat.min_le_right _ _)
            (hinv.curInv x j hj hj2)
      deficitEq := fun w (hw : f'.excess w < 0) =>
        hinv.deficitEq w (lt_of_le_of_lt
          (hex_other w fun heq => absurd (heq ▸ hex_u_nonneg) (not_le.mpr hw)) hw)
      piTrack := hinv.piTrack, relBound := hinv.relBound, relOther := hinv.relOther,
      relMono := hinv.relMono, relIf := hinv.relIf, relNot := hinv.relNot,
      nspBound := by
        have hnsp := hinv.nspBound
        simp only [show ¬ r.flow.excess u ≤ 0 by omega, ↓reduceIte, add_zero] at hnsp
        dsimp only [nsp']
        split_ifs <;> omega }
  have hr1 : discharge M ε u 1 r = ⟨f', r.pi, cur', r.relCount, nsp', r.didRelabel⟩ := by
    simp only [discharge, hact, ↓reduceIte, hlt, ↓reduceDIte]
    exact ite_eq_left hadm
  rw [hr1]
  by_cases hsat : δ = rcCap
  · have hcu : cur' = Function.update r.cur u (r.cur u + 1) := ite_eq_left hsat
    have huw : uWork u ⟨f', r.pi, cur', r.relCount, nsp', r.didRelabel⟩ + 1 = uWork u r := by
      simp only [uWork, hcu, Function.update_self]
      omega
    refine ⟨hinv', ?_, Or.inr (by omega), by omega, fun v hvu => by
        change cur' v = r.cur v
        rw [hcu, Function.update_of_ne hvu]⟩
    simp only [dischargeRank, hact, ↓reduceIte]
    split_ifs <;> omega
  · have hcu : cur' = r.cur := ite_eq_right hsat
    have hδ_eq : δ = exNat := by omega
    refine ⟨hinv', ?_, Or.inl (show f'.excess u ≤ 0 by omega), by simp [uWork, hcu],
      fun v _ => congrFun hcu v⟩
    simp only [dischargeRank, uWork, hcu, hact, show ¬ 0 < f'.excess u by omega, ↓reduceIte]
    omega

private theorem discharge_relabel_step_inv {n : ℕ} {M : CostNetwork (Fin n) ℤ} {ε : ℕ} (hε : 0 < ε)
    {f₀ : M.Flow} {π₀ : Fin n → ℤ} (hopt₀ : IsEpsOptimal M f₀ π₀ (2 * (ε : ℤ)))
    {ord₀ : List (Fin n)} {pos₀ : ℕ} {u : Fin n} (hget : ord₀[pos₀]? = some u)
    {rel₀ : Fin n → ℕ} {nsp₀ : ℕ} (r : DischargeResult M)
    (hinv : DischargeInv M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀ r) (hact : 0 < r.flow.excess u)
    (hlt : ¬ r.cur u < 2 * n) :
    let r₁ := discharge M ε u 1 r
    DischargeInv M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀ r₁ ∧
    dischargeRank u r₁ < dischargeRank u r ∧
    (r₁.flow.excess u ≤ 0 ∨ uWork u r₁ + 1 ≤ uWork u r) ∧
    uWork u r₁ ≤ uWork u r ∧
    (∀ v, v ≠ u → r₁.cur v = r.cur v) := by
  have hcur_eq : r.cur u = 2 * n := le_antisymm (hinv.curLe u) (not_lt.mp hlt)
  have hno_out : ∀ a : ResArc (Fin n), a.src = u → 0 < r.flow.resCap a →
      0 ≤ resReducedCost M r.pi a := fun a hs hcap => by
    obtain ⟨j, hj, hslot⟩ := mem_slotArc_iff a hs
    have hna := hinv.curInv u j (hcur_eq ▸ hj) hj
    rw [hslot] at hna
    exact not_lt.mp fun hlt0 => hna ⟨hcap, hlt0⟩
  have hdrop := relabel_potential_drop_le hopt₀ hinv.epsOpt hinv.deficitEq hact hno_out
  have hrel_lt : r.relCount u + 1 ≤ 3 * (n - 1) := by
    have htr := hinv.piTrack u
    have hmul : ((r.relCount u + 1 : ℕ) : ℤ) * (ε : ℤ) ≤
        ((3 * (n - 1) : ℕ) : ℤ) * (ε : ℤ) := by
      push_cast at htr hdrop ⊢
      linarith
    exact Int.ofNat_le.mp (le_of_mul_le_mul_right hmul (Int.natCast_pos.mpr hε))
  have hord_relabel :
      AdmissibleOrdered r.flow (Function.update r.pi u (r.pi u - (ε : ℤ)))
        (moveToFront ord₀ pos₀) ∧
      r.flow.IsEpsOptimal (Function.update r.pi u (r.pi u - (ε : ℤ))) (ε : ℤ) ∧
      ∀ a : ResArc (Fin n), a.src ≠ u → ¬ r.flow.IsAdmissible r.pi a →
        ¬ r.flow.IsAdmissible (Function.update r.pi u (r.pi u - (ε : ℤ))) a := by
    let ord₁ := if r.didRelabel then moveToFront ord₀ pos₀ else ord₀
    let p₁ := if r.didRelabel then 0 else pos₀
    have hget₁ : ord₁[p₁]? = some u := by
      cases hdid : r.didRelabel
      · simpa only [ord₁, p₁, hdid, Bool.false_eq_true, ↓reduceIte] using hget
      · simp only [ord₁, p₁, hdid, ↓reduceIte, moveToFront_eq_cons hget]
        rfl
    have hmtf : moveToFront ord₁ p₁ = moveToFront ord₀ pos₀ := by
      cases hdid : r.didRelabel
      · simp [ord₁, p₁, hdid]
      · simp only [ord₁, p₁, hdid, ↓reduceIte]
        rw [moveToFront_eq_cons hget]
        simp [moveToFront]
    obtain ⟨h1, h2, h3⟩ := relabel_preserves_invariants hinv.epsOpt hinv.ordOk hget₁ hno_out
    exact ⟨hmtf ▸ h2, h1, h3⟩
  have hinv' : DischargeInv M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀
      ⟨r.flow, Function.update r.pi u (r.pi u - (ε : ℤ)), Function.update r.cur u 0,
        Function.update r.relCount u (r.relCount u + 1), r.nonsatPushes, true⟩ :=
    { epsOpt := hord_relabel.2.1
      ordOk := by simpa only [↓reduceIte] using hord_relabel.1
      prefixInact := fun h => by simp at h
      curLe := curLe_update hinv.curLe (Nat.zero_le _)
      curInv := fun x j hj hj2 => by
        by_cases hxu : x = u
        · subst hxu
          simp only [Function.update_self] at hj
          omega
        · have hsrc_ne : (slotArc x j hj2).src ≠ u := by
            simp only [slotArc]
            split_ifs <;> exact hxu
          exact hord_relabel.2.2 _ hsrc_ne
            (hinv.curInv x j (by simpa only [Function.update_of_ne hxu] using hj) hj2)
      deficitEq := fun w hw => by
        dsimp only at hw
        have hwu : w ≠ u := fun heq => by
          rw [heq] at hw
          omega
        simpa only [Function.update_of_ne hwu] using hinv.deficitEq w hw
      piTrack := fun v => by
        by_cases hvu : v = u
        · subst hvu
          simp only [Function.update_self, hinv.piTrack v]
          push_cast
          ring
        · simpa only [Function.update_of_ne hvu] using hinv.piTrack v
      relBound := fun v => by
        by_cases hvu : v = u
        · subst hvu
          simpa only [Function.update_self] using hrel_lt
        · simpa only [Function.update_of_ne hvu] using hinv.relBound v
      relOther := fun v hvu => by
        simpa only [Function.update_of_ne hvu] using hinv.relOther v hvu
      relMono := by simpa only [Function.update_self] using Nat.le_succ_of_le hinv.relMono
      relIf := fun _ => by simpa only [Function.update_self] using Nat.succ_le_succ hinv.relMono
      relNot := fun h => by simp at h
      nspBound := hinv.nspBound }
  have hr1 : discharge M ε u 1 r =
      ⟨r.flow, Function.update r.pi u (r.pi u - (ε : ℤ)), Function.update r.cur u 0,
        Function.update r.relCount u (r.relCount u + 1), r.nonsatPushes, true⟩ := by
    simp only [discharge, hact, ↓reduceIte, hlt, ↓reduceDIte]
  have huw : uWork u (discharge M ε u 1 r) + 1 = uWork u r := by
    rw [hr1]
    unfold uWork
    simp only [Function.update_self, hcur_eq, Nat.sub_self, Nat.sub_zero, add_zero]
    have hsub : 3 * (n - 1) - r.relCount u = (3 * (n - 1) - (r.relCount u + 1)) + 1 := by omega
    rw [hsub, Nat.add_mul, one_mul]
    omega
  rw [hr1] at huw ⊢
  refine ⟨hinv', ?_, Or.inr (by omega), by omega, fun v hvu => by
      simp only [Function.update_of_ne hvu]⟩
  unfold dischargeRank
  simp only [hact, ↓reduceIte]
  omega

private theorem discharge_step_inv {n : ℕ} {M : CostNetwork (Fin n) ℤ} {ε : ℕ} (hε : 0 < ε)
    {f₀ : M.Flow} {π₀ : Fin n → ℤ} (hopt₀ : IsEpsOptimal M f₀ π₀ (2 * (ε : ℤ)))
    {ord₀ : List (Fin n)} {pos₀ : ℕ} {u : Fin n} (hget : ord₀[pos₀]? = some u)
    {rel₀ : Fin n → ℕ} {nsp₀ : ℕ} (r : DischargeResult M)
    (hinv : DischargeInv M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀ r) (hact : 0 < r.flow.excess u) :
    let r₁ := discharge M ε u 1 r
    DischargeInv M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀ r₁ ∧
    dischargeRank u r₁ < dischargeRank u r ∧
    (r₁.flow.excess u ≤ 0 ∨ uWork u r₁ + 1 ≤ uWork u r) ∧
    uWork u r₁ ≤ uWork u r ∧
    (∀ v, v ≠ u → r₁.cur v = r.cur v) := by
  by_cases hlt : r.cur u < 2 * n
  · by_cases hadm : 0 < r.flow.resCap (slotArc u (r.cur u) hlt) ∧
        resReducedCost M r.pi (slotArc u (r.cur u) hlt) < 0
    · exact discharge_push_step_inv hget r hinv hact hlt hadm
    · have hr1 : discharge M ε u 1 r =
          ⟨r.flow, r.pi, Function.update r.cur u (r.cur u + 1), r.relCount,
            r.nonsatPushes, r.didRelabel⟩ := by
        simp only [discharge, hact, ↓reduceIte, hlt, ↓reduceDIte, hadm]
      have hinv' : DischargeInv M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀ (discharge M ε u 1 r) := by
        rw [hr1]
        exact { hinv with
          curLe := curLe_update hinv.curLe (by omega)
          curInv := fun x j hj hj2 => by
            by_cases hxu : x = u
            · subst hxu
              simp only [Function.update_self] at hj
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
              · exact hinv.curInv x j hj' hj2
              · exact hadm
            · simp only [Function.update_of_ne hxu] at hj
              exact hinv.curInv x j hj hj2 }
      refine ⟨hinv', ?_, Or.inr ?_, ?_, fun v hvu => by
          rw [hr1]
          simp only [Function.update_of_ne hvu]⟩
      · rw [hr1]
        unfold dischargeRank uWork
        simp only [Function.update_self, hact, ↓reduceIte]
        omega
      · rw [hr1]
        unfold uWork
        simp only [Function.update_self]
        omega
      · rw [hr1]
        unfold uWork
        simp only [Function.update_self]
        omega
  · exact discharge_relabel_step_inv hε hopt₀ hget r hinv hact hlt

private theorem discharge_spec {n : ℕ} {M : CostNetwork (Fin n) ℤ} {ε : ℕ} (hε : 0 < ε)
    {f₀ : M.Flow} {π₀ : Fin n → ℤ} (hopt₀ : IsEpsOptimal M f₀ π₀ (2 * (ε : ℤ)))
    {ord₀ : List (Fin n)} {pos₀ : ℕ} {u : Fin n} (hget : ord₀[pos₀]? = some u)
    {rel₀ : Fin n → ℕ} {nsp₀ : ℕ} :
    ∀ (fuel : ℕ) (r : DischargeResult M),
      DischargeInv M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀ r →
      dischargeRank u r ≤ fuel →
      let r' := discharge M ε u fuel r
      DischargeInv M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀ r' ∧ r'.flow.excess u ≤ 0
  | 0, r, hinv, hrank => by
    unfold dischargeRank at hrank
    have hnot : ¬ 0 < r.flow.excess u := fun hpos => by simp [hpos] at hrank
    exact ⟨hinv, not_lt.mp hnot⟩
  | fuel + 1, r, hinv, hrank => by
    rw [discharge_succ_eq]
    by_cases hact : 0 < r.flow.excess u
    · obtain ⟨hinv₁, hrank₁, _, _, _⟩ := discharge_step_inv hε hopt₀ hget r hinv hact
      exact discharge_spec hε hopt₀ hget fuel _ hinv₁ (by omega)
    · rw [discharge_of_not_pos M ε u r hact 1, discharge_of_not_pos M ε u r hact fuel]
      exact ⟨hinv, not_lt.mp hact⟩

private theorem discharge_cur_other_and_uWork {n : ℕ} {M : CostNetwork (Fin n) ℤ} {ε : ℕ}
    (hε : 0 < ε) {f₀ : M.Flow} {π₀ : Fin n → ℤ} (hopt₀ : IsEpsOptimal M f₀ π₀ (2 * (ε : ℤ)))
    {ord₀ : List (Fin n)} {pos₀ : ℕ} {u : Fin n} (hget : ord₀[pos₀]? = some u)
    {rel₀ : Fin n → ℕ} {nsp₀ : ℕ} :
    ∀ (fuel : ℕ) (r : DischargeResult M),
      DischargeInv M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀ r →
      let r' := discharge M ε u fuel r
      uWork u r' ≤ uWork u r ∧ ∀ v, v ≠ u → r'.cur v = r.cur v
  | 0, _, _ => ⟨le_rfl, fun _ _ => rfl⟩
  | fuel + 1, r, hinv => by
    rw [discharge_succ_eq]
    by_cases hact : 0 < r.flow.excess u
    · obtain ⟨hinv₁, _, _, huw₁, hcur₁⟩ := discharge_step_inv hε hopt₀ hget r hinv hact
      obtain ⟨huw₂, hcur₂⟩ := discharge_cur_other_and_uWork hε hopt₀ hget fuel _ hinv₁
      exact ⟨huw₂.trans huw₁, fun v hvu => (hcur₂ v hvu).trans (hcur₁ v hvu)⟩
    · rw [discharge_of_not_pos M ε u r hact 1, discharge_of_not_pos M ε u r hact fuel]
      exact ⟨le_rfl, fun _ _ => rfl⟩

private structure RefineInv {n : ℕ} (M : CostNetwork (Fin n) ℤ) (ε : ℕ) (f₀ : M.Flow)
    (π₀ : Fin n → ℤ) (st : RefineState M) : Prop where
  epsOpt : st.flow.IsEpsOptimal st.pi (ε : ℤ)
  ordOk : AdmissibleOrdered st.flow st.pi st.ord
  posLe : st.pos ≤ n
  prefixInact : ∀ i < st.pos, ∀ x, st.ord[i]? = some x → st.flow.excess x ≤ 0
  curLe : ∀ x, st.cur x ≤ 2 * n
  curInv : ∀ x j (_hj : j < st.cur x) (hj2 : j < 2 * n),
    ¬ st.flow.IsAdmissible st.pi (slotArc x j hj2)
  deficitEq : ∀ w, st.flow.excess w < 0 → st.pi w = π₀ w
  piTrack : ∀ v, st.pi v = π₀ v - (st.relCount v : ℤ) * (ε : ℤ)
  relBound : ∀ v, st.relCount v ≤ 3 * (n - 1)
  nspBound : st.nonsatPushes ≤ (∑ v : Fin n, st.relCount v) * (n - 1) + st.pos

private def refineRank {n : ℕ} {M : CostNetwork (Fin n) ℤ} (st : RefineState M) : ℕ :=
  (3 * n * (n - 1) - ∑ v : Fin n, st.relCount v) * n + (n - st.pos)

private theorem sum_relCount_le {n : ℕ} {rel : Fin n → ℕ}
    (hb : ∀ v, rel v ≤ 3 * (n - 1)) : (∑ v : Fin n, rel v) ≤ 3 * n * (n - 1) := by
  calc (∑ v : Fin n, rel v)
      ≤ ∑ _ : Fin n, 3 * (n - 1) := Finset.sum_le_sum fun v _ => hb v
    _ = n * (3 * (n - 1)) := by simp
    _ = 3 * n * (n - 1) := by ring

private theorem sum_fin_add_of_eq_other {n : ℕ} {f₀ f₁ : Fin n → ℕ} {u : Fin n}
    (hother : ∀ v, v ≠ u → f₁ v = f₀ v) :
    (∑ v : Fin n, f₁ v) + f₀ u = (∑ v : Fin n, f₀ v) + f₁ u := by
  rw [← Finset.add_sum_erase Finset.univ f₁ (Finset.mem_univ u),
    ← Finset.add_sum_erase Finset.univ f₀ (Finset.mem_univ u),
    Finset.sum_congr rfl fun v hv => hother v (Finset.mem_erase.mp hv).1]
  ring

private theorem sum_relCount_ge_of_inc {n : ℕ} {rel₀ rel₁ : Fin n → ℕ} {u : Fin n}
    (hother : ∀ v, v ≠ u → rel₁ v = rel₀ v) (hinc : rel₀ u + 1 ≤ rel₁ u) :
    (∑ v : Fin n, rel₀ v) + 1 ≤ ∑ v : Fin n, rel₁ v := by
  have := sum_fin_add_of_eq_other hother; omega

private def totalWork {n : ℕ} {M : CostNetwork (Fin n) ℤ} (st : RefineState M) : ℕ :=
  ∑ v : Fin n, ((3 * (n - 1) - st.relCount v) * (2 * n + 1) + (2 * n - st.cur v))

private def remRel {n : ℕ} {M : CostNetwork (Fin n) ℤ} (st : RefineState M) : ℕ :=
  3 * n * (n - 1) - ∑ v : Fin n, st.relCount v

private theorem refineLoop_of_not_lt {n : ℕ} (M : CostNetwork (Fin n) ℤ) (ε : ℕ)
    (st : RefineState M) (h : ¬ st.pos < n) :
    ∀ fuel, refineLoop M ε fuel st = st
  | 0 => rfl
  | fuel + 1 => by simp [refineLoop, h]

private theorem refineLoop_succ_eq {n : ℕ} (M : CostNetwork (Fin n) ℤ) (ε : ℕ)
    (fuel : ℕ) (st : RefineState M) :
    refineLoop M ε (fuel + 1) st = refineLoop M ε fuel (refineLoop M ε 1 st) := by
  conv_lhs => unfold refineLoop
  conv_rhs => rhs; unfold refineLoop
  by_cases hpos : st.pos < n
  · simp only [hpos, ↓reduceIte]
    cases hget : st.ord[st.pos]? with
    | none =>
      dsimp only [refineLoop]
      induction fuel with
      | zero => rfl
      | succ k _ => simp [refineLoop, hpos, hget]
    | some u => rfl
  · simp only [hpos, ↓reduceIte]
    exact (refineLoop_of_not_lt M ε st hpos fuel).symm

private theorem refineInv_to_dischargeInit {n : ℕ} {M : CostNetwork (Fin n) ℤ} {ε : ℕ}
    {f₀ : M.Flow} {π₀ : Fin n → ℤ} {st : RefineState M}
    (hinv : RefineInv M ε f₀ π₀ st) (u : Fin n) :
    let r₀ : DischargeResult M := ⟨st.flow, st.pi, st.cur, st.relCount, st.nonsatPushes, false⟩
    DischargeInv M ε f₀ π₀ st.ord st.pos u st.relCount st.nonsatPushes r₀ ∧
    dischargeRank u r₀ ≤ (3 * n + 1) * (2 * n + 1) + 2 := by
  intro r₀
  refine ⟨{ epsOpt := hinv.epsOpt
            ordOk := by simpa [r₀] using hinv.ordOk
            prefixInact := fun _ => hinv.prefixInact
            curLe := hinv.curLe
            curInv := hinv.curInv
            deficitEq := hinv.deficitEq
            piTrack := hinv.piTrack
            relBound := hinv.relBound
            relOther := fun _ _ => rfl
            relMono := le_rfl
            relIf := fun h => by simp [r₀] at h
            relNot := fun _ => rfl
            nspBound := by simp [r₀] }, ?_⟩
  unfold dischargeRank uWork
  have h1 : 3 * (n - 1) - st.relCount u ≤ 3 * n := by omega
  have h2 : (3 * (n - 1) - st.relCount u) * (2 * n + 1) ≤ 3 * n * (2 * n + 1) :=
    Nat.mul_le_mul_right _ h1
  have h3 : 2 * n - st.cur u ≤ 2 * n := Nat.sub_le _ _
  split_ifs <;> nlinarith

private abbrev refineNext {n : ℕ} {M : CostNetwork (Fin n) ℤ} (st : RefineState M)
    (res : DischargeResult M) : RefineState M :=
  if res.didRelabel then
    ⟨res.flow, res.pi, res.cur, moveToFront st.ord st.pos, 1, res.relCount, res.nonsatPushes⟩
  else
    ⟨res.flow, res.pi, res.cur, st.ord, st.pos + 1, res.relCount, res.nonsatPushes⟩

private theorem refineLoop_one_eq {n : ℕ} {M : CostNetwork (Fin n) ℤ} {ε : ℕ}
    {st : RefineState M} {u : Fin n} (hpos : st.pos < n) (hget : st.ord[st.pos]? = some u) :
    refineLoop M ε 1 st =
      refineNext st (discharge M ε u ((3 * n + 1) * (2 * n + 1) + 2)
        ⟨st.flow, st.pi, st.cur, st.relCount, st.nonsatPushes, false⟩) := by
  simp only [refineLoop, refineNext, hpos, ↓reduceIte, hget]

private theorem refine_step_inv {n : ℕ} {M : CostNetwork (Fin n) ℤ} {ε : ℕ} (hε : 0 < ε)
    {f₀ : M.Flow} {π₀ : Fin n → ℤ} (hopt₀ : IsEpsOptimal M f₀ π₀ (2 * (ε : ℤ)))
    (st : RefineState M) (hinv : RefineInv M ε f₀ π₀ st) (hpos : st.pos < n) :
    have hlen : st.ord.length = n := ord_length_eq hinv.ordOk.1 hinv.ordOk.2.1
    let u := st.ord[st.pos]'(hlen.symm ▸ hpos)
    let r₀ : DischargeResult M := ⟨st.flow, st.pi, st.cur, st.relCount, st.nonsatPushes, false⟩
    let res := discharge M ε u ((3 * n + 1) * (2 * n + 1) + 2) r₀
    let st' := refineLoop M ε 1 st
    RefineInv M ε f₀ π₀ st' ∧
    refineRank st' < refineRank st ∧
    totalWork st' ≤ totalWork st ∧
    totalWork st - totalWork st' = uWork u r₀ - uWork u res ∧
    (if res.didRelabel then remRel st' + 1 ≤ remRel st else remRel st' = remRel st) := by
  have hlen : st.ord.length = n := ord_length_eq hinv.ordOk.1 hinv.ordOk.2.1
  have hlt_ord : st.pos < st.ord.length := hlen.symm ▸ hpos
  set u := st.ord[st.pos]'hlt_ord
  have hget : st.ord[st.pos]? = some u := List.getElem?_eq_getElem hlt_ord
  let r₀ : DischargeResult M := ⟨st.flow, st.pi, st.cur, st.relCount, st.nonsatPushes, false⟩
  obtain ⟨hr₀_inv, hr₀_rank⟩ := refineInv_to_dischargeInit hinv u
  obtain ⟨hdis_inv, hex_u_le⟩ :=
    discharge_spec hε hopt₀ hget ((3 * n + 1) * (2 * n + 1) + 2) r₀ hr₀_inv hr₀_rank
  obtain ⟨huw_le, hcur_other⟩ :=
    discharge_cur_other_and_uWork hε hopt₀ hget ((3 * n + 1) * (2 * n + 1) + 2) r₀ hr₀_inv
  set res := discharge M ε u ((3 * n + 1) * (2 * n + 1) + 2) r₀
  have hnsp_res : res.nonsatPushes ≤ st.nonsatPushes + 1 := by
    simpa only [hex_u_le, ↓reduceIte] using hdis_inv.nspBound
  have htw_eq : ∀ (ord' : List (Fin n)) (pos' : ℕ),
      let st1 : RefineState M :=
        ⟨res.flow, res.pi, res.cur, ord', pos', res.relCount, res.nonsatPushes⟩
      totalWork st1 ≤ totalWork st ∧ totalWork st - totalWork st1 = uWork u r₀ - uWork u res := by
    intro ord' pos'
    have hsum := sum_fin_add_of_eq_other (u := u)
      (f₀ := fun v => (3 * (n - 1) - st.relCount v) * (2 * n + 1) + (2 * n - st.cur v))
      (f₁ := fun v => (3 * (n - 1) - res.relCount v) * (2 * n + 1) + (2 * n - res.cur v))
      fun v hvu => by simp only [hdis_inv.relOther v hvu, hcur_other v hvu, r₀]
    change _ ≤ _ ∧ _ - _ = uWork u r₀ - uWork u res
    unfold totalWork at hsum ⊢
    unfold uWork at huw_le ⊢
    dsimp only [r₀] at huw_le ⊢
    omega
  have mkInv : ∀ (ord' : List (Fin n)) (pos' : ℕ),
      AdmissibleOrdered res.flow res.pi ord' → pos' ≤ n →
      (∀ i < pos', ∀ x : Fin n, ord'[i]? = some x → res.flow.excess x ≤ 0) →
      res.nonsatPushes ≤ (∑ v : Fin n, res.relCount v) * (n - 1) + pos' →
      RefineInv M ε f₀ π₀ ⟨res.flow, res.pi, res.cur, ord', pos', res.relCount, res.nonsatPushes⟩ :=
    fun _ _ hord hple hpre hnsp =>
      { epsOpt := hdis_inv.epsOpt, ordOk := hord, posLe := hple, prefixInact := hpre,
        curLe := hdis_inv.curLe, curInv := hdis_inv.curInv, deficitEq := hdis_inv.deficitEq,
        piTrack := hdis_inv.piTrack, relBound := hdis_inv.relBound, nspBound := hnsp }
  have hloop1 : refineLoop M ε 1 st = refineNext st res := refineLoop_one_eq hpos hget
  dsimp only
  rw [hloop1, refineNext]
  cases hdid : res.didRelabel
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hord_res : AdmissibleOrdered res.flow res.pi st.ord := by
      simpa only [hdid, Bool.false_eq_true, ↓reduceIte] using hdis_inv.ordOk
    have hsum_eq : (∑ v : Fin n, res.relCount v) = ∑ v : Fin n, st.relCount v :=
      Finset.sum_congr rfl fun v _ =>
        if hvu : v = u then hvu ▸ hdis_inv.relNot hdid else hdis_inv.relOther v hvu
    have hinv' := mkInv st.ord (st.pos + 1) hord_res (by omega)
      (fun i hi x hgx => by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | rfl
        · exact hdis_inv.prefixInact hdid i hi' x hgx
        · rw [hget, Option.some.injEq] at hgx
          exact hgx ▸ hex_u_le)
      (by
        rw [hsum_eq]
        exact Nat.le_trans hnsp_res (Nat.add_le_add_right hinv.nspBound 1))
    obtain ⟨htw1, htw2⟩ := htw_eq st.ord (st.pos + 1)
    exact ⟨hinv', by simp only [refineRank, hsum_eq]; omega,
      htw1, htw2, by simp only [remRel, hsum_eq]⟩
  · simp only [↓reduceIte]
    have hord_res : AdmissibleOrdered res.flow res.pi (moveToFront st.ord st.pos) := by
      simpa only [hdid, ↓reduceIte] using hdis_inv.ordOk
    have hsum_inc : (∑ v : Fin n, st.relCount v) + 1 ≤ ∑ v : Fin n, res.relCount v :=
      sum_relCount_ge_of_inc hdis_inv.relOther (hdis_inv.relIf hdid)
    have hsum_le : (∑ v : Fin n, res.relCount v) ≤ 3 * n * (n - 1) :=
      sum_relCount_le hdis_inv.relBound
    have hinv' := mkInv (moveToFront st.ord st.pos) 1 hord_res (by omega)
      (fun i hi x hgx => by
        obtain rfl : i = 0 := by omega
        rw [moveToFront_eq_cons hget] at hgx
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hgx
        exact hgx ▸ hex_u_le)
      (by
        have h1 := Nat.mul_le_mul_right (n - 1) hsum_inc
        rw [Nat.add_mul, one_mul] at h1
        have := hinv.nspBound
        omega)
    obtain ⟨htw1, htw2⟩ := htw_eq (moveToFront st.ord st.pos) 1
    refine ⟨hinv', ?_, htw1, htw2, by simp only [remRel]; omega⟩
    have hmul := Nat.mul_le_mul_right n
      (show 3 * n * (n - 1) - ∑ v : Fin n, res.relCount v + 1 ≤
        3 * n * (n - 1) - ∑ v : Fin n, st.relCount v by omega)
    rw [Nat.add_mul, one_mul] at hmul
    simp only [refineRank]
    omega

private theorem refineLoop_spec {n : ℕ} {M : CostNetwork (Fin n) ℤ} {ε : ℕ} (hε : 0 < ε)
    {f₀ : M.Flow} {π₀ : Fin n → ℤ} (hopt₀ : IsEpsOptimal M f₀ π₀ (2 * (ε : ℤ))) :
    ∀ (fuel : ℕ) (st : RefineState M),
      RefineInv M ε f₀ π₀ st → refineRank st ≤ fuel →
      let st' := refineLoop M ε fuel st
      RefineInv M ε f₀ π₀ st' ∧ st'.pos = n
  | 0, st, hinv, hrank => by
    unfold refineRank at hrank
    have hle := hinv.posLe
    have hsub : n - st.pos ≤ 0 := Nat.le_of_add_left_le hrank
    simp only [refineLoop]
    exact ⟨hinv, by omega⟩
  | fuel + 1, st, hinv, hrank => by
    rw [refineLoop_succ_eq]
    by_cases hpos : st.pos < n
    · obtain ⟨hinv₁, hrank₁, _, _, _⟩ := refine_step_inv hε hopt₀ st hinv hpos
      exact refineLoop_spec hε hopt₀ fuel _ hinv₁ (by omega)
    · rw [refineLoop_of_not_lt M ε st hpos 1, refineLoop_of_not_lt M ε st hpos fuel]
      exact ⟨hinv, by have := hinv.posLe; omega⟩

private theorem refinePhase_inv {n : ℕ} {M : CostNetwork (Fin n) ℤ} {ε : ℕ} (hε : 0 < ε)
    {f₀ : M.Flow} {π₀ : Fin n → ℤ} (hopt : IsEpsOptimal M f₀ π₀ (2 * (ε : ℤ))) :
    RefineInv M ε f₀ π₀ (refinePhase M ε (ofFlow f₀) π₀) ∧
      (refinePhase M ε (ofFlow f₀) π₀).pos = n := by
  unfold refinePhase
  let st₀ : RefineState M :=
    ⟨saturateNeg M (ofFlow f₀) π₀, π₀, fun _ => 0, List.finRange n, 0, fun _ => 0, 0⟩
  have h0opt := saturateNeg_zero_optimal M (ofFlow f₀) π₀
  have hinv₀ : RefineInv M ε f₀ π₀ st₀ :=
    { epsOpt := fun a ha => by
        have h := h0opt a ha
        dsimp only [st₀]
        omega
      ordOk := ⟨List.nodup_finRange n, List.mem_finRange, fun a ⟨hcap, hlt⟩ => by
        have h := h0opt a hcap
        dsimp only [st₀] at hlt
        omega⟩
      posLe := Nat.zero_le n
      prefixInact := fun _ hi => by dsimp only [st₀] at hi; omega
      curLe := fun _ => Nat.zero_le _
      curInv := fun _ _ hj => by dsimp only [st₀] at hj; omega
      deficitEq := fun _ _ => rfl
      piTrack := fun _ => by simp [st₀]
      relBound := fun _ => Nat.zero_le _
      nspBound := by simp [st₀] }
  have hrank₀ : refineRank st₀ ≤ 3 * n * n * n + n + 1 := by
    unfold refineRank
    simp only [st₀, Finset.sum_const_zero, Nat.sub_zero]
    have h1 : 3 * n * (n - 1) * n ≤ 3 * n * n * n := by
      have hle : n - 1 ≤ n := Nat.sub_le n 1
      gcongr
    omega
  exact refineLoop_spec hε hopt (3 * n * n * n + n + 1) st₀ hinv₀ hrank₀

/-- **Sharp `3(n - 1)` per-vertex relabeling bound** ([GoldbergTarjan1990]):
when `(f₀, π₀)` is a `(2ε)`-optimal feasible flow (`0 < ε`), every vertex is relabeled at most
`3 * (n - 1)` times during `refinePhase M ε (ofFlow f₀) π₀`. -/
theorem relabel_count_le_three_mul_n {n : ℕ} {M : CostNetwork (Fin n) ℤ} {ε : ℕ} (hε : 0 < ε)
    {f₀ : M.Flow} {π₀ : Fin n → ℤ} (hopt : IsEpsOptimal M f₀ π₀ (2 * (ε : ℤ))) (v : Fin n) :
    (refinePhase M ε (ofFlow f₀) π₀).relCount v ≤ 3 * (n - 1) :=
  (refinePhase_inv hε hopt).1.relBound v

/-- Complete phase specification for `refinePhase M ε (ofFlow f₀) π₀`:
produces a feasible `ε`-optimal flow with valid admissible-DAG topological order, at most
`3 * n * (n - 1)` total relabels, at most `3 * n ^ 3` nonsaturating pushes, and per-vertex
potential decrease at most `3 * (n - 1) * ε`. -/
theorem refinePhase_spec {n : ℕ} {M : CostNetwork (Fin n) ℤ} {ε : ℕ} (hε : 0 < ε)
    {f₀ : M.Flow} {π₀ : Fin n → ℤ} (hopt : IsEpsOptimal M f₀ π₀ (2 * (ε : ℤ))) :
    let st := refinePhase M ε (ofFlow f₀) π₀
    (∀ v, st.flow.excess v = 0) ∧
      st.flow.IsEpsOptimal st.pi (ε : ℤ) ∧
      AdmissibleOrdered st.flow st.pi st.ord ∧
      (∑ v : Fin n, st.relCount v) ≤ 3 * n * (n - 1) ∧
      st.nonsatPushes ≤ 3 * n ^ 3 ∧
      (∀ v, 0 ≤ π₀ v - st.pi v ∧ π₀ v - st.pi v ≤ (3 * (n - 1) : ℕ) * (ε : ℤ)) := by
  obtain ⟨hinv, hpos⟩ := refinePhase_inv hε hopt
  set st := refinePhase M ε (ofFlow f₀) π₀
  have hle0 : ∀ v : Fin n, st.flow.excess v ≤ 0 := fun v => by
    have hmem : v ∈ st.ord := hinv.ordOk.2.1 v
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
    have hlen : st.ord.length = n := ord_length_eq hinv.ordOk.1 hinv.ordOk.2.1
    exact hinv.prefixInact i (by omega) v ((List.getElem?_eq_getElem hi).trans (congrArg some hget))
  have hex0 : ∀ v : Fin n, st.flow.excess v = 0 :=
    pseudoflow_excess_eq_zero_of_le_zero f₀ st.flow hle0
  have hsum_rel : (∑ v : Fin n, st.relCount v) ≤ 3 * n * (n - 1) :=
    sum_relCount_le hinv.relBound
  have hnsp : st.nonsatPushes ≤ 3 * n ^ 3 := by
    have h1 := hinv.nspBound
    rw [hpos] at h1
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at h1 ⊢; omega
    · have h2 : (∑ v : Fin n, st.relCount v) * (n - 1) ≤ 3 * n * (n - 1) * (n - 1) :=
        Nat.mul_le_mul_right (n - 1) hsum_rel
      have h3 : 3 * n * (n - 1) * (n - 1) + n ≤ 3 * n ^ 3 := by
        rcases n with _ | _ | k
        · omega
        · simp
        · have : 3 * (k + 2) * (k + 1) * (k + 1) + (k + 2) ≤ 3 * (k + 2) ^ 3 := by nlinarith
          simpa using this
      omega
  have hpi : ∀ v, 0 ≤ π₀ v - st.pi v ∧ π₀ v - st.pi v ≤ (3 * (n - 1) : ℕ) * (ε : ℤ) := fun v => by
    have htr := hinv.piTrack v
    have hrb := hinv.relBound v
    refine ⟨?_, ?_⟩
    · have : (0 : ℤ) ≤ (st.relCount v : ℤ) * (ε : ℤ) := by positivity
      omega
    · have hmul : (st.relCount v : ℤ) * (ε : ℤ) ≤ ((3 * (n - 1) : ℕ) : ℤ) * (ε : ℤ) :=
        mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hrb) (Int.natCast_nonneg ε)
      omega
  exact ⟨hex0, hinv.epsOpt, hinv.ordOk, hsum_rel, hnsp, hpi⟩

/-! #### Whole-algorithm scaling loop and geometric-series potential bound -/

/-- Outer halving cost-scaling loop running `refinePhase` while `1 < ε`. -/
private def costScaleLoop {n : ℕ} (M : CostNetwork (Fin n) ℤ) :
    ℕ → ℕ → Pseudoflow M → (Fin n → ℤ) → Pseudoflow M × (Fin n → ℤ)
  | 0, _, f, pi => (f, pi)
  | fuel + 1, ε, f, pi =>
    if 1 < ε then
      let ε' := ε / 2
      let st := refinePhase M ε' f pi
      costScaleLoop M fuel ε' st.flow st.pi
    else (f, pi)

/-- Maximum scaled absolute arc cost `max_{u,v} |(n + 1) * M.cost u v|`. -/
private def maxScaledCost {n : ℕ} (M : CostNetwork (Fin n) ℤ) : ℕ :=
  Finset.univ.sup fun p : Fin n × Fin n => ((scaledNetwork M).cost p.fst p.snd).natAbs

/-- Initial power-of-two scale `2 ^ (maxScaledCost M).size`. -/
private def initScale {n : ℕ} (M : CostNetwork (Fin n) ℤ) : ℕ :=
  2 ^ (maxScaledCost M).size

/-- Executable Goldberg–Tarjan integer cost-scaling algorithm on `M` starting from a pseudoflow
`f₀` (interpreted on `scaledNetwork M`, which shares capacities and balances with `M`). -/
def costScale {n : ℕ} (M : CostNetwork (Fin n) ℤ) (f₀ : Pseudoflow M) :
    Pseudoflow (scaledNetwork M) × (Fin n → ℤ) :=
  let Msc := scaledNetwork M
  let ε₀ := initScale M
  costScaleLoop Msc (maxScaledCost M).size ε₀ ⟨f₀.toFun, f₀.le_cap⟩ (fun _ => 0)

private theorem costScaleLoop_spec {n : ℕ} {M : CostNetwork (Fin n) ℤ} :
    ∀ (k : ℕ) (f₀ : M.Flow) (π₀ : Fin n → ℤ),
      IsEpsOptimal M f₀ π₀ ((2 ^ k : ℕ) : ℤ) →
      let res := costScaleLoop M k (2 ^ k) (ofFlow f₀) π₀
      (∀ v, res.fst.excess v = 0) ∧
        res.fst.IsEpsOptimal res.snd 1 ∧
        ∀ v, 0 ≤ π₀ v - res.snd v ∧
          π₀ v - res.snd v ≤ (3 * (n - 1) : ℕ) * (((2 ^ k - 1 : ℕ) : ℤ))
  | 0, f₀, π₀, hopt => by
    simp only [costScaleLoop, pow_zero, Nat.sub_self, Nat.cast_zero, mul_zero]
    refine ⟨fun v => ?_, fun a ha => hopt a ha, fun v => ⟨by omega, by omega⟩⟩
    have hbal := f₀.balance_eq v
    change M.balance v + (∑ u : Fin n, (f₀ u v : ℤ)) - (∑ w : Fin n, (f₀ v w : ℤ)) = 0
    omega
  | k + 1, f₀, π₀, hopt => by
    have hgt1 : 1 < 2 ^ (k + 1) := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ]
      omega
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by
      rw [pow_succ, Nat.mul_div_cancel _ (by decide)]
    have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hopt2 : IsEpsOptimal M f₀ π₀ (2 * ((2 ^ k : ℕ) : ℤ)) := by
      intro a ha
      have h := hopt a ha
      rw [pow_succ'] at h
      push_cast at h
      exact h
    obtain ⟨hex1, hopt1, _, _, _, hpi1⟩ := refinePhase_spec hpow_pos hopt2
    set st := refinePhase M (2 ^ k) (ofFlow f₀) π₀
    let f₁ : M.Flow := st.flow.toFlow hex1
    have hf₁_eq : ofFlow f₁ = st.flow := rfl
    have hf₁_opt : IsEpsOptimal M f₁ st.pi ((2 ^ k : ℕ) : ℤ) := fun a ha => hopt1 a ha
    have ih := costScaleLoop_spec k f₁ st.pi hf₁_opt
    simp only [costScaleLoop, hgt1, ↓reduceIte, hdiv]
    rw [← hf₁_eq]
    refine ⟨ih.1, ih.2.1, fun v => ?_⟩
    obtain ⟨hlo1, hhi1⟩ := hpi1 v
    obtain ⟨hlo2, hhi2⟩ := ih.2.2 v
    refine ⟨by linarith, ?_⟩
    have hpow_sub : ((2 ^ (k + 1) - 1 : ℕ) : ℤ) = ((2 ^ k : ℕ) : ℤ) + ((2 ^ k - 1 : ℕ) : ℤ) := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
      omega
    rw [hpow_sub, mul_add]
    linarith

private theorem two_pow_size_sub_one_le (m : ℕ) : 2 ^ m.size - 1 ≤ 2 * m := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · simp
  · have hs : 1 ≤ m.size := Nat.size_pos.mpr hpos
    have h1 : 2 ^ (m.size - 1) ≤ m := by
      have hlt : m.size - 1 < m.size := by omega
      exact (Nat.size_le.not.mp (not_le_of_gt hlt)) |> fun h => by
        exact Nat.le_of_not_lt h
    have h2 : 2 ^ m.size = 2 * 2 ^ (m.size - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hs, pow_succ']
    omega

private theorem isEpsOptimal_init_zero_pi {n : ℕ} (M : CostNetwork (Fin n) ℤ)
    (f₀Sc : (scaledNetwork M).Flow) :
    IsEpsOptimal (scaledNetwork M) f₀Sc (fun _ => 0) ((2 ^ (maxScaledCost M).size : ℕ) : ℤ) := by
  have hlt_pow : maxScaledCost M < 2 ^ (maxScaledCost M).size := Nat.lt_size_self _
  intro a _
  have ha_le : ((scaledNetwork M).resCost a).natAbs ≤ maxScaledCost M := by
    unfold maxScaledCost
    rcases a with ⟨u, v, b⟩
    cases b
    · simpa [CostNetwork.resCost, Int.natAbs_neg] using
        Finset.le_sup (f := fun p : Fin n × Fin n => ((scaledNetwork M).cost p.fst p.snd).natAbs)
          (Finset.mem_univ (v, u))
    · simpa [CostNetwork.resCost] using
        Finset.le_sup (f := fun p : Fin n × Fin n => ((scaledNetwork M).cost p.fst p.snd).natAbs)
          (Finset.mem_univ (u, v))
  have h1 : -(maxScaledCost M : ℤ) ≤ (scaledNetwork M).resCost a := by
    rcases Int.natAbs_eq ((scaledNetwork M).resCost a) with hc | hc <;> omega
  simp only [resReducedCost, add_zero, sub_zero]; omega

/-- **Whole-algorithm correctness & geometric-series potential bound for `costScale`:**
produces an optimal feasible flow `f` on `M` certified by `1`-optimal scaled potentials `π`
satisfying `|π v| ≤ 12 * n * (n + 1) * C` and `|c̃_π a| ≤ (24 * n + 1) * (n + 1) * C`. -/
theorem costScale_spec {n : ℕ} {M : CostNetwork (Fin n) ℤ} {C : ℕ}
    (hC : ∀ u v, (M.cost u v).natAbs ≤ C) (f₀ : M.Flow) :
    let res := costScale M (ofFlow f₀)
    ∃ f : M.Flow,
      f.toFun = res.fst.toFun ∧
      f.IsMinCost ∧
      (∃ πStar : Fin n → ℤ, M.CompSlackness f πStar) ∧
      (∀ a : ResArc (Fin n), 0 < f.resCap a → -1 ≤ resReducedCost (scaledNetwork M) res.snd a) ∧
      (∀ v, (res.snd v).natAbs ≤ 12 * n * (n + 1) * C) ∧
      (∀ a : ResArc (Fin n),
        (resReducedCost (scaledNetwork M) res.snd a).natAbs ≤
          (24 * n + 1) * (n + 1) * C) := by
  let Msc := scaledNetwork M
  let f₀Sc : Msc.Flow := ⟨f₀.toFun, f₀.le_cap, f₀.balance_eq⟩
  have hmax_le : maxScaledCost M ≤ (n + 1) * C := by
    unfold maxScaledCost
    refine Finset.sup_le fun p _ => ?_
    simp only [scaledNetwork, Fintype.card_fin, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left (n + 1) (hC p.fst p.snd)
  have hpow_le : 2 ^ (maxScaledCost M).size - 1 ≤ 2 * maxScaledCost M :=
    two_pow_size_sub_one_le (maxScaledCost M)
  have hinit_opt := isEpsOptimal_init_zero_pi M f₀Sc
  obtain ⟨hex, hopt1, hpi_rng⟩ :=
    costScaleLoop_spec (M := Msc) (maxScaledCost M).size f₀Sc (fun _ => 0) hinit_opt
  set res := costScale M (ofFlow f₀)
  have hres_eq : res = costScaleLoop Msc (maxScaledCost M).size (2 ^ (maxScaledCost M).size)
      (ofFlow f₀Sc) (fun _ => 0) := rfl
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
    have hnat : (res.snd v).natAbs ≤ 3 * (n - 1) * (2 ^ (maxScaledCost M).size - 1) := by
      have habs : ((res.snd v).natAbs : ℤ) = -res.snd v := by
        rw [Int.ofNat_natAbs_of_nonpos hnonpos]
      have hcast : ((3 * (n - 1) * (2 ^ (maxScaledCost M).size - 1) : ℕ) : ℤ) =
          ((3 * (n - 1) : ℕ) : ℤ) * ((2 ^ (maxScaledCost M).size - 1 : ℕ) : ℤ) := by
        push_cast; ring
      exact Int.ofNat_le.mp (by rw [habs, hcast]; exact hhi)
    calc (res.snd v).natAbs
        ≤ 3 * (n - 1) * (2 ^ (maxScaledCost M).size - 1) := hnat
      _ ≤ 3 * n * (2 * ((n + 1) * C)) := by
          have : 3 * (n - 1) ≤ 3 * n := by omega
          have : 2 ^ (maxScaledCost M).size - 1 ≤ 2 * ((n + 1) * C) := by omega
          exact Nat.mul_le_mul ‹_› ‹_›
      _ = 6 * n * (n + 1) * C := by ring
  refine ⟨f, rfl, isMinCost_of_scaled_one_optimal h1opt_f,
    exists_compSlackness_of_scaled_one_optimal h1opt_f, h1opt_f,
    fun v => (hpi_abs v).trans (by nlinarith), fun a => ?_⟩
  have hrc_cost : ((scaledNetwork M).resCost a).natAbs ≤ (n + 1) * C := by
    rcases a with ⟨u, v, b⟩
    cases b
    · simp only [CostNetwork.resCost, Bool.false_eq_true, ↓reduceIte, Int.natAbs_neg,
        scaledNetwork, Fintype.card_fin, Int.natAbs_mul, Int.natAbs_natCast]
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

/-! #### Phase-I feasibility proofs for `CostFlowInstance.solve` -/

/-- Phase-I unit-cost `(n + 1)`-vertex auxiliary circulation network for feasibility testing. -/
private def phase1Network (inst : CostFlowInstance) : CostNetwork (Fin (inst.n + 1)) ℤ where
  cap u v :=
    if hu : u.val < inst.n then
      if hv : v.val < inst.n then inst.cap ⟨u.val, hu⟩ ⟨v.val, hv⟩
      else if inst.balance ⟨u.val, hu⟩ < 0 then (-inst.balance ⟨u.val, hu⟩).toNat else 0
    else
      if hv : v.val < inst.n then
        if 0 < inst.balance ⟨v.val, hv⟩ then (inst.balance ⟨v.val, hv⟩).toNat else 0
      else 0
  cost u v :=
    if hu : u.val < inst.n then
      if v.val < inst.n then 0
      else if inst.balance ⟨u.val, hu⟩ < 0 then -1 else 0
    else
      if hv : v.val < inst.n then
        if 0 < inst.balance ⟨v.val, hv⟩ then -1 else 0
      else 0
  balance _ := 0

/-- Quick linear-time balance check before running Phase I. -/
private def balanceCheck (inst : CostFlowInstance) : Bool :=
  decide ((∑ v : Fin inst.n, inst.balance v) = 0 ∧
    ∀ v : Fin inst.n,
      (0 ≤ inst.balance v → inst.balance v ≤ ∑ w : Fin inst.n, (inst.cap v w : ℤ)) ∧
      (inst.balance v < 0 → -inst.balance v ≤ ∑ u : Fin inst.n, (inst.cap u v : ℤ)))

/-- Complete two-phase executable solver on `inst : CostFlowInstance`: returns `none` if infeasible
and `some (f, π)` (optimal flow matrix and `1`-optimal scaled potentials) if feasible. -/
def CostFlowInstance.solve (inst : CostFlowInstance) :
    Option ((Fin inst.n → Fin inst.n → ℕ) × (Fin inst.n → ℤ)) :=
  if hn : inst.n = 0 then
    some (fun u _ => Fin.elim0 (hn ▸ u), fun u => Fin.elim0 (hn ▸ u))
  else if balanceCheck inst then
    let M₁ := phase1Network inst
    let fz : Pseudoflow M₁ := ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _⟩
    let res₁ := costScale M₁ fz
    let r : Fin (inst.n + 1) := ⟨inst.n, Nat.lt_succ_self _⟩
    if decide (∀ v : Fin inst.n,
        let v' : Fin (inst.n + 1) := ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
        res₁.fst.toFun r v' = M₁.cap r v' ∧ res₁.fst.toFun v' r = M₁.cap v' r) then
      let f₀ : Pseudoflow inst.toCostNetwork :=
        ⟨fun u v =>
            res₁.fst.toFun ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩,
          fun u v => by
            have hle := res₁.fst.le_cap ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩
              ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
            simpa [scaledNetwork, M₁, phase1Network, CostFlowInstance.toCostNetwork,
              u.isLt, v.isLt] using hle⟩
      let res₂ := costScale inst.toCostNetwork f₀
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

private theorem phase1_cost_le_one (inst : CostFlowInstance) (u v : Fin (inst.n + 1)) :
    ((phase1Network inst).cost u v).natAbs ≤ 1 := by
  unfold phase1Network
  dsimp only
  split_ifs <;> decide

private theorem sum_fin_natCast_le_mul {m : ℕ} (g : Fin m → ℕ) (B : ℕ) (hg : ∀ a, g a ≤ B) :
    (∑ a : Fin m, (g a : ℤ)) ≤ (m * B : ℕ) := by
  have : (∑ a : Fin m, g a) ≤ m * B := (Finset.sum_le_sum fun a _ => hg a).trans (by simp)
  exact_mod_cast this

private theorem balanceCheck_of_flow (inst : CostFlowInstance) (f : inst.toCostNetwork.Flow) :
    balanceCheck inst = true := by
  unfold balanceCheck
  rw [decide_eq_true_eq]
  refine ⟨?_, fun v => ?_⟩
  · have h : (∑ v : Fin inst.n, inst.balance v) =
        ∑ v : Fin inst.n, ((∑ w : Fin inst.n, (f v w : ℤ)) - ∑ u : Fin inst.n, (f u v : ℤ)) :=
      Finset.sum_congr rfl fun v _ => (f.balance_eq v).symm
    rw [h, Finset.sum_sub_distrib, Finset.sum_comm, sub_self]
  · have hbal := f.balance_eq v
    simp only [CostFlowInstance.toCostNetwork] at hbal
    have hout_le : (∑ w : Fin inst.n, (f v w : ℤ)) ≤ ∑ w : Fin inst.n, (inst.cap v w : ℤ) :=
      Finset.sum_le_sum fun w _ => Int.ofNat_le.mpr (f.le_cap v w)
    have hin_le : (∑ u : Fin inst.n, (f u v : ℤ)) ≤ ∑ u : Fin inst.n, (inst.cap u v : ℤ) :=
      Finset.sum_le_sum fun u _ => Int.ofNat_le.mpr (f.le_cap u v)
    have hout_nn : (0 : ℤ) ≤ ∑ w : Fin inst.n, (f v w : ℤ) :=
      Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
    have hin_nn : (0 : ℤ) ≤ ∑ u : Fin inst.n, (f u v : ℤ) :=
      Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
    exact ⟨fun _ => by omega, fun _ => by omega⟩

private theorem phase1_totalCost_eq (inst : CostFlowInstance)
    (g : (phase1Network inst).Flow) :
    let r : Fin (inst.n + 1) := ⟨inst.n, Nat.lt_succ_self _⟩
    g.totalCost =
      -(∑ v : Fin inst.n,
        ((g r ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ : ℤ) +
          (g ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ r : ℤ))) := by
  let r : Fin (inst.n + 1) := ⟨inst.n, Nat.lt_succ_self _⟩
  unfold CostNetwork.Flow.totalCost
  have hsplit : ∀ u : Fin (inst.n + 1),
      (∑ v : Fin (inst.n + 1), g u v • (phase1Network inst).cost u v) =
        (∑ v : Fin inst.n,
          g u v.castSucc • (phase1Network inst).cost u v.castSucc) +
        g u r • (phase1Network inst).cost u r := fun u =>
    Fin.sum_univ_castSucc (fun v : Fin (inst.n + 1) => g u v • (phase1Network inst).cost u v)
  rw [Finset.sum_congr rfl fun u _ => hsplit u, Finset.sum_add_distrib]
  have hA : (∑ u : Fin (inst.n + 1), ∑ v : Fin inst.n,
      g u v.castSucc • (phase1Network inst).cost u v.castSucc) =
      -(∑ v : Fin inst.n, (g r ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ : ℤ)) := by
    rw [Fin.sum_univ_castSucc]
    have h0 : (∑ u : Fin inst.n, ∑ v : Fin inst.n,
        g u.castSucc v.castSucc • (phase1Network inst).cost u.castSucc v.castSucc) = 0 :=
      Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by
        simp [phase1Network, u.isLt, v.isLt]
    rw [h0, zero_add, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hcap := g.le_cap (Fin.last inst.n) v.castSucc
    have hr_eq : Fin.last inst.n = r := rfl
    have hcs : v.castSucc = ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ := rfl
    rw [hr_eq, hcs] at hcap ⊢
    by_cases hpos : 0 < inst.balance v
    · simp only [phase1Network, r, Nat.lt_irrefl, ↓reduceDIte, v.isLt, hpos, ↓reduceIte,
        nsmul_eq_mul, mul_neg_one]
    · simp only [phase1Network, r, Nat.lt_irrefl, ↓reduceDIte, v.isLt, hpos, ↓reduceIte] at hcap ⊢
      have hg0 : g r ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ = 0 := Nat.eq_zero_of_le_zero hcap
      rw [hg0, zero_smul, Nat.cast_zero, neg_zero]
  have hB : (∑ u : Fin (inst.n + 1), g u r • (phase1Network inst).cost u r) =
      -(∑ v : Fin inst.n, (g ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ r : ℤ)) := by
    rw [Fin.sum_univ_castSucc]
    have hrr : (phase1Network inst).cost (Fin.last inst.n) r = 0 := by
      simp [phase1Network, r]
    rw [hrr, smul_zero, add_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hcap := g.le_cap v.castSucc r
    have hcs : v.castSucc = ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ := rfl
    rw [hcs] at hcap ⊢
    by_cases hneg : inst.balance v < 0
    · simp only [phase1Network, r, v.isLt, Nat.lt_irrefl, ↓reduceDIte, hneg, ↓reduceIte,
        nsmul_eq_mul, mul_neg_one]
    · simp only [phase1Network, r, v.isLt, Nat.lt_irrefl, ↓reduceDIte, hneg, ↓reduceIte] at hcap ⊢
      have hg0 : g ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ r = 0 := Nat.eq_zero_of_le_zero hcap
      rw [hg0, zero_smul, Nat.cast_zero, neg_zero]
  dsimp only [r] at hA hB ⊢
  rw [hA, hB, Finset.sum_add_distrib]
  omega

private def extendFlowToPhase1 (inst : CostFlowInstance) (f : inst.toCostNetwork.Flow) :
    (phase1Network inst).Flow where
  toFun u v :=
    if hu : u.val < inst.n then
      if hv : v.val < inst.n then f ⟨u.val, hu⟩ ⟨v.val, hv⟩
      else if inst.balance ⟨u.val, hu⟩ < 0 then (-inst.balance ⟨u.val, hu⟩).toNat else 0
    else
      if hv : v.val < inst.n then
        if 0 < inst.balance ⟨v.val, hv⟩ then (inst.balance ⟨v.val, hv⟩).toNat else 0
      else 0
  le_cap u v := by
    dsimp only [phase1Network]
    split_ifs
    · exact f.le_cap _ _
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
  balance_eq x := by
    have hbal0 : (∑ v : Fin inst.n, inst.balance v) = 0 := by
      have h : (∑ v : Fin inst.n, inst.balance v) =
          ∑ v : Fin inst.n, ((∑ w : Fin inst.n, (f v w : ℤ)) - ∑ u : Fin inst.n, (f u v : ℤ)) :=
        Finset.sum_congr rfl fun v _ => (f.balance_eq v).symm
      rw [h, Finset.sum_sub_distrib, Finset.sum_comm, sub_self]
    by_cases hx : x.val < inst.n
    · let xv : Fin inst.n := ⟨x.val, hx⟩
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hout_i :
          (∑ w : Fin inst.n,
            ((if hu : x.val < inst.n then
                if hv : w.castSucc.val < inst.n then f ⟨x.val, hu⟩ ⟨w.castSucc.val, hv⟩
                else if inst.balance ⟨x.val, hu⟩ < 0 then (-inst.balance ⟨x.val, hu⟩).toNat else 0
              else
                if hv : w.castSucc.val < inst.n then
                  if 0 < inst.balance ⟨w.castSucc.val, hv⟩ then
                    (inst.balance ⟨w.castSucc.val, hv⟩).toNat else 0
                else 0 : ℕ) : ℤ)) = ∑ w : Fin inst.n, (f xv w : ℤ) :=
        Finset.sum_congr rfl fun w _ => by simp [hx, w.isLt, xv]
      have hin_i :
          (∑ u : Fin inst.n,
            ((if hu : u.castSucc.val < inst.n then
                if hv : x.val < inst.n then f ⟨u.castSucc.val, hu⟩ ⟨x.val, hv⟩
                else if inst.balance ⟨u.castSucc.val, hu⟩ < 0 then
                  (-inst.balance ⟨u.castSucc.val, hu⟩).toNat else 0
              else
                if hv : x.val < inst.n then
                  if 0 < inst.balance ⟨x.val, hv⟩ then (inst.balance ⟨x.val, hv⟩).toNat else 0
                else 0 : ℕ) : ℤ)) = ∑ u : Fin inst.n, (f u xv : ℤ) :=
        Finset.sum_congr rfl fun u _ => by simp [hx, u.isLt, xv]
      have hfb := f.balance_eq xv
      simp only [CostFlowInstance.toCostNetwork] at hfb
      rw [hout_i, hin_i]
      simp only [Fin.val_last, Nat.lt_irrefl, ↓reduceDIte, hx, phase1Network]
      change (∑ w : Fin inst.n, (f xv w : ℤ)) +
          ((if inst.balance xv < 0 then (-inst.balance xv).toNat else 0 : ℕ) : ℤ) -
        ((∑ u : Fin inst.n, (f u xv : ℤ)) +
          ((if 0 < inst.balance xv then (inst.balance xv).toNat else 0 : ℕ) : ℤ)) = 0
      split_ifs <;> omega
    · have hxn : x.val = inst.n := by omega
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hsum_eq :
          (∑ w : Fin inst.n,
            ((if 0 < inst.balance w then (inst.balance w).toNat else 0 : ℕ) : ℤ)) -
          (∑ u : Fin inst.n,
            ((if inst.balance u < 0 then (-inst.balance u).toNat else 0 : ℕ) : ℤ)) = 0 := by
        rw [← Finset.sum_sub_distrib]
        have hpt : ∀ v : Fin inst.n,
            ((if 0 < inst.balance v then (inst.balance v).toNat else 0 : ℕ) : ℤ) -
              ((if inst.balance v < 0 then (-inst.balance v).toNat else 0 : ℕ) : ℤ) =
              inst.balance v := fun v => by split_ifs <;> omega
        rw [Finset.sum_congr rfl fun v _ => hpt v, hbal0]
      simp only [phase1Network, hxn, Nat.lt_irrefl, ↓reduceDIte, Fin.val_last, Fin.val_castSucc,
        Fin.is_lt, Nat.cast_zero, add_zero]
      exact hsum_eq

private def restrictPhase1Flow (inst : CostFlowInstance) (g : (phase1Network inst).Flow)
    (hsat : ∀ v : Fin inst.n,
      let r : Fin (inst.n + 1) := ⟨inst.n, Nat.lt_succ_self _⟩
      let v' : Fin (inst.n + 1) := ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
      g r v' = (phase1Network inst).cap r v' ∧ g v' r = (phase1Network inst).cap v' r) :
    inst.toCostNetwork.Flow where
  toFun u v := g ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
  le_cap u v := by
    have h := g.le_cap ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
    simpa [phase1Network, CostFlowInstance.toCostNetwork, u.isLt, v.isLt] using h
  balance_eq v := by
    let r : Fin (inst.n + 1) := ⟨inst.n, Nat.lt_succ_self _⟩
    let v' : Fin (inst.n + 1) := ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
    have hgb := g.balance_eq v'
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hgb
    obtain ⟨hrv, hvr⟩ := hsat v
    have hcap_rv : (phase1Network inst).cap r v' =
        if 0 < inst.balance v then (inst.balance v).toNat else 0 := by
      simp [phase1Network, r, v', v.isLt]
    have hcap_vr : (phase1Network inst).cap v' r =
        if inst.balance v < 0 then (-inst.balance v).toNat else 0 := by
      simp [phase1Network, r, v', v.isLt]
    have hflast : Fin.last inst.n = r := rfl
    rw [hflast, hrv, hvr, hcap_rv, hcap_vr] at hgb
    simp only [phase1Network, CostFlowInstance.toCostNetwork] at hgb ⊢
    change (∑ w : Fin inst.n, (g v' w.castSucc : ℤ)) -
      (∑ u : Fin inst.n, (g u.castSucc v' : ℤ)) = inst.balance v
    split_ifs at hgb <;> omega

theorem CostFlowInstance.solve_eq_none_iff (inst : CostFlowInstance) :
    inst.solve = none ↔ ¬ Nonempty inst.toCostNetwork.Flow := by
  unfold CostFlowInstance.solve
  by_cases hn : inst.n = 0
  · simp only [hn, ↓reduceDIte, reduceCtorEq, false_iff, not_not]
    exact ⟨⟨fun u _ => Fin.elim0 (hn ▸ u), fun u _ => Fin.elim0 (hn ▸ u),
      fun v => Fin.elim0 (hn ▸ v)⟩⟩
  · simp only [hn, ↓reduceDIte]
    by_cases hbc : balanceCheck inst = true
    · simp only [hbc, ↓reduceIte]
      let M₁ := phase1Network inst
      let fz : M₁.Flow := CostNetwork.Flow.zero M₁ fun _ => rfl
      obtain ⟨g, hgeq, hgmin, _, _, _, _⟩ := costScale_spec (phase1_cost_le_one inst) fz
      let r : Fin (inst.n + 1) := ⟨inst.n, Nat.lt_succ_self _⟩
      split_ifs with hsat
      · simp only [false_iff, not_not]
        have hsat' := of_decide_eq_true hsat
        exact ⟨restrictPhase1Flow inst g fun v => by
          have := hsat' v
          have h1 := congrFun (congrFun hgeq r) ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
          have h2 := congrFun (congrFun hgeq ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩) r
          exact ⟨h1.trans this.1, h2.trans this.2⟩⟩
      · simp only [true_iff]
        rintro ⟨f⟩
        have hsat_not : ¬ ∀ v : Fin inst.n,
            let v' : Fin (inst.n + 1) := ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
            (costScale M₁ ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _⟩).fst.toFun r v' = M₁.cap r v' ∧
            (costScale M₁ ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _⟩).fst.toFun v' r = M₁.cap v' r :=
          fun h => hsat (decide_eq_true h)
        have hg_ext := hgmin (extendFlowToPhase1 inst f)
        rw [phase1_totalCost_eq inst g,
          phase1_totalCost_eq inst (extendFlowToPhase1 inst f)] at hg_ext
        have he1 : ∀ v : Fin inst.n,
            (extendFlowToPhase1 inst f) r ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ =
              M₁.cap r ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ := fun v => by
          simp [extendFlowToPhase1, M₁, phase1Network, r, v.isLt]
        have he2 : ∀ v : Fin inst.n,
            (extendFlowToPhase1 inst f) ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ r =
              M₁.cap ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ r := fun v => by
          simp [extendFlowToPhase1, M₁, phase1Network, r, v.isLt]
        have hcap_art : ∀ v : Fin inst.n,
            (g r ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ : ℤ) ≤
              (M₁.cap r ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ : ℤ) ∧
            (g ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ r : ℤ) ≤
              (M₁.cap ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ r : ℤ) := fun v =>
          ⟨Nat.cast_le.mpr (g.le_cap r _), Nat.cast_le.mpr (g.le_cap _ r)⟩
        have hle_pt : ∀ v : Fin inst.n,
            (g r ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ : ℤ) +
              (g ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ r : ℤ) ≤
            ((extendFlowToPhase1 inst f) r ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ : ℤ) +
              ((extendFlowToPhase1 inst f) ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ r : ℤ) := fun v => by
          have ⟨h1, h2⟩ := hcap_art v; rw [he1 v, he2 v]; omega
        have hge_sum :
            (∑ v : Fin inst.n,
              (((extendFlowToPhase1 inst f) r ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ : ℤ) +
                ((extendFlowToPhase1 inst f) ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ r : ℤ))) ≤
            ∑ v : Fin inst.n,
              ((g r ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ : ℤ) +
                (g ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ r : ℤ)) := by
          dsimp only [r] at hg_ext ⊢; omega
        apply hsat_not
        intro v
        have heq_sum :
            (∑ x : Fin inst.n,
              ((((extendFlowToPhase1 inst f) r ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ : ℤ) +
                ((extendFlowToPhase1 inst f) ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ r : ℤ)) -
               ((g r ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ : ℤ) +
                (g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ r : ℤ)))) = 0 := by
          rw [Finset.sum_sub_distrib]
          have := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hle_pt x; omega
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => by
            have := hle_pt x; omega)).mp heq_sum v (Finset.mem_univ v)
        obtain ⟨h1, h2⟩ := hcap_art v
        rw [he1 v, he2 v] at hterm0
        exact ⟨(congrFun (congrFun hgeq r) _).symm.trans (Nat.cast_injective (R := ℤ) (by omega)),
          (congrFun (congrFun hgeq _) r).symm.trans (Nat.cast_injective (R := ℤ) (by omega))⟩
    · simp only [hbc, Bool.false_eq_true, ↓reduceIte, true_iff]
      rintro ⟨f⟩
      exact hbc (balanceCheck_of_flow inst f)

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
    by_cases hbc : balanceCheck inst = true
    · simp only [hbc, ↓reduceIte] at h
      let M₁ := phase1Network inst
      let fz : M₁.Flow := CostNetwork.Flow.zero M₁ fun _ => rfl
      obtain ⟨g, hgeq, _, _, _, _, _⟩ := costScale_spec (phase1_cost_le_one inst) fz
      let r : Fin (inst.n + 1) := ⟨inst.n, Nat.lt_succ_self _⟩
      split_ifs at h with hsat
      · obtain ⟨rfl⟩ := Option.some.inj h
        have hsat' := of_decide_eq_true hsat
        let f₀ : inst.toCostNetwork.Flow :=
          restrictPhase1Flow inst g fun v => by
            have := hsat' v
            have h1 := congrFun (congrFun hgeq r) ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
            have h2 := congrFun (congrFun hgeq ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩) r
            exact ⟨h1.trans this.1, h2.trans this.2⟩
        let p₀ : Pseudoflow inst.toCostNetwork :=
          ⟨fun u v => (costScale M₁ ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _⟩).fst.toFun
              ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩,
            fun u v => by
              have hle := (costScale M₁ ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _⟩).fst.le_cap
                ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
              simpa [scaledNetwork, M₁, phase1Network, CostFlowInstance.toCostNetwork,
                u.isLt, v.isLt] using hle⟩
        have hf₀_eq : p₀ = ofFlow f₀ := by
          dsimp only [p₀, ofFlow, f₀, restrictPhase1Flow]
          congr 1
          funext u v
          exact (congrFun (congrFun hgeq ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩)
            ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩).symm
        obtain ⟨f, hfeq, hfmin, hfcs, h1opt, _, _⟩ :=
          costScale_spec (inst.cost_natAbs_le_maxAbsCost) f₀
        refine ⟨f, ?_, hfmin, hfcs, ?_⟩
        · change f.toFun = (costScale inst.toCostNetwork p₀).fst.toFun
          rw [hf₀_eq, hfeq]
        · intro a ha
          change -1 ≤ resReducedCost (scaledNetwork inst.toCostNetwork)
            (costScale inst.toCostNetwork p₀).snd a
          rw [hf₀_eq]
          exact h1opt a ha
    · simp [hbc] at h

end PureAlgorithm

/-- Output-list header register (`22`) holding the address of `inst.answerWords`. -/
private abbrev outBase : Fin 38 := ⟨22, by decide⟩

/-- Explicit `O((n + 1)³ (log₂((n + 1)(C + 1) + 2) + 1))` Word-RAM instruction budget. -/
@[expose] def mcfTime (n C : ℕ) : ℕ :=
  50000 * (n + 1) ^ 3 * (Nat.log 2 ((n + 1) * (C + 1) + 2) + 1) + 50000 * (n + 1) ^ 3

end Cslib.Algorithms.WordRAM.CostScalingMinCostFlow

end

public section

namespace Cslib.Algorithms.WordRAM.CostScalingMinCostFlow

open Cslib.WordRAM
open Cslib.WordRAM.Signed
open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Lean.MaxFlow.CostNetwork
open Turing.MultiTapeTM

/-! ### Standard-basis Word-RAM solver (`Code .standard 38`) and runtime certificate -/

section WordRAM

private abbrev cZero : Fin 38 := ⟨9, by decide⟩
private abbrev cOne : Fin 38 := ⟨10, by decide⟩
private abbrev cTwo : Fin 38 := ⟨11, by decide⟩
private abbrev rNOrig : Fin 38 := ⟨12, by decide⟩
private abbrev rInCost : Fin 38 := ⟨13, by decide⟩
private abbrev rInBal : Fin 38 := ⟨14, by decide⟩
private abbrev baseCap : Fin 38 := ⟨15, by decide⟩
private abbrev baseScCost : Fin 38 := ⟨16, by decide⟩
private abbrev baseFlow : Fin 38 := ⟨17, by decide⟩
private abbrev baseEx : Fin 38 := ⟨18, by decide⟩
private abbrev basePi : Fin 38 := ⟨19, by decide⟩
private abbrev baseCur : Fin 38 := ⟨20, by decide⟩
private abbrev baseOrd : Fin 38 := ⟨21, by decide⟩
private abbrev rN : Fin 38 := ⟨23, by decide⟩
private abbrev rTwoN : Fin 38 := ⟨24, by decide⟩
private abbrev rEps : Fin 38 := ⟨25, by decide⟩
private abbrev rEpsEnc : Fin 38 := ⟨26, by decide⟩
private abbrev rPos : Fin 38 := ⟨27, by decide⟩
private abbrev rU : Fin 38 := ⟨28, by decide⟩
private abbrev rV : Fin 38 := ⟨29, by decide⟩
private abbrev rCur : Fin 38 := ⟨30, by decide⟩
private abbrev rRel : Fin 38 := ⟨31, by decide⟩
private abbrev rEx : Fin 38 := ⟨32, by decide⟩
private abbrev rRc : Fin 38 := ⟨33, by decide⟩
private abbrev rDelta : Fin 38 := ⟨34, by decide⟩
private abbrev rIdx : Fin 38 := ⟨35, by decide⟩
private abbrev rAddr : Fin 38 := ⟨36, by decide⟩
private abbrev rAddr2 : Fin 38 := ⟨37, by decide⟩

private def setupCode : Code .standard 38 := ram[
  cZero ← #0; cOne ← #1; cTwo ← #2;
  rNOrig ← *cOne;
  rIdx ← rNOrig * rNOrig;
  rInCost ← cTwo + rIdx;
  rInBal ← rInCost + rIdx;
  baseCap ← rInBal + rNOrig;
  rAddr ← rNOrig + cOne;
  rAddr2 ← rAddr * rAddr;
  baseScCost ← baseCap + rAddr2;
  baseFlow ← baseScCost + rAddr2;
  baseEx ← baseFlow + rAddr2;
  basePi ← baseEx + rAddr;
  baseCur ← basePi + rAddr;
  baseOrd ← baseCur + rAddr;
  outBase ← baseOrd + rAddr
]

private def zeroNOutCode : Code .standard 38 := ram[
  *outBase ← cOne;
  rAddr ← outBase + cOne;
  *rAddr ← cOne
]

private def infeasOutCode : Code .standard 38 := ram[
  *outBase ← cZero
]

private def rowCapBody : Code .standard 38 := ram[
  rAddr ← rU * rNOrig; rAddr ← rAddr + rV; rAddr ← cTwo + rAddr;
  rAddr2 ← *rAddr; rPos ← rPos + rAddr2;
  rV ← rV + cOne
]

private def colCapBody : Code .standard 38 := ram[
  rAddr ← rV * rNOrig; rAddr ← rAddr + rU; rAddr ← cTwo + rAddr;
  rAddr2 ← *rAddr; rPos ← rPos + rAddr2;
  rV ← rV + cOne
]

private def balCheckPre : Code .standard 38 := ram[
  rAddr ← rInBal + rU; rAddr2 ← *rAddr;
  rEx ← rAddr2 / cTwo; rCur ← rAddr2 % cTwo;
  rPos ← cZero; rV ← cZero
]

private def balCheckBranch : Code .standard 38 :=
  Code.branch (.eq rCur cZero)
    ((Code.loop (.lt rV rNOrig) rowCapBody).seq
      (Code.branch (.lt rPos rEx) (ram[ rRel ← cZero ]) (ram[ rDelta ← rDelta + rEx ])))
    ((Code.loop (.lt rV rNOrig) colCapBody).seq
      (Code.branch (.lt rPos rEx) (ram[ rRel ← cZero ]) (ram[ rRc ← rRc + rEx ])))

private def balCheckBody : Code .standard 38 :=
  balCheckPre.seq (balCheckBranch.seq (ram[ rU ← rU + cOne ]))

private def balCheckInit : Code .standard 38 := ram[
  rRel ← cOne; rDelta ← cZero; rRc ← cZero; rU ← cZero
]

private def balCheckFin : Code .standard 38 :=
  Code.branch (.eq rDelta rRc) (ram[ rRel ← rRel ]) (ram[ rRel ← cZero ])

private def balCheckCode : Code .standard 38 :=
  balCheckInit.seq ((Code.loop (.lt rU rNOrig) balCheckBody).seq balCheckFin)

private def phase1ZeroBody : Code .standard 38 := ram[
  rAddr ← baseCap + rIdx; *rAddr ← cZero;
  rAddr ← baseScCost + rIdx; *rAddr ← cZero;
  rAddr ← baseFlow + rIdx; *rAddr ← cZero;
  rIdx ← rIdx + cOne
]

private def phase1CopyRowBody : Code .standard 38 := ram[
  rAddr ← rU * rNOrig; rAddr ← rAddr + rV; rAddr ← cTwo + rAddr;
  rAddr2 ← *rAddr;
  rAddr ← rU * rN; rAddr ← rAddr + rV; rAddr ← baseCap + rAddr;
  *rAddr ← rAddr2;
  rV ← rV + cOne
]

private def phase1CopyOuterBody : Code .standard 38 :=
  (ram[ rV ← cZero ]).seq
    ((Code.loop (.lt rV rNOrig) phase1CopyRowBody).seq (ram[ rU ← rU + cOne ]))

private def phase1ArtBody : Code .standard 38 := ram[
  rAddr ← rInBal + rV; rAddr2 ← *rAddr;
  rEx ← rAddr2 / cTwo;
  rCur ← rAddr2 % cTwo;
  if cZero < rEx then [
    if rCur = cZero then [
      rIdx ← rNOrig * rN; rIdx ← rIdx + rV;
      rAddr ← baseCap + rIdx; *rAddr ← rEx;
      rAddr ← baseScCost + rIdx; *rAddr ← rDelta
    ] else [
      rIdx ← rV * rN; rIdx ← rIdx + rNOrig;
      rAddr ← baseCap + rIdx; *rAddr ← rEx;
      rAddr ← baseScCost + rIdx; *rAddr ← rDelta
    ]
  ] else [ rEx ← rEx ];
  rV ← rV + cOne
]

private def phase1PrepInit : Code .standard 38 := ram[
  rN ← rNOrig + cOne; rTwoN ← rN + rN; rRc ← rN * rN; rIdx ← cZero
]

private def phase1ArtInit : Code .standard 38 := ram[
  rDelta ← rN + cOne; rDelta ← rDelta + rDelta; rDelta ← rDelta + cOne; rV ← cZero
]

private def phase1PrepCode : Code .standard 38 :=
  phase1PrepInit.seq
    ((Code.loop (.lt rIdx rRc) phase1ZeroBody).seq
      ((ram[ rU ← cZero ]).seq
        ((Code.loop (.lt rU rNOrig) phase1CopyOuterBody).seq
          (phase1ArtInit.seq (Code.loop (.lt rV rNOrig) phase1ArtBody)))))

private def satInitBody : Code .standard 38 := ram[
  rAddr ← baseEx + rIdx; *rAddr ← cZero;
  rAddr ← baseCur + rIdx; *rAddr ← cZero;
  rAddr ← baseOrd + rIdx; *rAddr ← rIdx;
  rIdx ← rIdx + cOne
]

private def satCellCalc : Code .standard 38 := ram[
  rIdx ← rU * rN; rIdx ← rIdx + rV;
  rAddr ← baseScCost + rIdx; left ← *rAddr;
  rAddr ← basePi + rU; right ← *rAddr;
  ⟪Signed.add⟫;
  left ← result;
  rAddr ← basePi + rV; right ← *rAddr;
  ⟪Signed.subtract⟫;
  rEx ← result % cTwo
]

private def exUpdateCode (rVtx : Fin 38) (op : Code .standard 38) : Code .standard 38 := ram[
  rAddr ← baseEx + rVtx; left ← *rAddr; right ← rDelta + rDelta;
  ⟪op⟫;
  *rAddr ← result
]

private def satCellNegEx : Code .standard 38 :=
  (exUpdateCode rU Signed.subtract).seq (exUpdateCode rV Signed.add)

private def satCellNegPre : Code .standard 38 := ram[
  rAddr ← baseCap + rIdx; rRc ← *rAddr;
  rAddr ← baseFlow + rIdx; rDelta ← *rAddr;
  *rAddr ← rRc;
  rDelta ← rRc - rDelta
]

private def satCellNeg : Code .standard 38 :=
  satCellNegPre.seq (Code.branch (.eq rU rV) (ram[ rDelta ← rDelta ]) satCellNegEx)

private def satCellPosEx : Code .standard 38 :=
  (exUpdateCode rU Signed.add).seq (exUpdateCode rV Signed.subtract)

private def satCellPosPre : Code .standard 38 := ram[
  rAddr ← baseFlow + rIdx; rDelta ← *rAddr;
  *rAddr ← cZero
]

private def satCellPos : Code .standard 38 :=
  satCellPosPre.seq (Code.branch (.eq rU rV) (ram[ rDelta ← rDelta ]) satCellPosEx)

private def satCellCode : Code .standard 38 :=
  satCellCalc.seq
    (Code.branch (.eq rEx cOne) satCellNeg
      (Code.branch (.lt cZero Signed.result) satCellPos (ram[ rEx ← rEx ])))

private def satRowBody : Code .standard 38 :=
  satCellCode.seq (ram[ rV ← rV + cOne ])

private def satOuterBody : Code .standard 38 :=
  (ram[ rV ← cZero ]).seq ((Code.loop (.lt rV rN) satRowBody).seq (ram[ rU ← rU + cOne ]))

private def saturateCode : Code .standard 38 :=
  (ram[ rIdx ← cZero ]).seq
    ((Code.loop (.lt rIdx rN) satInitBody).seq
      ((ram[ rU ← cZero ]).seq (Code.loop (.lt rU rN) satOuterBody)))

private def loadSlotFwdCode : Code .standard 38 := ram[
  rV ← rCur;
  rIdx ← rU * rN; rIdx ← rIdx + rV;
  rAddr ← baseCap + rIdx; rRc ← *rAddr;
  rAddr ← baseFlow + rIdx; rAddr2 ← *rAddr;
  rRc ← rRc - rAddr2;
  if cZero < rRc then [
    rAddr ← baseScCost + rIdx; left ← *rAddr;
    rAddr ← basePi + rU; right ← *rAddr;
    ⟪Signed.add⟫;
    left ← result;
    rAddr ← basePi + rV; right ← *rAddr;
    ⟪Signed.subtract⟫;
    rEx ← result % cTwo
  ] else [ rEx ← cZero ]
]

private def loadSlotBwdCode : Code .standard 38 := ram[
  rV ← rCur - rN;
  rIdx ← rV * rN; rIdx ← rIdx + rU;
  rAddr ← baseFlow + rIdx; rRc ← *rAddr;
  if cZero < rRc then [
    rAddr ← basePi + rU; left ← *rAddr;
    rAddr ← baseScCost + rIdx; right ← *rAddr;
    ⟪Signed.subtract⟫;
    left ← result;
    rAddr ← basePi + rV; right ← *rAddr;
    ⟪Signed.subtract⟫;
    rEx ← result % cTwo
  ] else [ rEx ← cZero ]
]

private def loadSlotCode : Code .standard 38 :=
  Code.branch (.lt rCur rN) loadSlotFwdCode loadSlotBwdCode

private def pushMinCode : Code .standard 38 :=
  Code.branch (.lt rDelta rRc) (ram[ rAddr2 ← rDelta ]) (ram[ rAddr2 ← rRc ])

private def pushFlowLoadCode : Code .standard 38 := ram[
  rAddr ← baseFlow + rIdx; rEx ← *rAddr
]

private def pushFlowDeltaCode : Code .standard 38 :=
  Code.branch (.lt rCur rN) (ram[ rEx ← rEx + rAddr2 ]) (ram[ rEx ← rEx - rAddr2 ])

private def pushFlowExUTail : Code .standard 38 := ram[
  *rAddr ← rEx;
  rDelta ← rDelta - rAddr2;
  rEx ← rDelta + rDelta;
  rAddr ← baseEx + rU; *rAddr ← rEx
]

private def pushFlowExUBody : Code .standard 38 :=
  pushFlowLoadCode.seq (pushFlowDeltaCode.seq pushFlowExUTail)

private def pushFlowExUCode : Code .standard 38 :=
  pushMinCode.seq pushFlowExUBody

private def pushExVCode : Code .standard 38 := ram[
  rAddr ← baseEx + rV; left ← *rAddr; right ← rAddr2 + rAddr2;
  ⟪Signed.add⟫;
  *rAddr ← result
]

private def pushCurUpdateCode : Code .standard 38 :=
  Code.branch (.eq rAddr2 rRc)
    (ram[ rCur ← rCur + cOne; rAddr ← baseCur + rU; *rAddr ← rCur ])
    (ram[ rEx ← rEx ])

private def pushExVCurCode : Code .standard 38 :=
  pushExVCode.seq pushCurUpdateCode

private def pushStepCode : Code .standard 38 :=
  pushFlowExUCode.seq pushExVCurCode

private def advanceCurCode : Code .standard 38 := ram[
  rCur ← rCur + cOne;
  rAddr ← baseCur + rU; *rAddr ← rCur
]

private def relabelStepCode : Code .standard 38 := ram[
  rAddr ← basePi + rU; left ← *rAddr; right ← rEpsEnc;
  ⟪Signed.subtract⟫;
  *rAddr ← result;
  rCur ← cZero;
  rAddr ← baseCur + rU; *rAddr ← cZero;
  rRel ← cOne
]

private def dischargeSlotCode : Code .standard 38 :=
  loadSlotCode.seq (Code.branch (.eq rEx cOne) pushStepCode advanceCurCode)

private def dischargeBody : Code .standard 38 :=
  Code.branch (.eq rCur rTwoN) relabelStepCode dischargeSlotCode

private def dischargeInitCode : Code .standard 38 := ram[
  rRel ← cZero;
  rAddr ← baseCur + rU; rCur ← *rAddr;
  rAddr ← baseEx + rU; rEx ← *rAddr;
  rAddr2 ← rEx % cTwo;
  if rAddr2 = cZero then [ rDelta ← rEx / cTwo ] else [ rDelta ← cZero ]
]

private def dischargeCode : Code .standard 38 :=
  dischargeInitCode.seq (Code.loop (.lt cZero rDelta) dischargeBody)

private def shiftOrderBody : Code .standard 38 := ram[
  rAddr2 ← rIdx - cOne;
  rAddr ← baseOrd + rAddr2; rEx ← *rAddr;
  rAddr ← baseOrd + rIdx; *rAddr ← rEx;
  rIdx ← rAddr2
]

private def shiftOrderCode : Code .standard 38 := ram[
  rIdx ← rPos;
  ⟪.loop (.lt cZero rIdx) shiftOrderBody⟫;
  *baseOrd ← rU;
  rPos ← cOne
]

private def outerRefineBody : Code .standard 38 := ram[
  rAddr ← baseOrd + rPos; rU ← *rAddr;
  ⟪dischargeCode⟫;
  if rRel = cOne then [ ⟪shiftOrderCode⟫ ] else [ rPos ← rPos + cOne ]
]

/-- Structured standard-basis Word-RAM code for one `refine(ε)` relabel-to-front phase. -/
private def refineCode : Code .standard 38 := ram[
  ⟪saturateCode⟫;
  rPos ← cZero;
  ⟪.loop (.lt rPos rN) outerRefineBody⟫
]

private def zeroPiBody : Code .standard 38 := ram[
  rAddr ← basePi + rIdx; *rAddr ← cZero;
  rIdx ← rIdx + cOne
]

private def maxScCostLoad : Code .standard 38 := ram[
  rAddr ← baseScCost + rIdx; rAddr2 ← *rAddr;
  rEx ← rAddr2 / cTwo
]

private def maxScCostCmp : Code .standard 38 :=
  Code.branch (.lt rDelta rEx) (ram[ rDelta ← rEx ]) (ram[ rEx ← rEx ])

private def maxScCostBody : Code .standard 38 :=
  maxScCostLoad.seq (maxScCostCmp.seq (ram[ rIdx ← rIdx + cOne ]))

private def initScaleMid : Code .standard 38 := ram[
  rRc ← rN * rN; rDelta ← cZero; rIdx ← cZero
]

private def initScaleTail : Code .standard 38 := ram[
  rDelta ← rDelta + cOne; rEps ← cOne
]

private def initScaleCode : Code .standard 38 :=
  (ram[ rIdx ← cZero ]).seq
    ((Code.loop (.lt rIdx rN) zeroPiBody).seq
      (initScaleMid.seq
        ((Code.loop (.lt rIdx rRc) maxScCostBody).seq
          (initScaleTail.seq (Code.loop (.lt rEps rDelta) (ram[ rEps ← rEps + rEps ]))))))

private def costScaleBody : Code .standard 38 :=
  (ram[ rEps ← rEps / cTwo; rEpsEnc ← rEps + rEps ]).seq refineCode

private def costScaleCode : Code .standard 38 :=
  initScaleCode.seq (Code.loop (.lt cOne rEps) costScaleBody)

private def phase1SatCheckBody : Code .standard 38 := ram[
  rIdx ← rNOrig * rN; rIdx ← rIdx + rV;
  rAddr ← baseFlow + rIdx; rEx ← *rAddr;
  rAddr ← baseCap + rIdx; rAddr2 ← *rAddr;
  if rEx = rAddr2 then [ rRel ← rRel ] else [ rRel ← cZero ];
  rIdx ← rV * rN; rIdx ← rIdx + rNOrig;
  rAddr ← baseFlow + rIdx; rEx ← *rAddr;
  rAddr ← baseCap + rIdx; rAddr2 ← *rAddr;
  if rEx = rAddr2 then [ rRel ← rRel ] else [ rRel ← cZero ];
  rV ← rV + cOne
]

private def phase1SatCheckCode : Code .standard 38 :=
  (ram[ rRel ← cOne; rV ← cZero ]).seq (Code.loop (.lt rV rNOrig) phase1SatCheckBody)

private def phase2CompactFlowPart : Code .standard 38 := ram[
  rIdx ← rU * rN; rIdx ← rIdx + rV;
  rAddr ← baseFlow + rIdx; rAddr2 ← *rAddr;
  rIdx ← rU * rNOrig; rIdx ← rIdx + rV;
  rAddr ← baseFlow + rIdx; *rAddr ← rAddr2;
  rAddr ← cTwo + rIdx; rAddr2 ← *rAddr;
  rAddr ← baseCap + rIdx; *rAddr ← rAddr2
]

private def phase2ScaleCostPart : Code .standard 38 := ram[
  rAddr ← rInCost + rIdx; rAddr2 ← *rAddr;
  rEx ← rAddr2 / cTwo; rCur ← rAddr2 % cTwo;
  rEx ← rEx * rN; rEx ← rEx + rEx; rEx ← rEx + rCur;
  rAddr ← baseScCost + rIdx; *rAddr ← rEx;
  rV ← rV + cOne
]

private def phase2CompactRowBody : Code .standard 38 :=
  phase2CompactFlowPart.seq phase2ScaleCostPart

private def phase2CompactOuterBody : Code .standard 38 :=
  (ram[ rV ← cZero ]).seq
    ((Code.loop (.lt rV rNOrig) phase2CompactRowBody).seq (ram[ rU ← rU + cOne ]))

private def phase2PrepTail : Code .standard 38 := ram[
  rN ← rNOrig; rTwoN ← rN + rN
]

private def phase2PrepCode : Code .standard 38 :=
  (ram[ rU ← cZero ]).seq
    ((Code.loop (.lt rU rNOrig) phase2CompactOuterBody).seq phase2PrepTail)

private def copyFlowOutBody : Code .standard 38 := ram[
  rAddr ← baseFlow + rIdx; rAddr2 ← *rAddr;
  rAddr ← outBase + cTwo; rAddr ← rAddr + rIdx;
  *rAddr ← rAddr2;
  rIdx ← rIdx + cOne
]

private def copyPiOutBody : Code .standard 38 := ram[
  rAddr ← basePi + rIdx; rAddr2 ← *rAddr;
  rAddr ← outBase + cTwo; rAddr ← rAddr + rRc; rAddr ← rAddr + rIdx;
  *rAddr ← rAddr2;
  rIdx ← rIdx + cOne
]

private def writeOutHdr : Code .standard 38 := ram[
  rRc ← rNOrig * rNOrig;
  rAddr2 ← rRc + rNOrig; rAddr2 ← rAddr2 + cOne;
  *outBase ← rAddr2;
  rAddr ← outBase + cOne; *rAddr ← cOne;
  rIdx ← cZero
]

private def writeOutCode : Code .standard 38 :=
  writeOutHdr.seq
    ((Code.loop (.lt rIdx rRc) copyFlowOutBody).seq
      ((ram[ rIdx ← cZero ]).seq (Code.loop (.lt rIdx rNOrig) copyPiOutBody)))

private def solveNonZeroCode : Code .standard 38 := ram[
  ⟪balCheckCode⟫;
  if rRel = cOne then [
    ⟪phase1PrepCode⟫;
    ⟪costScaleCode⟫;
    ⟪phase1SatCheckCode⟫;
    if rRel = cOne then [
      ⟪phase2PrepCode⟫;
      ⟪costScaleCode⟫;
      ⟪writeOutCode⟫
    ] else [ ⟪infeasOutCode⟫ ]
  ] else [ ⟪infeasOutCode⟫ ]
]

/-- Structured standard-basis Word-RAM minimum-cost flow solver (Phase I + Phase II). -/
private def solver : Code .standard 38 :=
  setupCode.seq (Code.branch (.eq rNOrig cZero) zeroNOutCode solveNonZeroCode)

/-- Flat standard-basis Word-RAM program computing `inst.answerWords`. -/
def program : Program .standard 38 := solver.program outBase

/-! #### Word-RAM layout, word-size fits, and `setupCode` / `balCheckCode` specs -/

private def inCostAddr (n : ℕ) : ℕ := 2 + n * n
private def inBalAddr (n : ℕ) : ℕ := 2 + 2 * n * n
private def capAddr (n : ℕ) : ℕ := 2 + 2 * n * n + n
private def scCostAddr (n : ℕ) : ℕ := capAddr n + (n + 1) * (n + 1)
private def flowAddr (n : ℕ) : ℕ := scCostAddr n + (n + 1) * (n + 1)
private def exAddr (n : ℕ) : ℕ := flowAddr n + (n + 1) * (n + 1)
private def piAddr (n : ℕ) : ℕ := exAddr n + (n + 1)
private def curAddr (n : ℕ) : ℕ := piAddr n + (n + 1)
private def ordAddr (n : ℕ) : ℕ := curAddr n + (n + 1)
private def outAddr (n : ℕ) : ℕ := ordAddr n + (n + 1)

private theorem capAddr_le_scCost (n : ℕ) : capAddr n ≤ scCostAddr n := by
  unfold scCostAddr; omega
private theorem capAddr_le_flow (n : ℕ) : capAddr n ≤ flowAddr n := by
  unfold flowAddr scCostAddr; omega
private theorem capAddr_le_ex (n : ℕ) : capAddr n ≤ exAddr n := by
  unfold exAddr flowAddr scCostAddr; omega
private theorem capAddr_le_pi (n : ℕ) : capAddr n ≤ piAddr n := by
  unfold piAddr exAddr flowAddr scCostAddr; omega
private theorem capAddr_le_cur (n : ℕ) : capAddr n ≤ curAddr n := by
  unfold curAddr piAddr exAddr flowAddr scCostAddr; omega
private theorem capAddr_le_ord (n : ℕ) : capAddr n ≤ ordAddr n := by
  unfold ordAddr curAddr piAddr exAddr flowAddr scCostAddr; omega

private theorem cap_ne_scCost {n a b : ℕ} (ha : a < (n + 1) * (n + 1)) :
    capAddr n + a ≠ scCostAddr n + b := by unfold scCostAddr; omega
private theorem cap_ne_flow {n a b : ℕ} (ha : a < (n + 1) * (n + 1)) :
    capAddr n + a ≠ flowAddr n + b := by unfold flowAddr scCostAddr; omega
private theorem scCost_ne_flow {n a b : ℕ} (ha : a < (n + 1) * (n + 1)) :
    scCostAddr n + a ≠ flowAddr n + b := by unfold flowAddr scCostAddr; omega
private theorem ex_ne_cur {n a b : ℕ} (ha : a < n + 1) :
    exAddr n + a ≠ curAddr n + b := by unfold curAddr piAddr; omega
private theorem ex_ne_ord {n a b : ℕ} (ha : a < n + 1) :
    exAddr n + a ≠ ordAddr n + b := by unfold ordAddr curAddr piAddr; omega
private theorem cur_ne_ord {n a b : ℕ} (ha : a < n + 1) :
    curAddr n + a ≠ ordAddr n + b := by unfold ordAddr; omega

private theorem init_mem_n (inst : CostFlowInstance) :
    (Data.init inst.encode : Data 38).mem 1 = inst.n := rfl

private theorem init_mem_encode_tail (inst : CostFlowInstance) (k : ℕ) :
    (Data.init inst.encode : Data 38).mem (2 + k) =
      ((((List.finRange inst.n).flatMap fun a => (List.finRange inst.n).map fun b =>
          inst.cap a b) ++
        ((List.finRange inst.n).flatMap fun a => (List.finRange inst.n).map fun b =>
          Signed.encode (inst.cost a b))) ++
        ((List.finRange inst.n).map fun v => Signed.encode (inst.balance v)))[k]?.getD 0 := by
  have h1 : (Data.init inst.encode : Data 38).mem (2 + k) = inst.encode.getD (1 + k) 0 := by
    rw [show 2 + k = (1 + k) + 1 by omega]; exact Data.init_mem_succ inst.encode _
  rw [h1, CostFlowInstance.encode, List.getD_eq_getElem?_getD, show 1 + k = k + 1 by omega,
    List.getElem?_cons_succ]

private theorem init_mem_cap (inst : CostFlowInstance) (u v : Fin inst.n) :
    (Data.init inst.encode : Data 38).mem (2 + (u.val * inst.n + v.val)) = inst.cap u v := by
  rw [init_mem_encode_tail]
  set capL := (List.finRange inst.n).flatMap fun a => (List.finRange inst.n).map fun b =>
    inst.cap a b
  have hcapLen : capL.length = inst.n * inst.n := CostFlowInstance.flatMap_finRange_length _ _
  have hlt1 : u.val * inst.n + v.val < capL.length :=
    hcapLen.symm ▸ List.mul_add_lt_sq u.isLt v.isLt
  rw [List.getElem?_append_left (by simp only [List.length_append]; omega),
    List.getElem?_append_left hlt1, List.getElem?_eq_getElem hlt1, Option.getD_some]
  exact CostFlowInstance.getElem_flatMap_finRange inst.cap u v hlt1

private theorem init_mem_cost (inst : CostFlowInstance) (u v : Fin inst.n) :
    (Data.init inst.encode : Data 38).mem (inCostAddr inst.n + (u.val * inst.n + v.val)) =
      Signed.encode (inst.cost u v) := by
  rw [show inCostAddr inst.n + (u.val * inst.n + v.val) =
      2 + (inst.n * inst.n + (u.val * inst.n + v.val)) by unfold inCostAddr; omega,
    init_mem_encode_tail]
  set capL := (List.finRange inst.n).flatMap fun a => (List.finRange inst.n).map fun b =>
    inst.cap a b
  set costL := (List.finRange inst.n).flatMap fun a => (List.finRange inst.n).map fun b =>
    Signed.encode (inst.cost a b)
  have hcapLen : capL.length = inst.n * inst.n := CostFlowInstance.flatMap_finRange_length _ _
  have hcostLen : costL.length = inst.n * inst.n := CostFlowInstance.flatMap_finRange_length _ _
  have hlt2 : u.val * inst.n + v.val < costL.length :=
    hcostLen.symm ▸ List.mul_add_lt_sq u.isLt v.isLt
  rw [List.getElem?_append_left (by simp only [List.length_append, hcapLen, hcostLen]; omega),
    List.getElem?_append_right (by omega), hcapLen, Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hlt2, Option.getD_some]
  exact CostFlowInstance.getElem_flatMap_finRange (fun a b => Signed.encode (inst.cost a b)) u v
    hlt2

private theorem init_mem_bal (inst : CostFlowInstance) (v : Fin inst.n) :
    (Data.init inst.encode : Data 38).mem (inBalAddr inst.n + v.val) =
      Signed.encode (inst.balance v) := by
  rw [show inBalAddr inst.n + v.val = 2 + (2 * inst.n * inst.n + v.val) by unfold inBalAddr; omega,
    init_mem_encode_tail]
  have h12Len : (((List.finRange inst.n).flatMap fun a => (List.finRange inst.n).map fun b =>
      inst.cap a b) ++ ((List.finRange inst.n).flatMap fun a => (List.finRange inst.n).map fun b =>
      Signed.encode (inst.cost a b))).length = 2 * inst.n * inst.n := by
    rw [List.length_append, CostFlowInstance.flatMap_finRange_length,
      CostFlowInstance.flatMap_finRange_length]; ring
  rw [List.getElem?_append_right (by omega), h12Len, Nat.add_sub_cancel_left,
    List.getElem?_map, List.getElem?_eq_getElem (by simp [v.isLt]), List.getElem_finRange]
  rfl

private theorem wordBound_ge_addr (inst : CostFlowInstance) :
    16 * (inst.n + 1) ^ 2 + 32 ≤ inst.wordBound := by
  unfold CostFlowInstance.wordBound
  have h1 : 16 * (inst.n + 1) ^ 2 * 1 ≤ 16 * (inst.n + 1) ^ 2 * (inst.maxCap + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

private theorem fits_addr {inst : CostFlowInstance} {w a : ℕ} (hw : Fits w inst.wordBound)
    (ha : a ≤ 16 * (inst.n + 1) ^ 2 + 32) : Fits w a :=
  hw.of_le (ha.trans (wordBound_ge_addr inst))

private theorem width_ge_six {inst : CostFlowInstance} {w : ℕ} (hw : Fits w inst.wordBound) :
    6 ≤ w := by
  have h32 : 32 < 2 ^ w := hw.of_le (by unfold CostFlowInstance.wordBound; omega)
  by_contra hlt
  have hpow : 2 ^ w ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem signed_fits_of_eight_mul {inst : CostFlowInstance} {w : ℕ}
    (hw : Fits w inst.wordBound) {z : ℤ} (hz : 8 * (z.natAbs + 1) ≤ inst.wordBound) :
    GenericRAM.Signed.Fits (w - 2) z := by
  have hw6 := width_ge_six hw
  have hpow : 2 ^ w = 8 * 2 ^ (w - 2 - 1) := by
    have heq : w = (w - 2 - 1) + 3 := by omega
    conv_lhs => rw [heq, pow_add]
    ring
  have hlt8 : 8 * (z.natAbs + 1) < 2 ^ w := hw.of_le hz
  have habs_lt : z.natAbs < 2 ^ (w - 2 - 1) := by omega
  have h2p : (0 : ℤ) ≤ (2 : ℤ) ^ (w - 2 - 1) := by positivity
  have hnat : GenericRAM.Signed.Fits (w - 2) ((z.natAbs : ℕ) : ℤ) :=
    ⟨by omega, by omega, by exact_mod_cast habs_lt⟩
  exact hnat.of_natAbs_le (by simp)

private theorem signed_fits_cost_bound {inst : CostFlowInstance} {w : ℕ}
    (hw : Fits w inst.wordBound) (hn : 0 < inst.n) {z : ℤ}
    (hz : z.natAbs ≤ (12 * inst.n + 14) * (inst.n + 2) * (inst.maxAbsCost + 1)) :
    GenericRAM.Signed.Fits (w - 2) z := by
  refine signed_fits_of_eight_mul hw ?_
  unfold CostFlowInstance.wordBound
  have hA : 12 * inst.n + 14 ≤ 24 * inst.n + 2 := by omega
  have hB : (12 * inst.n + 14) * (inst.n + 2) * (inst.maxAbsCost + 1) ≤
      (24 * inst.n + 2) * (inst.n + 2) * (inst.maxAbsCost + 1) := by gcongr
  have hC : (24 * inst.n + 2) * (inst.n + 2) * (inst.maxAbsCost + 1) + 1 ≤
      (24 * inst.n + 2) * (inst.n + 2) * (inst.maxAbsCost + 2) := by nlinarith
  have hD : 8 * (z.natAbs + 1) ≤
      8 * ((24 * inst.n + 2) * (inst.n + 2) * (inst.maxAbsCost + 2)) :=
    Nat.mul_le_mul_left 8 (by omega)
  have hE : 8 * ((24 * inst.n + 2) * (inst.n + 2) * (inst.maxAbsCost + 2)) =
      8 * (24 * inst.n + 2) * (inst.n + 2) * (inst.maxAbsCost + 2) := by ring
  omega

private theorem signed_fits_ex_bound {inst : CostFlowInstance} {w : ℕ}
    (hw : Fits w inst.wordBound) {z : ℤ}
    (hz : z.natAbs ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap) :
    GenericRAM.Signed.Fits (w - 2) z := by
  refine signed_fits_of_eight_mul hw ?_
  unfold CostFlowInstance.wordBound
  have h1 : 1 ≤ (inst.n + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
  have h2 : 8 * (2 * (inst.n + 1) ^ 2 * inst.maxCap + 1) ≤
      16 * (inst.n + 1) ^ 2 * (inst.maxCap + 2) := by nlinarith
  omega

private theorem fits_val_of_ex_bound {inst : CostFlowInstance} {w k : ℕ}
    (hw : Fits w inst.wordBound) (hk : k ≤ 4 * (inst.n + 1) ^ 2 * inst.maxCap + 2) :
    Fits w k := by
  refine hw.of_le ?_
  unfold CostFlowInstance.wordBound
  have h1 : 1 ≤ (inst.n + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
  nlinarith

private theorem fits_val_of_cost_bound {inst : CostFlowInstance} {w k : ℕ}
    (hw : Fits w inst.wordBound) (hn : 0 < inst.n)
    (hk : k ≤ 2 * (12 * inst.n + 14) * (inst.n + 2) * (inst.maxAbsCost + 1) + 2) :
    Fits w k := by
  refine hw.of_le ?_
  unfold CostFlowInstance.wordBound
  have hA : 2 * (12 * inst.n + 14) ≤ 8 * (24 * inst.n + 2) := by omega
  have hB : 2 * (12 * inst.n + 14) * (inst.n + 2) * (inst.maxAbsCost + 1) ≤
      8 * (24 * inst.n + 2) * (inst.n + 2) * (inst.maxAbsCost + 2) := by
    gcongr; omega
  omega

private theorem exec_signedAdd_w {inst : CostFlowInstance} {w : ℕ} (hw : Fits w inst.wordBound)
    {a b : ℤ} (ha : GenericRAM.Signed.Fits (w - 2) a) (hb : GenericRAM.Signed.Fits (w - 2) b)
    (x : Data 38) (hxa : x.regs Signed.left = Signed.encode a)
    (hxb : x.regs Signed.right = Signed.encode b) :
    ∃ y, ExecWithin w Signed.add x y 15 ∧
      y.regs Signed.result = Signed.encode (a + b) ∧ Signed.Frame x y := by
  have hw6 := width_ge_six hw
  have hw_eq : (w - 2) + 2 = w := by omega
  obtain ⟨y, hy_ex, hy_res, hy_fr⟩ := Signed.exec_add ha hb x hxa hxb
  rw [hw_eq] at hy_ex
  exact ⟨y, hy_ex, hy_res, hy_fr⟩

private theorem exec_signedSub_w {inst : CostFlowInstance} {w : ℕ} (hw : Fits w inst.wordBound)
    {a b : ℤ} (ha : GenericRAM.Signed.Fits (w - 2) a) (hb : GenericRAM.Signed.Fits (w - 2) b)
    (x : Data 38) (hxa : x.regs Signed.left = Signed.encode a)
    (hxb : x.regs Signed.right = Signed.encode b) :
    ∃ y, ExecWithin w Signed.subtract x y 17 ∧
      y.regs Signed.result = Signed.encode (a - b) ∧ Signed.Frame x y := by
  have hw6 := width_ge_six hw
  have hw_eq : (w - 2) + 2 = w := by omega
  obtain ⟨y, hy_ex, hy_res, hy_fr⟩ := Signed.exec_subtract ha hb x hxa hxb
  rw [hw_eq] at hy_ex
  exact ⟨y, hy_ex, hy_res, hy_fr⟩

private structure CtxInv (inst : CostFlowInstance) (x : Data 38) : Prop where
  hcZero : x.regs cZero = 0
  hcOne : x.regs cOne = 1
  hcTwo : x.regs cTwo = 2
  hrNOrig : x.regs rNOrig = inst.n
  hrInCost : x.regs rInCost = inCostAddr inst.n
  hrInBal : x.regs rInBal = inBalAddr inst.n
  hbaseCap : x.regs baseCap = capAddr inst.n
  hbaseScCost : x.regs baseScCost = scCostAddr inst.n
  hbaseFlow : x.regs baseFlow = flowAddr inst.n
  hbaseEx : x.regs baseEx = exAddr inst.n
  hbasePi : x.regs basePi = piAddr inst.n
  hbaseCur : x.regs baseCur = curAddr inst.n
  hbaseOrd : x.regs baseOrd = ordAddr inst.n
  houtBase : x.regs outBase = outAddr inst.n
  mem_input : ∀ a < capAddr inst.n, x.mem a = (Data.init inst.encode : Data 38).mem a

private theorem reg_ne_of_le_22 {i r : Fin 38} (hi : i.val ≤ 22) (hr : 23 ≤ r.val) : i ≠ r := by
  intro h; rw [h] at hi; omega

private theorem reg_ne_of_ge_9 {i r : Fin 38} (hi : 9 ≤ i.val) (hr : r.val < 9) : i ≠ r := by
  intro h; rw [h] at hi; omega

private theorem CtxInv.of_regs_mem {inst : CostFlowInstance} {x y : Data 38} (hx : CtxInv inst x)
    (hr : ∀ i : Fin 38, 9 ≤ i.val → i.val ≤ 22 → y.regs i = x.regs i)
    (hm : ∀ a < capAddr inst.n, y.mem a = x.mem a) : CtxInv inst y where
  hcZero := (hr cZero (by decide) (by decide)).trans hx.hcZero
  hcOne := (hr cOne (by decide) (by decide)).trans hx.hcOne
  hcTwo := (hr cTwo (by decide) (by decide)).trans hx.hcTwo
  hrNOrig := (hr rNOrig (by decide) (by decide)).trans hx.hrNOrig
  hrInCost := (hr rInCost (by decide) (by decide)).trans hx.hrInCost
  hrInBal := (hr rInBal (by decide) (by decide)).trans hx.hrInBal
  hbaseCap := (hr baseCap (by decide) (by decide)).trans hx.hbaseCap
  hbaseScCost := (hr baseScCost (by decide) (by decide)).trans hx.hbaseScCost
  hbaseFlow := (hr baseFlow (by decide) (by decide)).trans hx.hbaseFlow
  hbaseEx := (hr baseEx (by decide) (by decide)).trans hx.hbaseEx
  hbasePi := (hr basePi (by decide) (by decide)).trans hx.hbasePi
  hbaseCur := (hr baseCur (by decide) (by decide)).trans hx.hbaseCur
  hbaseOrd := (hr baseOrd (by decide) (by decide)).trans hx.hbaseOrd
  houtBase := (hr outBase (by decide) (by decide)).trans hx.houtBase
  mem_input a ha := (hm a ha).trans (hx.mem_input a ha)

private theorem CtxInv.set {inst : CostFlowInstance} {x : Data 38} (hx : CtxInv inst x)
    {r : Fin 38} (hr : r.val < 9 ∨ 23 ≤ r.val) (v : ℕ) : CtxInv inst (x.set r v) :=
  hx.of_regs_mem (fun i hi1 hi2 => by
    have hne : i ≠ r := fun heq => by rw [heq] at hi1 hi2; omega
    simp [Data.set, Function.update_of_ne hne]) (fun _ _ => rfl)

private theorem CtxInv.write_ge {inst : CostFlowInstance} {x : Data 38} (hx : CtxInv inst x)
    {a : ℕ} (ha : capAddr inst.n ≤ a) (v : ℕ) : CtxInv inst (x.write a v) :=
  hx.of_regs_mem (fun _ _ _ => rfl) fun b hb => Data.write_mem_of_ne (by omega) _

private theorem CtxInv.of_delimit {inst : CostFlowInstance} {x y : Data 38} (hx : CtxInv inst x)
    (hfr : Signed.Frame x y) : CtxInv inst y :=
  hx.of_regs_mem (fun i hi1 _ => hfr.2 i (Or.inr hi1)) fun a _ => congrFun hfr.1 a

private theorem CtxInv.mem_cap {inst : CostFlowInstance} {x : Data 38} (hx : CtxInv inst x)
    (u v : Fin inst.n) : x.mem (2 + (u.val * inst.n + v.val)) = inst.cap u v := by
  have hlt : u.val * inst.n + v.val < inst.n * inst.n := List.mul_add_lt_sq u.isLt v.isLt
  have h2 : 2 * inst.n * inst.n = inst.n * inst.n + inst.n * inst.n := by ring
  rw [hx.mem_input _ (by unfold capAddr; omega)]
  exact init_mem_cap inst u v

private theorem CtxInv.mem_cost {inst : CostFlowInstance} {x : Data 38} (hx : CtxInv inst x)
    (u v : Fin inst.n) :
    x.mem (inCostAddr inst.n + (u.val * inst.n + v.val)) = Signed.encode (inst.cost u v) := by
  have hlt : u.val * inst.n + v.val < inst.n * inst.n := List.mul_add_lt_sq u.isLt v.isLt
  have h2 : 2 * inst.n * inst.n = inst.n * inst.n + inst.n * inst.n := by ring
  rw [hx.mem_input _ (by unfold inCostAddr capAddr; omega)]
  exact init_mem_cost inst u v

private theorem CtxInv.mem_bal {inst : CostFlowInstance} {x : Data 38} (hx : CtxInv inst x)
    (v : Fin inst.n) : x.mem (inBalAddr inst.n + v.val) = Signed.encode (inst.balance v) := by
  rw [hx.mem_input _ (by unfold inBalAddr capAddr; have := v.isLt; omega)]
  exact init_mem_bal inst v

private theorem capAddr_le_outAddr (n : ℕ) : capAddr n ≤ outAddr n := by
  unfold outAddr ordAddr curAddr piAddr exAddr flowAddr scCostAddr capAddr; omega

private theorem fits_capAddr_add {inst : CostFlowInstance} {w k : ℕ} (hw : Fits w inst.wordBound)
    (hk : k ≤ (inst.n + 1) * (inst.n + 1)) : Fits w (capAddr inst.n + k) :=
  fits_addr hw (by unfold capAddr; nlinarith)

private theorem fits_scCostAddr_add {inst : CostFlowInstance} {w k : ℕ} (hw : Fits w inst.wordBound)
    (hk : k ≤ (inst.n + 1) * (inst.n + 1)) : Fits w (scCostAddr inst.n + k) :=
  fits_addr hw (by unfold scCostAddr capAddr; nlinarith)

private theorem fits_flowAddr_add {inst : CostFlowInstance} {w k : ℕ} (hw : Fits w inst.wordBound)
    (hk : k ≤ (inst.n + 1) * (inst.n + 1)) : Fits w (flowAddr inst.n + k) :=
  fits_addr hw (by unfold flowAddr scCostAddr capAddr; nlinarith)

private theorem fits_exAddr_add {inst : CostFlowInstance} {w k : ℕ} (hw : Fits w inst.wordBound)
    (hk : k ≤ inst.n + 1) : Fits w (exAddr inst.n + k) :=
  fits_addr hw (by unfold exAddr flowAddr scCostAddr capAddr; nlinarith)

private theorem fits_piAddr_add {inst : CostFlowInstance} {w k : ℕ} (hw : Fits w inst.wordBound)
    (hk : k ≤ inst.n + 1) : Fits w (piAddr inst.n + k) :=
  fits_addr hw (by unfold piAddr exAddr flowAddr scCostAddr capAddr; nlinarith)

private theorem fits_curAddr_add {inst : CostFlowInstance} {w k : ℕ} (hw : Fits w inst.wordBound)
    (hk : k ≤ inst.n + 1) : Fits w (curAddr inst.n + k) :=
  fits_addr hw (by unfold curAddr piAddr exAddr flowAddr scCostAddr capAddr; nlinarith)

private theorem fits_ordAddr_add {inst : CostFlowInstance} {w k : ℕ} (hw : Fits w inst.wordBound)
    (hk : k ≤ inst.n + 1) : Fits w (ordAddr inst.n + k) :=
  fits_addr hw (by unfold ordAddr curAddr piAddr exAddr flowAddr scCostAddr capAddr; nlinarith)

private theorem fits_outAddr_add {inst : CostFlowInstance} {w k : ℕ} (hw : Fits w inst.wordBound)
    (hk : k ≤ inst.n * inst.n + inst.n + 4) : Fits w (outAddr inst.n + k) :=
  fits_addr hw (by
    unfold outAddr ordAddr curAddr piAddr exAddr flowAddr scCostAddr capAddr; nlinarith)

private theorem exec_loop_count_zero (w : ℕ) {rLim : Fin 38} {bound : ℕ}
    (body : Code .standard 38) (rIdx : Fin 38) (stepB : ℕ)
    (P : ℕ → Data 38 → Prop)
    (hlim : ∀ s k, P k s → s.regs rLim = bound)
    (hstep : ∀ k (s : Data 38), k < bound → s.regs rIdx = k → P k s →
      ∃ s', ExecWithin w body s s' stepB ∧ P (k + 1) s' ∧ s'.regs rIdx = k + 1)
    {x : Data 38} (h0 : x.regs rIdx = 0) (hxP : P 0 x) :
    ∃ y, ExecWithin w (Code.loop (.lt rIdx rLim) body) x y (bound * (stepB + 2) + 2) ∧
      P bound y := by
  obtain ⟨y, hy_ex, hy_P, _⟩ := ExecWithin.loop_count P (fun s hs => hlim s _ hs)
    (fun s hs hlt => hstep (s.regs rIdx) s hlt rfl hs)
    (by rw [h0]; exact Nat.zero_le _) (h0 ▸ hxP)
  rw [h0, Nat.sub_zero] at hy_ex
  exact ⟨y, hy_ex, hy_P⟩

private theorem fin_filter_insert_sum_le {m : ℕ} (f : Fin m → ℕ) (B : ℕ)
    (hf : ∀ z, f z ≤ B) {k : ℕ} (hlt : k < m) :
    (∑ z ∈ Finset.univ.filter (fun z : Fin m => z.val < k), f z) + f ⟨k, hlt⟩ ≤ m * B := by
  have hu : (⟨k, hlt⟩ : Fin m) ∉ Finset.univ.filter (fun z : Fin m => z.val < k) := by simp
  rw [Nat.add_comm, ← Finset.sum_insert hu]
  calc (∑ z ∈ insert ⟨k, hlt⟩ (Finset.univ.filter (fun z : Fin m => z.val < k)), f z)
      ≤ ∑ z : Fin m, f z := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ ∑ _ : Fin m, B := Finset.sum_le_sum fun z _ => hf z
    _ = m * B := by simp

private theorem setupCode_spec (inst : CostFlowInstance) {w : ℕ} (hw : Fits w inst.wordBound) :
    ∃ y, ExecWithin w setupCode (Data.init inst.encode) y 17 ∧ CtxInv inst y := by
  have h1 : 2 + inst.n * inst.n = inCostAddr inst.n := rfl
  have h2 : inCostAddr inst.n + inst.n * inst.n = inBalAddr inst.n := by
    unfold inCostAddr inBalAddr; ring
  have h3 : inBalAddr inst.n + inst.n = capAddr inst.n := rfl
  have h4 : capAddr inst.n + (inst.n + 1) * (inst.n + 1) = scCostAddr inst.n := rfl
  have h5 : scCostAddr inst.n + (inst.n + 1) * (inst.n + 1) = flowAddr inst.n := rfl
  have h6 : flowAddr inst.n + (inst.n + 1) * (inst.n + 1) = exAddr inst.n := rfl
  have h7 : exAddr inst.n + (inst.n + 1) = piAddr inst.n := rfl
  have h8 : piAddr inst.n + (inst.n + 1) = curAddr inst.n := rfl
  have h9 : curAddr inst.n + (inst.n + 1) = ordAddr inst.n := rfl
  have h10 : ordAddr inst.n + (inst.n + 1) = outAddr inst.n := rfl
  refine WP.exists_execWithin ?_
  wram_exec [setupCode, init_mem_n inst, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    fits_addr hw (by omega : 0 ≤ _), fits_addr hw (by omega : 1 ≤ _),
    fits_addr hw (by omega : 2 ≤ _), fits_addr hw (by nlinarith : inst.n * inst.n ≤ _),
    fits_addr hw (by unfold inCostAddr; nlinarith : inCostAddr inst.n ≤ _),
    fits_addr hw (by unfold inBalAddr; nlinarith : inBalAddr inst.n ≤ _),
    (by simpa using fits_capAddr_add hw (Nat.zero_le _) : Fits w (capAddr inst.n)),
    fits_addr hw (by nlinarith : inst.n + 1 ≤ _),
    fits_addr hw (by nlinarith : (inst.n + 1) * (inst.n + 1) ≤ _),
    (by simpa using fits_scCostAddr_add hw (Nat.zero_le _) : Fits w (scCostAddr inst.n)),
    (by simpa using fits_flowAddr_add hw (Nat.zero_le _) : Fits w (flowAddr inst.n)),
    (by simpa using fits_exAddr_add hw (Nat.zero_le _) : Fits w (exAddr inst.n)),
    (by simpa using fits_piAddr_add hw (Nat.zero_le _) : Fits w (piAddr inst.n)),
    (by simpa using fits_curAddr_add hw (Nat.zero_le _) : Fits w (curAddr inst.n)),
    (by simpa using fits_ordAddr_add hw (Nat.zero_le _) : Fits w (ordAddr inst.n)),
    (by simpa using fits_outAddr_add hw (Nat.zero_le _) : Fits w (outAddr inst.n))]
  exact ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp [h1], by wram_simp [h1, h2], by wram_simp [h1, h2, h3],
    by wram_simp [h1, h2, h3, h4], by wram_simp [h1, h2, h3, h4, h5],
    by wram_simp [h1, h2, h3, h4, h5, h6], by wram_simp [h1, h2, h3, h4, h5, h6, h7],
    by wram_simp [h1, h2, h3, h4, h5, h6, h7, h8],
    by wram_simp [h1, h2, h3, h4, h5, h6, h7, h8, h9],
    by wram_simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10], fun _ _ => rfl⟩

private theorem exec_inc_reg {inst : CostFlowInstance} {w : ℕ} {x : Data 38}
    (hx : CtxInv inst x) (r : Fin 38) {k : ℕ} (hr : x.regs r = k) (hf : Fits w (k + 1)) :
    ExecWithin (B := .standard) w (ram[ r ← r + cOne ]) x (x.set r (k + 1)) 1 := by
  have h := ExecWithin.bin (w := w) (x := x) (f := .add) (d := r) (i := r) (j := cOne)
    (by simpa [BinOp.eval, hr, hx.hcOne] using hf)
  simpa [BinOp.eval, hr, hx.hcOne] using h

private theorem exec_zero_reg {inst : CostFlowInstance} (w : ℕ) {x : Data 38}
    (hx : CtxInv inst x) (r : Fin 38) :
    ExecWithin (B := .standard) w (ram[ r ← cZero ]) x (x.set r 0) 1 := by
  simpa only [hx.hcZero] using ExecWithin.copy (B := .standard) (w := w) (x := x) (d := r)
    (s := cZero)

private theorem fin_filter_lt_succ {n k : ℕ} (hlt : k < n) :
    Finset.univ.filter (fun z : Fin n => z.val < k + 1) =
      insert ⟨k, hlt⟩ (Finset.univ.filter (fun z : Fin n => z.val < k)) := by
  ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.ext_iff]; omega

private theorem forall_fin_lt_succ_iff {n k : ℕ} (hlt : k < n) {P : Fin n → Prop}
    (hP : P ⟨k, hlt⟩) :
    (∀ z : Fin n, z.val < k → P z) ↔ (∀ z : Fin n, z.val < k + 1 → P z) := by
  refine ⟨fun h z hz => ?_, fun h z hz => h z (by omega)⟩
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hz) with hz' | hze
  · exact h z hz'
  · exact (Fin.ext hze : z = ⟨k, hlt⟩) ▸ hP

private theorem fits_balance_parts (inst : CostFlowInstance) {w k : ℕ}
    (hw : Fits w inst.wordBound) (hin : InputFits w inst.encode) (hlt : k < inst.n) :
    let u : Fin inst.n := ⟨k, hlt⟩
    Fits w (inBalAddr inst.n + k) ∧ Fits w (inst.balance u).natAbs ∧
      Fits w (if inst.balance u < 0 then 1 else 0) := by
  intro u
  have hbal_fit : Fits w (Signed.encode (inst.balance u)) :=
    hin.2 _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr
      ⟨u, List.mem_finRange u, rfl⟩)))
  exact ⟨fits_addr hw (by unfold inBalAddr; nlinarith),
    hbal_fit.of_le (by rw [← Signed.encode_div_two]; exact Nat.div_le_self _ 2),
    by split_ifs <;> exact fits_addr hw (by omega)⟩

private theorem triple_write_step {m : ℕ → ℕ} {b1 b2 b3 L k v1 v2 v3 : ℕ}
    {f1 f2 f3 : ℕ → ℕ} (hk : k < L)
    (h12 : ∀ a b, a < L → b < L → b1 + a ≠ b2 + b)
    (h13 : ∀ a b, a < L → b < L → b1 + a ≠ b3 + b)
    (h23 : ∀ a b, a < L → b < L → b2 + a ≠ b3 + b)
    (hprev : ∀ i < k, m (b1 + i) = f1 i ∧ m (b2 + i) = f2 i ∧ m (b3 + i) = f3 i)
    (hk1 : v1 = f1 k) (hk2 : v2 = f2 k) (hk3 : v3 = f3 k) :
    let m' := Function.update (Function.update (Function.update m (b1 + k) v1) (b2 + k) v2)
      (b3 + k) v3
    ∀ i < k + 1, m' (b1 + i) = f1 i ∧ m' (b2 + i) = f2 i ∧ m' (b3 + i) = f3 i := by
  intro m' i hi
  dsimp only [m']
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | hik
  · refine ⟨?_, ?_, ?_⟩
    · rw [Function.update_of_ne (h13 i k (by omega) hk),
        Function.update_of_ne (h12 i k (by omega) hk), Function.update_of_ne (by omega)]
      exact (hprev i hi').1
    · rw [Function.update_of_ne (h23 i k (by omega) hk), Function.update_of_ne (by omega),
        Function.update_of_ne (Ne.symm (h12 k i hk (by omega)))]
      exact (hprev i hi').2.1
    · rw [Function.update_of_ne (by omega),
        Function.update_of_ne (Ne.symm (h23 k i hk (by omega))),
        Function.update_of_ne (Ne.symm (h13 k i hk (by omega)))]
      exact (hprev i hi').2.2
  · subst hik
    refine ⟨?_, ?_, ?_⟩
    · rw [Function.update_of_ne (h13 i i hk hk), Function.update_of_ne (h12 i i hk hk),
        Function.update_self, hk1]
    · rw [Function.update_of_ne (h23 i i hk hk), Function.update_self, hk2]
    · rw [Function.update_self, hk3]

private theorem zeroNOutCode_spec (inst : CostFlowInstance) {w : ℕ} (hw : Fits w inst.wordBound)
    (hn0 : inst.n = 0) {x : Data 38} (hx : CtxInv inst x) :
    ∃ y, ExecWithin w zeroNOutCode x y 3 ∧ CtxInv inst y ∧
      outputList y.mem (y.regs outBase) = inst.answerWords := by
  have hf_o1 : Fits w (outAddr inst.n + 1) :=
    fits_addr hw (by
      unfold outAddr ordAddr curAddr piAddr exAddr flowAddr scCostAddr capAddr; nlinarith)
  refine WP.exists_execWithin ?_
  wram_exec [zeroNOutCode, hx.houtBase, hx.hcOne, hf_o1]
  have hge := capAddr_le_outAddr inst.n
  have hy_ctx : CtxInv inst
      (((x.write (outAddr inst.n) 1).set rAddr (outAddr inst.n + 1)).write
        (outAddr inst.n + 1) 1) :=
    ((hx.write_ge hge 1).set (by decide) _).write_ge (by omega) 1
  refine ⟨hy_ctx, ?_⟩
  have hans : inst.answerWords = [1] := by
    simp [CostFlowInstance.answerWords, CostFlowInstance.solve, hn0]
  rw [hy_ctx.houtBase, hans, outputList_eq_iff]
  refine ⟨?_, fun i => ?_⟩
  · simp [Data.write_mem_of_ne (by omega : outAddr inst.n ≠ outAddr inst.n + 1),
      Data.write_mem_self]
  · simp [Block.read, Data.write_mem_self]

private theorem infeasOutCode_spec (inst : CostFlowInstance) {w : ℕ} {x : Data 38}
    (hx : CtxInv inst x) :
    ∃ y, ExecWithin w infeasOutCode x y 1 ∧ CtxInv inst y ∧
      outputList y.mem (y.regs outBase) = [] := by
  refine WP.exists_execWithin ?_
  wram_exec [infeasOutCode, hx.houtBase, hx.hcZero]
  have hy_ctx : CtxInv inst (x.write (outAddr inst.n) 0) :=
    hx.write_ge (capAddr_le_outAddr inst.n) 0
  refine ⟨hy_ctx, ?_⟩
  rw [hy_ctx.houtBase, outputList_eq_iff]
  exact ⟨Data.write_mem_self _ _ _, fun i => Fin.elim0 i⟩

private theorem capSumLoop_spec (inst : CostFlowInstance) {w : ℕ} (hw : Fits w inst.wordBound)
    (u : Fin inst.n) (body : Code .standard 38) (entry : Fin inst.n → ℕ)
    (hcap_le : ∀ v : Fin inst.n, entry v ≤ inst.maxCap)
    (hbody : ∀ (t : Data 38) (v : Fin inst.n),
      CtxInv inst t → t.regs rU = u.val → t.regs rV = v.val →
      Fits w (t.regs rPos + entry v) → Fits w (v.val + 1) →
      ∃ t', ExecWithin w body t t' 6 ∧ CtxInv inst t' ∧ t'.mem = t.mem ∧
        t'.regs rU = u.val ∧ t'.regs rRel = t.regs rRel ∧ t'.regs rDelta = t.regs rDelta ∧
        t'.regs rRc = t.regs rRc ∧ t'.regs rEx = t.regs rEx ∧
        t'.regs rPos = t.regs rPos + entry v ∧ t'.regs rV = v.val + 1)
    {x : Data 38} (hx : CtxInv inst x)
    (hu : x.regs rU = u.val) (hpos : x.regs rPos = 0) (hv : x.regs rV = 0) :
    ∃ y, ExecWithin w (Code.loop (.lt rV rNOrig) body) x y (8 * inst.n + 2) ∧
      CtxInv inst y ∧ y.mem = x.mem ∧
      y.regs rU = u.val ∧ y.regs rRel = x.regs rRel ∧ y.regs rDelta = x.regs rDelta ∧
      y.regs rRc = x.regs rRc ∧ y.regs rEx = x.regs rEx ∧
      y.regs rPos = ∑ v : Fin inst.n, entry v := by
  let P (j : ℕ) (t : Data 38) : Prop :=
    CtxInv inst t ∧ t.mem = x.mem ∧ t.regs rU = u.val ∧ t.regs rRel = x.regs rRel ∧
    t.regs rDelta = x.regs rDelta ∧ t.regs rRc = x.regs rRc ∧ t.regs rEx = x.regs rEx ∧
    t.regs rPos = ∑ v ∈ Finset.univ.filter (fun v : Fin inst.n => v.val < j), entry v
  obtain ⟨y, hy_ex, hyc, hymem, hyu, hyrel, hydel, hyrc, hyex, hypos⟩ :=
    exec_loop_count_zero w body rV 6 P (fun t _ ht => ht.1.hrNOrig)
    (fun j t hjlt hj ⟨htc, htmem, htu, htrel, htdel, htrc, htex, htpos⟩ => by
      let v : Fin inst.n := ⟨j, hjlt⟩
      have hnv : v ∉ Finset.univ.filter (fun y : Fin inst.n => y.val < j) := by simp [v]
      have hsum_le : t.regs rPos + entry v ≤ inst.n * inst.maxCap := by
        rw [htpos]; exact fin_filter_insert_sum_le entry inst.maxCap hcap_le hjlt
      obtain ⟨t', ht'ex, ht'c, ht'm, ht'u, ht'rel, ht'del, ht'rc, ht'exr, ht'pos, ht'v⟩ :=
        hbody t v htc htu hj (fits_val_of_ex_bound hw (by nlinarith)) (fits_addr hw (by nlinarith))
      exact ⟨t', ht'ex, ⟨ht'c, ht'm.trans htmem, ht'u, ht'rel.trans htrel, ht'del.trans htdel,
        ht'rc.trans htrc, ht'exr.trans htex,
        by rw [ht'pos, fin_filter_lt_succ hjlt, Finset.sum_insert hnv, htpos]; omega⟩, ht'v⟩)
    hv ⟨hx, rfl, hu, rfl, rfl, rfl, rfl, by simp [hpos]⟩
  refine ⟨y, hy_ex.mono (by omega), hyc, hymem, hyu, hyrel, hydel, hyrc, hyex, ?_⟩
  rw [hypos]; congr 1; exact Finset.filter_true_of_mem fun v _ => v.isLt

private theorem rowCapLoop_spec (inst : CostFlowInstance) {w : ℕ} (hw : Fits w inst.wordBound)
    (u : Fin inst.n) {x : Data 38} (hx : CtxInv inst x)
    (hu : x.regs rU = u.val) (hpos : x.regs rPos = 0) (hv : x.regs rV = 0) :
    ∃ y, ExecWithin w (Code.loop (.lt rV rNOrig) rowCapBody) x y (8 * inst.n + 2) ∧
      CtxInv inst y ∧ y.mem = x.mem ∧
      y.regs rU = u.val ∧ y.regs rRel = x.regs rRel ∧ y.regs rDelta = x.regs rDelta ∧
      y.regs rRc = x.regs rRc ∧ y.regs rEx = x.regs rEx ∧
      y.regs rPos = ∑ v : Fin inst.n, inst.cap u v :=
  capSumLoop_spec inst hw u rowCapBody (inst.cap u) (inst.cap_le_maxCap u)
    (fun t v htc htu htv hf_pos hf_j1 => by
      have hlt_u := u.isLt; have hlt_v := v.isLt
      have hf1 : Fits w (u.val * inst.n) := fits_addr hw (by nlinarith)
      have hf2 : Fits w (u.val * inst.n + v.val) := fits_addr hw (by nlinarith)
      have hf3 : Fits w (2 + (u.val * inst.n + v.val)) := fits_addr hw (by nlinarith)
      refine WP.exists_execWithin ?_
      wram_exec [rowCapBody, htv, htc.hrNOrig, htu, htc.hcTwo, htc.mem_cap u v, htc.hcOne,
        hf1, hf2, hf3, hf_pos, hf_j1]
      exact ⟨(((((htc.set (by decide) _).set (by decide) _).set (by decide) _).set
          (by decide) _).set (by decide) _).set (by decide) _, rfl, by wram_simp [htu],
        by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩)
    hx hu hpos hv

private theorem colCapLoop_spec (inst : CostFlowInstance) {w : ℕ} (hw : Fits w inst.wordBound)
    (u : Fin inst.n) {x : Data 38} (hx : CtxInv inst x)
    (hu : x.regs rU = u.val) (hpos : x.regs rPos = 0) (hv : x.regs rV = 0) :
    ∃ y, ExecWithin w (Code.loop (.lt rV rNOrig) colCapBody) x y (8 * inst.n + 2) ∧
      CtxInv inst y ∧ y.mem = x.mem ∧
      y.regs rU = u.val ∧ y.regs rRel = x.regs rRel ∧ y.regs rDelta = x.regs rDelta ∧
      y.regs rRc = x.regs rRc ∧ y.regs rEx = x.regs rEx ∧
      y.regs rPos = ∑ v : Fin inst.n, inst.cap v u :=
  capSumLoop_spec inst hw u colCapBody (fun v => inst.cap v u) (fun v => inst.cap_le_maxCap v u)
    (fun t v htc htu htv hf_pos hf_j1 => by
      have hlt_u := u.isLt; have hlt_v := v.isLt
      have hf1 : Fits w (v.val * inst.n) := fits_addr hw (by nlinarith)
      have hf2 : Fits w (v.val * inst.n + u.val) := fits_addr hw (by nlinarith)
      have hf3 : Fits w (2 + (v.val * inst.n + u.val)) := fits_addr hw (by nlinarith)
      refine WP.exists_execWithin ?_
      wram_exec [colCapBody, htv, htc.hrNOrig, htu, htc.hcTwo, htc.mem_cap v u, htc.hcOne,
        hf1, hf2, hf3, hf_pos, hf_j1]
      exact ⟨(((((htc.set (by decide) _).set (by decide) _).set (by decide) _).set
          (by decide) _).set (by decide) _).set (by decide) _, rfl, by wram_simp [htu],
        by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩)
    hx hu hpos hv

private abbrev balOkVertex (inst : CostFlowInstance) (u : Fin inst.n) : Prop :=
  (0 ≤ inst.balance u → inst.balance u ≤ ∑ v : Fin inst.n, (inst.cap u v : ℤ)) ∧
  (inst.balance u < 0 → -inst.balance u ≤ ∑ v : Fin inst.n, (inst.cap v u : ℤ))

private def posBalPart (inst : CostFlowInstance) (u : Fin inst.n) : ℕ :=
  if 0 ≤ inst.balance u ∧ inst.balance u ≤ ∑ v : Fin inst.n, (inst.cap u v : ℤ)
  then (inst.balance u).natAbs else 0

private def negBalPart (inst : CostFlowInstance) (u : Fin inst.n) : ℕ :=
  if inst.balance u < 0 ∧ -inst.balance u ≤ ∑ v : Fin inst.n, (inst.cap v u : ℤ)
  then (inst.balance u).natAbs else 0

private theorem balCheckBranch_tail_spec (inst : CostFlowInstance) {w : ℕ}
    (hw : Fits w inst.wordBound) {k : ℕ} (hlt : k < inst.n) {capCode : Code .standard 38}
    {s₁ : Data 38} {rAcc rOth : Fin 38} {capSum : ℕ} {accPart othPart : Fin inst.n → ℕ}
    (hloop : ∃ t₁, ExecWithin w capCode s₁ t₁ (8 * inst.n + 2) ∧ CtxInv inst t₁ ∧
      t₁.mem = s₁.mem ∧ t₁.regs rU = k ∧ t₁.regs rRel = s₁.regs rRel ∧
      t₁.regs rAcc = s₁.regs rAcc ∧ t₁.regs rOth = s₁.regs rOth ∧
      t₁.regs rEx = s₁.regs rEx ∧ t₁.regs rPos = capSum)
    (hs₁_rel : s₁.regs rRel = if ∀ z : Fin inst.n, z.val < k → balOkVertex inst z then 1 else 0)
    (hs₁_acc : s₁.regs rAcc =
      ∑ z ∈ Finset.univ.filter (fun z : Fin inst.n => z.val < k), accPart z)
    (hs₁_oth : s₁.regs rOth =
      ∑ z ∈ Finset.univ.filter (fun z : Fin inst.n => z.val < k), othPart z)
    (hs₁_exr : s₁.regs rEx = (inst.balance ⟨k, hlt⟩).natAbs)
    (hsum_le : s₁.regs rAcc + accPart ⟨k, hlt⟩ ≤ inst.n * inst.n * inst.maxCap)
    (hoth_zero : othPart ⟨k, hlt⟩ = 0)
    (hok_iff : balOkVertex inst ⟨k, hlt⟩ ↔ (inst.balance ⟨k, hlt⟩).natAbs ≤ capSum)
    (hacc_eq : accPart ⟨k, hlt⟩ =
      if (inst.balance ⟨k, hlt⟩).natAbs ≤ capSum then (inst.balance ⟨k, hlt⟩).natAbs else 0)
    (hne_acc : rAcc ≠ rOth := by decide) (hrAcc_hi : 23 ≤ rAcc.val := by decide)
    (hrAcc_u : rU ≠ rAcc := by decide) (hrAcc_rel : rRel ≠ rAcc := by decide)
    (hrOth_rel : rRel ≠ rOth := by decide) :
    ∃ s₂, ExecWithin (B := .standard) w
        (Code.seq capCode
          (Code.branch (.lt rPos rEx) (ram[ rRel ← cZero ]) (ram[ rAcc ← rAcc + rEx ])))
        s₁ s₂ (8 * inst.n + 5) ∧
      CtxInv inst s₂ ∧ s₂.mem = s₁.mem ∧ s₂.regs rU = k ∧
      s₂.regs rRel = (if ∀ z : Fin inst.n, z.val < k + 1 → balOkVertex inst z then 1 else 0) ∧
      s₂.regs rAcc =
        ∑ z ∈ Finset.univ.filter (fun z : Fin inst.n => z.val < k + 1), accPart z ∧
      s₂.regs rOth =
        ∑ z ∈ Finset.univ.filter (fun z : Fin inst.n => z.val < k + 1), othPart z := by
  obtain ⟨t₁, ht₁_ex, ht₁_c, ht₁_mem, ht₁_u, ht₁_rel', ht₁_acc, ht₁_oth, ht₁_exr', ht₁_pos⟩ := hloop
  have ht₁_rel := ht₁_rel'.trans hs₁_rel
  have ht₁_exr := ht₁_exr'.trans hs₁_exr
  let u : Fin inst.n := ⟨k, hlt⟩
  have hfilt_succ := fin_filter_lt_succ hlt
  have hu_not_filt : u ∉ Finset.univ.filter (fun z : Fin inst.n => z.val < k) := by simp [u]
  by_cases hlt_cap : capSum < (inst.balance u).natAbs
  · have hbr_t : ExecWithin (B := .standard) w
        (Code.branch (.lt rPos rEx) (ram[ rRel ← cZero ]) (ram[ rAcc ← rAcc + rEx ]))
        t₁ (t₁.set rRel 0) 2 :=
      ExecWithin.branch_pos (by simp only [Cond.holds_lt, ht₁_pos, ht₁_exr]; exact hlt_cap)
        (by ram_eval [ht₁_c.hcZero])
    have hnot_le : ¬ (inst.balance u).natAbs ≤ capSum := not_le.mpr hlt_cap
    refine ⟨t₁.set rRel 0, (ht₁_ex.seq hbr_t).mono (by omega),
      ht₁_c.set (by decide) _, ht₁_mem, by wram_simp [ht₁_u],
      by rw [Data.set_regs_self,
           ite_eq_right (fun hall => hnot_le (hok_iff.mp (hall u (by simp [u]))))],
      by rw [Data.set_regs_of_ne hrAcc_rel.symm, ht₁_acc, hs₁_acc, hfilt_succ,
           Finset.sum_insert hu_not_filt, hacc_eq, ite_eq_right hnot_le, zero_add],
      by rw [Data.set_regs_of_ne hrOth_rel.symm, ht₁_oth, hs₁_oth, hfilt_succ,
           Finset.sum_insert hu_not_filt, hoth_zero, zero_add]⟩
  · have hle_cap : (inst.balance u).natAbs ≤ capSum := not_lt.mp hlt_cap
    have hacc_u : accPart u = (inst.balance u).natAbs := by rw [hacc_eq, ite_eq_left hle_cap]
    have hf_add : Fits w (s₁.regs rAcc + (inst.balance u).natAbs) :=
      fits_val_of_ex_bound hw (by rw [← hacc_u]; nlinarith)
    have hadd_ex : ExecWithin (B := .standard) w (ram[ rAcc ← rAcc + rEx ]) t₁
        (t₁.set rAcc (s₁.regs rAcc + (inst.balance u).natAbs)) 1 := by
      have h := ExecWithin.bin (w := w) (x := t₁) (f := .add) (d := rAcc) (i := rAcc) (j := rEx)
        (by simpa [BinOp.eval, ht₁_acc, ht₁_exr] using hf_add)
      simpa [BinOp.eval, ht₁_acc, ht₁_exr] using h
    refine ⟨t₁.set rAcc (s₁.regs rAcc + (inst.balance u).natAbs),
      (ht₁_ex.seq (ExecWithin.branch_neg
        (by simp only [Cond.holds_lt, ht₁_pos, ht₁_exr]; exact hlt_cap) hadd_ex)).mono (by omega),
      ht₁_c.set (Or.inr hrAcc_hi) _, ht₁_mem, by rw [Data.set_regs_of_ne hrAcc_u, ht₁_u],
      by rw [Data.set_regs_of_ne hrAcc_rel, ht₁_rel]
         simp only [forall_fin_lt_succ_iff hlt (hok_iff.mpr hle_cap)],
      by rw [Data.set_regs_self, hs₁_acc, hfilt_succ, Finset.sum_insert hu_not_filt, hacc_u,
           Nat.add_comm],
      by rw [Data.set_regs_of_ne hne_acc.symm, ht₁_oth, hs₁_oth, hfilt_succ,
           Finset.sum_insert hu_not_filt, hoth_zero, zero_add]⟩

private theorem balCheckBranch_arm_spec (inst : CostFlowInstance) {w : ℕ}
    (hw : Fits w inst.wordBound) {k : ℕ} (hlt : k < inst.n) {s₁ : Data 38}
    (hs₁_ctx : CtxInv inst s₁) (hs₁_u : s₁.regs rU = k)
    (hs₁_rel : s₁.regs rRel = if ∀ z : Fin inst.n, z.val < k → balOkVertex inst z then 1 else 0)
    (hs₁_del : s₁.regs rDelta =
      ∑ z ∈ Finset.univ.filter (fun z : Fin inst.n => z.val < k), posBalPart inst z)
    (hs₁_rc : s₁.regs rRc =
      ∑ z ∈ Finset.univ.filter (fun z : Fin inst.n => z.val < k), negBalPart inst z)
    (hs₁_exr : s₁.regs rEx = (inst.balance ⟨k, hlt⟩).natAbs)
    (hs₁_cur : s₁.regs rCur = if inst.balance ⟨k, hlt⟩ < 0 then 1 else 0)
    (hs₁_pos : s₁.regs rPos = 0) (hs₁_v : s₁.regs rV = 0)
    (hsum_pos_le : s₁.regs rDelta + posBalPart inst ⟨k, hlt⟩ ≤ inst.n * inst.n * inst.maxCap)
    (hsum_neg_le : s₁.regs rRc + negBalPart inst ⟨k, hlt⟩ ≤ inst.n * inst.n * inst.maxCap) :
    ∃ s₂, ExecWithin w balCheckBranch s₁ s₂ (10 * inst.n + 10) ∧
      CtxInv inst s₂ ∧ s₂.mem = s₁.mem ∧ s₂.regs rU = k ∧
      s₂.regs rRel = (if ∀ z : Fin inst.n, z.val < k + 1 → balOkVertex inst z then 1 else 0) ∧
      s₂.regs rDelta =
        ∑ z ∈ Finset.univ.filter (fun z : Fin inst.n => z.val < k + 1), posBalPart inst z ∧
      s₂.regs rRc =
        ∑ z ∈ Finset.univ.filter (fun z : Fin inst.n => z.val < k + 1), negBalPart inst z := by
  by_cases hneg : inst.balance ⟨k, hlt⟩ < 0
  · have hcap : -inst.balance ⟨k, hlt⟩ ≤ ∑ w : Fin inst.n, (inst.cap w ⟨k, hlt⟩ : ℤ) ↔
        (inst.balance ⟨k, hlt⟩).natAbs ≤ ∑ w : Fin inst.n, inst.cap w ⟨k, hlt⟩ := by
      have := Int.ofNat_natAbs_of_nonpos hneg.le; rw [← Nat.cast_sum]; omega
    obtain ⟨s₂, h1, h2, h3, h4, h5, h6, h7⟩ := balCheckBranch_tail_spec inst hw hlt
      (by obtain ⟨t, a, b, c, d, e, f, g, h, i⟩ :=
            colCapLoop_spec inst hw ⟨k, hlt⟩ hs₁_ctx hs₁_u hs₁_pos hs₁_v
          exact ⟨t, a, b, c, d, e, g, f, h, i⟩)
      hs₁_rel hs₁_rc hs₁_del hs₁_exr hsum_neg_le
      (ite_eq_right fun h => by omega)
      ⟨fun h => hcap.mp (h.2 hneg), fun h => ⟨fun _ => by omega, fun _ => hcap.mpr h⟩⟩
      (by simp only [negBalPart, hneg, true_and, hcap])
    exact ⟨s₂, (ExecWithin.branch_neg
      (by simp [Cond.holds_eq, hs₁_cur, hneg, hs₁_ctx.hcZero]) h1).mono (by omega),
      h2, h3, h4, h5, h7, h6⟩
  · have hnonneg : 0 ≤ inst.balance ⟨k, hlt⟩ := not_lt.mp hneg
    have hcap : inst.balance ⟨k, hlt⟩ ≤ ∑ w : Fin inst.n, (inst.cap ⟨k, hlt⟩ w : ℤ) ↔
        (inst.balance ⟨k, hlt⟩).natAbs ≤ ∑ w : Fin inst.n, inst.cap ⟨k, hlt⟩ w := by
      have := Int.natAbs_of_nonneg hnonneg; rw [← Nat.cast_sum]; omega
    obtain ⟨s₂, h1, h2, h3, h4, h5, h6, h7⟩ := balCheckBranch_tail_spec inst hw hlt
      (rowCapLoop_spec inst hw ⟨k, hlt⟩ hs₁_ctx hs₁_u hs₁_pos hs₁_v)
      hs₁_rel hs₁_del hs₁_rc hs₁_exr hsum_pos_le
      (ite_eq_right fun h => by omega)
      ⟨fun h => hcap.mp (h.1 hnonneg), fun h => ⟨fun _ => hcap.mpr h, fun _ => by omega⟩⟩
      (by simp only [posBalPart, hnonneg, true_and, hcap])
    exact ⟨s₂, (ExecWithin.branch_pos
      (by simp [Cond.holds_eq, hs₁_cur, hneg, hs₁_ctx.hcZero]) h1).mono (by omega),
      h2, h3, h4, h5, h6, h7⟩

private theorem balCheckBody_spec (inst : CostFlowInstance) {w : ℕ}
    (hw : Fits w inst.wordBound) (hin : InputFits w inst.encode)
    {s : Data 38} (hsc : CtxInv inst s) {k : ℕ} (hk : s.regs rU = k) (hlt : k < inst.n)
    (hsrel : s.regs rRel = if ∀ u : Fin inst.n, u.val < k → balOkVertex inst u then 1 else 0)
    (hsdel : s.regs rDelta =
      ∑ u ∈ Finset.univ.filter (fun u : Fin inst.n => u.val < k), posBalPart inst u)
    (hsrc : s.regs rRc =
      ∑ u ∈ Finset.univ.filter (fun u : Fin inst.n => u.val < k), negBalPart inst u) :
    ∃ s', ExecWithin w balCheckBody s s' (10 * inst.n + 20) ∧
      CtxInv inst s' ∧ s'.mem = s.mem ∧ s'.regs rU = k + 1 ∧
      s'.regs rRel = (if ∀ u : Fin inst.n, u.val < k + 1 → balOkVertex inst u then 1 else 0) ∧
      s'.regs rDelta =
        ∑ u ∈ Finset.univ.filter (fun u : Fin inst.n => u.val < k + 1), posBalPart inst u ∧
      s'.regs rRc =
        ∑ u ∈ Finset.univ.filter (fun u : Fin inst.n => u.val < k + 1), negBalPart inst u := by
  let u : Fin inst.n := ⟨k, hlt⟩
  have hbal_le : ∀ (z : Fin inst.n) (g : Fin inst.n → ℕ) (hg : ∀ v, g v ≤ inst.maxCap)
      (habs : ((inst.balance z).natAbs : ℤ) ≤ ∑ v : Fin inst.n, (g v : ℤ)),
      (inst.balance z).natAbs ≤ inst.n * inst.maxCap := fun z g hg habs =>
    Nat.cast_le (α := ℤ).mp (habs.trans (sum_fin_natCast_le_mul g inst.maxCap hg))
  have hpos_le : ∀ z : Fin inst.n, posBalPart inst z ≤ inst.n * inst.maxCap := fun z => by
    unfold posBalPart; split_ifs with h
    · exact hbal_le z (fun v => inst.cap z v) (fun v => inst.cap_le_maxCap z v) (by
        have := Int.natAbs_of_nonneg h.1; omega)
    · exact Nat.zero_le _
  have hneg_le : ∀ z : Fin inst.n, negBalPart inst z ≤ inst.n * inst.maxCap := fun z => by
    unfold negBalPart; split_ifs with h
    · exact hbal_le z (fun v => inst.cap v z) (fun v => inst.cap_le_maxCap v z) (by
        have := Int.ofNat_natAbs_of_nonpos h.1.le; omega)
    · exact Nat.zero_le _
  have hbal_mem : s.mem (inBalAddr inst.n + k) = Signed.encode (inst.balance u) := hsc.mem_bal u
  obtain ⟨hf_ibk, hf_mag, hf_sgn⟩ := fits_balance_parts inst hw hin hlt
  have hf_k1 : Fits w (k + 1) := fits_addr hw (by nlinarith)
  have hpre : ∃ s₁, ExecWithin w balCheckPre s s₁ 6 ∧
      CtxInv inst s₁ ∧ s₁.mem = s.mem ∧ s₁.regs rU = k ∧
      s₁.regs rRel = s.regs rRel ∧ s₁.regs rDelta = s.regs rDelta ∧ s₁.regs rRc = s.regs rRc ∧
      s₁.regs rEx = (inst.balance u).natAbs ∧
      s₁.regs rCur = (if inst.balance u < 0 then 1 else 0) ∧
      s₁.regs rPos = 0 ∧ s₁.regs rV = 0 := by
    refine WP.exists_execWithin ?_
    wram_exec [balCheckPre, hk, hsc.hrInBal, hbal_mem, hsc.hcTwo, hsc.hcZero,
      Signed.encode_div_two, Signed.encode_mod_two, hf_ibk, hf_mag, hf_sgn]
    exact ⟨(((((hsc.set (by decide) _).set (by decide) _).set (by decide) _).set
        (by decide) _).set (by decide) _).set (by decide) _,
      rfl, by wram_simp [hk], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
  obtain ⟨s₁, hs₁_ex, hs₁_ctx, hs₁_mem, hs₁_u, hs₁_rel, hs₁_del, hs₁_rc, hs₁_exr, hs₁_cur,
    hs₁_pos, hs₁_v⟩ := hpre
  have hsum_pos_le : s₁.regs rDelta + posBalPart inst u ≤ inst.n * inst.n * inst.maxCap := by
    rw [hs₁_del, hsdel,
      show inst.n * inst.n * inst.maxCap = inst.n * (inst.n * inst.maxCap) by ring]
    exact fin_filter_insert_sum_le (posBalPart inst) (inst.n * inst.maxCap) hpos_le hlt
  have hsum_neg_le : s₁.regs rRc + negBalPart inst u ≤ inst.n * inst.n * inst.maxCap := by
    rw [hs₁_rc, hsrc, show inst.n * inst.n * inst.maxCap = inst.n * (inst.n * inst.maxCap) by ring]
    exact fin_filter_insert_sum_le (negBalPart inst) (inst.n * inst.maxCap) hneg_le hlt
  obtain ⟨s₂, hs₂_ex, hs₂_c, hs₂_mem, hs₂_u, hs₂_rel, hs₂_del, hs₂_rc⟩ :=
    balCheckBranch_arm_spec inst hw hlt hs₁_ctx hs₁_u (hs₁_rel.trans hsrel)
      (hs₁_del.trans hsdel) (hs₁_rc.trans hsrc) hs₁_exr hs₁_cur hs₁_pos hs₁_v
      hsum_pos_le hsum_neg_le
  have hs₂_mem : s₂.mem = s.mem := hs₂_mem.trans hs₁_mem
  have hinc := exec_inc_reg hs₂_c rU hs₂_u hf_k1
  exact ⟨s₂.set rU (k + 1), (hs₁_ex.seq (hs₂_ex.seq hinc)).mono (by omega),
    hs₂_c.set (by decide) _, hs₂_mem, by wram_simp, by wram_simp [hs₂_rel],
    by wram_simp [hs₂_del], by wram_simp [hs₂_rc]⟩

private theorem balCheckCode_spec (inst : CostFlowInstance) {w : ℕ}
    (hw : Fits w inst.wordBound) (hin : InputFits w inst.encode) {x : Data 38}
    (hx : CtxInv inst x) :
    ∃ y, ExecWithin w balCheckCode x y (10 * inst.n * inst.n + 24 * inst.n + 12) ∧
      CtxInv inst y ∧ y.mem = x.mem ∧
      y.regs rRel = (if balanceCheck inst = true then 1 else 0) := by
  let BInv (k : ℕ) (s : Data 38) : Prop :=
    CtxInv inst s ∧ s.mem = x.mem ∧
    s.regs rRel = (if ∀ u : Fin inst.n, u.val < k → balOkVertex inst u then 1 else 0) ∧
    s.regs rDelta = ∑ u ∈ Finset.univ.filter (fun u : Fin inst.n => u.val < k), posBalPart inst u ∧
    s.regs rRc = ∑ u ∈ Finset.univ.filter (fun u : Fin inst.n => u.val < k), negBalPart inst u
  have hinit : ∃ x₁, ExecWithin w balCheckInit x x₁ 4 ∧ BInv 0 x₁ ∧ x₁.regs rU = 0 := by
    refine WP.exists_execWithin ?_
    wram_exec [balCheckInit, hx.hcOne, hx.hcZero]
    refine ⟨⟨(((hx.set (by decide) _).set (by decide) _).set (by decide) _).set (by decide) _,
      rfl, by simp [Data.set_regs_of_ne, Data.set_regs_self],
      by simp [Data.set_regs_of_ne, Data.set_regs_self],
      by simp [Data.set_regs_of_ne, Data.set_regs_self]⟩, by wram_simp⟩
  obtain ⟨x₁, hx₁_ex, hx₁_B, hx₁_u⟩ := hinit
  obtain ⟨x₂, hx₂_ex, hx₂_B⟩ := exec_loop_count_zero w balCheckBody rU (10 * inst.n + 20) BInv
    (fun s _ hs => hs.1.hrNOrig)
    (fun k s hlt hk ⟨hsc, hsmem, hsrel, hsdel, hsrc⟩ => by
      obtain ⟨s', hs'_ex, hs'_c, hs'_mem, hs'_u, hs'_rel, hs'_del, hs'_rc⟩ :=
        balCheckBody_spec inst hw hin hsc hk hlt hsrel hsdel hsrc
      exact ⟨s', hs'_ex, ⟨hs'_c, hs'_mem.trans hsmem, hs'_rel, hs'_del, hs'_rc⟩, hs'_u⟩)
    hx₁_u hx₁_B
  obtain ⟨hx₂_c, hx₂_mem, hx₂_rel, hx₂_del, hx₂_rc⟩ := hx₂_B
  have hfilt_univ : Finset.univ.filter (fun u : Fin inst.n => u.val < inst.n) = Finset.univ :=
    Finset.filter_true_of_mem fun u _ => u.isLt
  rw [hfilt_univ] at hx₂_del hx₂_rc
  have hrel_iff : (∀ u : Fin inst.n, u.val < inst.n → balOkVertex inst u) ↔
      ∀ u : Fin inst.n, balOkVertex inst u := ⟨fun h u => h u u.isLt, fun h u _ => h u⟩
  have hsum_eq_iff : (∀ u : Fin inst.n, balOkVertex inst u) →
      ((∑ u : Fin inst.n, posBalPart inst u) = (∑ u : Fin inst.n, negBalPart inst u) ↔
        (∑ u : Fin inst.n, inst.balance u) = 0) := fun hall => by
    have hdiff : ((∑ u : Fin inst.n, posBalPart inst u : ℕ) : ℤ) -
        ((∑ u : Fin inst.n, negBalPart inst u : ℕ) : ℤ) = ∑ u : Fin inst.n, inst.balance u := by
      rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      obtain ⟨h1, h2⟩ := hall u
      unfold posBalPart negBalPart
      split_ifs <;> omega
    exact ⟨fun heq => by rw [heq, sub_self] at hdiff; exact hdiff.symm,
      fun h0 => Nat.cast_injective (R := ℤ) (by omega)⟩
  have hfin : ∃ y, ExecWithin w balCheckFin x₂ y 3 ∧
      CtxInv inst y ∧ y.mem = x.mem ∧
      y.regs rRel = if balanceCheck inst = true then 1 else 0 := by
    by_cases hdeq : x₂.regs rDelta = x₂.regs rRc
    · refine ⟨x₂.set rRel (x₂.regs rRel),
        (ExecWithin.branch_pos (by simp [Cond.holds_eq, hdeq])
          (ExecWithin.copy (d := rRel) (s := rRel))).mono (by omega),
        hx₂_c.set (by decide) _, hx₂_mem, ?_⟩
      rw [Data.set_regs_self, hx₂_rel]
      by_cases hall : ∀ u : Fin inst.n, balOkVertex inst u
      · have htot : (∑ u : Fin inst.n, inst.balance u) = 0 :=
          (hsum_eq_iff hall).mp (hx₂_del.symm.trans (hdeq.trans hx₂_rc))
        have hbc : balanceCheck inst = true := by
          unfold balanceCheck
          exact decide_eq_true ⟨htot, hall⟩
        rw [ite_eq_left (hrel_iff.mpr hall), ite_eq_left hbc]
      · have hbc : balanceCheck inst = false := by
          unfold balanceCheck
          exact decide_eq_false fun h => hall h.2
        rw [ite_eq_right (mt hrel_iff.mp hall), ite_eq_right (by simp [hbc])]
    · refine ⟨x₂.set rRel 0,
        (ExecWithin.branch_neg (by simp [Cond.holds_eq, hdeq])
          (by simpa only [hx₂_c.hcZero] using
            ExecWithin.copy (B := .standard) (w := w) (x := x₂) (d := rRel) (s := cZero))).mono
          (by omega),
        hx₂_c.set (by decide) _, hx₂_mem, ?_⟩
      rw [Data.set_regs_self]
      have hbc : balanceCheck inst = false := by
        unfold balanceCheck
        refine decide_eq_false fun ⟨h0, hall⟩ =>
          hdeq (hx₂_del.trans (((hsum_eq_iff hall).mpr h0).trans hx₂_rc.symm))
      simp [hbc]
  obtain ⟨y, hy_ex, hy_ctx, hy_mem, hy_rel⟩ := hfin
  refine ⟨y, (hx₁_ex.seq (hx₂_ex.seq hy_ex)).mono ?_, hy_ctx, hy_mem, hy_rel⟩
  have h1 : inst.n * (10 * inst.n + 20 + 2) = 10 * inst.n * inst.n + 22 * inst.n := by ring
  omega

/-! #### Piece 2: `WorkRep`, Phase-I/II preparation, saturation check, and output writer -/

/-- Workspace arrays `baseCap`, `baseScCost`, `baseFlow` represent `M : CostNetwork (Fin N) ℤ`
(with scaled costs `scaledNetwork M`) and pseudoflow `f`. -/
private structure WorkRep (n N : ℕ) (M : CostNetwork (Fin N) ℤ) (f : Pseudoflow M)
    (mem : ℕ → ℕ) : Prop where
  hcap : ∀ u v : Fin N, mem (capAddr n + (u.val * N + v.val)) = M.cap u v
  hcost : ∀ u v : Fin N,
    mem (scCostAddr n + (u.val * N + v.val)) = Signed.encode ((scaledNetwork M).cost u v)
  hflow : ∀ u v : Fin N, mem (flowAddr n + (u.val * N + v.val)) = f.toFun u v

private theorem WorkRep.of_agree_lt_ex {n N : ℕ} {M : CostNetwork (Fin N) ℤ} {f : Pseudoflow M}
    {m m' : ℕ → ℕ} (hrep : WorkRep n N M f m) (hN : N ≤ n + 1)
    (hlt : ∀ a < exAddr n, m' a = m a) : WorkRep n N M f m' := by
  have hsq : N * N ≤ (n + 1) * (n + 1) := Nat.mul_le_mul hN hN
  refine ⟨fun u v => ?_, fun u v => ?_, fun u v => ?_⟩
  · have := List.mul_add_lt_sq u.isLt v.isLt
    rw [hlt _ (by unfold exAddr flowAddr scCostAddr; omega)]; exact hrep.hcap u v
  · have := List.mul_add_lt_sq u.isLt v.isLt
    rw [hlt _ (by unfold exAddr flowAddr; omega)]; exact hrep.hcost u v
  · have := List.mul_add_lt_sq u.isLt v.isLt
    rw [hlt _ (by unfold exAddr; omega)]; exact hrep.hflow u v

private theorem phase1ZeroLoop_spec (inst : CostFlowInstance) {w : ℕ} (hw : Fits w inst.wordBound)
    {x : Data 38} (hx : CtxInv inst x)
    (hrN : x.regs rN = inst.n + 1) (hrTwoN : x.regs rTwoN = 2 * (inst.n + 1))
    (hrRc : x.regs rRc = (inst.n + 1) * (inst.n + 1)) (hrIdx : x.regs rIdx = 0) :
    ∃ y, ExecWithin w (Code.loop (.lt rIdx rRc) phase1ZeroBody) x y
        (9 * (inst.n + 1) * (inst.n + 1) + 2) ∧
      CtxInv inst y ∧ y.regs rN = inst.n + 1 ∧ y.regs rTwoN = 2 * (inst.n + 1) ∧
      (∀ i < (inst.n + 1) * (inst.n + 1),
        y.mem (capAddr inst.n + i) = 0 ∧ y.mem (scCostAddr inst.n + i) = 0 ∧
        y.mem (flowAddr inst.n + i) = 0) := by
  set M := (inst.n + 1) * (inst.n + 1)
  let P (k : ℕ) (s : Data 38) : Prop :=
    CtxInv inst s ∧ s.regs rN = inst.n + 1 ∧ s.regs rTwoN = 2 * (inst.n + 1) ∧ s.regs rRc = M ∧
    ∀ i < k, s.mem (capAddr inst.n + i) = 0 ∧ s.mem (scCostAddr inst.n + i) = 0 ∧
      s.mem (flowAddr inst.n + i) = 0
  obtain ⟨y, hy_ex, hyc, hyn, hy2n, _, hym⟩ := exec_loop_count_zero w phase1ZeroBody rIdx 7 P
    (fun s _ hs => hs.2.2.2.1)
    (fun k s hlt hk ⟨hsc, hsn, hs2n, hsrc, hsm⟩ => by
      have hkm : k < (inst.n + 1) * (inst.n + 1) := hlt
      refine WP.exists_execWithin ?_
      wram_exec [phase1ZeroBody, hk, hsc.hbaseCap, hsc.hbaseScCost, hsc.hbaseFlow, hsc.hcZero,
        hsc.hcOne, fits_capAddr_add hw hkm.le, fits_scCostAddr_add hw hkm.le,
        fits_flowAddr_add hw hkm.le, fits_addr hw (by nlinarith : k + 1 ≤ _)]
      refine ⟨⟨((((((hsc.set (by decide) _).write_ge (by omega) _).set (by decide) _).write_ge
          ((capAddr_le_scCost inst.n).trans (Nat.le_add_right _ _)) _).set (by decide) _).write_ge
          ((capAddr_le_flow inst.n).trans (Nat.le_add_right _ _)) _).set (by decide) _,
        by wram_simp [hsn], by wram_simp [hs2n], by wram_simp [hsrc], fun i hi => by
          simpa only [Data.set_mem, Data.write_mem] using
            triple_write_step hlt (fun _ _ ha _ => cap_ne_scCost ha)
              (fun _ _ ha _ => cap_ne_flow ha) (fun _ _ ha _ => scCost_ne_flow ha)
              hsm rfl rfl rfl i hi⟩, by wram_simp⟩)
    hrIdx ⟨hx, hrN, hrTwoN, hrRc, fun _ h => by omega⟩
  exact ⟨y, hy_ex.mono (by dsimp only [M]; ring_nf; omega), hyc, hyn, hy2n, hym⟩

private theorem phase1CopyLoop_spec (inst : CostFlowInstance) {w : ℕ} (hw : Fits w inst.wordBound)
    {x : Data 38} (hx : CtxInv inst x) (hrN : x.regs rN = inst.n + 1)
    (hrTwoN : x.regs rTwoN = 2 * (inst.n + 1)) (hrU : x.regs rU = 0)
    (hcap0 : ∀ u v : Fin (inst.n + 1),
      x.mem (capAddr inst.n + (u.val * (inst.n + 1) + v.val)) = 0) :
    ∃ y, ExecWithin w (Code.loop (.lt rU rNOrig) phase1CopyOuterBody) x y
        (11 * inst.n * inst.n + 6 * inst.n + 2) ∧
      CtxInv inst y ∧ y.regs rN = inst.n + 1 ∧ y.regs rTwoN = 2 * (inst.n + 1) ∧
      (∀ a, scCostAddr inst.n ≤ a → y.mem a = x.mem a) ∧
      ∀ u v : Fin (inst.n + 1),
        y.mem (capAddr inst.n + (u.val * (inst.n + 1) + v.val)) =
          if hu : u.val < inst.n then
            if hv : v.val < inst.n then inst.cap ⟨u.val, hu⟩ ⟨v.val, hv⟩ else 0
          else 0 := by
  let OuterP (ku : ℕ) (s : Data 38) : Prop :=
    CtxInv inst s ∧ s.regs rN = inst.n + 1 ∧ s.regs rTwoN = 2 * (inst.n + 1) ∧
    (∀ a, scCostAddr inst.n ≤ a → s.mem a = x.mem a) ∧
    ∀ u v : Fin (inst.n + 1),
      s.mem (capAddr inst.n + (u.val * (inst.n + 1) + v.val)) =
        if hu : u.val < ku ∧ u.val < inst.n then
          if hv : v.val < inst.n then inst.cap ⟨u.val, hu.2⟩ ⟨v.val, hv⟩ else 0
        else 0
  obtain ⟨y, hy_ex, hyc, hyn, hy2n, hyge, hycap⟩ :=
    exec_loop_count_zero w phase1CopyOuterBody rU (11 * inst.n + 4) OuterP
    (fun s _ hs => hs.1.hrNOrig)
    (fun ku s hult hku ⟨hsc, hsn, hs2n, hsge, hscap⟩ => by
      let InnerP (kv : ℕ) (t : Data 38) : Prop :=
        CtxInv inst t ∧ t.regs rN = inst.n + 1 ∧ t.regs rTwoN = 2 * (inst.n + 1) ∧ t.regs rU = ku ∧
        (∀ a, scCostAddr inst.n ≤ a → t.mem a = x.mem a) ∧
        ∀ u v : Fin (inst.n + 1),
          t.mem (capAddr inst.n + (u.val * (inst.n + 1) + v.val)) =
            if hu : (u.val < ku ∨ (u.val = ku ∧ v.val < kv)) ∧ u.val < inst.n then
              if hv : v.val < inst.n then inst.cap ⟨u.val, hu.2⟩ ⟨v.val, hv⟩ else 0
            else 0
      have hv0 := exec_zero_reg w hsc rV
      obtain ⟨t₁, ht₁_ex, ht₁_c, ht₁_n, ht₁_2n, ht₁_u, ht₁_ge, ht₁_cap⟩ :=
        exec_loop_count_zero w phase1CopyRowBody rV 9 InnerP
        (fun t _ ht => ht.1.hrNOrig)
        (fun kv t hvlt hkv ⟨htc, htn, ht2n, htu, htge, htcap⟩ => by
          have hf1 : Fits w (ku * inst.n) := fits_addr hw (by nlinarith)
          have hf2 : Fits w (ku * inst.n + kv) := fits_addr hw (by nlinarith)
          have hf3 : Fits w (2 + (ku * inst.n + kv)) := fits_addr hw (by nlinarith)
          have hf4 : Fits w (ku * (inst.n + 1)) := fits_addr hw (by nlinarith)
          have hf5 : Fits w (ku * (inst.n + 1) + kv) := fits_addr hw (by nlinarith)
          have hf6 : Fits w (capAddr inst.n + (ku * (inst.n + 1) + kv)) :=
            fits_addr hw (by unfold capAddr; nlinarith)
          have hf_kv1 : Fits w (kv + 1) := fits_addr hw (by nlinarith)
          refine WP.exists_execWithin ?_
          wram_exec [phase1CopyRowBody, htu, htc.hrNOrig, hkv, htc.hcTwo,
            htc.mem_cap ⟨ku, hult⟩ ⟨kv, hvlt⟩, htn, htc.hbaseCap, htc.hcOne,
            hf1, hf2, hf3, hf4, hf5, hf6, hf_kv1]
          have hlt_sq : ku * (inst.n + 1) + kv < (inst.n + 1) * (inst.n + 1) :=
            List.mul_add_lt_sq (by omega : ku < inst.n + 1) (by omega : kv < inst.n + 1)
          refine ⟨⟨((((((((htc.set (by decide) _).set (by decide) _).set (by decide) _).set
              (by decide) _).set (by decide) _).set (by decide) _).set (by decide) _).write_ge
              (by omega) _).set (by decide) _,
            by wram_simp [htn], by wram_simp [ht2n], by wram_simp [htu],
            fun a ha => by
              rw [Data.set_mem, Data.write_mem_of_ne (by unfold scCostAddr at ha; omega)]
              exact htge a ha,
            fun u v => by
              by_cases heq : u.val = ku ∧ v.val = kv
              · rcases heq with ⟨hu_eq, hv_eq⟩
                rw [Data.set_mem, hu_eq, hv_eq, Data.write_mem_self]
                simp [hult, hvlt]
              · have hne : u.val * (inst.n + 1) + v.val ≠ ku * (inst.n + 1) + kv := fun h =>
                  heq (by
                    have h1 : u = ⟨ku, by omega⟩ ∧ v = ⟨kv, by omega⟩ := List.fin_mul_add_inj.mp h
                    exact ⟨congrArg Fin.val h1.1, congrArg Fin.val h1.2⟩)
                rw [Data.set_mem, Data.write_mem_of_ne (by omega)]
                have hm := htcap u v
                simp only [Data.set_mem, hm]
                by_cases hu : u.val < inst.n <;> by_cases hv : v.val < inst.n <;>
                  split_ifs <;> first | rfl | omega⟩, by wram_simp⟩)
        (x := s.set rV 0) (by simp)
        ⟨hsc.set (by decide) _, by wram_simp [hsn], by wram_simp [hs2n], by wram_simp [hku], hsge,
          fun u v => by
            have hm := hscap u v
            simp only [Data.set_mem, hm]
            split_ifs <;> first | rfl | omega⟩
      have hinc := exec_inc_reg ht₁_c rU ht₁_u (fits_addr hw (by nlinarith))
      refine ⟨t₁.set rU (ku + 1), (hv0.seq (ht₁_ex.seq hinc)).mono (by ring_nf; omega),
        ⟨ht₁_c.set (by decide) _, by wram_simp [ht₁_n], by wram_simp [ht₁_2n], ht₁_ge,
          fun u v => by
            have hm := ht₁_cap u v
            simp only [Data.set_mem, hm]
            by_cases hu : u.val < inst.n <;> by_cases hv : v.val < inst.n <;>
              split_ifs <;> first | rfl | omega⟩, by wram_simp⟩)
    hrU ⟨hx, hrN, hrTwoN, fun _ _ => rfl, fun u v => by simp [hcap0 u v]⟩
  exact ⟨y, hy_ex.mono (by ring_nf; omega), hyc, hyn, hy2n, hyge,
    fun u v => by simpa only [and_self] using hycap u v⟩

private def phase1CapFn (inst : CostFlowInstance) (m : ℕ) (u w' : Fin (inst.n + 1)) : ℕ :=
  if hu : u.val < inst.n then
    if hw' : w'.val < inst.n then inst.cap ⟨u.val, hu⟩ ⟨w'.val, hw'⟩
    else if u.val < m ∧ inst.balance ⟨u.val, hu⟩ < 0 then
      (-inst.balance ⟨u.val, hu⟩).toNat else 0
  else if hw' : w'.val < inst.n then
    if w'.val < m ∧ 0 < inst.balance ⟨w'.val, hw'⟩ then (inst.balance ⟨w'.val, hw'⟩).toNat
    else 0
  else 0

private def phase1CostFn (inst : CostFlowInstance) (m : ℕ) (u w' : Fin (inst.n + 1)) : ℕ :=
  if hu : u.val < inst.n then
    if w'.val < inst.n then 0
    else if u.val < m ∧ inst.balance ⟨u.val, hu⟩ < 0 then 2 * (inst.n + 2) + 1 else 0
  else if hw' : w'.val < inst.n then
    if w'.val < m ∧ 0 < inst.balance ⟨w'.val, hw'⟩ then 2 * (inst.n + 2) + 1 else 0
  else 0

private theorem phase1Art_cell_eq (inst : CostFlowInstance) {k : ℕ} (hlt : k < inst.n)
    (u w' : Fin (inst.n + 1))
    (hnp : ¬ (u.val = inst.n ∧ w'.val = k ∧ 0 < inst.balance ⟨k, hlt⟩))
    (hnn : ¬ (u.val = k ∧ w'.val = inst.n ∧ inst.balance ⟨k, hlt⟩ < 0)) :
    phase1CapFn inst k u w' = phase1CapFn inst (k + 1) u w' ∧
    phase1CostFn inst k u w' = phase1CostFn inst (k + 1) u w' := by
  dsimp only [phase1CapFn, phase1CostFn]
  by_cases hu : u.val < inst.n <;> by_cases hw' : w'.val < inst.n
  · simp [hu, hw']
  · simp only [hu, hw', ↓reduceDIte, ↓reduceIte]
    have hne : ¬ (u.val = k ∧ inst.balance ⟨u.val, hu⟩ < 0) := fun ⟨h1, h2⟩ =>
      hnn ⟨h1, by omega, by rwa [show (⟨k, hlt⟩ : Fin inst.n) = ⟨u.val, hu⟩ from Fin.ext h1.symm]⟩
    exact ⟨by split_ifs <;> first | rfl | omega, by split_ifs <;> first | rfl | omega⟩
  · simp only [hu, hw', ↓reduceDIte]
    have hne : ¬ (w'.val = k ∧ 0 < inst.balance ⟨w'.val, hw'⟩) := fun ⟨h1, h2⟩ =>
      hnp ⟨by omega, h1, by
        rwa [show (⟨k, hlt⟩ : Fin inst.n) = ⟨w'.val, hw'⟩ from Fin.ext h1.symm]⟩
    exact ⟨by split_ifs <;> first | rfl | omega, by split_ifs <;> first | rfl | omega⟩
  · simp [hu, hw']

private theorem phase1Art_write_mem (inst : CostFlowInstance) {k r_w c_w : ℕ}
    (hr_w : r_w < inst.n + 1) (hc_w : c_w < inst.n + 1) (vcap vcost : ℕ) {mem : ℕ → ℕ}
    (hfl : ∀ u w' : Fin (inst.n + 1), mem (flowAddr inst.n + (u.val * (inst.n + 1) + w'.val)) = 0)
    (hcap : ∀ u w' : Fin (inst.n + 1),
      mem (capAddr inst.n + (u.val * (inst.n + 1) + w'.val)) = phase1CapFn inst k u w')
    (hcost : ∀ u w' : Fin (inst.n + 1),
      mem (scCostAddr inst.n + (u.val * (inst.n + 1) + w'.val)) = phase1CostFn inst k u w')
    (hcell : ∀ u w' : Fin (inst.n + 1),
      (u.val = r_w ∧ w'.val = c_w →
        vcap = phase1CapFn inst (k + 1) u w' ∧ vcost = phase1CostFn inst (k + 1) u w') ∧
      (¬ (u.val = r_w ∧ w'.val = c_w) →
        phase1CapFn inst k u w' = phase1CapFn inst (k + 1) u w' ∧
        phase1CostFn inst k u w' = phase1CostFn inst (k + 1) u w')) :
    let off := r_w * (inst.n + 1) + c_w
    let m' := Function.update (Function.update mem (capAddr inst.n + off) vcap)
      (scCostAddr inst.n + off) vcost
    (∀ u w' : Fin (inst.n + 1), m' (flowAddr inst.n + (u.val * (inst.n + 1) + w'.val)) = 0) ∧
    (∀ u w' : Fin (inst.n + 1),
      m' (capAddr inst.n + (u.val * (inst.n + 1) + w'.val)) = phase1CapFn inst (k + 1) u w') ∧
    (∀ u w' : Fin (inst.n + 1),
      m' (scCostAddr inst.n + (u.val * (inst.n + 1) + w'.val)) =
        phase1CostFn inst (k + 1) u w') := by
  intro off m'
  have hlt_off := List.mul_add_lt_sq hr_w hc_w
  have hne_off : ∀ (u w' : Fin (inst.n + 1)), ¬ (u.val = r_w ∧ w'.val = c_w) →
      u.val * (inst.n + 1) + w'.val ≠ off := fun u w' heq h => heq (by
    have h1 : u = ⟨r_w, hr_w⟩ ∧ w' = ⟨c_w, hc_w⟩ := List.fin_mul_add_inj.mp h
    exact ⟨congrArg Fin.val h1.1, congrArg Fin.val h1.2⟩)
  refine ⟨fun u w' => by
      dsimp only [m']
      rw [Function.update_of_ne (Ne.symm (scCost_ne_flow hlt_off)),
        Function.update_of_ne (Ne.symm (cap_ne_flow hlt_off))]
      exact hfl u w',
    fun u w' => by
      have hlt_uw := List.mul_add_lt_sq u.isLt w'.isLt
      dsimp only [m']
      rw [Function.update_of_ne (cap_ne_scCost hlt_uw)]
      by_cases heq : u.val = r_w ∧ w'.val = c_w
      · rw [show u.val * (inst.n + 1) + w'.val = off by dsimp only [off]; rw [heq.1, heq.2],
          Function.update_self]
        exact ((hcell u w').1 heq).1
      · rw [Function.update_of_ne (by have := hne_off u w' heq; omega), hcap u w']
        exact ((hcell u w').2 heq).1,
    fun u w' => by
      dsimp only [m']
      by_cases heq : u.val = r_w ∧ w'.val = c_w
      · rw [show u.val * (inst.n + 1) + w'.val = off by dsimp only [off]; rw [heq.1, heq.2],
          Function.update_self]
        exact ((hcell u w').1 heq).2
      · rw [Function.update_of_ne (by have := hne_off u w' heq; omega),
          Function.update_of_ne (Ne.symm (cap_ne_scCost hlt_off)), hcost u w']
        exact ((hcell u w').2 heq).2⟩

private theorem phase1Art_write_post (inst : CostFlowInstance) {k r_w c_w : ℕ}
    (hr_w : r_w < inst.n + 1) (hc_w : c_w < inst.n + 1) (balEnc sgnBit vcap vcost : ℕ)
    {s : Data 38} (hsc : CtxInv inst s) (hsn : s.regs rN = inst.n + 1)
    (hs2n : s.regs rTwoN = 2 * (inst.n + 1)) (hsdel : s.regs rDelta = 2 * (inst.n + 2) + 1)
    (hsfl : ∀ u w' : Fin (inst.n + 1),
      s.mem (flowAddr inst.n + (u.val * (inst.n + 1) + w'.val)) = 0)
    (hscap : ∀ u w' : Fin (inst.n + 1),
      s.mem (capAddr inst.n + (u.val * (inst.n + 1) + w'.val)) = phase1CapFn inst k u w')
    (hscost : ∀ u w' : Fin (inst.n + 1),
      s.mem (scCostAddr inst.n + (u.val * (inst.n + 1) + w'.val)) = phase1CostFn inst k u w')
    (hcell : ∀ u w' : Fin (inst.n + 1),
      (u.val = r_w ∧ w'.val = c_w →
        vcap = phase1CapFn inst (k + 1) u w' ∧ vcost = phase1CostFn inst (k + 1) u w') ∧
      (¬ (u.val = r_w ∧ w'.val = c_w) →
        phase1CapFn inst k u w' = phase1CapFn inst (k + 1) u w' ∧
        phase1CostFn inst k u w' = phase1CostFn inst (k + 1) u w')) :
    let off := r_w * (inst.n + 1) + c_w
    let s' := (((((((((((s.set rAddr (inBalAddr inst.n + k)).set rAddr2 balEnc).set rEx vcap).set
      rCur sgnBit).set rIdx (r_w * (inst.n + 1))).set rIdx off).set rAddr
      (capAddr inst.n + off)).write (capAddr inst.n + off) vcap).set rAddr
      (scCostAddr inst.n + off)).write (scCostAddr inst.n + off) vcost).set rV (k + 1))
    (CtxInv inst s' ∧ s'.regs rN = inst.n + 1 ∧ s'.regs rTwoN = 2 * (inst.n + 1) ∧
      s'.regs rDelta = 2 * (inst.n + 2) + 1 ∧
      (∀ u w' : Fin (inst.n + 1), s'.mem (flowAddr inst.n + (u.val * (inst.n + 1) + w'.val)) = 0) ∧
      (∀ u w' : Fin (inst.n + 1),
        s'.mem (capAddr inst.n + (u.val * (inst.n + 1) + w'.val)) = phase1CapFn inst (k + 1) u w') ∧
      (∀ u w' : Fin (inst.n + 1),
        s'.mem (scCostAddr inst.n + (u.val * (inst.n + 1) + w'.val)) =
          phase1CostFn inst (k + 1) u w')) ∧
    s'.regs rV = k + 1 := by
  obtain ⟨hfl', hcap', hcost'⟩ :=
    phase1Art_write_mem inst hr_w hc_w vcap vcost hsfl hscap hscost hcell
  exact ⟨⟨(((((((((((hsc.set (by decide) _).set (by decide) _).set (by decide) _).set
      (by decide) _).set (by decide) _).set (by decide) _).set (by decide) _).write_ge
      (by omega) _).set (by decide) _).write_ge
      ((capAddr_le_scCost inst.n).trans (Nat.le_add_right _ _)) _).set (by decide) _),
    by wram_simp [hsn], by wram_simp [hs2n], by wram_simp [hsdel],
    by simpa only [Data.set_mem, Data.write_mem] using hfl',
    by simpa only [Data.set_mem, Data.write_mem] using hcap',
    by simpa only [Data.set_mem, Data.write_mem] using hcost'⟩, by wram_simp⟩

private theorem phase1ArtLoop_spec (inst : CostFlowInstance) {w : ℕ}
    (hw : Fits w inst.wordBound) (hin : InputFits w inst.encode) (_hbc : balanceCheck inst = true)
    {x : Data 38} (hx : CtxInv inst x) (hrN : x.regs rN = inst.n + 1)
    (hrTwoN : x.regs rTwoN = 2 * (inst.n + 1))
    (hrDel : x.regs rDelta = 2 * (inst.n + 2) + 1) (hrV : x.regs rV = 0)
    (hcap0 : ∀ u v : Fin (inst.n + 1),
      x.mem (capAddr inst.n + (u.val * (inst.n + 1) + v.val)) =
        if hu : u.val < inst.n then
          if hv : v.val < inst.n then inst.cap ⟨u.val, hu⟩ ⟨v.val, hv⟩ else 0
        else 0)
    (hcost0 : ∀ u v : Fin (inst.n + 1),
      x.mem (scCostAddr inst.n + (u.val * (inst.n + 1) + v.val)) = 0)
    (hflow0 : ∀ u v : Fin (inst.n + 1),
      x.mem (flowAddr inst.n + (u.val * (inst.n + 1) + v.val)) = 0) :
    ∃ y, ExecWithin w (Code.loop (.lt rV rNOrig) phase1ArtBody) x y (20 * inst.n + 2) ∧
      CtxInv inst y ∧ y.regs rN = inst.n + 1 ∧ y.regs rTwoN = 2 * (inst.n + 1) ∧
      WorkRep inst.n (inst.n + 1) (phase1Network inst)
        ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _⟩ y.mem := by
  let P (k : ℕ) (s : Data 38) : Prop :=
    CtxInv inst s ∧ s.regs rN = inst.n + 1 ∧ s.regs rTwoN = 2 * (inst.n + 1) ∧
    s.regs rDelta = 2 * (inst.n + 2) + 1 ∧
    (∀ u v : Fin (inst.n + 1), s.mem (flowAddr inst.n + (u.val * (inst.n + 1) + v.val)) = 0) ∧
    (∀ u v : Fin (inst.n + 1),
      s.mem (capAddr inst.n + (u.val * (inst.n + 1) + v.val)) = phase1CapFn inst k u v) ∧
    (∀ u v : Fin (inst.n + 1),
      s.mem (scCostAddr inst.n + (u.val * (inst.n + 1) + v.val)) = phase1CostFn inst k u v)
  obtain ⟨y, hy_ex, hyc, hyn, hy2n, _, hyfl, hycap, hycost⟩ :=
    exec_loop_count_zero w phase1ArtBody rV 18 P
    (fun s _ hs => hs.1.hrNOrig)
    (fun k s hlt hk ⟨hsc, hsn, hs2n, hsdel, hsfl, hscap, hscost⟩ => by
      let v : Fin inst.n := ⟨k, hlt⟩
      have hbal_mem : s.mem (inBalAddr inst.n + k) = Signed.encode (inst.balance v) := hsc.mem_bal v
      obtain ⟨hf_ibk, hf_mag, hf_sgn⟩ := fits_balance_parts inst hw hin hlt
      have hf_k1 : Fits w (k + 1) := fits_addr hw (by nlinarith)
      refine WP.exists_execWithin ?_
      unfold phase1ArtBody
      by_cases hpos : 0 < inst.balance v
      · have hmag_pos : 0 < (inst.balance v).natAbs := by omega
        have hnot_neg : ¬ inst.balance v < 0 := by omega
        have hmag_toNat : (inst.balance v).natAbs = (inst.balance v).toNat := by omega
        wram_exec [hk, hsc.hrInBal, hbal_mem, hsc.hcTwo, hsc.hcZero, hsc.hrNOrig, hsn,
          hsc.hbaseCap, hsc.hbaseScCost, hsdel, hsc.hcOne,
          Signed.encode_div_two, Signed.encode_mod_two, hnot_neg, hmag_pos,
          hf_ibk, hf_mag, hf_sgn, fits_addr hw (by nlinarith : inst.n * (inst.n + 1) ≤ _),
          fits_addr hw (by nlinarith : inst.n * (inst.n + 1) + k ≤ _),
          fits_capAddr_add hw (by nlinarith : inst.n * (inst.n + 1) + k ≤ _),
          fits_scCostAddr_add hw (by nlinarith : inst.n * (inst.n + 1) + k ≤ _), hf_k1]
        exact phase1Art_write_post inst (by omega) (by omega) _ _ _ _ hsc hsn hs2n hsdel
          hsfl hscap hscost fun u w' =>
          ⟨fun ⟨hu, hw'⟩ => ⟨by rw [hmag_toNat]; simp [phase1CapFn, hu, hw', hlt, hpos, v],
              by simp [phase1CostFn, hu, hw', hlt, hpos, v]⟩,
           fun hne => phase1Art_cell_eq inst hlt u w' (fun ⟨h1, h2, _⟩ => hne ⟨h1, h2⟩)
             (fun ⟨_, _, h3⟩ => hnot_neg h3)⟩
      · by_cases hneg : inst.balance v < 0
        · have hmag_pos : 0 < (inst.balance v).natAbs := by omega
          have hmag_toNat : (inst.balance v).natAbs = (-inst.balance v).toNat := by omega
          wram_exec [hk, hsc.hrInBal, hbal_mem, hsc.hcTwo, hsc.hcZero, hsc.hrNOrig, hsn,
            hsc.hbaseCap, hsc.hbaseScCost, hsdel, hsc.hcOne,
            Signed.encode_div_two, Signed.encode_mod_two, hneg, hmag_pos,
            hf_ibk, hf_mag, hf_sgn, fits_addr hw (by nlinarith : k * (inst.n + 1) ≤ _),
            fits_addr hw (by nlinarith : k * (inst.n + 1) + inst.n ≤ _),
            fits_capAddr_add hw (by nlinarith : k * (inst.n + 1) + inst.n ≤ _),
            fits_scCostAddr_add hw (by nlinarith : k * (inst.n + 1) + inst.n ≤ _), hf_k1]
          exact phase1Art_write_post inst (by omega) (by omega) _ _ _ _ hsc hsn hs2n hsdel
            hsfl hscap hscost fun u w' =>
            ⟨fun ⟨hu, hw'⟩ => ⟨by rw [hmag_toNat]; simp [phase1CapFn, hu, hw', hlt, hneg, v],
                by simp [phase1CostFn, hu, hw', hlt, hneg, v]⟩,
             fun hne => phase1Art_cell_eq inst hlt u w' (fun ⟨_, _, h3⟩ => hpos h3)
               (fun ⟨h1, h2, _⟩ => hne ⟨h1, h2⟩)⟩
        · have hmag0 : (inst.balance v).natAbs = 0 := by rw [show inst.balance v = 0 by omega]; rfl
          wram_exec [hk, hsc.hrInBal, hbal_mem, hsc.hcTwo, hsc.hcZero, hsc.hcOne,
            Signed.encode_div_two, Signed.encode_mod_two, hneg, hmag0, hf_ibk, hf_mag, hf_sgn,
            hf_k1]
          refine ⟨⟨((((((hsc.set (by decide) _).set (by decide) _).set (by decide) _).set
              (by decide) _).set (by decide) _).set (by decide) _),
            by wram_simp [hsn], by wram_simp [hs2n], by wram_simp [hsdel], hsfl,
            fun u w' => by
              simp only [Data.set_mem, hscap u w']
              exact (phase1Art_cell_eq inst hlt u w' (fun ⟨_, _, h⟩ => hpos h)
                (fun ⟨_, _, h⟩ => hneg h)).1,
            fun u w' => by
              simp only [Data.set_mem, hscost u w']
              exact (phase1Art_cell_eq inst hlt u w' (fun ⟨_, _, h⟩ => hpos h)
                (fun ⟨_, _, h⟩ => hneg h)).2⟩, by wram_simp⟩)
    hrV ⟨hx, hrN, hrTwoN, hrDel, hflow0,
      fun u v => by simpa [phase1CapFn] using hcap0 u v,
      fun u v => by simpa [phase1CostFn] using hcost0 u v⟩
  refine ⟨y, hy_ex.mono (by omega), hyc, hyn, hy2n, ⟨fun u v => ?_, fun u v => ?_, hyfl⟩⟩
  · by_cases hu : u.val < inst.n <;> by_cases hv : v.val < inst.n <;>
      simpa only [phase1CapFn, phase1Network, hu, hv, ↓reduceDIte, true_and] using hycap u v
  · have henc : Signed.encode (((inst.n + 1 + 1 : ℕ) : ℤ) * (-1)) = 2 * (inst.n + 2) + 1 := by
      rw [show ((inst.n + 1 + 1 : ℕ) : ℤ) * (-1) = -((inst.n + 2 : ℕ) : ℤ) by push_cast; ring]
      simp only [Signed.encode, show -((inst.n + 2 : ℕ) : ℤ) < 0 by omega, ↓reduceIte,
        Int.natAbs_neg, Int.natAbs_natCast]
    have h := hycost u v
    by_cases hu : u.val < inst.n <;> by_cases hv : v.val < inst.n <;>
      simp only [phase1CostFn, scaledNetwork, phase1Network, hu, hv, Fintype.card_fin,
        ↓reduceDIte, ↓reduceIte, true_and] at h ⊢
    · simpa [Signed.encode] using h
    · by_cases hneg : inst.balance ⟨u.val, hu⟩ < 0
      · rw [h]
        simpa only [hneg, ↓reduceIte] using henc.symm
      · simpa [hneg, Signed.encode] using h
    · by_cases hpos : 0 < inst.balance ⟨v.val, hv⟩
      · rw [h]
        simpa only [hpos, ↓reduceIte] using henc.symm
      · simpa [hpos, Signed.encode] using h
    · simpa [Signed.encode] using h

private theorem phase1PrepCode_spec (inst : CostFlowInstance) {w : ℕ}
    (hw : Fits w inst.wordBound) (hin : InputFits w inst.encode) (hbc : balanceCheck inst = true)
    {x : Data 38} (hx : CtxInv inst x) :
    ∃ y, ExecWithin w phase1PrepCode x y
        (25 * (inst.n + 1) * (inst.n + 1) + 30 * (inst.n + 1) + 20) ∧
      CtxInv inst y ∧ y.regs rN = inst.n + 1 ∧ y.regs rTwoN = 2 * (inst.n + 1) ∧
      WorkRep inst.n (inst.n + 1) (phase1Network inst)
        ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _⟩ y.mem := by
  have hf_n1 : Fits w (inst.n + 1) := fits_addr hw (by nlinarith)
  have hf_2n1 : Fits w (2 * (inst.n + 1)) := fits_addr hw (by nlinarith)
  have hf_sq : Fits w ((inst.n + 1) * (inst.n + 1)) := fits_addr hw (by nlinarith)
  have h1 : ∃ x₁, ExecWithin w phase1PrepInit x x₁ 4 ∧ CtxInv inst x₁ ∧
      x₁.regs rN = inst.n + 1 ∧ x₁.regs rTwoN = 2 * (inst.n + 1) ∧
      x₁.regs rRc = (inst.n + 1) * (inst.n + 1) ∧ x₁.regs rIdx = 0 := by
    refine WP.exists_execWithin ?_
    wram_exec [phase1PrepInit, hx.hrNOrig, hx.hcOne, hx.hcZero, hf_n1,
      show inst.n + 1 + (inst.n + 1) = 2 * (inst.n + 1) by omega, hf_2n1, hf_sq]
    exact ⟨(((hx.set (by decide) _).set (by decide) _).set (by decide) _).set (by decide) _,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
  obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_n, hx₁_2n, hx₁_rc, hx₁_idx⟩ := h1
  obtain ⟨x₂, hx₂_ex, hx₂_c, hx₂_n, hx₂_2n, hx₂_z⟩ :=
    phase1ZeroLoop_spec inst hw hx₁_c hx₁_n hx₁_2n hx₁_rc hx₁_idx
  have hu0 : ExecWithin (B := .standard) w (ram[ rU ← cZero ]) x₂ (x₂.set rU 0) 1 := by
    simpa only [hx₂_c.hcZero] using ExecWithin.copy (B := .standard) (w := w) (x := x₂) (d := rU)
      (s := cZero)
  obtain ⟨x₃, hx₃_ex, hx₃_c, hx₃_n, hx₃_2n, hx₃_ge, hx₃_cap⟩ :=
    phase1CopyLoop_spec inst hw (x := x₂.set rU 0) (hx₂_c.set (by decide) _)
      (by wram_simp [hx₂_n]) (by wram_simp [hx₂_2n]) (by simp)
      fun u v => (hx₂_z _ (List.mul_add_lt_sq u.isLt v.isLt)).1
  have hf_n2 : Fits w (inst.n + 2) := fits_addr hw (by nlinarith)
  have hf_2n2 : Fits w (2 * (inst.n + 2)) := fits_addr hw (by nlinarith)
  have hf_2n21 : Fits w (2 * (inst.n + 2) + 1) := fits_addr hw (by nlinarith)
  have h4 : ∃ x₄, ExecWithin w phase1ArtInit x₃ x₄ 4 ∧ CtxInv inst x₄ ∧ x₄.mem = x₃.mem ∧
      x₄.regs rN = inst.n + 1 ∧ x₄.regs rTwoN = 2 * (inst.n + 1) ∧
      x₄.regs rDelta = 2 * (inst.n + 2) + 1 ∧ x₄.regs rV = 0 := by
    refine WP.exists_execWithin ?_
    wram_exec [phase1ArtInit, hx₃_n, hx₃_c.hcOne, hx₃_c.hcZero,
      show inst.n + 1 + 1 = inst.n + 2 by omega,
      show inst.n + 2 + (inst.n + 2) = 2 * (inst.n + 2) by omega, hf_n2, hf_2n2, hf_2n21]
    exact ⟨(((hx₃_c.set (by decide) _).set (by decide) _).set (by decide) _).set (by decide) _,
      rfl, by wram_simp [hx₃_n], by wram_simp [hx₃_2n], by wram_simp, by wram_simp⟩
  obtain ⟨x₄, hx₄_ex, hx₄_c, hx₄_mem, hx₄_n, hx₄_2n, hx₄_del, hx₄_v⟩ := h4
  obtain ⟨y, hy_ex, hy_c, hy_n, hy_2n, hy_rep⟩ :=
    phase1ArtLoop_spec inst hw hin hbc hx₄_c hx₄_n hx₄_2n hx₄_del hx₄_v
      (fun u v => by rw [hx₄_mem]; exact hx₃_cap u v)
      (fun u v => by
        rw [hx₄_mem, hx₃_ge _ (by omega)]
        exact (hx₂_z _ (List.mul_add_lt_sq u.isLt v.isLt)).2.1)
      (fun u v => by
        rw [hx₄_mem, hx₃_ge _ (by unfold flowAddr scCostAddr; omega)]
        exact (hx₂_z _ (List.mul_add_lt_sq u.isLt v.isLt)).2.2)
  refine ⟨y, (hx₁_ex.seq (hx₂_ex.seq (hu0.seq (hx₃_ex.seq (hx₄_ex.seq hy_ex))))).mono ?_,
    hy_c, hy_n, hy_2n, hy_rep⟩
  nlinarith

private theorem phase1SatCheckCode_spec (inst : CostFlowInstance) {w : ℕ}
    (hw : Fits w inst.wordBound) {f : Pseudoflow (phase1Network inst)} {x : Data 38}
    (hx : CtxInv inst x) (hrN : x.regs rN = inst.n + 1)
    (hrep : WorkRep inst.n (inst.n + 1) (phase1Network inst) f x.mem) :
    ∃ y, ExecWithin w phase1SatCheckCode x y (24 * inst.n + 6) ∧
      CtxInv inst y ∧ y.mem = x.mem ∧ y.regs rN = inst.n + 1 ∧
      y.regs rRel = if ∀ v : Fin inst.n,
        let r : Fin (inst.n + 1) := ⟨inst.n, Nat.lt_succ_self _⟩
        let v' : Fin (inst.n + 1) := ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
        f.toFun r v' = (phase1Network inst).cap r v' ∧
        f.toFun v' r = (phase1Network inst).cap v' r then 1 else 0 := by
  let satAt (v : Fin inst.n) : Prop :=
    let r : Fin (inst.n + 1) := ⟨inst.n, Nat.lt_succ_self _⟩
    let v' : Fin (inst.n + 1) := ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
    f.toFun r v' = (phase1Network inst).cap r v' ∧ f.toFun v' r = (phase1Network inst).cap v' r
  let P (k : ℕ) (s : Data 38) : Prop :=
    CtxInv inst s ∧ s.mem = x.mem ∧ s.regs rN = inst.n + 1 ∧
    s.regs rRel = if ∀ v : Fin inst.n, v.val < k → satAt v then 1 else 0
  have hinit : ∃ x₁, ExecWithin (B := .standard) w (ram[ rRel ← cOne; rV ← cZero ]) x x₁ 2 ∧
      P 0 x₁ ∧ x₁.regs rV = 0 := by
    refine WP.exists_execWithin ?_
    wram_exec [hx.hcOne, hx.hcZero]
    refine ⟨⟨(hx.set (by decide) _).set (by decide) _, rfl, by wram_simp [hrN], ?_⟩, by wram_simp⟩
    wram_simp; simp
  obtain ⟨x₁, hx₁_ex, hx₁_P, hx₁_v⟩ := hinit
  obtain ⟨y, hy_ex, hyc, hymem, hyn, hyrel⟩ := exec_loop_count_zero w phase1SatCheckBody rV 20 P
    (fun s _ hs => hs.1.hrNOrig)
    (fun k s hlt hk ⟨hsc, hsmem, hsn, hsrel⟩ => by
      let v : Fin inst.n := ⟨k, hlt⟩
      let r : Fin (inst.n + 1) := ⟨inst.n, Nat.lt_succ_self _⟩
      let v' : Fin (inst.n + 1) := ⟨k, Nat.lt_succ_of_lt hlt⟩
      have hm1 : s.mem (flowAddr inst.n + (inst.n * (inst.n + 1) + k)) = f.toFun r v' :=
        hsmem ▸ hrep.hflow r v'
      have hm2 : s.mem (capAddr inst.n + (inst.n * (inst.n + 1) + k)) =
          (phase1Network inst).cap r v' := hsmem ▸ hrep.hcap r v'
      have hm3 : s.mem (flowAddr inst.n + (k * (inst.n + 1) + inst.n)) = f.toFun v' r :=
        hsmem ▸ hrep.hflow v' r
      have hm4 : s.mem (capAddr inst.n + (k * (inst.n + 1) + inst.n)) =
          (phase1Network inst).cap v' r := hsmem ▸ hrep.hcap v' r
      have hf_cell : ∀ (a b : ℕ), a ≤ inst.n → b ≤ inst.n →
          Fits w (a * (inst.n + 1)) ∧ Fits w (a * (inst.n + 1) + b) ∧
          Fits w (flowAddr inst.n + (a * (inst.n + 1) + b)) ∧
          Fits w (capAddr inst.n + (a * (inst.n + 1) + b)) := fun a b ha hb =>
        ⟨fits_addr hw (by nlinarith), fits_addr hw (by nlinarith),
          fits_flowAddr_add hw (by nlinarith), fits_capAddr_add hw (by nlinarith)⟩
      obtain ⟨hf1, hf2, hf3, hf4⟩ := hf_cell inst.n k le_rfl (by omega)
      obtain ⟨hf5, hf6, hf7, hf8⟩ := hf_cell k inst.n (by omega) le_rfl
      refine WP.exists_execWithin ?_
      unfold phase1SatCheckBody
      by_cases h1 : f.toFun r v' = (phase1Network inst).cap r v' <;>
        by_cases h2 : f.toFun v' r = (phase1Network inst).cap v' r <;>
        (wram_exec [hk, hsc.hrNOrig, hsn, hsc.hbaseFlow, hsc.hbaseCap, hsc.hcZero, hsc.hcOne,
          hm1, hm2, hm3, hm4, h1, h2, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8,
          fits_addr hw (by nlinarith : k + 1 ≤ _)]
         refine ⟨⟨hsc.of_regs_mem (fun i _ hi2 => by
             wram_simp [reg_ne_of_le_22 hi2 (by decide : 23 ≤ rV.val),
               reg_ne_of_le_22 hi2 (by decide : 23 ≤ rRel.val),
               reg_ne_of_le_22 hi2 (by decide : 23 ≤ rAddr2.val),
               reg_ne_of_le_22 hi2 (by decide : 23 ≤ rAddr.val),
               reg_ne_of_le_22 hi2 (by decide : 23 ≤ rEx.val),
               reg_ne_of_le_22 hi2 (by decide : 23 ≤ rIdx.val)])
             (fun _ _ => rfl),
           hsmem, by wram_simp [hsn], ?_⟩, by wram_simp⟩)
      · wram_simp [hsrel]
        have hsat_v : satAt v := ⟨h1, h2⟩
        simp only [forall_fin_lt_succ_iff (P := satAt) hlt hsat_v]
      · wram_simp; rw [ite_eq_right (fun hall => h2 (hall v (by simp [v])).2)]
      · wram_simp; rw [ite_eq_right (fun hall => h1 (hall v (by simp [v])).1)]
      · wram_simp; rw [ite_eq_right (fun hall => h1 (hall v (by simp [v])).1)])
    hx₁_v hx₁_P
  refine ⟨y, (hx₁_ex.seq hy_ex).mono (by omega), hyc, hymem, hyn, ?_⟩
  rw [hyrel]
  have hiff : (∀ v : Fin inst.n, v.val < inst.n → satAt v) ↔ ∀ v : Fin inst.n, satAt v :=
    ⟨fun h v => h v v.isLt, fun h v _ => h v⟩
  simp only [hiff]; rfl

private theorem encode_scaled_cost (n : ℕ) (c : ℤ) :
    let e := Signed.encode c
    ((e / 2) * (n + 1) + (e / 2) * (n + 1)) + (e % 2) =
      Signed.encode (((n + 1 : ℕ) : ℤ) * c) := by
  dsimp only
  rw [Signed.encode_div_two, Signed.encode_mod_two]
  unfold Signed.encode
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  have hpos : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by positivity
  have hlt : ((n + 1 : ℕ) : ℤ) * c < 0 ↔ c < 0 := ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  simp only [hlt]
  ring

private theorem mul_add_lt_succ_sq {n a b : ℕ} (ha : a < n) (hb : b < n) :
    a * n + b < (n + 1) * (n + 1) := by
  have := List.mul_add_lt_sq ha hb; nlinarith

private theorem phase2CompactFlowPart_spec (inst : CostFlowInstance) {w : ℕ}
    (hw : Fits w inst.wordBound) {f₀ : Pseudoflow inst.toCostNetwork}
    {ku kv : ℕ} (hult : ku < inst.n) (hvlt : kv < inst.n) {t : Data 38}
    (htc : CtxInv inst t) (htn : t.regs rN = inst.n + 1)
    (htu : t.regs rU = ku) (htv : t.regs rV = kv)
    (ht_done : ∀ u v : Fin inst.n, u.val < ku ∨ (u.val = ku ∧ v.val < kv) →
      t.mem (flowAddr inst.n + (u.val * inst.n + v.val)) = f₀.toFun u v ∧
      t.mem (capAddr inst.n + (u.val * inst.n + v.val)) = inst.cap u v ∧
      t.mem (scCostAddr inst.n + (u.val * inst.n + v.val)) =
        Signed.encode ((scaledNetwork inst.toCostNetwork).cost u v))
    (ht_todo : ∀ u v : Fin inst.n, (ku < u.val ∨ (u.val = ku ∧ kv ≤ v.val)) →
      t.mem (flowAddr inst.n + (u.val * (inst.n + 1) + v.val)) = f₀.toFun u v) :
    ∃ t₁, ExecWithin w phase2CompactFlowPart t t₁ 12 ∧
      CtxInv inst t₁ ∧ t₁.regs rN = inst.n + 1 ∧ t₁.regs rU = ku ∧ t₁.regs rV = kv ∧
      t₁.regs rIdx = ku * inst.n + kv ∧
      (∀ u v : Fin inst.n, u.val < ku ∨ (u.val = ku ∧ v.val < kv + 1) →
        t₁.mem (flowAddr inst.n + (u.val * inst.n + v.val)) = f₀.toFun u v ∧
        t₁.mem (capAddr inst.n + (u.val * inst.n + v.val)) = inst.cap u v) ∧
      (∀ u v : Fin inst.n, u.val < ku ∨ (u.val = ku ∧ v.val < kv) →
        t₁.mem (scCostAddr inst.n + (u.val * inst.n + v.val)) =
          Signed.encode ((scaledNetwork inst.toCostNetwork).cost u v)) ∧
      (∀ u v : Fin inst.n, (ku < u.val ∨ (u.val = ku ∧ kv + 1 ≤ v.val)) →
        t₁.mem (flowAddr inst.n + (u.val * (inst.n + 1) + v.val)) = f₀.toFun u v) := by
  let u₀ : Fin inst.n := ⟨ku, hult⟩
  let v₀ : Fin inst.n := ⟨kv, hvlt⟩
  have hfl_src : t.mem (flowAddr inst.n + (ku * (inst.n + 1) + kv)) = f₀.toFun u₀ v₀ :=
    ht_todo u₀ v₀ (Or.inr ⟨rfl, le_rfl⟩)
  have hcap_in : t.mem (2 + (ku * inst.n + kv)) = inst.cap u₀ v₀ := htc.mem_cap u₀ v₀
  have hlt_dst := mul_add_lt_succ_sq hult hvlt
  refine WP.exists_execWithin ?_
  wram_exec [phase2CompactFlowPart, htu, htn, htv, htc.hbaseFlow, hfl_src, htc.hrNOrig,
    htc.hcTwo, hcap_in, htc.hbaseCap,
    fits_addr hw (by nlinarith : ku * (inst.n + 1) ≤ _),
    fits_addr hw (by nlinarith : ku * (inst.n + 1) + kv ≤ _),
    fits_flowAddr_add hw (by nlinarith : ku * (inst.n + 1) + kv ≤ _),
    fits_addr hw (by nlinarith : ku * inst.n ≤ _),
    fits_addr hw (by nlinarith : ku * inst.n + kv ≤ _),
    fits_flowAddr_add hw (by nlinarith : ku * inst.n + kv ≤ _),
    fits_addr hw (by nlinarith : 2 + (ku * inst.n + kv) ≤ _),
    fits_capAddr_add hw (by nlinarith : ku * inst.n + kv ≤ _)]
  refine ⟨htc.of_regs_mem (fun i _ hi2 => by
      wram_simp [reg_ne_of_le_22 hi2 (by decide : 23 ≤ rAddr.val),
        reg_ne_of_le_22 hi2 (by decide : 23 ≤ rAddr2.val),
        reg_ne_of_le_22 hi2 (by decide : 23 ≤ rIdx.val)])
      (fun a ha => by
        have hge1 := (capAddr_le_flow inst.n).trans (Nat.le_add_right _ (ku * inst.n + kv))
        rw [Data.write_mem_of_ne (by omega), Data.set_mem, Data.set_mem, Data.set_mem,
          Data.write_mem_of_ne (by omega)]
        rfl),
    by wram_simp [htn], by wram_simp [htu], by wram_simp [htv], by wram_simp,
    fun u v huv => ?_, fun u v huv => ?_, fun u v huv => ?_⟩
  · by_cases heq : u.val = ku ∧ v.val = kv
    · obtain rfl : u = u₀ := Fin.ext heq.1
      obtain rfl : v = v₀ := Fin.ext heq.2
      refine ⟨by rw [Data.write_mem_of_ne (Ne.symm (cap_ne_flow hlt_dst)),
          Data.set_mem, Data.set_mem, Data.set_mem, Data.write_mem_self], ?_⟩
      rw [Data.write_mem_self, Data.write_mem_of_ne (by
          unfold flowAddr scCostAddr capAddr
          have : ku * inst.n + kv < inst.n * inst.n := List.mul_add_lt_sq hult hvlt
          nlinarith)]
      simpa only [Data.set_mem] using hcap_in
    · have hne : u.val * inst.n + v.val ≠ ku * inst.n + kv := fun h => heq (by
        have h1 : u = u₀ ∧ v = v₀ := List.fin_mul_add_inj.mp h
        exact ⟨congrArg Fin.val h1.1, congrArg Fin.val h1.2⟩)
      obtain ⟨hp1, hp2, _⟩ := ht_done u v (by omega)
      refine ⟨?_, ?_⟩
      · rw [Data.write_mem_of_ne (Ne.symm (cap_ne_flow hlt_dst)),
          Data.set_mem, Data.set_mem, Data.set_mem, Data.write_mem_of_ne (by omega)]
        simpa only [Data.set_mem] using hp1
      · rw [Data.write_mem_of_ne (by omega), Data.set_mem, Data.set_mem, Data.set_mem,
          Data.write_mem_of_ne (cap_ne_flow (mul_add_lt_succ_sq u.isLt v.isLt))]
        simpa only [Data.set_mem] using hp2
  · rw [Data.write_mem_of_ne (Ne.symm (cap_ne_scCost hlt_dst)), Data.set_mem, Data.set_mem,
      Data.set_mem, Data.write_mem_of_ne (scCost_ne_flow (mul_add_lt_succ_sq u.isLt v.isLt))]
    simpa only [Data.set_mem] using (ht_done u v huv).2.2
  · have hgt_dst : ku * inst.n + kv < u.val * (inst.n + 1) + v.val := by
      rcases huv with hgt | ⟨hu_eq, hge⟩
      · have h1 : (ku + 1) * inst.n ≤ u.val * inst.n := Nat.mul_le_mul_right _ hgt
        nlinarith
      · rw [hu_eq]
        nlinarith
    rw [Data.write_mem_of_ne (Ne.symm (cap_ne_flow hlt_dst)),
      Data.set_mem, Data.set_mem, Data.set_mem, Data.write_mem_of_ne (by omega)]
    simpa only [Data.set_mem] using ht_todo u v (by omega)

private theorem phase2ScaleCostPart_spec (inst : CostFlowInstance) {w : ℕ}
    (hw : Fits w inst.wordBound) (hn : 0 < inst.n) {f₀ : Pseudoflow inst.toCostNetwork}
    {ku kv : ℕ} (hult : ku < inst.n) (hvlt : kv < inst.n) {t₁ : Data 38}
    (ht₁_c : CtxInv inst t₁) (ht₁_n : t₁.regs rN = inst.n + 1)
    (ht₁_u : t₁.regs rU = ku) (ht₁_v : t₁.regs rV = kv)
    (ht₁_idx : t₁.regs rIdx = ku * inst.n + kv)
    (ht₁_fc : ∀ u v : Fin inst.n, u.val < ku ∨ (u.val = ku ∧ v.val < kv + 1) →
      t₁.mem (flowAddr inst.n + (u.val * inst.n + v.val)) = f₀.toFun u v ∧
      t₁.mem (capAddr inst.n + (u.val * inst.n + v.val)) = inst.cap u v)
    (ht₁_sc : ∀ u v : Fin inst.n, u.val < ku ∨ (u.val = ku ∧ v.val < kv) →
      t₁.mem (scCostAddr inst.n + (u.val * inst.n + v.val)) =
        Signed.encode ((scaledNetwork inst.toCostNetwork).cost u v))
    (ht₁_todo : ∀ u v : Fin inst.n, (ku < u.val ∨ (u.val = ku ∧ kv + 1 ≤ v.val)) →
      t₁.mem (flowAddr inst.n + (u.val * (inst.n + 1) + v.val)) = f₀.toFun u v) :
    ∃ t', ExecWithin w phase2ScaleCostPart t₁ t' 12 ∧
      CtxInv inst t' ∧ t'.regs rN = inst.n + 1 ∧ t'.regs rU = ku ∧ t'.regs rV = kv + 1 ∧
      (∀ u v : Fin inst.n, u.val < ku ∨ (u.val = ku ∧ v.val < kv + 1) →
        t'.mem (flowAddr inst.n + (u.val * inst.n + v.val)) = f₀.toFun u v ∧
        t'.mem (capAddr inst.n + (u.val * inst.n + v.val)) = inst.cap u v ∧
        t'.mem (scCostAddr inst.n + (u.val * inst.n + v.val)) =
          Signed.encode ((scaledNetwork inst.toCostNetwork).cost u v)) ∧
      (∀ u v : Fin inst.n, (ku < u.val ∨ (u.val = ku ∧ kv + 1 ≤ v.val)) →
        t'.mem (flowAddr inst.n + (u.val * (inst.n + 1) + v.val)) = f₀.toFun u v) := by
  let u₀ : Fin inst.n := ⟨ku, hult⟩
  let v₀ : Fin inst.n := ⟨kv, hvlt⟩
  have hcost_in₁ : t₁.mem (inCostAddr inst.n + (ku * inst.n + kv)) =
      Signed.encode (inst.cost u₀ v₀) := ht₁_c.mem_cost u₀ v₀
  have hc_le := inst.cost_natAbs_le_maxAbsCost u₀ v₀
  have hprod_le : (inst.cost u₀ v₀).natAbs * (inst.n + 1) ≤ (inst.n + 2) * (inst.maxAbsCost + 1) :=
    (Nat.mul_le_mul (by omega : (inst.cost u₀ v₀).natAbs ≤ inst.maxAbsCost + 1)
      (by omega : inst.n + 1 ≤ inst.n + 2)).trans (by rw [Nat.mul_comm])
  have hfac_ge : 2 * ((inst.n + 2) * (inst.maxAbsCost + 1)) ≤
      2 * (12 * inst.n + 14) * (inst.n + 2) * (inst.maxAbsCost + 1) := by
    have h2 := Nat.mul_le_mul_right (inst.maxAbsCost + 1)
      (by nlinarith : 2 * (inst.n + 2) ≤ 2 * (12 * inst.n + 14) * (inst.n + 2))
    linarith
  have hlt_dst := mul_add_lt_succ_sq hult hvlt
  have hf11 : Fits w (if inst.cost u₀ v₀ < 0 then 1 else 0) := by
    split_ifs <;> exact fits_addr hw (by omega)
  have hf13 : Fits w ((inst.cost u₀ v₀).natAbs * (inst.n + 1) +
      (inst.cost u₀ v₀).natAbs * (inst.n + 1)) := fits_val_of_cost_bound hw hn (by omega)
  refine WP.exists_execWithin ?_
  wram_exec [phase2ScaleCostPart, ht₁_c.hrInCost, ht₁_idx, hcost_in₁, ht₁_c.hcTwo,
    ht₁_n, ht₁_c.hbaseScCost, ht₁_v, ht₁_c.hcOne, Signed.encode_div_two, Signed.encode_mod_two,
    fits_addr hw (by unfold inCostAddr; nlinarith : inCostAddr inst.n + (ku * inst.n + kv) ≤ _),
    fits_val_of_cost_bound hw hn (by nlinarith : (inst.cost u₀ v₀).natAbs ≤ _), hf11,
    fits_val_of_cost_bound hw hn (by omega : (inst.cost u₀ v₀).natAbs * (inst.n + 1) ≤ _), hf13,
    fits_val_of_cost_bound hw hn (by split_ifs <;> omega :
      (inst.cost u₀ v₀).natAbs * (inst.n + 1) + (inst.cost u₀ v₀).natAbs * (inst.n + 1) +
        (if inst.cost u₀ v₀ < 0 then 1 else 0) ≤ _),
    fits_scCostAddr_add hw hlt_dst.le,
    fits_addr hw (by nlinarith : kv + 1 ≤ _)]
  refine ⟨ht₁_c.of_regs_mem (fun i _ hi2 => by
      wram_simp [reg_ne_of_le_22 hi2 (by decide : 23 ≤ rV.val),
        reg_ne_of_le_22 hi2 (by decide : 23 ≤ rAddr.val),
        reg_ne_of_le_22 hi2 (by decide : 23 ≤ rEx.val),
        reg_ne_of_le_22 hi2 (by decide : 23 ≤ rCur.val),
        reg_ne_of_le_22 hi2 (by decide : 23 ≤ rAddr2.val)])
      (fun a ha => by
        have hge3 := (capAddr_le_scCost inst.n).trans (Nat.le_add_right _ (ku * inst.n + kv))
        rw [Data.set_mem, Data.write_mem_of_ne (by omega)]
        rfl),
    by wram_simp [ht₁_n], by wram_simp [ht₁_u], by wram_simp,
    fun u v huv => ?_, fun u v huv => ?_⟩
  · obtain ⟨hfc1, hfc2⟩ := ht₁_fc u v huv
    refine ⟨?_, ?_, ?_⟩
    · rw [Data.set_mem, Data.write_mem_of_ne (Ne.symm (scCost_ne_flow hlt_dst))]
      simpa only [Data.set_mem] using hfc1
    · rw [Data.set_mem, Data.write_mem_of_ne (cap_ne_scCost (mul_add_lt_succ_sq u.isLt v.isLt))]
      simpa only [Data.set_mem] using hfc2
    · by_cases heq : u.val = ku ∧ v.val = kv
      · obtain rfl : u = u₀ := Fin.ext heq.1
        obtain rfl : v = v₀ := Fin.ext heq.2
        rw [Data.set_mem, Data.write_mem_self]
        simpa only [scaledNetwork, Fintype.card_fin, CostFlowInstance.toCostNetwork,
          Signed.encode_div_two, Signed.encode_mod_two] using
          encode_scaled_cost inst.n (inst.cost u₀ v₀)
      · have hne : u.val * inst.n + v.val ≠ ku * inst.n + kv := fun h => heq (by
          have h1 : u = u₀ ∧ v = v₀ := List.fin_mul_add_inj.mp h
          exact ⟨congrArg Fin.val h1.1, congrArg Fin.val h1.2⟩)
        rw [Data.set_mem, Data.write_mem_of_ne (by omega)]
        simpa only [Data.set_mem] using ht₁_sc u v (by omega)
  · rw [Data.set_mem, Data.write_mem_of_ne (Ne.symm (scCost_ne_flow hlt_dst))]
    simpa only [Data.set_mem] using ht₁_todo u v huv

private theorem phase2CompactRowBody_spec (inst : CostFlowInstance) {w : ℕ}
    (hw : Fits w inst.wordBound) (hn : 0 < inst.n) {f₀ : Pseudoflow inst.toCostNetwork}
    {ku kv : ℕ} (hult : ku < inst.n) (hvlt : kv < inst.n) {t : Data 38}
    (htc : CtxInv inst t) (htn : t.regs rN = inst.n + 1)
    (htu : t.regs rU = ku) (htv : t.regs rV = kv)
    (ht_done : ∀ u v : Fin inst.n, u.val < ku ∨ (u.val = ku ∧ v.val < kv) →
      t.mem (flowAddr inst.n + (u.val * inst.n + v.val)) = f₀.toFun u v ∧
      t.mem (capAddr inst.n + (u.val * inst.n + v.val)) = inst.cap u v ∧
      t.mem (scCostAddr inst.n + (u.val * inst.n + v.val)) =
        Signed.encode ((scaledNetwork inst.toCostNetwork).cost u v))
    (ht_todo : ∀ u v : Fin inst.n, (ku < u.val ∨ (u.val = ku ∧ kv ≤ v.val)) →
      t.mem (flowAddr inst.n + (u.val * (inst.n + 1) + v.val)) = f₀.toFun u v) :
    ∃ t', ExecWithin w phase2CompactRowBody t t' 24 ∧
      CtxInv inst t' ∧ t'.regs rN = inst.n + 1 ∧ t'.regs rU = ku ∧ t'.regs rV = kv + 1 ∧
      (∀ u v : Fin inst.n, u.val < ku ∨ (u.val = ku ∧ v.val < kv + 1) →
        t'.mem (flowAddr inst.n + (u.val * inst.n + v.val)) = f₀.toFun u v ∧
        t'.mem (capAddr inst.n + (u.val * inst.n + v.val)) = inst.cap u v ∧
        t'.mem (scCostAddr inst.n + (u.val * inst.n + v.val)) =
          Signed.encode ((scaledNetwork inst.toCostNetwork).cost u v)) ∧
      (∀ u v : Fin inst.n, (ku < u.val ∨ (u.val = ku ∧ kv + 1 ≤ v.val)) →
        t'.mem (flowAddr inst.n + (u.val * (inst.n + 1) + v.val)) = f₀.toFun u v) := by
  obtain ⟨t₁, ht₁_ex, ht₁_c, ht₁_n, ht₁_u, ht₁_v, ht₁_idx, ht₁_fc, ht₁_sc, ht₁_todo⟩ :=
    phase2CompactFlowPart_spec inst hw hult hvlt htc htn htu htv ht_done ht_todo
  obtain ⟨t', ht'_ex, hrest⟩ :=
    phase2ScaleCostPart_spec inst hw hn hult hvlt ht₁_c ht₁_n ht₁_u ht₁_v ht₁_idx ht₁_fc ht₁_sc
      ht₁_todo
  exact ⟨t', (ht₁_ex.seq ht'_ex).mono (by omega), hrest⟩

private theorem phase2PrepCode_spec (inst : CostFlowInstance) {w : ℕ}
    (hw : Fits w inst.wordBound) (hn : 0 < inst.n) {f₁ : Pseudoflow (phase1Network inst)}
    {x : Data 38} (hx : CtxInv inst x) (hrN : x.regs rN = inst.n + 1)
    (hrep : WorkRep inst.n (inst.n + 1) (phase1Network inst) f₁ x.mem) :
    let f₀ : Pseudoflow inst.toCostNetwork :=
      ⟨fun u v => f₁.toFun ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩,
        fun u v => by
          have h := f₁.le_cap ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
          simpa [phase1Network, CostFlowInstance.toCostNetwork, u.isLt, v.isLt] using h⟩
    ∃ y, ExecWithin w phase2PrepCode x y (26 * inst.n * inst.n + 10 * inst.n + 8) ∧
      CtxInv inst y ∧ y.regs rN = inst.n ∧ y.regs rTwoN = 2 * inst.n ∧
      WorkRep inst.n inst.n inst.toCostNetwork f₀ y.mem := by
  set f₀ : Pseudoflow inst.toCostNetwork :=
    ⟨fun u v => f₁.toFun ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩,
      fun u v => by
        have h := f₁.le_cap ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
        simpa [phase1Network, CostFlowInstance.toCostNetwork, u.isLt, v.isLt] using h⟩
  let OuterP (ku : ℕ) (s : Data 38) : Prop :=
    CtxInv inst s ∧ s.regs rN = inst.n + 1 ∧
    (∀ u v : Fin inst.n, u.val < ku →
      s.mem (flowAddr inst.n + (u.val * inst.n + v.val)) = f₀.toFun u v ∧
      s.mem (capAddr inst.n + (u.val * inst.n + v.val)) = inst.cap u v ∧
      s.mem (scCostAddr inst.n + (u.val * inst.n + v.val)) =
        Signed.encode ((scaledNetwork inst.toCostNetwork).cost u v)) ∧
    (∀ u v : Fin inst.n, ku ≤ u.val →
      s.mem (flowAddr inst.n + (u.val * (inst.n + 1) + v.val)) = f₀.toFun u v)
  have hu0 := exec_zero_reg w hx rU
  obtain ⟨x₁, hx₁_ex, hx₁_c, _, hx₁_done, _⟩ :=
    exec_loop_count_zero w phase2CompactOuterBody rU (26 * inst.n + 4) OuterP
    (fun s _ hs => hs.1.hrNOrig)
    (fun ku s hult hku ⟨hsc, hsn, hs_done, hs_todo⟩ => by
      let InnerP (kv : ℕ) (t : Data 38) : Prop :=
        CtxInv inst t ∧ t.regs rN = inst.n + 1 ∧ t.regs rU = ku ∧
        (∀ u v : Fin inst.n, u.val < ku ∨ (u.val = ku ∧ v.val < kv) →
          t.mem (flowAddr inst.n + (u.val * inst.n + v.val)) = f₀.toFun u v ∧
          t.mem (capAddr inst.n + (u.val * inst.n + v.val)) = inst.cap u v ∧
          t.mem (scCostAddr inst.n + (u.val * inst.n + v.val)) =
            Signed.encode ((scaledNetwork inst.toCostNetwork).cost u v)) ∧
        (∀ u v : Fin inst.n, (ku < u.val ∨ (u.val = ku ∧ kv ≤ v.val)) →
          t.mem (flowAddr inst.n + (u.val * (inst.n + 1) + v.val)) = f₀.toFun u v)
      have hv0 := exec_zero_reg w hsc rV
      obtain ⟨t₁, ht₁_ex, ht₁_c, ht₁_n, ht₁_u, ht₁_done, ht₁_todo⟩ :=
        exec_loop_count_zero w phase2CompactRowBody rV 24 InnerP
        (fun t _ ht => ht.1.hrNOrig)
        (fun kv t hvlt hkv ⟨htc, htn, htu, ht_done, ht_todo⟩ => by
          obtain ⟨t', ht'_ex, ht'_c, ht'_n, ht'_u, ht'_v, ht'_done, ht'_todo⟩ :=
            phase2CompactRowBody_spec inst hw hn hult hvlt htc htn htu hkv ht_done ht_todo
          exact ⟨t', ht'_ex, ⟨ht'_c, ht'_n, ht'_u, ht'_done, ht'_todo⟩, ht'_v⟩)
        (x := s.set rV 0) (by simp)
        ⟨hsc.set (by decide) _, by wram_simp [hsn], by wram_simp [hku],
          fun u v huv => hs_done u v (by omega), fun u v huv => hs_todo u v (by omega)⟩
      have hinc := exec_inc_reg ht₁_c rU ht₁_u (fits_addr hw (by nlinarith))
      exact ⟨t₁.set rU (ku + 1), (hv0.seq (ht₁_ex.seq hinc)).mono (by ring_nf; omega),
        ⟨ht₁_c.set (by decide) _, by wram_simp [ht₁_n],
          fun u v huv => ht₁_done u v (by have := v.isLt; omega),
          fun u v huv => ht₁_todo u v (Or.inl (by omega))⟩, by wram_simp⟩)
    (x := x.set rU 0) (by simp)
    ⟨hx.set (by decide) _, by wram_simp [hrN], fun _ _ h => by omega,
      fun u v _ => hrep.hflow ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩⟩
  have hf_2n : Fits w (2 * inst.n) := fits_addr hw (by nlinarith)
  have htail : ∃ y, ExecWithin w phase2PrepTail x₁ y 2 ∧ CtxInv inst y ∧ y.mem = x₁.mem ∧
      y.regs rN = inst.n ∧ y.regs rTwoN = 2 * inst.n := by
    refine WP.exists_execWithin ?_
    wram_exec [phase2PrepTail, hx₁_c.hrNOrig, show inst.n + inst.n = 2 * inst.n by omega, hf_2n]
    exact ⟨(hx₁_c.set (by decide) _).set (by decide) _, rfl, by wram_simp, by wram_simp⟩
  obtain ⟨y, hy_ex, hy_c, hy_mem, hy_n, hy_2n⟩ := htail
  refine ⟨y, (hu0.seq (hx₁_ex.seq hy_ex)).mono ?_, hy_c, hy_n, hy_2n,
    ⟨fun u v => hy_mem ▸ (hx₁_done u v u.isLt).2.1,
     fun u v => hy_mem ▸ (hx₁_done u v u.isLt).2.2,
     fun u v => hy_mem ▸ (hx₁_done u v u.isLt).1⟩⟩
  have : inst.n * (26 * inst.n + 4 + 2) = 26 * inst.n * inst.n + 6 * inst.n := by ring
  omega

private theorem outputList_eq_flowPi (n base : ℕ) (f : Fin n → Fin n → ℕ) (π : Fin n → ℤ)
    (mem : ℕ → ℕ) (hlen : mem base = 1 + n * n + n) (hflag : mem (base + 1) = 1)
    (hflow : ∀ u v : Fin n, mem (base + 2 + (u.val * n + v.val)) = f u v)
    (hpi : ∀ v : Fin n, mem (base + 2 + n * n + v.val) = Signed.encode (π v)) :
    outputList mem base =
      1 :: (((List.finRange n).flatMap fun u => (List.finRange n).map fun v => f u v) ++
        ((List.finRange n).map fun v => Signed.encode (π v))) := by
  set L := 1 :: (((List.finRange n).flatMap fun u => (List.finRange n).map fun v => f u v) ++
    ((List.finRange n).map fun v => Signed.encode (π v)))
  have hL_len : L.length = 1 + n * n + n := by
    simp only [L, List.length_cons, List.length_append, CostFlowInstance.flatMap_finRange_length,
      List.length_map, List.length_finRange]
    omega
  rw [outputList_eq_iff]
  refine ⟨hlen.trans hL_len.symm, fun i => ?_⟩
  change mem (base + 1 + i.val) = L[i.val]'i.isLt
  rcases Nat.eq_zero_or_pos i.val with hz | hpos
  · rw [getElem_congr_idx hz]
    have ha : base + 1 + i.val = base + 1 := by omega
    rw [ha, hflag]
    rfl
  · have hil : i.val < 1 + n * n + n := hL_len ▸ i.isLt
    have hj : i.val = (i.val - 1) + 1 := by omega
    by_cases hlt_fl : i.val - 1 < n * n
    · have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with hn0 | h
        · rw [hn0] at hlt_fl; simp at hlt_fl
        · exact h
      let u : Fin n := ⟨(i.val - 1) / n, Nat.div_lt_of_lt_mul hlt_fl⟩
      let v : Fin n := ⟨(i.val - 1) % n, Nat.mod_lt _ hn⟩
      have hk_eq : u.val * n + v.val = i.val - 1 := by
        simpa [u, v, Nat.mul_comm] using Nat.div_add_mod (i.val - 1) n
      have haddr : base + 1 + i.val = base + 2 + (u.val * n + v.val) := by rw [hk_eq]; omega
      rw [haddr, hflow u v, getElem_congr_idx hj]
      simp only [L, List.getElem_cons_succ]
      rw [List.getElem_append_left (by simp [hlt_fl])]
      have hlen_fl : u.val * n + v.val <
          ((List.finRange n).flatMap fun a => (List.finRange n).map fun b => f a b).length := by
        rw [CostFlowInstance.flatMap_finRange_length, hk_eq]; exact hlt_fl
      have hget := CostFlowInstance.getElem_flatMap_finRange f u v hlen_fl
      simpa only [← hk_eq] using hget.symm
    · have hv_lt : i.val - 1 - n * n < n := by omega
      let v : Fin n := ⟨i.val - 1 - n * n, hv_lt⟩
      have haddr : base + 1 + i.val = base + 2 + n * n + v.val := by simp only [v]; omega
      rw [haddr, hpi v, getElem_congr_idx hj]
      simp only [L, List.getElem_cons_succ]
      rw [List.getElem_append_right (by rw [CostFlowInstance.flatMap_finRange_length]; omega)]
      simp only [CostFlowInstance.flatMap_finRange_length, List.getElem_map, List.getElem_finRange]
      rfl

private theorem writeOutCode_spec (inst : CostFlowInstance) {w : ℕ} (hw : Fits w inst.wordBound)
    {f : Fin inst.n → Fin inst.n → ℕ} {π : Fin inst.n → ℤ}
    {x : Data 38} (hx : CtxInv inst x)
    (hflow : ∀ u v : Fin inst.n, x.mem (flowAddr inst.n + (u.val * inst.n + v.val)) = f u v)
    (hpi : ∀ v : Fin inst.n, x.mem (piAddr inst.n + v.val) = Signed.encode (π v)) :
    ∃ y, ExecWithin w writeOutCode x y (9 * inst.n * inst.n + 10 * inst.n + 15) ∧
      CtxInv inst y ∧
      outputList y.mem (y.regs outBase) =
        1 :: (((List.finRange inst.n).flatMap fun u => (List.finRange inst.n).map fun v => f u v) ++
          ((List.finRange inst.n).map fun v => Signed.encode (π v))) := by
  have hge_out := capAddr_le_outAddr inst.n
  have hbase_lt : flowAddr inst.n + inst.n * inst.n ≤ outAddr inst.n ∧
      piAddr inst.n + inst.n ≤ outAddr inst.n := by
    unfold outAddr ordAddr curAddr piAddr exAddr
    exact ⟨by nlinarith, by omega⟩
  have hf_out : ∀ a b, a + b ≤ inst.n * inst.n + inst.n + 4 → Fits w (outAddr inst.n + a + b) :=
    fun a b h => by rw [Nat.add_assoc]; exact fits_outAddr_add hw h
  have hhdr : ∃ x₁, ExecWithin w writeOutHdr x x₁ 7 ∧ CtxInv inst x₁ ∧
      x₁.regs rRc = inst.n * inst.n ∧ x₁.regs rIdx = 0 ∧
      x₁.mem (outAddr inst.n) = 1 + inst.n * inst.n + inst.n ∧
      x₁.mem (outAddr inst.n + 1) = 1 ∧ (∀ a < outAddr inst.n, x₁.mem a = x.mem a) := by
    refine WP.exists_execWithin ?_
    wram_exec [writeOutHdr, hx.hrNOrig, hx.hcOne, hx.houtBase, hx.hcZero,
      fits_addr hw (by nlinarith : inst.n * inst.n ≤ _),
      fits_addr hw (by nlinarith : inst.n * inst.n + inst.n ≤ _),
      fits_addr hw (by nlinarith : inst.n * inst.n + inst.n + 1 ≤ _),
      fits_outAddr_add hw (by omega : 1 ≤ _)]
    refine ⟨((((((hx.set (by decide) _).set (by decide) _).set (by decide) _).write_ge
        hge_out _).set (by decide) _).write_ge (by omega) _).set (by decide) _,
      by wram_simp, by wram_simp,
      by simp [Data.set_mem, Data.write_mem_of_ne (by omega : outAddr inst.n ≠ outAddr inst.n + 1),
          Data.write_mem_self]; omega,
      by simp [Data.set_mem, Data.write_mem_self],
      fun a ha => by
        simp [Data.set_mem, Data.write_mem_of_ne (by omega : a ≠ outAddr inst.n + 1),
          Data.write_mem_of_ne (by omega : a ≠ outAddr inst.n)]⟩
  obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_rc, hx₁_idx, hx₁_m0, hx₁_m1, hx₁_low⟩ := hhdr
  let PF (k : ℕ) (s : Data 38) : Prop :=
    CtxInv inst s ∧ s.regs rRc = inst.n * inst.n ∧
    (∀ a < outAddr inst.n + 2, s.mem a = x₁.mem a) ∧
    ∀ u v : Fin inst.n, u.val * inst.n + v.val < k →
      s.mem (outAddr inst.n + 2 + (u.val * inst.n + v.val)) = f u v
  obtain ⟨x₂, hx₂_ex, hx₂_c, hx₂_rc, hx₂_low, hx₂_fl⟩ :=
    exec_loop_count_zero w copyFlowOutBody rIdx 7 PF (fun s _ hs => hs.2.1)
    (fun k s hlt hk ⟨hsc, hsrc, hslow, hsfl⟩ => by
      have hn : 0 < inst.n := Nat.pos_of_ne_zero fun hn0 => by simp [hn0] at hlt
      let u : Fin inst.n := ⟨k / inst.n, Nat.div_lt_of_lt_mul hlt⟩
      let v : Fin inst.n := ⟨k % inst.n, Nat.mod_lt _ hn⟩
      have hk_eq : u.val * inst.n + v.val = k := by
        simpa [u, v, Nat.mul_comm] using Nat.div_add_mod k inst.n
      have hfl_val : s.mem (flowAddr inst.n + k) = f u v := by
        rw [hslow _ (by omega), hx₁_low _ (by omega), ← hk_eq, hflow]
      refine WP.exists_execWithin ?_
      wram_exec [copyFlowOutBody, hk, hsc.hbaseFlow, hfl_val, hsc.houtBase, hsc.hcTwo, hsc.hcOne,
        fits_flowAddr_add hw (by nlinarith : k ≤ _), fits_outAddr_add hw (by omega : 2 ≤ _),
        hf_out 2 k (by omega), fits_addr hw (by nlinarith : k + 1 ≤ _)]
      refine ⟨⟨((((((hsc.set (by decide) _).set (by decide) _).set (by decide) _).set
          (by decide) _).write_ge (by omega) _).set (by decide) _),
        by wram_simp [hsrc],
        fun a ha => (Data.write_mem_of_ne (by omega) _).trans (hslow a ha),
        fun a b hab => by
          by_cases hkeq : a.val * inst.n + b.val = k
          · obtain ⟨rfl, rfl⟩ := List.fin_mul_add_inj.mp (hkeq.trans hk_eq.symm)
            rw [hk_eq, Data.set_mem, Data.write_mem_self]
          · exact (Data.write_mem_of_ne (by omega) _).trans (hsfl a b (by omega))⟩, by wram_simp⟩)
    hx₁_idx ⟨hx₁_c, hx₁_rc, fun _ _ => rfl, fun _ _ h => by omega⟩
  have hidx0 := exec_zero_reg w hx₂_c rIdx
  let PP (k : ℕ) (s : Data 38) : Prop :=
    CtxInv inst s ∧ s.regs rRc = inst.n * inst.n ∧
    (∀ a < outAddr inst.n + 2 + inst.n * inst.n, s.mem a = x₂.mem a) ∧
    ∀ v : Fin inst.n, v.val < k →
      s.mem (outAddr inst.n + 2 + inst.n * inst.n + v.val) = Signed.encode (π v)
  obtain ⟨y, hy_ex, hyc, _, hylow, hypi⟩ := exec_loop_count_zero w copyPiOutBody rIdx 8 PP
    (fun s _ hs => hs.1.hrNOrig)
    (fun k s hlt hk ⟨hsc, hsrc, hslow, hspi⟩ => by
      let v : Fin inst.n := ⟨k, hlt⟩
      have hpi_val : s.mem (piAddr inst.n + k) = Signed.encode (π v) := by
        rw [hslow _ (by omega), hx₂_low _ (by omega), hx₁_low _ (by omega), hpi v]
      have hf4 : Fits w (outAddr inst.n + 2 + inst.n * inst.n + k) := by
        rw [Nat.add_assoc, Nat.add_assoc]
        exact fits_outAddr_add hw (by omega)
      refine WP.exists_execWithin ?_
      wram_exec [copyPiOutBody, hk, hsc.hbasePi, hpi_val, hsc.houtBase, hsc.hcTwo, hsrc, hsc.hcOne,
        fits_piAddr_add hw (by omega : k ≤ _), fits_outAddr_add hw (by omega : 2 ≤ _),
        hf_out 2 (inst.n * inst.n) (by omega), hf4, fits_addr hw (by nlinarith : k + 1 ≤ _)]
      refine ⟨⟨(((((((hsc.set (by decide) _).set (by decide) _).set (by decide) _).set
          (by decide) _).set (by decide) _).write_ge (by omega) _).set (by decide) _),
        by wram_simp [hsrc],
        fun a ha => (Data.write_mem_of_ne (by omega) _).trans (hslow a ha),
        fun w' hw' => by
          by_cases heq : w'.val = k
          · obtain rfl : w' = v := Fin.ext heq
            rw [Data.set_mem, show v.val = k from rfl, Data.write_mem_self]
          · exact (Data.write_mem_of_ne (by omega) _).trans (hspi w' (by omega))⟩, by wram_simp⟩)
    (x := x₂.set rIdx 0) (by simp)
    ⟨hx₂_c.set (by decide) _, by wram_simp [hx₂_rc], fun _ _ => rfl, fun _ h => by omega⟩
  refine ⟨y, (hx₁_ex.seq (hx₂_ex.seq (hidx0.seq hy_ex))).mono (by nlinarith), hyc, ?_⟩
  rw [hyc.houtBase]
  exact outputList_eq_flowPi inst.n (outAddr inst.n) f π y.mem
    (by rw [hylow _ (by omega), hx₂_low _ (by omega), hx₁_m0])
    (by rw [hylow _ (by omega), hx₂_low _ (by omega), hx₁_m1])
    (fun u v => (hylow _ (by have := List.mul_add_lt_sq u.isLt v.isLt; omega)).trans
      (hx₂_fl u v (List.mul_add_lt_sq u.isLt v.isLt)))
    (fun v => hypi v v.isLt)

/-! #### Piece 3: `ScalingCtx`, `saturateCode`, `dischargeCode`, and `refineCode` specs -/

/-- Uniform parameter bounds shared by Phase I (`phase1Network inst`) and Phase II
(`inst.toCostNetwork`), allowing a single Word-RAM proof of `refineCode` and `costScaleCode`. -/
private structure ScalingCtx (inst : CostFlowInstance) (N : ℕ) (M : CostNetwork (Fin N) ℤ) :
    Prop where
  hn_pos : 0 < inst.n
  hN_pos : 0 < N
  hN_le : N ≤ inst.n + 1
  hmaxSc_bound : maxScaledCost M ≤ (inst.n + 2) * (inst.maxAbsCost + 1)
  hpi_bound : ∀ k : ℕ, k ≤ 6 * N * maxScaledCost M →
    k + maxScaledCost M ≤ (12 * inst.n + 14) * (inst.n + 2) * (inst.maxAbsCost + 1)
  hcap_bound : ∀ u v : Fin N, M.cap u v ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap
  hex_bound : ∀ (f : Pseudoflow (scaledNetwork M)) (v : Fin N),
    (f.excess v).natAbs ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap

private theorem scaledCost_natAbs_le_maxScaledCost {N : ℕ} (M : CostNetwork (Fin N) ℤ)
    (u v : Fin N) : ((scaledNetwork M).cost u v).natAbs ≤ maxScaledCost M :=
  Finset.le_sup (f := fun p : Fin N × Fin N => ((scaledNetwork M).cost p.fst p.snd).natAbs)
    (Finset.mem_univ (u, v))

/-- Full memory representation of a `RefineState (scaledNetwork M)` across workspace arrays. -/
private structure RefineMemRep (n N : ℕ) (M : CostNetwork (Fin N) ℤ)
    (f : Pseudoflow (scaledNetwork M)) (π : Fin N → ℤ) (cur : Fin N → ℕ)
    (ord : List (Fin N)) (mem : ℕ → ℕ) : Prop where
  hcap : ∀ u v : Fin N, mem (capAddr n + (u.val * N + v.val)) = M.cap u v
  hcost : ∀ u v : Fin N,
    mem (scCostAddr n + (u.val * N + v.val)) = Signed.encode ((scaledNetwork M).cost u v)
  hflow : ∀ u v : Fin N, mem (flowAddr n + (u.val * N + v.val)) = f.toFun u v
  hex : ∀ v : Fin N, mem (exAddr n + v.val) = Signed.encode (f.excess v)
  hpi : ∀ v : Fin N, mem (piAddr n + v.val) = Signed.encode (π v)
  hcur : ∀ v : Fin N, mem (curAddr n + v.val) = cur v
  hord : ∀ (i : ℕ) (_hi : i < N) (v : Fin N), ord[i]? = some v → mem (ordAddr n + i) = v.val

private theorem RefineMemRep.of_agree_lt_pi {n N : ℕ} {M : CostNetwork (Fin N) ℤ}
    {f : Pseudoflow (scaledNetwork M)} {π π' : Fin N → ℤ} {cur cur' : Fin N → ℕ}
    {ord ord' : List (Fin N)} {m m' : ℕ → ℕ}
    (hrep : RefineMemRep n N M f π cur ord m) (hN : N ≤ n + 1)
    (hlt : ∀ a < piAddr n, m' a = m a)
    (hpi' : ∀ z : Fin N, m' (piAddr n + z.val) = Signed.encode (π' z))
    (hcur' : ∀ z : Fin N, m' (curAddr n + z.val) = cur' z)
    (hord' : ∀ i < N, ∀ z : Fin N, ord'[i]? = some z → m' (ordAddr n + i) = z.val) :
    RefineMemRep n N M f π' cur' ord' m' := by
  have hsq : N * N ≤ (n + 1) * (n + 1) := Nat.mul_le_mul hN hN
  refine ⟨fun p q => ?_, fun p q => ?_, fun p q => ?_, fun z => ?_, hpi', hcur', hord'⟩
  · have := List.mul_add_lt_sq p.isLt q.isLt
    rw [hlt _ (by unfold piAddr exAddr flowAddr scCostAddr; omega)]; exact hrep.hcap p q
  · have := List.mul_add_lt_sq p.isLt q.isLt
    rw [hlt _ (by unfold piAddr exAddr flowAddr scCostAddr; omega)]; exact hrep.hcost p q
  · have := List.mul_add_lt_sq p.isLt q.isLt
    rw [hlt _ (by unfold piAddr exAddr; omega)]; exact hrep.hflow p q
  · have := z.isLt
    rw [hlt _ (by unfold piAddr; omega)]; exact hrep.hex z

private theorem RefineMemRep.update_cur {n N : ℕ} {M : CostNetwork (Fin N) ℤ}
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ}
    {ord : List (Fin N)} {m : ℕ → ℕ}
    (hrep : RefineMemRep n N M f π cur ord m) (hN : N ≤ n + 1) (u : Fin N) (c' : ℕ) :
    RefineMemRep n N M f π (Function.update cur u c') ord
      (Function.update m (curAddr n + u.val) c') :=
  hrep.of_agree_lt_pi hN
    (fun a ha => by rw [Function.update_of_ne (by unfold curAddr; omega)])
    (fun z => by
      have := z.isLt
      rw [Function.update_of_ne (by unfold curAddr; omega)]; exact hrep.hpi z)
    (fun z => by
      by_cases hzu : z = u
      · subst hzu; simp
      · rw [Function.update_of_ne (fun h => hzu (Fin.ext (by omega))), Function.update_of_ne hzu]
        exact hrep.hcur z)
    (fun i hi z hget => by
      rw [Function.update_of_ne (by unfold ordAddr; omega)]; exact hrep.hord i hi z hget)

private theorem fits_of_le_two_maxScaledCost {inst : CostFlowInstance} {N : ℕ}
    {M : CostNetwork (Fin N) ℤ} {w : ℕ} (hw : Fits w inst.wordBound)
    (hctx : ScalingCtx inst N M) {v : ℕ} (hv : v ≤ 2 * maxScaledCost M + 1) :
    Fits w v := by
  have h1 := hctx.hmaxSc_bound
  have h2 : 2 * ((inst.n + 2) * (inst.maxAbsCost + 1)) + 1 ≤
      2 * (12 * inst.n + 14) * (inst.n + 2) * (inst.maxAbsCost + 1) := by
    have : 2 * (inst.n + 2) + 1 ≤ 2 * (12 * inst.n + 14) * (inst.n + 2) := by nlinarith
    have := Nat.mul_le_mul_right (inst.maxAbsCost + 1) this; nlinarith
  exact fits_val_of_cost_bound hw hctx.hn_pos (by omega)

private theorem signedOp_ctx_frame {inst : CostFlowInstance} {x₁ y₁ : Data 38}
    (hx₁ : CtxInv inst x₁) (hfr : Signed.Frame x₁ y₁) :
    CtxInv inst y₁ ∧ y₁.mem = x₁.mem ∧ ∀ r : Fin 38, 9 ≤ r.val → y₁.regs r = x₁.regs r :=
  ⟨hx₁.of_delimit hfr, hfr.1, fun r hr => hfr.2 r (Or.inr hr)⟩

private theorem exec_signedOp_with_ctx {inst : CostFlowInstance} {w k : ℕ}
    {op : Code .standard 38} {x₀ x₁ : Data 38} {res : ℤ}
    (hx₁_ctx : CtxInv inst x₁) (hx₁_mem : x₁.mem = x₀.mem)
    (hop : ∃ y₁, ExecWithin w op x₁ y₁ k ∧ y₁.regs Signed.result = Signed.encode res ∧
      Signed.Frame x₁ y₁) :
    ∃ y₁, ExecWithin w op x₁ y₁ k ∧ CtxInv inst y₁ ∧ y₁.mem = x₀.mem ∧
      y₁.regs Signed.result = Signed.encode res ∧
      ∀ r : Fin 38, 9 ≤ r.val → y₁.regs r = x₁.regs r := by
  obtain ⟨y₁, hex, hres, hfr⟩ := hop
  obtain ⟨hyc, hym, hfr'⟩ := signedOp_ctx_frame hx₁_ctx hfr
  exact ⟨y₁, hex, hyc, hym.trans hx₁_mem, hres, hfr'⟩

private theorem exec_signedSub_ctx_3set {inst : CostFlowInstance} {w : ℕ}
    (hw : Fits w inst.wordBound) {x : Data 38} (hx : CtxInv inst x)
    {r₁ r₂ r₃ : Fin 38} (hr₁ : r₁.val < 9 ∨ 23 ≤ r₁.val) (hr₂ : r₂.val < 9 ∨ 23 ≤ r₂.val)
    (hr₃ : r₃.val < 9 ∨ 23 ≤ r₃.val) {v₁ v₂ v₃ : ℕ} {a b : ℤ}
    (ha : GenericRAM.Signed.Fits (w - 2) a) (hb : GenericRAM.Signed.Fits (w - 2) b)
    (x₁ : Data 38) (hx₁ : x₁ = ((x.set r₁ v₁).set r₂ v₂).set r₃ v₃)
    (hl : x₁.regs Signed.left = Signed.encode a) (hr : x₁.regs Signed.right = Signed.encode b) :
    ∃ y₁, ExecWithin w Signed.subtract x₁ y₁ 17 ∧ CtxInv inst y₁ ∧ y₁.mem = x.mem ∧
      y₁.regs Signed.result = Signed.encode (a - b) ∧
      ∀ r : Fin 38, 9 ≤ r.val → y₁.regs r = x₁.regs r :=
  exec_signedOp_with_ctx (x₀ := x) (hx₁ ▸ ((hx.set hr₁ _).set hr₂ _).set hr₃ _)
    (by rw [hx₁]; rfl) (exec_signedSub_w hw ha hb x₁ hl hr)

private theorem fits_arc_addrs (inst : CostFlowInstance) {N : ℕ} {M : CostNetwork (Fin N) ℤ}
    {w : ℕ} (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M) (a b : Fin N) :
    Fits w (a.val * N) ∧ Fits w (a.val * N + b.val) ∧
    Fits w (capAddr inst.n + (a.val * N + b.val)) ∧
    Fits w (scCostAddr inst.n + (a.val * N + b.val)) ∧
    Fits w (flowAddr inst.n + (a.val * N + b.val)) ∧
    Fits w (piAddr inst.n + a.val) ∧ Fits w (piAddr inst.n + b.val) := by
  have hN1 := hctx.hN_le; have ha := a.isLt; have hb := b.isLt
  exact ⟨fits_addr hw (by nlinarith), fits_addr hw (by nlinarith),
    fits_addr hw (by unfold capAddr; nlinarith),
    fits_addr hw (by unfold scCostAddr capAddr; nlinarith),
    fits_addr hw (by unfold flowAddr scCostAddr capAddr; nlinarith),
    fits_addr hw (by unfold piAddr exAddr flowAddr scCostAddr capAddr; nlinarith),
    fits_addr hw (by unfold piAddr exAddr flowAddr scCostAddr capAddr; nlinarith)⟩

private theorem exec_signedSub_pi_mod2 (inst : CostFlowInstance) {w : ℕ}
    (hw : Fits w inst.wordBound) {x₁ : Data 38} (hx₁ : CtxInv inst x₁)
    {v : ℕ} (hv : x₁.regs rV = v) (hf_piv : Fits w (piAddr inst.n + v))
    {r1 pv : ℤ} (hr1_sf : GenericRAM.Signed.Fits (w - 2) r1)
    (hpv_sf : GenericRAM.Signed.Fits (w - 2) pv)
    (hres : x₁.regs Signed.result = Signed.encode r1)
    (hpv_m : x₁.mem (piAddr inst.n + v) = Signed.encode pv) :
    ∃ y, ExecWithin w ram[
        left ← result; rAddr ← basePi + rV; right ← *rAddr;
        ⟪Signed.subtract⟫; rEx ← result % cTwo
      ] x₁ y 21 ∧
      CtxInv inst y ∧ y.mem = x₁.mem ∧
      (∀ r : Fin 38, 9 ≤ r.val → r ≠ rAddr → r ≠ rEx → y.regs r = x₁.regs r) ∧
      y.regs Signed.result = Signed.encode (r1 - pv) ∧
      y.regs rEx = if r1 - pv < 0 then 1 else 0 := by
  refine WP.exists_execWithin ?_
  wram_exec [hres, hx₁.hbasePi, hv, hpv_m, hf_piv]
  refine WP.name fun x₂ hx₂ => ?_
  obtain ⟨y₂, hy₂_ex, hy₂_ctx, hy₂_mem, hy₂_res, hf₂⟩ := exec_signedSub_ctx_3set hw hx₁
    (by decide) (by decide) (by decide) hr1_sf hpv_sf x₂ hx₂
    (by rw [hx₂]; wram_simp) (by rw [hx₂]; wram_simp)
  have hf_mod : Fits w (if r1 - pv < 0 then 1 else 0) := by
    split_ifs <;> exact fits_addr hw (by omega)
  refine WP.of_execWithin hy₂_ex ?_
  wram_exec [hy₂_res, hy₂_ctx.hcTwo, Signed.encode_mod_two, hf_mod]
  refine ⟨hy₂_ctx.set (by decide) _, hy₂_mem, fun r hr hneA hneE => ?_, by wram_simp [hy₂_res],
    by wram_simp⟩
  rw [Data.set_regs_of_ne hneE, hf₂ r hr, hx₂]
  rw [Data.set_regs_of_ne (reg_ne_of_ge_9 hr (by decide)), Data.set_regs_of_ne hneA,
    Data.set_regs_of_ne (reg_ne_of_ge_9 hr (by decide))]

private theorem curAddr_fits_ge (inst : CostFlowInstance) {N : ℕ} {M : CostNetwork (Fin N) ℤ}
    {w : ℕ} (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M) (u : Fin N) :
    Fits w (curAddr inst.n + u.val) ∧ capAddr inst.n ≤ curAddr inst.n + u.val := by
  have hN1 := hctx.hN_le; have hu := u.isLt
  exact ⟨fits_addr hw (by unfold curAddr piAddr exAddr flowAddr scCostAddr capAddr; nlinarith),
    by unfold curAddr piAddr exAddr flowAddr scCostAddr; omega⟩

private theorem signed_fits_of_scaling_cost {inst : CostFlowInstance} {N : ℕ}
    {M : CostNetwork (Fin N) ℤ} {w : ℕ} (hw : Fits w inst.wordBound)
    (hctx : ScalingCtx inst N M) {z : ℤ}
    (hz : z.natAbs ≤ 6 * N * maxScaledCost M + maxScaledCost M) :
    GenericRAM.Signed.Fits (w - 2) z :=
  signed_fits_cost_bound hw hctx.hn_pos (hz.trans (hctx.hpi_bound _ le_rfl))

private theorem signed_fits_arc_rc_parts {inst : CostFlowInstance} {N : ℕ}
    {M : CostNetwork (Fin N) ℤ} {w : ℕ} (hw : Fits w inst.wordBound)
    (hctx : ScalingCtx inst N M) {π : Fin N → ℤ}
    (hpi_abs : ∀ z, (π z).natAbs ≤ 6 * N * maxScaledCost M) (a b u v : Fin N) :
    GenericRAM.Signed.Fits (w - 2) ((scaledNetwork M).cost a b) ∧
    GenericRAM.Signed.Fits (w - 2) (π u) ∧
    GenericRAM.Signed.Fits (w - 2) ((scaledNetwork M).cost a b + π u) ∧
    GenericRAM.Signed.Fits (w - 2) (π u - (scaledNetwork M).cost a b) ∧
    GenericRAM.Signed.Fits (w - 2) (π v) := by
  have hc := scaledCost_natAbs_le_maxScaledCost M a b
  have hpu := hpi_abs u; have hpv := hpi_abs v
  exact ⟨signed_fits_of_scaling_cost hw hctx (hc.trans (by omega)),
    signed_fits_of_scaling_cost hw hctx (hpu.trans (by omega)),
    signed_fits_of_scaling_cost hw hctx
      ((Int.natAbs_add_le _ _).trans (by omega)),
    signed_fits_of_scaling_cost hw hctx
      ((Int.natAbs_sub_le _ _).trans (by omega)),
    signed_fits_of_scaling_cost hw hctx (hpv.trans (by omega))⟩

private theorem satInitLoop_spec (inst : CostFlowInstance) {N : ℕ} (M : CostNetwork (Fin N) ℤ)
    {w : ℕ} (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f₀ : (scaledNetwork M).Flow} {π₀ : Fin N → ℤ} {x : Data 38}
    (hx : CtxInv inst x) (hrN : x.regs rN = N) (hrTwoN : x.regs rTwoN = 2 * N)
    (_hrEps : x.regs rEps = x.regs rEps) (hrIdx : x.regs rIdx = 0)
    (hrep : WorkRep inst.n N M ⟨f₀.toFun, f₀.le_cap⟩ x.mem)
    (hpi : ∀ v : Fin N, x.mem (piAddr inst.n + v.val) = Signed.encode (π₀ v)) :
    ∃ y, ExecWithin w (Code.loop (.lt rIdx rN) satInitBody) x y (9 * N + 2) ∧
      CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = 2 * N ∧
      y.regs rEps = x.regs rEps ∧ y.regs rEpsEnc = x.regs rEpsEnc ∧
      RefineMemRep inst.n N M (ofFlow f₀) π₀ (fun _ => 0) (List.finRange N) y.mem := by
  have hN1 := hctx.hN_le
  let P (k : ℕ) (s : Data 38) : Prop :=
    CtxInv inst s ∧ s.regs rN = N ∧ s.regs rTwoN = 2 * N ∧
    s.regs rEps = x.regs rEps ∧ s.regs rEpsEnc = x.regs rEpsEnc ∧
    WorkRep inst.n N M ⟨f₀.toFun, f₀.le_cap⟩ s.mem ∧
    (∀ v : Fin N, s.mem (piAddr inst.n + v.val) = Signed.encode (π₀ v)) ∧
    ∀ i < k, s.mem (exAddr inst.n + i) = 0 ∧ s.mem (curAddr inst.n + i) = 0 ∧
      s.mem (ordAddr inst.n + i) = i
  obtain ⟨y, hy_ex, hyc, hyn, hy2n, hye, hyee, hyrep, hypi, hym⟩ :=
    exec_loop_count_zero w satInitBody rIdx 7 P (fun s _ hs => hs.2.1)
    (fun k s hlt hk ⟨hsc, hsn, hs2n, hse, hsee, hsrep, hspi, hsm⟩ => by
      refine WP.exists_execWithin ?_
      wram_exec [satInitBody, hk, hsc.hbaseEx, hsc.hbaseCur, hsc.hbaseOrd, hsc.hcZero, hsc.hcOne,
        fits_exAddr_add hw (by omega : k ≤ _), fits_curAddr_add hw (by omega : k ≤ _),
        fits_ordAddr_add hw (by omega : k ≤ _), fits_addr hw (by nlinarith : k + 1 ≤ _)]
      refine ⟨⟨((((((hsc.set (by decide) _).write_ge
            ((capAddr_le_ex inst.n).trans (Nat.le_add_right _ _)) _).set (by decide) _).write_ge
            ((capAddr_le_cur inst.n).trans (Nat.le_add_right _ _)) _).set (by decide) _).write_ge
            ((capAddr_le_ord inst.n).trans (Nat.le_add_right _ _)) _).set (by decide) _,
        by wram_simp [hsn], by wram_simp [hs2n], by wram_simp [hse], by wram_simp [hsee],
        hsrep.of_agree_lt_ex hN1 fun a ha => by
          rw [Data.set_mem, Data.write_mem_of_ne (by unfold ordAddr curAddr piAddr; omega),
            Data.set_mem, Data.write_mem_of_ne (by unfold curAddr piAddr; omega),
            Data.set_mem, Data.write_mem_of_ne (by omega), Data.set_mem],
        fun v => by
          have hv := v.isLt
          rw [Data.set_mem, Data.write_mem_of_ne (by unfold ordAddr curAddr; omega),
            Data.set_mem, Data.write_mem_of_ne (by unfold curAddr; omega),
            Data.set_mem, Data.write_mem_of_ne (by unfold piAddr; omega)]
          exact hspi v,
        fun i hi => by
          simpa only [Data.set_mem, Data.write_mem] using
            triple_write_step hlt (fun _ _ ha _ => ex_ne_cur (by omega))
              (fun _ _ ha _ => ex_ne_ord (by omega)) (fun _ _ ha _ => cur_ne_ord (by omega))
              hsm rfl rfl rfl i hi⟩, by wram_simp⟩)
    hrIdx ⟨hx, hrN, hrTwoN, rfl, rfl, hrep, hpi, fun _ h => by omega⟩
  refine ⟨y, hy_ex.mono (by omega), hyc, hyn, hy2n, hye, hyee,
    ⟨hyrep.hcap, hyrep.hcost, hyrep.hflow, fun v => ?_, hypi, fun v => (hym v.val v.isLt).2.1,
      fun i hi v hget => ?_⟩⟩
  · have hex0 : (ofFlow f₀).excess v = 0 := by
      have hbal := f₀.balance_eq v
      change (scaledNetwork M).balance v + (∑ u : Fin N, (f₀ u v : ℤ)) -
        (∑ w : Fin N, (f₀ v w : ℤ)) = 0
      omega
    rw [hex0]; exact (hym v.val v.isLt).1
  · rw [List.getElem?_eq_getElem (by simp [hi]), List.getElem_finRange, Option.some.injEq] at hget
    rw [← hget]; exact (hym i hi).2.2

/-- Update pseudoflow `f` at a single ordered pair `(u, v)` to `val ≤ M.cap u v`. -/
private def setArcFlow {N : ℕ} {M : CostNetwork (Fin N) ℤ} (f : Pseudoflow M)
    (u v : Fin N) (val : ℕ) (hval : val ≤ M.cap u v) : Pseudoflow M where
  toFun x y := if x = u ∧ y = v then val else f.toFun x y
  le_cap x y := by
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩; exact hval
    · exact f.le_cap x y

private theorem setArcFlow_excess {N : ℕ} {M : CostNetwork (Fin N) ℤ} (f : Pseudoflow M)
    (u v : Fin N) (val : ℕ) (hval : val ≤ M.cap u v) (x : Fin N) :
    (setArcFlow f u v val hval).excess x =
      f.excess x + (if x = v then (val : ℤ) - (f.toFun u v : ℤ) else 0) -
        (if x = u then (val : ℤ) - (f.toFun u v : ℤ) else 0) := by
  have hcoe : ∀ a b : Fin N, ((setArcFlow f u v val hval).toFun a b : ℤ) =
      (f.toFun a b : ℤ) + (if a = u ∧ b = v then (val : ℤ) - (f.toFun u v : ℤ) else 0) :=
    fun a b => by
    unfold setArcFlow; dsimp only; split_ifs with h
    · rcases h with ⟨rfl, rfl⟩; omega
    · omega
  unfold Pseudoflow.excess
  simp only [hcoe, Finset.sum_add_distrib, sum_ite_and_fin_left, sum_ite_and_fin_right]
  omega

private theorem satCellCalc_spec (inst : CostFlowInstance) {N : ℕ} (M : CostNetwork (Fin N) ℤ)
    {w : ℕ} (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (hpi_abs : ∀ z, (π z).natAbs ≤ 6 * N * maxScaledCost M)
    (u v : Fin N) {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M f π cur ord x.mem)
    (hrN : x.regs rN = N) (hrU : x.regs rU = u.val) (hrV : x.regs rV = v.val) :
    let rc := reducedCost (scaledNetwork M) π u v
    ∃ y, ExecWithin w satCellCalc x y 44 ∧
      CtxInv inst y ∧ y.mem = x.mem ∧
      y.regs rN = N ∧ y.regs rTwoN = x.regs rTwoN ∧ y.regs rEps = x.regs rEps ∧
      y.regs rEpsEnc = x.regs rEpsEnc ∧ y.regs rU = u.val ∧ y.regs rV = v.val ∧
      y.regs rIdx = u.val * N + v.val ∧
      y.regs Signed.result = Signed.encode rc ∧
      y.regs rEx = if rc < 0 then 1 else 0 := by
  obtain ⟨hf1, hf2, -, hf3, -, hf4, hf5⟩ := fits_arc_addrs inst hw hctx u v
  have hmc := hrep.hcost u v
  have hpu := hrep.hpi u
  have hpv := hrep.hpi v
  obtain ⟨hc_sf, hpu_sf, hsum_sf, -, hpv_sf⟩ := signed_fits_arc_rc_parts hw hctx hpi_abs u v u v
  refine WP.exists_execWithin ?_
  wram_exec [satCellCalc, hrU, hrN, hrV, hx.hbaseScCost, hmc, hx.hbasePi, hpu,
    hf1, hf2, hf3, hf4]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨y₁, hy₁_ex, hy₁_ctx, hy₁_mem, hy₁_res, hf₁⟩ := exec_signedOp_with_ctx
    (x₀ := x)
    (hx₁ ▸ (((((hx.set (by decide) _).set (by decide) _).set (by decide) _).set
      (by decide) _).set (by decide) _).set (by decide) _)
    (by rw [hx₁]; rfl)
    (exec_signedAdd_w hw hc_sf hpu_sf x₁ (by rw [hx₁]; wram_simp) (by rw [hx₁]; wram_simp))
  have hy₁_v : y₁.regs rV = v.val := by rw [hf₁ rV (by decide), hx₁]; wram_simp [hrV]
  obtain ⟨y₂, hy₂_ex, hy₂_ctx, hy₂_mem, hfr₂, hy₂_res, hy₂_exr⟩ :=
    exec_signedSub_pi_mod2 inst hw hy₁_ctx hy₁_v hf5 hsum_sf hpv_sf hy₁_res (hy₁_mem ▸ hpv)
  have hkeep : ∀ r : Fin 38, 9 ≤ r.val → r ≠ rAddr → r ≠ rEx → y₂.regs r = x₁.regs r :=
    fun r hr h1 h2 => (hfr₂ r hr h1 h2).trans (hf₁ r hr)
  refine WP.of_execWithin hy₁_ex (WP.of_execWithin hy₂_ex ⟨by omega, ?_⟩)
  refine ⟨hy₂_ctx, hy₂_mem.trans hy₁_mem, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hy₂_res, hy₂_exr⟩
  · rw [hkeep rN (by decide) (by decide) (by decide), hx₁]
    wram_simp [hrN]
  · rw [hkeep rTwoN (by decide) (by decide) (by decide), hx₁]
    wram_simp
  · rw [hkeep rEps (by decide) (by decide) (by decide), hx₁]
    wram_simp
  · rw [hkeep rEpsEnc (by decide) (by decide) (by decide), hx₁]
    wram_simp
  · rw [hkeep rU (by decide) (by decide) (by decide), hx₁]
    wram_simp [hrU]
  · rw [hfr₂ rV (by decide) (by decide) (by decide), hy₁_v]
  · rw [hkeep rIdx (by decide) (by decide) (by decide), hx₁]
    wram_simp

/-- Single-vertex signed update of `baseEx[rVtx]` by `±δ` using `op` (`Signed.add`/`subtract`). -/
private theorem exec_exCellSignedOp (inst : CostFlowInstance) {w k : ℕ}
    {rVtx : Fin 38} {vIdx δ : ℕ} {exv res : ℤ}
    {op : Code .standard 38} {x : Data 38} (hx : CtxInv inst x)
    (hv : x.regs rVtx = vIdx) (hdel : x.regs rDelta = δ)
    (hmem : x.mem (exAddr inst.n + vIdx) = Signed.encode exv)
    (hf_ex : Fits w (exAddr inst.n + vIdx)) (hf_2d : Fits w (δ + δ))
    (hop : ∀ s, s.regs Signed.left = Signed.encode exv →
      s.regs Signed.right = Signed.encode (δ : ℤ) →
      ∃ t, ExecWithin w op s t k ∧ t.regs Signed.result = Signed.encode res ∧ Signed.Frame s t) :
    ∃ y, ExecWithin w (exUpdateCode rVtx op) x y (k + 4) ∧
      CtxInv inst y ∧
      (∀ r : Fin 38, 9 ≤ r.val → r ≠ rAddr → y.regs r = x.regs r) ∧
      y.mem = Function.update x.mem (exAddr inst.n + vIdx) (Signed.encode res) := by
  have h2d_enc : δ + δ = Signed.encode (δ : ℤ) := by
    unfold Signed.encode
    rw [ite_eq_right (by omega : ¬ ((δ : ℤ) < 0)), Int.natAbs_natCast]
    omega
  refine WP.exists_execWithin ?_
  wram_exec [exUpdateCode, hx.hbaseEx, hv, hmem, hdel, hf_ex, hf_2d]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨y₁, hy₁_ex, hy₁_ctx, hy₁_mem, hy₁_res, hf₁⟩ := exec_signedOp_with_ctx
    (x₀ := x) (hx₁ ▸ ((hx.set (by decide) _).set (by decide) _).set (by decide) _)
    (by rw [hx₁]; rfl)
    (hop x₁ (by rw [hx₁]; wram_simp) (by rw [hx₁]; wram_simp [h2d_enc]))
  have hy₁_addr : y₁.regs rAddr = exAddr inst.n + vIdx := by
    rw [hf₁ rAddr (by decide), hx₁]
    wram_simp
  refine WP.of_execWithin hy₁_ex ?_
  wram_exec [hy₁_addr, hy₁_res]
  refine ⟨hy₁_ctx.write_ge ((capAddr_le_ex inst.n).trans (Nat.le_add_right _ _)) _,
    fun r hr hne => ?_, by rw [Data.write_mem, hy₁_mem]⟩
  have hl : r ≠ Signed.left := reg_ne_of_ge_9 hr (by decide)
  have hrg : r ≠ Signed.right := reg_ne_of_ge_9 hr (by decide)
  rw [Data.write_regs, hf₁ r hr, hx₁, Data.set_regs_of_ne hrg, Data.set_regs_of_ne hl,
    Data.set_regs_of_ne hne]

/-- Helper: updating `baseEx` at `u` and `v` (`u ≠ v`) by signed deltas `-δ` and `+δ` (or `+δ`
and `-δ`) preserves `RefineMemRep` for `setArcFlow`. -/
private theorem satCellExUpdate_spec (inst : CostFlowInstance) {N : ℕ} (M : CostNetwork (Fin N) ℤ)
    {w : ℕ} (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (u v : Fin N) (huv : u ≠ v) (val : ℕ) (hval : val ≤ (scaledNetwork M).cap u v)
    (δ : ℕ) (hδ_bound : δ ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap)
    (isNeg : Bool)
    (hdiff : (val : ℤ) - (f.toFun u v : ℤ) = if isNeg then (δ : ℤ) else -(δ : ℤ))
    {x : Data 38} (hx : CtxInv inst x)
    (hrN : x.regs rN = N) (hrU : x.regs rU = u.val) (hrV : x.regs rV = v.val)
    (hrDel : x.regs rDelta = δ)
    (hcap : ∀ a b : Fin N, x.mem (capAddr inst.n + (a.val * N + b.val)) = M.cap a b)
    (hcost : ∀ a b : Fin N,
      x.mem (scCostAddr inst.n + (a.val * N + b.val)) =
        Signed.encode ((scaledNetwork M).cost a b))
    (hflow : ∀ a b : Fin N,
      x.mem (flowAddr inst.n + (a.val * N + b.val)) = (setArcFlow f u v val hval).toFun a b)
    (hex : ∀ z : Fin N, x.mem (exAddr inst.n + z.val) = Signed.encode (f.excess z))
    (hpi : ∀ z : Fin N, x.mem (piAddr inst.n + z.val) = Signed.encode (π z))
    (hcur : ∀ z : Fin N, x.mem (curAddr inst.n + z.val) = cur z)
    (hord : ∀ (i : ℕ) (_hi : i < N) (z : Fin N), ord[i]? = some z →
      x.mem (ordAddr inst.n + i) = z.val) :
    ∃ y, ExecWithin w (if isNeg then satCellNegEx else satCellPosEx) x y 46 ∧
      CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = x.regs rTwoN ∧
      y.regs rEps = x.regs rEps ∧ y.regs rEpsEnc = x.regs rEpsEnc ∧
      y.regs rU = u.val ∧ y.regs rV = v.val ∧
      RefineMemRep inst.n N M (setArcFlow f u v val hval) π cur ord y.mem := by
  have hN1 := hctx.hN_le
  have hf_exu : Fits w (exAddr inst.n + u.val) := fits_exAddr_add hw (by have := u.isLt; omega)
  have hf_exv : Fits w (exAddr inst.n + v.val) := fits_exAddr_add hw (by have := v.isLt; omega)
  have hf_2d : Fits w (δ + δ) := fits_val_of_ex_bound hw (by nlinarith)
  have hexu_sf : GenericRAM.Signed.Fits (w - 2) (f.excess u) :=
    signed_fits_ex_bound hw (hctx.hex_bound f u)
  have hexv_sf : GenericRAM.Signed.Fits (w - 2) (f.excess v) :=
    signed_fits_ex_bound hw (hctx.hex_bound f v)
  have hd_sf : GenericRAM.Signed.Fits (w - 2) (δ : ℤ) :=
    signed_fits_ex_bound hw (by simpa using hδ_bound)
  have huv_val : u.val ≠ v.val := fun h => huv (Fin.ext h)
  have hexec_pair : ∀ (op1 op2 : Code .standard 38) (k1 k2 : ℕ) (hk : k1 + k2 ≤ 32) (r1 r2 : ℤ)
      (h1 : ∀ s, s.regs Signed.left = Signed.encode (f.excess u) →
        s.regs Signed.right = Signed.encode (δ : ℤ) →
        ∃ t, ExecWithin w op1 s t k1 ∧ t.regs Signed.result = Signed.encode r1 ∧ Signed.Frame s t)
      (h2 : ∀ s, s.regs Signed.left = Signed.encode (f.excess v) →
        s.regs Signed.right = Signed.encode (δ : ℤ) →
        ∃ t, ExecWithin w op2 s t k2 ∧ t.regs Signed.result = Signed.encode r2 ∧ Signed.Frame s t)
      (hr1 : r1 = f.excess u - (if isNeg then (δ : ℤ) else -(δ : ℤ)))
      (hr2 : r2 = f.excess v + (if isNeg then (δ : ℤ) else -(δ : ℤ))),
      ∃ y, ExecWithin w ((exUpdateCode rU op1).seq (exUpdateCode rV op2)) x y 46 ∧
        CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = x.regs rTwoN ∧
        y.regs rEps = x.regs rEps ∧ y.regs rEpsEnc = x.regs rEpsEnc ∧
        y.regs rU = u.val ∧ y.regs rV = v.val ∧
        RefineMemRep inst.n N M (setArcFlow f u v val hval) π cur ord y.mem := by
    intro op1 op2 k1 k2 hk r1 r2 h1 h2 hr1 hr2
    obtain ⟨y₁, hy₁_ex, hy₁_ctx, hf₁, hy₁_mem⟩ :=
      exec_exCellSignedOp inst (rVtx := rU) hx hrU hrDel (hex u) hf_exu hf_2d h1
    have hy₁_memv : y₁.mem (exAddr inst.n + v.val) = Signed.encode (f.excess v) := by
      rw [hy₁_mem, Function.update_of_ne (by omega), hex v]
    obtain ⟨y₂, hy₂_ex, hy₂_ctx, hf₂, hy₂_mem⟩ :=
      exec_exCellSignedOp inst (rVtx := rV) hy₁_ctx
        ((hf₁ rV (by decide) (by decide)).trans hrV)
        ((hf₁ rDelta (by decide) (by decide)).trans hrDel) hy₁_memv hf_exv hf_2d h2
    have hreg : ∀ r : Fin 38, 9 ≤ r.val → r ≠ rAddr → y₂.regs r = x.regs r :=
      fun r hr hne => (hf₂ r hr hne).trans (hf₁ r hr hne)
    have hmout : ∀ a, a < exAddr inst.n ∨ piAddr inst.n ≤ a → y₂.mem a = x.mem a := fun a ha => by
      have hu := u.isLt
      have hv := v.isLt
      unfold piAddr at ha
      rw [hy₂_mem, Function.update_of_ne (by rcases ha with h | h <;> omega), hy₁_mem,
        Function.update_of_ne (by rcases ha with h | h <;> omega)]
    have hwrep : WorkRep inst.n N M
        ⟨(setArcFlow f u v val hval).toFun, (setArcFlow f u v val hval).le_cap⟩ y₂.mem :=
      WorkRep.of_agree_lt_ex ⟨hcap, hcost, hflow⟩ hN1 fun a ha => hmout a (Or.inl ha)
    refine ⟨y₂, (hy₁_ex.seq hy₂_ex).mono (by omega), hy₂_ctx,
      (hreg rN (by decide) (by decide)).trans hrN, hreg rTwoN (by decide) (by decide),
      hreg rEps (by decide) (by decide), hreg rEpsEnc (by decide) (by decide),
      (hreg rU (by decide) (by decide)).trans hrU, (hreg rV (by decide) (by decide)).trans hrV,
      ⟨hwrep.hcap, hwrep.hcost, hwrep.hflow, fun z => ?_,
        fun z => by rw [hmout _ (Or.inr (by omega))]; exact hpi z,
        fun z => by rw [hmout _ (Or.inr (by unfold curAddr; omega))]; exact hcur z,
        fun i hi z hget => by
          rw [hmout _ (Or.inr (by unfold ordAddr curAddr; omega))]
          exact hord i hi z hget⟩⟩
    rw [setArcFlow_excess f u v val hval z, hdiff, hy₂_mem]
    by_cases hzv : z = v
    · subst hzv
      simp [Function.update_self, huv.symm, hr2]
    · rw [Function.update_of_ne (fun h => hzv (Fin.ext (by omega))), hy₁_mem]
      by_cases hzu : z = u
      · subst hzu
        simp [Function.update_self, hzv, hr1]
      · rw [Function.update_of_ne (fun h => hzu (Fin.ext (by omega))), hex z]
        simp [hzv, hzu]
  cases isNeg
  · exact hexec_pair Signed.add Signed.subtract 15 17 (by decide) (f.excess u + δ) (f.excess v - δ)
      (exec_signedAdd_w hw hexu_sf hd_sf) (exec_signedSub_w hw hexv_sf hd_sf)
      (by simp [sub_neg_eq_add]) (by simp [sub_eq_add_neg])
  · exact hexec_pair Signed.subtract Signed.add 17 15 (by decide) (f.excess u - δ) (f.excess v + δ)
      (exec_signedSub_w hw hexu_sf hd_sf) (exec_signedAdd_w hw hexv_sf hd_sf) rfl rfl

private def satUpdateArc {N : ℕ} (M : CostNetwork (Fin N) ℤ) (π : Fin N → ℤ)
    (f : Pseudoflow (scaledNetwork M)) (u v : Fin N) : Pseudoflow (scaledNetwork M) :=
  let rc := reducedCost (scaledNetwork M) π u v
  if rc < 0 then setArcFlow f u v ((scaledNetwork M).cap u v) le_rfl
  else if 0 < rc then setArcFlow f u v 0 (Nat.zero_le _)
  else f

private theorem satCellWriteFlow_aux (inst : CostFlowInstance) {N : ℕ} (M : CostNetwork (Fin N) ℤ)
    (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (u v : Fin N) {m0 : ℕ → ℕ} (hrep : RefineMemRep inst.n N M f π cur ord m0)
    (val : ℕ) (hval : val ≤ (scaledNetwork M).cap u v) :
    let m := Function.update m0 (flowAddr inst.n + (u.val * N + v.val)) val
    (∀ a b : Fin N, m (capAddr inst.n + (a.val * N + b.val)) = M.cap a b) ∧
    (∀ a b : Fin N, m (scCostAddr inst.n + (a.val * N + b.val)) =
      Signed.encode ((scaledNetwork M).cost a b)) ∧
    (∀ a b : Fin N, m (flowAddr inst.n + (a.val * N + b.val)) =
      (setArcFlow f u v val hval).toFun a b) ∧
    (∀ z : Fin N, m (exAddr inst.n + z.val) = Signed.encode (f.excess z)) ∧
    (∀ z : Fin N, m (piAddr inst.n + z.val) = Signed.encode (π z)) ∧
    (∀ z : Fin N, m (curAddr inst.n + z.val) = cur z) ∧
    (∀ (i : ℕ) (_hi : i < N) (z : Fin N), ord[i]? = some z → m (ordAddr inst.n + i) = z.val) := by
  have hN1 := hctx.hN_le
  have hlt_uv := List.mul_add_lt_sq u.isLt v.isLt
  have hsq : N * N ≤ (inst.n + 1) * (inst.n + 1) := Nat.mul_le_mul hN1 hN1
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_, fun z => ?_, fun z => ?_, fun z => ?_,
    fun i hi z hget => ?_⟩
  · have := List.mul_add_lt_sq a.isLt b.isLt
    rw [Function.update_of_ne (by unfold flowAddr scCostAddr; omega)]; exact hrep.hcap a b
  · have := List.mul_add_lt_sq a.isLt b.isLt
    rw [Function.update_of_ne (by unfold flowAddr; omega)]; exact hrep.hcost a b
  · unfold setArcFlow; dsimp only
    by_cases heq : a = u ∧ b = v
    · rcases heq with ⟨rfl, rfl⟩; simp
    · have hne : a.val * N + b.val ≠ u.val * N + v.val := fun h => heq (List.fin_mul_add_inj.mp h)
      rw [Function.update_of_ne (by omega), ite_eq_right heq]; exact hrep.hflow a b
  · rw [Function.update_of_ne (by unfold exAddr; omega)]; exact hrep.hex z
  · rw [Function.update_of_ne (by unfold piAddr exAddr; omega)]; exact hrep.hpi z
  · rw [Function.update_of_ne (by unfold curAddr piAddr exAddr; omega)]; exact hrep.hcur z
  · rw [Function.update_of_ne (by unfold ordAddr curAddr piAddr exAddr; omega)]
    exact hrep.hord i hi z hget

private theorem satCellBranch_spec (inst : CostFlowInstance) {N : ℕ} (M : CostNetwork (Fin N) ℤ)
    {w : ℕ} (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (u v : Fin N) (val : ℕ) (hval : val ≤ (scaledNetwork M).cap u v)
    (δ : ℕ) (hδ_bound : δ ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap) (isNeg : Bool)
    (hdiff : (val : ℤ) - (f.toFun u v : ℤ) = if isNeg then (δ : ℤ) else -(δ : ℤ))
    {x₁ x₂ : Data 38} (hrep : RefineMemRep inst.n N M f π cur ord x₁.mem)
    (hx₂_c : CtxInv inst x₂) (hx₂_n : x₂.regs rN = N) (hx₂_2n : x₂.regs rTwoN = x₁.regs rTwoN)
    (hx₂_e : x₂.regs rEps = x₁.regs rEps) (hx₂_ee : x₂.regs rEpsEnc = x₁.regs rEpsEnc)
    (hx₂_u : x₂.regs rU = u.val) (hx₂_v : x₂.regs rV = v.val) (hx₂_del : x₂.regs rDelta = δ)
    (hx₂_mem : x₂.mem = Function.update x₁.mem (flowAddr inst.n + (u.val * N + v.val)) val) :
    ∃ y, ExecWithin w
        (Code.branch (.eq rU rV) (ram[ rDelta ← rDelta ])
          (if isNeg then satCellNegEx else satCellPosEx)) x₂ y 48 ∧
      CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = x₁.regs rTwoN ∧
      y.regs rEps = x₁.regs rEps ∧ y.regs rEpsEnc = x₁.regs rEpsEnc ∧
      y.regs rU = u.val ∧ y.regs rV = v.val ∧
      RefineMemRep inst.n N M (setArcFlow f u v val hval) π cur ord y.mem := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := satCellWriteFlow_aux inst M hctx u v hrep val hval
  rw [← hx₂_mem] at h1 h2 h3 h4 h5 h6 h7
  by_cases huv : u = v
  · subst huv
    refine ⟨x₂.set rDelta (x₂.regs rDelta),
      (ExecWithin.branch_pos (cond := .eq rU rV) (by simp [Cond.holds_eq, hx₂_u, hx₂_v])
        (ExecWithin.copy (d := rDelta) (s := rDelta))).mono (by omega),
      hx₂_c.set (by decide) _, by wram_simp [hx₂_n], by wram_simp [hx₂_2n],
      by wram_simp [hx₂_e], by wram_simp [hx₂_ee], by wram_simp [hx₂_u], by wram_simp [hx₂_v],
      ⟨h1, h2, h3, fun z => ?_, h5, h6, h7⟩⟩
    rw [Data.set_mem, h4 z, setArcFlow_excess]; simp only [add_sub_cancel_right]
  · obtain ⟨y, hy_ex, hy_c, hy_n, hy_2n, hy_e, hy_ee, hy_u, hy_v, hy_rep⟩ :=
      satCellExUpdate_spec inst M hw hctx u v huv val hval δ hδ_bound isNeg hdiff
        hx₂_c hx₂_n hx₂_u hx₂_v hx₂_del h1 h2 h3 h4 h5 h6 h7
    refine ⟨y, (ExecWithin.branch_neg (cond := .eq rU rV)
        (by simp only [Cond.holds_eq, hx₂_u, hx₂_v]; exact fun h => huv (Fin.ext h)) hy_ex).mono
        (by omega),
      hy_c, hy_n, hy_2n.trans hx₂_2n, hy_e.trans hx₂_e, hy_ee.trans hx₂_ee, hy_u, hy_v, hy_rep⟩

private theorem satCellNeg_spec (inst : CostFlowInstance) {N : ℕ} (M : CostNetwork (Fin N) ℤ)
    {w : ℕ} (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (u v : Fin N) {x₁ : Data 38} (hx₁_c : CtxInv inst x₁)
    (hrep : RefineMemRep inst.n N M f π cur ord x₁.mem)
    (hx₁_n : x₁.regs rN = N) (hx₁_u : x₁.regs rU = u.val)
    (hx₁_v : x₁.regs rV = v.val) (hx₁_idx : x₁.regs rIdx = u.val * N + v.val) :
    ∃ y, ExecWithin w satCellNeg x₁ y 56 ∧
      CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = x₁.regs rTwoN ∧
      y.regs rEps = x₁.regs rEps ∧ y.regs rEpsEnc = x₁.regs rEpsEnc ∧
      y.regs rU = u.val ∧ y.regs rV = v.val ∧
      RefineMemRep inst.n N M (setArcFlow f u v ((scaledNetwork M).cap u v) le_rfl)
        π cur ord y.mem := by
  obtain ⟨-, -, hf_cap, -, hf_fl, -, -⟩ := fits_arc_addrs inst hw hctx u v
  have hle_cap : f.toFun u v ≤ M.cap u v := f.le_cap u v
  have hcap_bound := hctx.hcap_bound u v
  have hf_sub : Fits w (M.cap u v - f.toFun u v) :=
    fits_val_of_ex_bound hw ((Nat.sub_le _ _).trans (by nlinarith))
  have hpre : ∃ x₂, ExecWithin w satCellNegPre x₁ x₂ 6 ∧
      CtxInv inst x₂ ∧ x₂.regs rN = N ∧ x₂.regs rTwoN = x₁.regs rTwoN ∧
      x₂.regs rEps = x₁.regs rEps ∧ x₂.regs rEpsEnc = x₁.regs rEpsEnc ∧
      x₂.regs rU = u.val ∧ x₂.regs rV = v.val ∧
      x₂.regs rDelta = M.cap u v - f.toFun u v ∧
      x₂.mem = Function.update x₁.mem (flowAddr inst.n + (u.val * N + v.val)) (M.cap u v) := by
    refine WP.exists_execWithin ?_
    wram_exec [satCellNegPre, hx₁_c.hbaseCap, hx₁_idx, hrep.hcap u v, hx₁_c.hbaseFlow,
      hrep.hflow u v, hf_cap, hf_fl, hf_sub]
    exact ⟨(((((hx₁_c.set (by decide) _).set (by decide) _).set (by decide) _).set
        (by decide) _).write_ge ((capAddr_le_flow inst.n).trans (Nat.le_add_right _ _)) _).set
        (by decide) _,
      by wram_simp [hx₁_n], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [hx₁_u], by wram_simp [hx₁_v], by wram_simp, rfl⟩
  obtain ⟨x₂, hx₂_ex, hx₂_c, hx₂_n, hx₂_2n, hx₂_e, hx₂_ee, hx₂_u, hx₂_v, hx₂_del, hx₂_mem⟩ := hpre
  obtain ⟨y, hy_ex, hy_rest⟩ := satCellBranch_spec inst M hw hctx u v ((scaledNetwork M).cap u v)
    le_rfl (M.cap u v - f.toFun u v) ((Nat.sub_le _ _).trans hcap_bound) true
    (by simp only [↓reduceIte, scaledNetwork]; omega) hrep hx₂_c hx₂_n hx₂_2n hx₂_e hx₂_ee
    hx₂_u hx₂_v hx₂_del hx₂_mem
  exact ⟨y, (hx₂_ex.seq (by simpa only [↓reduceIte] using hy_ex)).mono (by omega), hy_rest⟩

private theorem satCellPos_spec (inst : CostFlowInstance) {N : ℕ} (M : CostNetwork (Fin N) ℤ)
    {w : ℕ} (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (u v : Fin N) {x₁ : Data 38} (hx₁_c : CtxInv inst x₁)
    (hrep : RefineMemRep inst.n N M f π cur ord x₁.mem)
    (hx₁_n : x₁.regs rN = N) (hx₁_u : x₁.regs rU = u.val)
    (hx₁_v : x₁.regs rV = v.val) (hx₁_idx : x₁.regs rIdx = u.val * N + v.val) :
    ∃ y, ExecWithin w satCellPos x₁ y 54 ∧
      CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = x₁.regs rTwoN ∧
      y.regs rEps = x₁.regs rEps ∧ y.regs rEpsEnc = x₁.regs rEpsEnc ∧
      y.regs rU = u.val ∧ y.regs rV = v.val ∧
      RefineMemRep inst.n N M (setArcFlow f u v 0 (Nat.zero_le _)) π cur ord y.mem := by
  obtain ⟨-, -, -, -, hf_fl, -, -⟩ := fits_arc_addrs inst hw hctx u v
  have hpre : ∃ x₂, ExecWithin w satCellPosPre x₁ x₂ 3 ∧
      CtxInv inst x₂ ∧ x₂.regs rN = N ∧ x₂.regs rTwoN = x₁.regs rTwoN ∧
      x₂.regs rEps = x₁.regs rEps ∧ x₂.regs rEpsEnc = x₁.regs rEpsEnc ∧
      x₂.regs rU = u.val ∧ x₂.regs rV = v.val ∧ x₂.regs rDelta = f.toFun u v ∧
      x₂.mem = Function.update x₁.mem (flowAddr inst.n + (u.val * N + v.val)) 0 := by
    refine WP.exists_execWithin ?_
    wram_exec [satCellPosPre, hx₁_c.hbaseFlow, hx₁_idx, hrep.hflow u v, hx₁_c.hcZero, hf_fl]
    exact ⟨((hx₁_c.set (by decide) _).set (by decide) _).write_ge
        ((capAddr_le_flow inst.n).trans (Nat.le_add_right _ _)) _,
      by wram_simp [hx₁_n], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [hx₁_u], by wram_simp [hx₁_v], by wram_simp, rfl⟩
  obtain ⟨x₂, hx₂_ex, hx₂_c, hx₂_n, hx₂_2n, hx₂_e, hx₂_ee, hx₂_u, hx₂_v, hx₂_del, hx₂_mem⟩ := hpre
  obtain ⟨y, hy_ex, hy_rest⟩ := satCellBranch_spec inst M hw hctx u v 0 (Nat.zero_le _)
    (f.toFun u v) ((f.le_cap u v).trans (hctx.hcap_bound u v)) false
    (by simp only [Bool.false_eq_true, ↓reduceIte]; omega) hrep hx₂_c hx₂_n hx₂_2n hx₂_e hx₂_ee
    hx₂_u hx₂_v hx₂_del hx₂_mem
  exact ⟨y, (hx₂_ex.seq (by simpa only [Bool.false_eq_true, ↓reduceIte] using hy_ex)).mono
    (by omega), hy_rest⟩

private theorem satCellCode_spec (inst : CostFlowInstance) {N : ℕ} (M : CostNetwork (Fin N) ℤ)
    {w : ℕ} (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (hpi_abs : ∀ z, (π z).natAbs ≤ 6 * N * maxScaledCost M)
    (u v : Fin N) {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M f π cur ord x.mem)
    (hrN : x.regs rN = N) (hrU : x.regs rU = u.val) (hrV : x.regs rV = v.val) :
    ∃ y, ExecWithin w satCellCode x y 105 ∧
      CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = x.regs rTwoN ∧
      y.regs rEps = x.regs rEps ∧ y.regs rEpsEnc = x.regs rEpsEnc ∧
      y.regs rU = u.val ∧ y.regs rV = v.val ∧
      RefineMemRep inst.n N M (satUpdateArc M π f u v) π cur ord y.mem := by
  obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_mem, hx₁_n, hx₁_2n, hx₁_e, hx₁_ee, hx₁_u, hx₁_v, hx₁_idx,
    hx₁_res, hx₁_exr⟩ := satCellCalc_spec inst M hw hctx hpi_abs u v hx hrep hrN hrU hrV
  set rc := reducedCost (scaledNetwork M) π u v
  have hx₁_rep : RefineMemRep inst.n N M f π cur ord x₁.mem := hx₁_mem.symm ▸ hrep
  by_cases hneg : rc < 0
  · have hex1 : x₁.regs rEx = 1 := by simpa [hneg] using hx₁_exr
    obtain ⟨y, hy_ex, hy_c, hy_n, hy_2n, hy_e, hy_ee, hy_u, hy_v, hy_rep⟩ :=
      satCellNeg_spec inst M hw hctx u v hx₁_c hx₁_rep hx₁_n hx₁_u hx₁_v hx₁_idx
    have hbr := ExecWithin.branch_pos (cond := .eq rEx cOne)
      (neg := Code.branch (.lt cZero Signed.result) satCellPos (ram[ rEx ← rEx ]))
      (by simp [Cond.holds_eq, hex1, hx₁_c.hcOne]) hy_ex
    have hsat_eq : satUpdateArc M π f u v =
        setArcFlow f u v ((scaledNetwork M).cap u v) le_rfl := by
      unfold satUpdateArc; rw [ite_eq_left hneg]
    rw [hsat_eq]
    exact ⟨y, (hx₁_ex.seq hbr).mono (by omega), hy_c, hy_n, hy_2n.trans hx₁_2n,
      hy_e.trans hx₁_e, hy_ee.trans hx₁_ee, hy_u, hy_v, hy_rep⟩
  · have hex0 : x₁.regs rEx = 0 := by simpa [hneg] using hx₁_exr
    by_cases hpos : 0 < rc
    · have hres_pos : 0 < Signed.encode rc := by
        unfold Signed.encode
        have hne : rc ≠ 0 := by omega
        have hna : 1 ≤ rc.natAbs := Int.natAbs_pos.mpr hne
        rw [ite_eq_right hneg]; omega
      obtain ⟨y, hy_ex, hy_c, hy_n, hy_2n, hy_e, hy_ee, hy_u, hy_v, hy_rep⟩ :=
        satCellPos_spec inst M hw hctx u v hx₁_c hx₁_rep hx₁_n hx₁_u hx₁_v hx₁_idx
      have hbr2 := ExecWithin.branch_pos (cond := .lt cZero Signed.result)
        (neg := ram[ rEx ← rEx ])
        (by simp only [Cond.holds_lt, hx₁_c.hcZero, hx₁_res]; exact hres_pos) hy_ex
      have hbr1 := ExecWithin.branch_neg (cond := .eq rEx cOne) (pos := satCellNeg)
        (by simp [Cond.holds_eq, hex0, hx₁_c.hcOne]) hbr2
      have hsat_eq : satUpdateArc M π f u v = setArcFlow f u v 0 (Nat.zero_le _) := by
        unfold satUpdateArc; rw [ite_eq_right hneg, ite_eq_left hpos]
      rw [hsat_eq]
      exact ⟨y, (hx₁_ex.seq hbr1).mono (by omega), hy_c, hy_n, hy_2n.trans hx₁_2n,
        hy_e.trans hx₁_e, hy_ee.trans hx₁_ee, hy_u, hy_v, hy_rep⟩
    · have hrc0 : rc = 0 := by omega
      have hres0 : x₁.regs Signed.result = 0 := by rw [hx₁_res, hrc0]; rfl
      have hbr2 := ExecWithin.branch_neg (w := w) (x := x₁) (cond := .lt cZero Signed.result)
        (pos := satCellPos)
        (by simp only [Cond.holds_lt, hx₁_c.hcZero, hres0]; omega)
        (ExecWithin.copy (d := rEx) (s := rEx))
      have hbr1 := ExecWithin.branch_neg (cond := .eq rEx cOne) (pos := satCellNeg)
        (by simp [Cond.holds_eq, hex0, hx₁_c.hcOne]) hbr2
      have hsat_eq : satUpdateArc M π f u v = f := by
        unfold satUpdateArc; rw [ite_eq_right hneg, ite_eq_right hpos]
      rw [hsat_eq]
      exact ⟨x₁.set rEx (x₁.regs rEx), (hx₁_ex.seq hbr1).mono (by omega),
        hx₁_c.set (by decide) _, by wram_simp [hx₁_n], by wram_simp [hx₁_2n],
        by wram_simp [hx₁_e], by wram_simp [hx₁_ee], by wram_simp [hx₁_u], by wram_simp [hx₁_v],
        by rw [Data.set_mem, hx₁_mem]; exact hrep⟩

private theorem pseudoflow_ext {N : ℕ} {M : CostNetwork (Fin N) ℤ} {a b : Pseudoflow M}
    (h : a.toFun = b.toFun) : a = b := by
  cases a; cases b; congr

/-- Partial saturation pseudoflow: saturated on all pairs `(a, b)` lexicographically before
`(ku, kv)`. -/
private def satPrefix {N : ℕ} (M : CostNetwork (Fin N) ℤ) (π : Fin N → ℤ)
    (f₀ : Pseudoflow (scaledNetwork M)) (ku kv : ℕ) : Pseudoflow (scaledNetwork M) where
  toFun a b :=
    if a.val < ku ∨ (a.val = ku ∧ b.val < kv) then (saturateNeg (scaledNetwork M) f₀ π).toFun a b
    else f₀.toFun a b
  le_cap a b := by
    split_ifs
    · exact (saturateNeg (scaledNetwork M) f₀ π).le_cap a b
    · exact f₀.le_cap a b

private theorem satUpdateArc_satPrefix {N : ℕ} (M : CostNetwork (Fin N) ℤ) (π : Fin N → ℤ)
    (f₀ : Pseudoflow (scaledNetwork M)) {ku kv : ℕ} (hku : ku < N) (hkv : kv < N) :
    satUpdateArc M π (satPrefix M π f₀ ku kv) ⟨ku, hku⟩ ⟨kv, hkv⟩ =
      satPrefix M π f₀ ku (kv + 1) := by
  apply pseudoflow_ext
  funext a b
  by_cases heq : a = ⟨ku, hku⟩ ∧ b = ⟨kv, hkv⟩
  · rcases heq with ⟨rfl, rfl⟩
    unfold satUpdateArc
    dsimp only
    split_ifs with h1 h2
    · simp [setArcFlow, satPrefix, saturateNeg, h1]
    · simp [setArcFlow, satPrefix, saturateNeg, h1, h2]
    · simp [satPrefix, saturateNeg, h1, h2]
  · have hne : ¬ (a.val = ku ∧ b.val = kv) := fun ⟨h1, h2⟩ => heq ⟨Fin.ext h1, Fin.ext h2⟩
    have hiff : (a.val < ku ∨ a.val = ku ∧ b.val < kv) ↔
        (a.val < ku ∨ a.val = ku ∧ b.val < kv + 1) := by omega
    unfold satUpdateArc
    dsimp only
    split_ifs with h1 h2
    · simp only [setArcFlow, ite_eq_right heq, satPrefix, hiff]
    · simp only [setArcFlow, ite_eq_right heq, satPrefix, hiff]
    · simp only [satPrefix, hiff]

private theorem saturateCode_spec (inst : CostFlowInstance) {N : ℕ} (M : CostNetwork (Fin N) ℤ)
    {w : ℕ} (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f₀ : (scaledNetwork M).Flow} {π₀ : Fin N → ℤ}
    (hpi_abs : ∀ z, (π₀ z).natAbs ≤ 6 * N * maxScaledCost M)
    {x : Data 38} (hx : CtxInv inst x)
    (hrN : x.regs rN = N) (hrTwoN : x.regs rTwoN = 2 * N)
    (hrep : WorkRep inst.n N M ⟨f₀.toFun, f₀.le_cap⟩ x.mem)
    (hpi : ∀ v : Fin N, x.mem (piAddr inst.n + v.val) = Signed.encode (π₀ v)) :
    ∃ y, ExecWithin w saturateCode x y (108 * N * N + 16 * N + 8) ∧
      CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = 2 * N ∧
      y.regs rEps = x.regs rEps ∧ y.regs rEpsEnc = x.regs rEpsEnc ∧
      RefineMemRep inst.n N M (saturateNeg (scaledNetwork M) (ofFlow f₀) π₀)
        π₀ (fun _ => 0) (List.finRange N) y.mem := by
  have hN1 := hctx.hN_le
  have hidx0 := exec_zero_reg w hx rIdx
  obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_n, hx₁_2n, hx₁_e, hx₁_ee, hx₁_rep⟩ :=
    satInitLoop_spec inst M hw hctx (x := x.set rIdx 0) (hx.set (by decide) _)
      (by wram_simp [hrN]) (by wram_simp [hrTwoN]) rfl (by simp) hrep hpi
  simp only [Data.set_regs_of_ne (by decide : rEps ≠ rIdx),
    Data.set_regs_of_ne (by decide : rEpsEnc ≠ rIdx)] at hx₁_e hx₁_ee
  let OuterP (ku : ℕ) (s : Data 38) : Prop :=
    CtxInv inst s ∧ s.regs rN = N ∧ s.regs rTwoN = 2 * N ∧
    s.regs rEps = x.regs rEps ∧ s.regs rEpsEnc = x.regs rEpsEnc ∧
    RefineMemRep inst.n N M (satPrefix M π₀ (ofFlow f₀) ku 0) π₀ (fun _ => 0) (List.finRange N)
      s.mem
  have hu0 := exec_zero_reg w hx₁_c rU
  have hpref0 : satPrefix M π₀ (ofFlow f₀) 0 0 = ofFlow f₀ := by
    apply pseudoflow_ext
    funext a b
    simp [satPrefix]
  have hprefN : satPrefix M π₀ (ofFlow f₀) N 0 = saturateNeg (scaledNetwork M) (ofFlow f₀) π₀ := by
    apply pseudoflow_ext
    funext a b
    simp [satPrefix]
  obtain ⟨y, hy_ex, hyc, hyn, hy2n, hye, hyee, hyrep⟩ :=
    exec_loop_count_zero w satOuterBody rU (108 * N + 4) OuterP (fun s _ hs => hs.2.1)
    (fun ku s hult hku ⟨hsc, hsn, hs2n, hse, hsee, hsrep⟩ => by
      let InnerP (kv : ℕ) (t : Data 38) : Prop :=
        CtxInv inst t ∧ t.regs rN = N ∧ t.regs rTwoN = 2 * N ∧
        t.regs rEps = x.regs rEps ∧ t.regs rEpsEnc = x.regs rEpsEnc ∧ t.regs rU = ku ∧
        RefineMemRep inst.n N M (satPrefix M π₀ (ofFlow f₀) ku kv) π₀ (fun _ => 0) (List.finRange N)
          t.mem
      have hv0 := exec_zero_reg w hsc rV
      obtain ⟨t₁, ht₁_ex, ht₁_c, ht₁_n, ht₁_2n, ht₁_e, ht₁_ee, ht₁_u, ht₁_rep⟩ :=
        exec_loop_count_zero w satRowBody rV 106 InnerP (fun t _ ht => ht.2.1)
        (fun kv t hvlt hkv ⟨htc, htn, ht2n, hte, htee, htu, htrep⟩ => by
          obtain ⟨t₁, ht₁_ex, ht₁_c, ht₁_n, ht₁_2n, ht₁_e, ht₁_ee, ht₁_u, ht₁_v, ht₁_rep⟩ :=
            satCellCode_spec inst M hw hctx hpi_abs ⟨ku, hult⟩ ⟨kv, hvlt⟩ htc htrep htn htu hkv
          rw [satUpdateArc_satPrefix M π₀ (ofFlow f₀) hult hvlt] at ht₁_rep
          have hinc := exec_inc_reg ht₁_c rV ht₁_v (fits_addr hw (by nlinarith))
          exact ⟨t₁.set rV (kv + 1), (ht₁_ex.seq hinc).mono (by omega),
            ⟨ht₁_c.set (by decide) _, by wram_simp [ht₁_n], by wram_simp [ht₁_2n.trans ht2n],
              by wram_simp [ht₁_e.trans hte], by wram_simp [ht₁_ee.trans htee],
              by wram_simp [ht₁_u], by simpa only [Data.set_mem] using ht₁_rep⟩, by wram_simp⟩)
        (x := s.set rV 0) (by simp)
        ⟨hsc.set (by decide) _, by wram_simp [hsn], by wram_simp [hs2n], by wram_simp [hse],
          by wram_simp [hsee], by wram_simp [hku], by simpa only [Data.set_mem] using hsrep⟩
      have hinc := exec_inc_reg ht₁_c rU ht₁_u (fits_addr hw (by nlinarith))
      have hpref_eq : satPrefix M π₀ (ofFlow f₀) ku N = satPrefix M π₀ (ofFlow f₀) (ku + 1) 0 := by
        apply pseudoflow_ext
        funext a b
        unfold satPrefix
        dsimp only
        have hb := b.isLt
        split_ifs <;> first | rfl | omega
      rw [hpref_eq] at ht₁_rep
      exact ⟨t₁.set rU (ku + 1), (hv0.seq (ht₁_ex.seq hinc)).mono (by ring_nf; omega),
        ⟨ht₁_c.set (by decide) _, by wram_simp [ht₁_n], by wram_simp [ht₁_2n],
          by wram_simp [ht₁_e], by wram_simp [ht₁_ee], by simpa only [Data.set_mem] using ht₁_rep⟩,
        by wram_simp⟩)
    (x := x₁.set rU 0) (by simp)
    ⟨hx₁_c.set (by decide) _, by wram_simp [hx₁_n], by wram_simp [hx₁_2n], by wram_simp [hx₁_e],
      by wram_simp [hx₁_ee], by simpa only [Data.set_mem, hpref0] using hx₁_rep⟩
  rw [hprefN] at hyrep
  exact ⟨y, (hidx0.seq (hx₁_ex.seq (hu0.seq hy_ex))).mono (by ring_nf; omega),
    hyc, hyn, hy2n, hye, hyee, hyrep⟩

/-! #### `loadSlotCode`, `pushStepCode`, and `relabelStepCode` specs -/

private theorem loadSlot_pos_post (inst : CostFlowInstance) {N : ℕ} (M : CostNetwork (Fin N) ℤ)
    {w : ℕ} (hw : Fits w inst.wordBound) {f : Pseudoflow (scaledNetwork M)}
    {π : Fin N → ℤ} {u v : Fin N} {c : ℕ} {a : ResArc (Fin N)}
    {x x₁ y₁ : Data 38} {r1 : ℤ} {v_val idx_val : ℕ}
    (hx₁_ctx : CtxInv inst x₁) (hx₁_mem : x₁.mem = x.mem)
    (hy₁_res : y₁.regs Signed.result = Signed.encode r1) (hy₁_fr : Signed.Frame x₁ y₁)
    (hrN : x₁.regs rN = N) (hr2N : x₁.regs rTwoN = x.regs rTwoN)
    (hrEps : x₁.regs rEps = x.regs rEps) (hrEE : x₁.regs rEpsEnc = x.regs rEpsEnc)
    (hrPos : x₁.regs rPos = x.regs rPos) (hrU : x₁.regs rU = u.val)
    (hrCur : x₁.regs rCur = c) (hrRel : x₁.regs rRel = x.regs rRel)
    (hrDel : x₁.regs rDelta = x.regs rDelta) (hrV : x₁.regs rV = v_val)
    (hrIdx : x₁.regs rIdx = idx_val) (hrRc : x₁.regs rRc = f.resCap a)
    (hv_eq : v_val = v.val) (hf_piv : Fits w (piAddr inst.n + v.val))
    (hr1_sf : GenericRAM.Signed.Fits (w - 2) r1) (hpv_sf : GenericRAM.Signed.Fits (w - 2) (π v))
    (hpv_m : x.mem (piAddr inst.n + v.val) = Signed.encode (π v))
    (hpos : 0 < f.resCap a) (hrc_eq : resReducedCost (scaledNetwork M) π a = r1 - π v) :
    ∃ y₂, ExecWithin w ram[
        left ← result; rAddr ← basePi + rV; right ← *rAddr;
        ⟪Signed.subtract⟫; rEx ← result % cTwo
      ] y₁ y₂ 21 ∧
      CtxInv inst y₂ ∧ y₂.mem = x.mem ∧ y₂.regs rN = N ∧ y₂.regs rTwoN = x.regs rTwoN ∧
      y₂.regs rEps = x.regs rEps ∧ y₂.regs rEpsEnc = x.regs rEpsEnc ∧
      y₂.regs rPos = x.regs rPos ∧ y₂.regs rU = u.val ∧ y₂.regs rCur = c ∧
      y₂.regs rRel = x.regs rRel ∧ y₂.regs rDelta = x.regs rDelta ∧
      y₂.regs rV = v_val ∧ y₂.regs rIdx = idx_val ∧ y₂.regs rRc = f.resCap a ∧
      y₂.regs rEx =
        if 0 < f.resCap a ∧ resReducedCost (scaledNetwork M) π a < 0 then 1 else 0 := by
  obtain ⟨hy₁_ctx, hy₁_m, hfr₁⟩ := signedOp_ctx_frame hx₁_ctx hy₁_fr
  have hy₁_mem : y₁.mem = x.mem := hy₁_m.trans hx₁_mem
  have hy₁_v : y₁.regs rV = v.val := by rw [hfr₁ rV (by decide), hrV, hv_eq]
  obtain ⟨y₂, hy₂_ex, hy₂_ctx, hy₂_mem, hfr₂, _, hy₂_exr⟩ :=
    exec_signedSub_pi_mod2 inst hw hy₁_ctx hy₁_v hf_piv hr1_sf hpv_sf hy₁_res (hy₁_mem ▸ hpv_m)
  have hkeep : ∀ r : Fin 38, 9 ≤ r.val → r ≠ rAddr → r ≠ rEx → y₂.regs r = x₁.regs r :=
    fun r hr h1 h2 => (hfr₂ r hr h1 h2).trans (hfr₁ r hr)
  exact ⟨y₂, hy₂_ex, hy₂_ctx, hy₂_mem.trans hy₁_mem,
    (hkeep rN (by decide) (by decide) (by decide)).trans hrN,
    (hkeep rTwoN (by decide) (by decide) (by decide)).trans hr2N,
    (hkeep rEps (by decide) (by decide) (by decide)).trans hrEps,
    (hkeep rEpsEnc (by decide) (by decide) (by decide)).trans hrEE,
    (hkeep rPos (by decide) (by decide) (by decide)).trans hrPos,
    (hkeep rU (by decide) (by decide) (by decide)).trans hrU,
    (hkeep rCur (by decide) (by decide) (by decide)).trans hrCur,
    (hkeep rRel (by decide) (by decide) (by decide)).trans hrRel,
    (hkeep rDelta (by decide) (by decide) (by decide)).trans hrDel,
    (hkeep rV (by decide) (by decide) (by decide)).trans hrV,
    (hkeep rIdx (by decide) (by decide) (by decide)).trans hrIdx,
    (hkeep rRc (by decide) (by decide) (by decide)).trans hrRc,
    by rw [hy₂_exr, hrc_eq]; simp only [hpos, true_and]⟩

private theorem loadSlot_pos_finish (inst : CostFlowInstance) {N : ℕ} (M : CostNetwork (Fin N) ℤ)
    {w : ℕ} (hw : Fits w inst.wordBound) {f : Pseudoflow (scaledNetwork M)}
    {π : Fin N → ℤ} {u v : Fin N} {c : ℕ} {a : ResArc (Fin N)}
    {x x₁ y₁ : Data 38} {r1 : ℤ} {v_val idx_val : ℕ}
    (hx : CtxInv inst x) (hx₁_mem : x₁.mem = x.mem)
    (hfr_x : ∀ r : Fin 38, r ≠ rV → r ≠ rIdx → r ≠ rAddr → r ≠ rRc → r ≠ rAddr2 →
      r ≠ Signed.left → r ≠ Signed.right → x₁.regs r = x.regs r)
    (hrN : x.regs rN = N) (hrU : x.regs rU = u.val) (hrCur : x.regs rCur = c)
    (hx₁_v : x₁.regs rV = v_val) (hx₁_idx : x₁.regs rIdx = idx_val)
    (hx₁_rc : x₁.regs rRc = f.resCap a)
    (hy₁_res : y₁.regs Signed.result = Signed.encode r1)
    (hy₁_fr : Signed.Frame x₁ y₁) (hv_eq : v_val = v.val) (hf_piv : Fits w (piAddr inst.n + v.val))
    (hr1_sf : GenericRAM.Signed.Fits (w - 2) r1) (hpv_sf : GenericRAM.Signed.Fits (w - 2) (π v))
    (hpv_m : x.mem (piAddr inst.n + v.val) = Signed.encode (π v))
    (hpos : 0 < f.resCap a) (hrc_eq : resReducedCost (scaledNetwork M) π a = r1 - π v) :
    ∃ y₂, ExecWithin w ram[
        left ← result; rAddr ← basePi + rV; right ← *rAddr;
        ⟪Signed.subtract⟫; rEx ← result % cTwo
      ] y₁ y₂ 21 ∧
      CtxInv inst y₂ ∧ y₂.mem = x.mem ∧ y₂.regs rN = N ∧ y₂.regs rTwoN = x.regs rTwoN ∧
      y₂.regs rEps = x.regs rEps ∧ y₂.regs rEpsEnc = x.regs rEpsEnc ∧
      y₂.regs rPos = x.regs rPos ∧ y₂.regs rU = u.val ∧ y₂.regs rCur = c ∧
      y₂.regs rRel = x.regs rRel ∧ y₂.regs rDelta = x.regs rDelta ∧
      y₂.regs rV = v_val ∧ y₂.regs rIdx = idx_val ∧ y₂.regs rRc = f.resCap a ∧
      y₂.regs rEx =
        if 0 < f.resCap a ∧ resReducedCost (scaledNetwork M) π a < 0 then 1 else 0 := by
  have hx₁_ctx : CtxInv inst x₁ := hx.of_regs_mem
    (fun i hi1 hi2 => hfr_x i
      (reg_ne_of_le_22 hi2 (by decide)) (reg_ne_of_le_22 hi2 (by decide))
      (reg_ne_of_le_22 hi2 (by decide)) (reg_ne_of_le_22 hi2 (by decide))
      (reg_ne_of_le_22 hi2 (by decide)) (reg_ne_of_ge_9 hi1 (by decide))
      (reg_ne_of_ge_9 hi1 (by decide)))
    (fun a _ => congrFun hx₁_mem a)
  exact loadSlot_pos_post inst M hw (u := u) (v := v) (c := c) (a := a)
    (v_val := v_val) (idx_val := idx_val) hx₁_ctx hx₁_mem hy₁_res hy₁_fr
    ((hfr_x rN (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hrN)
    (hfr_x rTwoN (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide))
    (hfr_x rEps (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide))
    (hfr_x rEpsEnc (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide))
    (hfr_x rPos (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide))
    ((hfr_x rU (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hrU)
    ((hfr_x rCur (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hrCur)
    (hfr_x rRel (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide))
    (hfr_x rDelta (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide))
    hx₁_v hx₁_idx hx₁_rc hv_eq hf_piv hr1_sf hpv_sf hpv_m hpos hrc_eq

private theorem loadSlotFwdCode_spec (inst : CostFlowInstance) {N : ℕ} (M : CostNetwork (Fin N) ℤ)
    {w : ℕ} (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (hpi_abs : ∀ z, (π z).natAbs ≤ 6 * N * maxScaledCost M)
    (u : Fin N) {c : ℕ} (hc : c < N) {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M f π cur ord x.mem)
    (hrN : x.regs rN = N) (hrU : x.regs rU = u.val) (hrCur : x.regs rCur = c) :
    let v : Fin N := ⟨c, hc⟩
    let a : ResArc (Fin N) := ⟨u, v, true⟩
    ∃ y, ExecWithin w loadSlotFwdCode x y 49 ∧
      CtxInv inst y ∧ y.mem = x.mem ∧
      y.regs rN = N ∧ y.regs rTwoN = x.regs rTwoN ∧ y.regs rEps = x.regs rEps ∧
      y.regs rEpsEnc = x.regs rEpsEnc ∧ y.regs rPos = x.regs rPos ∧ y.regs rU = u.val ∧
      y.regs rCur = c ∧ y.regs rRel = x.regs rRel ∧ y.regs rDelta = x.regs rDelta ∧
      y.regs rV = v.val ∧ y.regs rIdx = u.val * N + v.val ∧ y.regs rRc = f.resCap a ∧
      y.regs rEx = if 0 < f.resCap a ∧ resReducedCost (scaledNetwork M) π a < 0 then 1 else 0 := by
  let v : Fin N := ⟨c, hc⟩
  let a : ResArc (Fin N) := ⟨u, v, true⟩
  obtain ⟨hf1, hf2, hf3, hf5, hf4, hf6, hf7⟩ := fits_arc_addrs inst hw hctx u v
  have hf_rc : Fits w (M.cap u v - f.toFun u v) :=
    fits_val_of_ex_bound hw ((Nat.sub_le _ _).trans (by have := hctx.hcap_bound u v; nlinarith))
  have hcap_m : x.mem (capAddr inst.n + (u.val * N + c)) = M.cap u v := hrep.hcap u v
  have hfl_m : x.mem (flowAddr inst.n + (u.val * N + c)) = f.toFun u v := hrep.hflow u v
  have hcost_m : x.mem (scCostAddr inst.n + (u.val * N + c)) =
      Signed.encode ((scaledNetwork M).cost u v) := hrep.hcost u v
  have hpu_m : x.mem (piAddr inst.n + u.val) = Signed.encode (π u) := hrep.hpi u
  have hpv_m : x.mem (piAddr inst.n + c) = Signed.encode (π v) := hrep.hpi v
  have hrc_eq : f.resCap a = M.cap u v - f.toFun u v := rfl
  refine WP.exists_execWithin ?_
  unfold loadSlotFwdCode
  by_cases hpos : 0 < M.cap u v - f.toFun u v
  · obtain ⟨hc_sf, hpu_sf, hsum_sf, -, hpv_sf⟩ := signed_fits_arc_rc_parts hw hctx hpi_abs u v u v
    wram_exec [hrCur, hrU, hrN, hx.hbaseCap, hcap_m, hx.hbaseFlow, hfl_m, hx.hcZero, hpos,
      hx.hbaseScCost, hcost_m, hx.hbasePi, hpu_m, hf1, hf2, hf3, hf4, hf_rc, hf5, hf6]
    refine WP.name fun x₁ hx₁ => ?_
    obtain ⟨y₁, hy₁_ex, hy₁_res, hy₁_fr⟩ :=
      exec_signedAdd_w hw hc_sf hpu_sf x₁
        (by
          rw [hx₁]
          wram_simp)
        (by
          rw [hx₁]
          wram_simp)
    obtain ⟨y₂, hy₂_ex, hy₂_post⟩ := loadSlot_pos_finish inst M hw (u := u) (v := v) (c := c)
      (a := a) (v_val := c) (idx_val := u.val * N + c) hx (by rw [hx₁]; rfl)
      (fun r h1 h2 h3 h4 h5 h6 h7 => by
        rw [hx₁]
        wram_simp [h1, h2, h3, h4, h5, h6, h7])
      hrN hrU hrCur
      (by
        rw [hx₁]
        wram_simp)
      (by
        rw [hx₁]
        wram_simp)
      (by
        rw [hx₁]
        wram_simp
        exact hrc_eq.symm)
      hy₁_res hy₁_fr rfl hf7 hsum_sf hpv_sf hpv_m (hrc_eq ▸ hpos) rfl
    exact WP.of_execWithin hy₁_ex (WP.of_execWithin hy₂_ex ⟨by omega, hy₂_post⟩)
  · wram_exec [hrCur, hrU, hrN, hx.hbaseCap, hcap_m, hx.hbaseFlow, hfl_m, hx.hcZero, hpos,
      hf1, hf2, hf3, hf4, hf_rc]
    refine ⟨hx.of_regs_mem (fun i _ hi2 => by
        wram_simp [reg_ne_of_le_22 hi2 (by decide : 23 ≤ rEx.val),
          reg_ne_of_le_22 hi2 (by decide : 23 ≤ rRc.val),
          reg_ne_of_le_22 hi2 (by decide : 23 ≤ rAddr2.val),
          reg_ne_of_le_22 hi2 (by decide : 23 ≤ rAddr.val),
          reg_ne_of_le_22 hi2 (by decide : 23 ≤ rIdx.val),
          reg_ne_of_le_22 hi2 (by decide : 23 ≤ rV.val)]) (fun _ _ => rfl),
      rfl, by wram_simp [hrN], by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [hrU], by wram_simp [hrCur], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp,
      by
        wram_simp
        rfl,
      by wram_simp
         change 0 = if 0 < f.resCap a ∧ resReducedCost (scaledNetwork M) π a < 0 then 1 else 0
         simp only [hrc_eq, hpos, false_and, ↓reduceIte]⟩

private theorem loadSlotBwdCode_spec (inst : CostFlowInstance) {N : ℕ} (M : CostNetwork (Fin N) ℤ)
    {w : ℕ} (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (hpi_abs : ∀ z, (π z).natAbs ≤ 6 * N * maxScaledCost M)
    (u : Fin N) {c : ℕ} (hc1 : N ≤ c) (hc2 : c < 2 * N) {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M f π cur ord x.mem)
    (hrN : x.regs rN = N) (hrU : x.regs rU = u.val) (hrCur : x.regs rCur = c) :
    let v : Fin N := ⟨c - N, by omega⟩
    let a : ResArc (Fin N) := ⟨u, v, false⟩
    ∃ y, ExecWithin w loadSlotBwdCode x y 49 ∧
      CtxInv inst y ∧ y.mem = x.mem ∧
      y.regs rN = N ∧ y.regs rTwoN = x.regs rTwoN ∧ y.regs rEps = x.regs rEps ∧
      y.regs rEpsEnc = x.regs rEpsEnc ∧ y.regs rPos = x.regs rPos ∧ y.regs rU = u.val ∧
      y.regs rCur = c ∧ y.regs rRel = x.regs rRel ∧ y.regs rDelta = x.regs rDelta ∧
      y.regs rV = v.val ∧ y.regs rIdx = v.val * N + u.val ∧ y.regs rRc = f.resCap a ∧
      y.regs rEx = if 0 < f.resCap a ∧ resReducedCost (scaledNetwork M) π a < 0 then 1 else 0 := by
  have hN1 := hctx.hN_le
  let v : Fin N := ⟨c - N, by omega⟩
  let a : ResArc (Fin N) := ⟨u, v, false⟩
  have hv := v.isLt
  have hf0 : Fits w (c - N) := fits_addr hw (by nlinarith)
  obtain ⟨hf1, hf2, -, hf5, hf3, hf6, hf4⟩ := fits_arc_addrs inst hw hctx v u
  have hfl_m : x.mem (flowAddr inst.n + ((c - N) * N + u.val)) = f.toFun v u := hrep.hflow v u
  have hcost_m : x.mem (scCostAddr inst.n + ((c - N) * N + u.val)) =
      Signed.encode ((scaledNetwork M).cost v u) := hrep.hcost v u
  have hpu_m : x.mem (piAddr inst.n + u.val) = Signed.encode (π u) := hrep.hpi u
  have hpv_m : x.mem (piAddr inst.n + (c - N)) = Signed.encode (π v) := hrep.hpi v
  have hrc_eq : f.resCap a = f.toFun v u := rfl
  have hcost_eq : resReducedCost (scaledNetwork M) π a =
      π u - (scaledNetwork M).cost v u - π v := by
    simp only [resReducedCost, CostNetwork.resCost, a, Bool.false_eq_true, ↓reduceIte]; omega
  refine WP.exists_execWithin ?_
  unfold loadSlotBwdCode
  by_cases hpos : 0 < f.toFun v u
  · obtain ⟨hc_sf, hpu_sf, -, hdiff_sf, hpv_sf⟩ := signed_fits_arc_rc_parts hw hctx hpi_abs v u u v
    wram_exec [hrCur, hrN, hrU, hx.hbaseFlow, hfl_m, hx.hcZero, hpos, hx.hbasePi, hpu_m,
      hx.hbaseScCost, hcost_m, hf0, hf1, hf2, hf3, hf4, hf5]
    refine WP.name fun x₁ hx₁ => ?_
    obtain ⟨y₁, hy₁_ex, hy₁_res, hy₁_fr⟩ :=
      exec_signedSub_w hw hpu_sf hc_sf x₁
        (by
          rw [hx₁]
          wram_simp)
        (by
          rw [hx₁]
          wram_simp)
    obtain ⟨y₂, hy₂_ex, hy₂_post⟩ := loadSlot_pos_finish inst M hw (u := u) (v := v) (c := c)
      (a := a) (v_val := c - N) (idx_val := (c - N) * N + u.val) hx (by rw [hx₁]; rfl)
      (fun r h1 h2 h3 h4 _ h6 h7 => by
        rw [hx₁]
        wram_simp [h1, h2, h3, h4, h6, h7])
      hrN hrU hrCur
      (by
        rw [hx₁]
        wram_simp)
      (by
        rw [hx₁]
        wram_simp)
      (by
        rw [hx₁]
        wram_simp
        exact hrc_eq.symm)
      hy₁_res hy₁_fr rfl hf6 hdiff_sf hpv_sf hpv_m (hrc_eq ▸ hpos) hcost_eq
    exact WP.of_execWithin hy₁_ex (WP.of_execWithin hy₂_ex ⟨by omega, hy₂_post⟩)
  · wram_exec [hrCur, hrN, hrU, hx.hbaseFlow, hfl_m, hx.hcZero, hpos, hf0, hf1, hf2, hf3]
    refine ⟨hx.of_regs_mem (fun i _ hi2 => by
        wram_simp [reg_ne_of_le_22 hi2 (by decide : 23 ≤ rEx.val),
          reg_ne_of_le_22 hi2 (by decide : 23 ≤ rRc.val),
          reg_ne_of_le_22 hi2 (by decide : 23 ≤ rAddr.val),
          reg_ne_of_le_22 hi2 (by decide : 23 ≤ rIdx.val),
          reg_ne_of_le_22 hi2 (by decide : 23 ≤ rV.val)]) (fun _ _ => rfl),
      rfl, by wram_simp [hrN], by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [hrU], by wram_simp [hrCur], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp,
      by
        wram_simp
        rfl,
      by wram_simp
         change 0 = if 0 < f.resCap a ∧ resReducedCost (scaledNetwork M) π a < 0 then 1 else 0
         simp only [hrc_eq, hpos, false_and, ↓reduceIte]⟩

private theorem loadSlotCode_spec (inst : CostFlowInstance) {N : ℕ} (M : CostNetwork (Fin N) ℤ)
    {w : ℕ} (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (hpi_abs : ∀ z, (π z).natAbs ≤ 6 * N * maxScaledCost M)
    (u : Fin N) {c : ℕ} (hc : c < 2 * N) {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M f π cur ord x.mem)
    (hrN : x.regs rN = N) (hrU : x.regs rU = u.val) (hrCur : x.regs rCur = c) :
    let a := slotArc u c hc
    ∃ y, ExecWithin w loadSlotCode x y 51 ∧
      CtxInv inst y ∧ y.mem = x.mem ∧
      y.regs rN = N ∧ y.regs rTwoN = x.regs rTwoN ∧ y.regs rEps = x.regs rEps ∧
      y.regs rEpsEnc = x.regs rEpsEnc ∧ y.regs rPos = x.regs rPos ∧ y.regs rU = u.val ∧
      y.regs rCur = c ∧ y.regs rRel = x.regs rRel ∧ y.regs rDelta = x.regs rDelta ∧
      y.regs rV = a.dst.val ∧
      y.regs rIdx = (if a.isFwd then u.val * N + a.dst.val else a.dst.val * N + u.val) ∧
      y.regs rRc = f.resCap a ∧
      y.regs rEx = if 0 < f.resCap a ∧ resReducedCost (scaledNetwork M) π a < 0 then 1 else 0 := by
  by_cases hlt : c < N
  · obtain ⟨y, hy_ex, hrest⟩ :=
      loadSlotFwdCode_spec inst M hw hctx hpi_abs u hlt hx hrep hrN hrU hrCur
    have hbr := ExecWithin.branch_pos (cond := .lt rCur rN) (neg := loadSlotBwdCode)
      (by simp only [Cond.holds_lt, hrCur, hrN]; exact hlt) hy_ex
    refine ⟨y, hbr.mono (by omega), ?_⟩
    simpa only [slotArc, dite_eq_left hlt, ↓reduceIte] using hrest
  · obtain ⟨y, hy_ex, hrest⟩ :=
      loadSlotBwdCode_spec inst M hw hctx hpi_abs u (not_lt.mp hlt) hc hx hrep hrN hrU hrCur
    have hbr := ExecWithin.branch_neg (cond := .lt rCur rN) (pos := loadSlotFwdCode)
      (by simp only [Cond.holds_lt, hrCur, hrN]; exact hlt) hy_ex
    refine ⟨y, hbr.mono (by omega), ?_⟩
    simpa only [slotArc, dite_eq_right hlt, Bool.false_eq_true, ↓reduceIte] using hrest

private theorem pushMinCode_spec (inst : CostFlowInstance) {w exNat rcCap : ℕ}
    {x : Data 38} (hx : CtxInv inst x) (hrDel : x.regs rDelta = exNat) (hrRc : x.regs rRc = rcCap) :
    ∃ x₁, ExecWithin w pushMinCode x x₁ 3 ∧
      CtxInv inst x₁ ∧ x₁.mem = x.mem ∧
      (∀ r : Fin 38, r ≠ rAddr2 → x₁.regs r = x.regs r) ∧
      x₁.regs rAddr2 = min exNat rcCap := by
  by_cases hlt : exNat < rcCap
  · refine ⟨x.set rAddr2 (x.regs rDelta),
      (ExecWithin.branch_pos (x := x) (cond := .lt rDelta rRc)
        (by simp only [Cond.holds_lt, hrDel, hrRc]; exact hlt)
        (ExecWithin.copy (d := rAddr2) (s := rDelta))).mono (by omega),
      hx.set (by decide) _, rfl, fun r hr => Data.set_regs_of_ne hr _,
      by simp [hrDel, Nat.min_eq_left hlt.le]⟩
  · refine ⟨x.set rAddr2 (x.regs rRc),
      (ExecWithin.branch_neg (x := x) (cond := .lt rDelta rRc)
        (by simp only [Cond.holds_lt, hrDel, hrRc]; exact hlt)
        (ExecWithin.copy (d := rAddr2) (s := rRc))).mono (by omega),
      hx.set (by decide) _, rfl, fun r hr => Data.set_regs_of_ne hr _,
      by simp [hrRc, Nat.min_eq_right (not_lt.mp hlt)]⟩

private theorem pushFlowLoadCode_spec (inst : CostFlowInstance) {w idx flVal : ℕ}
    (hf_fl : Fits w (flowAddr inst.n + idx)) {x : Data 38} (hx : CtxInv inst x)
    (hrIdx : x.regs rIdx = idx) (hm : x.mem (flowAddr inst.n + idx) = flVal) :
    ∃ x₁, ExecWithin w pushFlowLoadCode x x₁ 2 ∧ CtxInv inst x₁ ∧ x₁.mem = x.mem ∧
      (∀ r : Fin 38, r ≠ rAddr → r ≠ rEx → x₁.regs r = x.regs r) ∧
      x₁.regs rAddr = flowAddr inst.n + idx ∧ x₁.regs rEx = flVal := by
  refine WP.exists_execWithin ?_
  wram_exec [pushFlowLoadCode, hx.hbaseFlow, hrIdx, hm, hf_fl]
  exact ⟨(hx.set (by decide) _).set (by decide) _, rfl,
    fun r h1 h2 => by rw [Data.set_regs_of_ne h2, Data.set_regs_of_ne h1],
    by wram_simp, by wram_simp⟩

private theorem pushFlowDeltaCode_spec (inst : CostFlowInstance) {w c N flVal δ : ℕ}
    (hf_new : Fits w (if c < N then flVal + δ else flVal - δ)) {x : Data 38} (hx : CtxInv inst x)
    (hrCur : x.regs rCur = c) (hrN : x.regs rN = N) (hrEx : x.regs rEx = flVal)
    (hrA2 : x.regs rAddr2 = δ) :
    ∃ x₁, ExecWithin w pushFlowDeltaCode x x₁ 3 ∧ CtxInv inst x₁ ∧ x₁.mem = x.mem ∧
      (∀ r : Fin 38, r ≠ rEx → x₁.regs r = x.regs r) ∧
      x₁.regs rEx = if c < N then flVal + δ else flVal - δ := by
  by_cases hlt : c < N
  · simp only [hlt, ↓reduceIte] at hf_new ⊢
    have hbin : ExecWithin (B := .standard) w (ram[ rEx ← rEx + rAddr2 ]) x
        (x.set rEx (flVal + δ)) 1 := by
      have h := ExecWithin.bin (w := w) (x := x) (f := .add) (d := rEx) (i := rEx) (j := rAddr2)
        (by simpa [BinOp.eval, hrEx, hrA2] using hf_new)
      simpa [BinOp.eval, hrEx, hrA2] using h
    exact ⟨x.set rEx (flVal + δ),
      (ExecWithin.branch_pos (cond := .lt rCur rN)
        (by simp only [Cond.holds_lt, hrCur, hrN]; exact hlt) hbin).mono (by omega),
      hx.set (by decide) _, rfl, fun r hr => Data.set_regs_of_ne hr _, by simp⟩
  · simp only [hlt, ↓reduceIte] at hf_new ⊢
    have hbin : ExecWithin (B := .standard) w (ram[ rEx ← rEx - rAddr2 ]) x
        (x.set rEx (flVal - δ)) 1 := by
      have h := ExecWithin.bin (w := w) (x := x) (f := .sub) (d := rEx) (i := rEx) (j := rAddr2)
        (by simpa [BinOp.eval, hrEx, hrA2] using hf_new)
      simpa [BinOp.eval, hrEx, hrA2] using h
    exact ⟨x.set rEx (flVal - δ),
      (ExecWithin.branch_neg (cond := .lt rCur rN)
        (by simp only [Cond.holds_lt, hrCur, hrN]; exact hlt) hbin).mono (by omega),
      hx.set (by decide) _, rfl, fun r hr => Data.set_regs_of_ne hr _, by simp⟩

private theorem pushFlowExUTail_spec (inst : CostFlowInstance) {w idx flNew exNat δ uVal : ℕ}
    (hge_fl : capAddr inst.n ≤ flowAddr inst.n + idx)
    (hge_exu : capAddr inst.n ≤ exAddr inst.n + uVal)
    (hf_sub : Fits w (exNat - δ)) (hf_2exu : Fits w ((exNat - δ) + (exNat - δ)))
    (hf_exu : Fits w (exAddr inst.n + uVal)) {x : Data 38} (hx : CtxInv inst x)
    (hrAddr : x.regs rAddr = flowAddr inst.n + idx) (hrEx : x.regs rEx = flNew)
    (hrDel : x.regs rDelta = exNat) (hrA2 : x.regs rAddr2 = δ) (hrU : x.regs rU = uVal) :
    ∃ x₁, ExecWithin w pushFlowExUTail x x₁ 5 ∧ CtxInv inst x₁ ∧
      (∀ r : Fin 38, r ≠ rAddr → r ≠ rEx → r ≠ rDelta → x₁.regs r = x.regs r) ∧
      x₁.regs rDelta = exNat - δ ∧
      x₁.mem = Function.update (Function.update x.mem (flowAddr inst.n + idx) flNew)
        (exAddr inst.n + uVal) ((exNat - δ) + (exNat - δ)) := by
  refine WP.exists_execWithin ?_
  wram_exec [pushFlowExUTail, hrAddr, hrEx, hrDel, hrA2, hx.hbaseEx, hrU,
    hf_sub, hf_2exu, hf_exu]
  refine ⟨((((hx.write_ge hge_fl _).set (by decide) _).set (by decide) _).set
      (by decide) _).write_ge hge_exu _,
    fun r h1 h2 h3 => by
      rw [Data.write_regs, Data.set_regs_of_ne h1, Data.set_regs_of_ne h2,
        Data.set_regs_of_ne h3, Data.write_regs],
    by wram_simp, rfl⟩

private theorem fits_val_of_two_ex_bound {inst : CostFlowInstance} {w k : ℕ}
    (hw : Fits w inst.wordBound) (hk : k ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap) :
    Fits w k :=
  fits_val_of_ex_bound hw (hk.trans (by
    have h1 : 2 * (inst.n + 1) ^ 2 ≤ 4 * (inst.n + 1) ^ 2 := by omega
    exact (Nat.mul_le_mul_right inst.maxCap h1).trans (Nat.le_add_right _ 2)))

private theorem fits_val_of_two_ex_double {inst : CostFlowInstance} {w k : ℕ}
    (hw : Fits w inst.wordBound) (hk : k ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap) :
    Fits w (k + k) :=
  fits_val_of_ex_bound hw (by
    have h1 : k + k ≤ 4 * (inst.n + 1) ^ 2 * inst.maxCap := by
      calc k + k ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap + 2 * (inst.n + 1) ^ 2 * inst.maxCap :=
            Nat.add_le_add hk hk
        _ = 4 * (inst.n + 1) ^ 2 * inst.maxCap := by ring
    exact h1.trans (Nat.le_add_right _ 2))

private theorem slotArc_push_basic {N : ℕ} {M : CostNetwork (Fin N) ℤ}
    (f : Pseudoflow M) (u : Fin N) {c : ℕ} (hc : c < 2 * N)
    (hne : (slotArc u c hc).src ≠ (slotArc u c hc).dst)
    (δ : ℕ) (hδ : δ ≤ f.resCap (slotArc u c hc)) :
    let a := slotArc u c hc
    a.src = u ∧ u ≠ a.dst ∧
    (pushArc f a δ hδ).excess u = f.excess u - (δ : ℤ) ∧
    (if a.isFwd then u.val * N + a.dst.val else a.dst.val * N + u.val) < N * N := by
  set a := slotArc u c hc
  have ha_src : a.src = u := by simp only [a, slotArc]; split_ifs <;> rfl
  have huv : u ≠ a.dst := ha_src ▸ hne
  refine ⟨ha_src, huv, ?_, ?_⟩
  · have h := pseudoflow_excess_pushArc f hne δ hδ u
    simp only [ha_src, huv, ↓reduceIte, add_zero] at h; exact h
  · split_ifs
    · exact List.mul_add_lt_sq u.isLt a.dst.isLt
    · exact List.mul_add_lt_sq a.dst.isLt u.isLt

private theorem pushFlowExUBody_spec (inst : CostFlowInstance) {N : ℕ} (M : CostNetwork (Fin N) ℤ)
    {w : ℕ} (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (u : Fin N) {c : ℕ} (hc : c < 2 * N)
    (hact : 0 < f.excess u) (hne : (slotArc u c hc).src ≠ (slotArc u c hc).dst)
    {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M f π cur ord x.mem)
    (hrN : x.regs rN = N) (hrU : x.regs rU = u.val) (hrCur : x.regs rCur = c)
    (hrDel : x.regs rDelta = (f.excess u).toNat)
    (hrV : x.regs rV = (slotArc u c hc).dst.val)
    (hrIdx : x.regs rIdx =
      if (slotArc u c hc).isFwd then u.val * N + (slotArc u c hc).dst.val
      else (slotArc u c hc).dst.val * N + u.val)
    (hrA2 : x.regs rAddr2 = min (f.excess u).toNat (f.resCap (slotArc u c hc))) :
    let a := slotArc u c hc
    let v := a.dst
    let δ := min (f.excess u).toNat (f.resCap a)
    let f' := pushArc f a δ (Nat.min_le_right _ _)
    let idx := if a.isFwd then u.val * N + v.val else v.val * N + u.val
    ∃ x₁, ExecWithin w pushFlowExUBody x x₁ 11 ∧
      CtxInv inst x₁ ∧ x₁.regs rN = N ∧ x₁.regs rTwoN = x.regs rTwoN ∧
      x₁.regs rEps = x.regs rEps ∧ x₁.regs rEpsEnc = x.regs rEpsEnc ∧
      x₁.regs rPos = x.regs rPos ∧ x₁.regs rU = u.val ∧ x₁.regs rV = v.val ∧
      x₁.regs rCur = c ∧ x₁.regs rRel = x.regs rRel ∧ x₁.regs rRc = x.regs rRc ∧
      x₁.regs rAddr2 = δ ∧ x₁.regs rDelta = (f.excess u).toNat - δ ∧
      x₁.mem = Function.update
        (Function.update x.mem (flowAddr inst.n + idx)
          (if a.isFwd then f'.toFun u v else f'.toFun v u))
        (exAddr inst.n + u.val) (Signed.encode (f'.excess u)) := by
  have hN1 := hctx.hN_le
  have hsq : N * N ≤ (inst.n + 1) * (inst.n + 1) := Nat.mul_le_mul hN1 hN1
  set a := slotArc u c hc
  set v := a.dst
  set rcCap := f.resCap a
  set exNat := (f.excess u).toNat
  set δ := min exNat rcCap
  set f' := pushArc f a δ (Nat.min_le_right _ _)
  obtain ⟨ha_src', huv', hex_u_eq', hidx_lt'⟩ :=
    slotArc_push_basic f u hc hne δ (Nat.min_le_right _ _)
  have ha_src : a.src = u := ha_src'
  have ha_dst : a.dst = v := rfl
  have huv : u ≠ v := huv'
  have hex_u_eq : f'.excess u = f.excess u - (δ : ℤ) := hex_u_eq'
  have hidx_lt : (if a.isFwd then u.val * N + v.val else v.val * N + u.val) < N * N := hidx_lt'
  have hu := u.isLt; have hv := v.isLt
  have hexNat_bound : exNat ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap := by
    have h1 := hctx.hex_bound f u
    have h2 : exNat = (f.excess u).natAbs := by omega
    omega
  have hδ_le_ex : δ ≤ exNat := Nat.min_le_left _ _
  have hδ_le_rc : δ ≤ rcCap := Nat.min_le_right _ _
  have hnew_exu_enc : (exNat - δ) + (exNat - δ) = Signed.encode (f'.excess u) := by
    have hnn : 0 ≤ f'.excess u := by omega
    unfold Signed.encode; rw [ite_eq_right (by omega)]; omega
  set idx := if a.isFwd then u.val * N + v.val else v.val * N + u.val
  set flVal := if a.isFwd then f.toFun u v else f.toFun v u
  have hfl_val : x.mem (flowAddr inst.n + idx) = flVal := by
    dsimp only [idx, flVal]
    split_ifs
    · exact hrep.hflow u v
    · exact hrep.hflow v u
  have hfwd_iff : c < N ↔ a.isFwd = true := by simp only [a, slotArc]; split_ifs with h <;> simp [h]
  have hfl_new_eq : (if c < N then flVal + δ else flVal - δ) =
      if a.isFwd then f'.toFun u v else f'.toFun v u := by
    by_cases hlt : c < N
    · have hf_t : a.isFwd = true := hfwd_iff.mp hlt
      simp only [hlt, hf_t, flVal, f', pushArc, ↓reduceIte, ha_src, ha_dst, and_self]
    · have hf_f : a.isFwd = false := Bool.eq_false_iff.mpr fun h => hlt (hfwd_iff.mpr h)
      simp only [hlt, hf_f, flVal, f', pushArc, Bool.false_eq_true, ↓reduceIte,
        ha_src, ha_dst, and_self]
  have hf_fl : Fits w (flowAddr inst.n + idx) := fits_flowAddr_add hw (by omega)
  have hf_new : Fits w (if c < N then flVal + δ else flVal - δ) := by
    by_cases hlt : c < N
    · have hf_t : a.isFwd = true := hfwd_iff.mp hlt
      simp only [hlt, hf_t, flVal, ↓reduceIte]
      have hrc' : rcCap = M.cap u v - f.toFun u v := by
        simp only [rcCap, Pseudoflow.resCap, hf_t, ↓reduceIte, ha_src, ha_dst, scaledNetwork]
      have h2 := f.le_cap u v; dsimp only [scaledNetwork] at h2
      have h3 := hctx.hcap_bound u v; exact fits_val_of_two_ex_bound hw (by omega)
    · have hf_f : a.isFwd = false := Bool.eq_false_iff.mpr fun h => hlt (hfwd_iff.mpr h)
      simp only [hlt, hf_f, flVal, Bool.false_eq_true, ↓reduceIte]
      have h2 := f.le_cap v u; dsimp only [scaledNetwork] at h2
      exact fits_val_of_two_ex_bound hw ((Nat.sub_le _ _).trans (h2.trans (hctx.hcap_bound v u)))
  obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_mem, hx₁_r, hx₁_addr, hx₁_exr⟩ :=
    pushFlowLoadCode_spec inst hf_fl hx hrIdx hfl_val
  obtain ⟨x₂, hx₂_ex, hx₂_c, hx₂_mem, hx₂_r, hx₂_exr⟩ :=
    pushFlowDeltaCode_spec inst hf_new hx₁_c
      ((hx₁_r rCur (by decide) (by decide)).trans hrCur)
      ((hx₁_r rN (by decide) (by decide)).trans hrN) hx₁_exr
      ((hx₁_r rAddr2 (by decide) (by decide)).trans hrA2)
  obtain ⟨x₃, hx₃_ex, hx₃_c, hx₃_r, hx₃_del, hx₃_mem⟩ :=
    pushFlowExUTail_spec inst ((capAddr_le_flow inst.n).trans (Nat.le_add_right _ _))
      ((capAddr_le_ex inst.n).trans (Nat.le_add_right _ _))
      (fits_val_of_two_ex_bound hw ((Nat.sub_le _ _).trans hexNat_bound))
      (fits_val_of_two_ex_double hw ((Nat.sub_le _ _).trans hexNat_bound))
      (fits_exAddr_add hw (by omega)) hx₂_c
      ((hx₂_r rAddr (by decide)).trans hx₁_addr) hx₂_exr
      ((hx₂_r rDelta (by decide)).trans ((hx₁_r rDelta (by decide) (by decide)).trans hrDel))
      ((hx₂_r rAddr2 (by decide)).trans ((hx₁_r rAddr2 (by decide) (by decide)).trans hrA2))
      ((hx₂_r rU (by decide)).trans ((hx₁_r rU (by decide) (by decide)).trans hrU))
  have hreg : ∀ r : Fin 38, r ≠ rAddr → r ≠ rEx → r ≠ rDelta → x₃.regs r = x.regs r :=
    fun r h1 h2 h3 => (hx₃_r r h1 h2 h3).trans ((hx₂_r r h2).trans (hx₁_r r h1 h2))
  refine ⟨x₃, (hx₁_ex.seq (hx₂_ex.seq hx₃_ex)).mono (by omega), hx₃_c,
    (hreg rN (by decide) (by decide) (by decide)).trans hrN,
    hreg rTwoN (by decide) (by decide) (by decide),
    hreg rEps (by decide) (by decide) (by decide),
    hreg rEpsEnc (by decide) (by decide) (by decide),
    hreg rPos (by decide) (by decide) (by decide),
    (hreg rU (by decide) (by decide) (by decide)).trans hrU,
    (hreg rV (by decide) (by decide) (by decide)).trans hrV,
    (hreg rCur (by decide) (by decide) (by decide)).trans hrCur,
    hreg rRel (by decide) (by decide) (by decide),
    hreg rRc (by decide) (by decide) (by decide),
    (hreg rAddr2 (by decide) (by decide) (by decide)).trans hrA2,
    hx₃_del, by rw [hx₃_mem, hx₂_mem, hx₁_mem, hfl_new_eq, hnew_exu_enc]⟩

private theorem refineMemRep_after_push (inst : CostFlowInstance) {N : ℕ}
    (M : CostNetwork (Fin N) ℤ) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (u : Fin N) {c : ℕ} (hc : c < 2 * N) (hne : (slotArc u c hc).src ≠ (slotArc u c hc).dst)
    (δ : ℕ) (hδ : δ ≤ f.resCap (slotArc u c hc))
    {m0 : ℕ → ℕ} (hrep : RefineMemRep inst.n N M f π cur ord m0) :
    let a := slotArc u c hc
    let v := a.dst
    let f' := pushArc f a δ hδ
    let idx := if a.isFwd then u.val * N + v.val else v.val * N + u.val
    let m1 := Function.update
      (Function.update m0 (flowAddr inst.n + idx)
        (if a.isFwd then f'.toFun u v else f'.toFun v u))
      (exAddr inst.n + u.val) (Signed.encode (f'.excess u))
    RefineMemRep inst.n N M f' π cur ord
      (Function.update m1 (exAddr inst.n + v.val) (Signed.encode (f.excess v + (δ : ℤ)))) := by
  have hN1 := hctx.hN_le
  have hsq : N * N ≤ (inst.n + 1) * (inst.n + 1) := Nat.mul_le_mul hN1 hN1
  set a := slotArc u c hc
  set v := a.dst
  set f' := pushArc f a δ hδ
  set idx := if a.isFwd then u.val * N + v.val else v.val * N + u.val
  obtain ⟨ha_src', huv', _, hidx_lt'⟩ := slotArc_push_basic f u hc hne δ hδ
  have ha_src : a.src = u := ha_src'
  have huv : u ≠ v := huv'
  have hidx_lt : idx < N * N := hidx_lt'
  have ha_dst : a.dst = v := rfl
  have hu := u.isLt
  have hv := v.isLt
  have hcap_fl : capAddr inst.n + N * N ≤ flowAddr inst.n := by
    unfold flowAddr scCostAddr
    omega
  have hsc_fl : scCostAddr inst.n + N * N ≤ flowAddr inst.n := by
    unfold flowAddr
    omega
  have hfl_ex : flowAddr inst.n + N * N ≤ exAddr inst.n := by
    unfold exAddr
    omega
  have hex_pi : exAddr inst.n + N ≤ piAddr inst.n := by
    unfold piAddr
    omega
  have hpi_cur : piAddr inst.n ≤ curAddr inst.n := by
    unfold curAddr
    omega
  have hpi_ord : piAddr inst.n ≤ ordAddr inst.n := by
    unfold ordAddr curAddr
    omega
  have hex_v_eq : f'.excess v = f.excess v + (δ : ℤ) := by
    have h := pseudoflow_excess_pushArc f hne δ hδ v
    simpa only [ha_src, ha_dst, huv.symm, ↓reduceIte, sub_zero] using h
  have hother : ∀ addr, addr < flowAddr inst.n ∨ piAddr inst.n ≤ addr →
      Function.update (Function.update (Function.update m0 (flowAddr inst.n + idx)
        (if a.isFwd then f'.toFun u v else f'.toFun v u))
        (exAddr inst.n + u.val) (Signed.encode (f'.excess u)))
        (exAddr inst.n + v.val) (Signed.encode (f.excess v + (δ : ℤ))) addr = m0 addr := by
    intro addr h
    rw [Function.update_of_ne (by rcases h with h | h <;> omega),
      Function.update_of_ne (by rcases h with h | h <;> omega),
      Function.update_of_ne (by rcases h with h | h <;> omega)]
  change RefineMemRep inst.n N M f' π cur ord
    (Function.update (Function.update (Function.update m0 (flowAddr inst.n + idx)
      (if a.isFwd then f'.toFun u v else f'.toFun v u))
      (exAddr inst.n + u.val) (Signed.encode (f'.excess u)))
      (exAddr inst.n + v.val) (Signed.encode (f.excess v + (δ : ℤ))))
  refine ⟨fun p q => by
      have := List.mul_add_lt_sq p.isLt q.isLt
      rw [hother _ (Or.inl (by omega))]
      exact hrep.hcap p q,
    fun p q => by
      have := List.mul_add_lt_sq p.isLt q.isLt
      rw [hother _ (Or.inl (by omega))]
      exact hrep.hcost p q,
    fun p q => ?_, fun z => ?_,
    fun z => (hother _ (Or.inr (by omega))).trans (hrep.hpi z),
    fun z => (hother _ (Or.inr (by omega))).trans (hrep.hcur z),
    fun i hi z hget => (hother _ (Or.inr (by omega))).trans (hrep.hord i hi z hget)⟩
  · have := List.mul_add_lt_sq p.isLt q.isLt
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    by_cases hpq : p.val * N + q.val = idx
    · rw [hpq, Function.update_self]
      dsimp only [idx] at hpq
      cases hf : a.isFwd <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at hpq ⊢ <;>
        obtain ⟨rfl, rfl⟩ := List.fin_mul_add_inj.mp hpq <;> rfl
    · rw [Function.update_of_ne (by omega), hrep.hflow p q]
      dsimp only [f', pushArc]
      cases hf : a.isFwd <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        rw [ha_src, ha_dst, ite_eq_right fun ⟨h1, h2⟩ => hpq (by rw [h1, h2]; simp [idx, hf])]
  · by_cases hzv : z = v
    · subst hzv
      rw [Function.update_self, hex_v_eq]
    · rw [Function.update_of_ne (fun h => hzv (Fin.ext (by omega)))]
      by_cases hzu : z = u
      · subst hzu
        rw [Function.update_self]
      · have h := pseudoflow_excess_pushArc f hne δ hδ z
        simp only [ha_src, ha_dst, hzu, hzv, ↓reduceIte, sub_zero, add_zero] at h
        rw [Function.update_of_ne (fun h => hzu (Fin.ext (by omega))),
          Function.update_of_ne (by omega), h]
        exact hrep.hex z

private theorem pushExVCode_spec (inst : CostFlowInstance) {N : ℕ} (M : CostNetwork (Fin N) ℤ)
    {w : ℕ} (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    (v : Fin N) (exv : ℤ) (hexv_b : exv.natAbs ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap)
    (δ : ℕ) (hδ_b : δ ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap)
    {x : Data 38} (hx : CtxInv inst x)
    (hrV : x.regs rV = v.val) (hrA2 : x.regs rAddr2 = δ)
    (hmv : x.mem (exAddr inst.n + v.val) = Signed.encode exv) :
    ∃ y, ExecWithin w pushExVCode x y 20 ∧
      CtxInv inst y ∧
      (∀ r : Fin 38, 23 ≤ r.val → r ≠ rAddr → y.regs r = x.regs r) ∧
      y.mem = Function.update x.mem (exAddr inst.n + v.val) (Signed.encode (exv + (δ : ℤ))) := by
  have hN1 := hctx.hN_le
  have hv := v.isLt
  have hf_exv : Fits w (exAddr inst.n + v.val) :=
    fits_addr hw (by unfold exAddr flowAddr scCostAddr capAddr; nlinarith)
  have hf_2d : Fits w (δ + δ) := fits_val_of_ex_bound hw (by nlinarith)
  have hge_exv : capAddr inst.n ≤ exAddr inst.n + v.val := by
    unfold exAddr flowAddr scCostAddr; omega
  have h2d_enc : δ + δ = Signed.encode (δ : ℤ) := by
    unfold Signed.encode
    rw [ite_eq_right (by omega : ¬ ((δ : ℤ) < 0)), Int.natAbs_natCast]
    omega
  have hexv_sf : GenericRAM.Signed.Fits (w - 2) exv := signed_fits_ex_bound hw hexv_b
  have hd_sf : GenericRAM.Signed.Fits (w - 2) (δ : ℤ) :=
    signed_fits_ex_bound hw (by simpa using hδ_b)
  refine WP.exists_execWithin ?_
  wram_exec [pushExVCode, hx.hbaseEx, hrV, hmv, hrA2, hf_exv, hf_2d]
  refine WP.name fun x₂ hx₂ => ?_
  have hx₂_l : x₂.regs Signed.left = Signed.encode exv := by
    rw [hx₂]
    wram_simp
  have hx₂_r : x₂.regs Signed.right = Signed.encode (δ : ℤ) := by
    rw [hx₂]
    wram_simp [h2d_enc]
  obtain ⟨y₁, hy₁_ex, hy₁_res, hy₁_fr⟩ := exec_signedAdd_w hw hexv_sf hd_sf x₂ hx₂_l hx₂_r
  have hx₂_ctx : CtxInv inst x₂ :=
    hx₂ ▸ ((hx.set (by decide) _).set (by decide) _).set (by decide) _
  have hy₁_ctx : CtxInv inst y₁ := hx₂_ctx.of_delimit hy₁_fr
  have hy₁_mem : y₁.mem = x.mem := hy₁_fr.1.trans (by rw [hx₂]; rfl)
  have hy₁_addr : y₁.regs rAddr = exAddr inst.n + v.val := by
    rw [hy₁_fr.2 rAddr (Or.inr (by decide)), hx₂]
    wram_simp
  refine WP.of_execWithin hy₁_ex ?_
  wram_exec [hy₁_addr, hy₁_res]
  refine ⟨hy₁_ctx.write_ge hge_exv _, fun r hr1 hr2 => ?_, by rw [Data.write_mem, hy₁_mem]⟩
  have hr_ge9 : 9 ≤ r.val := by omega
  have hr_l : r ≠ Signed.left := reg_ne_of_ge_9 hr_ge9 (by decide : Signed.left.val < 9)
  have hr_r : r ≠ Signed.right := reg_ne_of_ge_9 hr_ge9 (by decide : Signed.right.val < 9)
  rw [Data.write_regs, hy₁_fr.2 r (Or.inr hr_ge9), hx₂]
  simp only [Data.set_regs_of_ne hr_r, Data.set_regs_of_ne hr_l, Data.set_regs_of_ne hr2]

private theorem pushCurUpdateCode_spec (inst : CostFlowInstance) {N : ℕ} (M : CostNetwork (Fin N) ℤ)
    {w : ℕ} (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f' : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (u : Fin N) {c : ℕ} (hc : c < 2 * N) (hcur_u : cur u = c) (δ rcCap : ℕ)
    {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M f' π cur ord x.mem)
    (hrU : x.regs rU = u.val) (hrCur : x.regs rCur = c)
    (hrA2 : x.regs rAddr2 = δ) (hrRc : x.regs rRc = rcCap) :
    let cur' := if δ = rcCap then Function.update cur u (c + 1) else cur
    ∃ y, ExecWithin w pushCurUpdateCode x y 5 ∧
      CtxInv inst y ∧
      (∀ r : Fin 38, r ≠ rCur → r ≠ rAddr → r ≠ rEx → y.regs r = x.regs r) ∧
      y.regs rCur = cur' u ∧
      RefineMemRep inst.n N M f' π cur' ord y.mem := by
  have hN1 := hctx.hN_le
  have hsq : N * N ≤ (inst.n + 1) * (inst.n + 1) := Nat.mul_le_mul hN1 hN1
  have hu := u.isLt
  have hf_c1 : Fits w (c + 1) := fits_addr hw (by nlinarith)
  obtain ⟨hf_curu, hge_curu⟩ := curAddr_fits_ge inst hw hctx u
  by_cases hsat : δ = rcCap
  · have hbr_body : ∃ y, ExecWithin w
        (ram[ rCur ← rCur + cOne; rAddr ← baseCur + rU; *rAddr ← rCur ]) x y 3 ∧
        CtxInv inst y ∧
        (∀ r : Fin 38, r ≠ rCur → r ≠ rAddr → r ≠ rEx → y.regs r = x.regs r) ∧
        y.regs rCur = c + 1 ∧
        y.mem = Function.update x.mem (curAddr inst.n + u.val) (c + 1) := by
      refine WP.exists_execWithin ?_
      wram_exec [hrCur, hx.hcOne, hx.hbaseCur, hrU, hf_c1, hf_curu]
      exact ⟨((hx.set (by decide) _).set (by decide) _).write_ge hge_curu _,
        fun r hr1 hr2 _ => by
          rw [Data.write_regs, Data.set_regs_of_ne hr2, Data.set_regs_of_ne hr1],
        by wram_simp, rfl⟩
    obtain ⟨y, hy_ex, hy_c, hy_r, hy_cur, hy_mem⟩ := hbr_body
    refine ⟨y, (ExecWithin.branch_pos (cond := .eq rAddr2 rRc)
        (by simp [Cond.holds_eq, hrA2, hrRc, hsat]) hy_ex).mono (by omega),
      hy_c, hy_r, by simp [hsat, hy_cur], ?_⟩
    simp only [hsat, ↓reduceIte, hy_mem]
    exact hrep.update_cur hN1 u (c + 1)
  · refine ⟨x.set rEx (x.regs rEx),
      (ExecWithin.branch_neg (x := x) (cond := .eq rAddr2 rRc)
        (by simp [Cond.holds_eq, hrA2, hrRc, hsat])
        (ExecWithin.copy (d := rEx) (s := rEx))).mono (by omega),
      hx.set (by decide) _, fun r _ _ hr3 => Data.set_regs_of_ne hr3 _,
      by simp [hsat, hcur_u, hrCur],
      by simpa only [ite_eq_right hsat, Data.set_mem] using hrep⟩

private theorem pushStepCode_spec (inst : CostFlowInstance) {N : ℕ} (M : CostNetwork (Fin N) ℤ)
    {w : ℕ} (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (u : Fin N) {c : ℕ} (hc : c < 2 * N) (hcur_u : cur u = c)
    (hact : 0 < f.excess u) (hne : (slotArc u c hc).src ≠ (slotArc u c hc).dst)
    {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M f π cur ord x.mem)
    (hrN : x.regs rN = N) (hrU : x.regs rU = u.val) (hrCur : x.regs rCur = c)
    (hrDel : x.regs rDelta = (f.excess u).toNat)
    (hrV : x.regs rV = (slotArc u c hc).dst.val)
    (hrIdx : x.regs rIdx =
      if (slotArc u c hc).isFwd then u.val * N + (slotArc u c hc).dst.val
      else (slotArc u c hc).dst.val * N + u.val)
    (hrRc : x.regs rRc = f.resCap (slotArc u c hc)) :
    let a := slotArc u c hc
    let rcCap := f.resCap a
    let δ := min (f.excess u).toNat rcCap
    let f' := pushArc f a δ (Nat.min_le_right _ _)
    let cur' := if δ = rcCap then Function.update cur u (c + 1) else cur
    ∃ y, ExecWithin w pushStepCode x y 41 ∧
      CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = x.regs rTwoN ∧
      y.regs rEps = x.regs rEps ∧ y.regs rEpsEnc = x.regs rEpsEnc ∧
      y.regs rPos = x.regs rPos ∧ y.regs rU = u.val ∧ y.regs rRel = x.regs rRel ∧
      y.regs rCur = cur' u ∧ y.regs rDelta = (f'.excess u).toNat ∧
      RefineMemRep inst.n N M f' π cur' ord y.mem := by
  set a := slotArc u c hc
  set v := a.dst
  set rcCap := f.resCap a
  set exNat := (f.excess u).toNat
  set δ := min exNat rcCap
  set f' := pushArc f a δ (Nat.min_le_right _ _)
  obtain ⟨_, huv', hex_u_eq', hidx_lt⟩ := slotArc_push_basic f u hc hne δ (Nat.min_le_right _ _)
  have huv : u ≠ v := huv'
  have hex_u_eq : f'.excess u = f.excess u - (δ : ℤ) := hex_u_eq'
  have huv_val : u.val ≠ v.val := fun h => huv (Fin.ext h)
  have hδ_b : δ ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap := by
    have h1 := hctx.hex_bound f u
    have h2 : exNat = (f.excess u).natAbs := by omega
    have h3 : δ ≤ exNat := Nat.min_le_left _ _
    omega
  have hnew_del : exNat - δ = (f'.excess u).toNat := by
    have := Nat.min_le_left exNat rcCap
    omega
  obtain ⟨x₀, hx₀_ex, hx₀_c, hx₀_mem, hx₀_r, hx₀_a2⟩ := pushMinCode_spec inst hx hrDel hrRc
  obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_n, hx₁_2n, hx₁_e, hx₁_ee, hx₁_pos, hx₁_u, hx₁_v, hx₁_cur,
    hx₁_rel, hx₁_rc, hx₁_a2, hx₁_del, hx₁_mem⟩ :=
    pushFlowExUBody_spec inst M hw hctx u hc hact hne hx₀_c (hx₀_mem.symm ▸ hrep)
      ((hx₀_r rN (by decide)).trans hrN) ((hx₀_r rU (by decide)).trans hrU)
      ((hx₀_r rCur (by decide)).trans hrCur) ((hx₀_r rDelta (by decide)).trans hrDel)
      ((hx₀_r rV (by decide)).trans hrV) ((hx₀_r rIdx (by decide)).trans hrIdx) hx₀_a2
  have hx₁_rc' : x₁.regs rRc = rcCap := hx₁_rc.trans ((hx₀_r rRc (by decide)).trans hrRc)
  have hmv : x₁.mem (exAddr inst.n + v.val) = Signed.encode (f.excess v) := by
    have hsq : N * N ≤ (inst.n + 1) * (inst.n + 1) := Nat.mul_le_mul hctx.hN_le hctx.hN_le
    rw [hx₁_mem, hx₀_mem, Function.update_of_ne (by omega),
      Function.update_of_ne (by unfold exAddr; omega)]
    exact hrep.hex v
  obtain ⟨x₂, hx₂_ex, hx₂_c, hx₂_r, hx₂_mem⟩ :=
    pushExVCode_spec inst M hw hctx v (f.excess v) (hctx.hex_bound f v) δ hδ_b hx₁_c hx₁_v
      hx₁_a2 hmv
  have hx₂_rep : RefineMemRep inst.n N M f' π cur ord x₂.mem := by
    rw [hx₂_mem, hx₁_mem, hx₀_mem]
    exact refineMemRep_after_push inst M hctx u hc hne δ (Nat.min_le_right _ _) hrep
  obtain ⟨y, hy_ex, hy_c, hy_r, hy_cur, hy_rep⟩ :=
    pushCurUpdateCode_spec inst M hw hctx u hc hcur_u δ rcCap hx₂_c hx₂_rep
      ((hx₂_r rU (by decide) (by decide)).trans hx₁_u)
      ((hx₂_r rCur (by decide) (by decide)).trans hx₁_cur)
      ((hx₂_r rAddr2 (by decide) (by decide)).trans hx₁_a2)
      ((hx₂_r rRc (by decide) (by decide)).trans hx₁_rc')
  have hkeep : ∀ r : Fin 38, 23 ≤ r.val → r ≠ rCur → r ≠ rAddr → r ≠ rEx → y.regs r = x₁.regs r :=
    fun r h1 h2 h3 h4 => (hy_r r h2 h3 h4).trans (hx₂_r r h1 h3)
  exact ⟨y, ((hx₀_ex.seq hx₁_ex).seq (hx₂_ex.seq hy_ex)).mono (by omega), hy_c,
    (hkeep rN (by decide) (by decide) (by decide) (by decide)).trans hx₁_n,
    (hkeep rTwoN (by decide) (by decide) (by decide) (by decide)).trans
      (hx₁_2n.trans (hx₀_r rTwoN (by decide))),
    (hkeep rEps (by decide) (by decide) (by decide) (by decide)).trans
      (hx₁_e.trans (hx₀_r rEps (by decide))),
    (hkeep rEpsEnc (by decide) (by decide) (by decide) (by decide)).trans
      (hx₁_ee.trans (hx₀_r rEpsEnc (by decide))),
    (hkeep rPos (by decide) (by decide) (by decide) (by decide)).trans
      (hx₁_pos.trans (hx₀_r rPos (by decide))),
    (hkeep rU (by decide) (by decide) (by decide) (by decide)).trans hx₁_u,
    (hkeep rRel (by decide) (by decide) (by decide) (by decide)).trans
      (hx₁_rel.trans (hx₀_r rRel (by decide))),
    hy_cur,
    ((hkeep rDelta (by decide) (by decide) (by decide) (by decide)).trans hx₁_del).trans hnew_del,
    hy_rep⟩

private theorem relabelStepCode_spec (inst : CostFlowInstance) {N : ℕ} (M : CostNetwork (Fin N) ℤ)
    {w : ℕ} (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    {ε : ℕ} (hε_le : ε ≤ maxScaledCost M)
    (hpi_abs : ∀ z, (π z).natAbs ≤ 6 * N * maxScaledCost M)
    (u : Fin N) {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M f π cur ord x.mem)
    (hrN : x.regs rN = N) (hrU : x.regs rU = u.val)
    (hrEpsEnc : x.regs rEpsEnc = Signed.encode (ε : ℤ)) :
    let π' := Function.update π u (π u - (ε : ℤ))
    let cur' := Function.update cur u 0
    ∃ y, ExecWithin w relabelStepCode x y 26 ∧
      CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = x.regs rTwoN ∧
      y.regs rEps = x.regs rEps ∧ y.regs rEpsEnc = Signed.encode (ε : ℤ) ∧
      y.regs rPos = x.regs rPos ∧ y.regs rU = u.val ∧ y.regs rDelta = x.regs rDelta ∧
      y.regs rCur = 0 ∧ y.regs rRel = 1 ∧
      RefineMemRep inst.n N M f π' cur' ord y.mem := by
  have hN1 := hctx.hN_le
  have hsq : N * N ≤ (inst.n + 1) * (inst.n + 1) := Nat.mul_le_mul hN1 hN1
  have hu := u.isLt
  have hf_piu : Fits w (piAddr inst.n + u.val) :=
    fits_addr hw (by unfold piAddr exAddr flowAddr scCostAddr capAddr; nlinarith)
  have hf_curu : Fits w (curAddr inst.n + u.val) :=
    fits_addr hw (by unfold curAddr piAddr exAddr flowAddr scCostAddr capAddr; nlinarith)
  have hpu_sf : GenericRAM.Signed.Fits (w - 2) (π u) :=
    signed_fits_of_scaling_cost hw hctx ((hpi_abs u).trans (by omega))
  have hε_sf : GenericRAM.Signed.Fits (w - 2) (ε : ℤ) :=
    signed_fits_of_scaling_cost hw hctx (by simpa using hε_le.trans (by omega))
  refine WP.exists_execWithin ?_
  wram_exec [relabelStepCode, hx.hbasePi, hrU, hrep.hpi u, hrEpsEnc, hf_piu]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨y₁, hy₁_ex, hy₁_ctx, hy₁_mem, hy₁_res, hf₁⟩ := exec_signedSub_ctx_3set hw hx
    (by decide) (by decide) (by decide) hpu_sf hε_sf x₁ hx₁
    (by
      rw [hx₁]
      wram_simp)
    (by
      rw [hx₁]
      wram_simp)
  have hy₁_addr : y₁.regs rAddr = piAddr inst.n + u.val := by
    rw [hf₁ rAddr (by decide), hx₁]
    wram_simp
  have hy₁_u : y₁.regs rU = u.val := by
    rw [hf₁ rU (by decide), hx₁]
    wram_simp [hrU]
  refine WP.of_execWithin hy₁_ex ?_
  wram_exec [hy₁_addr, hy₁_res, hy₁_ctx.hcZero, hy₁_ctx.hbaseCur, hy₁_u, hy₁_ctx.hcOne, hf_curu]
  refine ⟨((((hy₁_ctx.write_ge ((capAddr_le_pi inst.n).trans (Nat.le_add_right _ _)) _).set
      (by decide) _).set (by decide) _).write_ge
      ((capAddr_le_cur inst.n).trans (Nat.le_add_right _ _)) _).set (by decide) _,
    by wram_simp [hf₁ rN (by decide), hx₁, hrN],
    by wram_simp [hf₁ rTwoN (by decide), hx₁],
    by wram_simp [hf₁ rEps (by decide), hx₁],
    by wram_simp [hf₁ rEpsEnc (by decide), hx₁, hrEpsEnc],
    by wram_simp [hf₁ rPos (by decide), hx₁],
    by wram_simp [hf₁ rU (by decide), hx₁, hrU],
    by wram_simp [hf₁ rDelta (by decide), hx₁],
    by wram_simp, by wram_simp, ?_⟩
  refine hrep.of_agree_lt_pi hN1 (fun a ha => by
      rw [Data.set_mem, Data.write_mem_of_ne (by unfold curAddr; omega), Data.set_mem,
        Data.set_mem, Data.write_mem_of_ne (by omega), hy₁_mem])
    (fun z => by
      have hz := z.isLt
      rw [Data.set_mem, Data.write_mem_of_ne (by unfold curAddr; omega), Data.set_mem, Data.set_mem]
      by_cases hzu : z = u
      · subst hzu
        simp [Data.write_mem_self]
      · rw [Data.write_mem_of_ne (fun h => hzu (Fin.ext (by omega))), hy₁_mem,
          Function.update_of_ne hzu]
        exact hrep.hpi z)
    (fun z => by
      by_cases hzu : z = u
      · subst hzu
        simp [Data.set_mem, Data.write_mem_self]
      · rw [Data.set_mem, Data.write_mem_of_ne (fun h => hzu (Fin.ext (by omega))), Data.set_mem,
          Data.set_mem, Data.write_mem_of_ne (by unfold curAddr; omega), hy₁_mem,
          Function.update_of_ne hzu]
        exact hrep.hcur z)
    (fun i hi z hget => by
      rw [Data.set_mem, Data.write_mem_of_ne (by unfold ordAddr; omega), Data.set_mem, Data.set_mem,
        Data.write_mem_of_ne (by unfold ordAddr curAddr; omega), hy₁_mem]
      exact hrep.hord i hi z hget)

/-! #### `dischargeCode`, `shiftOrderCode`, and `refineCode` specs -/

private theorem advanceCurCode_spec (inst : CostFlowInstance) {N : ℕ} (M : CostNetwork (Fin N) ℤ)
    {w : ℕ} (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (u : Fin N) {c : ℕ} (hc : c < 2 * N) {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M f π cur ord x.mem)
    (hrN : x.regs rN = N) (hrU : x.regs rU = u.val) (hrCur : x.regs rCur = c) :
    ∃ y, ExecWithin w advanceCurCode x y 3 ∧
      CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = x.regs rTwoN ∧
      y.regs rEps = x.regs rEps ∧ y.regs rEpsEnc = x.regs rEpsEnc ∧
      y.regs rPos = x.regs rPos ∧ y.regs rU = u.val ∧ y.regs rRel = x.regs rRel ∧
      y.regs rDelta = x.regs rDelta ∧ y.regs rCur = c + 1 ∧
      RefineMemRep inst.n N M f π (Function.update cur u (c + 1)) ord y.mem := by
  have hN1 := hctx.hN_le
  have hsq : N * N ≤ (inst.n + 1) * (inst.n + 1) := Nat.mul_le_mul hN1 hN1
  have hu := u.isLt
  have hf_c1 : Fits w (c + 1) := fits_addr hw (by nlinarith)
  obtain ⟨hf_curu, hge_curu⟩ := curAddr_fits_ge inst hw hctx u
  refine WP.exists_execWithin ?_
  wram_exec [advanceCurCode, hrCur, hx.hcOne, hx.hbaseCur, hrU, hf_c1, hf_curu]
  refine ⟨((hx.set (by decide) _).set (by decide) _).write_ge hge_curu _,
    by wram_simp [hrN], by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp [hrU], by wram_simp, by wram_simp, by wram_simp, ?_⟩
  simpa only [Data.write_mem, Data.set_mem] using hrep.update_cur hN1 u (c + 1)

private theorem dischargeSlotCode_spec (inst : CostFlowInstance) {N : ℕ}
    (M : CostNetwork (Fin N) ℤ) {w : ℕ} (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {ε : ℕ} {ord : List (Fin N)} (u : Fin N) (r : DischargeResult (scaledNetwork M))
    (hc : r.cur u < 2 * N) (hact : 0 < r.flow.excess u)
    (hne_adm : r.flow.IsAdmissible r.pi (slotArc u (r.cur u) hc) →
      (slotArc u (r.cur u) hc).src ≠ (slotArc u (r.cur u) hc).dst)
    (hpi_abs : ∀ z, (r.pi z).natAbs ≤ 6 * N * maxScaledCost M)
    {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M r.flow r.pi r.cur ord x.mem)
    (hrN : x.regs rN = N) (hrU : x.regs rU = u.val) (hrCur : x.regs rCur = r.cur u)
    (hrDel : x.regs rDelta = (r.flow.excess u).toNat) :
    let r₁ := discharge (scaledNetwork M) ε u 1 r
    ∃ y, ExecWithin w dischargeSlotCode x y 95 ∧
      CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = x.regs rTwoN ∧
      y.regs rEps = x.regs rEps ∧ y.regs rEpsEnc = x.regs rEpsEnc ∧
      y.regs rPos = x.regs rPos ∧ y.regs rU = u.val ∧ y.regs rRel = x.regs rRel ∧
      y.regs rCur = r₁.cur u ∧ y.regs rDelta = (r₁.flow.excess u).toNat ∧
      RefineMemRep inst.n N M r₁.flow r₁.pi r₁.cur ord y.mem := by
  obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_mem, hx₁_n, hx₁_2n, hx₁_e, hx₁_ee, hx₁_pos, hx₁_u, hx₁_cur,
    hx₁_rel, hx₁_del, hx₁_v, hx₁_idx, hx₁_rc, hx₁_exr⟩ :=
    loadSlotCode_spec inst M hw hctx hpi_abs u hc hx hrep hrN hrU hrCur
  have hx₁_rep : RefineMemRep inst.n N M r.flow r.pi r.cur ord x₁.mem := hx₁_mem.symm ▸ hrep
  have hbr_spec : ∃ y, ExecWithin w
        (Code.branch (.eq rEx cOne) pushStepCode advanceCurCode) x₁ y 44 ∧
      CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = x₁.regs rTwoN ∧
      y.regs rEps = x₁.regs rEps ∧ y.regs rEpsEnc = x₁.regs rEpsEnc ∧
      y.regs rPos = x₁.regs rPos ∧ y.regs rU = u.val ∧ y.regs rRel = x₁.regs rRel ∧
      y.regs rCur = (discharge (scaledNetwork M) ε u 1 r).cur u ∧
      y.regs rDelta = ((discharge (scaledNetwork M) ε u 1 r).flow.excess u).toNat ∧
      RefineMemRep inst.n N M (discharge (scaledNetwork M) ε u 1 r).flow
        (discharge (scaledNetwork M) ε u 1 r).pi (discharge (scaledNetwork M) ε u 1 r).cur
        ord y.mem := by
    by_cases hadm : 0 < r.flow.resCap (slotArc u (r.cur u) hc) ∧
        resReducedCost (scaledNetwork M) r.pi (slotArc u (r.cur u) hc) < 0
    · obtain ⟨y, hy_ex, hy_c, hy_n, hy_2n, hy_e, hy_ee, hy_pos, hy_u, hy_rel, hy_cur, hy_del,
          hy_rep⟩ :=
        pushStepCode_spec inst M hw hctx u hc rfl hact (hne_adm hadm) hx₁_c hx₁_rep hx₁_n hx₁_u
          hx₁_cur (hx₁_del.trans hrDel) hx₁_v hx₁_idx hx₁_rc
      simp only [discharge, ite_eq_left hact, dite_eq_left hc, ite_eq_left hadm]
      exact ⟨y, (ExecWithin.branch_pos
        (by simp [Cond.holds_eq, hx₁_exr, ite_eq_left hadm, hx₁_c.hcOne]) hy_ex).mono (by omega),
        hy_c, hy_n, hy_2n, hy_e, hy_ee, hy_pos, hy_u, hy_rel, hy_cur, hy_del, hy_rep⟩
    · obtain ⟨y, hy_ex, hy_c, hy_n, hy_2n, hy_e, hy_ee, hy_pos, hy_u, hy_rel, hy_del, hy_cur,
          hy_rep⟩ :=
        advanceCurCode_spec inst M hw hctx u hc hx₁_c hx₁_rep hx₁_n hx₁_u hx₁_cur
      simp only [discharge, ite_eq_left hact, dite_eq_left hc, ite_eq_right hadm]
      exact ⟨y, (ExecWithin.branch_neg
        (by simp [Cond.holds_eq, hx₁_exr, ite_eq_right hadm, hx₁_c.hcOne]) hy_ex).mono (by omega),
        hy_c, hy_n, hy_2n, hy_e, hy_ee, hy_pos, hy_u, hy_rel,
        by simpa only [Function.update_self] using hy_cur,
        hy_del.trans (hx₁_del.trans hrDel), hy_rep⟩
  obtain ⟨y, hbr, hy_c, hy_n, hy_2n, hy_e, hy_ee, hy_pos, hy_u, hy_rel, hy_cur, hy_del, hy_rep⟩ :=
    hbr_spec
  exact ⟨y, (hx₁_ex.seq hbr).mono (by omega), hy_c, hy_n, hy_2n.trans hx₁_2n, hy_e.trans hx₁_e,
    hy_ee.trans hx₁_ee, hy_pos.trans hx₁_pos, hy_u, hy_rel.trans hx₁_rel, hy_cur, hy_del, hy_rep⟩

private theorem dischargeInitCode_spec (inst : CostFlowInstance) {N : ℕ}
    (M : CostNetwork (Fin N) ℤ) {w : ℕ} (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (u : Fin N) {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M f π cur ord x.mem)
    (hrN : x.regs rN = N) (hrU : x.regs rU = u.val) :
    ∃ y, ExecWithin w dischargeInitCode x y 10 ∧
      CtxInv inst y ∧ y.mem = x.mem ∧
      y.regs rN = N ∧ y.regs rTwoN = x.regs rTwoN ∧ y.regs rEps = x.regs rEps ∧
      y.regs rEpsEnc = x.regs rEpsEnc ∧ y.regs rPos = x.regs rPos ∧ y.regs rU = u.val ∧
      y.regs rRel = 0 ∧ y.regs rCur = cur u ∧ y.regs rDelta = (f.excess u).toNat := by
  have hN1 := hctx.hN_le
  have hu := u.isLt
  have hf_curu : Fits w (curAddr inst.n + u.val) :=
    fits_addr hw (by unfold curAddr piAddr exAddr flowAddr scCostAddr capAddr; nlinarith)
  have hf_exu : Fits w (exAddr inst.n + u.val) :=
    fits_addr hw (by unfold exAddr flowAddr scCostAddr capAddr; nlinarith)
  have hf_mod : Fits w (if f.excess u < 0 then 1 else 0) := by
    split_ifs <;> exact fits_addr hw (by omega)
  have hf_div : Fits w (f.excess u).natAbs :=
    fits_val_of_ex_bound hw (by have := hctx.hex_bound f u; nlinarith)
  refine WP.exists_execWithin ?_
  unfold dischargeInitCode
  by_cases hneg : f.excess u < 0
  · wram_exec [hx.hcZero, hx.hbaseCur, hrU, hrep.hcur u, hx.hbaseEx, hrep.hex u, hx.hcTwo,
      Signed.encode_mod_two, hneg, hf_curu, hf_exu, hf_mod]
    refine ⟨hx.of_regs_mem (fun i _ hi2 => by
        wram_simp [reg_ne_of_le_22 hi2 (by decide : 23 ≤ rDelta.val),
          reg_ne_of_le_22 hi2 (by decide : 23 ≤ rAddr2.val),
          reg_ne_of_le_22 hi2 (by decide : 23 ≤ rEx.val),
          reg_ne_of_le_22 hi2 (by decide : 23 ≤ rAddr.val),
          reg_ne_of_le_22 hi2 (by decide : 23 ≤ rCur.val),
          reg_ne_of_le_22 hi2 (by decide : 23 ≤ rRel.val)]) (fun _ _ => rfl),
      rfl, by wram_simp [hrN], by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [hrU], by wram_simp, by wram_simp, by wram_simp; omega⟩
  · wram_exec [hx.hcZero, hx.hbaseCur, hrU, hrep.hcur u, hx.hbaseEx, hrep.hex u, hx.hcTwo,
      Signed.encode_mod_two, Signed.encode_div_two, hneg, hf_curu, hf_exu, hf_mod, hf_div]
    refine ⟨hx.of_regs_mem (fun i _ hi2 => by
        wram_simp [reg_ne_of_le_22 hi2 (by decide : 23 ≤ rDelta.val),
          reg_ne_of_le_22 hi2 (by decide : 23 ≤ rAddr2.val),
          reg_ne_of_le_22 hi2 (by decide : 23 ≤ rEx.val),
          reg_ne_of_le_22 hi2 (by decide : 23 ≤ rAddr.val),
          reg_ne_of_le_22 hi2 (by decide : 23 ≤ rCur.val),
          reg_ne_of_le_22 hi2 (by decide : 23 ≤ rRel.val)]) (fun _ _ => rfl),
      rfl, by wram_simp [hrN], by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [hrU], by wram_simp, by wram_simp, by wram_simp; omega⟩

private theorem dischargeLoop_spec (inst : CostFlowInstance) {N : ℕ} (M : CostNetwork (Fin N) ℤ)
    {w : ℕ} (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {ε : ℕ} (hε : 0 < ε) (hε_le : ε ≤ maxScaledCost M)
    {f₀ : (scaledNetwork M).Flow} {π₀ : Fin N → ℤ}
    (hopt₀ : IsEpsOptimal (scaledNetwork M) f₀ π₀ (2 * (ε : ℤ)))
    (hpi0_bound : ∀ z, (π₀ z).natAbs + 3 * (N - 1) * ε ≤ 6 * N * maxScaledCost M)
    {ord₀ : List (Fin N)} {pos₀ : ℕ} {u : Fin N} (hget : ord₀[pos₀]? = some u)
    {rel₀ : Fin N → ℕ} {nsp₀ : ℕ} :
    ∀ (fuel : ℕ) (r : DischargeResult (scaledNetwork M)) (x : Data 38),
      DischargeInv (scaledNetwork M) ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀ r →
      dischargeRank u r ≤ fuel →
      CtxInv inst x → RefineMemRep inst.n N M r.flow r.pi r.cur ord₀ x.mem →
      x.regs rN = N → x.regs rTwoN = 2 * N → x.regs rEpsEnc = Signed.encode (ε : ℤ) →
      x.regs rU = u.val → x.regs rCur = r.cur u → x.regs rDelta = (r.flow.excess u).toNat →
      x.regs rRel = (if r.didRelabel then 1 else 0) →
      let res := discharge (scaledNetwork M) ε u fuel r
      ∃ y, ExecWithin w (Code.loop (.lt cZero rDelta) dischargeBody) x y
          (99 * (uWork u r - uWork u res) + 101) ∧
        CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = 2 * N ∧
        y.regs rEps = x.regs rEps ∧ y.regs rEpsEnc = Signed.encode (ε : ℤ) ∧
        y.regs rPos = x.regs rPos ∧ y.regs rU = u.val ∧
        y.regs rRel = (if res.didRelabel then 1 else 0) ∧
        RefineMemRep inst.n N M res.flow res.pi res.cur ord₀ y.mem
  | 0, r, x, _, hrank, hx, hrep, hrN, hr2N, hrEE, hrU, _, hrDel, hrRel => by
    unfold dischargeRank at hrank
    have hnot : ¬ 0 < r.flow.excess u := fun hpos => by simp [hpos] at hrank
    have hdel0 : x.regs rDelta = 0 := by rw [hrDel]; omega
    exact ⟨x, (ExecWithin.loop_exit (by simp [Cond.holds_lt, hx.hcZero, hdel0])).mono (by omega),
      hx, hrN, hr2N, rfl, hrEE, rfl, hrU, hrRel, hrep⟩
  | fuel + 1, r, x, hinv, hrank, hx, hrep, hrN, hr2N, hrEE, hrU, hrCur, hrDel, hrRel => by
    dsimp only
    rw [discharge_succ_eq]
    by_cases hact : 0 < r.flow.excess u
    · have hcond : Cond.Holds (.lt cZero rDelta) x := by
        simp only [Cond.holds_lt, hx.hcZero, hrDel]; omega
      have hpi_abs : ∀ z, (r.pi z).natAbs ≤ 6 * N * maxScaledCost M := fun z => by
        rw [hinv.piTrack z]
        have h1 := Int.natAbs_sub_le (π₀ z) ((r.relCount z : ℤ) * (ε : ℤ))
        have h2 : ((r.relCount z : ℤ) * (ε : ℤ)).natAbs = r.relCount z * ε := by
          rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
        have h3 : r.relCount z * ε ≤ 3 * (N - 1) * ε := Nat.mul_le_mul_right ε (hinv.relBound z)
        have h4 := hpi0_bound z
        omega
      let r₁ := discharge (scaledNetwork M) ε u 1 r
      obtain ⟨hinv₁, hrank₁, hdrop_or_done, huw₁, _⟩ :=
        discharge_step_inv hε hopt₀ hget r hinv hact
      have hbody : ∃ x₁, ExecWithin w dischargeBody x x₁ 97 ∧
          CtxInv inst x₁ ∧ x₁.regs rN = N ∧ x₁.regs rTwoN = 2 * N ∧
          x₁.regs rEps = x.regs rEps ∧ x₁.regs rEpsEnc = Signed.encode (ε : ℤ) ∧
          x₁.regs rPos = x.regs rPos ∧ x₁.regs rU = u.val ∧
          x₁.regs rCur = r₁.cur u ∧ x₁.regs rDelta = (r₁.flow.excess u).toNat ∧
          x₁.regs rRel = (if r₁.didRelabel then 1 else 0) ∧
          RefineMemRep inst.n N M r₁.flow r₁.pi r₁.cur ord₀ x₁.mem := by
        by_cases hlt : r.cur u < 2 * N
        · obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_n, hx₁_2n, hx₁_e, hx₁_ee, hx₁_pos, hx₁_u, hx₁_rel,
            hx₁_cur, hx₁_del, hx₁_rep⟩ :=
            dischargeSlotCode_spec inst M hw hctx (ε := ε) u r hlt hact
              (fun hadm => admissible_ne_endpoints hinv.ordOk hadm) hpi_abs hx hrep hrN hrU hrCur
              hrDel
          have hdid_eq : r₁.didRelabel = r.didRelabel := by
            simp only [r₁, discharge, hact, hlt, ↓reduceIte, ↓reduceDIte]; split_ifs <;> rfl
          have hbr := ExecWithin.branch_neg (cond := .eq rCur rTwoN) (pos := relabelStepCode)
            (by simp only [Cond.holds_eq, hrCur, hr2N]; omega) hx₁_ex
          exact ⟨x₁, hbr.mono (by omega), hx₁_c, hx₁_n, hx₁_2n.trans hr2N, hx₁_e,
            hx₁_ee.trans hrEE, hx₁_pos, hx₁_u, hx₁_cur, hx₁_del,
            hx₁_rel.trans (by rw [hrRel, hdid_eq]), hx₁_rep⟩
        · have hcur_eq : r.cur u = 2 * N := le_antisymm (hinv.curLe u) (not_lt.mp hlt)
          obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_n, hx₁_2n, hx₁_e, hx₁_ee, hx₁_pos, hx₁_u, hx₁_del,
            hx₁_cur, hx₁_rel, hx₁_rep⟩ :=
            relabelStepCode_spec inst M hw hctx hε_le hpi_abs u hx hrep hrN hrU hrEE
          have hbr := ExecWithin.branch_pos (cond := .eq rCur rTwoN) (neg := dischargeSlotCode)
            (by simp only [Cond.holds_eq, hrCur, hr2N, hcur_eq]) hx₁_ex
          refine ⟨x₁, hbr.mono (by omega), hx₁_c, hx₁_n, hx₁_2n.trans hr2N, hx₁_e, hx₁_ee,
            hx₁_pos, hx₁_u, ?_, ?_, ?_, ?_⟩
          · simpa only [r₁, discharge, hact, hlt, ↓reduceIte, ↓reduceDIte, Function.update_self]
              using hx₁_cur
          · simpa only [r₁, discharge, hact, hlt, ↓reduceIte, ↓reduceDIte]
              using hx₁_del.trans hrDel
          · simpa only [r₁, discharge, hact, hlt, ↓reduceIte, ↓reduceDIte] using hx₁_rel
          · simpa only [r₁, discharge, hact, hlt, ↓reduceIte, ↓reduceDIte] using hx₁_rep
      obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_n, hx₁_2n, hx₁_e, hx₁_ee, hx₁_pos, hx₁_u, hx₁_cur, hx₁_del,
        hx₁_rel, hx₁_rep⟩ := hbody
      rcases hdrop_or_done with hle0 | hdrop
      · have hnot₁ : ¬ 0 < r₁.flow.excess u := not_lt.mpr hle0
        rw [discharge_of_not_pos (scaledNetwork M) ε u r₁ hnot₁ fuel]
        have hdel0 : x₁.regs rDelta = 0 := by rw [hx₁_del]; omega
        have hexit := ExecWithin.loop_exit (w := w) (x := x₁) (cond := .lt cZero rDelta)
          (body := dischargeBody) (by simp [Cond.holds_lt, hx₁_c.hcZero, hdel0])
        exact ⟨x₁, (ExecWithin.loop_iter hcond hx₁_ex hexit).mono (by omega),
          hx₁_c, hx₁_n, hx₁_2n, hx₁_e, hx₁_ee, hx₁_pos, hx₁_u, hx₁_rel, hx₁_rep⟩
      · obtain ⟨y, hy_ex, hy_c, hy_n, hy_2n, hy_e, hy_ee, hy_pos, hy_u, hy_rel, hy_rep⟩ :=
          dischargeLoop_spec inst M hw hctx hε hε_le hopt₀ hpi0_bound hget fuel r₁ x₁ hinv₁
            (by dsimp only [r₁]; omega) hx₁_c hx₁_rep hx₁_n hx₁_2n hx₁_ee hx₁_u hx₁_cur hx₁_del
            hx₁_rel
        have huw_end : uWork u (discharge (scaledNetwork M) ε u fuel r₁) ≤ uWork u r₁ :=
          (discharge_cur_other_and_uWork hε hopt₀ hget fuel r₁ hinv₁).1
        refine ⟨y, (ExecWithin.loop_iter hcond hx₁_ex hy_ex).mono (by dsimp only [r₁] at *; omega),
          hy_c, hy_n, hy_2n, hy_e.trans hx₁_e, hy_ee, hy_pos.trans hx₁_pos, hy_u, hy_rel, hy_rep⟩
    · rw [discharge_of_not_pos (scaledNetwork M) ε u r hact 1,
        discharge_of_not_pos (scaledNetwork M) ε u r hact fuel]
      have hdel0 : x.regs rDelta = 0 := by rw [hrDel]; omega
      exact ⟨x, (ExecWithin.loop_exit (by simp [Cond.holds_lt, hx.hcZero, hdel0])).mono (by omega),
        hx, hrN, hr2N, rfl, hrEE, rfl, hrU, hrRel, hrep⟩

private theorem refineInv_cur_getElem? {N : ℕ} {M : CostNetwork (Fin N) ℤ} {ε : ℕ}
    {f₀ : M.Flow} {π₀ : Fin N → ℤ} {st : RefineState M}
    (hinv : RefineInv M ε f₀ π₀ st) (hpos : st.pos < N) :
    have hlen : st.ord.length = N := ord_length_eq hinv.ordOk.1 hinv.ordOk.2.1
    st.ord[st.pos]? = some (st.ord[st.pos]'(hlen.symm ▸ hpos)) :=
  List.getElem?_eq_getElem _

private theorem dischargeCode_spec (inst : CostFlowInstance) {N : ℕ} (M : CostNetwork (Fin N) ℤ)
    {w : ℕ} (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {ε : ℕ} (hε : 0 < ε) (hε_le : ε ≤ maxScaledCost M)
    {f₀ : (scaledNetwork M).Flow} {π₀ : Fin N → ℤ}
    (hopt₀ : IsEpsOptimal (scaledNetwork M) f₀ π₀ (2 * (ε : ℤ)))
    (hpi0_bound : ∀ z, (π₀ z).natAbs + 3 * (N - 1) * ε ≤ 6 * N * maxScaledCost M)
    {st : RefineState (scaledNetwork M)} (hinv : RefineInv (scaledNetwork M) ε f₀ π₀ st)
    (hpos : st.pos < N) {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M st.flow st.pi st.cur st.ord x.mem)
    (hrN : x.regs rN = N) (hr2N : x.regs rTwoN = 2 * N)
    (hrEE : x.regs rEpsEnc = Signed.encode (ε : ℤ)) (hrPos : x.regs rPos = st.pos)
    (hrU : x.regs rU = (st.ord[st.pos]'(by
      rw [ord_length_eq hinv.ordOk.1 hinv.ordOk.2.1]; exact hpos)).val) :
    let hlen : st.ord.length = N := ord_length_eq hinv.ordOk.1 hinv.ordOk.2.1
    let u := st.ord[st.pos]'(hlen.symm ▸ hpos)
    let r₀ : DischargeResult (scaledNetwork M) :=
      ⟨st.flow, st.pi, st.cur, st.relCount, st.nonsatPushes, false⟩
    let res := discharge (scaledNetwork M) ε u ((3 * N + 1) * (2 * N + 1) + 2) r₀
    ∃ y, ExecWithin w dischargeCode x y (99 * (uWork u r₀ - uWork u res) + 112) ∧
      CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = 2 * N ∧
      y.regs rEps = x.regs rEps ∧ y.regs rEpsEnc = Signed.encode (ε : ℤ) ∧
      y.regs rPos = st.pos ∧ y.regs rU = u.val ∧
      y.regs rRel = (if res.didRelabel then 1 else 0) ∧
      RefineMemRep inst.n N M res.flow res.pi res.cur st.ord y.mem := by
  let u := st.ord[st.pos]'((ord_length_eq hinv.ordOk.1 hinv.ordOk.2.1).symm ▸ hpos)
  let r₀ : DischargeResult (scaledNetwork M) :=
    ⟨st.flow, st.pi, st.cur, st.relCount, st.nonsatPushes, false⟩
  obtain ⟨hr₀_inv, hr₀_rank⟩ := refineInv_to_dischargeInit hinv u
  obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_mem, hx₁_n, hx₁_2n, hx₁_e, hx₁_ee, hx₁_pos, hx₁_u, hx₁_rel,
    hx₁_cur, hx₁_del⟩ := dischargeInitCode_spec inst M hw hctx u hx hrep hrN hrU
  obtain ⟨y, hy_ex, hy_c, hy_n, hy_2n, hy_e, hy_ee, hy_pos, hy_u, hy_rel, hy_rep⟩ :=
    dischargeLoop_spec inst M hw hctx hε hε_le hopt₀ hpi0_bound (refineInv_cur_getElem? hinv hpos)
      ((3 * N + 1) * (2 * N + 1) + 2) r₀ x₁ hr₀_inv hr₀_rank hx₁_c (hx₁_mem.symm ▸ hrep)
      hx₁_n (hx₁_2n.trans hr2N) (hx₁_ee.trans hrEE) hx₁_u hx₁_cur hx₁_del
      (by simpa [r₀] using hx₁_rel)
  exact ⟨y, (hx₁_ex.seq hy_ex).mono (by dsimp only [u, r₀]; omega), hy_c, hy_n, hy_2n,
    hy_e.trans hx₁_e, hy_ee, hy_pos.trans (hx₁_pos.trans hrPos), hy_u, hy_rel, hy_rep⟩

private theorem moveToFront_getElem? {α : Type*} {ord : List α} {pos : ℕ} {u : α}
    (hget : ord[pos]? = some u) (i : ℕ) :
    (moveToFront ord pos)[i]? =
      if i = 0 then some u else if i ≤ pos then ord[i - 1]? else ord[i]? := by
  have hpos_lt : pos < ord.length := (List.getElem?_eq_some_iff.mp hget).1
  rw [moveToFront_eq_cons hget]
  cases i with
  | zero => rfl
  | succ j =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, List.getElem?_cons_succ, Nat.add_sub_cancel]
    have hlen_take : (ord.take pos).length = pos := List.length_take_of_le hpos_lt.le
    by_cases hj : j < pos
    · have hle : j + 1 ≤ pos := by omega
      rw [ite_eq_left hle, List.getElem?_append_left (by omega), List.getElem?_take_of_lt hj]
    · have hnot : ¬ j + 1 ≤ pos := by omega
      rw [ite_eq_right hnot, List.getElem?_append_right (by omega), hlen_take, List.getElem?_drop]
      congr 1; omega

private theorem shiftOrderLoop_spec (inst : CostFlowInstance) {N : ℕ}
    (M : CostNetwork (Fin N) ℤ) {w : ℕ} (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {ord : List (Fin N)} (hlen : ord.length = N) {pos : ℕ} (hpos : pos < N)
    {m0 : ℕ → ℕ}
    (hord0 : ∀ (i : ℕ), i < N → ∀ z : Fin N, ord[i]? = some z →
      m0 (ordAddr inst.n + i) = z.val) :
    ∀ (k : ℕ), k ≤ pos → ∀ (x : Data 38),
      CtxInv inst x → x.regs rIdx = k →
      (∀ a, a < ordAddr inst.n ∨ ordAddr inst.n + N ≤ a → x.mem a = m0 a) →
      (∀ (i : ℕ), i < k → ∀ (z : Fin N), ord[i]? = some z → x.mem (ordAddr inst.n + i) = z.val) →
      (∀ (i : ℕ), k < i → i ≤ pos → ∀ (z : Fin N),
        ord[i - 1]? = some z → x.mem (ordAddr inst.n + i) = z.val) →
      (∀ (i : ℕ), pos < i → i < N → ∀ (z : Fin N),
        ord[i]? = some z → x.mem (ordAddr inst.n + i) = z.val) →
      ∃ y, ExecWithin w (Code.loop (.lt cZero rIdx) shiftOrderBody) x y (8 * k + 2) ∧
        CtxInv inst y ∧ y.regs rN = x.regs rN ∧ y.regs rTwoN = x.regs rTwoN ∧
        y.regs rEps = x.regs rEps ∧ y.regs rEpsEnc = x.regs rEpsEnc ∧
        y.regs rU = x.regs rU ∧
        (∀ a, a < ordAddr inst.n ∨ ordAddr inst.n + N ≤ a → y.mem a = m0 a) ∧
        (∀ (i : ℕ), 0 < i → i ≤ pos → ∀ (z : Fin N),
          ord[i - 1]? = some z → y.mem (ordAddr inst.n + i) = z.val) ∧
        (∀ (i : ℕ), pos < i → i < N → ∀ (z : Fin N),
          ord[i]? = some z → y.mem (ordAddr inst.n + i) = z.val)
  | 0, _, x, hx, hidx, hout, _, hmid, hhi =>
    ⟨x, (ExecWithin.loop_exit (by simp [Cond.holds_lt, hx.hcZero, hidx])).mono (by omega),
      hx, rfl, rfl, rfl, rfl, rfl, hout, hmid, hhi⟩
  | k + 1, hk, x, hx, hidx, hout, hlo, hmid, hhi => by
    have hN1 := hctx.hN_le
    have hlt_k : k < ord.length := by omega
    set z0 := ord[k]'hlt_k
    have hget_k : ord[k]? = some z0 := List.getElem?_eq_getElem hlt_k
    have hmk : x.mem (ordAddr inst.n + k) = z0.val := hlo k (by omega) z0 hget_k
    have hf_a1 : Fits w (ordAddr inst.n + k) :=
      fits_addr hw (by unfold ordAddr curAddr piAddr exAddr flowAddr scCostAddr capAddr; nlinarith)
    have hf_a2 : Fits w (ordAddr inst.n + (k + 1)) :=
      fits_addr hw (by unfold ordAddr curAddr piAddr exAddr flowAddr scCostAddr capAddr; nlinarith)
    have hf_k : Fits w k := fits_addr hw (by nlinarith)
    have hge_w : capAddr inst.n ≤ ordAddr inst.n + (k + 1) := by
      unfold ordAddr curAddr piAddr exAddr flowAddr scCostAddr; omega
    have hstep : ∃ x₁, ExecWithin w shiftOrderBody x x₁ 6 ∧ CtxInv inst x₁ ∧
        x₁.regs rIdx = k ∧ x₁.regs rN = x.regs rN ∧ x₁.regs rTwoN = x.regs rTwoN ∧
        x₁.regs rEps = x.regs rEps ∧ x₁.regs rEpsEnc = x.regs rEpsEnc ∧ x₁.regs rU = x.regs rU ∧
        x₁.mem = Function.update x.mem (ordAddr inst.n + (k + 1)) z0.val := by
      refine WP.exists_execWithin ?_
      wram_exec [shiftOrderBody, hidx, hx.hcOne, show k + 1 - 1 = k by omega, hx.hbaseOrd, hmk,
        hf_k, hf_a1, hf_a2]
      refine ⟨hx.of_regs_mem (fun i _ hi2 => by
          wram_simp [reg_ne_of_le_22 hi2 (by decide : 23 ≤ rIdx.val),
            reg_ne_of_le_22 hi2 (by decide : 23 ≤ rAddr.val),
            reg_ne_of_le_22 hi2 (by decide : 23 ≤ rEx.val),
            reg_ne_of_le_22 hi2 (by decide : 23 ≤ rAddr2.val)])
          (fun a ha => by
            rw [Data.set_mem, Data.write_mem_of_ne (by omega)]
            rfl),
        by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, rfl⟩
    obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_idx, hx₁_n, hx₁_2n, hx₁_e, hx₁_ee, hx₁_u, hx₁_mem⟩ := hstep
    obtain ⟨y, hy_ex, hy_c, hy_n, hy_2n, hy_e, hy_ee, hy_u, hy_out, hy_mid, hy_hi⟩ :=
      shiftOrderLoop_spec inst M hw hctx hlen hpos hord0 k (by omega) x₁ hx₁_c hx₁_idx
        (fun a ha => by
          rw [hx₁_mem, Function.update_of_ne (by omega)]
          exact hout a ha)
        (fun i hi z hg => by
          rw [hx₁_mem, Function.update_of_ne (by omega)]
          exact hlo i (by omega) z hg)
        (fun i hi1 hi2 z hg => by
          rw [hx₁_mem]
          by_cases heq : i = k + 1
          · subst heq
            simp only [Nat.add_sub_cancel, hget_k, Option.some.injEq] at hg
            rw [Function.update_self, hg]
          · rw [Function.update_of_ne (by omega)]
            exact hmid i (by omega) hi2 z hg)
        (fun i hi1 hi2 z hg => by
          rw [hx₁_mem, Function.update_of_ne (by omega)]
          exact hhi i hi1 hi2 z hg)
    have hcond : Cond.Holds (.lt cZero rIdx) x := by simp [Cond.holds_lt, hx.hcZero, hidx]
    exact ⟨y, (ExecWithin.loop_iter hcond hx₁_ex hy_ex).mono (by omega),
      hy_c, hy_n.trans hx₁_n, hy_2n.trans hx₁_2n, hy_e.trans hx₁_e, hy_ee.trans hx₁_ee,
      hy_u.trans hx₁_u, hy_out, hy_mid, hy_hi⟩

private theorem shiftOrderCode_spec (inst : CostFlowInstance) {N : ℕ} (M : CostNetwork (Fin N) ℤ)
    {w : ℕ} (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (hlen : ord.length = N) {pos : ℕ} (hpos : pos < N) (u : Fin N) (hget : ord[pos]? = some u)
    {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M f π cur ord x.mem)
    (hrN : x.regs rN = N) (hr2N : x.regs rTwoN = 2 * N)
    (hrPos : x.regs rPos = pos) (hrU : x.regs rU = u.val) :
    ∃ y, ExecWithin w shiftOrderCode x y (8 * pos + 6) ∧
      CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = 2 * N ∧
      y.regs rEps = x.regs rEps ∧ y.regs rEpsEnc = x.regs rEpsEnc ∧
      y.regs rPos = 1 ∧
      RefineMemRep inst.n N M f π cur (moveToFront ord pos) y.mem := by
  have hN1 := hctx.hN_le
  have hsq : N * N ≤ (inst.n + 1) * (inst.n + 1) := Nat.mul_le_mul hN1 hN1
  have hcopy : ExecWithin (B := .standard) w (ram[ rIdx ← rPos ]) x (x.set rIdx pos) 1 := by
    simpa only [hrPos] using ExecWithin.copy (B := .standard) (w := w) (x := x) (d := rIdx)
      (s := rPos)
  obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_n, hx₁_2n, hx₁_e, hx₁_ee, hx₁_u, hx₁_out, hx₁_mid, hx₁_hi⟩ :=
    shiftOrderLoop_spec inst M hw hctx hlen hpos hrep.hord pos le_rfl (x.set rIdx pos)
      (hx.set (by decide) _) (by simp) (fun _ _ => rfl)
      (fun i hi z hg => hrep.hord i (by omega) z hg)
      (fun _ hi1 hi2 _ _ => by omega)
      (fun i _ hi2 z hg => hrep.hord i hi2 z hg)
  simp only [Data.set_regs_of_ne (by decide : rN ≠ rIdx),
    Data.set_regs_of_ne (by decide : rTwoN ≠ rIdx),
    Data.set_regs_of_ne (by decide : rEps ≠ rIdx),
    Data.set_regs_of_ne (by decide : rEpsEnc ≠ rIdx),
    Data.set_regs_of_ne (by decide : rU ≠ rIdx)] at hx₁_n hx₁_2n hx₁_e hx₁_ee hx₁_u
  have hge_ord : capAddr inst.n ≤ ordAddr inst.n := by
    unfold ordAddr curAddr piAddr exAddr flowAddr scCostAddr; omega
  have hst : ExecWithin (B := .standard) w (ram[ *baseOrd ← rU ]) x₁
      (x₁.write (ordAddr inst.n) u.val) 1 := by
    simpa only [hx₁_c.hbaseOrd, hx₁_u, hrU] using
      ExecWithin.store (B := .standard) (w := w) (x := x₁) (a := baseOrd) (s := rU)
  let x₂ := x₁.write (ordAddr inst.n) u.val
  have hx₂_c : CtxInv inst x₂ := hx₁_c.write_ge hge_ord u.val
  have hp1 : ExecWithin (B := .standard) w (ram[ rPos ← cOne ]) x₂ (x₂.set rPos 1) 1 := by
    simpa only [hx₂_c.hcOne] using
      ExecWithin.copy (B := .standard) (w := w) (x := x₂) (d := rPos) (s := cOne)
  refine ⟨x₂.set rPos 1, (hcopy.seq (hx₁_ex.seq (hst.seq hp1))).mono (by omega),
    hx₂_c.set (by decide) _, by wram_simp [x₂, hx₁_n, hrN], by wram_simp [x₂, hx₁_2n, hr2N],
    by wram_simp [x₂, hx₁_e], by wram_simp [x₂, hx₁_ee], by wram_simp, ?_⟩
  have hmem_eq : ∀ a < ordAddr inst.n, (x₂.set rPos 1).mem a = x.mem a := fun a ha => by
    rw [Data.set_mem, Data.write_mem_of_ne (by omega)]
    exact hx₁_out a (Or.inl ha)
  refine hrep.of_agree_lt_pi hN1
    (fun a ha => hmem_eq a (by unfold ordAddr curAddr; omega))
    (fun z => by
      have := z.isLt
      rw [hmem_eq _ (by unfold ordAddr curAddr; omega)]
      exact hrep.hpi z)
    (fun z => by
      have := z.isLt
      rw [hmem_eq _ (by unfold ordAddr; omega)]
      exact hrep.hcur z)
    (fun i hi z hg => ?_)
  rw [moveToFront_getElem? hget i] at hg
  by_cases hi0 : i = 0
  · subst hi0
    simp only [↓reduceIte, Option.some.injEq] at hg
    rw [Nat.add_zero, Data.set_mem, Data.write_mem_self, hg]
  · rw [Data.set_mem, Data.write_mem_of_ne (by omega)]
    by_cases hle : i ≤ pos
    · simp only [hi0, hle, ↓reduceIte] at hg
      exact hx₁_mid i (by omega) hle z hg
    · simp only [hi0, hle, ↓reduceIte] at hg
      exact hx₁_hi i (by omega) hi z hg

private def outerPot {N : ℕ} {M : CostNetwork (Fin N) ℤ} (st : RefineState M) : ℕ :=
  99 * totalWork st + 125 * refineRank st + (8 * N + 12) * remRel st

private theorem outerRefineBody_spec (inst : CostFlowInstance) {N : ℕ}
    (M : CostNetwork (Fin N) ℤ) {w : ℕ} (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {ε : ℕ} (hε : 0 < ε) (hε_le : ε ≤ maxScaledCost M)
    {f₀ : (scaledNetwork M).Flow} {π₀ : Fin N → ℤ}
    (hopt₀ : IsEpsOptimal (scaledNetwork M) f₀ π₀ (2 * (ε : ℤ)))
    (hpi0_bound : ∀ z, (π₀ z).natAbs + 3 * (N - 1) * ε ≤ 6 * N * maxScaledCost M)
    {st : RefineState (scaledNetwork M)} (hinv : RefineInv (scaledNetwork M) ε f₀ π₀ st)
    (hpos : st.pos < N) {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M st.flow st.pi st.cur st.ord x.mem)
    (hrN : x.regs rN = N) (hr2N : x.regs rTwoN = 2 * N)
    (hrEE : x.regs rEpsEnc = Signed.encode (ε : ℤ)) (hrPos : x.regs rPos = st.pos) :
    let st₁ := refineLoop (scaledNetwork M) ε 1 st
    ∃ y T, ExecWithin w outerRefineBody x y T ∧ T + 2 + outerPot st₁ ≤ outerPot st ∧
      CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = 2 * N ∧
      y.regs rEps = x.regs rEps ∧ y.regs rEpsEnc = Signed.encode (ε : ℤ) ∧
      y.regs rPos = st₁.pos ∧
      RefineMemRep inst.n N M st₁.flow st₁.pi st₁.cur st₁.ord y.mem := by
  have hN1 := hctx.hN_le
  have hlen : st.ord.length = N := ord_length_eq hinv.ordOk.1 hinv.ordOk.2.1
  let u := st.ord[st.pos]'(hlen.symm ▸ hpos)
  have hget : st.ord[st.pos]? = some u := refineInv_cur_getElem? hinv hpos
  have hord_u : x.mem (ordAddr inst.n + st.pos) = u.val := hrep.hord st.pos hpos u hget
  have hf_ord : Fits w (ordAddr inst.n + st.pos) :=
    fits_addr hw (by unfold ordAddr curAddr piAddr exAddr flowAddr scCostAddr capAddr; nlinarith)
  have h1 : ExecWithin (B := .standard) w (ram[ rAddr ← baseOrd + rPos ]) x
      (x.set rAddr (ordAddr inst.n + st.pos)) 1 := by
    have h := ExecWithin.bin (w := w) (x := x) (f := .add) (d := rAddr) (i := baseOrd) (j := rPos)
      (by simpa [BinOp.eval, hx.hbaseOrd, hrPos] using hf_ord)
    simpa [BinOp.eval, hx.hbaseOrd, hrPos] using h
  let x₀ := x.set rAddr (ordAddr inst.n + st.pos)
  have h2 : ExecWithin (B := .standard) w (ram[ rU ← *rAddr ]) x₀ (x₀.set rU u.val) 1 := by
    have h := ExecWithin.load (B := .standard) (w := w) (x := x₀) (d := rU) (a := rAddr)
    simpa [x₀, hord_u] using h
  let x₁ := x₀.set rU u.val
  have hx₁_c : CtxInv inst x₁ := (hx.set (by decide) _).set (by decide) _
  obtain ⟨x₂, hx₂_ex, hx₂_c, hx₂_n, hx₂_2n, hx₂_e, hx₂_ee, hx₂_pos, hx₂_u, hx₂_rel, hx₂_rep⟩ :=
    dischargeCode_spec inst M hw hctx hε hε_le hopt₀ hpi0_bound hinv hpos hx₁_c
      (by simpa only [x₁, x₀, Data.set_mem] using hrep)
      (by wram_simp [x₁, x₀, hrN]) (by wram_simp [x₁, x₀, hr2N])
      (by wram_simp [x₁, x₀, hrEE]) (by wram_simp [x₁, x₀, hrPos]) (by simp [x₁, u])
  simp only [x₁, x₀, Data.set_regs_of_ne (by decide : rEps ≠ rU),
    Data.set_regs_of_ne (by decide : rEps ≠ rAddr)] at hx₂_e
  let r₀ : DischargeResult (scaledNetwork M) :=
    ⟨st.flow, st.pi, st.cur, st.relCount, st.nonsatPushes, false⟩
  let res := discharge (scaledNetwork M) ε u ((3 * N + 1) * (2 * N + 1) + 2) r₀
  obtain ⟨_, hrank_lt, htw_le, htw_diff, hrem_step⟩ := refine_step_inv hε hopt₀ st hinv hpos
  change refineRank (refineLoop (scaledNetwork M) ε 1 st) < refineRank st at hrank_lt
  change totalWork (refineLoop (scaledNetwork M) ε 1 st) ≤ totalWork st at htw_le
  change totalWork st - totalWork (refineLoop (scaledNetwork M) ε 1 st) =
    uWork u r₀ - uWork u res at htw_diff
  change (if res.didRelabel then
      remRel (refineLoop (scaledNetwork M) ε 1 st) + 1 ≤ remRel st
    else remRel (refineLoop (scaledNetwork M) ε 1 st) = remRel st) at hrem_step
  have hst1_eq : refineLoop (scaledNetwork M) ε 1 st = refineNext st res :=
    refineLoop_one_eq (M := scaledNetwork M) (ε := ε) hpos hget
  have htw99 : 99 * (uWork u r₀ - uWork u res) +
      99 * totalWork (refineLoop (scaledNetwork M) ε 1 st) = 99 * totalWork st := by
    rw [← htw_diff, ← Nat.mul_add, Nat.sub_add_cancel htw_le]
  cases hdid : res.didRelabel
  · have hx₂_rel0 : x₂.regs rRel = 0 := by
      simpa only [res, u, r₀, hdid, Bool.false_eq_true, ↓reduceIte] using hx₂_rel
    simp only [hdid, Bool.false_eq_true, ↓reduceIte, refineNext] at hrem_step hst1_eq
    have hf_p1 : Fits w (st.pos + 1) := fits_addr hw (by nlinarith)
    have hinc := exec_inc_reg hx₂_c rPos hx₂_pos hf_p1
    have hbr := ExecWithin.branch_neg (cond := .eq rRel cOne) (pos := shiftOrderCode)
      (by simp [Cond.holds_eq, hx₂_rel0, hx₂_c.hcOne]) hinc
    refine ⟨x₂.set rPos (st.pos + 1), 99 * (uWork u r₀ - uWork u res) + 117,
      (h1.seq (h2.seq (hx₂_ex.seq hbr))).mono (by dsimp only [u, r₀, res]; omega), ?_,
      hx₂_c.set (by decide) _, by wram_simp [hx₂_n], by wram_simp [hx₂_2n], by wram_simp [hx₂_e],
      by wram_simp [hx₂_ee],
      by
        rw [hst1_eq]
        wram_simp,
      by
        rw [hst1_eq]
        simpa only [Data.set_mem] using hx₂_rep⟩
    unfold outerPot
    rw [hrem_step]
    omega
  · have hx₂_rel1 : x₂.regs rRel = 1 := by simpa only [res, u, r₀, hdid, ↓reduceIte] using hx₂_rel
    simp only [hdid, ↓reduceIte, refineNext] at hrem_step hst1_eq
    obtain ⟨y, hy_ex, hy_c, hy_n, hy_2n, hy_e, hy_ee, hy_pos, hy_rep⟩ :=
      shiftOrderCode_spec inst M hw hctx hlen hpos u hget hx₂_c hx₂_rep hx₂_n hx₂_2n hx₂_pos hx₂_u
    have hbr := ExecWithin.branch_pos (cond := .eq rRel cOne) (neg := ram[ rPos ← rPos + cOne ])
      (by simp [Cond.holds_eq, hx₂_rel1, hx₂_c.hcOne]) hy_ex
    refine ⟨y, 99 * (uWork u r₀ - uWork u res) + 8 * st.pos + 121,
      (h1.seq (h2.seq (hx₂_ex.seq hbr))).mono (by dsimp only [u, r₀, res]; omega), ?_,
      hy_c, hy_n, hy_2n, hy_e.trans hx₂_e, hy_ee.trans hx₂_ee,
      hst1_eq ▸ hy_pos, hst1_eq ▸ hy_rep⟩
    unfold outerPot
    have hmul : (8 * N + 12) * remRel (refineLoop (scaledNetwork M) ε 1 st) + (8 * N + 12) ≤
        (8 * N + 12) * remRel st := by
      have := Nat.mul_le_mul_left (8 * N + 12) hrem_step
      rw [Nat.mul_add, mul_one] at this
      exact this
    omega

private theorem refineLoopCode_spec (inst : CostFlowInstance) {N : ℕ}
    (M : CostNetwork (Fin N) ℤ) {w : ℕ} (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {ε : ℕ} (hε : 0 < ε) (hε_le : ε ≤ maxScaledCost M)
    {f₀ : (scaledNetwork M).Flow} {π₀ : Fin N → ℤ}
    (hopt₀ : IsEpsOptimal (scaledNetwork M) f₀ π₀ (2 * (ε : ℤ)))
    (hpi0_bound : ∀ z, (π₀ z).natAbs + 3 * (N - 1) * ε ≤ 6 * N * maxScaledCost M) :
    ∀ (fuel : ℕ) (st : RefineState (scaledNetwork M)) (x : Data 38),
      RefineInv (scaledNetwork M) ε f₀ π₀ st → refineRank st ≤ fuel →
      CtxInv inst x → RefineMemRep inst.n N M st.flow st.pi st.cur st.ord x.mem →
      x.regs rN = N → x.regs rTwoN = 2 * N → x.regs rEpsEnc = Signed.encode (ε : ℤ) →
      x.regs rPos = st.pos →
      let st' := refineLoop (scaledNetwork M) ε fuel st
      ∃ y, ExecWithin w (Code.loop (.lt rPos rN) outerRefineBody) x y (outerPot st + 2) ∧
        CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = 2 * N ∧
        y.regs rEps = x.regs rEps ∧ y.regs rEpsEnc = Signed.encode (ε : ℤ) ∧
        RefineMemRep inst.n N M st'.flow st'.pi st'.cur st'.ord y.mem
  | 0, st, x, hinv, hrank, hx, hrep, hrN, hr2N, hrEE, hrPos => by
    unfold refineRank at hrank
    have hle := hinv.posLe
    have hsub : N - st.pos ≤ 0 := Nat.le_of_add_left_le hrank
    exact ⟨x, (ExecWithin.loop_exit (by simp only [Cond.holds_lt, hrPos, hrN]; omega)).mono
        (by omega), hx, hrN, hr2N, rfl, hrEE, hrep⟩
  | fuel + 1, st, x, hinv, hrank, hx, hrep, hrN, hr2N, hrEE, hrPos => by
    dsimp only
    rw [refineLoop_succ_eq]
    by_cases hpos : st.pos < N
    · have hcond : Cond.Holds (.lt rPos rN) x := by
        simp only [Cond.holds_lt, hrPos, hrN]; exact hpos
      obtain ⟨hinv₁, hrank₁, _, _, _⟩ := refine_step_inv hε hopt₀ st hinv hpos
      obtain ⟨x₁, T, hx₁_ex, hpot, hx₁_c, hx₁_n, hx₁_2n, hx₁_e, hx₁_ee, hx₁_pos, hx₁_rep⟩ :=
        outerRefineBody_spec inst M hw hctx hε hε_le hopt₀ hpi0_bound hinv hpos hx hrep hrN hr2N
          hrEE hrPos
      obtain ⟨y, hy_ex, hy_c, hy_n, hy_2n, hy_e, hy_ee, hy_rep⟩ :=
        refineLoopCode_spec inst M hw hctx hε hε_le hopt₀ hpi0_bound fuel
          (refineLoop (scaledNetwork M) ε 1 st) x₁ hinv₁ (by omega) hx₁_c hx₁_rep hx₁_n hx₁_2n
          hx₁_ee hx₁_pos
      exact ⟨y, (ExecWithin.loop_iter hcond hx₁_ex hy_ex).mono (by omega),
        hy_c, hy_n, hy_2n, hy_e.trans hx₁_e, hy_ee, hy_rep⟩
    · rw [refineLoop_of_not_lt (scaledNetwork M) ε st hpos 1,
        refineLoop_of_not_lt (scaledNetwork M) ε st hpos fuel]
      exact ⟨x, (ExecWithin.loop_exit (by simp only [Cond.holds_lt, hrPos, hrN]; exact hpos)).mono
        (by omega), hx, hrN, hr2N, rfl, hrEE, hrep⟩

private theorem refineCode_spec (inst : CostFlowInstance) {N : ℕ} (M : CostNetwork (Fin N) ℤ)
    {w : ℕ} (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {ε : ℕ} (hε : 0 < ε) (hε_le : ε ≤ maxScaledCost M)
    {f₀ : (scaledNetwork M).Flow} {π₀ : Fin N → ℤ}
    (hopt₀ : IsEpsOptimal (scaledNetwork M) f₀ π₀ (2 * (ε : ℤ)))
    (hpi0_bound : ∀ z, (π₀ z).natAbs + 3 * (N - 1) * ε ≤ 6 * N * maxScaledCost M)
    {x : Data 38} (hx : CtxInv inst x)
    (hrN : x.regs rN = N) (hr2N : x.regs rTwoN = 2 * N)
    (hrEE : x.regs rEpsEnc = Signed.encode (ε : ℤ))
    (hrep : WorkRep inst.n N M ⟨f₀.toFun, f₀.le_cap⟩ x.mem)
    (hpi : ∀ v : Fin N, x.mem (piAddr inst.n + v.val) = Signed.encode (π₀ v)) :
    let st' := refinePhase (scaledNetwork M) ε (ofFlow f₀) π₀
    ∃ y, ExecWithin w refineCode x y (1800 * N * N * N + 20) ∧
      CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = 2 * N ∧
      y.regs rEps = x.regs rEps ∧ y.regs rEpsEnc = Signed.encode (ε : ℤ) ∧
      WorkRep inst.n N M ⟨st'.flow.toFun, st'.flow.le_cap⟩ y.mem ∧
      (∀ v : Fin N, y.mem (piAddr inst.n + v.val) = Signed.encode (st'.pi v)) := by
  have hN_pos := hctx.hN_pos
  have hpi_abs₀ : ∀ z, (π₀ z).natAbs ≤ 6 * N * maxScaledCost M := fun z => by
    have := hpi0_bound z; omega
  obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_n, hx₁_2n, hx₁_e, hx₁_ee, hx₁_rep⟩ :=
    saturateCode_spec inst M hw hctx hpi_abs₀ hx hrN hr2N hrep hpi
  have hpos0 : ExecWithin (B := .standard) w (ram[ rPos ← cZero ]) x₁ (x₁.set rPos 0) 1 := by
    simpa only [hx₁_c.hcZero] using ExecWithin.copy (B := .standard) (w := w) (x := x₁) (d := rPos)
      (s := cZero)
  let st₀ : RefineState (scaledNetwork M) :=
    ⟨saturateNeg (scaledNetwork M) (ofFlow f₀) π₀, π₀, fun _ => 0, List.finRange N, 0,
      fun _ => 0, 0⟩
  have h0opt := saturateNeg_zero_optimal (scaledNetwork M) (ofFlow f₀) π₀
  have hinv₀ : RefineInv (scaledNetwork M) ε f₀ π₀ st₀ :=
    { epsOpt := fun a ha => by have h := h0opt a ha; dsimp only [st₀]; omega
      ordOk := ⟨List.nodup_finRange N, List.mem_finRange, fun a ⟨hcap, hlt⟩ => by
        have h := h0opt a hcap; dsimp only [st₀] at hlt; omega⟩
      posLe := Nat.zero_le _
      prefixInact := fun _ hi => by dsimp only [st₀] at hi; omega
      curLe := fun _ => Nat.zero_le _
      curInv := fun _ _ hj => by dsimp only [st₀] at hj; omega
      deficitEq := fun _ _ => rfl
      piTrack := fun v => by simp [st₀]
      relBound := fun _ => Nat.zero_le _
      nspBound := Nat.zero_le _ }
  have hrank₀ : refineRank st₀ ≤ 3 * N * N * N + N + 1 := by
    unfold refineRank; dsimp only [st₀]; simp only [Finset.sum_const_zero, Nat.sub_zero]
    have : 3 * N * (N - 1) ≤ 3 * N * N := Nat.mul_le_mul_left (3 * N) (Nat.sub_le N 1)
    have := Nat.mul_le_mul_right N this; omega
  obtain ⟨y, hy_ex, hy_c, hy_n, hy_2n, hy_e, hy_ee, hy_rep⟩ :=
    refineLoopCode_spec inst M hw hctx hε hε_le hopt₀ hpi0_bound (3 * N * N * N + N + 1) st₀
      (x₁.set rPos 0) hinv₀ hrank₀ (hx₁_c.set (by decide) _)
      (by simpa only [Data.set_mem] using hx₁_rep) (by wram_simp [hx₁_n]) (by wram_simp [hx₁_2n])
      (by wram_simp [hx₁_ee, hrEE]) (by simp [st₀])
  have hpot_bound : outerPot st₀ ≤ 993 * N * N * N + 531 * N * N + 125 * N := by
    unfold outerPot totalWork refineRank remRel
    dsimp only [st₀]
    simp only [Finset.sum_const_zero, Nat.sub_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    have h1 : 3 * (N - 1) ≤ 3 * N := by omega
    have h2 : 3 * (N - 1) * (2 * N + 1) ≤ 3 * N * (2 * N + 1) := Nat.mul_le_mul_right _ h1
    have h3 : N * (3 * (N - 1) * (2 * N + 1) + 2 * N) ≤ 6 * N * N * N + 5 * N * N := by
      calc N * (3 * (N - 1) * (2 * N + 1) + 2 * N)
          ≤ N * (3 * N * (2 * N + 1) + 2 * N) := Nat.mul_le_mul_left N (by omega)
        _ = 6 * N * N * N + 5 * N * N := by ring
    have h4 : 3 * N * (N - 1) ≤ 3 * N * N := Nat.mul_le_mul_left (3 * N) (Nat.sub_le N 1)
    have h5 : 3 * N * (N - 1) * N ≤ 3 * N * N * N := Nat.mul_le_mul_right N h4
    have h6 : (8 * N + 12) * (3 * N * (N - 1)) ≤ 24 * N * N * N + 36 * N * N := by
      calc (8 * N + 12) * (3 * N * (N - 1))
          ≤ (8 * N + 12) * (3 * N * N) := Nat.mul_le_mul_left _ h4
        _ = 24 * N * N * N + 36 * N * N := by ring
    have h7 : 99 * (N * (3 * (N - 1) * (2 * N + 1) + 2 * N)) ≤ 99 * (6 * N * N * N + 5 * N * N) :=
      Nat.mul_le_mul_left 99 h3
    have h8 : 125 * (3 * N * (N - 1) * N + N) ≤ 125 * (3 * N * N * N + N) :=
      Nat.mul_le_mul_left 125 (by omega)
    have h9 : 99 * (6 * N * N * N + 5 * N * N) + 125 * (3 * N * N * N + N) +
        (24 * N * N * N + 36 * N * N) = 993 * N * N * N + 531 * N * N + 125 * N := by ring
    omega
  have hN2 : N * N ≤ N * N * N := by nlinarith
  have hN1_le : N ≤ N * N * N := by nlinarith
  refine ⟨y, (hx₁_ex.seq (hpos0.seq hy_ex)).mono (by nlinarith), hy_c, hy_n, hy_2n,
    by simpa only [Data.set_regs_of_ne (by decide : rEps ≠ rPos)] using
      hy_e.trans (by wram_simp [hx₁_e]),
    hy_ee, ⟨hy_rep.hcap, hy_rep.hcost, hy_rep.hflow⟩, hy_rep.hpi⟩

/-! #### `initScaleCode`, `costScaleCode`, `solveNonZeroCode`, and `program_spec` -/

private theorem pow_loop_spec (inst : CostFlowInstance) {N : ℕ} (M : CostNetwork (Fin N) ℤ)
    {w : ℕ} (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M) :
    ∀ (d j : ℕ), j + d = (maxScaledCost M).size → ∀ (x : Data 38),
      CtxInv inst x → x.regs rEps = 2 ^ j → x.regs rDelta = maxScaledCost M + 1 →
      ∃ y, ExecWithin w (Code.loop (.lt rEps rDelta) (ram[ rEps ← rEps + rEps ])) x y
          (3 * d + 2) ∧
        CtxInv inst y ∧ y.mem = x.mem ∧
        (∀ r : Fin 38, r ≠ rEps → y.regs r = x.regs r) ∧
        y.regs rEps = 2 ^ (maxScaledCost M).size
  | 0, j, hd, x, hx, hrE, hrD => by
    have hj : j = (maxScaledCost M).size := by omega
    have hlt : maxScaledCost M < 2 ^ j := hj ▸ Nat.lt_size_self (maxScaledCost M)
    exact ⟨x, (ExecWithin.loop_exit (by simp only [Cond.holds_lt, hrE, hrD]; omega)).mono
        (by omega), hx, rfl, fun _ _ => rfl, by rw [hrE, hj]⟩
  | d + 1, j, hd, x, hx, hrE, hrD => by
    have hj_lt : j < (maxScaledCost M).size := by omega
    have h2j_le : 2 ^ j ≤ maxScaledCost M := by
      have hnot : ¬ (maxScaledCost M).size ≤ j := by omega
      have hnot_lt : ¬ maxScaledCost M < 2 ^ j := mt Nat.size_le.mpr hnot
      omega
    have hcond : Cond.Holds (.lt rEps rDelta) x := by simp only [Cond.holds_lt, hrE, hrD]; omega
    have hf_2j1 : Fits w (2 ^ j + 2 ^ j) := by
      have h1 := hctx.hmaxSc_bound
      have h2 : 2 ^ j + 2 ^ j ≤ 2 * ((inst.n + 2) * (inst.maxAbsCost + 1)) := by omega
      have h3 : 2 * ((inst.n + 2) * (inst.maxAbsCost + 1)) ≤
          2 * (12 * inst.n + 14) * (inst.n + 2) * (inst.maxAbsCost + 1) := by
        have : 2 * (inst.n + 2) ≤ 2 * (12 * inst.n + 14) * (inst.n + 2) := by nlinarith
        have := Nat.mul_le_mul_right (inst.maxAbsCost + 1) this
        linarith
      exact fits_val_of_cost_bound hw hctx.hn_pos (by omega)
    have hstep : ExecWithin (B := .standard) w (ram[ rEps ← rEps + rEps ]) x
        (x.set rEps (2 ^ (j + 1))) 1 := by
      have h := ExecWithin.bin (w := w) (x := x) (f := .add) (d := rEps) (i := rEps) (j := rEps)
        (by simpa [BinOp.eval, hrE] using hf_2j1)
      have hpow : 2 ^ j + 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ]; omega
      simpa [BinOp.eval, hrE, hpow] using h
    obtain ⟨y, hy_ex, hy_c, hy_mem, hy_r, hy_e⟩ :=
      pow_loop_spec inst M hw hctx d (j + 1) (by omega) (x.set rEps (2 ^ (j + 1)))
        (hx.set (by decide) _) (by simp) (by wram_simp [hrD])
    exact ⟨y, (ExecWithin.loop_iter hcond hstep hy_ex).mono (by omega), hy_c, hy_mem,
      fun r hr => (hy_r r hr).trans (Data.set_regs_of_ne hr _), hy_e⟩

private theorem zeroPiLoop_spec (inst : CostFlowInstance) {N : ℕ} (M : CostNetwork (Fin N) ℤ)
    {w : ℕ} (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f₀ : Pseudoflow M} {x : Data 38} (hx : CtxInv inst x)
    (hrN : x.regs rN = N) (hr2N : x.regs rTwoN = 2 * N) (hrIdx : x.regs rIdx = 0)
    (hrep : WorkRep inst.n N M f₀ x.mem) :
    ∃ x₁, ExecWithin w (Code.loop (.lt rIdx rN) zeroPiBody) x x₁ (5 * N + 2) ∧
      CtxInv inst x₁ ∧ x₁.regs rN = N ∧ x₁.regs rTwoN = 2 * N ∧
      WorkRep inst.n N M f₀ x₁.mem ∧ ∀ i < N, x₁.mem (piAddr inst.n + i) = 0 := by
  have hN1 := hctx.hN_le
  let PZ (k : ℕ) (s : Data 38) : Prop :=
    CtxInv inst s ∧ s.regs rN = N ∧ s.regs rTwoN = 2 * N ∧
    WorkRep inst.n N M f₀ s.mem ∧ ∀ i < k, s.mem (piAddr inst.n + i) = 0
  obtain ⟨x₁, hx₁_ex, hx₁_P⟩ := exec_loop_count_zero w zeroPiBody rIdx 3 PZ
    (fun s _ hs => hs.2.1)
    (fun k s hlt hk ⟨hsc, hsn, hs2n, hsrep, hspi⟩ => by
      refine WP.exists_execWithin ?_
      wram_exec [zeroPiBody, hsc.hbasePi, hk, hsc.hcZero, hsc.hcOne,
        fits_piAddr_add hw (by omega : k ≤ _), fits_addr hw (by nlinarith : k + 1 ≤ _)]
      refine ⟨⟨((hsc.set (by decide) _).write_ge
          ((capAddr_le_pi inst.n).trans (Nat.le_add_right _ _)) _).set (by decide) _,
        by wram_simp [hsn], by wram_simp [hs2n],
        hsrep.of_agree_lt_ex hN1 fun a ha => by
          rw [Data.set_mem, Data.write_mem_of_ne (by unfold piAddr; omega), Data.set_mem],
        fun i hi => by
          by_cases hik : i = k
          · subst hik; rw [Data.set_mem, Data.write_mem_self]
          · rw [Data.set_mem, Data.write_mem_of_ne (by omega), Data.set_mem]
            exact hspi i (by omega)⟩,
        by wram_simp⟩)
    hrIdx ⟨hx, hrN, hr2N, hrep, fun _ h => by omega⟩
  exact ⟨x₁, hx₁_ex.mono (by omega), hx₁_P⟩

private theorem maxScCostBody_spec (inst : CostFlowInstance) {N : ℕ} (M : CostNetwork (Fin N) ℤ)
    {w : ℕ} (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {k : ℕ} (hlt : k < N * N) {x : Data 38} (hx : CtxInv inst x)
    (hrIdx : x.regs rIdx = k)
    (hcost : ∀ u v : Fin N,
      x.mem (scCostAddr inst.n + (u.val * N + v.val)) =
        Signed.encode ((scaledNetwork M).cost u v)) :
    let u : Fin N := ⟨k / N, Nat.div_lt_of_lt_mul hlt⟩
    let v : Fin N := ⟨k % N, Nat.mod_lt _ hctx.hN_pos⟩
    ∃ y, ExecWithin w maxScCostBody x y 8 ∧ CtxInv inst y ∧ y.mem = x.mem ∧
      y.regs rN = x.regs rN ∧ y.regs rTwoN = x.regs rTwoN ∧ y.regs rRc = x.regs rRc ∧
      y.regs rDelta = max (x.regs rDelta) ((scaledNetwork M).cost u v).natAbs ∧
      y.regs rIdx = k + 1 := by
  have hN1 := hctx.hN_le
  have hsq : N * N ≤ (inst.n + 1) * (inst.n + 1) := Nat.mul_le_mul hN1 hN1
  let u : Fin N := ⟨k / N, Nat.div_lt_of_lt_mul hlt⟩
  let v : Fin N := ⟨k % N, Nat.mod_lt _ hctx.hN_pos⟩
  have hk_eq : u.val * N + v.val = k := by
    simpa [u, v, Nat.mul_comm] using Nat.div_add_mod k N
  have hcost_m : x.mem (scCostAddr inst.n + k) =
      Signed.encode ((scaledNetwork M).cost u v) := by rw [← hk_eq]; exact hcost u v
  have hcost_b : ((scaledNetwork M).cost u v).natAbs ≤ maxScaledCost M :=
    scaledCost_natAbs_le_maxScaledCost M u v
  have hf1 : Fits w (scCostAddr inst.n + k) :=
    fits_addr hw (by unfold scCostAddr capAddr; nlinarith)
  have hf2 : Fits w ((scaledNetwork M).cost u v).natAbs :=
    fits_of_le_two_maxScaledCost hw hctx (by omega)
  have hf_k1 : Fits w (k + 1) := fits_addr hw (by nlinarith)
  have hload : ∃ x₁, ExecWithin w maxScCostLoad x x₁ 3 ∧ CtxInv inst x₁ ∧ x₁.mem = x.mem ∧
      x₁.regs rN = x.regs rN ∧ x₁.regs rTwoN = x.regs rTwoN ∧ x₁.regs rRc = x.regs rRc ∧
      x₁.regs rDelta = x.regs rDelta ∧ x₁.regs rIdx = k ∧
      x₁.regs rEx = ((scaledNetwork M).cost u v).natAbs := by
    refine WP.exists_execWithin ?_
    wram_exec [maxScCostLoad, hx.hbaseScCost, hrIdx, hcost_m, hx.hcTwo, Signed.encode_div_two,
      hf1, hf2]
    exact ⟨((hx.set (by decide) _).set (by decide) _).set (by decide) _, rfl,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hrIdx], by wram_simp⟩
  obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_mem, hx₁_n, hx₁_2n, hx₁_rc, hx₁_del, hx₁_idx, hx₁_exr⟩ := hload
  have hcmp : ∃ x₂, ExecWithin w maxScCostCmp x₁ x₂ 3 ∧ CtxInv inst x₂ ∧ x₂.mem = x.mem ∧
      x₂.regs rN = x.regs rN ∧ x₂.regs rTwoN = x.regs rTwoN ∧ x₂.regs rRc = x.regs rRc ∧
      x₂.regs rDelta = max (x.regs rDelta) ((scaledNetwork M).cost u v).natAbs ∧
      x₂.regs rIdx = k := by
    by_cases hlt_d : x.regs rDelta < ((scaledNetwork M).cost u v).natAbs
    · refine ⟨x₁.set rDelta (x₁.regs rEx),
        (ExecWithin.branch_pos (x := x₁) (cond := .lt rDelta rEx)
          (by simp only [Cond.holds_lt, hx₁_del, hx₁_exr]; exact hlt_d)
          (ExecWithin.copy (d := rDelta) (s := rEx))).mono (by omega),
        hx₁_c.set (by decide) _, hx₁_mem, by wram_simp [hx₁_n], by wram_simp [hx₁_2n],
        by wram_simp [hx₁_rc], by simp [hx₁_exr, Nat.max_eq_right hlt_d.le],
        by wram_simp [hx₁_idx]⟩
    · refine ⟨x₁.set rEx (x₁.regs rEx),
        (ExecWithin.branch_neg (x := x₁) (cond := .lt rDelta rEx)
          (by simp only [Cond.holds_lt, hx₁_del, hx₁_exr]; exact hlt_d)
          (ExecWithin.copy (d := rEx) (s := rEx))).mono (by omega),
        hx₁_c.set (by decide) _, hx₁_mem, by wram_simp [hx₁_n], by wram_simp [hx₁_2n],
        by wram_simp [hx₁_rc], by wram_simp [hx₁_del, Nat.max_eq_left (not_lt.mp hlt_d)],
        by wram_simp [hx₁_idx]⟩
  obtain ⟨x₂, hx₂_ex, hx₂_c, hx₂_mem, hx₂_n, hx₂_2n, hx₂_rc, hx₂_del, hx₂_idx⟩ := hcmp
  have hinc := exec_inc_reg hx₂_c rIdx hx₂_idx hf_k1
  exact ⟨x₂.set rIdx (k + 1), (hx₁_ex.seq (hx₂_ex.seq hinc)).mono (by omega),
    hx₂_c.set (by decide) _, hx₂_mem, by wram_simp [hx₂_n], by wram_simp [hx₂_2n],
    by wram_simp [hx₂_rc], by wram_simp [hx₂_del]; rfl, by simp⟩

private theorem initScaleCode_spec (inst : CostFlowInstance) {N : ℕ} (M : CostNetwork (Fin N) ℤ)
    {w : ℕ} (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f₀ : Pseudoflow M} {x : Data 38} (hx : CtxInv inst x)
    (hrN : x.regs rN = N) (hr2N : x.regs rTwoN = 2 * N)
    (hrep : WorkRep inst.n N M f₀ x.mem) :
    ∃ y, ExecWithin w initScaleCode x y
        (10 * N * N + 5 * N + 3 * (maxScaledCost M).size + 14) ∧
      CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = 2 * N ∧
      y.regs rEps = 2 ^ (maxScaledCost M).size ∧
      WorkRep inst.n N M f₀ y.mem ∧
      (∀ v : Fin N, y.mem (piAddr inst.n + v.val) = Signed.encode 0) := by
  have hN1 := hctx.hN_le
  have hsq : N * N ≤ (inst.n + 1) * (inst.n + 1) := Nat.mul_le_mul hN1 hN1
  have hidx0 := exec_zero_reg w hx rIdx
  obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_n, hx₁_2n, hx₁_rep, hx₁_pi⟩ :=
    zeroPiLoop_spec inst M hw hctx (x := x.set rIdx 0) (hx.set (by decide) _)
      (by wram_simp [hrN]) (by wram_simp [hr2N]) (by simp)
      (by simpa only [Data.set_mem] using hrep)
  have hf_nn : Fits w (N * N) := fits_addr hw (by nlinarith)
  have hmid : ∃ x₂, ExecWithin w initScaleMid x₁ x₂ 3 ∧ CtxInv inst x₂ ∧ x₂.mem = x₁.mem ∧
      x₂.regs rN = N ∧ x₂.regs rTwoN = 2 * N ∧ x₂.regs rRc = N * N ∧ x₂.regs rDelta = 0 ∧
      x₂.regs rIdx = 0 := by
    refine WP.exists_execWithin ?_
    wram_exec [initScaleMid, hx₁_n, hx₁_c.hcZero, hf_nn]
    exact ⟨((hx₁_c.set (by decide) _).set (by decide) _).set (by decide) _, rfl,
      by wram_simp [hx₁_n], by wram_simp [hx₁_2n], by wram_simp, by wram_simp, by wram_simp⟩
  obtain ⟨x₂, hx₂_ex, hx₂_c, hx₂_mem, hx₂_n, hx₂_2n, hx₂_rc, hx₂_del, hx₂_idx⟩ := hmid
  let PM (k : ℕ) (s : Data 38) : Prop :=
    CtxInv inst s ∧ s.mem = x₁.mem ∧ s.regs rN = N ∧ s.regs rTwoN = 2 * N ∧
    s.regs rRc = N * N ∧
    s.regs rDelta =
      (Finset.univ.filter fun p : Fin N × Fin N => p.fst.val * N + p.snd.val < k).sup
        fun p => ((scaledNetwork M).cost p.fst p.snd).natAbs
  obtain ⟨x₃, hx₃_ex, hx₃_c, hx₃_mem, hx₃_n, hx₃_2n, _, hx₃_del⟩ :=
    exec_loop_count_zero w maxScCostBody rIdx 8 PM (fun s _ hs => hs.2.2.2.2.1)
    (fun k s hlt hk ⟨hsc, hsmem, hsn, hs2n, hsrc, hsdel⟩ => by
      let u : Fin N := ⟨k / N, Nat.div_lt_of_lt_mul hlt⟩
      let v : Fin N := ⟨k % N, Nat.mod_lt _ hctx.hN_pos⟩
      have hk_eq : u.val * N + v.val = k := by simpa [u, v, Nat.mul_comm] using Nat.div_add_mod k N
      have hfilt : (Finset.univ.filter fun p : Fin N × Fin N => p.fst.val * N + p.snd.val < k + 1) =
          insert (u, v)
            (Finset.univ.filter fun p : Fin N × Fin N => p.fst.val * N + p.snd.val < k) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Prod.mk.injEq]
        exact ⟨fun h => if heq : a.val * N + b.val = k then
            Or.inl (List.fin_mul_add_inj.mp (heq.trans hk_eq.symm)) else Or.inr (by omega),
          by rintro (⟨rfl, rfl⟩ | h) <;> omega⟩
      obtain ⟨s', hs'_ex, hs'_c, hs'_mem, hs'_n, hs'_2n, hs'_rc, hs'_del, hs'_idx⟩ :=
        maxScCostBody_spec inst M hw hctx hlt hsc hk (fun a b => hsmem.symm ▸ hx₁_rep.hcost a b)
      exact ⟨s', hs'_ex, ⟨hs'_c, hs'_mem.trans hsmem, hs'_n.trans hsn, hs'_2n.trans hs2n,
        hs'_rc.trans hsrc, by rw [hfilt, Finset.sup_insert, ← hsdel, max_comm]; exact hs'_del⟩,
        hs'_idx⟩)
    hx₂_idx ⟨hx₂_c, hx₂_mem, hx₂_n, hx₂_2n, hx₂_rc, by rw [hx₂_del]; simp⟩
  have hfilt_all :
      (Finset.univ.filter fun p : Fin N × Fin N => p.fst.val * N + p.snd.val < N * N) =
        Finset.univ := by
    ext ⟨a, b⟩; simp [List.mul_add_lt_sq a.isLt b.isLt]
  rw [hfilt_all] at hx₃_del
  have hx₃_del' : x₃.regs rDelta = maxScaledCost M := hx₃_del
  have hf_m1 : Fits w (maxScaledCost M + 1) :=
    fits_of_le_two_maxScaledCost hw hctx (by omega)
  have htail : ∃ x₄, ExecWithin w initScaleTail x₃ x₄ 2 ∧ CtxInv inst x₄ ∧ x₄.mem = x₁.mem ∧
      x₄.regs rN = N ∧ x₄.regs rTwoN = 2 * N ∧ x₄.regs rDelta = maxScaledCost M + 1 ∧
      x₄.regs rEps = 1 := by
    refine WP.exists_execWithin ?_
    wram_exec [initScaleTail, hx₃_del', hx₃_c.hcOne, hf_m1]
    exact ⟨(hx₃_c.set (by decide) _).set (by decide) _, hx₃_mem, by wram_simp [hx₃_n],
      by wram_simp [hx₃_2n], by wram_simp, by wram_simp⟩
  obtain ⟨x₄, hx₄_ex, hx₄_c, hx₄_mem, hx₄_n, hx₄_2n, hx₄_del, hx₄_eps⟩ := htail
  obtain ⟨y, hy_ex, hy_c, hy_mem, hy_r, hy_e⟩ :=
    pow_loop_spec inst M hw hctx (maxScaledCost M).size 0 (by omega) x₄ hx₄_c
      (by simpa using hx₄_eps) hx₄_del
  have hymem : y.mem = x₁.mem := hy_mem.trans hx₄_mem
  refine ⟨y, (hidx0.seq (hx₁_ex.seq (hx₂_ex.seq (hx₃_ex.seq (hx₄_ex.seq hy_ex))))).mono ?_,
    hy_c, (hy_r rN (by decide)).trans hx₄_n, (hy_r rTwoN (by decide)).trans hx₄_2n, hy_e,
    hymem.symm ▸ hx₁_rep, fun v => by rw [hymem, hx₁_pi v.val v.isLt]; rfl⟩
  have h1 : N * N * (8 + 2) = 10 * N * N := by ring
  omega

private theorem costScaleLoopCode_spec (inst : CostFlowInstance) {N : ℕ}
    (M : CostNetwork (Fin N) ℤ) {w : ℕ} (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M) :
    ∀ (k : ℕ), k ≤ (maxScaledCost M).size →
      ∀ (f₀ : (scaledNetwork M).Flow) (π₀ : Fin N → ℤ),
      IsEpsOptimal (scaledNetwork M) f₀ π₀ ((2 ^ k : ℕ) : ℤ) →
      (∀ z, (π₀ z).natAbs + 3 * (N - 1) * (2 ^ k - 1) ≤ 6 * N * maxScaledCost M) →
      ∀ (x : Data 38),
      CtxInv inst x → x.regs rN = N → x.regs rTwoN = 2 * N → x.regs rEps = 2 ^ k →
      WorkRep inst.n N M ⟨f₀.toFun, f₀.le_cap⟩ x.mem →
      (∀ v : Fin N, x.mem (piAddr inst.n + v.val) = Signed.encode (π₀ v)) →
      let res := costScaleLoop (scaledNetwork M) k (2 ^ k) (ofFlow f₀) π₀
      ∃ y, ExecWithin w (Code.loop (.lt cOne rEps) costScaleBody) x y
          (k * (1800 * N * N * N + 26) + 2) ∧
        CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = 2 * N ∧
        WorkRep inst.n N M ⟨res.fst.toFun, res.fst.le_cap⟩ y.mem ∧
        (∀ v : Fin N, y.mem (piAddr inst.n + v.val) = Signed.encode (res.snd v))
  | 0, _, f₀, π₀, _, _, x, hx, hrN, hr2N, hrEps, hrep, hpi =>
    ⟨x, (ExecWithin.loop_exit (by simp [Cond.holds_lt, hx.hcOne, hrEps])).mono (by omega),
      hx, hrN, hr2N, hrep, hpi⟩
  | k + 1, hk, f₀, π₀, hopt, hpi_inv, x, hx, hrN, hr2N, hrEps, hrep, hpi => by
    have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hgt1 : 1 < 2 ^ (k + 1) := by
      rw [pow_succ]
      omega
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [pow_succ, Nat.mul_div_cancel _ (by decide)]
    have hcond : Cond.Holds (.lt cOne rEps) x := by simp [Cond.holds_lt, hx.hcOne, hrEps, hgt1]
    have h2k_le : 2 ^ k ≤ maxScaledCost M := by
      have hnot : ¬ (maxScaledCost M).size ≤ k := by omega
      have hnot_lt : ¬ maxScaledCost M < 2 ^ k := mt Nat.size_le.mpr hnot
      omega
    have hf_2k : Fits w (2 ^ k) := fits_of_le_two_maxScaledCost hw hctx (by omega)
    have hf_2k2 : Fits w (2 ^ k + 2 ^ k) := fits_of_le_two_maxScaledCost hw hctx (by omega)
    have henc_2k : 2 ^ k + 2 ^ k = Signed.encode ((2 ^ k : ℕ) : ℤ) := by
      unfold Signed.encode
      rw [ite_eq_right (by omega : ¬ (((2 ^ k : ℕ) : ℤ) < 0)), Int.natAbs_natCast]
      omega
    have hpre : ∃ x₁, ExecWithin w (ram[ rEps ← rEps / cTwo; rEpsEnc ← rEps + rEps ]) x x₁ 2 ∧
        CtxInv inst x₁ ∧ x₁.mem = x.mem ∧ x₁.regs rN = N ∧ x₁.regs rTwoN = 2 * N ∧
        x₁.regs rEps = 2 ^ k ∧ x₁.regs rEpsEnc = Signed.encode ((2 ^ k : ℕ) : ℤ) := by
      refine WP.exists_execWithin ?_
      wram_exec [hrEps, hx.hcTwo, hdiv, hf_2k, hf_2k2]
      exact ⟨(hx.set (by decide) _).set (by decide) _, rfl, by wram_simp [hrN], by wram_simp [hr2N],
        by wram_simp, by wram_simp [henc_2k]⟩
    obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_mem, hx₁_n, hx₁_2n, hx₁_e, hx₁_ee⟩ := hpre
    have hopt2 : IsEpsOptimal (scaledNetwork M) f₀ π₀ (2 * ((2 ^ k : ℕ) : ℤ)) := by
      intro a ha
      have h := hopt a ha
      rw [pow_succ'] at h
      push_cast at h
      exact h
    have hpow_sub : 2 ^ (k + 1) - 1 = 2 ^ k + (2 ^ k - 1) := by
      rw [pow_succ]
      omega
    have hpi0_b : ∀ z, (π₀ z).natAbs + 3 * (N - 1) * 2 ^ k ≤ 6 * N * maxScaledCost M := fun z => by
      have h := hpi_inv z
      rw [hpow_sub, Nat.mul_add] at h
      omega
    obtain ⟨x₂, hx₂_ex, hx₂_c, hx₂_n, hx₂_2n, hx₂_e, _, hx₂_rep, hx₂_pi⟩ :=
      refineCode_spec inst M hw hctx hpow_pos h2k_le hopt2 hpi0_b hx₁_c hx₁_n hx₁_2n hx₁_ee
        (hx₁_mem.symm ▸ hrep) (fun v => hx₁_mem.symm ▸ hpi v)
    obtain ⟨hex1, hopt1, _, _, _, hpi1⟩ := refinePhase_spec hpow_pos hopt2
    let st := refinePhase (scaledNetwork M) (2 ^ k) (ofFlow f₀) π₀
    let f₁ : (scaledNetwork M).Flow := st.flow.toFlow hex1
    have hf₁_opt : IsEpsOptimal (scaledNetwork M) f₁ st.pi ((2 ^ k : ℕ) : ℤ) :=
      fun a ha => hopt1 a ha
    have hpi_inv₁ : ∀ z, (st.pi z).natAbs + 3 * (N - 1) * (2 ^ k - 1) ≤
        6 * N * maxScaledCost M := fun z => by
      obtain ⟨hlo, hhi⟩ := hpi1 z
      change 0 ≤ π₀ z - st.pi z at hlo
      change π₀ z - st.pi z ≤ (3 * (N - 1) : ℕ) * ((2 ^ k : ℕ) : ℤ) at hhi
      have hdiff_abs : (π₀ z - st.pi z).natAbs ≤ 3 * (N - 1) * 2 ^ k := by
        have h1 : ((π₀ z - st.pi z).natAbs : ℤ) = π₀ z - st.pi z := Int.natAbs_of_nonneg hlo
        have h2 : ((3 * (N - 1) * 2 ^ k : ℕ) : ℤ) = (3 * (N - 1) : ℕ) * ((2 ^ k : ℕ) : ℤ) := by
          push_cast
          ring
        exact Int.ofNat_le.mp (by omega)
      have htri : (st.pi z).natAbs ≤ (π₀ z).natAbs + (π₀ z - st.pi z).natAbs := by
        have hsub : st.pi z = π₀ z - (π₀ z - st.pi z) := by ring
        have hle := Int.natAbs_sub_le (π₀ z) (π₀ z - st.pi z)
        rwa [← hsub] at hle
      have h := hpi_inv z
      rw [hpow_sub, Nat.mul_add] at h
      omega
    obtain ⟨y, hy_ex, hy_c, hy_n, hy_2n, hy_rep, hy_pi⟩ :=
      costScaleLoopCode_spec inst M hw hctx k (by omega) f₁ st.pi hf₁_opt hpi_inv₁ x₂ hx₂_c hx₂_n
        hx₂_2n (hx₂_e.trans hx₁_e) hx₂_rep hx₂_pi
    have hloop_eq : costScaleLoop (scaledNetwork M) (k + 1) (2 ^ (k + 1)) (ofFlow f₀) π₀ =
        costScaleLoop (scaledNetwork M) k (2 ^ k) (ofFlow f₁) st.pi := by
      simp only [costScaleLoop, hgt1, ↓reduceIte, hdiv]
      rfl
    refine ⟨y, (ExecWithin.loop_iter hcond (hx₁_ex.seq hx₂_ex) hy_ex).mono ?_,
      hy_c, hy_n, hy_2n, by simpa only [hloop_eq] using hy_rep,
      by simpa only [hloop_eq] using hy_pi⟩
    have hmul : (k + 1) * (1800 * N * N * N + 26) =
        k * (1800 * N * N * N + 26) + (1800 * N * N * N + 26) := Nat.succ_mul k _
    omega

private theorem costScaleCode_spec (inst : CostFlowInstance) {N : ℕ} (M : CostNetwork (Fin N) ℤ)
    {w : ℕ} (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    (f₀ : M.Flow) {x : Data 38} (hx : CtxInv inst x)
    (hrN : x.regs rN = N) (hr2N : x.regs rTwoN = 2 * N)
    (hrep : WorkRep inst.n N M (ofFlow f₀) x.mem) :
    let res := costScale M (ofFlow f₀)
    ∃ y, ExecWithin w costScaleCode x y
        (1900 * N * N * N * (maxScaledCost M).size + 15 * N * N + 10 * N + 20) ∧
      CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = 2 * N ∧
      WorkRep inst.n N M ⟨res.fst.toFun, res.fst.le_cap⟩ y.mem ∧
      (∀ v : Fin N, y.mem (piAddr inst.n + v.val) = Signed.encode (res.snd v)) := by
  have hN_pos := hctx.hN_pos
  obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_n, hx₁_2n, hx₁_e, hx₁_rep, hx₁_pi⟩ :=
    initScaleCode_spec inst M hw hctx hx hrN hr2N hrep
  let Msc := scaledNetwork M
  let f₀Sc : Msc.Flow := ⟨f₀.toFun, f₀.le_cap, f₀.balance_eq⟩
  have hpow_le : 2 ^ (maxScaledCost M).size - 1 ≤ 2 * maxScaledCost M :=
    two_pow_size_sub_one_le (maxScaledCost M)
  have hinit_opt := isEpsOptimal_init_zero_pi M f₀Sc
  have hpi_inv0 : ∀ z : Fin N, (0 : ℤ).natAbs + 3 * (N - 1) * (2 ^ (maxScaledCost M).size - 1) ≤
      6 * N * maxScaledCost M := fun _ => by
    simp only [Int.natAbs_zero, zero_add]
    have h1 : 3 * (N - 1) ≤ 3 * N := by omega
    calc 3 * (N - 1) * (2 ^ (maxScaledCost M).size - 1)
        ≤ 3 * N * (2 * maxScaledCost M) := Nat.mul_le_mul h1 hpow_le
      _ = 6 * N * maxScaledCost M := by ring
  obtain ⟨y, hy_ex, hy_c, hy_n, hy_2n, hy_rep, hy_pi⟩ :=
    costScaleLoopCode_spec inst M hw hctx (maxScaledCost M).size le_rfl f₀Sc (fun _ => 0)
      hinit_opt hpi_inv0 x₁ hx₁_c hx₁_n hx₁_2n hx₁_e hx₁_rep hx₁_pi
  have h1 : 1 ≤ N * N * N := by nlinarith
  have h2 : (maxScaledCost M).size * (1800 * N * N * N + 26) + 3 * (maxScaledCost M).size ≤
      1900 * N * N * N * (maxScaledCost M).size := by
    have hcoeff : 1800 * N * N * N + 29 ≤ 1900 * N * N * N := by nlinarith
    calc (maxScaledCost M).size * (1800 * N * N * N + 26) + 3 * (maxScaledCost M).size
        = (maxScaledCost M).size * (1800 * N * N * N + 29) := by ring
      _ ≤ (maxScaledCost M).size * (1900 * N * N * N) := Nat.mul_le_mul_left _ hcoeff
      _ = 1900 * N * N * N * (maxScaledCost M).size := by ring
  have h10 : 10 * N * N ≤ 15 * N * N := by nlinarith
  exact ⟨y, (hx₁_ex.seq hy_ex).mono (by omega), hy_c, hy_n, hy_2n, hy_rep, hy_pi⟩

private theorem balance_natAbs_le_of_balanceCheck (inst : CostFlowInstance)
    (hbc : balanceCheck inst = true) (v : Fin inst.n) :
    (inst.balance v).natAbs ≤ inst.n * inst.maxCap := by
  have h := (decide_eq_true_eq.mp hbc).2 v
  by_cases hnn : 0 ≤ inst.balance v
  · have h1 := h.1 hnn
    have h2 := sum_fin_natCast_le_mul (fun w => inst.cap v w) inst.maxCap (inst.cap_le_maxCap v)
    have : ((inst.balance v).natAbs : ℤ) = inst.balance v := Int.natAbs_of_nonneg hnn
    exact Int.ofNat_le.mp (by omega)
  · have hlt : inst.balance v < 0 := not_le.mp hnn
    have h1 := h.2 hlt
    have h2 := sum_fin_natCast_le_mul (fun u => inst.cap u v) inst.maxCap
      (fun u => inst.cap_le_maxCap u v)
    have : ((inst.balance v).natAbs : ℤ) = -inst.balance v := Int.ofNat_natAbs_of_nonpos hlt.le
    exact Int.ofNat_le.mp (by omega)

private theorem scalingCtx_phase1 (inst : CostFlowInstance) (hn : 0 < inst.n)
    (hbc : balanceCheck inst = true) :
    ScalingCtx inst (inst.n + 1) (phase1Network inst) := by
  have hmax : maxScaledCost (phase1Network inst) ≤ inst.n + 2 := by
    unfold maxScaledCost
    refine Finset.sup_le fun p _ => ?_
    simp only [scaledNetwork, Fintype.card_fin, Int.natAbs_mul, Int.natAbs_natCast]
    have h1 := phase1_cost_le_one inst p.fst p.snd
    calc (inst.n + 1 + 1) * ((phase1Network inst).cost p.fst p.snd).natAbs
        ≤ (inst.n + 2) * 1 := Nat.mul_le_mul_left _ h1
      _ = inst.n + 2 := Nat.mul_one _
  have hcap_le : ∀ u v : Fin (inst.n + 1), (phase1Network inst).cap u v ≤ inst.n * inst.maxCap := by
    intro u v
    unfold phase1Network; dsimp only
    by_cases hu : u.val < inst.n <;> by_cases hv : v.val < inst.n <;>
      simp only [hu, hv, ↓reduceDIte]
    · exact (inst.cap_le_maxCap ⟨u.val, hu⟩ ⟨v.val, hv⟩).trans (Nat.le_mul_of_pos_left _ hn)
    · split_ifs
      · have hb := balance_natAbs_le_of_balanceCheck inst hbc ⟨u.val, hu⟩
        have : (-inst.balance ⟨u.val, hu⟩).toNat = (inst.balance ⟨u.val, hu⟩).natAbs := by omega
        omega
      · exact Nat.zero_le _
    · split_ifs
      · have hb := balance_natAbs_le_of_balanceCheck inst hbc ⟨v.val, hv⟩
        have : (inst.balance ⟨v.val, hv⟩).toNat = (inst.balance ⟨v.val, hv⟩).natAbs := by omega
        omega
      · exact Nat.zero_le _
    · exact Nat.zero_le _
  refine ⟨hn, Nat.succ_pos _, le_rfl, ?_, fun k hk => ?_, fun u v => ?_, fun f v => ?_⟩
  · calc maxScaledCost (phase1Network inst) ≤ inst.n + 2 := hmax
      _ = (inst.n + 2) * 1 := (Nat.mul_one _).symm
      _ ≤ (inst.n + 2) * (inst.maxAbsCost + 1) := Nat.mul_le_mul_left _ (by omega)
  · have hm : maxScaledCost (phase1Network inst) ≤ (inst.n + 2) * (inst.maxAbsCost + 1) :=
      hmax.trans (by nlinarith)
    have h1 : k + maxScaledCost (phase1Network inst) ≤
        (6 * (inst.n + 1) + 1) * maxScaledCost (phase1Network inst) := by nlinarith
    have h2 : (6 * (inst.n + 1) + 1) * maxScaledCost (phase1Network inst) ≤
        (12 * inst.n + 14) * ((inst.n + 2) * (inst.maxAbsCost + 1)) :=
      Nat.mul_le_mul (by omega) hm
    linarith
  · calc (phase1Network inst).cap u v ≤ inst.n * inst.maxCap := hcap_le u v
      _ ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap := Nat.mul_le_mul_right _ (by nlinarith)
  · unfold Pseudoflow.excess
    have hbal0 : (scaledNetwork (phase1Network inst)).balance v = 0 := rfl
    rw [hbal0, zero_add]
    have hin := sum_fin_natCast_le_mul (fun u => f.toFun u v) (inst.n * inst.maxCap)
      fun u => (f.le_cap u v).trans (hcap_le u v)
    have hout := sum_fin_natCast_le_mul (fun w => f.toFun v w) (inst.n * inst.maxCap)
      fun w => (f.le_cap v w).trans (hcap_le v w)
    have hnn1 : (0 : ℤ) ≤ ∑ u : Fin (inst.n + 1), (f.toFun u v : ℤ) :=
      Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
    have hnn2 : (0 : ℤ) ≤ ∑ w : Fin (inst.n + 1), (f.toFun v w : ℤ) :=
      Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
    have hsq : (inst.n + 1) * (inst.n * inst.maxCap) ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap := by
      have : (inst.n + 1) * inst.n ≤ 2 * (inst.n + 1) ^ 2 := by nlinarith
      calc (inst.n + 1) * (inst.n * inst.maxCap) = (inst.n + 1) * inst.n * inst.maxCap := by ring
        _ ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap := Nat.mul_le_mul_right _ this
    have hsub_abs : (∑ u : Fin (inst.n + 1), (f.toFun u v : ℤ) -
        ∑ w : Fin (inst.n + 1), (f.toFun v w : ℤ)).natAbs ≤
        (inst.n + 1) * (inst.n * inst.maxCap) := by omega
    exact hsub_abs.trans hsq

private theorem scalingCtx_phase2 (inst : CostFlowInstance) (hn : 0 < inst.n)
    (hbc : balanceCheck inst = true) :
    ScalingCtx inst inst.n inst.toCostNetwork := by
  have hmax : maxScaledCost inst.toCostNetwork ≤ (inst.n + 1) * inst.maxAbsCost := by
    unfold maxScaledCost
    refine Finset.sup_le fun p _ => ?_
    simp only [scaledNetwork, Fintype.card_fin, CostFlowInstance.toCostNetwork,
      Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ (inst.cost_natAbs_le_maxAbsCost p.fst p.snd)
  have hm_le : maxScaledCost inst.toCostNetwork ≤ (inst.n + 2) * (inst.maxAbsCost + 1) :=
    hmax.trans (Nat.mul_le_mul (by omega) (by omega))
  refine ⟨hn, hn, Nat.le_succ _, hm_le, fun k hk => ?_, fun u v => ?_, fun f v => ?_⟩
  · have h1 : k + maxScaledCost inst.toCostNetwork ≤
        (6 * inst.n + 1) * maxScaledCost inst.toCostNetwork := by nlinarith
    have h2 : (6 * inst.n + 1) * maxScaledCost inst.toCostNetwork ≤
        (12 * inst.n + 14) * ((inst.n + 2) * (inst.maxAbsCost + 1)) :=
      Nat.mul_le_mul (by omega) hm_le
    linarith
  · exact (inst.cap_le_maxCap u v).trans (Nat.le_mul_of_pos_left _ (by positivity))
  · unfold Pseudoflow.excess
    have hb := balance_natAbs_le_of_balanceCheck inst hbc v
    have hin := sum_fin_natCast_le_mul (fun u => f.toFun u v) inst.maxCap
      fun u => (f.le_cap u v).trans (inst.cap_le_maxCap u v)
    have hout := sum_fin_natCast_le_mul (fun w => f.toFun v w) inst.maxCap
      fun w => (f.le_cap v w).trans (inst.cap_le_maxCap v w)
    have hnn1 : (0 : ℤ) ≤ ∑ u : Fin inst.n, (f.toFun u v : ℤ) :=
      Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
    have hnn2 : (0 : ℤ) ≤ ∑ w : Fin inst.n, (f.toFun v w : ℤ) :=
      Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
    have hbal_eq : (scaledNetwork inst.toCostNetwork).balance v = inst.balance v := rfl
    rw [hbal_eq]
    have habs : (inst.balance v + ∑ u : Fin inst.n, (f.toFun u v : ℤ) -
        ∑ w : Fin inst.n, (f.toFun v w : ℤ)).natAbs ≤ 2 * (inst.n * inst.maxCap) := by
      rcases Int.natAbs_eq (inst.balance v) with h | h <;> omega
    calc (inst.balance v + ∑ u : Fin inst.n, (f.toFun u v : ℤ) -
            ∑ w : Fin inst.n, (f.toFun v w : ℤ)).natAbs
        ≤ 2 * (inst.n * inst.maxCap) := habs
      _ = 2 * inst.n * inst.maxCap := by ring
      _ ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap := Nat.mul_le_mul_right _ (by nlinarith)

private theorem nat_size_le_log_add_one (m : ℕ) : m.size ≤ Nat.log 2 (m + 1) + 1 :=
  Nat.size_le.mpr (lt_of_lt_of_le (Nat.lt_succ_self m)
    (Nat.lt_pow_succ_log_self (by decide) (m + 1)).le)

private theorem phase2SolveCode_spec (inst : CostFlowInstance) {w : ℕ}
    (hw : Fits w inst.wordBound) (hn : 0 < inst.n) (hbc : balanceCheck inst = true)
    (hsat : ∀ v : Fin inst.n,
      let r : Fin (inst.n + 1) := ⟨inst.n, Nat.lt_succ_self _⟩
      let v' : Fin (inst.n + 1) := ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
      let res₁ := costScale (phase1Network inst) ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _⟩
      res₁.fst.toFun r v' = (phase1Network inst).cap r v' ∧
        res₁.fst.toFun v' r = (phase1Network inst).cap v' r)
    {x : Data 38} (hx : CtxInv inst x) (hrN : x.regs rN = inst.n + 1)
    (hrep : WorkRep inst.n (inst.n + 1) (phase1Network inst)
      ⟨(costScale (phase1Network inst) ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _⟩).fst.toFun,
        (costScale (phase1Network inst) ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _⟩).fst.le_cap⟩
      x.mem) :
    ∃ y, ExecWithin w (phase2PrepCode.seq (costScaleCode.seq writeOutCode)) x y
        (1900 * (inst.n + 1) ^ 3 * (Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) + 1) +
          50 * inst.n * inst.n + 30 * inst.n + 43) ∧
      CtxInv inst y ∧ outputList y.mem (y.regs outBase) = inst.answerWords := by
  let fz1 : (phase1Network inst).Flow := CostNetwork.Flow.zero _ fun _ => rfl
  let res₁ := costScale (phase1Network inst) (ofFlow fz1)
  have hfz_eq : ofFlow fz1 = ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _⟩ := rfl
  obtain ⟨x₅, hx₅_ex, hx₅_c, hx₅_n, hx₅_2n, hx₅_rep⟩ := phase2PrepCode_spec inst hw hn hx hrN hrep
  obtain ⟨g₁, hg₁_eq, _, _, _, _, _⟩ := costScale_spec (phase1_cost_le_one inst) fz1
  have hsat_g₁ : ∀ v : Fin inst.n,
      let r : Fin (inst.n + 1) := ⟨inst.n, Nat.lt_succ_self _⟩
      let v' : Fin (inst.n + 1) := ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
      g₁ r v' = (phase1Network inst).cap r v' ∧ g₁ v' r = (phase1Network inst).cap v' r :=
    fun v => ⟨(congrFun (congrFun hg₁_eq _) _).trans (hsat v).1,
      (congrFun (congrFun hg₁_eq _) _).trans (hsat v).2⟩
  let f₀Flow : inst.toCostNetwork.Flow := restrictPhase1Flow inst g₁ hsat_g₁
  have hf₀_eq : ofFlow f₀Flow =
      (⟨fun u v =>
          res₁.fst.toFun ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩,
        fun u v => by
          simpa [scaledNetwork, phase1Network, CostFlowInstance.toCostNetwork, u.isLt, v.isLt] using
            res₁.fst.le_cap ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩⟩ :
        Pseudoflow inst.toCostNetwork) := by
    apply pseudoflow_ext
    funext u v
    exact congrFun (congrFun hg₁_eq ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩)
      ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
  obtain ⟨x₆, hx₆_ex, hx₆_c, _, _, hx₆_rep, hx₆_pi⟩ :=
    costScaleCode_spec inst inst.toCostNetwork hw (scalingCtx_phase2 inst hn hbc) f₀Flow hx₅_c
      hx₅_n hx₅_2n (by simpa only [hf₀_eq, res₁, hfz_eq] using hx₅_rep)
  obtain ⟨y, hy_ex, hy_c, hy_out⟩ := writeOutCode_spec inst hw hx₆_c hx₆_rep.hflow hx₆_pi
  have hans : inst.answerWords =
      1 :: (((List.finRange inst.n).flatMap fun u =>
              (List.finRange inst.n).map fun v =>
                (costScale inst.toCostNetwork (ofFlow f₀Flow)).fst.toFun u v) ++
            ((List.finRange inst.n).map fun v =>
              Signed.encode ((costScale inst.toCostNetwork (ofFlow f₀Flow)).snd v))) := by
    unfold CostFlowInstance.answerWords CostFlowInstance.solve
    simp only [Nat.ne_of_gt hn, ↓reduceDIte, hbc, ↓reduceIte, hf₀_eq, res₁, hfz_eq]
    rw [decide_eq_true (by simpa only [res₁, hfz_eq] using hsat)]
    rfl
  have hm2 : maxScaledCost inst.toCostNetwork ≤ (inst.n + 1) * inst.maxAbsCost :=
    Finset.sup_le fun p _ => by
      simp only [scaledNetwork, Fintype.card_fin, CostFlowInstance.toCostNetwork,
        Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul_left _ (inst.cost_natAbs_le_maxAbsCost p.fst p.snd)
  have hK2 : (maxScaledCost inst.toCostNetwork).size ≤
      Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) + 1 :=
    (nat_size_le_log_add_one _).trans (Nat.add_le_add_right (Nat.log_mono_right (by nlinarith)) 1)
  have hmul2 : 1900 * inst.n * inst.n * inst.n * (maxScaledCost inst.toCostNetwork).size ≤
      1900 * (inst.n + 1) ^ 3 * (Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) + 1) := by
    have hn3 : inst.n * inst.n * inst.n ≤ (inst.n + 1) ^ 3 := by
      have : inst.n * inst.n ≤ (inst.n + 1) ^ 2 := by nlinarith
      rw [pow_succ]
      exact Nat.mul_le_mul this (Nat.le_succ _)
    rw [show 1900 * inst.n * inst.n * inst.n = 1900 * (inst.n * inst.n * inst.n) by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 1900 hn3) hK2
  have hquad : 26 * inst.n * inst.n + 15 * inst.n * inst.n + 9 * inst.n * inst.n =
      50 * inst.n * inst.n := by ring
  exact ⟨y, (hx₅_ex.seq (hx₆_ex.seq hy_ex)).mono (by omega), hy_c, hy_out.trans hans.symm⟩

private theorem solveNonZeroCode_spec (inst : CostFlowInstance) {w : ℕ}
    (hw : Fits w inst.wordBound) (hin : InputFits w inst.encode) (hn : 0 < inst.n)
    {x : Data 38} (hx : CtxInv inst x) :
    ∃ y, ExecWithin w solveNonZeroCode x y
        (4000 * (inst.n + 1) ^ 3 * (Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) + 1) +
          500 * (inst.n + 1) ^ 3) ∧
      CtxInv inst y ∧ outputList y.mem (y.regs outBase) = inst.answerWords := by
  have hne0 : inst.n ≠ 0 := Nat.ne_of_gt hn
  have hcub_exp : (inst.n + 1) ^ 3 =
      inst.n * (inst.n * inst.n) + 3 * (inst.n * inst.n) + 3 * inst.n + 1 := by ring
  obtain ⟨x₁, hx₁_ex, hx₁_c, _, hx₁_rel⟩ := balCheckCode_spec inst hw hin hx
  cases hbc : balanceCheck inst
  · simp only [hbc, Bool.false_eq_true, ↓reduceIte] at hx₁_rel
    obtain ⟨y, hy_ex, hy_c, hy_out⟩ := infeasOutCode_spec inst hx₁_c
    have hbr := ExecWithin.branch_neg (cond := .eq rRel cOne) (pos :=
        phase1PrepCode.seq (costScaleCode.seq (phase1SatCheckCode.seq
          (Code.branch (.eq rRel cOne)
            (phase2PrepCode.seq (costScaleCode.seq writeOutCode)) infeasOutCode))))
      (by simp [Cond.holds_eq, hx₁_rel, hx₁_c.hcOne]) hy_ex
    have hans : inst.answerWords = [] := by
      simp [CostFlowInstance.answerWords, CostFlowInstance.solve, hne0, hbc]
    refine ⟨y, (hx₁_ex.seq hbr).mono ?_, hy_c, hy_out.trans hans.symm⟩
    have h10 : 10 * inst.n * inst.n = 10 * (inst.n * inst.n) := by ring
    omega
  · simp only [hbc, ↓reduceIte] at hx₁_rel
    have hK1 : (maxScaledCost (phase1Network inst)).size ≤
        Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) + 1 := by
      have hm1 : maxScaledCost (phase1Network inst) ≤ inst.n + 2 := Finset.sup_le fun p _ => by
        simp only [scaledNetwork, Fintype.card_fin, Int.natAbs_mul, Int.natAbs_natCast]
        exact (Nat.mul_le_mul_left _ (phase1_cost_le_one inst p.fst p.snd)).trans (by omega)
      exact (nat_size_le_log_add_one _).trans
        (Nat.add_le_add_right (Nat.log_mono_right (by nlinarith)) 1)
    obtain ⟨x₂, hx₂_ex, hx₂_c, hx₂_n, hx₂_2n, hx₂_rep⟩ := phase1PrepCode_spec inst hw hin hbc hx₁_c
    let fz1 : (phase1Network inst).Flow := CostNetwork.Flow.zero _ fun _ => rfl
    have hfz_eq : ofFlow fz1 = ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _⟩ := rfl
    obtain ⟨x₃, hx₃_ex, hx₃_c, hx₃_n, _, hx₃_rep, _⟩ :=
      costScaleCode_spec inst (phase1Network inst) hw (scalingCtx_phase1 inst hn hbc) fz1 hx₂_c
        hx₂_n hx₂_2n hx₂_rep
    obtain ⟨x₄, hx₄_ex, hx₄_c, hx₄_mem, hx₄_n, hx₄_rel⟩ :=
      phase1SatCheckCode_spec inst hw hx₃_c hx₃_n hx₃_rep
    set A := (inst.n + 1) ^ 3 * (Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) + 1)
    have hmul1 : 1900 * (inst.n + 1) * (inst.n + 1) * (inst.n + 1) *
        (maxScaledCost (phase1Network inst)).size ≤ 1900 * A := by
      rw [show 1900 * (inst.n + 1) * (inst.n + 1) * (inst.n + 1) = 1900 * (inst.n + 1) ^ 3 by ring,
        show 1900 * A = 1900 * (inst.n + 1) ^ 3 *
          (Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) + 1) by dsimp only [A]; ring]
      exact Nat.mul_le_mul_left _ hK1
    have hmul2 : 1900 * (inst.n + 1) ^ 3 *
        (Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) + 1) = 1900 * A := by
      dsimp only [A]; ring
    have h4k : 4000 * (inst.n + 1) ^ 3 *
        (Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) + 1) = 4000 * A := by
      dsimp only [A]; ring
    have hrem_le : (10 * inst.n * inst.n + 24 * inst.n + 12) +
        (25 * (inst.n + 1) * (inst.n + 1) + 30 * (inst.n + 1) + 20) +
        (15 * (inst.n + 1) * (inst.n + 1) + 10 * (inst.n + 1) + 20) +
        (24 * inst.n + 6) + (50 * inst.n * inst.n + 30 * inst.n + 43) + 10 ≤
        500 * (inst.n + 1) ^ 3 := by
      have hlin : (10 * inst.n * inst.n + 24 * inst.n + 12) +
          (25 * (inst.n + 1) * (inst.n + 1) + 30 * (inst.n + 1) + 20) +
          (15 * (inst.n + 1) * (inst.n + 1) + 10 * (inst.n + 1) + 20) +
          (24 * inst.n + 6) + (50 * inst.n * inst.n + 30 * inst.n + 43) + 10 =
          100 * (inst.n * inst.n) + 198 * inst.n + 191 := by ring
      rw [hlin, hcub_exp]
      omega
    set allSat : Prop := ∀ v : Fin inst.n,
      let r : Fin (inst.n + 1) := ⟨inst.n, Nat.lt_succ_self _⟩
      let v' : Fin (inst.n + 1) := ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
      let res₁ := costScale (phase1Network inst) (ofFlow fz1)
      res₁.fst.toFun r v' = (phase1Network inst).cap r v' ∧
        res₁.fst.toFun v' r = (phase1Network inst).cap v' r
    change x₄.regs rRel = if allSat then 1 else 0 at hx₄_rel
    have hbr2_spec : ∃ y, ExecWithin w
          (Code.branch (.eq rRel cOne) (phase2PrepCode.seq (costScaleCode.seq writeOutCode))
            infeasOutCode) x₄ y
          (1900 * (inst.n + 1) ^ 3 * (Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) + 1) +
            50 * inst.n * inst.n + 30 * inst.n + 45) ∧
        CtxInv inst y ∧ outputList y.mem (y.regs outBase) = inst.answerWords := by
      by_cases hsat : allSat
      · rw [ite_eq_left hsat] at hx₄_rel
        obtain ⟨y, hy_ex, hy_c, hy_out⟩ :=
          phase2SolveCode_spec inst hw hn hbc hsat hx₄_c hx₄_n (hx₄_mem.symm ▸ hx₃_rep)
        exact ⟨y, (ExecWithin.branch_pos (by simp [Cond.holds_eq, hx₄_rel, hx₄_c.hcOne])
          hy_ex).mono (by omega), hy_c, hy_out⟩
      · rw [ite_eq_right hsat] at hx₄_rel
        obtain ⟨y, hy_ex, hy_c, hy_out⟩ := infeasOutCode_spec inst hx₄_c
        have hans : inst.answerWords = [] := by
          unfold CostFlowInstance.answerWords CostFlowInstance.solve
          simp only [hne0, ↓reduceDIte, hbc, ↓reduceIte]
          rw [decide_eq_false (by simpa only [allSat, hfz_eq] using hsat)]
          rfl
        exact ⟨y, (ExecWithin.branch_neg (by simp [Cond.holds_eq, hx₄_rel, hx₄_c.hcOne])
          hy_ex).mono (by omega), hy_c, hy_out.trans hans.symm⟩
    obtain ⟨y, hbr2, hy_c, hy_out⟩ := hbr2_spec
    have hbr1 := ExecWithin.branch_pos (cond := .eq rRel cOne) (neg := infeasOutCode)
      (by simp [Cond.holds_eq, hx₁_rel, hx₁_c.hcOne])
      (hx₂_ex.seq (hx₃_ex.seq (hx₄_ex.seq hbr2)))
    exact ⟨y, (hx₁_ex.seq hbr1).mono (by omega), hy_c, hy_out⟩

/-- **`O(n³ log(n(C + 1) + 2))` Word-RAM execution certificate (`ExecutesList`).** -/
theorem program_spec (inst : CostFlowInstance) {w : ℕ}
    (hw : Fits w inst.wordBound) (hin : InputFits w inst.encode) :
    ∃ steps ≤ mcfTime inst.n inst.maxAbsCost,
      ExecutesList w program (.init inst.encode) inst.answerWords steps := by
  obtain ⟨x₁, hx₁_ex, hx₁_c⟩ := setupCode_spec inst hw
  have hsol : ∃ y, ExecWithin w solver (.init inst.encode) y
      (4000 * (inst.n + 1) ^ 3 * (Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) + 1) +
        500 * (inst.n + 1) ^ 3 + 25) ∧
      CtxInv inst y ∧ outputList y.mem (y.regs outBase) = inst.answerWords := by
    rcases Nat.eq_zero_or_pos inst.n with hn0 | hn_pos
    · obtain ⟨y, hy_ex, hy_c, hy_out⟩ := zeroNOutCode_spec inst hw hn0 hx₁_c
      have hbr := ExecWithin.branch_pos (cond := .eq rNOrig cZero) (neg := solveNonZeroCode)
        (by simp [Cond.holds_eq, hx₁_c.hrNOrig, hx₁_c.hcZero, hn0]) hy_ex
      exact ⟨y, (hx₁_ex.seq hbr).mono (by omega), hy_c, hy_out⟩
    · obtain ⟨y, hy_ex, hy_c, hy_out⟩ := solveNonZeroCode_spec inst hw hin hn_pos hx₁_c
      have hbr := ExecWithin.branch_neg (cond := .eq rNOrig cZero) (pos := zeroNOutCode)
        (by simp [Cond.holds_eq, hx₁_c.hrNOrig, hx₁_c.hcZero]; omega) hy_ex
      exact ⟨y, (hx₁_ex.seq hbr).mono (by omega), hy_c, hy_out⟩
  obtain ⟨y, ⟨steps, hsteps, hex⟩, hy_c, hy_out⟩ := hsol
  have hlen_ans : inst.answerWords.length ≤ 1 + inst.n * inst.n + inst.n := by
    unfold CostFlowInstance.answerWords
    cases inst.solve with
    | none => simp
    | some res =>
      simp only [List.length_cons, List.length_append, CostFlowInstance.flatMap_finRange_length,
        List.length_map, List.length_finRange]; omega
  have hfit : Fits w (y.regs outBase + (outputList y.mem (y.regs outBase)).length) := by
    rw [hy_out, hy_c.houtBase]
    exact fits_addr hw (by
      unfold outAddr ordAddr curAddr piAddr exAddr flowAddr scCostAddr capAddr; nlinarith)
  have hexL : ExecutesList w program (.init inst.encode) inst.answerWords (steps + 1) := by
    have h := hex.executesList outBase hfit
    rw [hy_out] at h
    exact h
  have hle_mcf : steps + 1 ≤ mcfTime inst.n inst.maxAbsCost := by
    unfold mcfTime
    have hcub : 1 ≤ (inst.n + 1) ^ 3 := Nat.one_le_pow 3 _ (Nat.succ_pos _)
    have h4k : 4000 * (inst.n + 1) ^ 3 *
          (Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) + 1) ≤
        50000 * (inst.n + 1) ^ 3 *
          (Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) + 1) := by
      gcongr; decide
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
    simp only [List.length_cons, List.length_append, CostFlowInstance.flatMap_finRange_length,
      List.length_map, List.length_finRange]
    omega

/-- **Unconditional multi-tape Turing-machine polynomial-time transfer:**
minimum-cost flow (`CostFlowInstance.answerWords`) is computable in polynomial time on a
deterministic multi-tape Turing machine via `WordRAM.Turing.ListOutput`. -/
theorem turingComputableInPolyTime_costScaling :
    Turing.MultiTapeTM.ComputableInPolyTime CostFlowInstance.answerWords
      encCostFlowInstance (encList encNat) := by
  let L : CostFlowInstance → ℕ := fun inst => (encCostFlowInstance inst).length
  have hlen_enc : ∀ inst : CostFlowInstance,
      1 + 2 * inst.n * inst.n + inst.n ≤ L inst := fun inst => by
    rw [← inst.length_encode]
    exact length_le_length_encList encNat inst.encode
  have hn_le : ∀ inst : CostFlowInstance, inst.n ≤ L inst := fun inst => by
    have := hlen_enc inst
    omega
  have hcap_lt : ∀ inst : CostFlowInstance, inst.maxCap ≤ 2 ^ L inst := fun inst =>
    Finset.sup_le fun p _ => (val_lt_two_pow_encLen (mem_encode_cap inst p.fst p.snd)).le
  have hcost_lt : ∀ inst : CostFlowInstance, inst.maxAbsCost ≤ 2 ^ L inst := fun inst =>
    Finset.sup_le fun p _ => by
      have h1 : Signed.encode (inst.cost p.fst p.snd) < 2 ^ L inst :=
        val_lt_two_pow_encLen (mem_encode_cost inst p.fst p.snd)
      have h2 : (inst.cost p.fst p.snd).natAbs ≤ Signed.encode (inst.cost p.fst p.snd) := by
        unfold Signed.encode
        split_ifs <;> omega
      omega
  obtain ⟨width, hwidth_tm, hwidth_ge⟩ := exists_unary_majorant
    (((PolyBounded.const 3).mul PolyBounded.self).add (PolyBounded.const 16) :
      PolyBounded L (fun inst => 3 * L inst + 16))
  have hallowed : ∀ inst : CostFlowInstance, Fits (width inst) inst.wordBound := fun inst => by
    set P := 2 ^ L inst
    have h2pos : 1 ≤ P := Nat.one_le_two_pow
    have hn2 : inst.n ≤ P := (hn_le inst).trans Nat.lt_two_pow_self.le
    have hU := hcap_lt inst
    have hC := hcost_lt inst
    have ht1 : 8 * (24 * inst.n + 2) * (inst.n + 2) * (inst.maxAbsCost + 2) ≤
        8 * (26 * P) * (3 * P) * (3 * P) := by gcongr <;> omega
    have ht2 : 16 * (inst.n + 1) ^ 2 * (inst.maxCap + 2) ≤ 16 * (2 * P) ^ 2 * (3 * P) := by
      gcongr <;> omega
    have hpow : 2 ^ (3 * L inst + 16) = 65536 * P ^ 3 := by
      rw [pow_add, pow_mul']
      ring
    have hP3 : 1 ≤ P ^ 3 := Nat.one_le_pow 3 P h2pos
    have hwb_lt : inst.wordBound < 2 ^ (3 * L inst + 16) := by
      unfold CostFlowInstance.wordBound
      rw [hpow]
      nlinarith
    exact lt_of_lt_of_le hwb_lt (Nat.pow_le_pow_right (by decide) (hwidth_ge inst))
  have hfits : ∀ inst : CostFlowInstance, InputFits (width inst) inst.encode := fun inst =>
    inputFits_of_length_encList_le (by have := hwidth_ge inst; change L inst ≤ width inst; omega)
  have hencode : Turing.MultiTapeTM.ComputableInPolyTime CostFlowInstance.encode
      encCostFlowInstance (encList encNat) :=
    (Turing.MultiTapeTM.ComputableInPolyTime.id' (encIn := encCostFlowInstance)).of_enc_eq
      fun _ => rfl
  have htime : PolyBounded L (fun inst => mcfTime inst.n inst.maxAbsCost) := by
    refine (((PolyBounded.const 250000).mul
      ((PolyBounded.self.add (PolyBounded.const 1)).pow 4))).mono fun inst => ?_
    have hn := hn_le inst
    have hC := hcost_lt inst
    have hL1 : 1 ≤ L inst := by have := hlen_enc inst; omega
    have h2ge2 : 2 ≤ 2 ^ L inst := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hL1
    have hn2 : inst.n ≤ 2 ^ L inst := hn.trans Nat.lt_two_pow_self.le
    have harg : (inst.n + 1) * (inst.maxAbsCost + 1) + 2 < 2 ^ (2 * L inst + 3) := by
      have hmul : (inst.n + 1) * (inst.maxAbsCost + 1) ≤ (2 * 2 ^ L inst) * (2 * 2 ^ L inst) := by
        gcongr <;> omega
      have hpow : 2 ^ (2 * L inst + 3) = 8 * (2 ^ L inst * 2 ^ L inst) := by
        rw [pow_add, two_mul, pow_add]
        ring
      rw [hpow]
      nlinarith
    have hlog : Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) ≤ 2 * L inst + 3 :=
      (Nat.log_lt_of_lt_pow (by omega) harg).le
    unfold mcfTime
    have hm1 : 50000 * (inst.n + 1) ^ 3 *
        (Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) + 1) ≤
        50000 * (L inst + 1) ^ 3 * (3 * (L inst + 1)) := by
      gcongr
      omega
    have hm2 : (inst.n + 1) ^ 3 ≤ (L inst + 1) ^ 4 :=
      (Nat.pow_le_pow_left (by omega) 3).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide))
    have h4 : 50000 * (L inst + 1) ^ 3 * (3 * (L inst + 1)) = 150000 * (L inst + 1) ^ 4 := by ring
    omega
  have hlen : PolyBounded L (fun inst => inst.answerWords.length) :=
    (PolyBounded.self.add (PolyBounded.const 1)).mono fun inst => by
      have h1 := length_answerWords_le inst
      have h2 := hlen_enc inst
      nlinarith
  exact computesListInTime_costScalingMinCostFlow.turingComputableInPolyTime_of_width
    Cslib.WordRAM.checkedOp_polyTime hwidth_tm hallowed hfits hencode htime hlen

end WordRAM

/-! ### Exact `O(n³ log(n + 2))` maximum-flow specialization -/

section MaxFlowSpecialization

/-- Embed a maximum-flow `PushRelabel.Instance` into an `(n + 1)`-vertex unit-cost
`CostFlowInstance` by adding an auxiliary vertex `r = n` with return path `t → r → s`
carrying cost `-1` on `(r, s)` and capacity `∑ v, cap s v`. -/
@[expose] def ofMaxFlowInstance (inst : PushRelabel.Instance) : CostFlowInstance where
  n := inst.n + 1
  cap u v :=
    if hu : u.val < inst.n then
      if hv : v.val < inst.n then inst.cap ⟨u.val, hu⟩ ⟨v.val, hv⟩
      else if inst.s ≠ inst.t ∧ u.val = inst.t.val then ∑ w : Fin inst.n, inst.cap inst.s w
      else 0
    else
      if v.val < inst.n then
        if inst.s ≠ inst.t ∧ v.val = inst.s.val then ∑ w : Fin inst.n, inst.cap inst.s w
        else 0
      else 0
  cost u v :=
    if u.val = inst.n ∧ v.val = inst.s.val ∧ inst.s ≠ inst.t then -1 else 0
  balance _ := 0

private theorem maxAbsCost_ofMaxFlowInstance_le_one (inst : PushRelabel.Instance) :
    (ofMaxFlowInstance inst).maxAbsCost ≤ 1 := by
  unfold CostFlowInstance.maxAbsCost
  refine Finset.sup_le fun p _ => ?_
  dsimp only [ofMaxFlowInstance]
  split_ifs <;> decide

private theorem inputFits_ofMaxFlowInstance (inst : PushRelabel.Instance) {w : ℕ}
    (hw : Fits w (ofMaxFlowInstance inst).wordBound) :
    InputFits w (ofMaxFlowInstance inst).encode := by
  set M := ofMaxFlowInstance inst
  have hsq : (M.n + 1) ^ 2 = M.n * M.n + 2 * M.n + 1 := by ring
  have htermU : 32 * (M.n * M.n + 2 * M.n + 1) ≤ M.wordBound := by
    unfold CostFlowInstance.wordBound
    have h1 : 16 * (M.n + 1) ^ 2 * 2 ≤ 16 * (M.n + 1) ^ 2 * (M.maxCap + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [hsq] at h1 ⊢
    omega
  have hlen : M.encode.length ≤ M.wordBound := by
    rw [M.length_encode]
    have h2 : 2 * M.n * M.n = 2 * (M.n * M.n) := by ring
    omega
  refine ⟨hw.of_le hlen, fun x hx => ?_⟩
  unfold CostFlowInstance.encode at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hw.of_le (by omega)
  · rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hx
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu
        have hcap := M.cap_le_maxCap u v
        exact hw.of_le (by
          unfold CostFlowInstance.wordBound
          have h1 : 16 * 1 * (M.maxCap + 2) ≤ 16 * (M.n + 1) ^ 2 * (M.maxCap + 2) :=
            Nat.mul_le_mul_right _ (by rw [hsq]; omega)
          omega)
      · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hx
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu
        have hc := M.cost_natAbs_le_maxAbsCost u v
        have henc : Signed.encode (M.cost u v) ≤ 2 * M.maxAbsCost + 1 :=
          Signed.encode_le_two_mul_add_one hc
        exact hw.of_le (by
          unfold CostFlowInstance.wordBound
          have h1 : 8 * 2 * 2 * (M.maxAbsCost + 2) ≤
              8 * (24 * M.n + 2) * (M.n + 2) * (M.maxAbsCost + 2) := by gcongr <;> omega
          omega)
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
      have hbal : M.balance v = 0 := rfl
      rw [hbal]
      exact hw.of_le (by
        have : Signed.encode 0 = 0 := rfl
        rw [this]; omega)

private theorem mcfTime_mono_cost {n C₁ C₂ : ℕ} (h : C₁ ≤ C₂) :
    mcfTime n C₁ ≤ mcfTime n C₂ := by
  unfold mcfTime
  have hlog : Nat.log 2 ((n + 1) * (C₁ + 1) + 2) ≤ Nat.log 2 ((n + 1) * (C₂ + 1) + 2) :=
    Nat.log_mono_right (by gcongr)
  gcongr

private def restrictMaxFlow (inst : PushRelabel.Instance)
    (g : (ofMaxFlowInstance inst).toCostNetwork.Flow) : inst.toNetwork.Flow where
  toFun u v := g ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
  le_cap u v := by
    have h := g.le_cap ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
    simpa [ofMaxFlowInstance, CostFlowInstance.toCostNetwork, PushRelabel.Instance.toNetwork,
      u.isLt, v.isLt] using h
  conserve v hvs hvt := by
    let v' : Fin (inst.n + 1) := ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
    let r : Fin (inst.n + 1) := ⟨inst.n, Nat.lt_succ_self _⟩
    have hgb : (∑ w : Fin (inst.n + 1), (g v' w : ℤ)) -
        (∑ u : Fin (inst.n + 1), (g u v' : ℤ)) = 0 := g.balance_eq v'
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hgb
    have hvr0 : g v' r = 0 := Nat.eq_zero_of_le_zero (by
      have h := g.le_cap v' r
      have hne : v.val ≠ inst.t.val := fun heq => hvt (Fin.ext heq)
      simpa [ofMaxFlowInstance, CostFlowInstance.toCostNetwork, v', r, v.isLt, hne] using h)
    have hrv0 : g r v' = 0 := Nat.eq_zero_of_le_zero (by
      have h := g.le_cap r v'
      have hne : v.val ≠ inst.s.val := fun heq => hvs (Fin.ext heq)
      simpa [ofMaxFlowInstance, CostFlowInstance.toCostNetwork, v', r, v.isLt, hne] using h)
    have hflast : Fin.last inst.n = r := rfl
    rw [hflast, hvr0, hrv0] at hgb
    simp only [Nat.cast_zero, add_zero] at hgb
    have hcast : (∑ u : Fin inst.n, (g u.castSucc v' : ℤ)) =
        ∑ w : Fin inst.n, (g v' w.castSucc : ℤ) := by omega
    rw [← Nat.cast_sum, ← Nat.cast_sum] at hcast
    exact Int.ofNat.inj hcast

private theorem totalCost_ofMaxFlowInstance (inst : PushRelabel.Instance) (hst : inst.s ≠ inst.t)
    (g : (ofMaxFlowInstance inst).toCostNetwork.Flow) :
    g.totalCost =
      -(g ⟨inst.n, Nat.lt_succ_self _⟩ ⟨inst.s.val, Nat.lt_succ_of_lt inst.s.isLt⟩ : ℤ) := by
  let r : Fin (inst.n + 1) := ⟨inst.n, Nat.lt_succ_self _⟩
  let s' : Fin (inst.n + 1) := ⟨inst.s.val, Nat.lt_succ_of_lt inst.s.isLt⟩
  change (∑ u : Fin (inst.n + 1), ∑ v : Fin (inst.n + 1),
      g u v • (ofMaxFlowInstance inst).toCostNetwork.cost u v) = -(g r s' : ℤ)
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single s']
    · simp [ofMaxFlowInstance, CostFlowInstance.toCostNetwork, r, s', hst]
    · intro v _ hvne
      have hne : v.val ≠ inst.s.val := fun h => hvne (Fin.ext h)
      simp [ofMaxFlowInstance, CostFlowInstance.toCostNetwork, r, hne]
    · intro h; exact absurd (Finset.mem_univ s') h
  · intro u _ hune
    refine Finset.sum_eq_zero fun v _ => ?_
    have hne : u.val ≠ inst.n := fun h => hune (Fin.ext h)
    simp [ofMaxFlowInstance, CostFlowInstance.toCostNetwork, hne]
  · intro h; exact absurd (Finset.mem_univ r) h

private def extendMaxFlow (inst : PushRelabel.Instance) (hst : inst.s ≠ inst.t)
    (f : inst.toNetwork.Flow) (hnonneg : 0 ≤ f.value) :
    (ofMaxFlowInstance inst).toCostNetwork.Flow where
  toFun u v :=
    if hu : u.val < inst.n then
      if hv : v.val < inst.n then f ⟨u.val, hu⟩ ⟨v.val, hv⟩
      else if u.val = inst.t.val then f.value.toNat else 0
    else
      if v.val = inst.s.val then f.value.toNat else 0
  le_cap u v := by
    have hval_le : f.value.toNat ≤ ∑ w : Fin inst.n, inst.cap inst.s w := by
      have hout : (∑ w : Fin inst.n, (f inst.s w : ℤ)) ≤
          ((∑ w : Fin inst.n, inst.cap inst.s w : ℕ) : ℤ) := by
        rw [Nat.cast_sum]
        exact Finset.sum_le_sum fun w _ => Nat.cast_le.mpr (f.le_cap inst.s w)
      have hin : (0 : ℤ) ≤ ∑ x : Fin inst.n, (f x inst.s : ℤ) :=
        Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
      have hv : f.value = (∑ w : Fin inst.n, (f inst.s w : ℤ)) -
          ∑ x : Fin inst.n, (f x inst.s : ℤ) := rfl
      have hcast : (f.value.toNat : ℤ) = f.value := Int.toNat_of_nonneg hnonneg
      exact Nat.cast_le (α := ℤ).mp (by omega)
    dsimp only [ofMaxFlowInstance, CostFlowInstance.toCostNetwork]
    by_cases hu : u.val < inst.n
    · simp only [hu, ↓reduceDIte]
      by_cases hv : v.val < inst.n
      · simp only [hv, ↓reduceDIte]; exact f.le_cap _ _
      · simp only [hv, ↓reduceDIte]
        by_cases hut : u.val = inst.t.val
        · simp only [hut, hst, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
          exact hval_le
        · simp [hut]
    · simp only [hu, ↓reduceDIte]
      by_cases hv : v.val < inst.n
      · simp only [hv, ↓reduceIte]
        by_cases hvs : v.val = inst.s.val
        · simp only [hvs, hst, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
          exact hval_le
        · simp [hvs]
      · have hne : v.val ≠ inst.s.val := by have := inst.s.isLt; omega
        simp [hv, hne]
  balance_eq x := by
    have htot_net : (∑ y : Fin inst.n, f.netOut y) = 0 := by
      simp only [Network.Flow.netOut, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr Finset.sum_comm
    have ht_net : f.netOut inst.t = -f.value := by
      have h1 := Fintype.sum_eq_add inst.s inst.t hst fun y hy => f.netOut_eq_zero hy.1 hy.2
      have hs : f.netOut inst.s = f.value := rfl
      omega
    change (∑ w : Fin (inst.n + 1),
        ((if hu : x.val < inst.n then
            if hv : w.val < inst.n then f ⟨x.val, hu⟩ ⟨w.val, hv⟩
            else if x.val = inst.t.val then f.value.toNat else 0
          else if w.val = inst.s.val then f.value.toNat else 0 : ℕ) : ℤ)) -
      (∑ u : Fin (inst.n + 1),
        ((if hu : u.val < inst.n then
            if hv : x.val < inst.n then f ⟨u.val, hu⟩ ⟨x.val, hv⟩
            else if u.val = inst.t.val then f.value.toNat else 0
          else if x.val = inst.s.val then f.value.toNat else 0 : ℕ) : ℤ)) = 0
    by_cases hx : x.val < inst.n
    · let xv : Fin inst.n := ⟨x.val, hx⟩
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hout_i :
          (∑ w : Fin inst.n,
            ((if hu : x.val < inst.n then
                if hv : w.castSucc.val < inst.n then f ⟨x.val, hu⟩ ⟨w.castSucc.val, hv⟩
                else if x.val = inst.t.val then f.value.toNat else 0
              else if w.castSucc.val = inst.s.val then f.value.toNat else 0 : ℕ) : ℤ)) =
          ∑ w : Fin inst.n, (f xv w : ℤ) :=
        Finset.sum_congr rfl fun w _ => by simp [hx, w.isLt, xv]
      have hin_i :
          (∑ u : Fin inst.n,
            ((if hu : u.castSucc.val < inst.n then
                if hv : x.val < inst.n then f ⟨u.castSucc.val, hu⟩ ⟨x.val, hv⟩
                else if u.castSucc.val = inst.t.val then f.value.toNat else 0
              else if x.val = inst.s.val then f.value.toNat else 0 : ℕ) : ℤ)) =
          ∑ u : Fin inst.n, (f u xv : ℤ) :=
        Finset.sum_congr rfl fun u _ => by simp [hx, u.isLt, xv]
      rw [hout_i, hin_i]
      simp only [Fin.val_last, Nat.lt_irrefl, ↓reduceDIte, hx]
      have hnet_eq : (∑ w : Fin inst.n, (f xv w : ℤ)) - (∑ u : Fin inst.n, (f u xv : ℤ)) =
          f.netOut xv := rfl
      have hval_cast : (f.value.toNat : ℤ) = f.value := Int.toNat_of_nonneg hnonneg
      by_cases hxs : xv = inst.s
      · have hnet_s : f.netOut xv = f.value := hxs ▸ rfl
        rw [ite_eq_right (fun h => hst (hxs ▸ Fin.ext h)), ite_eq_left (congrArg Fin.val hxs)]
        simp only [Nat.cast_zero, add_zero]; omega
      · have hxs_val : x.val ≠ inst.s.val := fun h => hxs (Fin.ext h)
        by_cases hxt : xv = inst.t
        · have hnet_t : f.netOut xv = -f.value := hxt ▸ ht_net
          rw [ite_eq_left (congrArg Fin.val hxt), ite_eq_right hxs_val]
          simp only [Nat.cast_zero, add_zero]; omega
        · have hnet0 : f.netOut xv = 0 := f.netOut_eq_zero hxs hxt
          rw [ite_eq_right (fun h => hxt (Fin.ext h)), ite_eq_right hxs_val]
          simp only [Nat.cast_zero, add_zero]; omega
    · have hxn : x.val = inst.n := by
        have hlt : x.val < inst.n + 1 := x.isLt
        omega
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [hxn, Nat.lt_irrefl, ↓reduceDIte, Fin.val_last, Fin.val_castSucc, Fin.is_lt,
        show inst.n ≠ inst.s.val by have := inst.s.isLt; omega, ↓reduceIte, Nat.cast_zero,
        add_zero]
      have hsum_eq : ∀ (a : Fin inst.n),
          (∑ w : Fin inst.n, ((if w.val = a.val then f.value.toNat else 0 : ℕ) : ℤ)) =
            (f.value.toNat : ℤ) := fun a => by
        rw [Finset.sum_eq_single a
          (fun w _ hne => by simp [show w.val ≠ a.val from fun h => hne (Fin.ext h)])
          (fun h => absurd (Finset.mem_univ a) h)]; simp
      rw [hsum_eq inst.s, hsum_eq inst.t, sub_self]

/-- **Exact `O(n³ log(n + 2))` deterministic Word-RAM maximum flow via cost scaling:**
running `program` on `ofMaxFlowInstance inst` halts in `mcfTime (inst.n + 1) 1` instructions
and outputs an exact maximum `s`–`t` flow on `inst.toNetwork`. -/
theorem maxFlow_of_costScaling (inst : PushRelabel.Instance) {w : ℕ}
    (hw : Fits w (ofMaxFlowInstance inst).wordBound) :
    (∃ steps ≤ mcfTime (inst.n + 1) 1,
      ExecutesList w program (.init (ofMaxFlowInstance inst).encode)
        (ofMaxFlowInstance inst).answerWords steps) ∧
      ∃ res, (ofMaxFlowInstance inst).solve = some res ∧
        ∃ f : inst.toNetwork.Flow,
          (∀ u v : Fin inst.n,
            f u v = res.fst ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩
              ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩) ∧
          f.IsMaxFlow := by
  have hin := inputFits_ofMaxFlowInstance inst hw
  obtain ⟨steps, hle, hex⟩ := program_spec (ofMaxFlowInstance inst) hw hin
  have hle1 : steps ≤ mcfTime (inst.n + 1) 1 :=
    hle.trans (mcfTime_mono_cost (maxAbsCost_ofMaxFlowInstance_le_one inst))
  have hfeas : Nonempty (ofMaxFlowInstance inst).toCostNetwork.Flow :=
    ⟨CostNetwork.Flow.zero _ fun _ => rfl⟩
  have hne_none : (ofMaxFlowInstance inst).solve ≠ none :=
    mt (CostFlowInstance.solve_eq_none_iff _).mp (not_not.mpr hfeas)
  cases hsol : (ofMaxFlowInstance inst).solve with
  | none => exact absurd hsol hne_none
  | some res =>
    obtain ⟨g, hgeq, hgmin, _, _⟩ := CostFlowInstance.solve_some_isMinCost hsol
    refine ⟨⟨steps, hle1, hex⟩, res, rfl, restrictMaxFlow inst g, fun u v => ?_, fun h => ?_⟩
    · exact congrFun (congrFun hgeq ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩)
        ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
    · by_cases hst : inst.s = inst.t
      · rw [h.value_eq_zero_of_s_eq_t hst, (restrictMaxFlow inst g).value_eq_zero_of_s_eq_t hst]
      · let r : Fin (inst.n + 1) := ⟨inst.n, Nat.lt_succ_self _⟩
        let s' : Fin (inst.n + 1) := ⟨inst.s.val, Nat.lt_succ_of_lt inst.s.isLt⟩
        have hval_f : (restrictMaxFlow inst g).value = (g r s' : ℤ) := by
          have hgb : (∑ w : Fin (inst.n + 1), (g s' w : ℤ)) -
              (∑ u : Fin (inst.n + 1), (g u s' : ℤ)) = 0 := g.balance_eq s'
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hgb
          have hsr0 : g s' r = 0 := Nat.eq_zero_of_le_zero (by
            have hc := g.le_cap s' r
            have hne : inst.s.val ≠ inst.t.val := fun heq => hst (Fin.ext heq)
            simpa [ofMaxFlowInstance, CostFlowInstance.toCostNetwork, s', r, inst.s.isLt, hne]
              using hc)
          have hflast : Fin.last inst.n = r := rfl
          rw [hflast, hsr0] at hgb
          simp only [Nat.cast_zero, add_zero] at hgb
          change (∑ w : Fin inst.n, (g s' w.castSucc : ℤ)) -
            (∑ u : Fin inst.n, (g u.castSucc s' : ℤ)) = (g r s' : ℤ)
          omega
        by_cases hneg : h.value < 0
        · rw [hval_f]; omega
        · have hnonneg : 0 ≤ h.value := not_lt.mp hneg
          have hcmp := hgmin (extendMaxFlow inst hst h hnonneg)
          rw [totalCost_ofMaxFlowInstance inst hst g,
            totalCost_ofMaxFlowInstance inst hst (extendMaxFlow inst hst h hnonneg)] at hcmp
          have hext_rs :
              (extendMaxFlow inst hst h hnonneg).toFun ⟨inst.n, Nat.lt_succ_self _⟩
                ⟨inst.s.val, Nat.lt_succ_of_lt inst.s.isLt⟩ = h.value.toNat := by
            simp [extendMaxFlow]
          have hcast : (h.value.toNat : ℤ) = h.value := Int.toNat_of_nonneg hnonneg
          dsimp only [r, s'] at hval_f
          have hcmp' : -(g.toFun ⟨inst.n, Nat.lt_succ_self _⟩
              ⟨inst.s.val, Nat.lt_succ_of_lt inst.s.isLt⟩ : ℤ) ≤ -(h.value.toNat : ℤ) := by
            simpa only [hext_rs] using hcmp
          have hval_f' : (restrictMaxFlow inst g).value =
              (g.toFun ⟨inst.n, Nat.lt_succ_self _⟩
                ⟨inst.s.val, Nat.lt_succ_of_lt inst.s.isLt⟩ : ℤ) := hval_f
          linarith

end MaxFlowSpecialization

end Cslib.Algorithms.WordRAM.CostScalingMinCostFlow
