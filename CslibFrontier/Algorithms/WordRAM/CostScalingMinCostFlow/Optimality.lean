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
public import CslibFrontier.Computability.WordRAM.Signed.Encoding
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.List.RowMajorFinRange
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Problem instances, `ε`-optimality, arc fixing, and pseudoflow types for cost scaling

Defines `CostFlowInstance`, its word and binary encodings, its word-size envelope and
`O(n³ log(nC))` instruction budget `mcfTime`, exact integer cost scaling (`scaledNetwork`,
`reducedCost`, `resReducedCost`, `IsEpsOptimal`), Tardos–Goldberg–Tarjan reduced-cost arc fixing
with a sharp `(n - 1) * ε` directed `n`-cycle boundary witness, and the core pseudoflow and
admissible-order structures used by the pure and Word-RAM cost-scaling solvers.

## Main definitions

* `Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.CostFlowInstance`,
  `CostFlowInstance.toCostNetwork`, `CostFlowInstance.encode`, `CostFlowInstance.wordBound`,
  `encCostFlowInstance`, `mcfTime`: problem instances, encodings, and Word-RAM budget.
* `Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.scaledNetwork`, `reducedCost`, `resReducedCost`,
  `IsEpsOptimal`, `PriceFixed`: `(n + 1)`-scaled costs, `ε`-optimality, and arc fixing.
* `Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.sharpCycleNetwork`, `sharpCycleZeroFlow`,
  `sharpCycleUnitFlow`: explicit directed `n`-cycle witness at `|c_π| = (n - 1) * ε`.
* `Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.Pseudoflow`, `Pseudoflow.IsAdmissible`,
  `AdmissibleOrdered`, `RefineState`, `ofFlow`: pseudoflows and relabel-to-front phase state.

## Main results

* `Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.sum_resReducedCost_isResCycle`: telescoping sum
  of reduced costs around any residual cycle.
* `Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.priceFixed_of_abs_reducedCost_gt`,
  `epsOptimal_agree_of_abs_reducedCost_ge`, `sharpCycle_boundary_witness`: strongly polynomial
  arc-fixing criteria and sharp `n`-cycle boundary witness ([Tardos1985]; [GoldbergTarjan1990]).

## Implementation notes

* `AdmissibleOrdered` is defined as a `Prop`-valued `structure` with named fields (`nodup`, `mem`,
  `idxOf_lt`) so downstream invariants and Word-RAM proofs avoid positional conjunction chains.
* Arc costs are scaled by `|V| + 1` in `scaledNetwork` so that `1`-optimality implies every simple
  residual cycle has scaled cost `≥ -|V| > -(|V| + 1)`, hence nonnegative unscaled integer cost.
* Antiparallel arcs `(u, v)` and `(v, u)` may carry independent costs and self-loops `(v, v)` are
  admitted directly, matching `Cslib.Algorithms.Lean.MaxFlow.CostNetwork` and `ResArc`.

## References

* [M. Klein, *A Primal Method for Minimal Cost Flows with Applications to the Assignment and
  Transportation Problems*][Klein1967]
* [É. Tardos,
  *A Strongly Polynomial Minimum Cost Circulation Algorithm*][Tardos1985]
* [A. V. Goldberg and R. E. Tarjan,
  *Finding Minimum-Cost Circulations by Successive Approximation*][GoldbergTarjan1990]
* [A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*][Schrijver2003]
-/

public section

namespace Cslib.Algorithms.WordRAM.CostScalingMinCostFlow

open Cslib.WordRAM
open Cslib.WordRAM.Signed
open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Lean.MaxFlow.CostNetwork
open Cslib.Encoding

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
  have hflat : ∀ (g : Fin inst.n → Fin inst.n → ℕ),
      ((List.finRange inst.n).flatMap fun u => (List.finRange inst.n).map (g u)).length =
        inst.n * inst.n := fun _ => by
    simp [List.length_flatMap, List.map_const', List.sum_replicate]
  simp only [encode, List.length_cons, List.length_append, hflat,
    List.length_map, List.length_finRange]
  ring

theorem encode_injective : Function.Injective encode := by
  intro a b h
  rcases a with ⟨na, capa, costa, bala⟩
  rcases b with ⟨nb, capb, costb, balb⟩
  simp only [encode, List.cons.injEq] at h
  rcases h with ⟨rfl, hrest⟩
  -- Split the concatenated capacity, cost, and balance sections by their fixed lengths.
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
  -- Recover pointwise equality of `cap`, `cost`, and `balance`.
  have hcap_eq : capa = capb := by
    funext u v
    have hlt : u.val * na + v.val < na * na := List.mul_add_lt_sq u.isLt v.isLt
    have hlen : ((List.finRange na).flatMap fun a => (List.finRange na).map (capa a)).length =
        na * na := by
      simp [List.length_flatMap, List.map_const', List.sum_replicate]
    have hlenb : ((List.finRange na).flatMap fun a => (List.finRange na).map (capb a)).length =
        na * na := by
      simp [List.length_flatMap, List.map_const', List.sum_replicate]
    have ha := List.getElem_flatMap_finRange capa u v (hlen.symm ▸ hlt)
    have hb := List.getElem_flatMap_finRange capb u v (hlenb.symm ▸ hlt)
    rw [← ha, ← hb]
    simp only [hcap]
  have hcost_eq : costa = costb := by
    funext u v
    have hlt : u.val * na + v.val < na * na := List.mul_add_lt_sq u.isLt v.isLt
    have hlen : ((List.finRange na).flatMap fun a =>
        (List.finRange na).map fun b => Signed.encode (costa a b)).length = na * na := by
      simp [List.length_flatMap, List.map_const', List.sum_replicate]
    have hlenb : ((List.finRange na).flatMap fun a =>
        (List.finRange na).map fun b => Signed.encode (costb a b)).length = na * na := by
      simp [List.length_flatMap, List.map_const', List.sum_replicate]
    have ha := List.getElem_flatMap_finRange (fun x y => Signed.encode (costa x y)) u v
      (hlen.symm ▸ hlt)
    have hb := List.getElem_flatMap_finRange (fun x y => Signed.encode (costb x y)) u v
      (hlenb.symm ▸ hlt)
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

/-- Explicit `O((n + 1)³ (log₂((n + 1)(C + 1) + 2) + 1))` Word-RAM instruction budget. -/
@[expose] def mcfTime (n C : ℕ) : ℕ :=
  50000 * (n + 1) ^ 3 * (Nat.log 2 ((n + 1) * (C + 1) + 2) + 1) + 50000 * (n + 1) ^ 3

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

section ScaledOptimality

variable [Fintype V]

private theorem sum_resReducedCost_isResWalk {M : CostNetwork V ℤ}
    (M' : CostNetwork V ℤ) {f : M.Flow} (π : V → ℤ) :
    ∀ {u v : V} {arcs : List (ResArc V)}, f.IsResWalk u v arcs →
      (arcs.map (resReducedCost M' π)).sum = M'.walkCost arcs + π u - π v
  | u, v, [], h => by
    have huv : u = v := h
    subst huv
    simp [CostNetwork.walkCost]
  | u, v, a :: rest, ⟨hsrc, _, hrest⟩ => by
    have ih := sum_resReducedCost_isResWalk M' π hrest
    simp only [List.map_cons, List.sum_cons, CostNetwork.walkCost_cons, resReducedCost, hsrc]
    omega

/-- The sum of reduced costs `resReducedCost M' π` along any residual cycle `arcs` equals its
unshifted walk cost `M'.walkCost arcs`, because vertex potentials telescope around the cycle. -/
theorem sum_resReducedCost_isResCycle {M : CostNetwork V ℤ}
    (M' : CostNetwork V ℤ) {f : M.Flow} (π : V → ℤ) {arcs : List (ResArc V)}
    (hc : f.IsResCycle arcs) :
    (arcs.map (resReducedCost M' π)).sum = M'.walkCost arcs := by
  cases arcs with
  | nil => exact hc.elim
  | cons a rest =>
    have h := sum_resReducedCost_isResWalk M' π hc.1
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

private theorem isResCycle_length_le_card {M : CostNetwork V ℤ} {f : M.Flow}
    {arcs : List (ResArc V)} (hc : f.IsResCycle arcs) : arcs.length ≤ Fintype.card V := by
  cases arcs with
  | nil => exact hc.elim
  | cons a rest =>
    have hnd : ((a :: rest).map ResArc.src).Nodup := hc.2
    simpa [List.length_map] using hnd.length_le_card

end ScaledOptimality

/-! ### Strongly polynomial arc-fixing and sharp `n`-cycle boundary witness -/

/-- Arc `(u, v)` is price-fixed at flow value `f u v` if every minimum-cost flow agrees with `f`
on `(u, v)`. -/
@[expose] def PriceFixed [Fintype V] (M : CostNetwork V ℤ) (f : M.Flow) (u v : V) : Prop :=
  ∀ fStar : M.Flow, fStar.IsMinCost → fStar u v = f u v

/-- Reverse a residual step `(src, dst, isFwd) ↦ (dst, src, !isFwd)`. -/
@[expose] def flipArc (a : ResArc V) : ResArc V :=
  ⟨a.dst, a.src, !a.isFwd⟩

/-- Reversing a residual arc negates its reduced cost. -/
theorem resReducedCost_flipArc (M : CostNetwork V ℤ) (π : V → ℤ) (a : ResArc V) :
    resReducedCost M π (flipArc a) = -resReducedCost M π a := by
  rcases a with ⟨u, v, b⟩
  cases b <;> simp [flipArc, resReducedCost, CostNetwork.resCost] <;> omega

section ArcFixing

variable [Fintype V]

/-- Antisymmetric double sum over `S × V` cancels on `S × S`, leaving only the cut `S × (V \ S)`. -/
theorem sum_sdiff_antisymm [DecidableEq V] (S : Finset V) (h : V → V → ℤ) :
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

private theorem cut_sum_flow_diff_eq_zero [DecidableEq V] {M : CostNetwork V ℤ}
    (f g : M.Flow) (S : Finset V) :
    (∑ x ∈ S, ∑ y ∈ Finset.univ \ S,
      (((g x y : ℤ) - (f x y : ℤ)) - ((g y x : ℤ) - (f y x : ℤ)))) = 0 := by
  have htot : (∑ x ∈ S, ∑ y : V,
      (((g x y : ℤ) - (f x y : ℤ)) - ((g y x : ℤ) - (f y x : ℤ)))) = 0 :=
    Finset.sum_eq_zero fun x _ => by
      have h1 := g.balance_eq x
      have h2 := f.balance_eq x
      simp only [Finset.sum_sub_distrib]
      omega
  rw [← sum_sdiff_antisymm S (fun x y => (g x y : ℤ) - (f x y : ℤ))]
  exact htot

private def diffRel {M : CostNetwork V ℤ} (f g : M.Flow) (x y : V) : Prop :=
  g x y < f x y ∨ f y x < g y x

private theorem exists_path_of_diffRel_rev {M : CostNetwork V ℤ}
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

private theorem exists_path_of_flow_diff_lt {M : CostNetwork V ℤ}
    {f g : M.Flow} {u v : V} (hlt : f u v < g u v) :
    Relation.ReflTransGen (diffRel f g) u v :=
  exists_path_of_diffRel_rev (Or.inr hlt)

private theorem exists_path_of_flow_diff_gt {M : CostNetwork V ℤ}
    {f g : M.Flow} {u v : V} (hlt : g u v < f u v) :
    Relation.ReflTransGen (diffRel f g) v u :=
  exists_path_of_diffRel_rev (Or.inl hlt)

private theorem lift_diffPath_to_resWalk {M : CostNetwork V ℤ} {f g : M.Flow} :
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
      · have hcap := f.le_cap z w
        simp only [CostNetwork.Flow.resCap, ↓reduceIte]
        omega
      · rcases List.mem_cons.mp hb with rfl | hb'
        · simp only [flipArc, Bool.not_true, CostNetwork.Flow.resCap, Bool.false_eq_true,
            ↓reduceIte]
          omega
        · exact hfres b hb'
    · refine ⟨⟨z, w, false⟩ :: rest, ⟨rfl, ?_, hwalk⟩, by simpa using hsrcs, fun b hb => ?_⟩
      · simp only [CostNetwork.Flow.resCap, Bool.false_eq_true, ↓reduceIte]
        omega
      · rcases List.mem_cons.mp hb with rfl | hb'
        · have hcap := g.le_cap w z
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
    obtain ⟨hnd_drop, _, hdisj⟩ := List.nodup_append.mp hnd
    exact List.nodup_cons.mpr ⟨fun hmem => hdisj y hmem y (List.mem_singleton_self y) rfl, hnd_drop⟩

private theorem exists_resCycle_of_flow_diff {M : CostNetwork V ℤ}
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
    have hrest_le : rest.length ≤ Fintype.card V - 1 := by
      simp only [List.length_cons] at hlen
      omega
    exact ⟨⟨u, v, true⟩, rest, hcyc, hrest_le, hfres, Or.inr ⟨hlt, rfl⟩⟩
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
    have hrest_le : rest.length ≤ Fintype.card V - 1 := by
      simp only [List.length_cons] at hlen
      omega
    exact ⟨⟨v, u, false⟩, rest, hcyc, hrest_le, hfres, Or.inl ⟨hgt, rfl⟩⟩

private theorem list_map_neg_sum {α : Type*} (g : α → ℤ) :
    ∀ l : List α, (l.map fun b => -g b).sum = -(l.map g).sum
  | [] => by simp
  | b :: bs => by
    simp only [List.map_cons, List.sum_cons, list_map_neg_sum g bs]
    omega

private theorem walkCost_le_of_epsOptimal_cycle {M : CostNetwork V ℤ}
    {f g : M.Flow} {π : V → ℤ} {ε : ℤ} (hε : 0 ≤ ε) (hopt : IsEpsOptimal M f π ε)
    {a₀ : ResArc V} {rest : List (ResArc V)} (hcyc : g.IsResCycle (a₀ :: rest))
    (hfres : ∀ b ∈ rest, 0 < f.resCap (flipArc b)) :
    M.walkCost (a₀ :: rest) ≤
      resReducedCost M π a₀ + ((Fintype.card V - 1 : ℕ) : ℤ) * ε := by
  have hsum := sum_resReducedCost_isResCycle M π hcyc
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

private theorem epsOptimal_arc_extreme_of_abs_gt {M : CostNetwork V ℤ}
    {f : M.Flow} {π : V → ℤ} {ε : ℤ} (hopt : IsEpsOptimal M f π ε) {u v : V}
    (hε_lt : ε < |reducedCost M π u v|) :
    (0 < reducedCost M π u v → f u v = 0) ∧
    (reducedCost M π u v < 0 → f u v = M.cap u v) := by
  refine ⟨fun hpos => ?_, fun hneg => ?_⟩
  · by_contra hne
    have hcap : 0 < f.resCap ⟨v, u, false⟩ := by
      simp only [CostNetwork.Flow.resCap, Bool.false_eq_true, ↓reduceIte]
      omega
    have hle := hopt ⟨v, u, false⟩ hcap
    simp only [resReducedCost, CostNetwork.resCost, Bool.false_eq_true, ↓reduceIte] at hle
    unfold reducedCost at hpos hε_lt
    rw [abs_of_pos hpos] at hε_lt
    omega
  · by_contra hne
    have hfle := f.le_cap u v
    have hcap : 0 < f.resCap ⟨u, v, true⟩ := by
      simp only [CostNetwork.Flow.resCap, ↓reduceIte]
      omega
    have hle := hopt ⟨u, v, true⟩ hcap
    simp only [resReducedCost, CostNetwork.resCost, ↓reduceIte] at hle
    unfold reducedCost at hneg hε_lt
    rw [abs_of_neg hneg] at hε_lt
    omega

private theorem resReducedCost_first_of_flow_diff {M : CostNetwork V ℤ}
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
        · rw [h, abs_zero] at hε_lt
          omega
      have hsat := hfcap hlt0
      have hgle := g.le_cap u v
      omega
    rw [abs_of_pos hrc_pos]
    simp only [resReducedCost, CostNetwork.resCost, Bool.false_eq_true, ↓reduceIte, reducedCost]
    omega
  · have hrc_neg : reducedCost M π u v < 0 := by
      by_contra hge
      have hgt0 : 0 < reducedCost M π u v := by
        rcases lt_or_eq_of_le (not_lt.mp hge) with h | h
        · exact h
        · rw [← h, abs_zero] at hε_lt
          omega
      have hzero := hf0 hgt0
      omega
    rw [abs_of_neg hrc_neg]
    simp only [resReducedCost, CostNetwork.resCost, ↓reduceIte, reducedCost, neg_neg]

/-- **Exact strongly polynomial arc-fixing theorem** ([Tardos1985]; [GoldbergTarjan1990]):
on any network with at least two vertices, if `(f, π)` is `ε`-optimal (`0 ≤ ε`) and
`|reducedCost M π u v| > (|V| - 1) * ε`, then `(u, v)` is price-fixed at `f u v` (`0` if positive,
`M.cap u v` if negative). -/
theorem priceFixed_of_abs_reducedCost_gt {M : CostNetwork V ℤ}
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

/-- **Cross-phase `2nε` persistence theorem** ([GoldbergTarjan1990]):
if `(f, π)` is `ε`-optimal (`0 < ε`), `(g, π')` is `ε'`-optimal (`ε' ≤ ε`), and
`|reducedCost M π u v| ≥ 2 * |V| * ε`, then `g u v = f u v`. -/
theorem epsOptimal_agree_of_abs_reducedCost_ge {M : CostNetwork V ℤ}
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
    have hsum := sum_resReducedCost_isResCycle M π' hcyc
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

end ArcFixing

end Optimality

section SharpCycle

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

private theorem pred_mod_succ {n : ℕ} (hn : 2 ≤ n) (v : Fin n) :
    ((v.val + n - 1) % n + 1) % n = v.val := by
  by_cases hv0 : v.val = 0
  · rw [hv0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n),
      Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
  · have hrewrite : v.val + n - 1 = (v.val - 1) + n := by omega
    have h1 : (v.val + n - 1) % n = v.val - 1 := by
      rw [hrewrite, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt v.isLt]

private theorem succ_mod_pred {n : ℕ} (hn : 2 ≤ n) (u : Fin n) :
    ((u.val + 1) % n + n - 1) % n = u.val := by
  by_cases hu : u.val + 1 < n
  · have hrewrite : u.val + 1 + n - 1 = u.val + n := by omega
    rw [Nat.mod_eq_of_lt hu, hrewrite, Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
  · have hun : u.val = n - 1 := by omega
    rw [hun, Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self,
      Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]

private theorem sharpCycleUnitFlow_balance_eq (n : ℕ) (hn : 2 ≤ n) (v : Fin n) :
    (∑ w : Fin n, ((if w.val = (v.val + 1) % n then 1 else 0 : ℕ) : ℤ)) -
      (∑ u : Fin n, ((if v.val = (u.val + 1) % n then 1 else 0 : ℕ) : ℤ)) = 0 := by
  have hn0 : 0 < n := by omega
  let nxt : Fin n := ⟨(v.val + 1) % n, Nat.mod_lt _ hn0⟩
  let prv : Fin n := ⟨(v.val + n - 1) % n, Nat.mod_lt _ hn0⟩
  have hout : (∑ w : Fin n, ((if w.val = (v.val + 1) % n then 1 else 0 : ℕ) : ℤ)) = 1 := by
    rw [Finset.sum_eq_single nxt]
    · simp [nxt]
    · intro w _ hne
      have hval : w.val ≠ (v.val + 1) % n := fun h => hne (Fin.ext h)
      simp [hval]
    · intro h
      exact absurd (Finset.mem_univ nxt) h
  have hin : (∑ u : Fin n, ((if v.val = (u.val + 1) % n then 1 else 0 : ℕ) : ℤ)) = 1 := by
    rw [Finset.sum_eq_single prv]
    · have hmod : (prv.val + 1) % n = v.val := pred_mod_succ hn v
      simp only [hmod, ↓reduceIte, Nat.cast_one]
    · intro u _ hne
      have hval : v.val ≠ (u.val + 1) % n := by
        intro heq
        apply hne
        apply Fin.ext
        dsimp only [prv]
        rw [heq]
        exact (succ_mod_pred hn u).symm
      simp only [hval, ↓reduceIte, Nat.cast_zero]
    · intro h
      exact absurd (Finset.mem_univ prv) h
  rw [hout, hin, sub_self]

/-- Unit circulation around the cycle of `sharpCycleNetwork n ε`. -/
@[expose] def sharpCycleUnitFlow (n : ℕ) (hn : 2 ≤ n) (ε : ℤ) : (sharpCycleNetwork n ε).Flow where
  toFun u v := if v.val = (u.val + 1) % n then 1 else 0
  le_cap u v := le_rfl
  balance_eq v := by exact sharpCycleUnitFlow_balance_eq n hn v

private def sharpCyclePotential (n : ℕ) (ε : ℤ) (v : Fin n) : ℤ :=
  if v.val = 0 then 0 else ((n - v.val : ℕ) : ℤ) * ε

private theorem sharpCycle_reducedCost_eq_zero {n : ℕ} (hn : 2 ≤ n) (ε : ℤ)
    {u v : Fin n} (hv : v.val = (u.val + 1) % n) :
    (sharpCycleNetwork n ε).cost u v + sharpCyclePotential n ε u -
      sharpCyclePotential n ε v = 0 := by
  dsimp only [sharpCycleNetwork, sharpCyclePotential]
  rw [ite_eq_left hv]
  by_cases hu0 : u.val = 0
  · have hv1 : v.val = 1 := by
      rw [hv, hu0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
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

private theorem sharpCycle_compSlackness_zero {n : ℕ} (hn : 2 ≤ n) (ε : ℤ) :
    (sharpCycleNetwork n ε).CompSlackness (sharpCycleZeroFlow n ε) (sharpCyclePotential n ε) := by
  refine ⟨fun u v hlt => ?_, fun _ _ hpos => absurd hpos (by decide : ¬ 0 < (0 : ℕ))⟩
  have hcap_pos : 0 < (sharpCycleNetwork n ε).cap u v := by
    have h0 : sharpCycleZeroFlow n ε u v = 0 := rfl
    omega
  have hv : v.val = (u.val + 1) % n := by
    by_contra hne
    simp [sharpCycleNetwork, hne] at hcap_pos
  rw [sharpCycle_reducedCost_eq_zero hn ε hv]

private theorem sharpCycle_compSlackness_unit {n : ℕ} (hn : 2 ≤ n) (ε : ℤ) :
    (sharpCycleNetwork n ε).CompSlackness (sharpCycleUnitFlow n hn ε)
      (sharpCyclePotential n ε) := by
  refine ⟨fun u v hlt => ?_, fun u v hpos => ?_⟩
  · have hsat : sharpCycleUnitFlow n hn ε u v = (sharpCycleNetwork n ε).cap u v := rfl
    omega
  · have hv : v.val = (u.val + 1) % n := by
      by_contra hne
      simp [sharpCycleUnitFlow, hne] at hpos
    rw [sharpCycle_reducedCost_eq_zero hn ε hv]

/-- **Sharpness of the `(n - 1) * ε` arc-fixing threshold:** on `sharpCycleNetwork n ε`
(`n ≥ 2`, `0 < ε`), the zero flow is `ε`-optimal with `π = 0`, arc `(0, 1)` attains exact equality
`|reducedCost| = (n - 1) * ε`, and both the zero circulation and the unit circulation are
minimum-cost flows differing on `(0, 1)`. -/
theorem sharpCycle_boundary_witness (n : ℕ) (hn : 2 ≤ n) (ε : ℤ) (hε : 0 < ε) :
    IsEpsOptimal (sharpCycleNetwork n ε) (sharpCycleZeroFlow n ε) (fun _ => 0) ε ∧
      |reducedCost (sharpCycleNetwork n ε) (fun _ => 0) ⟨0, by omega⟩ ⟨1, by omega⟩| =
        ((n - 1 : ℕ) : ℤ) * ε ∧
      (sharpCycleZeroFlow n ε).IsMinCost ∧
      (sharpCycleUnitFlow n hn ε).IsMinCost ∧
      sharpCycleUnitFlow n hn ε ⟨0, by omega⟩ ⟨1, by omega⟩ ≠
        sharpCycleZeroFlow n ε ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  have hv1 : (0 + 1) % n = 1 := by
    rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < n)]
  refine ⟨fun a ha => ?_, ?_,
    CostNetwork.isMinCost_of_compSlackness (sharpCycle_compSlackness_zero hn ε),
    CostNetwork.isMinCost_of_compSlackness (sharpCycle_compSlackness_unit hn ε), ?_⟩
  · rcases a with ⟨u, v, b⟩
    cases b
    · exfalso
      change 0 < sharpCycleZeroFlow n ε v u at ha
      exact absurd ha (by decide : ¬ 0 < (0 : ℕ))
    · have hv : v.val = (u.val + 1) % n := by
        by_contra hne
        simp [CostNetwork.Flow.resCap, sharpCycleNetwork, hne] at ha
      simp only [resReducedCost, CostNetwork.resCost, ↓reduceIte, sharpCycleNetwork, hv,
        add_zero, sub_zero]
      split_ifs
      · have hnn : (0 : ℤ) ≤ ((n - 1 : ℕ) : ℤ) * ε := by nlinarith
        omega
      · omega
  · have hnonneg : (0 : ℤ) ≤ ((n - 1 : ℕ) : ℤ) * ε := by nlinarith
    simp only [reducedCost, sharpCycleNetwork, hv1, ↓reduceIte, add_zero, sub_zero]
    exact abs_of_nonneg hnonneg
  · change (if (1 : ℕ) = (0 + 1) % n then 1 else 0) ≠ 0
    rw [hv1]
    decide

end SharpCycle

/-! ### Pseudoflows, admissible orderings, and phase state -/

section PseudoflowTypes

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
structure AdmissibleOrdered {n : ℕ} {M : CostNetwork (Fin n) ℤ} (f : Pseudoflow M)
    (π : Fin n → ℤ) (ord : List (Fin n)) : Prop where
  /-- The vertex order contains no duplicate vertices. -/
  nodup : ord.Nodup
  /-- Every vertex in `Fin n` appears in `ord`. -/
  mem : ∀ v : Fin n, v ∈ ord
  /-- Every admissible residual arc goes strictly forward in `ord`. -/
  idxOf_lt : ∀ a : ResArc (Fin n), f.IsAdmissible π a → ord.idxOf a.src < ord.idxOf a.dst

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

/-- View a feasible `CostNetwork.Flow` as a `Pseudoflow`. -/
@[expose] def ofFlow {n : ℕ} {M : CostNetwork (Fin n) ℤ} (f : M.Flow) : Pseudoflow M :=
  ⟨f.toFun, f.le_cap⟩

end PseudoflowTypes

end Cslib.Algorithms.WordRAM.CostScalingMinCostFlow
