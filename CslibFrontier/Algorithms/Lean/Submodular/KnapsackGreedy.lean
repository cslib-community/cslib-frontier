/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import CslibFrontier.Algorithms.Lean.Query.Submodular.ValueQuery
public import CslibFrontier.Algorithms.Lean.Query.SumQuery
public import Cslib.Algorithms.Lean.Query.Bounds
public import Cslib.Foundations.Control.Monad.IsMonadHom
public import Mathlib.Analysis.Complex.Exponential
import CslibFrontier.Foundations.Data.List.EraseDups
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Knapsack-Constrained Monotone Submodular Maximization

This module formalizes two classical approximation algorithms for maximizing a monotone submodular
set function `f : Finset α → β` with `0 ≤ f ∅` over a finite ground list `xs : List α` subject to a
linear knapsack budget `modularSum w S ≤ B` with strictly positive item weights `w : α → β`:

1. **Cost-benefit density greedy + best feasible singleton (`knapsackGreedy`, after
   [KhullerMossNaor1999], §2, Algorithm 1 and Theorem 3):** achieves
   `((1 - Real.exp (-1)) / 2) * f OPT ≤ f (knapsackGreedy f w B xs)` using at most `n * (n + 2)`
   value-oracle queries and exactly `n` item-weight queries (`n = xs.toFinset.card`).
2. **Partial enumeration + filtered density greedy (`sviridenkoGreedy`, after [Sviridenko2004], §2,
   Algorithm and Theorem 1):** evaluates all feasible subsets of size `≤ 2` and extends every
   feasible size-`3` seed `S₀` by running density greedy over remaining candidates filtered by
   `w(S₀) + w(e) ≤ B` and `3 * marginalGain f S₀ e ≤ f S₀`. Since `1 / e > 1 / 3`
   (`Real.exp_one_lt_d9`), this achieves
   `(1 - Real.exp (-1)) * f OPT ≤ f (sviridenkoGreedy f w B xs)` using at most `n ^ 5 + n`
   value-oracle queries and exactly `n` item-weight queries.

## Source mapping and scope

* **Generalization of [KhullerMossNaor1999]:** [KhullerMossNaor1999] (*The Budgeted Maximum
  Coverage Problem*, §2 Algorithm 1 / Theorem 3 and §3 Algorithm 2 / Theorem 4) states its
  `(1/2)(1 - 1/e)` modified-greedy and `(1 - 1/e)` partial-enumeration guarantees for **weighted
  set coverage** rather than arbitrary monotone submodular functions. Here
  `half_one_sub_exp_neg_one_mul_le_knapsackGreedy` proves the stronger general monotone submodular
  generalization (which specializes to `weightedCoverage` from
  `CslibFrontier.Algorithms.Lean.Submodular.Basic`).
* **Strictly positive weights (`∀ x ∈ xs, 0 < w x`):** both `knapsackGreedy` and
  `sviridenkoGreedy` require strictly positive item weights on `xs` (excluding zero-weight items
  `w x = 0`, matching the density denominators `W'_i / c_i` in [KhullerMossNaor1999] §2 and eq. (3)
  in [Sviridenko2004] p. 42, whereas [Sviridenko2004] eq. (1) on p. 41 writes nonnegative integer
  costs `c_i`).
* **Explicit marginal-gain filter in `sviridenkoGreedy`:** [Sviridenko2004] §2 (p. 42) runs density
  greedy from each feasible size-`3` seed `U` over all remaining elements `I \ U`, and its proof
  (p. 43) assumes without loss of generality that the first rejected item lies in `S*` (removing
  earlier non-optimal rejected items without affecting the run so inequality (5) applies). Here
  `sviridenkoGreedy` explicitly filters remaining candidates for each seed `S₀` upfront by
  `modularSum w S₀ + w e ≤ B` and `3 * marginalGain f S₀ e ≤ f S₀`; for the top-3 greedy seed
  `S₀ ⊆ OPT`, every `e ∈ OPT \ S₀` passes this filter (`exists_seed_card_three`), preserving both
  the `(1 - 1/e)` guarantee and the `O(n⁵)` value-oracle query bound.
* **Query model:** `Cslib.Query.WeightQuery` models item-weight lookups separately from
  set-function evaluations via `ValueWeightQuery α β := SumQuery (ValueQuery α β) (WeightQuery α β)`
  (read once upfront: `SumQuery.countInr = xs.toFinset.card`). Both `knapsackGreedyQuery` and
  `sviridenkoGreedyQuery` charge value-oracle evaluations separately (`SumQuery.countInl`), matching
  [Sviridenko2004]'s `O(n⁵)` count of "function value computations" (Abstract p. 41, §1 p. 42). No
  Word-RAM or Turing-machine running time is claimed.

## Main definitions

* `Cslib.Algorithms.Lean.Submodular.knapsackGreedy`, `knapsackGreedyM`: pure and monadic
  Khuller–Moss–Naor cost-benefit greedy + best-singleton algorithms.
* `Cslib.Algorithms.Lean.Submodular.sviridenkoGreedy`, `sviridenkoGreedyM`: pure and monadic
  Sviridenko partial-enumeration + filtered density greedy algorithms.
* `Cslib.Query.WeightQuery`, `Cslib.Query.ValueWeightQuery`, `Cslib.Query.knapsackGreedyQuery`,
  `Cslib.Query.sviridenkoGreedyQuery`: `FreeM` oracle query programs separating value-oracle queries
  from item-weight lookups.

## Main results

* `knapsackGreedy_subset_toFinset`, `modularSum_knapsackGreedy_le`,
  `half_one_sub_exp_neg_one_mul_le_knapsackGreedy`: feasibility and `(1/2)(1 - 1/e)` monotone
  submodular generalization of [KhullerMossNaor1999], §2, Algorithm 1 and Theorem 3.
* `sviridenkoGreedy_subset_toFinset`, `modularSum_sviridenkoGreedy_le`,
  `one_sub_exp_neg_one_mul_le_sviridenkoGreedy`: feasibility and `(1 - 1/e)` guarantee
  ([Sviridenko2004], §2, Theorem 1, pp. 42–43).
* `exists_sviridenkoGreedy_beats_knapsackGreedy`: concrete 3-element knapsack instance where
  `knapsackGreedy` achieves `12 / 20 < 1 - 1 / e` while `sviridenkoGreedy` achieves the optimum
  `20`.
* `eval_knapsackGreedyQuery`, `countInr_knapsackGreedyQuery_eq`,
  `two_mul_countInl_knapsackGreedyQuery_eq`, `countInl_knapsackGreedyQuery_le`,
  `knapsackGreedyQuery_upperBound`: soundness and separate value/weight query counts for
  `knapsackGreedyQuery`.
* `eval_sviridenkoGreedyQuery`, `countInr_sviridenkoGreedyQuery_eq`,
  `countInl_sviridenkoGreedyQuery_le`, `sviridenkoGreedyQuery_upperBound`: soundness and separate
  `O(n⁵)` value-query and exact `n` weight-query bounds for `sviridenkoGreedyQuery`
  ([Sviridenko2004], Abstract p. 41, §1 p. 42).

## References

* [KhullerMossNaor1999] Samir Khuller, Anna Moss, and Joseph (Seffi) Naor, *The Budgeted Maximum
  Coverage Problem*, Information Processing Letters 70(1), 39–45, 1999 (author manuscript, 8 pp.:
  §2, Algorithm 1, Lemmas 1–2, and Theorem 3, pp. 3–5; §3, Algorithm 2 and Theorem 4, pp. 5–7).
* [Sviridenko2004] Maxim Sviridenko, *A Note on Maximizing a Submodular Set Function Subject to a
  Knapsack Constraint*, Operations Research Letters 32(1), 41–43, 2004 (§1, eq. (1) and `O(n⁵)`
  function-value query bound, pp. 41–42; §2, Algorithm, eqs. (3)–(7), and Theorem 1, pp. 42–43).
-/

public section

open Cslib (IsMonadHom)

namespace Cslib.Algorithms.Lean.Submodular

/-! ## Pure and monadic building blocks -/

section BuildingBlocks

/-- Pure density scan picking `c ∈ best :: cs` maximizing `(f (insert c S) - valS) / w c`
(breaking ties toward earlier candidates). -/
private def scanDensity {α β : Type*} [DecidableEq α] [Field β] [LinearOrder β]
    (f : Finset α → β) (w : α → β) (S : Finset α) (valS : β)
    (best : α) (bestVal : β) : List α → α × β
  | [] => (best, bestVal)
  | c :: cs =>
    let v := f (insert c S)
    if (bestVal - valS) / w best < (v - valS) / w c then
      scanDensity f w S valS c v cs
    else
      scanDensity f w S valS best bestVal cs

/-- Pure density greedy loop starting from `(S, valS, wS)` over remaining unexamined candidates
`rem`: at each round picks the maximum-density candidate `best ∈ rem`, removes it from `rem`, and
inserts it into `S` iff `wS + w best ≤ B`. -/
private def densityGreedyLoop {α β : Type*} [DecidableEq α] [Field β] [LinearOrder β]
    (f : Finset α → β) (w : α → β) (B : β) :
    ℕ → Finset α → β → β → List α → Finset α × β
  | 0, S, valS, _, _ => (S, valS)
  | fuel + 1, S, valS, wS, rem =>
    match rem with
    | [] => (S, valS)
    | c₀ :: cs =>
      let p := scanDensity f w S valS c₀ (f (insert c₀ S)) cs
      let rem' := rem.filter (· ≠ p.1)
      if wS + w p.1 ≤ B then
        densityGreedyLoop f w B fuel (insert p.1 S) p.2 (wS + w p.1) rem'
      else
        densityGreedyLoop f w B fuel S valS wS rem'

/-- Pure left-to-right scan picking the set in `best :: Ss` maximizing `f`. -/
private def scanBestSet {α β : Type*} [LinearOrder β]
    (f : Finset α → β) (best : Finset α) (bestVal : β) : List (Finset α) → Finset α × β
  | [] => (best, bestVal)
  | S :: Ss =>
    let v := f S
    if bestVal < v then scanBestSet f S v Ss else scanBestSet f best bestVal Ss

/-- Pure scan over feasible size-`3` seeds `S₀`, filtering remaining elements by
`w(S₀) + w(e) ≤ B` and `3 * (f (insert e S₀) - f S₀) ≤ f S₀` before running `densityGreedyLoop`. -/
private def scanTripleSeeds {α β : Type*} [DecidableEq α] [Field β] [LinearOrder β]
    (f : Finset α → β) (w : α → β) (B : β) (u : List α)
    (best : Finset α) (bestVal : β) : List (Finset α) → Finset α × β
  | [] => (best, bestVal)
  | S₀ :: Ss =>
    let v₀ := f S₀
    let w₀ := modularSum w S₀
    let cand := (u.filter (· ∉ S₀)).filter (fun x => w₀ + w x ≤ B)
    let filt := cand.filter (fun x => 3 * (f (insert x S₀) - v₀) ≤ v₀)
    let p := densityGreedyLoop f w B filt.length S₀ v₀ w₀ filt
    if bestVal < p.2 then
      scanTripleSeeds f w B u p.1 p.2 Ss
    else
      scanTripleSeeds f w B u best bestVal Ss

/-- Pure lookup table built by reading `w` on every element of `u`. -/
private def readWeights {α β : Type*} [DecidableEq α] [Zero β] (w : α → β) : List α → α → β
  | [] => fun _ => 0
  | x :: xs => fun y => if y = x then w x else readWeights w xs y

/-- Monadic lookup table querying `getWeight x` once for each element `x ∈ u`. -/
private def readWeightsM {α β : Type} {m : Type → Type*} [Monad m] [DecidableEq α] [Zero β]
    (getWeight : α → m β) : List α → m (α → β)
  | [] => return fun _ => 0
  | x :: xs => do
    let wx ← getWeight x
    let rest ← readWeightsM getWeight xs
    return fun y => if y = x then wx else rest y

/-- Monadic density scan issuing one `evalSet` call per element of `cs`. -/
private def scanDensityM {α β : Type} {m : Type → Type*} [Monad m] [DecidableEq α]
    [Field β] [LinearOrder β]
    (evalSet : Finset α → m β) (w : α → β) (S : Finset α) (valS : β)
    (best : α) (bestVal : β) : List α → m (α × β)
  | [] => return (best, bestVal)
  | c :: cs => do
    let v ← evalSet (insert c S)
    if (bestVal - valS) / w best < (v - valS) / w c then
      scanDensityM evalSet w S valS c v cs
    else
      scanDensityM evalSet w S valS best bestVal cs

/-- Monadic density greedy loop. -/
private def densityGreedyLoopM {α β : Type} {m : Type → Type*} [Monad m] [DecidableEq α]
    [Field β] [LinearOrder β]
    (evalSet : Finset α → m β) (w : α → β) (B : β) :
    ℕ → Finset α → β → β → List α → m (Finset α × β)
  | 0, S, valS, _, _ => return (S, valS)
  | fuel + 1, S, valS, wS, rem =>
    match rem with
    | [] => return (S, valS)
    | c₀ :: cs => do
      let v₀ ← evalSet (insert c₀ S)
      let p ← scanDensityM evalSet w S valS c₀ v₀ cs
      let rem' := rem.filter (· ≠ p.1)
      if wS + w p.1 ≤ B then
        densityGreedyLoopM evalSet w B fuel (insert p.1 S) p.2 (wS + w p.1) rem'
      else
        densityGreedyLoopM evalSet w B fuel S valS wS rem'

/-- Monadic left-to-right scan issuing one `evalSet` call per set in `Ss`. -/
private def scanBestSetM {α β : Type} {m : Type → Type*} [Monad m] [LinearOrder β]
    (evalSet : Finset α → m β) (best : Finset α) (bestVal : β) :
    List (Finset α) → m (Finset α × β)
  | [] => return (best, bestVal)
  | S :: Ss => do
    let v ← evalSet S
    if bestVal < v then scanBestSetM evalSet S v Ss else scanBestSetM evalSet best bestVal Ss

/-- Monadic marginal-gain filter keeping `x ∈ cs` with `3 * (f (insert x S₀) - v₀) ≤ v₀`. -/
private def filterByGainM {α β : Type} {m : Type → Type*} [Monad m] [DecidableEq α]
    [Field β] [LinearOrder β]
    (evalSet : Finset α → m β) (S₀ : Finset α) (v₀ : β) : List α → m (List α)
  | [] => return []
  | x :: xs => do
    let vx ← evalSet (insert x S₀)
    let rest ← filterByGainM evalSet S₀ v₀ xs
    if 3 * (vx - v₀) ≤ v₀ then return x :: rest else return rest

/-- Monadic scan over feasible size-`3` seeds for Sviridenko's algorithm. -/
private def scanTripleSeedsM {α β : Type} {m : Type → Type*} [Monad m] [DecidableEq α]
    [Field β] [LinearOrder β]
    (evalSet : Finset α → m β) (w : α → β) (B : β) (u : List α)
    (best : Finset α) (bestVal : β) : List (Finset α) → m (Finset α × β)
  | [] => return (best, bestVal)
  | S₀ :: Ss => do
    let v₀ ← evalSet S₀
    let w₀ := modularSum w S₀
    let cand := (u.filter (· ∉ S₀)).filter (fun x => w₀ + w x ≤ B)
    let filt ← filterByGainM evalSet S₀ v₀ cand
    let p ← densityGreedyLoopM evalSet w B filt.length S₀ v₀ w₀ filt
    if bestVal < p.2 then
      scanTripleSeedsM evalSet w B u p.1 p.2 Ss
    else
      scanTripleSeedsM evalSet w B u best bestVal Ss

end BuildingBlocks

/-! ## Khuller–Moss–Naor and Sviridenko algorithms -/

section Algorithms

/-- Pure Khuller–Moss–Naor cost-benefit density greedy + best feasible singleton algorithm
([KhullerMossNaor1999]) for monotone submodular maximization under knapsack budget `B`. -/
def knapsackGreedy {α β : Type*} [DecidableEq α] [Field β] [LinearOrder β]
    (f : Finset α → β) (w : α → β) (B : β) (xs : List α) : Finset α :=
  let feas := xs.eraseDups.filter (fun x => w x ≤ B)
  match feas with
  | [] => ∅
  | c₀ :: cs =>
    let v0 := f ∅
    let sing := scanBestSet f {c₀} (f {c₀}) (cs.map ({·}))
    let grd := densityGreedyLoop f w B feas.length ∅ v0 0 feas
    if sing.2 < grd.2 then grd.1 else sing.1

@[simp] theorem knapsackGreedy_nil {α β : Type*} [DecidableEq α] [Field β] [LinearOrder β]
    (f : Finset α → β) (w : α → β) (B : β) : knapsackGreedy f w B [] = ∅ := by
  unfold knapsackGreedy
  rfl

/-- Monadic Khuller–Moss–Naor algorithm with separate value-oracle (`evalSet`) and item-weight
(`getWeight`) callbacks. -/
def knapsackGreedyM {α β : Type} {m : Type → Type*} [Monad m] [DecidableEq α]
    [Field β] [LinearOrder β]
    (evalSet : Finset α → m β) (getWeight : α → m β) (B : β) (xs : List α) : m (Finset α) := do
  let u := xs.eraseDups
  let w ← readWeightsM getWeight u
  let feas := u.filter (fun x => w x ≤ B)
  match feas with
  | [] => return ∅
  | c₀ :: cs => do
    let v0 ← evalSet ∅
    let vSing0 ← evalSet {c₀}
    let sing ← scanBestSetM evalSet {c₀} vSing0 (cs.map ({·}))
    let grd ← densityGreedyLoopM evalSet w B feas.length ∅ v0 0 feas
    return if sing.2 < grd.2 then grd.1 else sing.1

/-- Pure Sviridenko partial-enumeration (size `≤ 3` seeds) + filtered density greedy algorithm
(after [Sviridenko2004], §2, p. 42) for monotone submodular maximization under knapsack budget `B`.
For each feasible size-`3` seed `S₀`, remaining candidates are filtered upfront by
`modularSum w S₀ + w e ≤ B` and `3 * marginalGain f S₀ e ≤ f S₀`. -/
def sviridenkoGreedy {α β : Type*} [DecidableEq α] [Field β] [LinearOrder β]
    (f : Finset α → β) (w : α → β) (B : β) (xs : List α) : Finset α :=
  let u := xs.eraseDups
  let small := ((u.sublistsLen 1).map List.toFinset ++ (u.sublistsLen 2).map List.toFinset).filter
    (fun S => modularSum w S ≤ B)
  let triples := ((u.sublistsLen 3).map List.toFinset).filter (fun S => modularSum w S ≤ B)
  if small.isEmpty && triples.isEmpty then
    ∅
  else
    let v0 := f ∅
    let best1 := scanBestSet f ∅ v0 small
    (scanTripleSeeds f w B u best1.1 best1.2 triples).1

@[simp] theorem sviridenkoGreedy_nil {α β : Type*} [DecidableEq α] [Field β] [LinearOrder β]
    (f : Finset α → β) (w : α → β) (B : β) : sviridenkoGreedy f w B [] = ∅ := by
  unfold sviridenkoGreedy
  rfl

/-- Monadic Sviridenko partial-enumeration + filtered density greedy algorithm with separate
value-oracle (`evalSet`) and item-weight (`getWeight`) callbacks. -/
def sviridenkoGreedyM {α β : Type} {m : Type → Type*} [Monad m] [DecidableEq α]
    [Field β] [LinearOrder β]
    (evalSet : Finset α → m β) (getWeight : α → m β) (B : β) (xs : List α) : m (Finset α) := do
  let u := xs.eraseDups
  let w ← readWeightsM getWeight u
  let small := ((u.sublistsLen 1).map List.toFinset ++ (u.sublistsLen 2).map List.toFinset).filter
    (fun S => modularSum w S ≤ B)
  let triples := ((u.sublistsLen 3).map List.toFinset).filter (fun S => modularSum w S ≤ B)
  if small.isEmpty && triples.isEmpty then
    return ∅
  else
    let v0 ← evalSet ∅
    let best1 ← scanBestSetM evalSet ∅ v0 small
    let res ← scanTripleSeedsM evalSet w B u best1.1 best1.2 triples
    return res.1

end Algorithms

/-! ## Combinatorial properties of `List.sublistsLen` mapped to `Finset` -/

section SublistsLenFinset

variable {α : Type*} [DecidableEq α]

private theorem subset_of_mem_sublistsLen_toFinset {k : ℕ} {u : List α} {S : Finset α}
    (hS : S ∈ (u.sublistsLen k).map List.toFinset) : S ⊆ u.toFinset := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hS
  exact fun _ hx => List.mem_toFinset.mpr
    ((List.mem_sublistsLen.mp hl).1.subset (List.mem_toFinset.mp hx))

private theorem card_of_mem_sublistsLen_toFinset {k : ℕ} {u : List α} (hu : u.Nodup) {S : Finset α}
    (hS : S ∈ (u.sublistsLen k).map List.toFinset) : S.card = k := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hS
  obtain ⟨hsub, hlen⟩ := List.mem_sublistsLen.mp hl
  rw [List.toFinset_card_of_nodup (hu.sublist hsub), hlen]

private theorem mem_sublistsLen_toFinset_of_subset {k : ℕ} {u : List α} (hu : u.Nodup)
    {S : Finset α} (hsub : S ⊆ u.toFinset) (hcard : S.card = k) :
    S ∈ (u.sublistsLen k).map List.toFinset := by
  have hlS : (u.filter (· ∈ S)).toFinset = S := Finset.ext fun x => by
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun hx => ⟨List.mem_toFinset.mp (hsub hx), hx⟩⟩
  refine List.mem_map.mpr
    ⟨u.filter (· ∈ S), List.mem_sublistsLen.mpr ⟨List.filter_sublist, ?_⟩, hlS⟩
  rw [← List.toFinset_card_of_nodup (hu.filter _), hlS, hcard]

end SublistsLenFinset

/-! ## Weight congruence and monadic bridges -/

section Bridges

private theorem readWeights_eq_of_mem {α β : Type*} [DecidableEq α] [Zero β]
    (w : α → β) {u : List α} {x : α} (hx : x ∈ u) : readWeights w u x = w x := by
  induction u with
  | nil => cases hx
  | cons a as ih =>
    simp only [readWeights]
    rcases List.mem_cons.mp hx with rfl | hmem
    · simp
    · split_ifs with hxa
      · subst hxa; rfl
      · exact ih hmem

private theorem modularSum_congr_weight {α β : Type*} [AddCommMonoid β]
    {w₁ w₂ : α → β} {S : Finset α} (h : ∀ x ∈ S, w₁ x = w₂ x) :
    modularSum w₁ S = modularSum w₂ S :=
  Finset.sum_congr rfl fun x hx => h x hx

private theorem scanDensity_congr_weight {α β : Type*} [DecidableEq α] [Field β] [LinearOrder β]
    (f : Finset α → β) {w₁ w₂ : α → β} (S : Finset α) (valS : β)
    (best : α) (bestVal : β) (cs : List α)
    (hbest : w₁ best = w₂ best) (hcs : ∀ x ∈ cs, w₁ x = w₂ x) :
    scanDensity f w₁ S valS best bestVal cs = scanDensity f w₂ S valS best bestVal cs := by
  induction cs generalizing best bestVal with
  | nil => rfl
  | cons c cs ih =>
    have hc : w₁ c = w₂ c := hcs c List.mem_cons_self
    have hcs' : ∀ x ∈ cs, w₁ x = w₂ x := fun x hx => hcs x (List.mem_cons_of_mem c hx)
    simp only [scanDensity, hbest, hc]
    split_ifs
    · exact ih c (f (insert c S)) hc hcs'
    · exact ih best bestVal hbest hcs'

private theorem scanDensity_fst_mem {α β : Type*} [DecidableEq α] [Field β] [LinearOrder β]
    (f : Finset α → β) (w : α → β) (S : Finset α) (valS : β)
    (best : α) (bestVal : β) (cs : List α) :
    (scanDensity f w S valS best bestVal cs).1 ∈ best :: cs := by
  induction cs generalizing best bestVal with
  | nil => simp [scanDensity]
  | cons c cs ih =>
    simp only [scanDensity]
    split_ifs
    · exact List.mem_cons_of_mem best (ih c (f (insert c S)))
    · rcases List.mem_cons.mp (ih best bestVal) with h | h
      · exact List.mem_cons.mpr (Or.inl h)
      · exact List.mem_cons_of_mem best (List.mem_cons_of_mem c h)

private theorem densityGreedyLoop_congr_weight {α β : Type*} [DecidableEq α]
    [Field β] [LinearOrder β]
    (f : Finset α → β) {w₁ w₂ : α → β} (B : β) (fuel : ℕ)
    (S : Finset α) (valS wS : β) (rem : List α)
    (hrem : ∀ x ∈ rem, w₁ x = w₂ x) :
    densityGreedyLoop f w₁ B fuel S valS wS rem =
      densityGreedyLoop f w₂ B fuel S valS wS rem := by
  induction fuel generalizing S valS wS rem with
  | zero => rfl
  | succ fuel ih =>
    cases rem with
    | nil => rfl
    | cons c₀ cs =>
      have hc₀ : w₁ c₀ = w₂ c₀ := hrem c₀ List.mem_cons_self
      have hcs : ∀ x ∈ cs, w₁ x = w₂ x := fun x hx => hrem x (List.mem_cons_of_mem c₀ hx)
      have hscan := scanDensity_congr_weight f S valS c₀ (f (insert c₀ S)) cs hc₀ hcs
      have hp_mem := scanDensity_fst_mem f w₁ S valS c₀ (f (insert c₀ S)) cs
      have hpw : w₁ (scanDensity f w₁ S valS c₀ (f (insert c₀ S)) cs).1 =
          w₂ (scanDensity f w₁ S valS c₀ (f (insert c₀ S)) cs).1 := hrem _ hp_mem
      have hfilt : ∀ x ∈ (c₀ :: cs).filter (· ≠ (scanDensity f w₁ S valS c₀
          (f (insert c₀ S)) cs).1), w₁ x = w₂ x := fun x hx => hrem x (List.mem_filter.mp hx).1
      rw [densityGreedyLoop, densityGreedyLoop]
      dsimp only
      rw [← hscan, hpw]
      split_ifs <;> exact ih _ _ _ _ hfilt

private theorem scanTripleSeeds_congr_weight {α β : Type*} [DecidableEq α]
    [Field β] [LinearOrder β]
    (f : Finset α → β) {w₁ w₂ : α → β} (B : β) (u : List α)
    (best : Finset α) (bestVal : β) (Ss : List (Finset α))
    (hu : ∀ x ∈ u, w₁ x = w₂ x) (hSs : ∀ S ∈ Ss, S ⊆ u.toFinset) :
    scanTripleSeeds f w₁ B u best bestVal Ss = scanTripleSeeds f w₂ B u best bestVal Ss := by
  induction Ss generalizing best bestVal with
  | nil => rfl
  | cons S₀ Ss ih =>
    have hS₀_sub : S₀ ⊆ u.toFinset := hSs S₀ List.mem_cons_self
    have hSs' : ∀ S ∈ Ss, S ⊆ u.toFinset := fun S hS => hSs S (List.mem_cons_of_mem S₀ hS)
    have hw₀ : modularSum w₁ S₀ = modularSum w₂ S₀ :=
      modularSum_congr_weight fun x hx => hu x (List.mem_toFinset.mp (hS₀_sub hx))
    have hcand : (u.filter (· ∉ S₀)).filter (fun x => modularSum w₁ S₀ + w₁ x ≤ B) =
        (u.filter (· ∉ S₀)).filter (fun x => modularSum w₂ S₀ + w₂ x ≤ B) :=
      List.filter_congr fun x hx => by rw [hw₀, hu x (List.mem_filter.mp hx).1]
    have hloop : ∀ filt : List α, (∀ x ∈ filt, x ∈ u) →
        densityGreedyLoop f w₁ B filt.length S₀ (f S₀) (modularSum w₁ S₀) filt =
          densityGreedyLoop f w₂ B filt.length S₀ (f S₀) (modularSum w₂ S₀) filt :=
      fun filt hfilt => by
        rw [hw₀]
        exact densityGreedyLoop_congr_weight f B filt.length S₀ (f S₀) (modularSum w₂ S₀) filt
          fun x hx => hu x (hfilt x hx)
    rw [scanTripleSeeds, scanTripleSeeds]
    dsimp only
    rw [hcand, hloop _ (fun x hx =>
      (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp hx).1).1).1)]
    split_ifs <;> exact ih _ _ hSs'

section MonadicBridges

private theorem readWeightsM_pure {α β : Type} {m : Type → Type*} [Monad m] [LawfulMonad m]
    [DecidableEq α] [Zero β] (w : α → β) (u : List α) :
    readWeightsM (fun x => (pure (w x) : m β)) u = pure (readWeights w u) := by
  induction u with
  | nil => rfl
  | cons x xs ih => simp [readWeightsM, readWeights, ih]

private theorem scanBestSetM_pure {α β : Type} {m : Type → Type*} [Monad m] [LawfulMonad m]
    [LinearOrder β] (f : Finset α → β) (best : Finset α) (bestVal : β) (Ss : List (Finset α)) :
    scanBestSetM (fun T => (pure (f T) : m β)) best bestVal Ss =
      pure (scanBestSet f best bestVal Ss) := by
  induction Ss generalizing best bestVal with
  | nil => rfl
  | cons S Ss ih =>
    simp only [scanBestSetM, scanBestSet, pure_bind]
    split_ifs <;> exact ih _ _

private theorem map_readWeightsM {α β : Type} {m n : Type → Type*} [Monad m] [Monad n]
    [DecidableEq α] [Zero β] {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (getWeight : α → m β) (u : List α) :
    φ (readWeightsM getWeight u) = readWeightsM (fun x => φ (getWeight x)) u := by
  induction u with
  | nil => exact hφ.map_pure _
  | cons x xs ih => simp only [readWeightsM, hφ.map_bind, hφ.map_pure, ih]

private theorem map_scanBestSetM {α β : Type} {m n : Type → Type*} [Monad m] [Monad n]
    [LinearOrder β] {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (evalSet : Finset α → m β) (best : Finset α) (bestVal : β) (Ss : List (Finset α)) :
    φ (scanBestSetM evalSet best bestVal Ss) =
      scanBestSetM (fun T => φ (evalSet T)) best bestVal Ss := by
  induction Ss generalizing best bestVal with
  | nil => exact hφ.map_pure _
  | cons S Ss ih =>
    simp only [scanBestSetM, hφ.map_bind]
    congr 1 with v : 1
    split_ifs <;> exact ih _ _

variable {α β : Type} [DecidableEq α] [Field β] [LinearOrder β]
  {m n : Type → Type*} [Monad m] [Monad n]

private theorem scanDensityM_pure [LawfulMonad m] (f : Finset α → β) (w : α → β)
    (S : Finset α) (valS : β) (best : α) (bestVal : β) (cs : List α) :
    scanDensityM (fun T => (pure (f T) : m β)) w S valS best bestVal cs =
      pure (scanDensity f w S valS best bestVal cs) := by
  induction cs generalizing best bestVal with
  | nil => rfl
  | cons c cs ih =>
    simp only [scanDensityM, scanDensity, pure_bind]
    split_ifs <;> exact ih _ _

private theorem densityGreedyLoopM_pure [LawfulMonad m] (f : Finset α → β) (w : α → β)
    (B : β) (fuel : ℕ) (S : Finset α) (valS wS : β) (rem : List α) :
    densityGreedyLoopM (fun T => (pure (f T) : m β)) w B fuel S valS wS rem =
      pure (densityGreedyLoop f w B fuel S valS wS rem) := by
  induction fuel generalizing S valS wS rem with
  | zero => rfl
  | succ fuel ih =>
    cases rem with
    | nil => rfl
    | cons c₀ cs =>
      simp only [densityGreedyLoopM, densityGreedyLoop, pure_bind, scanDensityM_pure]
      split_ifs <;> exact ih _ _ _ _

private theorem filterByGainM_pure [LawfulMonad m] (f : Finset α → β)
    (S₀ : Finset α) (v₀ : β) (cs : List α) :
    filterByGainM (fun T => (pure (f T) : m β)) S₀ v₀ cs =
      pure (cs.filter (fun x => 3 * (f (insert x S₀) - v₀) ≤ v₀)) := by
  induction cs with
  | nil => rfl
  | cons x xs ih =>
    simp only [filterByGainM, List.filter_cons, pure_bind, ih]
    by_cases h : 3 * (f (insert x S₀) - v₀) ≤ v₀ <;> simp [h]

private theorem scanTripleSeedsM_pure [LawfulMonad m] (f : Finset α → β) (w : α → β)
    (B : β) (u : List α) (best : Finset α) (bestVal : β) (Ss : List (Finset α)) :
    scanTripleSeedsM (fun T => (pure (f T) : m β)) w B u best bestVal Ss =
      pure (scanTripleSeeds f w B u best bestVal Ss) := by
  induction Ss generalizing best bestVal with
  | nil => rfl
  | cons S₀ Ss ih =>
    simp only [scanTripleSeedsM, scanTripleSeeds, pure_bind, filterByGainM_pure,
      densityGreedyLoopM_pure]
    split_ifs <;> exact ih _ _

@[simp] theorem knapsackGreedyM_pure [LawfulMonad m]
    (f : Finset α → β) (w : α → β) (B : β) (xs : List α) :
    knapsackGreedyM (fun T => (pure (f T) : m β)) (fun x => pure (w x)) B xs =
      pure (knapsackGreedy f w B xs) := by
  unfold knapsackGreedyM knapsackGreedy
  simp only [readWeightsM_pure, pure_bind]
  have hfilt : xs.eraseDups.filter (fun x => readWeights w xs.eraseDups x ≤ B) =
      xs.eraseDups.filter (fun x => w x ≤ B) :=
    List.filter_congr fun x hx => by rw [readWeights_eq_of_mem w hx]
  rw [hfilt]
  cases h : xs.eraseDups.filter (fun x => w x ≤ B) with
  | nil => rfl
  | cons c₀ cs =>
    simp only [pure_bind, scanBestSetM_pure, densityGreedyLoopM_pure]
    have hloop := densityGreedyLoop_congr_weight f B (c₀ :: cs).length ∅ (f ∅) 0 (c₀ :: cs)
      (w₁ := readWeights w xs.eraseDups) (w₂ := w) fun x hx =>
        readWeights_eq_of_mem w (List.mem_filter.mp (h ▸ hx)).1
    rw [hloop]

@[simp] theorem idRun_knapsackGreedyM
    (evalSet : Finset α → Id β) (getWeight : α → Id β) (B : β) (xs : List α) :
    Id.run (knapsackGreedyM evalSet getWeight B xs) =
      knapsackGreedy (fun T => Id.run (evalSet T)) (fun x => Id.run (getWeight x)) B xs :=
  knapsackGreedyM_pure (m := Id) (fun T => Id.run (evalSet T)) (fun x => Id.run (getWeight x)) B xs

@[simp] theorem sviridenkoGreedyM_pure [LawfulMonad m]
    (f : Finset α → β) (w : α → β) (B : β) (xs : List α) :
    sviridenkoGreedyM (fun T => (pure (f T) : m β)) (fun x => pure (w x)) B xs =
      pure (sviridenkoGreedy f w B xs) := by
  unfold sviridenkoGreedyM sviridenkoGreedy
  simp only [readWeightsM_pure, pure_bind]
  set u := xs.eraseDups
  have hsmall : ((u.sublistsLen 1).map List.toFinset ++ (u.sublistsLen 2).map List.toFinset).filter
      (fun S => modularSum (readWeights w u) S ≤ B) =
      ((u.sublistsLen 1).map List.toFinset ++ (u.sublistsLen 2).map List.toFinset).filter
        (fun S => modularSum w S ≤ B) := by
    refine List.filter_congr fun S hS => ?_
    have hsub : S ⊆ u.toFinset := (List.mem_append.mp hS).elim subset_of_mem_sublistsLen_toFinset
      subset_of_mem_sublistsLen_toFinset
    rw [modularSum_congr_weight fun x hx =>
      readWeights_eq_of_mem w (List.mem_toFinset.mp (hsub hx))]
  have htriples : ((u.sublistsLen 3).map List.toFinset).filter
      (fun S => modularSum (readWeights w u) S ≤ B) =
      ((u.sublistsLen 3).map List.toFinset).filter (fun S => modularSum w S ≤ B) := by
    refine List.filter_congr fun S hS => ?_
    have hsub : S ⊆ u.toFinset := subset_of_mem_sublistsLen_toFinset hS
    rw [modularSum_congr_weight fun x hx =>
      readWeights_eq_of_mem w (List.mem_toFinset.mp (hsub hx))]
  rw [hsmall, htriples]
  split_ifs
  · rfl
  · simp only [pure_bind, scanBestSetM_pure, scanTripleSeedsM_pure]
    set best1 := scanBestSet f ∅ (f ∅)
      (((u.sublistsLen 1).map List.toFinset ++ (u.sublistsLen 2).map List.toFinset).filter
        (fun S => modularSum w S ≤ B))
    have hscan := scanTripleSeeds_congr_weight f B u best1.1 best1.2
      (((u.sublistsLen 3).map List.toFinset).filter (fun S => modularSum w S ≤ B))
      (fun x hx => readWeights_eq_of_mem w hx)
      (fun S hS => subset_of_mem_sublistsLen_toFinset (List.mem_filter.mp hS).1)
    rw [hscan]

@[simp] theorem idRun_sviridenkoGreedyM
    (evalSet : Finset α → Id β) (getWeight : α → Id β) (B : β) (xs : List α) :
    Id.run (sviridenkoGreedyM evalSet getWeight B xs) =
      sviridenkoGreedy (fun T => Id.run (evalSet T)) (fun x => Id.run (getWeight x)) B xs :=
  sviridenkoGreedyM_pure (m := Id) (fun T => Id.run (evalSet T))
    (fun x => Id.run (getWeight x)) B xs

private theorem map_scanDensityM {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (evalSet : Finset α → m β) (w : α → β) (S : Finset α) (valS : β)
    (best : α) (bestVal : β) (cs : List α) :
    φ (scanDensityM evalSet w S valS best bestVal cs) =
      scanDensityM (fun T => φ (evalSet T)) w S valS best bestVal cs := by
  induction cs generalizing best bestVal with
  | nil => exact hφ.map_pure _
  | cons c cs ih =>
    simp only [scanDensityM, hφ.map_bind]
    congr 1 with v : 1
    split_ifs <;> exact ih _ _

private theorem map_densityGreedyLoopM {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (evalSet : Finset α → m β) (w : α → β) (B : β) (fuel : ℕ)
    (S : Finset α) (valS wS : β) (rem : List α) :
    φ (densityGreedyLoopM evalSet w B fuel S valS wS rem) =
      densityGreedyLoopM (fun T => φ (evalSet T)) w B fuel S valS wS rem := by
  induction fuel generalizing S valS wS rem with
  | zero => exact hφ.map_pure _
  | succ fuel ih =>
    cases rem with
    | nil => exact hφ.map_pure _
    | cons c₀ cs =>
      simp only [densityGreedyLoopM, hφ.map_bind]
      congr 1 with v₀ : 1
      rw [map_scanDensityM hφ]
      congr 1 with p : 1
      split_ifs <;> exact ih _ _ _ _

private theorem map_filterByGainM {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (evalSet : Finset α → m β) (S₀ : Finset α) (v₀ : β) (cs : List α) :
    φ (filterByGainM evalSet S₀ v₀ cs) = filterByGainM (fun T => φ (evalSet T)) S₀ v₀ cs := by
  induction cs with
  | nil => exact hφ.map_pure _
  | cons x xs ih =>
    simp only [filterByGainM, hφ.map_bind, ih]
    congr 1 with vx : 1
    congr 1 with rest : 1
    split_ifs <;> exact hφ.map_pure _

private theorem map_scanTripleSeedsM {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (evalSet : Finset α → m β) (w : α → β) (B : β) (u : List α)
    (best : Finset α) (bestVal : β) (Ss : List (Finset α)) :
    φ (scanTripleSeedsM evalSet w B u best bestVal Ss) =
      scanTripleSeedsM (fun T => φ (evalSet T)) w B u best bestVal Ss := by
  induction Ss generalizing best bestVal with
  | nil => exact hφ.map_pure _
  | cons S₀ Ss ih =>
    simp only [scanTripleSeedsM, hφ.map_bind]
    congr 1 with v₀ : 1
    rw [map_filterByGainM hφ]
    congr 1 with filt : 1
    rw [map_densityGreedyLoopM hφ]
    congr 1 with p : 1
    split_ifs <;> exact ih _ _

@[grind .]
theorem _root_.Cslib.IsMonadHom.map_knapsackGreedyM
    {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (evalSet : Finset α → m β) (getWeight : α → m β) (B : β) (xs : List α) :
    φ (knapsackGreedyM evalSet getWeight B xs) =
      knapsackGreedyM (fun T => φ (evalSet T)) (fun x => φ (getWeight x)) B xs := by
  unfold knapsackGreedyM
  simp only [hφ.map_bind, map_readWeightsM hφ]
  congr 1 with w : 1
  cases xs.eraseDups.filter (fun x => w x ≤ B) with
  | nil => exact hφ.map_pure _
  | cons c₀ cs =>
    simp only [hφ.map_bind]
    congr 1 with v0 : 1
    congr 1 with vSing0 : 1
    rw [map_scanBestSetM hφ]
    congr 1 with sing : 1
    rw [map_densityGreedyLoopM hφ]
    congr 1 with grd : 1
    exact hφ.map_pure _

@[grind .]
theorem _root_.Cslib.IsMonadHom.map_sviridenkoGreedyM
    {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (evalSet : Finset α → m β) (getWeight : α → m β) (B : β) (xs : List α) :
    φ (sviridenkoGreedyM evalSet getWeight B xs) =
      sviridenkoGreedyM (fun T => φ (evalSet T)) (fun x => φ (getWeight x)) B xs := by
  unfold sviridenkoGreedyM
  simp only [hφ.map_bind, map_readWeightsM hφ]
  congr 1 with w : 1
  split_ifs
  · exact hφ.map_pure _
  · simp only [hφ.map_bind]
    congr 1 with v0 : 1
    rw [map_scanBestSetM hφ]
    congr 1 with best1 : 1
    rw [map_scanTripleSeedsM hφ]
    congr 1 with res : 1
    exact hφ.map_pure _

end MonadicBridges

end Bridges

/-! ## Scan invariants and knapsack feasibility -/

section Feasibility

private theorem scanBestSet_spec {α β : Type*} [LinearOrder β] (f : Finset α → β)
    {best : Finset α} {bestVal : β} (hval : bestVal = f best) (Ss : List (Finset α)) :
    (scanBestSet f best bestVal Ss).1 ∈ best :: Ss ∧
    (scanBestSet f best bestVal Ss).2 = f (scanBestSet f best bestVal Ss).1 ∧
    ∀ T ∈ best :: Ss, f T ≤ (scanBestSet f best bestVal Ss).2 := by
  induction Ss generalizing best bestVal with
  | nil =>
    refine ⟨List.mem_singleton_self best, hval, fun T hT => ?_⟩
    rw [List.mem_singleton.mp hT]
    simp [scanBestSet, hval]
  | cons S Ss ih =>
    simp only [scanBestSet]
    split_ifs with hlt
    · obtain ⟨hmem, hfeq, hmax⟩ := ih (best := S) (bestVal := f S) rfl
      refine ⟨List.mem_cons_of_mem best hmem, hfeq, fun T hT => ?_⟩
      rcases List.mem_cons.mp hT with rfl | hT'
      · exact (hval ▸ hlt.le).trans (hmax S List.mem_cons_self)
      · exact hmax T hT'
    · obtain ⟨hmem, hfeq, hmax⟩ := ih hval
      refine ⟨?_, hfeq, fun T hT => ?_⟩
      · rcases List.mem_cons.mp hmem with heq | hm
        · rw [heq]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem best (List.mem_cons_of_mem S hm)
      · rcases List.mem_cons.mp hT with rfl | hT'
        · exact hmax T List.mem_cons_self
        · rcases List.mem_cons.mp hT' with rfl | hT''
          · exact (not_lt.mp hlt).trans (hval.symm ▸ hmax best List.mem_cons_self)
          · exact hmax T (List.mem_cons_of_mem best hT'')

variable {α β : Type*} [DecidableEq α] [Field β] [LinearOrder β]

private theorem scanDensity_snd_eq (f : Finset α → β) (w : α → β) (S : Finset α) (valS : β)
    {best : α} {bestVal : β} (hval : bestVal = f (insert best S)) (cs : List α) :
    (scanDensity f w S valS best bestVal cs).2 =
      f (insert (scanDensity f w S valS best bestVal cs).1 S) := by
  induction cs generalizing best bestVal with
  | nil => exact hval
  | cons c cs ih =>
    simp only [scanDensity]
    split_ifs
    · exact ih rfl
    · exact ih hval

private theorem scanDensity_le_max (f : Finset α → β) (w : α → β) (S : Finset α) (valS : β)
    (best : α) (bestVal : β) (cs : List α) :
    (bestVal - valS) / w best ≤
      ((scanDensity f w S valS best bestVal cs).2 - valS) /
        w (scanDensity f w S valS best bestVal cs).1 := by
  induction cs generalizing best bestVal with
  | nil => exact le_rfl
  | cons c cs ih =>
    simp only [scanDensity]
    split_ifs with hlt
    · exact hlt.le.trans (ih c (f (insert c S)))
    · exact ih best bestVal

private theorem forall_le_scanDensity (f : Finset α → β) (w : α → β) (S : Finset α) (valS : β)
    {best : α} {bestVal : β} (hval : bestVal = f (insert best S)) (cs : List α) :
    ∀ x ∈ best :: cs,
      (f (insert x S) - valS) / w x ≤
        ((scanDensity f w S valS best bestVal cs).2 - valS) /
          w (scanDensity f w S valS best bestVal cs).1 := by
  induction cs generalizing best bestVal with
  | nil =>
    intro x hx
    rw [List.mem_singleton.mp hx]
    simp [scanDensity, hval]
  | cons c cs ih =>
    intro x hx
    simp only [scanDensity]
    rcases List.mem_cons.mp hx with rfl | hx'
    · split_ifs with hlt
      · exact hval ▸ hlt.le.trans (scanDensity_le_max f w S valS c (f (insert c S)) cs)
      · exact hval ▸ scanDensity_le_max f w S valS x (f (insert x S)) cs
    · rcases List.mem_cons.mp hx' with rfl | hx''
      · split_ifs with hlt
        · exact scanDensity_le_max f w S valS x (f (insert x S)) cs
        · exact (not_lt.mp hlt).trans (scanDensity_le_max f w S valS best bestVal cs)
      · split_ifs
        · exact ih rfl x (List.mem_cons_of_mem c hx'')
        · exact ih hval x (List.mem_cons_of_mem best hx'')

private theorem densityGreedyLoop_subset_and_val (f : Finset α → β) (w : α → β) (B : β) (fuel : ℕ)
    {S : Finset α} {valS wS : β} {rem : List α} (hval : valS = f S) :
    S ⊆ (densityGreedyLoop f w B fuel S valS wS rem).1 ∧
    (densityGreedyLoop f w B fuel S valS wS rem).1 ⊆ S ∪ rem.toFinset ∧
    (densityGreedyLoop f w B fuel S valS wS rem).2 =
      f (densityGreedyLoop f w B fuel S valS wS rem).1 := by
  induction fuel generalizing S valS wS rem with
  | zero => exact ⟨Finset.Subset.refl S, Finset.subset_union_left, hval⟩
  | succ fuel ih =>
    cases rem with
    | nil => exact ⟨Finset.Subset.refl S, Finset.subset_union_left, hval⟩
    | cons c₀ cs =>
      simp only [densityGreedyLoop]
      set p := scanDensity f w S valS c₀ (f (insert c₀ S)) cs
      have hp_mem : p.1 ∈ c₀ :: cs := scanDensity_fst_mem f w S valS c₀ (f (insert c₀ S)) cs
      have hp_val : p.2 = f (insert p.1 S) := scanDensity_snd_eq f w S valS rfl cs
      have hrem'_sub : ((c₀ :: cs).filter (· ≠ p.1)).toFinset ⊆ (c₀ :: cs).toFinset := fun x hx =>
        List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hx)).1
      split_ifs
      · obtain ⟨hsub1, hsub2, hfeq⟩ := ih hp_val
        refine ⟨(Finset.subset_insert p.1 S).trans hsub1, hsub2.trans ?_, hfeq⟩
        intro x hx
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · rcases Finset.mem_insert.mp hx1 with rfl | hxS
          · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hp_mem)
          · exact Finset.mem_union_left _ hxS
        · exact Finset.mem_union_right _ (hrem'_sub hx2)
      · obtain ⟨hsub1, hsub2, hfeq⟩ := ih hval
        exact ⟨hsub1, hsub2.trans (Finset.union_subset_union_right hrem'_sub), hfeq⟩

private theorem modularSum_densityGreedyLoop_le (f : Finset α → β) (w : α → β) (B : β) (fuel : ℕ)
    {S : Finset α} {valS wS : β} {rem : List α}
    (hwS : wS = modularSum w S) (hfeas : wS ≤ B) (hdisj : ∀ x ∈ rem, x ∉ S) :
    modularSum w (densityGreedyLoop f w B fuel S valS wS rem).1 ≤ B := by
  induction fuel generalizing S valS wS rem with
  | zero => exact hwS ▸ hfeas
  | succ fuel ih =>
    cases rem with
    | nil => exact hwS ▸ hfeas
    | cons c₀ cs =>
      simp only [densityGreedyLoop]
      set p := scanDensity f w S valS c₀ (f (insert c₀ S)) cs
      have hp_mem : p.1 ∈ c₀ :: cs := scanDensity_fst_mem f w S valS c₀ (f (insert c₀ S)) cs
      have hp_notMem : p.1 ∉ S := hdisj p.1 hp_mem
      split_ifs with hfit
      · have hw_ins : wS + w p.1 = modularSum w (insert p.1 S) := by
          rw [hwS, modularSum, modularSum, Finset.sum_insert hp_notMem, add_comm]
        refine ih hw_ins hfit fun x hx => ?_
        obtain ⟨hxm, hne⟩ := List.mem_filter.mp hx
        have hxne : x ≠ p.1 := by simpa using hne
        exact fun h => (Finset.mem_insert.mp h).elim hxne (hdisj x hxm)
      · exact ih hwS hfeas fun x hx => hdisj x (List.mem_filter.mp hx).1

private theorem scanTripleSeeds_spec (f : Finset α → β) (w : α → β) (B : β) (u : List α)
    {best : Finset α} {bestVal : β} (hbest_sub : best ⊆ u.toFinset)
    (hval : bestVal = f best)
    {Ss : List (Finset α)} (hSs_sub : ∀ S₀ ∈ Ss, S₀ ⊆ u.toFinset)
    (hSs_feas : ∀ S₀ ∈ Ss, modularSum w S₀ ≤ B) :
    (scanTripleSeeds f w B u best bestVal Ss).1 ⊆ u.toFinset ∧
    (modularSum w best ≤ B → modularSum w (scanTripleSeeds f w B u best bestVal Ss).1 ≤ B) ∧
    (scanTripleSeeds f w B u best bestVal Ss).2 = f (scanTripleSeeds f w B u best bestVal Ss).1 ∧
    bestVal ≤ (scanTripleSeeds f w B u best bestVal Ss).2 ∧
    ∀ S₀ ∈ Ss,
      let cand := (u.filter (· ∉ S₀)).filter (fun x => modularSum w S₀ + w x ≤ B)
      let filt := cand.filter (fun x => 3 * (f (insert x S₀) - f S₀) ≤ f S₀)
      f (densityGreedyLoop f w B filt.length S₀ (f S₀) (modularSum w S₀) filt).1 ≤
        (scanTripleSeeds f w B u best bestVal Ss).2 := by
  induction Ss generalizing best bestVal with
  | nil => exact ⟨hbest_sub, id, hval, le_rfl, fun _ h => by cases h⟩
  | cons S₀ Ss ih =>
    have hS₀_sub : S₀ ⊆ u.toFinset := hSs_sub S₀ List.mem_cons_self
    have hS₀_feas : modularSum w S₀ ≤ B := hSs_feas S₀ List.mem_cons_self
    have hSs_sub' : ∀ S ∈ Ss, S ⊆ u.toFinset := fun S hS => hSs_sub S (List.mem_cons_of_mem S₀ hS)
    have hSs_feas' : ∀ S ∈ Ss, modularSum w S ≤ B :=
      fun S hS => hSs_feas S (List.mem_cons_of_mem S₀ hS)
    let cand := (u.filter (· ∉ S₀)).filter (fun x => modularSum w S₀ + w x ≤ B)
    let filt := cand.filter (fun x => 3 * (f (insert x S₀) - f S₀) ≤ f S₀)
    have hfilt_sub : filt.toFinset ⊆ u.toFinset := fun x hx =>
      List.mem_toFinset.mpr
        (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp
          (List.mem_toFinset.mp hx)).1).1).1
    have hfilt_disj : ∀ x ∈ filt, x ∉ S₀ := fun x hx =>
      of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp hx).1).1).2
    obtain ⟨_, hp_sub, hp_val⟩ :=
      densityGreedyLoop_subset_and_val f w B filt.length (S := S₀) (valS := f S₀)
        (wS := modularSum w S₀) (rem := filt) rfl
    have hp_sub_u : (densityGreedyLoop f w B filt.length S₀ (f S₀) (modularSum w S₀) filt).1 ⊆
        u.toFinset := hp_sub.trans (Finset.union_subset hS₀_sub hfilt_sub)
    have hp_feas : modularSum w
        (densityGreedyLoop f w B filt.length S₀ (f S₀) (modularSum w S₀) filt).1 ≤ B :=
      modularSum_densityGreedyLoop_le f w B filt.length rfl hS₀_feas hfilt_disj
    rw [scanTripleSeeds]
    dsimp only
    split_ifs with hlt
    · obtain ⟨h1, h2, h3, h4, h5⟩ := ih hp_sub_u hp_val hSs_sub' hSs_feas'
      refine ⟨h1, fun _ => h2 hp_feas, h3, hlt.le.trans h4, fun S hS => ?_⟩
      rcases List.mem_cons.mp hS with rfl | hS'
      · exact hp_val ▸ h4
      · exact h5 S hS'
    · obtain ⟨h1, h2, h3, h4, h5⟩ := ih hbest_sub hval hSs_sub' hSs_feas'
      refine ⟨h1, h2, h3, h4, fun S hS => ?_⟩
      rcases List.mem_cons.mp hS with rfl | hS'
      · exact (hp_val ▸ not_lt.mp hlt).trans h4
      · exact h5 S hS'

/-- Shared specification of `sviridenkoGreedy` covering feasibility, `≤ 2`-element subsets, and
size-`3` greedy extensions. -/
private theorem sviridenkoGreedy_spec (f : Finset α → β) (w : α → β) (B : β)
    (xs : List α) :
    let u := xs.eraseDups
    let out := sviridenkoGreedy f w B xs
    out ⊆ xs.toFinset ∧
    (0 ≤ B → modularSum w out ≤ B) ∧
    (∀ S : Finset α, S ⊆ xs.toFinset → S.card ≤ 2 → modularSum w S ≤ B → f S ≤ f out) ∧
    (∀ S₀ : Finset α, S₀ ⊆ xs.toFinset → S₀.card = 3 → modularSum w S₀ ≤ B →
      let cand := (u.filter (· ∉ S₀)).filter (fun x => modularSum w S₀ + w x ≤ B)
      let filt := cand.filter (fun x => 3 * (f (insert x S₀) - f S₀) ≤ f S₀)
      f (densityGreedyLoop f w B filt.length S₀ (f S₀) (modularSum w S₀) filt).1 ≤ f out) := by
  dsimp only
  unfold sviridenkoGreedy
  dsimp only
  set u := xs.eraseDups
  have hu_nodup : u.Nodup := List.nodup_eraseDups xs
  set small := ((u.sublistsLen 1).map List.toFinset ++ (u.sublistsLen 2).map List.toFinset).filter
    (fun S => modularSum w S ≤ B)
  set triples := ((u.sublistsLen 3).map List.toFinset).filter (fun S => modularSum w S ≤ B)
  have hu_sub : ∀ S : Finset α, S ⊆ xs.toFinset ↔ S ⊆ u.toFinset := fun S => by
    simp [u, List.toFinset_eraseDups]
  split_ifs with hempty
  · obtain ⟨hsmall_e, htriples_e⟩ := Bool.and_eq_true_iff.mp hempty
    rw [List.isEmpty_iff] at hsmall_e htriples_e
    refine ⟨Finset.empty_subset _, fun hB => by simpa [modularSum] using hB, ?_, ?_⟩
    · intro S hS_sub hS_card hS_feas
      rcases Nat.le_succ_iff.mp hS_card with hle1 | h2
      · rcases Nat.le_succ_iff.mp hle1 with h0 | h1
        · rw [Finset.card_eq_zero.mp (Nat.le_zero.mp h0)]
        · have hmem : S ∈ small := List.mem_filter.mpr
            ⟨List.mem_append_left _
              (mem_sublistsLen_toFinset_of_subset hu_nodup ((hu_sub S).mp hS_sub) h1),
              decide_eq_true hS_feas⟩
          rw [hsmall_e] at hmem; cases hmem
      · have hmem : S ∈ small := List.mem_filter.mpr
          ⟨List.mem_append_right _
            (mem_sublistsLen_toFinset_of_subset hu_nodup ((hu_sub S).mp hS_sub) h2),
            decide_eq_true hS_feas⟩
        rw [hsmall_e] at hmem; cases hmem
    · intro S₀ hS₀_sub hS₀_card hS₀_feas
      have hmem : S₀ ∈ triples := List.mem_filter.mpr
        ⟨mem_sublistsLen_toFinset_of_subset hu_nodup ((hu_sub S₀).mp hS₀_sub) hS₀_card,
          decide_eq_true hS₀_feas⟩
      rw [htriples_e] at hmem; cases hmem
  · obtain ⟨hb1_mem, hb1_val, hb1_max⟩ := scanBestSet_spec f (best := ∅) (bestVal := f ∅) rfl small
    have hb1_sub : (scanBestSet f ∅ (f ∅) small).1 ⊆ u.toFinset := by
      rcases List.mem_cons.mp hb1_mem with heq | hmem
      · rw [heq]; exact Finset.empty_subset _
      · exact (List.mem_append.mp (List.mem_filter.mp hmem).1).elim
          subset_of_mem_sublistsLen_toFinset subset_of_mem_sublistsLen_toFinset
    have hb1_feas : 0 ≤ B → modularSum w (scanBestSet f ∅ (f ∅) small).1 ≤ B := by
      intro hB
      rcases List.mem_cons.mp hb1_mem with heq | hmem
      · rw [heq, modularSum_empty]; exact hB
      · exact of_decide_eq_true (List.mem_filter.mp hmem).2
    obtain ⟨h1, h2, h3, h4, h5⟩ := scanTripleSeeds_spec f w B u hb1_sub hb1_val
      (fun S₀ hS₀ => subset_of_mem_sublistsLen_toFinset (List.mem_filter.mp hS₀).1)
      (fun S₀ hS₀ => of_decide_eq_true (List.mem_filter.mp hS₀).2)
    refine ⟨(hu_sub _).mpr h1, fun hB => h2 (hb1_feas hB), ?_, ?_⟩
    · intro S hS_sub hS_card hS_feas
      rw [← h3]
      refine (hb1_max S ?_).trans h4
      rcases Nat.le_succ_iff.mp hS_card with hle1 | h2'
      · rcases Nat.le_succ_iff.mp hle1 with h0 | h1'
        · rw [Finset.card_eq_zero.mp (Nat.le_zero.mp h0)]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem ∅ (List.mem_filter.mpr
            ⟨List.mem_append_left _
              (mem_sublistsLen_toFinset_of_subset hu_nodup ((hu_sub S).mp hS_sub) h1'),
              decide_eq_true hS_feas⟩)
      · exact List.mem_cons_of_mem ∅ (List.mem_filter.mpr
          ⟨List.mem_append_right _
            (mem_sublistsLen_toFinset_of_subset hu_nodup ((hu_sub S).mp hS_sub) h2'),
            decide_eq_true hS_feas⟩)
    · intro S₀ hS₀_sub hS₀_card hS₀_feas
      rw [← h3]
      exact h5 S₀ (List.mem_filter.mpr
        ⟨mem_sublistsLen_toFinset_of_subset hu_nodup ((hu_sub S₀).mp hS₀_sub) hS₀_card,
          decide_eq_true hS₀_feas⟩)

/-- The output of `knapsackGreedy` is a subset of the ground list `xs`. -/
theorem knapsackGreedy_subset_toFinset (f : Finset α → β) (w : α → β) (B : β) (xs : List α) :
    knapsackGreedy f w B xs ⊆ xs.toFinset := by
  unfold knapsackGreedy
  cases h : xs.eraseDups.filter (fun x => w x ≤ B) with
  | nil => exact Finset.empty_subset _
  | cons c₀ cs =>
    dsimp only
    have hfeas_sub : (c₀ :: cs).toFinset ⊆ xs.toFinset := by
      intro x hx
      rw [← List.toFinset_eraseDups xs]
      have hxm : x ∈ xs.eraseDups.filter (fun y => w y ≤ B) := h.symm ▸ List.mem_toFinset.mp hx
      exact List.mem_toFinset.mpr (List.mem_filter.mp hxm).1
    split_ifs
    · have hgrd := (densityGreedyLoop_subset_and_val f w B (c₀ :: cs).length (S := ∅)
        (valS := f ∅) (wS := 0) (rem := c₀ :: cs) rfl).2.1
      simpa using hgrd.trans (Finset.union_subset (Finset.empty_subset _) hfeas_sub)
    · have hsing := (scanBestSet_spec f (best := {c₀}) (bestVal := f {c₀}) rfl (cs.map ({·}))).1
      rcases List.mem_cons.mp hsing with heq | hmem
      · rw [heq]; exact Finset.singleton_subset_iff.mpr (hfeas_sub (by simp))
      · rcases List.mem_map.mp hmem with ⟨x, hx, hxeq⟩
        rw [← hxeq]
        exact Finset.singleton_subset_iff.mpr (hfeas_sub (by simp [hx]))

/-- The output of `knapsackGreedy` satisfies the knapsack budget `modularSum w S ≤ B`. -/
theorem modularSum_knapsackGreedy_le (f : Finset α → β) (w : α → β) {B : β} (hB : 0 ≤ B)
    (xs : List α) : modularSum w (knapsackGreedy f w B xs) ≤ B := by
  unfold knapsackGreedy
  cases h : xs.eraseDups.filter (fun x => w x ≤ B) with
  | nil => simpa [modularSum] using hB
  | cons c₀ cs =>
    dsimp only
    split_ifs
    · exact modularSum_densityGreedyLoop_le f w B (c₀ :: cs).length (S := ∅) (valS := f ∅)
        (wS := 0) (rem := c₀ :: cs) (by simp) hB (fun _ _ => Finset.notMem_empty _)
    · have hsing := (scanBestSet_spec f (best := {c₀}) (bestVal := f {c₀}) rfl (cs.map ({·}))).1
      rcases List.mem_cons.mp hsing with heq | hmem
      · rw [heq, modularSum, Finset.sum_singleton]
        have hm : c₀ ∈ xs.eraseDups.filter (fun x => w x ≤ B) := h.symm ▸ List.mem_cons_self
        simpa using (List.mem_filter.mp hm).2
      · rcases List.mem_map.mp hmem with ⟨x, hx, hxeq⟩
        rw [← hxeq, modularSum, Finset.sum_singleton]
        have hm : x ∈ xs.eraseDups.filter (fun y => w y ≤ B) :=
          h.symm ▸ List.mem_cons_of_mem c₀ hx
        simpa using (List.mem_filter.mp hm).2

/-- The output of `sviridenkoGreedy` is a subset of the ground list `xs`. -/
theorem sviridenkoGreedy_subset_toFinset (f : Finset α → β) (w : α → β) (B : β) (xs : List α) :
    sviridenkoGreedy f w B xs ⊆ xs.toFinset :=
  (sviridenkoGreedy_spec f w B xs).1

/-- The output of `sviridenkoGreedy` satisfies the knapsack budget `modularSum w S ≤ B`. -/
theorem modularSum_sviridenkoGreedy_le (f : Finset α → β) (w : α → β) {B : β} (hB : 0 ≤ B)
    (xs : List α) : modularSum w (sviridenkoGreedy f w B xs) ≤ B :=
  (sviridenkoGreedy_spec f w B xs).2.1 hB

end Feasibility

/-! ## Master density-greedy analysis and approximation guarantees -/

section Approximation

variable {α : Type*} [DecidableEq α]

private theorem length_filter_ne_of_nodup {rem : List α} (hnodup : rem.Nodup)
    {e : α} (he : e ∈ rem) : (rem.filter (· ≠ e)).length = rem.length - 1 := by
  have hfin : (rem.filter (· ≠ e)).toFinset = rem.toFinset.erase e := by
    ext x
    simp [and_comm]
  rw [← List.toFinset_card_of_nodup (hnodup.filter _), hfin,
    Finset.card_erase_of_mem (List.mem_toFinset.mpr he), List.toFinset_card_of_nodup hnodup]

/-- Single-step density contraction: if `best` maximizes `(f (insert c S) - f S) / w c` over `rem`
and `OPT \ S ⊆ rem.toFinset`, then `f OPT - f (insert best S) ≤ (1 - w best / B') * (f OPT - f S)`.
-/
private theorem sub_insert_le_one_sub_div_mul
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f)
    {w : α → ℝ} {S OPT : Finset α} {B' : ℝ} (hB' : 0 < B')
    {best : α} (hw_best : 0 < w best)
    (hw_opt : ∀ x ∈ OPT \ S, 0 < w x)
    (hmax : ∀ x ∈ OPT \ S, (f (insert x S) - f S) / w x ≤ (f (insert best S) - f S) / w best)
    (hsum_le : modularSum w (OPT \ S) ≤ B') :
    f OPT - f (insert best S) ≤ (1 - w best / B') * (f OPT - f S) := by
  have hgain_nn : 0 ≤ f (insert best S) - f S := sub_nonneg.mpr (hmono (Finset.subset_insert _ _))
  have h1 : f OPT - f S ≤ modularSum w (OPT \ S) * ((f (insert best S) - f S) / w best) := calc
    f OPT - f S ≤ ∑ x ∈ OPT \ S, marginalGain f S x :=
      hf.sub_le_sum_marginalGain_of_monotone hmono S OPT
    _ ≤ ∑ x ∈ OPT \ S, w x * ((f (insert best S) - f S) / w best) := by
      refine Finset.sum_le_sum fun x hx => ?_
      have := (div_le_iff₀ (hw_opt x hx)).mp (hmax x hx)
      linarith [show marginalGain f S x = f (insert x S) - f S from rfl]
    _ = modularSum w (OPT \ S) * ((f (insert best S) - f S) / w best) := by
      rw [← Finset.sum_mul, modularSum]
  have h2 : modularSum w (OPT \ S) * ((f (insert best S) - f S) / w best) ≤
      B' * ((f (insert best S) - f S) / w best) :=
    mul_le_mul_of_nonneg_right hsum_le (div_nonneg hgain_nn hw_best.le)
  have hmul := mul_le_mul_of_nonneg_left (h1.trans h2) (div_nonneg hw_best.le hB'.le)
  have hrhs : w best / B' * (B' * ((f (insert best S) - f S) / w best)) =
      f (insert best S) - f S := by field_simp [hB'.ne', hw_best.ne']
  linarith

private theorem exp_contraction_step {d₀ d₁ d₂ c wS w₀ B' : ℝ}
    (hstep : d₂ ≤ (1 - c / B') * d₁) (hd₁ : 0 ≤ d₁)
    (hinv : d₁ ≤ Real.exp (-(wS - w₀) / B') * d₀) :
    d₂ ≤ Real.exp (-(wS + c - w₀) / B') * d₀ := by
  have hsum : -(c / B') + -(wS - w₀) / B' = -(wS + c - w₀) / B' := by ring
  calc
    d₂ ≤ (1 - c / B') * d₁ := hstep
    _ ≤ Real.exp (-(c / B')) * d₁ := mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg _) hd₁
    _ ≤ Real.exp (-(c / B')) * (Real.exp (-(wS - w₀) / B') * d₀) :=
      mul_le_mul_of_nonneg_left hinv (Real.exp_pos _).le
    _ = Real.exp (-(wS + c - w₀) / B') * d₀ := by rw [← mul_assoc, ← Real.exp_add, hsum]

/-- Inductive exponential-invariant proof for `densityGreedyLoop`: either the output beats `f OPT`,
or the first rejected element `e* ∈ rem` satisfies
`(1 - exp (-1)) * f OPT + exp (-1) * f S₀ ≤ f S_final + marginalGain f S₀ e*`. -/
private theorem densityGreedyLoop_master
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f)
    {w : α → ℝ} {B : ℝ} {S₀ OPT : Finset α}
    (hS₀_sub : S₀ ⊆ OPT) (hOPT_feas : modularSum w OPT ≤ B)
    (hw_opt : ∀ x ∈ OPT \ S₀, 0 < w x) :
    ∀ (fuel : ℕ) (S : Finset α) (rem : List α),
      fuel = rem.length → rem.Nodup → S₀ ⊆ S →
      (∀ x ∈ rem, x ∉ S) → (∀ x ∈ rem, 0 < w x) →
      (∀ x ∈ rem, modularSum w S₀ + w x ≤ B) →
      OPT \ S ⊆ rem.toFinset →
      (∀ _ : 0 < B - modularSum w S₀,
        f OPT - f S ≤
          Real.exp (-(modularSum w S - modularSum w S₀) / (B - modularSum w S₀)) *
            (f OPT - f S₀)) →
      f OPT ≤ f (densityGreedyLoop f w B fuel S (f S) (modularSum w S) rem).1 ∨
        ∃ e ∈ rem,
          (1 - Real.exp (-1)) * f OPT + Real.exp (-1) * f S₀ ≤
            f (densityGreedyLoop f w B fuel S (f S) (modularSum w S) rem).1 +
              marginalGain f S₀ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro S rem hfuel _ _ _ _ _ hOPT_rem _
    have hrem_nil : rem = [] := List.eq_nil_of_length_eq_zero hfuel.symm
    subst hrem_nil
    left
    simpa [densityGreedyLoop] using hmono (Finset.sdiff_eq_empty_iff_subset.mp
      (Finset.subset_empty.mp (by simpa using hOPT_rem)))
  | succ fuel ih =>
    intro S rem hfuel hnodup hS₀S hdisj hw_rem hrem_feas hOPT_rem hinv
    cases rem with
    | nil => cases hfuel
    | cons c₀ cs =>
      have hB' : 0 < B - modularSum w S₀ := by
        linarith [hw_rem c₀ List.mem_cons_self, hrem_feas c₀ List.mem_cons_self]
      by_cases hdone : f OPT ≤ f S
      · exact Or.inl (hdone.trans (hmono (densityGreedyLoop_subset_and_val f w B (fuel + 1) rfl).1))
      · push Not at hdone
        set p := scanDensity f w S (f S) c₀ (f (insert c₀ S)) cs
        have hp_mem : p.1 ∈ c₀ :: cs := scanDensity_fst_mem f w S (f S) c₀ (f (insert c₀ S)) cs
        have hp_val : p.2 = f (insert p.1 S) := scanDensity_snd_eq f w S (f S) rfl cs
        have hp_notS : p.1 ∉ S := hdisj p.1 hp_mem
        have hsdiff_sub : OPT \ S ⊆ OPT \ S₀ := Finset.sdiff_subset_sdiff Finset.Subset.rfl hS₀S
        have hsum_le : modularSum w (OPT \ S) ≤ B - modularSum w S₀ := by
          have h1 : modularSum w (OPT \ S) ≤ modularSum w (OPT \ S₀) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsdiff_sub fun x hx _ => (hw_opt x hx).le
          have h2 : modularSum w (OPT \ S₀) + modularSum w S₀ = modularSum w OPT := by
            simp only [modularSum, Finset.sum_sdiff hS₀_sub]
          linarith
        have hstep := sub_insert_le_one_sub_div_mul hf hmono hB' (hw_rem p.1 hp_mem)
          (fun x hx => hw_opt x (hsdiff_sub hx))
          (fun x hx => by
            simpa only [p, hp_val] using forall_le_scanDensity f w S (f S) rfl cs x
              (List.mem_toFinset.mp (hOPT_rem hx))) hsum_le
        have hexp_step := exp_contraction_step hstep (sub_nonneg.mpr hdone.le) (hinv hB')
        rw [densityGreedyLoop]
        dsimp only
        split_ifs with hfit
        · set rem' := (c₀ :: cs).filter (· ≠ p.1)
          have hw_ins : modularSum w (insert p.1 S) = modularSum w S + w p.1 := by
            rw [modularSum, modularSum, Finset.sum_insert hp_notS, add_comm]
          have hlen' : fuel = rem'.length := by
            have h1 : rem'.length = (c₀ :: cs).length - 1 := length_filter_ne_of_nodup hnodup hp_mem
            simp only [List.length_cons] at hfuel h1; omega
          have hdisj' : ∀ x ∈ rem', x ∉ insert p.1 S := fun x hx => by
            obtain ⟨hxm, hne⟩ := List.mem_filter.mp hx
            have hxne : x ≠ p.1 := by simpa using hne
            exact fun h => (Finset.mem_insert.mp h).elim hxne (hdisj x hxm)
          have hOPT_rem' : OPT \ insert p.1 S ⊆ rem'.toFinset := fun x hx => by
            obtain ⟨hxO, hxI⟩ := Finset.mem_sdiff.mp hx
            exact List.mem_toFinset.mpr (List.mem_filter.mpr
              ⟨List.mem_toFinset.mp (hOPT_rem (Finset.mem_sdiff.mpr
                ⟨hxO, fun h => hxI (Finset.mem_insert_of_mem h)⟩)),
                decide_eq_true fun h => hxI (h ▸ Finset.mem_insert_self p.1 S)⟩)
          have hrec := ih (insert p.1 S) rem' hlen' (hnodup.filter _)
            (hS₀S.trans (Finset.subset_insert p.1 S)) hdisj'
            (fun x hx => hw_rem x (List.mem_filter.mp hx).1)
            (fun x hx => hrem_feas x (List.mem_filter.mp hx).1) hOPT_rem'
            (fun _ => by simpa only [hw_ins] using hexp_step)
          rw [hp_val, ← hw_ins]
          exact hrec.imp_right fun ⟨e, he, hb⟩ => ⟨e, (List.mem_filter.mp he).1, hb⟩
        · right
          refine ⟨p.1, hp_mem, ?_⟩
          have hexp_le : Real.exp
              (-(modularSum w S + w p.1 - modularSum w S₀) / (B - modularSum w S₀)) ≤
              Real.exp (-1) :=
            Real.exp_le_exp.mpr ((div_le_iff₀ hB').mpr (by linarith))
          have hgap := hexp_step.trans
            (mul_le_mul_of_nonneg_right hexp_le (sub_nonneg.mpr (hmono hS₀_sub)))
          have hmg : f (insert p.1 S) - f S ≤ marginalGain f S₀ p.1 :=
            hf.marginalGain_le p.1 hS₀S hp_notS
          have hS_le : f S ≤ f (densityGreedyLoop f w B fuel S (f S) (modularSum w S)
              ((c₀ :: cs).filter (· ≠ p.1))).1 :=
            hmono (densityGreedyLoop_subset_and_val f w B fuel rfl).1
          linarith

/-- **Monotone Submodular Generalization of Khuller–Moss–Naor `(1/2)(1 - 1/e)` Knapsack Guarantee**
(generalizing [KhullerMossNaor1999], §2, Algorithm 1 and Theorem 3, author manuscript pp. 3–5):
for every monotone submodular `f : Finset α → ℝ` with `0 ≤ f ∅`, strictly positive item weights `w`
on `xs` (`∀ x ∈ xs, 0 < w x`, excluding `w x = 0`), budget `B`, and feasible `OPT ⊆ xs.toFinset`
with `modularSum w OPT ≤ B`, `((1 - Real.exp (-1)) / 2) * f OPT ≤ f (knapsackGreedy f w B xs)`.
Note that [KhullerMossNaor1999] states Theorem 3 for weighted set coverage (budgeted maximum
coverage), which is recovered by specializing `f` to `weightedCoverage`. -/
theorem half_one_sub_exp_neg_one_mul_le_knapsackGreedy
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    {w : α → ℝ} {xs : List α} (hw : ∀ x ∈ xs, 0 < w x) {B : ℝ}
    {OPT : Finset α} (hOPT_sub : OPT ⊆ xs.toFinset) (hOPT_feas : modularSum w OPT ≤ B) :
    ((1 - Real.exp (-1)) / 2) * f OPT ≤ f (knapsackGreedy f w B xs) := by
  have hOPT_nn : 0 ≤ f OPT := nonneg_of_empty_nonneg_of_monotone hf0 hmono OPT
  have hw_opt : ∀ x ∈ OPT, 0 < w x := fun x hx => hw x (List.mem_toFinset.mp (hOPT_sub hx))
  have hOPT_each : ∀ x ∈ OPT, w x ≤ B := fun x hx =>
    (show w x ≤ modularSum w OPT by
      simpa [modularSum] using Finset.single_le_sum (fun y hy => (hw_opt y hy).le) hx).trans
      hOPT_feas
  have hcoef : (1 - Real.exp (-1)) / 2 ≤ 1 := by linarith [Real.exp_pos (-1)]
  unfold knapsackGreedy
  cases h : xs.eraseDups.filter (fun x => w x ≤ B) with
  | nil =>
    have hOPT_empty : OPT = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
      have hx_u : x ∈ xs.eraseDups := by
        rw [← List.mem_toFinset, List.toFinset_eraseDups]; exact hOPT_sub hx
      have hx_f : x ∈ xs.eraseDups.filter (fun y => w y ≤ B) :=
        List.mem_filter.mpr ⟨hx_u, decide_eq_true (hOPT_each x hx)⟩
      rw [h] at hx_f; cases hx_f
    rw [hOPT_empty]; nlinarith
  | cons c₀ cs =>
    dsimp only
    set feas := c₀ :: cs
    have hmem_f : ∀ x ∈ feas, x ∈ xs.eraseDups.filter (fun y => w y ≤ B) := fun x hx => h.symm ▸ hx
    have hw_feas : ∀ x ∈ feas, 0 < w x := fun x hx => hw x <|
      List.mem_toFinset.mp (List.toFinset_eraseDups xs ▸
        List.mem_toFinset.mpr (List.mem_filter.mp (hmem_f x hx)).1)
    have hfeas_le : ∀ x ∈ feas, modularSum w ∅ + w x ≤ B := fun x hx => by
      simpa [modularSum] using (List.mem_filter.mp (hmem_f x hx)).2
    have hOPT_feas_sub : OPT \ ∅ ⊆ feas.toFinset := fun x hx => by
      have hxO : x ∈ OPT := (Finset.mem_sdiff.mp hx).1
      have hx_u : x ∈ xs.eraseDups := by
        rw [← List.mem_toFinset, List.toFinset_eraseDups]; exact hOPT_sub hxO
      exact List.mem_toFinset.mpr (h ▸ List.mem_filter.mpr ⟨hx_u, decide_eq_true (hOPT_each x hxO)⟩)
    obtain ⟨_, hsing_val, hsing_max⟩ :=
      scanBestSet_spec f (best := {c₀}) (bestVal := f {c₀}) rfl (cs.map ({·}))
    have hgrd_val : (densityGreedyLoop f w B feas.length ∅ (f ∅) 0 feas).2 =
        f (densityGreedyLoop f w B feas.length ∅ (f ∅) 0 feas).1 :=
      (densityGreedyLoop_subset_and_val f w B feas.length rfl).2.2
    have hmaster := densityGreedyLoop_master hf hmono (S₀ := ∅) (Finset.empty_subset OPT)
      hOPT_feas (fun x hx => hw_opt x (Finset.mem_sdiff.mp hx).1) feas.length ∅ feas rfl
      (h ▸ (List.nodup_eraseDups xs).filter _) (Finset.Subset.refl ∅)
      (fun _ _ => Finset.notMem_empty _) hw_feas hfeas_le hOPT_feas_sub (fun _ => by simp)
    simp only [modularSum_empty] at hmaster
    set sing := scanBestSet f {c₀} (f {c₀}) (cs.map ({·}))
    set grd := densityGreedyLoop f w B feas.length ∅ (f ∅) 0 feas
    have hge_grd : f grd.1 ≤ f (if sing.2 < grd.2 then grd.1 else sing.1) := by
      split_ifs with hlt
      · exact le_rfl
      · linarith [not_lt.mp hlt]
    have hge_sing : f sing.1 ≤ f (if sing.2 < grd.2 then grd.1 else sing.1) := by
      split_ifs with hlt
      · linarith
      · exact le_rfl
    rcases hmaster with hbeat | ⟨e, he_feas, hbound⟩
    · nlinarith
    · have he_sing : f {e} ≤ f sing.1 := by
        rw [← hsing_val]
        refine hsing_max {e} ?_
        rcases List.mem_cons.mp he_feas with rfl | he_cs
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem ({c₀} : Finset α) (List.mem_map_of_mem he_cs)
      have hmg_eq : marginalGain f ∅ e = f {e} - f ∅ := by simp [marginalGain]
      have hexp_mul_nn : 0 ≤ Real.exp (-1) * f ∅ := mul_nonneg (Real.exp_pos (-1)).le hf0
      linarith

/-- Greedy 3-element seed lemma for Sviridenko's algorithm: if `3 ≤ OPT.card`, then `OPT` contains
a 3-element subset `S₀` such that every remaining element `e ∈ OPT \ S₀` satisfies
`3 * marginalGain f S₀ e ≤ f S₀`. -/
private theorem exists_seed_card_three
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hf0 : 0 ≤ f ∅)
    {OPT : Finset α} (hcard : 3 ≤ OPT.card) :
    ∃ S₀ ⊆ OPT, S₀.card = 3 ∧ ∀ e ∈ OPT \ S₀, 3 * marginalGain f S₀ e ≤ f S₀ := by
  obtain ⟨y₁, hy₁_mem, hy₁_max⟩ :=
    Finset.exists_max_image OPT (marginalGain f ∅) (Finset.card_pos.mp (by omega))
  let A₁ : Finset α := {y₁}
  have hA₁_sub : A₁ ⊆ OPT := Finset.singleton_subset_iff.mpr hy₁_mem
  have hA₁_card : A₁.card = 1 := Finset.card_singleton y₁
  obtain ⟨y₂, hy₂_mem, hy₂_max⟩ := Finset.exists_max_image (OPT \ A₁) (marginalGain f A₁) <|
    Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hA₁_sub, hA₁_card]; omega)
  let A₂ : Finset α := insert y₂ A₁
  have hA₂_sub : A₂ ⊆ OPT := Finset.insert_subset (Finset.mem_sdiff.mp hy₂_mem).1 hA₁_sub
  have hA₂_card : A₂.card = 2 := by
    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hy₂_mem).2, hA₁_card]
  obtain ⟨y₃, hy₃_mem, hy₃_max⟩ := Finset.exists_max_image (OPT \ A₂) (marginalGain f A₂) <|
    Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hA₂_sub, hA₂_card]; omega)
  let A₃ : Finset α := insert y₃ A₂
  have hA₃_sub : A₃ ⊆ OPT := Finset.insert_subset (Finset.mem_sdiff.mp hy₃_mem).1 hA₂_sub
  have hA₃_card : A₃.card = 3 := by
    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hy₃_mem).2, hA₂_card]
  refine ⟨A₃, hA₃_sub, hA₃_card, fun e he => ?_⟩
  obtain ⟨heO, he_notA₃⟩ := Finset.mem_sdiff.mp he
  have h12 : A₁ ⊆ A₂ := Finset.subset_insert y₂ A₁
  have h23 : A₂ ⊆ A₃ := Finset.subset_insert y₃ A₂
  have he_notA₂ : e ∉ A₂ := fun h => he_notA₃ (h23 h)
  have he_notA₁ : e ∉ A₁ := fun h => he_notA₂ (h12 h)
  have hm1 : marginalGain f A₃ e ≤ f A₁ - f ∅ :=
    (hf.marginalGain_le e (Finset.empty_subset A₃) he_notA₃).trans
      (by simpa [marginalGain, A₁] using hy₁_max e heO)
  have hm2 : marginalGain f A₃ e ≤ f A₂ - f A₁ :=
    (hf.marginalGain_le e (h12.trans h23) he_notA₃).trans
      (by simpa [marginalGain, A₂] using hy₂_max e (Finset.mem_sdiff.mpr ⟨heO, he_notA₁⟩))
  have hm3 : marginalGain f A₃ e ≤ f A₃ - f A₂ :=
    (hf.marginalGain_le e h23 he_notA₃).trans
      (by simpa [marginalGain, A₃] using hy₃_max e (Finset.mem_sdiff.mpr ⟨heO, he_notA₂⟩))
  linarith

private theorem one_div_three_lt_exp_neg_one : (1 / 3 : ℝ) < Real.exp (-1) := by
  rw [Real.exp_neg, one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)]
  exact Real.exp_one_lt_d9.trans (by norm_num)

/-- **Sviridenko `(1 - 1/e)` Knapsack Submodular Maximization Theorem** ([Sviridenko2004], §2,
Theorem 1, pp. 42–43): for every monotone submodular `f : Finset α → ℝ` with `0 ≤ f ∅`, strictly
positive item weights `w` on `xs` (`∀ x ∈ xs, 0 < w x`, excluding `w x = 0`), budget `B`, and
feasible `OPT ⊆ xs.toFinset` with `modularSum w OPT ≤ B`,
`(1 - Real.exp (-1)) * f OPT ≤ f (sviridenkoGreedy f w B xs)`. Unlike [Sviridenko2004]'s unfiltered
greedy extension over `I \ S₀` (whose proof on p. 43 reduces WLOG to the first rejected element
lying in `OPT`), `sviridenkoGreedy` explicitly filters remaining candidates for each size-`3` seed
`S₀` by `modularSum w S₀ + w e ≤ B` and `3 * marginalGain f S₀ e ≤ f S₀`. The separated `O(n⁵)`
value-oracle query bound is proved in `Cslib.Query.countInl_sviridenkoGreedyQuery_le`. -/
theorem one_sub_exp_neg_one_mul_le_sviridenkoGreedy
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    {w : α → ℝ} {xs : List α} (hw : ∀ x ∈ xs, 0 < w x) {B : ℝ}
    {OPT : Finset α} (hOPT_sub : OPT ⊆ xs.toFinset) (hOPT_feas : modularSum w OPT ≤ B) :
    (1 - Real.exp (-1)) * f OPT ≤ f (sviridenkoGreedy f w B xs) := by
  have hOPT_nn : 0 ≤ f OPT := nonneg_of_empty_nonneg_of_monotone hf0 hmono OPT
  have hw_opt : ∀ x ∈ OPT, 0 < w x := fun x hx => hw x (List.mem_toFinset.mp (hOPT_sub hx))
  have hcoef : 1 - Real.exp (-1) ≤ 1 := by linarith [Real.exp_pos (-1)]
  obtain ⟨_, _, hsmall, htriples⟩ := sviridenkoGreedy_spec f w B xs
  by_cases hcard : OPT.card ≤ 2
  · have hOPT_le := hsmall OPT hOPT_sub hcard hOPT_feas
    nlinarith
  · push Not at hcard
    obtain ⟨S₀, hS₀_sub, hS₀_card, hS₀_mg⟩ := exists_seed_card_three hf hf0 (OPT := OPT) (by omega)
    have hS₀_feas : modularSum w S₀ ≤ B :=
      (Finset.sum_le_sum_of_subset_of_nonneg hS₀_sub fun x hx _ => (hw_opt x hx).le).trans
        hOPT_feas
    have hseed_le := htriples S₀ (hS₀_sub.trans hOPT_sub) hS₀_card hS₀_feas
    dsimp only at hseed_le
    set u := xs.eraseDups
    set cand := (u.filter (· ∉ S₀)).filter (fun x => modularSum w S₀ + w x ≤ B)
    set filt := cand.filter (fun x => 3 * (f (insert x S₀) - f S₀) ≤ f S₀)
    have hOPT_u : OPT ⊆ u.toFinset := by rwa [List.toFinset_eraseDups]
    have hfilt_nodup : filt.Nodup := (((List.nodup_eraseDups xs).filter _).filter _).filter _
    have hfilt_disj : ∀ x ∈ filt, x ∉ S₀ := fun x hx =>
      of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp hx).1).1).2
    have hfilt_hw : ∀ x ∈ filt, 0 < w x := fun x hx => by
      have hxu := (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp hx).1).1).1
      exact hw x (List.mem_toFinset.mp (List.toFinset_eraseDups xs ▸ List.mem_toFinset.mpr hxu))
    have hfilt_feas : ∀ x ∈ filt, modularSum w S₀ + w x ≤ B := fun x hx =>
      of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hx).1).2
    have hOPT_filt : OPT \ S₀ ⊆ filt.toFinset := fun x hx => by
      obtain ⟨hxO, hx_notS₀⟩ := Finset.mem_sdiff.mp hx
      have hwx : modularSum w S₀ + w x ≤ B := by
        have hsum_eq : modularSum w S₀ + w x = modularSum w (insert x S₀) := by
          rw [modularSum, modularSum, Finset.sum_insert hx_notS₀, add_comm]
        rw [hsum_eq]
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset hxO hS₀_sub)
          fun y hy _ => (hw_opt y hy).le).trans hOPT_feas
      exact List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_filter.mpr ⟨List.mem_filter.mpr
          ⟨List.mem_toFinset.mp (hOPT_u hxO), decide_eq_true hx_notS₀⟩,
          decide_eq_true hwx⟩, decide_eq_true (hS₀_mg x hx)⟩)
    have hmaster := densityGreedyLoop_master hf hmono hS₀_sub hOPT_feas
      (fun x hx => hw_opt x (Finset.mem_sdiff.mp hx).1) filt.length S₀ filt rfl hfilt_nodup
      (Finset.Subset.refl S₀) hfilt_disj hfilt_hw hfilt_feas hOPT_filt (fun _ => by simp)
    rcases hmaster with hbeat | ⟨e, he_filt, hbound⟩
    · nlinarith
    · have hmg_e : 3 * marginalGain f S₀ e ≤ f S₀ :=
        of_decide_eq_true (List.mem_filter.mp he_filt).2
      have hS₀_nn : 0 ≤ f S₀ := nonneg_of_empty_nonneg_of_monotone hf0 hmono S₀
      have hexp_gt : (1 / 3 : ℝ) < Real.exp (-1) := one_div_three_lt_exp_neg_one
      nlinarith

/-- **Concrete separation (`sviridenkoGreedy` beats `knapsackGreedy` and `1 - 1/e`)**:
on 3 items with weights `(1, 10, 10)`, modular objective `(2, 10, 10)`, and budget `20`,
`OPT = {1, 2}` has value `20`, `knapsackGreedy` achieves only `12 < (1 - 1/e) * 20`, while
`sviridenkoGreedy` achieves the optimum `20`. -/
theorem exists_sviridenkoGreedy_beats_knapsackGreedy :
    ∃ (f : Finset (Fin 3) → ℝ) (w : Fin 3 → ℝ) (OPT : Finset (Fin 3)),
      IsSubmodular f ∧ Monotone f ∧ f ∅ = 0 ∧
      (∀ x ∈ ([0, 1, 2] : List (Fin 3)), 0 < w x) ∧
      OPT ⊆ ([0, 1, 2] : List (Fin 3)).toFinset ∧ modularSum w OPT ≤ 20 ∧
      f OPT = 20 ∧
      f (knapsackGreedy f w 20 [0, 1, 2]) = 12 ∧
      f (knapsackGreedy f w 20 [0, 1, 2]) < (1 - Real.exp (-1)) * f OPT ∧
      f (sviridenkoGreedy f w 20 [0, 1, 2]) = 20 := by
  let v : Fin 3 → ℝ := fun i => match i.val with | 0 => 2 | _ => 10
  let w : Fin 3 → ℝ := fun i => match i.val with | 0 => 1 | _ => 10
  let f : Finset (Fin 3) → ℝ := modularSum v
  have hv_nn : ∀ i : Fin 3, 0 ≤ v i := fun i => by fin_cases i <;> norm_num [v]
  have hw0 : w 0 = 1 := rfl
  have hw1 : w 1 = 10 := rfl
  have hw2 : w 2 = 10 := rfl
  have hw_pos : ∀ x ∈ ([0, 1, 2] : List (Fin 3)), 0 < w x := fun x _ => by
    fin_cases x <;> norm_num [w]
  have hf_mono : Monotone f := monotone_modularSum hv_nn
  have hw_opt : modularSum w {1, 2} ≤ 20 := by
    simp only [modularSum, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), hw1, hw2]; norm_num
  have hf_opt : f {1, 2} = 20 := by
    simp only [f, modularSum, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), v]; norm_num
  have hf_01 : f {0, 1} = 12 := by
    simp only [f, modularSum, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), v]; norm_num
  have hf_02 : f {0, 2} = 12 := by
    simp only [f, modularSum, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), v]; norm_num
  have hkmn : f (knapsackGreedy f w 20 [0, 1, 2]) = 12 := by
    have hnodup : ([0, 1, 2] : List (Fin 3)).eraseDups = [0, 1, 2] := by decide
    have hfilt : ([0, 1, 2] : List (Fin 3)).filter (fun x => w x ≤ 20) = [0, 1, 2] := by
      simp [hw0, hw1, hw2]; norm_num
    have hf_0 : f {0} = 2 := by simp [f, modularSum, v]
    have hf_1 : f {1} = 10 := by simp [f, modularSum, v]
    have hf_2 : f {2} = 10 := by simp [f, modularSum, v]
    have h0 : insert (0 : Fin 3) (∅ : Finset (Fin 3)) = {0} := by decide
    have h1 : insert (1 : Fin 3) (∅ : Finset (Fin 3)) = {1} := by decide
    have h2 : insert (2 : Fin 3) (∅ : Finset (Fin 3)) = {2} := by decide
    have h10 : insert (1 : Fin 3) ({0} : Finset (Fin 3)) = {0, 1} := by decide
    have h20 : insert (2 : Fin 3) ({0} : Finset (Fin 3)) = {0, 2} := by decide
    have hsing : scanBestSet f {0} (f {0}) ([1, 2].map ({·})) = ({1}, 10) := by
      simp only [List.map_cons, List.map_nil, scanBestSet, hf_0, hf_1, hf_2]; norm_num
    have hgrd : densityGreedyLoop f w 20 3 ∅ (f ∅) 0 [0, 1, 2] = ({0, 1}, 12) := by
      have hf0 : f ∅ = 0 := modularSum_empty v
      rw [densityGreedyLoop]
      simp only [scanDensity, h0, h1, h2, hf0, hf_0, hf_1, hf_2, hw0, hw1, hw2]
      norm_num [hw0]
      rw [densityGreedyLoop]
      simp only [scanDensity, h10, h20, hf_01, hf_02, hw1, hw2]
      norm_num [hw1]
      rw [densityGreedyLoop]
      simp only [scanDensity, hw2]
      norm_num [hw2]
      rw [densityGreedyLoop]
      simp [h10]
    unfold knapsackGreedy
    rw [hnodup]
    dsimp only
    rw [hfilt]
    simp only [List.length_cons, List.length_nil, hsing, hgrd]
    norm_num
    exact hf_01
  have hlt_e : (12 : ℝ) < (1 - Real.exp (-1)) * 20 := by
    have he : (5 / 2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hinv : Real.exp (-1) < 2 / 5 := by
      rw [Real.exp_neg]
      linarith [inv_strictAnti₀ (by norm_num : (0 : ℝ) < 5 / 2) he]
    linarith
  have hsvir : f (sviridenkoGreedy f w 20 [0, 1, 2]) = 20 := by
    have hge : 20 ≤ f (sviridenkoGreedy f w 20 [0, 1, 2]) := by
      have h := (sviridenkoGreedy_spec f w 20 [0, 1, 2]).2.2.1
        {1, 2} (by decide) (by decide) hw_opt
      rwa [hf_opt] at h
    have hle : f (sviridenkoGreedy f w 20 [0, 1, 2]) ≤ 20 := by
      set S := sviridenkoGreedy f w 20 [0, 1, 2]
      have hfeas : modularSum w S ≤ 20 := modularSum_sviridenkoGreedy_le f w (by norm_num) [0, 1, 2]
      have hne_univ : S ≠ Finset.univ := fun hU => by
        rw [hU] at hfeas; simp only [modularSum, Fin.sum_univ_three, hw0, hw1, hw2] at hfeas
        norm_num at hfeas
      obtain ⟨i, _, hi_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne_univ))
      have hsum_le : f S ≤ f (Finset.univ.erase i) :=
        hf_mono (Finset.subset_erase.mpr ⟨Finset.subset_univ S, hi_not⟩)
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi with rfl | rfl | rfl
      · rwa [show (Finset.univ.erase (0 : Fin 3)) = {1, 2} by decide, hf_opt] at hsum_le
      · rw [show (Finset.univ.erase (1 : Fin 3)) = {0, 2} by decide, hf_02] at hsum_le; linarith
      · rw [show (Finset.univ.erase (2 : Fin 3)) = {0, 1} by decide, hf_01] at hsum_le; linarith
    exact le_antisymm hle hge
  exact ⟨f, w, {1, 2}, isSubmodular_modularSum v, hf_mono, modularSum_empty v, hw_pos, by decide,
    hw_opt, hf_opt, hkmn, by rw [hkmn, hf_opt]; exact hlt_e, hsvir⟩

end Approximation

end Cslib.Algorithms.Lean.Submodular

/-! ## Separate value-oracle and item-weight query complexity -/

namespace Cslib.Query

open Cslib.Algorithms.Lean.Submodular

/-- Query signature requesting the knapsack weight `w x : β` of a ground element `x : α`. -/
inductive WeightQuery (α β : Type) : Type → Type where
  | weight (x : α) : WeightQuery α β β

/-- Turn a weight function `w : α → β` into a `WeightQuery α β` oracle. -/
@[expose] def WeightQuery.oracleOf {α β : Type} (w : α → β) :
    {ι : Type} → WeightQuery α β ι → ι
  | _, .weight x => w x

@[simp] theorem WeightQuery.oracleOf_weight {α β : Type} (w : α → β) (x : α) :
    WeightQuery.oracleOf w (.weight x) = w x := rfl

/-- Disjoint sum of value-oracle queries (`.inl`) and item-weight queries (`.inr`). -/
abbrev ValueWeightQuery (α β : Type) : Type → Type := SumQuery (ValueQuery α β) (WeightQuery α β)

/-- Khuller–Moss–Naor knapsack greedy algorithm as a `FreeM (ValueWeightQuery α β)` query program
charging value-oracle evaluations (`.inl`) and item-weight reads (`.inr`) separately. -/
@[expose] def knapsackGreedyQuery {α β : Type} [DecidableEq α] [Field β] [LinearOrder β]
    (xs : List α) (B : β) : FreeM (ValueWeightQuery α β) (Finset α) :=
  knapsackGreedyM (fun S => SumQuery.liftInl (.value S)) (fun x => SumQuery.liftInr (.weight x))
    B xs

/-- Sviridenko partial-enumeration knapsack greedy algorithm as a `FreeM (ValueWeightQuery α β)`
query program charging value-oracle evaluations (`.inl`) and item-weight reads (`.inr`) separately.
-/
@[expose] def sviridenkoGreedyQuery {α β : Type} [DecidableEq α] [Field β] [LinearOrder β]
    (xs : List α) (B : β) : FreeM (ValueWeightQuery α β) (Finset α) :=
  sviridenkoGreedyM (fun S => SumQuery.liftInl (.value S)) (fun x => SumQuery.liftInr (.weight x))
    B xs

section QueryAnalysis

private theorem countInl_readWeightsM {α β : Type} [DecidableEq α] [Zero β]
    (oracle : {ι : Type} → ValueWeightQuery α β ι → ι) (u : List α) :
    SumQuery.countInl oracle
      (readWeightsM (fun x => SumQuery.liftInr (F := ValueQuery α β) (.weight x)) u) = 0 := by
  induction u with
  | nil => rfl
  | cons x xs ih => simp [readWeightsM, ih]

private theorem countInr_readWeightsM {α β : Type} [DecidableEq α] [Zero β]
    (oracle : {ι : Type} → ValueWeightQuery α β ι → ι) (u : List α) :
    SumQuery.countInr oracle
      (readWeightsM (fun x => SumQuery.liftInr (F := ValueQuery α β) (.weight x)) u) =
      u.length := by
  induction u with
  | nil => rfl
  | cons x xs ih => simp [readWeightsM, ih, Nat.add_comm]

private theorem countInr_scanBestSetM {α β : Type} [LinearOrder β]
    (oracle : {ι : Type} → ValueWeightQuery α β ι → ι)
    (best : Finset α) (bestVal : β) (Ss : List (Finset α)) :
    SumQuery.countInr oracle
      (scanBestSetM (fun T => SumQuery.liftInl (G := WeightQuery α β) (.value T))
        best bestVal Ss) = 0 := by
  induction Ss generalizing best bestVal with
  | nil => rfl
  | cons S Ss ih =>
    simp only [scanBestSetM, SumQuery.countInr_bind, SumQuery.countInr_liftInl]
    split_ifs <;> simp [ih]

private theorem countInl_scanBestSetM {α β : Type} [LinearOrder β]
    (oracle : {ι : Type} → ValueWeightQuery α β ι → ι)
    (best : Finset α) (bestVal : β) (Ss : List (Finset α)) :
    SumQuery.countInl oracle
      (scanBestSetM (fun T => SumQuery.liftInl (G := WeightQuery α β) (.value T))
        best bestVal Ss) = Ss.length := by
  induction Ss generalizing best bestVal with
  | nil => rfl
  | cons S Ss ih =>
    simp only [scanBestSetM, SumQuery.countInl_bind, SumQuery.countInl_liftInl]
    split_ifs <;> simp [ih, Nat.add_comm]

private theorem sviridenko_poly_bound {n s t : ℕ} (hn3 : 3 ≤ n)
    (hs : s ≤ n.choose 1 + n.choose 2) (ht : t ≤ n.choose 3) :
    1 + s + t * (1 + (n - 3) + (n - 3) * (n - 2) / 2) ≤ n ^ 5 + n := by
  have hch1 : n.choose 1 = n := Nat.choose_one_right n
  have hch2 : 2 * n.choose 2 ≤ n ^ 2 := by
    have := Nat.descFactorial_eq_factorial_mul_choose n 2
    simpa [Nat.factorial] using this ▸ Nat.descFactorial_le_pow n 2
  have hch3 : 6 * n.choose 3 ≤ n ^ 3 := by
    have := Nat.descFactorial_eq_factorial_mul_choose n 3
    simpa [Nat.factorial] using this ▸ Nat.descFactorial_le_pow n 3
  have hper : 2 * (1 + (n - 3) + (n - 3) * (n - 2) / 2) ≤ n ^ 2 := by
    have h1 : 2 * ((n - 3) * (n - 2) / 2) ≤ (n - 3) * (n - 2) := Nat.mul_div_le _ 2
    have hsub3 : n - 3 + 3 = n := by omega
    have hsub2 : n - 2 + 2 = n := by omega
    nlinarith
  have hprod : 12 * (t * (1 + (n - 3) + (n - 3) * (n - 2) / 2)) ≤ n ^ 5 := calc
    12 * (t * (1 + (n - 3) + (n - 3) * (n - 2) / 2))
        = (6 * t) * (2 * (1 + (n - 3) + (n - 3) * (n - 2) / 2)) := by ring
    _ ≤ n ^ 3 * n ^ 2 := Nat.mul_le_mul ((Nat.mul_le_mul_left 6 ht).trans hch3) hper
    _ = n ^ 5 := by ring
  have h3 : 27 ≤ n ^ 3 := by have := Nat.pow_le_pow_left hn3 3; omega
  have h2 : 9 ≤ n ^ 2 := by nlinarith
  have h5 : n ^ 5 = n ^ 3 * n ^ 2 := by ring
  nlinarith

variable {α β : Type} [DecidableEq α] [Field β] [LinearOrder β]
variable (oracle : {ι : Type} → ValueWeightQuery α β ι → ι)

/-- Evaluating `knapsackGreedyQuery` against any oracle agrees with `knapsackGreedy`. -/
@[simp] theorem eval_knapsackGreedyQuery (xs : List α) (B : β) :
    (knapsackGreedyQuery xs B).eval oracle =
      knapsackGreedy (fun S => oracle (.inl (.value S)))
        (fun x => oracle (.inr (.weight x))) B xs :=
  Id.pure_injective <| by
    simp [knapsackGreedyQuery,
      FreeM.isMonadHom_pure_eval oracle |>.map_knapsackGreedyM _ _ B xs]

/-- Evaluating `sviridenkoGreedyQuery` against any oracle agrees with `sviridenkoGreedy`. -/
@[simp] theorem eval_sviridenkoGreedyQuery (xs : List α) (B : β) :
    (sviridenkoGreedyQuery xs B).eval oracle =
      sviridenkoGreedy (fun S => oracle (.inl (.value S)))
        (fun x => oracle (.inr (.weight x))) B xs :=
  Id.pure_injective <| by
    simp [sviridenkoGreedyQuery,
      FreeM.isMonadHom_pure_eval oracle |>.map_sviridenkoGreedyM _ _ B xs]

omit [LinearOrder β] in
private theorem eval_readWeightsM (u : List α) :
    (readWeightsM (fun x => SumQuery.liftInr (F := ValueQuery α β) (.weight x)) u).eval oracle =
      readWeights (fun x => oracle (.inr (.weight x))) u :=
  Id.pure_injective <| by
    simpa [readWeightsM_pure] using
      map_readWeightsM (FreeM.isMonadHom_pure_eval oracle)
        (fun x => SumQuery.liftInr (F := ValueQuery α β) (.weight x)) u

private theorem countInr_scanDensityM (w : α → β) (S : Finset α) (valS : β)
    (best : α) (bestVal : β) (cs : List α) :
    SumQuery.countInr oracle
      (scanDensityM (fun T => SumQuery.liftInl (G := WeightQuery α β) (.value T))
        w S valS best bestVal cs) = 0 := by
  induction cs generalizing best bestVal with
  | nil => rfl
  | cons c cs ih =>
    simp only [scanDensityM, SumQuery.countInr_bind, SumQuery.countInr_liftInl]
    split_ifs <;> simp [ih]

private theorem countInl_scanDensityM (w : α → β) (S : Finset α) (valS : β)
    (best : α) (bestVal : β) (cs : List α) :
    SumQuery.countInl oracle
      (scanDensityM (fun T => SumQuery.liftInl (G := WeightQuery α β) (.value T))
        w S valS best bestVal cs) = cs.length := by
  induction cs generalizing best bestVal with
  | nil => rfl
  | cons c cs ih =>
    simp only [scanDensityM, SumQuery.countInl_bind, SumQuery.countInl_liftInl]
    split_ifs <;> simp [ih, Nat.add_comm]

private theorem eval_scanDensityM (w : α → β) (S : Finset α) (valS : β)
    (best : α) (bestVal : β) (cs : List α) :
    (scanDensityM (fun T => SumQuery.liftInl (G := WeightQuery α β) (.value T))
        w S valS best bestVal cs).eval oracle =
      scanDensity (fun T => oracle (.inl (.value T))) w S valS best bestVal cs :=
  Id.pure_injective <| by
    simpa [scanDensityM_pure] using
      map_scanDensityM (FreeM.isMonadHom_pure_eval oracle)
        (fun T => SumQuery.liftInl (G := WeightQuery α β) (.value T)) w S valS best bestVal cs

private theorem countInr_densityGreedyLoopM (w : α → β) (B : β) (fuel : ℕ)
    (S : Finset α) (valS wS : β) (rem : List α) :
    SumQuery.countInr oracle
      (densityGreedyLoopM (fun T => SumQuery.liftInl (G := WeightQuery α β) (.value T))
        w B fuel S valS wS rem) = 0 := by
  induction fuel generalizing S valS wS rem with
  | zero => rfl
  | succ fuel ih =>
    cases rem with
    | nil => rfl
    | cons c₀ cs =>
      simp only [densityGreedyLoopM, SumQuery.countInr_bind, SumQuery.countInr_liftInl,
        countInr_scanDensityM]
      split_ifs <;> simp [ih]

private theorem two_mul_countInl_densityGreedyLoopM (w : α → β) (B : β) :
    ∀ (fuel : ℕ) (S : Finset α) (valS wS : β) (rem : List α),
      fuel = rem.length → rem.Nodup →
      2 * SumQuery.countInl oracle
        (densityGreedyLoopM (fun T => SumQuery.liftInl (G := WeightQuery α β) (.value T))
          w B fuel S valS wS rem) = rem.length * (rem.length + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro S valS wS rem hfuel _
    rw [List.eq_nil_of_length_eq_zero hfuel.symm]; rfl
  | succ fuel ih =>
    intro S valS wS rem hfuel hnodup
    cases rem with
    | nil => cases hfuel
    | cons c₀ cs =>
      simp only [densityGreedyLoopM, SumQuery.countInl_bind, SumQuery.countInl_liftInl,
        countInl_scanDensityM]
      set p := (scanDensityM (fun T => SumQuery.liftInl (G := WeightQuery α β) (.value T))
        w S valS c₀ (FreeM.eval oracle (SumQuery.liftInl (.value (insert c₀ S)))) cs).eval oracle
      have hp_mem : p.1 ∈ c₀ :: cs := by
        dsimp only [p]; rw [eval_scanDensityM]; exact scanDensity_fst_mem _ w S valS c₀ _ cs
      have hlen' : fuel = ((c₀ :: cs).filter (· ≠ p.1)).length := by
        have := length_filter_ne_of_nodup hnodup hp_mem
        simp only [List.length_cons] at hfuel this; omega
      have hcs_eq : cs.length = fuel := by simp only [List.length_cons] at hfuel; omega
      split_ifs
      · have hrec := ih (insert p.1 S) p.2 (wS + w p.1) ((c₀ :: cs).filter (· ≠ p.1))
          hlen' (hnodup.filter _)
        rw [← hlen'] at hrec; simp only [List.length_cons, hcs_eq]; nlinarith
      · have hrec := ih S valS wS ((c₀ :: cs).filter (· ≠ p.1)) hlen' (hnodup.filter _)
        rw [← hlen'] at hrec; simp only [List.length_cons, hcs_eq]; nlinarith

private theorem countInr_filterByGainM (S₀ : Finset α) (v₀ : β) (cs : List α) :
    SumQuery.countInr oracle
      (filterByGainM (fun T => SumQuery.liftInl (G := WeightQuery α β) (.value T)) S₀ v₀ cs) =
      0 := by
  induction cs with
  | nil => rfl
  | cons x xs ih =>
    simp only [filterByGainM, SumQuery.countInr_bind, SumQuery.countInr_liftInl, ih]
    split_ifs <;> simp

private theorem countInl_filterByGainM (S₀ : Finset α) (v₀ : β) (cs : List α) :
    SumQuery.countInl oracle
      (filterByGainM (fun T => SumQuery.liftInl (G := WeightQuery α β) (.value T)) S₀ v₀ cs) =
      cs.length := by
  induction cs with
  | nil => rfl
  | cons x xs ih =>
    simp only [filterByGainM, SumQuery.countInl_bind, SumQuery.countInl_liftInl, ih]
    split_ifs <;> simp [Nat.add_comm]

private theorem eval_filterByGainM (S₀ : Finset α) (v₀ : β) (cs : List α) :
    (filterByGainM (fun T => SumQuery.liftInl (G := WeightQuery α β) (.value T)) S₀ v₀ cs).eval
        oracle = cs.filter (fun x => 3 * (oracle (.inl (.value (insert x S₀))) - v₀) ≤ v₀) :=
  Id.pure_injective <| by
    simpa [filterByGainM_pure] using
      map_filterByGainM (FreeM.isMonadHom_pure_eval oracle)
        (fun T => SumQuery.liftInl (G := WeightQuery α β) (.value T)) S₀ v₀ cs

private theorem countInr_scanTripleSeedsM (w : α → β) (B : β) (u : List α)
    (best : Finset α) (bestVal : β) (Ss : List (Finset α)) :
    SumQuery.countInr oracle
      (scanTripleSeedsM (fun T => SumQuery.liftInl (G := WeightQuery α β) (.value T))
        w B u best bestVal Ss) = 0 := by
  induction Ss generalizing best bestVal with
  | nil => rfl
  | cons S₀ Ss ih =>
    simp only [scanTripleSeedsM, SumQuery.countInr_bind, SumQuery.countInr_liftInl,
      countInr_filterByGainM, countInr_densityGreedyLoopM]
    split_ifs <;> simp [ih]

private theorem countInl_scanTripleSeedsM_le (w : α → β) (B : β) {u : List α} (hu : u.Nodup)
    (best : Finset α) (bestVal : β) (Ss : List (Finset α))
    (hSs : ∀ S₀ ∈ Ss, S₀ ⊆ u.toFinset ∧ S₀.card = 3) :
    SumQuery.countInl oracle
      (scanTripleSeedsM (fun T => SumQuery.liftInl (G := WeightQuery α β) (.value T))
        w B u best bestVal Ss) ≤
      Ss.length * (1 + (u.length - 3) + (u.length - 3) * (u.length - 2) / 2) := by
  induction Ss generalizing best bestVal with
  | nil => simp [scanTripleSeedsM]
  | cons S₀ Ss ih =>
    obtain ⟨hS₀_sub, hS₀_card⟩ := hSs S₀ List.mem_cons_self
    have hSs' : ∀ S ∈ Ss, S ⊆ u.toFinset ∧ S.card = 3 :=
      fun S hS => hSs S (List.mem_cons_of_mem S₀ hS)
    simp only [scanTripleSeedsM, SumQuery.countInl_bind, SumQuery.countInl_liftInl,
      countInl_filterByGainM]
    set cand := (u.filter (· ∉ S₀)).filter (fun x => modularSum w S₀ + w x ≤ B)
    have hrem_len : (u.filter (· ∉ S₀)).length = u.length - 3 := by
      have hfin : (u.filter (· ∉ S₀)).toFinset = u.toFinset \ S₀ := by ext x; simp
      rw [← List.toFinset_card_of_nodup (hu.filter _), hfin,
        Finset.card_sdiff_of_subset hS₀_sub, List.toFinset_card_of_nodup hu, hS₀_card]
    have hcand_le : cand.length ≤ u.length - 3 :=
      (List.length_filter_le _ _).trans hrem_len.le
    set v₀ := FreeM.eval oracle (SumQuery.liftInl (G := WeightQuery α β) (.value S₀))
    set filt := (filterByGainM (fun T => SumQuery.liftInl (G := WeightQuery α β) (.value T))
      S₀ v₀ cand).eval oracle
    have hfilt_eq : filt = cand.filter (fun x =>
        3 * (oracle (.inl (.value (insert x S₀))) - v₀) ≤ v₀) :=
      eval_filterByGainM oracle S₀ v₀ cand
    have hfilt_le : filt.length ≤ u.length - 3 :=
      (hfilt_eq ▸ List.length_filter_le _ _).trans hcand_le
    have hloop_eq := two_mul_countInl_densityGreedyLoopM oracle w B filt.length S₀ v₀
      (modularSum w S₀) filt rfl (hfilt_eq ▸ ((hu.filter _).filter _).filter _)
    have hloop_le : SumQuery.countInl oracle
        (densityGreedyLoopM (fun T => SumQuery.liftInl (G := WeightQuery α β) (.value T))
          w B filt.length S₀ v₀ (modularSum w S₀) filt) ≤ (u.length - 3) * (u.length - 2) / 2 := by
      have hprod : filt.length * (filt.length + 1) ≤ (u.length - 3) * (u.length - 2) := by
        rcases Nat.lt_or_ge u.length 3 with hlt | hge
        · have hf0 : filt.length = 0 := by omega
          simp [hf0]
        · rw [show u.length - 2 = u.length - 3 + 1 by omega]
          exact Nat.mul_le_mul hfilt_le (Nat.succ_le_succ hfilt_le)
      omega
    set p := (densityGreedyLoopM (fun T => SumQuery.liftInl (G := WeightQuery α β) (.value T))
      w B filt.length S₀ v₀ (modularSum w S₀) filt).eval oracle
    split_ifs
    · have hrec := ih p.1 p.2 hSs'
      simp only [List.length_cons, Nat.succ_mul]; omega
    · have hrec := ih best bestVal hSs'
      simp only [List.length_cons, Nat.succ_mul]; omega

/-- **Exact item-weight query count for `knapsackGreedyQuery`**: every distinct ground element's
weight is read once (`xs.toFinset.card`). -/
theorem countInr_knapsackGreedyQuery_eq (xs : List α) (B : β) :
    SumQuery.countInr oracle (knapsackGreedyQuery xs B) = xs.toFinset.card := by
  unfold knapsackGreedyQuery knapsackGreedyM
  simp only [SumQuery.countInr_bind, countInr_readWeightsM, List.length_eraseDups]
  cases xs.eraseDups.filter (fun x =>
      (FreeM.eval oracle (readWeightsM (fun y => SumQuery.liftInr (.weight y)) xs.eraseDups)) x ≤ B)
  · simp
  · simp [countInr_scanBestSetM, countInr_densityGreedyLoopM]

/-- **Exact value-oracle query count for `knapsackGreedyQuery`** (original bound in the `FreeM`
query model for the oracle transcription of [KhullerMossNaor1999] Algorithm 1, which the paper
states in the explicit set-coverage model): with `m` distinct feasible candidates (`w x ≤ B`),
`knapsackGreedyQuery xs B` makes `0` value queries when `m = 0` and `(m + 1) * (m + 2) / 2` value
queries when `m ≥ 1`. -/
theorem two_mul_countInl_knapsackGreedyQuery_eq (xs : List α) (B : β) :
    let m := (xs.eraseDups.filter (fun x => oracle (.inr (.weight x)) ≤ B)).length
    2 * SumQuery.countInl oracle (knapsackGreedyQuery xs B) =
      if m = 0 then 0 else (m + 1) * (m + 2) := by
  unfold knapsackGreedyQuery knapsackGreedyM
  simp only [SumQuery.countInl_bind, countInl_readWeightsM, zero_add, eval_readWeightsM]
  have hfilt : xs.eraseDups.filter
      (fun x => readWeights (fun y => oracle (.inr (.weight y))) xs.eraseDups x ≤ B) =
      xs.eraseDups.filter (fun x => oracle (.inr (.weight x)) ≤ B) :=
    List.filter_congr fun x hx => by rw [readWeights_eq_of_mem _ hx]
  rw [hfilt]
  cases h : xs.eraseDups.filter (fun x => oracle (.inr (.weight x)) ≤ B) with
  | nil => simp
  | cons c₀ cs =>
    simp only [SumQuery.countInl_bind, SumQuery.countInl_liftInl, countInl_scanBestSetM,
      List.length_map, List.length_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      SumQuery.countInl_pure, add_zero]
    have hnodup : (c₀ :: cs).Nodup := h ▸ (List.nodup_eraseDups xs).filter _
    have hloop := two_mul_countInl_densityGreedyLoopM oracle
      (readWeights (fun y => oracle (.inr (.weight y))) xs.eraseDups) B (c₀ :: cs).length ∅
      (FreeM.eval oracle (SumQuery.liftInl (.value ∅))) 0 (c₀ :: cs) rfl hnodup
    simp only [List.length_cons] at hloop
    nlinarith

/-- Quadratic value-oracle query bound for `knapsackGreedyQuery`: at most `n * (n + 2)` value
queries where `n = xs.toFinset.card`. -/
theorem countInl_knapsackGreedyQuery_le (xs : List α) (B : β) :
    SumQuery.countInl oracle (knapsackGreedyQuery xs B) ≤
      xs.toFinset.card * (xs.toFinset.card + 2) := by
  have heq := two_mul_countInl_knapsackGreedyQuery_eq oracle xs B
  dsimp only at heq
  set m := (xs.eraseDups.filter (fun x => oracle (.inr (.weight x)) ≤ B)).length
  have hm_le : m ≤ xs.toFinset.card :=
    (List.length_filter_le _ _).trans (List.length_eraseDups xs).le
  split_ifs at heq with hm0
  · omega
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have h1 : (m + 1) * (m + 2) ≤ 2 * (m * (m + 2)) := by nlinarith
    have h2 : m * (m + 2) ≤ xs.toFinset.card * (xs.toFinset.card + 2) :=
      Nat.mul_le_mul hm_le (Nat.add_le_add_right hm_le 2)
    omega

/-- Uniform `Cslib.Query.UpperBound`: `knapsackGreedyQuery · B` makes at most `n * (n + 3)` total
value and weight queries on ground lists of length at most `n`. -/
theorem knapsackGreedyQuery_upperBound (B : β) :
    UpperBound (fun xs : List α => knapsackGreedyQuery (β := β) xs B) List.length
      (fun n => n * (n + 3)) :=
  UpperBound.of_pointwise
    (fun _ _ h => Nat.mul_le_mul h (Nat.add_le_add_right h 3))
    fun oracle xs => by
      rw [← SumQuery.countInl_add_countInr]
      have h1 := countInl_knapsackGreedyQuery_le oracle xs B
      have h2 := countInr_knapsackGreedyQuery_eq oracle xs B
      have hcard := List.toFinset_card_le xs
      nlinarith

/-- **Exact item-weight query count for `sviridenkoGreedyQuery`**: every distinct ground element's
weight is read once (`xs.toFinset.card`). -/
theorem countInr_sviridenkoGreedyQuery_eq (xs : List α) (B : β) :
    SumQuery.countInr oracle (sviridenkoGreedyQuery xs B) = xs.toFinset.card := by
  unfold sviridenkoGreedyQuery sviridenkoGreedyM
  simp only [SumQuery.countInr_bind, countInr_readWeightsM, List.length_eraseDups]
  split_ifs
  · simp
  · simp [countInr_scanBestSetM, countInr_scanTripleSeedsM]

/-- **Polynomial `O(n⁵)` value-oracle query bound for `sviridenkoGreedyQuery`** ([Sviridenko2004],
Abstract p. 41, §1 p. 42, "O(n⁵) function value computations"): against every value and weight
oracle, `sviridenkoGreedyQuery xs B` makes at most `n ^ 5 + n` value queries
(`n = xs.toFinset.card`), separated from the exact `n` weight queries (no Word-RAM/TM bound is
claimed). -/
theorem countInl_sviridenkoGreedyQuery_le (xs : List α) (B : β) :
    SumQuery.countInl oracle (sviridenkoGreedyQuery xs B) ≤
      xs.toFinset.card ^ 5 + xs.toFinset.card := by
  unfold sviridenkoGreedyQuery sviridenkoGreedyM
  simp only [SumQuery.countInl_bind, countInl_readWeightsM, zero_add]
  set u := xs.eraseDups
  set n := xs.toFinset.card
  have hu_len : u.length = n := List.length_eraseDups xs
  have hu_nodup : u.Nodup := List.nodup_eraseDups xs
  split_ifs with hempty
  · simp
  · simp only [SumQuery.countInl_bind, SumQuery.countInl_liftInl, countInl_scanBestSetM,
      SumQuery.countInl_pure, add_zero]
    set w := FreeM.eval oracle (readWeightsM (fun x => SumQuery.liftInr (.weight x)) u)
    set small := ((u.sublistsLen 1).map List.toFinset ++
      (u.sublistsLen 2).map List.toFinset).filter (fun S => modularSum w S ≤ B)
    set triples := ((u.sublistsLen 3).map List.toFinset).filter (fun S => modularSum w S ≤ B)
    have hsmall_le : small.length ≤ n.choose 1 + n.choose 2 :=
      (List.length_filter_le _ _).trans
        (by simp [List.length_append, List.length_map, List.length_sublistsLen, hu_len])
    have htriples_le : triples.length ≤ n.choose 3 :=
      (List.length_filter_le _ _).trans
        (by simp [List.length_map, List.length_sublistsLen, hu_len])
    set best1 := (scanBestSetM (fun T => SumQuery.liftInl (G := WeightQuery α β) (.value T)) ∅
      (FreeM.eval oracle (SumQuery.liftInl (.value ∅))) small).eval oracle
    have hscan_le := countInl_scanTripleSeedsM_le oracle w B hu_nodup best1.1 best1.2 triples
      fun S₀ hS₀ => ⟨subset_of_mem_sublistsLen_toFinset (List.mem_filter.mp hS₀).1,
        card_of_mem_sublistsLen_toFinset hu_nodup (List.mem_filter.mp hS₀).1⟩
    rw [hu_len] at hscan_le
    rcases lt_or_ge n 3 with hn3 | hn3
    · have htriples0 : triples.length = 0 :=
        Nat.le_zero.mp (htriples_le.trans (Nat.choose_eq_zero_of_lt hn3).le)
      have hscan0 : SumQuery.countInl oracle
          (scanTripleSeedsM (fun T => SumQuery.liftInl (G := WeightQuery α β) (.value T))
            w B u best1.1 best1.2 triples) = 0 :=
        Nat.le_zero.mp (by simpa [htriples0] using hscan_le)
      rcases Nat.le_succ_iff.mp (Nat.lt_succ_iff.mp hn3) with hle1 | h2
      · rcases Nat.le_succ_iff.mp hle1 with h0 | h1
        · have hu_nil : u = [] := List.eq_nil_of_length_eq_zero (hu_len.trans (Nat.le_zero.mp h0))
          exfalso
          have : small.isEmpty && triples.isEmpty := by
            simp [small, triples, hu_nil, List.sublistsLen, List.sublistsLenAux]
          exact hempty this
        · rw [h1] at hsmall_le ⊢
          have hs1 : small.length ≤ 1 := by simpa using hsmall_le
          rw [hscan0]
          norm_num
          omega
      · rw [h2] at hsmall_le ⊢
        have hs2 : small.length ≤ 3 := by simpa using hsmall_le
        rw [hscan0]
        norm_num
        omega
    · have hpoly := sviridenko_poly_bound hn3 hsmall_le htriples_le
      omega

/-- Uniform `Cslib.Query.UpperBound`: `sviridenkoGreedyQuery · B` makes at most `n ^ 5 + 2 * n`
total value and weight queries on ground lists of length at most `n`. -/
theorem sviridenkoGreedyQuery_upperBound (B : β) :
    UpperBound (fun xs : List α => sviridenkoGreedyQuery (β := β) xs B) List.length
      (fun n => n ^ 5 + 2 * n) :=
  UpperBound.of_pointwise
    (fun _ _ h => Nat.add_le_add (Nat.pow_le_pow_left h 5) (Nat.mul_le_mul_left 2 h))
    fun oracle xs => by
      rw [← SumQuery.countInl_add_countInr]
      have h1 := countInl_sviridenkoGreedyQuery_le oracle xs B
      have h2 := countInr_sviridenkoGreedyQuery_eq oracle xs B
      have hcard := List.toFinset_card_le xs
      have hpow := Nat.pow_le_pow_left hcard 5
      omega

end QueryAnalysis

end Cslib.Query
