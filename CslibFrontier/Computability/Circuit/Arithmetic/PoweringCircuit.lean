/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuit
public import Mathlib.Data.Fin.Tuple.Sort

import Mathlib.Data.List.MinMax

/-!
# Unlayered unbounded-fan-in powering algebraic circuits

This module defines `Cslib.Circuits.Arithmetic.PoweringCircuit`, an unlayered unbounded-fan-in
powering algebraic DAG over a coefficient type `R` and arbitrary variable index type `σ`.

Each node `k : Fin C.numNodes` carries a `PoweringGate R σ k.val` whose wires refer strictly to
earlier nodes `Fin k.val`:

* `.const val`: scalar constant `val : R`;
* `.var x`: input variable `x : σ`;
* `.sum constTerm wires`: affine linear combination `constTerm + ∑ (j, c) ∈ wires, c * val(j)`;
* `.prodPow scale wires`: scaled powering product `scale * ∏ (j, e) ∈ wires, val(j) ^ e`.

This representation unifies standard unbounded-fan-in `Σ`/`Π` circuits (as in
[LimayeSrinivasanTavenas2021]) with powering gates (`x ^ e`), arbitrary variable types `σ`,
ring base change (`mapRing`), variable renaming (`renameVars`), simultaneous specialization
(`assignVars`), topological compilation from rank-acyclic DAGs (`ofAcyclic`), and an exact bridge
from `SPCircuit` (`ofSPCircuit`).

## Main definitions

* `Cslib.Circuits.Arithmetic.PoweringGate`: constant, variable, affine sum, and scaled powering
  product gates referencing strictly earlier nodes `Fin idx`.
* `Cslib.Circuits.Arithmetic.PoweringCircuit`: topologically ordered unlayered powering DAG with a
  designated output node.
* `PoweringCircuit.evalNodeWith`, `PoweringCircuit.evalNode`, `PoweringCircuit.eval`,
  `PoweringCircuit.evalAtNode`, `PoweringCircuit.evalAt`: formal `MvPolynomial` semantics,
  generic semiring evaluation, and pointwise evaluation.
* `PoweringCircuit.internalGateCount`, `PoweringCircuit.nonSumGateCount`,
  `PoweringCircuit.nonAddSize`, `PoweringCircuit.wireCount`, `PoweringCircuit.altFanIn`,
  `PoweringCircuit.nodeDepth`, `PoweringCircuit.depth`, `PoweringCircuit.nodeProdDepth`,
  `PoweringCircuit.prodDepth`, `PoweringCircuit.nodeAltDepth`, `PoweringCircuit.altDepth`,
  `PoweringCircuit.nodeDegreeBound`, `PoweringCircuit.totalDegreeBound`: structural measures.
* `PoweringCircuit.IsStandardSumProd`, `PoweringCircuit.IsStrictAlt`,
  `PoweringCircuit.HasPosExponents`, `PoweringCircuit.IsSimple`: structural predicates.
* `PoweringCircuit.constCircuit`, `PoweringCircuit.varCircuit`, `PoweringCircuit.mapRing`,
  `PoweringCircuit.renameVars`, `PoweringCircuit.assignVars`, `PoweringCircuit.ofAcyclic`,
  `PoweringCircuit.ofSPCircuit`: constructors, transformations, and bridges.

## Main results

* `PoweringCircuit.eval₂_eval`, `PoweringCircuit.aeval_eval`, `PoweringCircuit.eval_eval`:
  evaluating the formal polynomial in any commutative semiring or `R`-algebra agrees with circuit
  evaluation.
* `PoweringCircuit.prodDepth_le_depth`, `PoweringCircuit.altDepth_le_depth`,
  `PoweringCircuit.altDepth_le_two_mul_prodDepth_add_one`,
  `PoweringCircuit.altDepth_eq_depth_of_isStrictAlt`: depth-hierarchy relations.
* `PoweringCircuit.totalDegree_eval_le`, `PoweringCircuit.totalDegreeBound_le_pow_prodDepth`,
  `PoweringCircuit.totalDegree_eval_le_pow_prodDepth`: syntactic and product-depth total-degree
  bounds.
* `PoweringCircuit.eval_mapRing`, `PoweringCircuit.eval_renameVars`,
  `PoweringCircuit.eval_assignVars`: exact base-change, renaming, and specialization laws with
  structural measure preservation.
* `PoweringCircuit.eval_ofAcyclic_of_forall`, `PoweringCircuit.evalNode_ofAcyclic_eq`: exact
  topological-sort compilation of arbitrary rank-acyclic DAGs.
* `PoweringCircuit.eval_ofSPCircuit`, `PoweringCircuit.prodDepth_ofSPCircuit`,
  `PoweringCircuit.depth_ofSPCircuit_le`, `PoweringCircuit.isStandardSumProd_ofSPCircuit`:
  exact bridge from `SPCircuit`.

## References

* [N. Limaye, S. Srinivasan, S. Tavenas, *Superpolynomial lower bounds against low-depth algebraic
  circuits*][LimayeSrinivasanTavenas2021], ECCC TR21-081 revision 1, §1
-/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial

universe u v w u' v'

/-- Node in an unlayered unbounded-fan-in powering algebraic DAG over `R` in variables `σ`,
referencing strictly earlier nodes indexed by `Fin idx`. -/
inductive PoweringGate (R : Type u) (σ : Type v) (idx : ℕ) : Type (max u v)
  /-- A constant scalar node `val : R`. -/
  | const (val : R)
  /-- An input variable node `x : σ`. -/
  | var (x : σ)
  /-- An affine sum gate computing `constTerm + ∑ (j, c) ∈ wires, c * val(j)`. -/
  | sum (constTerm : R) (wires : List (Fin idx × R))
  /-- A scaled powering-product gate computing `scale * ∏ (j, e) ∈ wires, val(j) ^ e`. -/
  | prodPow (scale : R) (wires : List (Fin idx × ℕ))

/-- Topologically ordered unlayered unbounded-fan-in powering DAG circuit over `R[σ]`. -/
structure PoweringCircuit (R : Type u) (σ : Type v) : Type (max u v) where
  /-- Total number of nodes (constants, variables, sum gates, and product/powering gates). -/
  numNodes : ℕ
  /-- Gate specification at each node `k : Fin numNodes`, referencing only strictly earlier nodes
  in `Fin k.val`. -/
  gates : (k : Fin numNodes) → PoweringGate R σ k.val
  /-- Designated output node. -/
  output : Fin numNodes

/-! ### Gate-level helpers and semantics -/

namespace PoweringGate

variable {R : Type u} {S : Type u'} {σ : Type v} {τ : Type v'} {idx : ℕ}

/-- Whether a gate is an internal operation node (`.sum` or `.prodPow`), as opposed to a leaf
(`.const` or `.var`). -/
def isInternal : PoweringGate R σ idx → Bool
  | .const _ | .var _ => false
  | .sum _ _ | .prodPow _ _ => true

/-- Whether a gate is a `.sum` gate. -/
def isSum : PoweringGate R σ idx → Bool
  | .sum _ _ => true
  | .const _ | .var _ | .prodPow _ _ => false

/-- Whether a gate is a `.prodPow` gate. -/
def isProdPow : PoweringGate R σ idx → Bool
  | .prodPow _ _ => true
  | .const _ | .var _ | .sum _ _ => false

/-- The list of strictly earlier node indices read by a gate. -/
def wireTargets : PoweringGate R σ idx → List (Fin idx)
  | .const _ | .var _ => []
  | .sum _ wires => wires.map Prod.fst
  | .prodPow _ wires => wires.map Prod.fst

/-- The number of incoming wires read by a gate. -/
def wireCount : PoweringGate R σ idx → ℕ
  | .const _ | .var _ => 0
  | .sum _ wires => wires.length
  | .prodPow _ wires => wires.length

/-- The effective fan-in of a gate: `0` for leaves, wire count for `.sum`, and the maximum of wire
count and total exponent sum for `.prodPow`. -/
def effFanIn : PoweringGate R σ idx → ℕ
  | .const _ | .var _ => 0
  | .sum _ wires => wires.length
  | .prodPow _ wires => max wires.length (wires.map Prod.snd).sum

@[simp] theorem isInternal_const (c : R) :
    (const (σ := σ) (idx := idx) c).isInternal = false := by rfl

@[simp] theorem isInternal_var (x : σ) :
    (var (R := R) (idx := idx) x).isInternal = false := by rfl

@[simp] theorem isInternal_sum (c : R) (wires : List (Fin idx × R)) :
    (sum (σ := σ) c wires).isInternal = true := by rfl

@[simp] theorem isInternal_prodPow (s : R) (wires : List (Fin idx × ℕ)) :
    (prodPow (σ := σ) s wires).isInternal = true := by rfl

@[simp] theorem isSum_const (c : R) :
    (const (σ := σ) (idx := idx) c).isSum = false := by rfl

@[simp] theorem isSum_var (x : σ) :
    (var (R := R) (idx := idx) x).isSum = false := by rfl

@[simp] theorem isSum_sum (c : R) (wires : List (Fin idx × R)) :
    (sum (σ := σ) c wires).isSum = true := by rfl

@[simp] theorem isSum_prodPow (s : R) (wires : List (Fin idx × ℕ)) :
    (prodPow (σ := σ) s wires).isSum = false := by rfl

@[simp] theorem isProdPow_const (c : R) :
    (const (σ := σ) (idx := idx) c).isProdPow = false := by rfl

@[simp] theorem isProdPow_var (x : σ) :
    (var (R := R) (idx := idx) x).isProdPow = false := by rfl

@[simp] theorem isProdPow_sum (c : R) (wires : List (Fin idx × R)) :
    (sum (σ := σ) c wires).isProdPow = false := by rfl

@[simp] theorem isProdPow_prodPow (s : R) (wires : List (Fin idx × ℕ)) :
    (prodPow (σ := σ) s wires).isProdPow = true := by rfl

@[simp] theorem wireTargets_const (c : R) :
    (const (σ := σ) (idx := idx) c).wireTargets = [] := by rfl

@[simp] theorem wireTargets_var (x : σ) :
    (var (R := R) (idx := idx) x).wireTargets = [] := by rfl

@[simp] theorem wireTargets_sum (c : R) (wires : List (Fin idx × R)) :
    (sum (σ := σ) c wires).wireTargets = wires.map Prod.fst := by rfl

@[simp] theorem wireTargets_prodPow (s : R) (wires : List (Fin idx × ℕ)) :
    (prodPow (σ := σ) s wires).wireTargets = wires.map Prod.fst := by rfl

@[simp] theorem wireCount_const (c : R) :
    (const (σ := σ) (idx := idx) c).wireCount = 0 := by rfl

@[simp] theorem wireCount_var (x : σ) :
    (var (R := R) (idx := idx) x).wireCount = 0 := by rfl

@[simp] theorem wireCount_sum (c : R) (wires : List (Fin idx × R)) :
    (sum (σ := σ) c wires).wireCount = wires.length := by rfl

@[simp] theorem wireCount_prodPow (s : R) (wires : List (Fin idx × ℕ)) :
    (prodPow (σ := σ) s wires).wireCount = wires.length := by rfl

@[simp] theorem length_wireTargets (g : PoweringGate R σ idx) :
    g.wireTargets.length = g.wireCount := by
  cases g <;> simp

@[simp] theorem effFanIn_const (c : R) :
    (const (σ := σ) (idx := idx) c).effFanIn = 0 := by rfl

@[simp] theorem effFanIn_var (x : σ) :
    (var (R := R) (idx := idx) x).effFanIn = 0 := by rfl

@[simp] theorem effFanIn_sum (c : R) (wires : List (Fin idx × R)) :
    (sum (σ := σ) c wires).effFanIn = wires.length := by rfl

@[simp] theorem effFanIn_prodPow (s : R) (wires : List (Fin idx × ℕ)) :
    (prodPow (σ := σ) s wires).effFanIn = max wires.length (wires.map Prod.snd).sum := by rfl

/-- The wire count of any gate is bounded by its effective fan-in. -/
theorem wireCount_le_effFanIn (g : PoweringGate R σ idx) : g.wireCount ≤ g.effFanIn := by
  cases g with
  | const _ | var _ | sum _ _ => exact le_rfl
  | prodPow _ _ => exact le_max_left _ _

/-- Evaluate a `PoweringGate` in a commutative semiring `A` given interpretations of constants
`constMap : R → A`, variables `varMap : σ → A`, and earlier nodes `val : Fin idx → A`. -/
def evalWith {A : Type w} [CommSemiring A] (constMap : R → A) (varMap : σ → A)
    (val : Fin idx → A) : PoweringGate R σ idx → A
  | .const c => constMap c
  | .var x => varMap x
  | .sum c wires => constMap c + (wires.map fun p => constMap p.snd * val p.fst).sum
  | .prodPow s wires => constMap s * (wires.map fun p => val p.fst ^ p.snd).prod

@[simp] theorem evalWith_const {A : Type w} [CommSemiring A] (constMap : R → A) (varMap : σ → A)
    (val : Fin idx → A) (c : R) :
    (const (σ := σ) c).evalWith constMap varMap val = constMap c := by rfl

@[simp] theorem evalWith_var {A : Type w} [CommSemiring A] (constMap : R → A) (varMap : σ → A)
    (val : Fin idx → A) (x : σ) :
    (var (R := R) x).evalWith constMap varMap val = varMap x := by rfl

@[simp] theorem evalWith_sum {A : Type w} [CommSemiring A] (constMap : R → A) (varMap : σ → A)
    (val : Fin idx → A) (c : R) (wires : List (Fin idx × R)) :
    (sum (σ := σ) c wires).evalWith constMap varMap val =
      constMap c + (wires.map fun p => constMap p.snd * val p.fst).sum := by rfl

@[simp] theorem evalWith_prodPow {A : Type w} [CommSemiring A] (constMap : R → A) (varMap : σ → A)
    (val : Fin idx → A) (s : R) (wires : List (Fin idx × ℕ)) :
    (prodPow (σ := σ) s wires).evalWith constMap varMap val =
      constMap s * (wires.map fun p => val p.fst ^ p.snd).prod := by rfl

/-- Evaluating a gate commutes with every semiring homomorphism. -/
theorem map_evalWith {A B : Type*} [CommSemiring A] [CommSemiring B] (ψ : A →+* B)
    (constMap : R → A) (varMap : σ → A) (val : Fin idx → A) (g : PoweringGate R σ idx) :
    ψ (g.evalWith constMap varMap val) =
      g.evalWith (ψ ∘ constMap) (ψ ∘ varMap) (ψ ∘ val) := by
  cases g with
  | const c => rfl
  | var x => rfl
  | sum c wires =>
    simp only [evalWith_sum, map_add, map_list_sum, List.map_map, Function.comp_def, map_mul]
  | prodPow s wires =>
    simp only [evalWith_prodPow, map_mul, map_list_prod, List.map_map, Function.comp_def, map_pow]

/-- Apply a coefficient map `φ : R → S` to all constants and sum-edge weights in a gate. -/
def mapRing (φ : R → S) : PoweringGate R σ idx → PoweringGate S σ idx
  | .const c => .const (φ c)
  | .var x => .var x
  | .sum c wires => .sum (φ c) (wires.map fun p => (p.fst, φ p.snd))
  | .prodPow s wires => .prodPow (φ s) wires

@[simp] theorem mapRing_const (φ : R → S) (c : R) :
    (const (σ := σ) (idx := idx) c).mapRing φ = const (φ c) := by rfl

@[simp] theorem mapRing_var (φ : R → S) (x : σ) :
    (var (R := R) (idx := idx) x).mapRing φ = var x := by rfl

@[simp] theorem mapRing_sum (φ : R → S) (c : R) (wires : List (Fin idx × R)) :
    (sum (σ := σ) c wires).mapRing φ = sum (φ c) (wires.map fun p => (p.fst, φ p.snd)) := by rfl

@[simp] theorem mapRing_prodPow (φ : R → S) (s : R) (wires : List (Fin idx × ℕ)) :
    (prodPow (σ := σ) s wires).mapRing φ = prodPow (φ s) wires := by rfl

@[simp] theorem isInternal_mapRing (φ : R → S) (g : PoweringGate R σ idx) :
    (g.mapRing φ).isInternal = g.isInternal := by
  cases g <;> rfl

@[simp] theorem isSum_mapRing (φ : R → S) (g : PoweringGate R σ idx) :
    (g.mapRing φ).isSum = g.isSum := by
  cases g <;> rfl

@[simp] theorem isProdPow_mapRing (φ : R → S) (g : PoweringGate R σ idx) :
    (g.mapRing φ).isProdPow = g.isProdPow := by
  cases g <;> rfl

@[simp] theorem wireTargets_mapRing (φ : R → S) (g : PoweringGate R σ idx) :
    (g.mapRing φ).wireTargets = g.wireTargets := by
  cases g <;> simp [mapRing, List.map_map, Function.comp_def]

@[simp] theorem wireCount_mapRing (φ : R → S) (g : PoweringGate R σ idx) :
    (g.mapRing φ).wireCount = g.wireCount := by
  cases g <;> simp [mapRing]

@[simp] theorem effFanIn_mapRing (φ : R → S) (g : PoweringGate R σ idx) :
    (g.mapRing φ).effFanIn = g.effFanIn := by
  cases g <;> simp [mapRing]

@[simp] theorem evalWith_mapRing {A : Type w} [CommSemiring A] (φ : R → S) (constMap : S → A)
    (varMap : σ → A) (val : Fin idx → A) (g : PoweringGate R σ idx) :
    (g.mapRing φ).evalWith constMap varMap val = g.evalWith (constMap ∘ φ) varMap val := by
  cases g <;> simp [mapRing, List.map_map, Function.comp_def]

theorem mapRing_eq_sum_iff {φ : R → S} {g : PoweringGate R σ idx} {c : S}
    {wires : List (Fin idx × S)} :
    g.mapRing φ = .sum c wires ↔
      ∃ c₀ wires₀, g = .sum c₀ wires₀ ∧ φ c₀ = c ∧
        wires₀.map (fun p => (p.fst, φ p.snd)) = wires := by
  cases g with
  | const _ | var _ | prodPow _ _ => simp [mapRing]
  | sum c₀ wires₀ =>
    constructor
    · intro h
      rw [mapRing_sum, PoweringGate.sum.injEq] at h
      exact ⟨c₀, wires₀, rfl, h.left, h.right⟩
    · rintro ⟨_, _, h, h₁, h₂⟩
      cases h
      rw [mapRing_sum, h₁, h₂]

theorem mapRing_eq_prodPow_iff {φ : R → S} {g : PoweringGate R σ idx} {s : S}
    {wires : List (Fin idx × ℕ)} :
    g.mapRing φ = .prodPow s wires ↔ ∃ s₀, g = .prodPow s₀ wires ∧ φ s₀ = s := by
  cases g with
  | const _ | var _ | sum _ _ => simp [mapRing]
  | prodPow s₀ wires₀ =>
    constructor
    · intro h
      rw [mapRing_prodPow, PoweringGate.prodPow.injEq] at h
      exact ⟨s₀, h.right ▸ rfl, h.left⟩
    · rintro ⟨_, h, h₁⟩
      cases h
      rw [mapRing_prodPow, h₁]

/-- Rename input variables in a gate along `f : σ → τ`. -/
def renameVars (f : σ → τ) : PoweringGate R σ idx → PoweringGate R τ idx
  | .const c => .const c
  | .var x => .var (f x)
  | .sum c wires => .sum c wires
  | .prodPow s wires => .prodPow s wires

@[simp] theorem renameVars_const (f : σ → τ) (c : R) :
    (const (σ := σ) (idx := idx) c).renameVars f = const c := by rfl

@[simp] theorem renameVars_var (f : σ → τ) (x : σ) :
    (var (R := R) (idx := idx) x).renameVars f = var (f x) := by rfl

@[simp] theorem renameVars_sum (f : σ → τ) (c : R) (wires : List (Fin idx × R)) :
    (sum (σ := σ) c wires).renameVars f = sum c wires := by rfl

@[simp] theorem renameVars_prodPow (f : σ → τ) (s : R) (wires : List (Fin idx × ℕ)) :
    (prodPow (σ := σ) s wires).renameVars f = prodPow s wires := by rfl

@[simp] theorem isInternal_renameVars (f : σ → τ) (g : PoweringGate R σ idx) :
    (g.renameVars f).isInternal = g.isInternal := by
  cases g <;> rfl

@[simp] theorem isSum_renameVars (f : σ → τ) (g : PoweringGate R σ idx) :
    (g.renameVars f).isSum = g.isSum := by
  cases g <;> rfl

@[simp] theorem isProdPow_renameVars (f : σ → τ) (g : PoweringGate R σ idx) :
    (g.renameVars f).isProdPow = g.isProdPow := by
  cases g <;> rfl

@[simp] theorem wireTargets_renameVars (f : σ → τ) (g : PoweringGate R σ idx) :
    (g.renameVars f).wireTargets = g.wireTargets := by
  cases g <;> rfl

@[simp] theorem wireCount_renameVars (f : σ → τ) (g : PoweringGate R σ idx) :
    (g.renameVars f).wireCount = g.wireCount := by
  cases g <;> rfl

@[simp] theorem effFanIn_renameVars (f : σ → τ) (g : PoweringGate R σ idx) :
    (g.renameVars f).effFanIn = g.effFanIn := by
  cases g <;> rfl

@[simp] theorem evalWith_renameVars {A : Type w} [CommSemiring A] (f : σ → τ) (constMap : R → A)
    (varMap : τ → A) (val : Fin idx → A) (g : PoweringGate R σ idx) :
    (g.renameVars f).evalWith constMap varMap val = g.evalWith constMap (varMap ∘ f) val := by
  cases g <;> rfl

@[simp] theorem renameVars_eq_sum_iff {f : σ → τ} {g : PoweringGate R σ idx} {c : R}
    {wires : List (Fin idx × R)} :
    g.renameVars f = .sum c wires ↔ g = .sum c wires := by
  cases g <;> simp [renameVars]

@[simp] theorem renameVars_eq_prodPow_iff {f : σ → τ} {g : PoweringGate R σ idx} {s : R}
    {wires : List (Fin idx × ℕ)} :
    g.renameVars f = .prodPow s wires ↔ g = .prodPow s wires := by
  cases g <;> simp [renameVars]

/-- Simultaneously specialize variables to constants in `R` (`Sum.inl`) or renamed variables in
`τ` (`Sum.inr`). -/
def assignVars (h : σ → R ⊕ τ) : PoweringGate R σ idx → PoweringGate R τ idx
  | .const c => .const c
  | .var x =>
    match h x with
    | .inl c => .const c
    | .inr y => .var y
  | .sum c wires => .sum c wires
  | .prodPow s wires => .prodPow s wires

@[simp] theorem assignVars_const (h : σ → R ⊕ τ) (c : R) :
    (const (σ := σ) (idx := idx) c).assignVars h = const c := by rfl

@[simp] theorem assignVars_var_inl {h : σ → R ⊕ τ} {x : σ} {c : R} (hx : h x = .inl c) :
    (var (R := R) (idx := idx) x).assignVars h = const c := by
  simp [assignVars, hx]

@[simp] theorem assignVars_var_inr {h : σ → R ⊕ τ} {x : σ} {y : τ} (hx : h x = .inr y) :
    (var (R := R) (idx := idx) x).assignVars h = var y := by
  simp [assignVars, hx]

@[simp] theorem assignVars_sum (h : σ → R ⊕ τ) (c : R) (wires : List (Fin idx × R)) :
    (sum (σ := σ) c wires).assignVars h = sum c wires := by rfl

@[simp] theorem assignVars_prodPow (h : σ → R ⊕ τ) (s : R) (wires : List (Fin idx × ℕ)) :
    (prodPow (σ := σ) s wires).assignVars h = prodPow s wires := by rfl

@[simp] theorem isInternal_assignVars (h : σ → R ⊕ τ) (g : PoweringGate R σ idx) :
    (g.assignVars h).isInternal = g.isInternal := by
  cases g with
  | var x => cases hx : h x <;> simp [assignVars, hx]
  | const _ | sum _ _ | prodPow _ _ => rfl

@[simp] theorem isSum_assignVars (h : σ → R ⊕ τ) (g : PoweringGate R σ idx) :
    (g.assignVars h).isSum = g.isSum := by
  cases g with
  | var x => cases hx : h x <;> simp [assignVars, hx]
  | const _ | sum _ _ | prodPow _ _ => rfl

@[simp] theorem isProdPow_assignVars (h : σ → R ⊕ τ) (g : PoweringGate R σ idx) :
    (g.assignVars h).isProdPow = g.isProdPow := by
  cases g with
  | var x => cases hx : h x <;> simp [assignVars, hx]
  | const _ | sum _ _ | prodPow _ _ => rfl

@[simp] theorem wireTargets_assignVars (h : σ → R ⊕ τ) (g : PoweringGate R σ idx) :
    (g.assignVars h).wireTargets = g.wireTargets := by
  cases g with
  | var x => cases hx : h x <;> simp [assignVars, hx]
  | const _ | sum _ _ | prodPow _ _ => rfl

@[simp] theorem wireCount_assignVars (h : σ → R ⊕ τ) (g : PoweringGate R σ idx) :
    (g.assignVars h).wireCount = g.wireCount := by
  cases g with
  | var x => cases hx : h x <;> simp [assignVars, hx]
  | const _ | sum _ _ | prodPow _ _ => rfl

@[simp] theorem effFanIn_assignVars (h : σ → R ⊕ τ) (g : PoweringGate R σ idx) :
    (g.assignVars h).effFanIn = g.effFanIn := by
  cases g with
  | var x => cases hx : h x <;> simp [assignVars, hx]
  | const _ | sum _ _ | prodPow _ _ => rfl

@[simp] theorem evalWith_assignVars {A : Type w} [CommSemiring A] (h : σ → R ⊕ τ)
    (constMap : R → A) (varMap : τ → A) (val : Fin idx → A) (g : PoweringGate R σ idx) :
    (g.assignVars h).evalWith constMap varMap val =
      g.evalWith constMap (Sum.elim constMap varMap ∘ h) val := by
  cases g with
  | var x => cases hx : h x <;> simp [assignVars, hx]
  | const _ | sum _ _ | prodPow _ _ => rfl

@[simp] theorem assignVars_eq_sum_iff {h : σ → R ⊕ τ} {g : PoweringGate R σ idx} {c : R}
    {wires : List (Fin idx × R)} :
    g.assignVars h = .sum c wires ↔ g = .sum c wires := by
  cases g with
  | var x => cases hx : h x <;> simp [assignVars, hx]
  | const _ | sum _ _ | prodPow _ _ => simp [assignVars]

@[simp] theorem assignVars_eq_prodPow_iff {h : σ → R ⊕ τ} {g : PoweringGate R σ idx} {s : R}
    {wires : List (Fin idx × ℕ)} :
    g.assignVars h = .prodPow s wires ↔ g = .prodPow s wires := by
  cases g with
  | var x => cases hx : h x <;> simp [assignVars, hx]
  | const _ | sum _ _ | prodPow _ _ => simp [assignVars]

/-- Reindex wire targets of a gate from `Fin m` into `Fin idx` along `f : Fin m → Fin m`, given
that every target occurring in the gate maps strictly below `idx`. -/
@[expose] def reindex {m : ℕ} (f : Fin m → Fin m) (g : PoweringGate R σ m)
    (h : ∀ u ∈ g.wireTargets, (f u).val < idx) : PoweringGate R σ idx :=
  match g, h with
  | .const c, _ => .const c
  | .var x, _ => .var x
  | .sum c wires, h =>
    .sum c (wires.attach.map fun p =>
      ((⟨(f p.val.fst).val,
        h p.val.fst ((wireTargets_sum c wires).symm ▸ List.mem_map_of_mem p.property)⟩ : Fin idx),
        p.val.snd))
  | .prodPow s wires, h =>
    .prodPow s (wires.attach.map fun p =>
      ((⟨(f p.val.fst).val,
        h p.val.fst ((wireTargets_prodPow s wires).symm ▸ List.mem_map_of_mem p.property)⟩ :
          Fin idx),
        p.val.snd))

@[simp] theorem reindex_const {m : ℕ} (f : Fin m → Fin m) (c : R)
    (h : ∀ u ∈ (const (σ := σ) (idx := m) c).wireTargets, (f u).val < idx) :
    (const (σ := σ) (idx := m) c).reindex f h = const c := rfl

@[simp] theorem reindex_var {m : ℕ} (f : Fin m → Fin m) (x : σ)
    (h : ∀ u ∈ (var (R := R) (idx := m) x).wireTargets, (f u).val < idx) :
    (var (R := R) (idx := m) x).reindex f h = var x := rfl

@[simp] theorem reindex_sum {m : ℕ} (f : Fin m → Fin m) (c : R) (wires : List (Fin m × R))
    (h : ∀ u ∈ (sum (σ := σ) c wires).wireTargets, (f u).val < idx) :
    (sum (σ := σ) c wires).reindex f h =
      sum c (wires.attach.map fun p =>
        ((⟨(f p.val.fst).val,
          h p.val.fst
            ((wireTargets_sum c wires).symm ▸ List.mem_map_of_mem p.property)⟩ : Fin idx),
          p.val.snd)) := rfl

@[simp] theorem reindex_prodPow {m : ℕ} (f : Fin m → Fin m) (s : R) (wires : List (Fin m × ℕ))
    (h : ∀ u ∈ (prodPow (σ := σ) s wires).wireTargets, (f u).val < idx) :
    (prodPow (σ := σ) s wires).reindex f h =
      prodPow s (wires.attach.map fun p =>
        ((⟨(f p.val.fst).val,
          h p.val.fst
            ((wireTargets_prodPow s wires).symm ▸ List.mem_map_of_mem p.property)⟩ : Fin idx),
          p.val.snd)) := rfl

@[simp] theorem wireTargets_reindex {m : ℕ} (f : Fin m → Fin m) (g : PoweringGate R σ m)
    (h : ∀ u ∈ g.wireTargets, (f u).val < idx) :
    (g.reindex f h).wireTargets =
      g.wireTargets.attach.map fun u => (⟨(f u.val).val, h u.val u.property⟩ : Fin idx) := by
  cases g with
  | const _ | var _ => simp
  | sum c wires =>
    simp only [reindex_sum, wireTargets_sum, List.map_map, Function.comp_def]
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
    simp
  | prodPow s wires =>
    simp only [reindex_prodPow, wireTargets_prodPow, List.map_map, Function.comp_def]
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
    simp

@[simp] theorem isInternal_reindex {m : ℕ} (f : Fin m → Fin m) (g : PoweringGate R σ m)
    (h : ∀ u ∈ g.wireTargets, (f u).val < idx) :
    (g.reindex f h).isInternal = g.isInternal := by
  cases g <;> rfl

@[simp] theorem isSum_reindex {m : ℕ} (f : Fin m → Fin m) (g : PoweringGate R σ m)
    (h : ∀ u ∈ g.wireTargets, (f u).val < idx) :
    (g.reindex f h).isSum = g.isSum := by
  cases g <;> rfl

@[simp] theorem isProdPow_reindex {m : ℕ} (f : Fin m → Fin m) (g : PoweringGate R σ m)
    (h : ∀ u ∈ g.wireTargets, (f u).val < idx) :
    (g.reindex f h).isProdPow = g.isProdPow := by
  cases g <;> rfl

@[simp] theorem wireCount_reindex {m : ℕ} (f : Fin m → Fin m) (g : PoweringGate R σ m)
    (h : ∀ u ∈ g.wireTargets, (f u).val < idx) :
    (g.reindex f h).wireCount = g.wireCount := by
  cases g <;> simp [reindex]

@[simp] theorem effFanIn_reindex {m : ℕ} (f : Fin m → Fin m) (g : PoweringGate R σ m)
    (h : ∀ u ∈ g.wireTargets, (f u).val < idx) :
    (g.reindex f h).effFanIn = g.effFanIn := by
  cases g with
  | const _ | var _ => rfl
  | sum _ wires => simp [reindex]
  | prodPow s wires =>
    have hmap :
        (wires.attach.map fun p =>
          ((⟨(f p.val.fst).val, h p.val.fst (List.mem_map_of_mem p.property)⟩ : Fin idx),
            p.val.snd)).map Prod.snd = wires.map Prod.snd := by
      rw [List.map_map]
      simpa [Function.comp_def] using
        List.map_attach_eq_pmap (l := wires) (f := fun (p : {x // x ∈ wires}) => p.val.snd)
    simp [reindex, hmap]

/-- Reindexing wire targets preserves gate evaluation when the new valuation agrees with the old
valuation at every wire target. -/
theorem evalWith_reindex {A : Type w} [CommSemiring A] {m : ℕ} (f : Fin m → Fin m)
    (constMap : R → A) (varMap : σ → A) (g : PoweringGate R σ m)
    (h : ∀ u ∈ g.wireTargets, (f u).val < idx) (val : Fin idx → A) (val' : Fin m → A)
    (hval : ∀ (u : Fin m) (hu : u ∈ g.wireTargets), val ⟨(f u).val, h u hu⟩ = val' u) :
    (g.reindex f h).evalWith constMap varMap val = g.evalWith constMap varMap val' := by
  cases g with
  | const _ | var _ => rfl
  | sum c wires =>
    simp only [reindex, evalWith_sum, List.map_map]
    congr 1
    have hcongr :
        wires.attach.map (fun p =>
          constMap p.val.snd *
            val ⟨(f p.val.fst).val, h p.val.fst (List.mem_map_of_mem p.property)⟩) =
        wires.attach.map (fun p => constMap p.val.snd * val' p.val.fst) :=
      List.map_congr_left fun p _ => by rw [hval p.val.fst (List.mem_map_of_mem p.property)]
    rw [show (fun x => constMap x.snd * val x.fst) ∘
          (fun p : {x // x ∈ wires} =>
            ((⟨(f p.val.fst).val, h p.val.fst (List.mem_map_of_mem p.property)⟩ : Fin idx),
              p.val.snd)) =
          fun p => constMap p.val.snd *
            val ⟨(f p.val.fst).val, h p.val.fst (List.mem_map_of_mem p.property)⟩ from rfl,
        hcongr]
    simp [List.map_attach_eq_pmap]
  | prodPow s wires =>
    simp only [reindex, evalWith_prodPow, List.map_map]
    congr 1
    have hcongr :
        wires.attach.map (fun p =>
          val ⟨(f p.val.fst).val, h p.val.fst (List.mem_map_of_mem p.property)⟩ ^ p.val.snd) =
        wires.attach.map (fun p => val' p.val.fst ^ p.val.snd) :=
      List.map_congr_left fun p _ => by rw [hval p.val.fst (List.mem_map_of_mem p.property)]
    rw [show (fun x => val x.fst ^ x.snd) ∘
          (fun p : {x // x ∈ wires} =>
            ((⟨(f p.val.fst).val, h p.val.fst (List.mem_map_of_mem p.property)⟩ : Fin idx),
              p.val.snd)) =
          fun p =>
            val ⟨(f p.val.fst).val, h p.val.fst (List.mem_map_of_mem p.property)⟩ ^
              p.val.snd from rfl,
        hcongr]
    simp [List.map_attach_eq_pmap]

/-- Any wire target of a reindexed gate comes from a wire target of the original gate. -/
theorem exists_mem_wireTargets_of_mem_reindex {m : ℕ} (f : Fin m → Fin m) (g : PoweringGate R σ m)
    (h : ∀ u ∈ g.wireTargets, (f u).val < idx) {j : Fin idx}
    (hj : j ∈ (g.reindex f h).wireTargets) : ∃ u ∈ g.wireTargets, (f u).val = j.val := by
  cases g with
  | const _ | var _ => simp [reindex] at hj
  | sum c wires =>
    simp only [reindex, wireTargets_sum, List.map_map] at hj
    obtain ⟨⟨p, hp⟩, _, hEq⟩ := List.mem_map.mp hj
    exact ⟨p.fst, List.mem_map_of_mem hp, congrArg Fin.val hEq⟩
  | prodPow s wires =>
    simp only [reindex, wireTargets_prodPow, List.map_map] at hj
    obtain ⟨⟨p, hp⟩, _, hEq⟩ := List.mem_map.mp hj
    exact ⟨p.fst, List.mem_map_of_mem hp, congrArg Fin.val hEq⟩

end PoweringGate

/-! ### Bottom-up node recursion and semantics -/

namespace PoweringCircuit

variable {R : Type u} {S : Type u'} {σ : Type v} {τ : Type v'}

/-- Compute values on the prefix `Fin m` of `C` by structural recursion on `m`. -/
private def foldNodesPrefix {α : Type*} (C : PoweringCircuit R σ)
    (step : (k : Fin C.numNodes) → (Fin k.val → α) → α) :
    (m : ℕ) → m ≤ C.numNodes → Fin m → α
  | 0, _, j => j.elim0
  | m + 1, hm, j =>
    let prev := foldNodesPrefix C step m (Nat.le_of_succ_le hm)
    Fin.lastCases (step ⟨m, hm⟩ prev) prev j

private theorem foldNodesPrefix_eq {α : Type*} (C : PoweringCircuit R σ)
    (step : (k : Fin C.numNodes) → (Fin k.val → α) → α)
    {m₁ m₂ : ℕ} (h₁ : m₁ ≤ C.numNodes) (h₂ : m₂ ≤ C.numNodes)
    (hle : m₁ ≤ m₂) (i : Fin m₁) :
    foldNodesPrefix C step m₂ h₂ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩ =
      foldNodesPrefix C step m₁ h₁ i := by
  induction hle with
  | refl => rfl
  | @step m hle ih =>
    have hcast : (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_succ_of_le hle)⟩ : Fin (m + 1)) =
        (⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩ : Fin m).castSucc := rfl
    rw [hcast, foldNodesPrefix, Fin.lastCases_castSucc]
    exact ih (Nat.le_of_succ_le h₂)

/-- Bottom-up structural recursion computing a value at every node `k : Fin C.numNodes` from the
values at all strictly earlier nodes `Fin k.val`. -/
def foldNodes {α : Type*} (C : PoweringCircuit R σ)
    (step : (k : Fin C.numNodes) → (Fin k.val → α) → α) (k : Fin C.numNodes) : α :=
  foldNodesPrefix C step C.numNodes le_rfl k

/-- Unfolding equation for `foldNodes` at node `k`. -/
theorem foldNodes_eq {α : Type*} (C : PoweringCircuit R σ)
    (step : (k : Fin C.numNodes) → (Fin k.val → α) → α) (k : Fin C.numNodes) :
    C.foldNodes step k =
      step k (fun j => C.foldNodes step ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) := by
  have h1 := foldNodesPrefix_eq C step k.isLt le_rfl k.isLt (Fin.last k.val)
  have h2 :
      (⟨(Fin.last k.val).val, Nat.lt_of_lt_of_le (Fin.last k.val).isLt k.isLt⟩ : Fin C.numNodes) =
        k := Fin.ext rfl
  rw [foldNodes, ← h2, h1, foldNodesPrefix, Fin.lastCases_last]
  congr 1
  funext j
  exact (foldNodesPrefix_eq C step (Nat.le_of_lt k.isLt) le_rfl (Nat.le_of_lt k.isLt) j).symm

/-- Strong induction over the topologically ordered nodes of a `PoweringCircuit`. -/
@[elab_as_elim]
theorem node_induction (C : PoweringCircuit R σ) {motive : Fin C.numNodes → Prop}
    (step : ∀ k : Fin C.numNodes,
      (∀ j : Fin k.val, motive ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) → motive k)
    (k : Fin C.numNodes) : motive k := by
  induction hn : k.val using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    exact step k fun j => ih j.val (hn ▸ j.isLt) ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ rfl

/-- Generic bottom-up evaluation of each node of `C` in a commutative semiring `A`. -/
def evalNodeWith {A : Type w} [CommSemiring A] (constMap : R → A) (varMap : σ → A)
    (C : PoweringCircuit R σ) (k : Fin C.numNodes) : A :=
  C.foldNodes (fun k prev => (C.gates k).evalWith constMap varMap prev) k

/-- Unfolding equation for `evalNodeWith`. -/
theorem evalNodeWith_eq {A : Type w} [CommSemiring A] (constMap : R → A) (varMap : σ → A)
    (C : PoweringCircuit R σ) (k : Fin C.numNodes) :
    C.evalNodeWith constMap varMap k =
      (C.gates k).evalWith constMap varMap
        (fun j => C.evalNodeWith constMap varMap ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) :=
  C.foldNodes_eq _ k

theorem evalNodeWith_const {A : Type w} [CommSemiring A] (constMap : R → A) (varMap : σ → A)
    (C : PoweringCircuit R σ) {k : Fin C.numNodes} {c : R} (hk : C.gates k = .const c) :
    C.evalNodeWith constMap varMap k = constMap c := by
  rw [evalNodeWith_eq, hk, PoweringGate.evalWith_const]

theorem evalNodeWith_var {A : Type w} [CommSemiring A] (constMap : R → A) (varMap : σ → A)
    (C : PoweringCircuit R σ) {k : Fin C.numNodes} {x : σ} (hk : C.gates k = .var x) :
    C.evalNodeWith constMap varMap k = varMap x := by
  rw [evalNodeWith_eq, hk, PoweringGate.evalWith_var]

theorem evalNodeWith_sum {A : Type w} [CommSemiring A] (constMap : R → A) (varMap : σ → A)
    (C : PoweringCircuit R σ) {k : Fin C.numNodes} {c : R} {wires : List (Fin k.val × R)}
    (hk : C.gates k = .sum c wires) :
    C.evalNodeWith constMap varMap k =
      constMap c + (wires.map fun p =>
        constMap p.snd *
          C.evalNodeWith constMap varMap ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩).sum := by
  rw [evalNodeWith_eq, hk, PoweringGate.evalWith_sum]

theorem evalNodeWith_prodPow {A : Type w} [CommSemiring A] (constMap : R → A) (varMap : σ → A)
    (C : PoweringCircuit R σ) {k : Fin C.numNodes} {s : R} {wires : List (Fin k.val × ℕ)}
    (hk : C.gates k = .prodPow s wires) :
    C.evalNodeWith constMap varMap k =
      constMap s * (wires.map fun p =>
        C.evalNodeWith constMap varMap
          ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩ ^ p.snd).prod := by
  rw [evalNodeWith_eq, hk, PoweringGate.evalWith_prodPow]

/-- Semiring homomorphisms commute with `evalNodeWith` at every node. -/
theorem map_evalNodeWith {A B : Type*} [CommSemiring A] [CommSemiring B] (ψ : A →+* B)
    (constMap : R → A) (varMap : σ → A) (C : PoweringCircuit R σ) (k : Fin C.numNodes) :
    ψ (C.evalNodeWith constMap varMap k) =
      C.evalNodeWith (ψ ∘ constMap) (ψ ∘ varMap) k := by
  induction k using C.node_induction with
  | step k ih =>
    rw [evalNodeWith_eq, PoweringGate.map_evalWith, evalNodeWith_eq]
    congr 1
    funext j
    exact ih j

section Semantics

variable [CommSemiring R]

/-- The formal multivariate polynomial computed at node `k` of `C`. -/
noncomputable def evalNode (C : PoweringCircuit R σ) (k : Fin C.numNodes) : MvPolynomial σ R :=
  C.evalNodeWith MvPolynomial.C MvPolynomial.X k

/-- The formal multivariate polynomial computed by `C` at its designated output node. -/
noncomputable def eval (C : PoweringCircuit R σ) : MvPolynomial σ R :=
  C.evalNode C.output

/-- Pointwise evaluation of node `k` of `C` at an assignment `x : σ → R`. -/
def evalAtNode (C : PoweringCircuit R σ) (x : σ → R) (k : Fin C.numNodes) : R :=
  C.evalNodeWith id x k

/-- Pointwise evaluation of `C` at an assignment `x : σ → R`. -/
def evalAt (C : PoweringCircuit R σ) (x : σ → R) : R :=
  C.evalAtNode x C.output

theorem eval_eq (C : PoweringCircuit R σ) : C.eval = C.evalNode C.output := by rfl

theorem evalAt_eq (C : PoweringCircuit R σ) (x : σ → R) :
    C.evalAt x = C.evalAtNode x C.output := by rfl

theorem evalNode_eq (C : PoweringCircuit R σ) (k : Fin C.numNodes) :
    C.evalNode k = (C.gates k).evalWith MvPolynomial.C MvPolynomial.X
      (fun j => C.evalNode ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) :=
  C.evalNodeWith_eq MvPolynomial.C MvPolynomial.X k

theorem evalNode_const (C : PoweringCircuit R σ) {k : Fin C.numNodes} {c : R}
    (hk : C.gates k = .const c) : C.evalNode k = MvPolynomial.C c :=
  C.evalNodeWith_const MvPolynomial.C MvPolynomial.X hk

theorem evalNode_var (C : PoweringCircuit R σ) {k : Fin C.numNodes} {x : σ}
    (hk : C.gates k = .var x) : C.evalNode k = MvPolynomial.X x :=
  C.evalNodeWith_var MvPolynomial.C MvPolynomial.X hk

theorem evalNode_sum (C : PoweringCircuit R σ) {k : Fin C.numNodes} {c : R}
    {wires : List (Fin k.val × R)} (hk : C.gates k = .sum c wires) :
    C.evalNode k = MvPolynomial.C c + (wires.map fun p =>
      MvPolynomial.C p.snd * C.evalNode ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩).sum :=
  C.evalNodeWith_sum MvPolynomial.C MvPolynomial.X hk

theorem evalNode_prodPow (C : PoweringCircuit R σ) {k : Fin C.numNodes} {s : R}
    {wires : List (Fin k.val × ℕ)} (hk : C.gates k = .prodPow s wires) :
    C.evalNode k = MvPolynomial.C s * (wires.map fun p =>
      C.evalNode ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩ ^ p.snd).prod :=
  C.evalNodeWith_prodPow MvPolynomial.C MvPolynomial.X hk

theorem evalAtNode_eq (C : PoweringCircuit R σ) (x : σ → R) (k : Fin C.numNodes) :
    C.evalAtNode x k = (C.gates k).evalWith id x
      (fun j => C.evalAtNode x ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) :=
  C.evalNodeWith_eq id x k

theorem evalAtNode_const (C : PoweringCircuit R σ) (x : σ → R) {k : Fin C.numNodes}
    {c : R} (hk : C.gates k = .const c) : C.evalAtNode x k = c :=
  C.evalNodeWith_const id x hk

theorem evalAtNode_var (C : PoweringCircuit R σ) (x : σ → R) {k : Fin C.numNodes}
    {v : σ} (hk : C.gates k = .var v) : C.evalAtNode x k = x v :=
  C.evalNodeWith_var id x hk

theorem evalAtNode_sum (C : PoweringCircuit R σ) (x : σ → R) {k : Fin C.numNodes}
    {c : R} {wires : List (Fin k.val × R)} (hk : C.gates k = .sum c wires) :
    C.evalAtNode x k = c + (wires.map fun p =>
      p.snd * C.evalAtNode x ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩).sum :=
  C.evalNodeWith_sum id x hk

theorem evalAtNode_prodPow (C : PoweringCircuit R σ) (x : σ → R) {k : Fin C.numNodes}
    {s : R} {wires : List (Fin k.val × ℕ)} (hk : C.gates k = .prodPow s wires) :
    C.evalAtNode x k = s * (wires.map fun p =>
      C.evalAtNode x ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩ ^ p.snd).prod :=
  C.evalNodeWith_prodPow id x hk

/-- Evaluating `C.evalNode k` via `MvPolynomial.eval₂ φ x` agrees with `C.evalNodeWith φ x k`. -/
theorem eval₂_evalNode {A : Type w} [CommSemiring A] (φ : R →+* A) (x : σ → A)
    (C : PoweringCircuit R σ) (k : Fin C.numNodes) :
    MvPolynomial.eval₂ φ x (C.evalNode k) = C.evalNodeWith φ x k := by
  have h := C.map_evalNodeWith (MvPolynomial.eval₂Hom φ x) MvPolynomial.C MvPolynomial.X k
  simpa only [evalNode, MvPolynomial.coe_eval₂Hom, Function.comp_def,
    MvPolynomial.eval₂_C, MvPolynomial.eval₂_X] using h

/-- Evaluating `C.eval` via `MvPolynomial.eval₂ φ x` agrees with `C.evalNodeWith φ x C.output`. -/
theorem eval₂_eval {A : Type w} [CommSemiring A] (φ : R →+* A) (x : σ → A)
    (C : PoweringCircuit R σ) :
    MvPolynomial.eval₂ φ x C.eval = C.evalNodeWith φ x C.output :=
  C.eval₂_evalNode φ x C.output

/-- Evaluating `C.evalNode k` in any commutative `R`-algebra agrees with `evalNodeWith`. -/
theorem aeval_evalNode {A : Type w} [CommSemiring A] [Algebra R A] (x : σ → A)
    (C : PoweringCircuit R σ) (k : Fin C.numNodes) :
    MvPolynomial.aeval x (C.evalNode k) = C.evalNodeWith (algebraMap R A) x k :=
  C.eval₂_evalNode (algebraMap R A) x k

/-- Evaluating `C.eval` in any commutative `R`-algebra agrees with `evalNodeWith`. -/
theorem aeval_eval {A : Type w} [CommSemiring A] [Algebra R A] (x : σ → A)
    (C : PoweringCircuit R σ) :
    MvPolynomial.aeval x C.eval = C.evalNodeWith (algebraMap R A) x C.output :=
  C.eval₂_eval (algebraMap R A) x

/-- Evaluating `C.evalNode k` at `x : σ → R` agrees with pointwise evaluation `C.evalAtNode x k`. -/
@[simp] theorem eval_evalNode (x : σ → R) (C : PoweringCircuit R σ) (k : Fin C.numNodes) :
    MvPolynomial.eval x (C.evalNode k) = C.evalAtNode x k :=
  C.eval₂_evalNode (RingHom.id R) x k

/-- Evaluating `C.eval` at `x : σ → R` agrees with pointwise evaluation `C.evalAt x`. -/
@[simp] theorem eval_eval (x : σ → R) (C : PoweringCircuit R σ) :
    MvPolynomial.eval x C.eval = C.evalAt x :=
  C.eval_evalNode x C.output

end Semantics

/-! ### Structural measures -/

/-- Number of internal operation gates (`.sum` and `.prodPow`) in `C`. -/
def internalGateCount (C : PoweringCircuit R σ) : ℕ :=
  (Finset.univ.filter fun k : Fin C.numNodes => (C.gates k).isInternal).card

/-- Number of non-sum internal gates (`.prodPow`) in `C`. -/
def nonSumGateCount (C : PoweringCircuit R σ) : ℕ :=
  (Finset.univ.filter fun k : Fin C.numNodes => (C.gates k).isProdPow).card

/-- Number of non-additive (non-`.sum`) nodes in `C`, counting `.const`, `.var`, and `.prodPow`
nodes. -/
def nonAddSize (C : PoweringCircuit R σ) : ℕ :=
  (Finset.univ.filter fun k : Fin C.numNodes => !(C.gates k).isSum).card

/-- Total number of incoming wires across all gates of `C`. -/
def wireCount (C : PoweringCircuit R σ) : ℕ :=
  ∑ k : Fin C.numNodes, (C.gates k).wireCount

/-- Maximum effective fan-in across all gates of `C` (wire count for `.sum`; maximum of wire count
and exponent sum for `.prodPow`). -/
def altFanIn (C : PoweringCircuit R σ) : ℕ :=
  Finset.univ.sup fun k : Fin C.numNodes => (C.gates k).effFanIn

theorem internalGateCount_eq (C : PoweringCircuit R σ) :
    C.internalGateCount =
      (Finset.univ.filter fun k : Fin C.numNodes => (C.gates k).isInternal).card := by rfl

theorem nonSumGateCount_eq (C : PoweringCircuit R σ) :
    C.nonSumGateCount =
      (Finset.univ.filter fun k : Fin C.numNodes => (C.gates k).isProdPow).card := by rfl

theorem nonAddSize_eq (C : PoweringCircuit R σ) :
    C.nonAddSize =
      (Finset.univ.filter fun k : Fin C.numNodes => !(C.gates k).isSum).card := by rfl

theorem wireCount_eq (C : PoweringCircuit R σ) :
    C.wireCount = ∑ k : Fin C.numNodes, (C.gates k).wireCount := by rfl

theorem altFanIn_eq (C : PoweringCircuit R σ) :
    C.altFanIn = Finset.univ.sup fun k : Fin C.numNodes => (C.gates k).effFanIn := by rfl

theorem internalGateCount_le_numNodes (C : PoweringCircuit R σ) :
    C.internalGateCount ≤ C.numNodes := by
  rw [internalGateCount_eq]
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

theorem nonSumGateCount_le_internalGateCount (C : PoweringCircuit R σ) :
    C.nonSumGateCount ≤ C.internalGateCount := by
  rw [nonSumGateCount_eq, internalGateCount_eq]
  refine Finset.card_le_card fun k hk => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  cases h : C.gates k <;> simp [h] at hk ⊢

theorem nonSumGateCount_le_nonAddSize (C : PoweringCircuit R σ) :
    C.nonSumGateCount ≤ C.nonAddSize := by
  rw [nonSumGateCount_eq, nonAddSize_eq]
  refine Finset.card_le_card fun k hk => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  cases h : C.gates k <;> simp [h] at hk ⊢

theorem nonAddSize_le_numNodes (C : PoweringCircuit R σ) :
    C.nonAddSize ≤ C.numNodes := by
  rw [nonAddSize_eq]
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

theorem effFanIn_le_altFanIn (C : PoweringCircuit R σ) (k : Fin C.numNodes) :
    (C.gates k).effFanIn ≤ C.altFanIn := by
  rw [altFanIn_eq]
  exact Finset.le_sup (f := fun j : Fin C.numNodes => (C.gates j).effFanIn) (Finset.mem_univ k)

theorem wireCount_gate_le_altFanIn (C : PoweringCircuit R σ) (k : Fin C.numNodes) :
    (C.gates k).wireCount ≤ C.altFanIn :=
  (C.gates k).wireCount_le_effFanIn.trans (C.effFanIn_le_altFanIn k)

theorem exponentSum_le_altFanIn (C : PoweringCircuit R σ) {k : Fin C.numNodes} {s : R}
    {wires : List (Fin k.val × ℕ)} (hk : C.gates k = .prodPow s wires) :
    (wires.map Prod.snd).sum ≤ C.altFanIn := by
  have hle : (wires.map Prod.snd).sum ≤ (C.gates k).effFanIn := by
    rw [hk, PoweringGate.effFanIn_prodPow]
    exact le_max_right _ _
  exact hle.trans (C.effFanIn_le_altFanIn k)

/-- Total wire count is at most `internalGateCount * altFanIn`. -/
theorem wireCount_le_internalGateCount_mul_altFanIn (C : PoweringCircuit R σ) :
    C.wireCount ≤ C.internalGateCount * C.altFanIn := by
  rw [wireCount_eq, internalGateCount_eq]
  have hfilt : ∑ k : Fin C.numNodes, (C.gates k).wireCount =
      ∑ k ∈ Finset.univ.filter (fun k : Fin C.numNodes => (C.gates k).isInternal),
        (C.gates k).wireCount := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] at hk
    cases hg : C.gates k <;> simp [hg] at hk ⊢
  rw [hfilt]
  exact (Finset.sum_le_card_nsmul _ _ C.altFanIn fun k _ => C.wireCount_gate_le_altFanIn k).trans_eq
    (smul_eq_mul _ _)

/-- Longest path of internal gates (`.sum` or `.prodPow`) from node `k` to a leaf. Leaves have
depth `0`. -/
def nodeDepth (C : PoweringCircuit R σ) (k : Fin C.numNodes) : ℕ :=
  C.foldNodes (fun k prev =>
    if (C.gates k).isInternal then ((C.gates k).wireTargets.map prev).foldr max 0 + 1 else 0) k

/-- Circuit depth: the depth of the designated output node. -/
def depth (C : PoweringCircuit R σ) : ℕ :=
  C.nodeDepth C.output

/-- Maximum number of `.prodPow` gates on a path from node `k` to a leaf. -/
def nodeProdDepth (C : PoweringCircuit R σ) (k : Fin C.numNodes) : ℕ :=
  C.foldNodes (fun k prev =>
    if (C.gates k).isProdPow then ((C.gates k).wireTargets.map prev).foldr max 0 + 1
    else ((C.gates k).wireTargets.map prev).foldr max 0) k

/-- Product/powering depth: the maximum number of `.prodPow` gates on a path from `C.output` to a
leaf. -/
def prodDepth (C : PoweringCircuit R σ) : ℕ :=
  C.nodeProdDepth C.output

/-- Alternating sum/product depth at node `k`: leaves have alternating depth `0`, while consecutive
gates of the same kind (`.sum` feeding `.sum`, or `.prodPow` feeding `.prodPow`) do not increase
alternating depth. -/
def nodeAltDepth (C : PoweringCircuit R σ) (k : Fin C.numNodes) : ℕ :=
  C.foldNodes (fun k prev =>
    if (C.gates k).isSum then
      ((C.gates k).wireTargets.map fun j =>
        if (C.gates ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩).isSum then prev j else prev j + 1).foldr
        max 1
    else if (C.gates k).isProdPow then
      ((C.gates k).wireTargets.map fun j =>
        if (C.gates ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩).isProdPow then prev j
        else prev j + 1).foldr max 1
    else 0) k

/-- Alternating depth of `C`: the alternating depth of its designated output node. -/
def altDepth (C : PoweringCircuit R σ) : ℕ :=
  C.nodeAltDepth C.output

/-- Syntactic upper bound on the total degree of the polynomial computed at node `k`. -/
def nodeDegreeBound (C : PoweringCircuit R σ) (k : Fin C.numNodes) : ℕ :=
  C.foldNodes (fun k prev =>
    match C.gates k with
    | .const _ => 0
    | .var _ => 1
    | .sum _ wires => (wires.map fun p => prev p.fst).foldr max 0
    | .prodPow _ wires => (wires.map fun p => p.snd * prev p.fst).sum) k

/-- Syntactic total-degree bound of `C` at its designated output node. -/
def totalDegreeBound (C : PoweringCircuit R σ) : ℕ :=
  C.nodeDegreeBound C.output

theorem depth_eq (C : PoweringCircuit R σ) : C.depth = C.nodeDepth C.output := by rfl

theorem prodDepth_eq (C : PoweringCircuit R σ) :
    C.prodDepth = C.nodeProdDepth C.output := by rfl

theorem altDepth_eq (C : PoweringCircuit R σ) :
    C.altDepth = C.nodeAltDepth C.output := by rfl

theorem totalDegreeBound_eq (C : PoweringCircuit R σ) :
    C.totalDegreeBound = C.nodeDegreeBound C.output := by rfl

theorem nodeDepth_const (C : PoweringCircuit R σ) {k : Fin C.numNodes} {c : R}
    (hk : C.gates k = .const c) : C.nodeDepth k = 0 := by
  rw [nodeDepth, C.foldNodes_eq, hk]
  rfl

theorem nodeDepth_var (C : PoweringCircuit R σ) {k : Fin C.numNodes} {x : σ}
    (hk : C.gates k = .var x) : C.nodeDepth k = 0 := by
  rw [nodeDepth, C.foldNodes_eq, hk]
  rfl

theorem nodeDepth_sum (C : PoweringCircuit R σ) {k : Fin C.numNodes} {c : R}
    {wires : List (Fin k.val × R)} (hk : C.gates k = .sum c wires) :
    C.nodeDepth k =
      (wires.map fun p => C.nodeDepth ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩).foldr max 0 +
        1 := by
  rw [nodeDepth, C.foldNodes_eq, hk]
  simp only [PoweringGate.isInternal_sum, ↓reduceIte, PoweringGate.wireTargets_sum, List.map_map,
    Function.comp_def, nodeDepth]

theorem nodeDepth_prodPow (C : PoweringCircuit R σ) {k : Fin C.numNodes} {s : R}
    {wires : List (Fin k.val × ℕ)} (hk : C.gates k = .prodPow s wires) :
    C.nodeDepth k =
      (wires.map fun p => C.nodeDepth ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩).foldr max 0 +
        1 := by
  rw [nodeDepth, C.foldNodes_eq, hk]
  simp only [PoweringGate.isInternal_prodPow, ↓reduceIte, PoweringGate.wireTargets_prodPow,
    List.map_map, Function.comp_def, nodeDepth]

theorem nodeProdDepth_const (C : PoweringCircuit R σ) {k : Fin C.numNodes} {c : R}
    (hk : C.gates k = .const c) : C.nodeProdDepth k = 0 := by
  rw [nodeProdDepth, C.foldNodes_eq, hk]
  rfl

theorem nodeProdDepth_var (C : PoweringCircuit R σ) {k : Fin C.numNodes} {x : σ}
    (hk : C.gates k = .var x) : C.nodeProdDepth k = 0 := by
  rw [nodeProdDepth, C.foldNodes_eq, hk]
  rfl

theorem nodeProdDepth_sum (C : PoweringCircuit R σ) {k : Fin C.numNodes} {c : R}
    {wires : List (Fin k.val × R)} (hk : C.gates k = .sum c wires) :
    C.nodeProdDepth k =
      (wires.map fun p => C.nodeProdDepth ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩).foldr
        max 0 := by
  rw [nodeProdDepth, C.foldNodes_eq, hk]
  simp only [PoweringGate.isProdPow_sum, Bool.false_eq_true, ↓reduceIte,
    PoweringGate.wireTargets_sum, List.map_map, Function.comp_def, nodeProdDepth]

theorem nodeProdDepth_prodPow (C : PoweringCircuit R σ) {k : Fin C.numNodes} {s : R}
    {wires : List (Fin k.val × ℕ)} (hk : C.gates k = .prodPow s wires) :
    C.nodeProdDepth k =
      (wires.map fun p => C.nodeProdDepth ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩).foldr
        max 0 + 1 := by
  rw [nodeProdDepth, C.foldNodes_eq, hk]
  simp only [PoweringGate.isProdPow_prodPow, ↓reduceIte, PoweringGate.wireTargets_prodPow,
    List.map_map, Function.comp_def, nodeProdDepth]

theorem nodeAltDepth_const (C : PoweringCircuit R σ) {k : Fin C.numNodes} {c : R}
    (hk : C.gates k = .const c) : C.nodeAltDepth k = 0 := by
  rw [nodeAltDepth, C.foldNodes_eq, hk]
  rfl

theorem nodeAltDepth_var (C : PoweringCircuit R σ) {k : Fin C.numNodes} {x : σ}
    (hk : C.gates k = .var x) : C.nodeAltDepth k = 0 := by
  rw [nodeAltDepth, C.foldNodes_eq, hk]
  rfl

theorem nodeAltDepth_sum (C : PoweringCircuit R σ) {k : Fin C.numNodes} {c : R}
    {wires : List (Fin k.val × R)} (hk : C.gates k = .sum c wires) :
    C.nodeAltDepth k =
      (wires.map fun p =>
        if (C.gates ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩).isSum then
          C.nodeAltDepth ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩
        else C.nodeAltDepth ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩ + 1).foldr max 1 := by
  rw [nodeAltDepth, C.foldNodes_eq, hk]
  simp only [PoweringGate.isSum_sum, ↓reduceIte, PoweringGate.wireTargets_sum, List.map_map,
    Function.comp_def, nodeAltDepth]

theorem nodeAltDepth_prodPow (C : PoweringCircuit R σ) {k : Fin C.numNodes} {s : R}
    {wires : List (Fin k.val × ℕ)} (hk : C.gates k = .prodPow s wires) :
    C.nodeAltDepth k =
      (wires.map fun p =>
        if (C.gates ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩).isProdPow then
          C.nodeAltDepth ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩
        else C.nodeAltDepth ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩ + 1).foldr max 1 := by
  rw [nodeAltDepth, C.foldNodes_eq, hk]
  simp only [PoweringGate.isSum_prodPow, Bool.false_eq_true, ↓reduceIte,
    PoweringGate.isProdPow_prodPow, PoweringGate.wireTargets_prodPow, List.map_map,
    Function.comp_def, nodeAltDepth]

theorem nodeDegreeBound_const (C : PoweringCircuit R σ) {k : Fin C.numNodes} {c : R}
    (hk : C.gates k = .const c) : C.nodeDegreeBound k = 0 := by
  rw [nodeDegreeBound, C.foldNodes_eq, hk]

theorem nodeDegreeBound_var (C : PoweringCircuit R σ) {k : Fin C.numNodes} {x : σ}
    (hk : C.gates k = .var x) : C.nodeDegreeBound k = 1 := by
  rw [nodeDegreeBound, C.foldNodes_eq, hk]

theorem nodeDegreeBound_sum (C : PoweringCircuit R σ) {k : Fin C.numNodes} {c : R}
    {wires : List (Fin k.val × R)} (hk : C.gates k = .sum c wires) :
    C.nodeDegreeBound k =
      (wires.map fun p => C.nodeDegreeBound ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩).foldr
        max 0 := by
  rw [nodeDegreeBound, C.foldNodes_eq, hk]
  rfl

theorem nodeDegreeBound_prodPow (C : PoweringCircuit R σ) {k : Fin C.numNodes} {s : R}
    {wires : List (Fin k.val × ℕ)} (hk : C.gates k = .prodPow s wires) :
    C.nodeDegreeBound k =
      (wires.map fun p =>
        p.snd * C.nodeDegreeBound ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩).sum := by
  rw [nodeDegreeBound, C.foldNodes_eq, hk]
  rfl

private theorem foldr_max_le {l : List ℕ} {b a : ℕ} (hb : b ≤ a) (h : ∀ x ∈ l, x ≤ a) :
    l.foldr max b ≤ a := by
  induction l with
  | nil => exact hb
  | cons hd tl ih =>
    simp only [List.foldr_cons]
    exact max_le (h hd List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem foldr_max_map_mono {α : Type*} {l : List α} {f g : α → ℕ} {b₁ b₂ : ℕ}
    (hb : b₁ ≤ b₂) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).foldr max b₁ ≤ (l.map g).foldr max b₂ := by
  induction l with
  | nil => exact hb
  | cons hd tl ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact max_le_max (h hd List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem foldr_max_congr {α : Type*} {l : List α} {f g : α → ℕ} {b : ℕ}
    (h : ∀ x ∈ l, f x = g x) : (l.map f).foldr max b = (l.map g).foldr max b := by
  rw [List.map_congr_left h]

private theorem foldr_max_alt_le_depth {α : Type*} {l : List α} {same : α → Bool}
    {alt dep : α → ℕ} (h : ∀ x ∈ l, alt x ≤ dep x) :
    (l.map fun x => if same x then alt x else alt x + 1).foldr max 1 ≤
      (l.map dep).foldr max 0 + 1 := by
  refine foldr_max_le (Nat.succ_le_succ (Nat.zero_le _)) fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  have hmem : dep x ≤ (l.map dep).foldr max 0 :=
    List.le_max_of_le (List.mem_map_of_mem hx) le_rfl
  have hle := h x hx
  split_ifs <;> omega

/-- Product depth is bounded by circuit depth at every node. -/
theorem nodeProdDepth_le_nodeDepth (C : PoweringCircuit R σ) (k : Fin C.numNodes) :
    C.nodeProdDepth k ≤ C.nodeDepth k := by
  induction k using C.node_induction with
  | step k ih =>
    rw [nodeProdDepth, foldNodes_eq, nodeDepth, foldNodes_eq]
    have hmono := foldr_max_map_mono (l := (C.gates k).wireTargets) (b₁ := 0) (b₂ := 0) le_rfl
      fun j _ => ih j
    simp only [nodeProdDepth, nodeDepth] at hmono
    cases hk : C.gates k <;> simp [hk] at hmono ⊢ <;> omega

/-- Product depth is at most circuit depth. -/
theorem prodDepth_le_depth (C : PoweringCircuit R σ) : C.prodDepth ≤ C.depth :=
  C.nodeProdDepth_le_nodeDepth C.output

/-- Alternating depth is bounded by circuit depth at every node. -/
theorem nodeAltDepth_le_nodeDepth (C : PoweringCircuit R σ) (k : Fin C.numNodes) :
    C.nodeAltDepth k ≤ C.nodeDepth k := by
  induction k using C.node_induction with
  | step k ih =>
    rw [nodeAltDepth, foldNodes_eq, nodeDepth, foldNodes_eq]
    cases hk : C.gates k with
    | const _ | var _ => simp
    | sum _ _ =>
      simp only [PoweringGate.isSum_sum, PoweringGate.isInternal_sum, ↓reduceIte]
      exact foldr_max_alt_le_depth fun j _ => ih j
    | prodPow _ _ =>
      simp only [PoweringGate.isSum_prodPow, Bool.false_eq_true, ↓reduceIte,
        PoweringGate.isProdPow_prodPow, PoweringGate.isInternal_prodPow]
      exact foldr_max_alt_le_depth fun j _ => ih j

/-- Alternating depth is at most circuit depth. -/
theorem altDepth_le_depth (C : PoweringCircuit R σ) : C.altDepth ≤ C.depth :=
  C.nodeAltDepth_le_nodeDepth C.output

private theorem foldr_max_alt_le_two_mul_prod {α : Type*} (targets : List α)
    (f : α → ℕ) (pd : α → ℕ) (c : ℕ) (hc : 1 ≤ c)
    (h : ∀ j ∈ targets, f j ≤ 2 * pd j + c) :
    (targets.map f).foldr max 1 ≤ 2 * (targets.map pd).foldr max 0 + c := by
  refine foldr_max_le (by omega) fun y hy => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
  have hpd : pd j ≤ (targets.map pd).foldr max 0 :=
    List.le_max_of_le (List.mem_map_of_mem hj) le_rfl
  have hle := h j hj
  omega

private theorem nodeAltDepth_le_prodDepth_bound (C : PoweringCircuit R σ) (k : Fin C.numNodes) :
    C.nodeAltDepth k ≤ 2 * C.nodeProdDepth k + if (C.gates k).isSum then 1 else 0 := by
  induction k using C.node_induction with
  | step k ih =>
    cases hk : C.gates k with
    | const _ =>
      rw [C.nodeAltDepth_const hk]
      exact Nat.zero_le _
    | var _ =>
      rw [C.nodeAltDepth_var hk]
      exact Nat.zero_le _
    | sum c wires =>
      rw [C.nodeAltDepth_sum hk, C.nodeProdDepth_sum hk]
      simp only [PoweringGate.isSum_sum, ↓reduceIte]
      refine foldr_max_alt_le_two_mul_prod wires _ _ 1 le_rfl fun p _ => ?_
      have hih := ih p.fst
      split_ifs with hs
      · simp only [hs, ↓reduceIte] at hih; omega
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hih; omega
    | prodPow s wires =>
      rw [C.nodeAltDepth_prodPow hk, C.nodeProdDepth_prodPow hk]
      simp only [PoweringGate.isSum_prodPow, Bool.false_eq_true, ↓reduceIte, add_zero,
        Nat.mul_add, Nat.mul_one]
      refine foldr_max_alt_le_two_mul_prod wires _ _ 2 (by decide) fun p _ => ?_
      have hih := ih p.fst
      split_ifs with hpp
      · have hns : (C.gates ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩).isSum = false := by
          cases hpg : C.gates ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩ <;> simp [hpg] at hpp ⊢
        simp only [hns, Bool.false_eq_true, ↓reduceIte, add_zero] at hih
        omega
      · split_ifs at hih <;> omega

/-- Alternating depth is at most `2 * prodDepth + 1` at every node. -/
theorem nodeAltDepth_le_two_mul_nodeProdDepth_add_one (C : PoweringCircuit R σ)
    (k : Fin C.numNodes) : C.nodeAltDepth k ≤ 2 * C.nodeProdDepth k + 1 := by
  have h := C.nodeAltDepth_le_prodDepth_bound k
  split_ifs at h <;> omega

/-- Alternating depth is at most `2 * prodDepth + 1`. -/
theorem altDepth_le_two_mul_prodDepth_add_one (C : PoweringCircuit R σ) :
    C.altDepth ≤ 2 * C.prodDepth + 1 :=
  C.nodeAltDepth_le_two_mul_nodeProdDepth_add_one C.output

/-- The total degree of the polynomial computed at node `k` is bounded by `C.nodeDegreeBound k`. -/
theorem totalDegree_evalNode_le [CommSemiring R] (C : PoweringCircuit R σ) (k : Fin C.numNodes) :
    (C.evalNode k).totalDegree ≤ C.nodeDegreeBound k := by
  induction k using C.node_induction with
  | step k ih =>
    cases hk : C.gates k with
    | const c =>
      rw [C.evalNode_const hk, C.nodeDegreeBound_const hk, MvPolynomial.totalDegree_C]
    | var x =>
      rw [C.evalNode_var hk, C.nodeDegreeBound_var hk, MvPolynomial.X]
      refine (MvPolynomial.totalDegree_monomial_le _ _).trans_eq ?_
      simp
    | sum c wires =>
      rw [C.evalNode_sum hk, C.nodeDegreeBound_sum hk]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
      have hsum : (wires.map fun p =>
            MvPolynomial.C p.snd * C.evalNode ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩).sum =
          ∑ i : Fin wires.length,
            MvPolynomial.C (wires.get i).snd *
              C.evalNode ⟨(wires.get i).fst.val, Nat.lt_trans (wires.get i).fst.isLt k.isLt⟩ := by
        rw [← List.sum_ofFn]
        congr 1
        apply List.ext_getElem <;> simp
      rw [hsum]
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
      have hmul : (MvPolynomial.C (wires.get i).snd *
            C.evalNode ⟨(wires.get i).fst.val,
              Nat.lt_trans (wires.get i).fst.isLt k.isLt⟩).totalDegree ≤
          (C.evalNode ⟨(wires.get i).fst.val,
            Nat.lt_trans (wires.get i).fst.isLt k.isLt⟩).totalDegree := by
        simpa using MvPolynomial.totalDegree_mul (MvPolynomial.C (wires.get i).snd)
          (C.evalNode ⟨(wires.get i).fst.val, Nat.lt_trans (wires.get i).fst.isLt k.isLt⟩)
      exact (hmul.trans (ih (wires.get i).fst)).trans
        (List.le_max_of_le (List.mem_map_of_mem (List.get_mem wires i)) le_rfl)
    | prodPow s wires =>
      rw [C.evalNode_prodPow hk, C.nodeDegreeBound_prodPow hk]
      have hmul : (MvPolynomial.C s * (wires.map fun (p : Fin k.val × ℕ) =>
            C.evalNode ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩ ^ p.snd).prod).totalDegree ≤
          ((wires.map fun (p : Fin k.val × ℕ) =>
            C.evalNode ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩ ^ p.snd).prod).totalDegree := by
        simpa using MvPolynomial.totalDegree_mul (MvPolynomial.C s) _
      refine hmul.trans ((MvPolynomial.totalDegree_list_prod _).trans ?_)
      rw [List.map_map]
      exact List.sum_le_sum fun p _ =>
        (MvPolynomial.totalDegree_pow _ p.snd).trans (Nat.mul_le_mul_left p.snd (ih p.fst))

/-- The total degree of the polynomial computed by `C` is at most `C.totalDegreeBound`. -/
theorem totalDegree_eval_le [CommSemiring R] (C : PoweringCircuit R σ) :
    C.eval.totalDegree ≤ C.totalDegreeBound :=
  C.totalDegree_evalNode_le C.output

/-- Syntactic degree bound at node `k` is at most `(max 1 C.altFanIn) ^ C.nodeProdDepth k`. -/
theorem nodeDegreeBound_le_pow_nodeProdDepth (C : PoweringCircuit R σ) (k : Fin C.numNodes) :
    C.nodeDegreeBound k ≤ (max 1 C.altFanIn) ^ C.nodeProdDepth k := by
  induction k using C.node_induction with
  | step k ih =>
    have hbase : 1 ≤ max 1 C.altFanIn := le_max_left _ _
    cases hk : C.gates k with
    | const c =>
      rw [C.nodeDegreeBound_const hk]
      exact Nat.zero_le _
    | var x =>
      rw [C.nodeDegreeBound_var hk, C.nodeProdDepth_var hk, pow_zero]
    | sum c wires =>
      rw [C.nodeDegreeBound_sum hk, C.nodeProdDepth_sum hk]
      refine foldr_max_le (Nat.zero_le _) fun y hy => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
      have hpd : C.nodeProdDepth ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩ ≤
          (wires.map fun q =>
            C.nodeProdDepth ⟨q.fst.val, Nat.lt_trans q.fst.isLt k.isLt⟩).foldr max 0 :=
        List.le_max_of_le (List.mem_map_of_mem hp) le_rfl
      exact (ih p.fst).trans (Nat.pow_le_pow_right hbase hpd)
    | prodPow s wires =>
      rw [C.nodeDegreeBound_prodPow hk, C.nodeProdDepth_prodPow hk, pow_succ']
      set m := (wires.map fun q =>
        C.nodeProdDepth ⟨q.fst.val, Nat.lt_trans q.fst.isLt k.isLt⟩).foldr max 0
      have hterm : ∀ p ∈ wires,
          p.snd * C.nodeDegreeBound ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩ ≤
            p.snd * (max 1 C.altFanIn) ^ m := fun p hp =>
        Nat.mul_le_mul_left p.snd ((ih p.fst).trans (Nat.pow_le_pow_right hbase
          (List.le_max_of_le (List.mem_map_of_mem hp) le_rfl)))
      have hsum : (wires.map fun p =>
            p.snd * C.nodeDegreeBound ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩).sum ≤
          (wires.map fun p => p.snd * (max 1 C.altFanIn) ^ m).sum :=
        List.sum_le_sum hterm
      have hfact : (wires.map fun p => p.snd * (max 1 C.altFanIn) ^ m).sum =
          (wires.map Prod.snd).sum * (max 1 C.altFanIn) ^ m := by
        rw [← List.sum_map_mul_right]
      exact hsum.trans (hfact ▸ Nat.mul_le_mul_right _
        ((C.exponentSum_le_altFanIn hk).trans (le_max_right 1 C.altFanIn)))

/-- Circuit degree bound is at most `(max 1 C.altFanIn) ^ C.prodDepth`. -/
theorem totalDegreeBound_le_pow_prodDepth (C : PoweringCircuit R σ) :
    C.totalDegreeBound ≤ (max 1 C.altFanIn) ^ C.prodDepth :=
  C.nodeDegreeBound_le_pow_nodeProdDepth C.output

/-- Total degree of `C.eval` is at most `(max 1 C.altFanIn) ^ C.prodDepth`. -/
theorem totalDegree_eval_le_pow_prodDepth [CommSemiring R] (C : PoweringCircuit R σ) :
    C.eval.totalDegree ≤ (max 1 C.altFanIn) ^ C.prodDepth :=
  C.totalDegree_eval_le.trans C.totalDegreeBound_le_pow_prodDepth

/-! ### Structural predicates -/

/-- A powering circuit is *standard sum-product* (`Σ`/`Π` without powering or affine shifts) when
every `.sum` gate has `constTerm = 0` and every `.prodPow` gate has `scale = 1` and all wire
exponents equal to `1`. -/
def IsStandardSumProd [Zero R] [One R] (C : PoweringCircuit R σ) : Prop :=
  ∀ k : Fin C.numNodes,
    match C.gates k with
    | .const _ | .var _ => True
    | .sum c _ => c = 0
    | .prodPow s wires => s = 1 ∧ ∀ p ∈ wires, p.snd = 1

theorem isStandardSumProd_iff [Zero R] [One R] (C : PoweringCircuit R σ) :
    C.IsStandardSumProd ↔
      (∀ (k : Fin C.numNodes) (c : R) (wires : List (Fin k.val × R)),
        C.gates k = .sum c wires → c = 0) ∧
      (∀ (k : Fin C.numNodes) (s : R) (wires : List (Fin k.val × ℕ)),
        C.gates k = .prodPow s wires → s = 1 ∧ ∀ p ∈ wires, p.snd = 1) := by
  constructor
  · intro h
    refine ⟨fun k c wires hk => ?_, fun k s wires hk => ?_⟩
    · simpa [hk] using h k
    · simpa [hk] using h k
  · rintro ⟨hs, hp⟩ k
    cases hk : C.gates k with
    | const _ | var _ => trivial
    | sum c wires => exact hs k c wires hk
    | prodPow s wires => exact hp k s wires hk

/-- A powering circuit is *strictly alternating* when `.sum` gates wire only to non-`.sum` nodes
and `.prodPow` gates wire only to non-`.prodPow` nodes. -/
def IsStrictAlt (C : PoweringCircuit R σ) : Prop :=
  ∀ k : Fin C.numNodes,
    match C.gates k with
    | .const _ | .var _ => True
    | .sum _ wires =>
      ∀ p ∈ wires, (C.gates ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩).isSum = false
    | .prodPow _ wires =>
      ∀ p ∈ wires, (C.gates ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩).isProdPow = false

theorem isStrictAlt_iff (C : PoweringCircuit R σ) :
    C.IsStrictAlt ↔
      (∀ (k : Fin C.numNodes) (c : R) (wires : List (Fin k.val × R)),
        C.gates k = .sum c wires →
        ∀ p ∈ wires, (C.gates ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩).isSum = false) ∧
      (∀ (k : Fin C.numNodes) (s : R) (wires : List (Fin k.val × ℕ)),
        C.gates k = .prodPow s wires →
        ∀ p ∈ wires, (C.gates ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩).isProdPow = false) := by
  constructor
  · intro h
    refine ⟨fun k c wires hk => ?_, fun k s wires hk => ?_⟩
    · simpa [hk] using h k
    · simpa [hk] using h k
  · rintro ⟨hs, hp⟩ k
    cases hk : C.gates k with
    | const _ | var _ => trivial
    | sum c wires => exact hs k c wires hk
    | prodPow s wires => exact hp k s wires hk

/-- Every `.prodPow` wire in `C` has a positive (`≥ 1`) exponent. -/
def HasPosExponents (C : PoweringCircuit R σ) : Prop :=
  ∀ k : Fin C.numNodes,
    match C.gates k with
    | .prodPow _ wires => ∀ p ∈ wires, 1 ≤ p.snd
    | _ => True

theorem hasPosExponents_iff (C : PoweringCircuit R σ) :
    C.HasPosExponents ↔
      ∀ (k : Fin C.numNodes) (s : R) (wires : List (Fin k.val × ℕ)),
        C.gates k = .prodPow s wires → ∀ p ∈ wires, 1 ≤ p.snd := by
  constructor
  · intro h k s wires hk
    simpa [hk] using h k
  · intro h k
    cases hk : C.gates k with
    | prodPow s wires => exact h k s wires hk
    | const _ | var _ | sum _ _ => trivial

/-- Every standard sum-product circuit has positive exponents. -/
theorem IsStandardSumProd.hasPosExponents [Zero R] [One R] {C : PoweringCircuit R σ}
    (h : C.IsStandardSumProd) : C.HasPosExponents := by
  rw [hasPosExponents_iff]
  intro k s wires hk p hp
  rw [(((isStandardSumProd_iff C).mp h).right k s wires hk).right p hp]

/-- A powering circuit is *simple* when every gate has pairwise distinct wire targets (no parallel
edges). -/
def IsSimple (C : PoweringCircuit R σ) : Prop :=
  ∀ k : Fin C.numNodes, (C.gates k).wireTargets.Nodup

theorem isSimple_iff (C : PoweringCircuit R σ) :
    C.IsSimple ↔ ∀ k : Fin C.numNodes, (C.gates k).wireTargets.Nodup := by rfl

/-- In a simple powering circuit, node `k` reads at most `k.val` wires. -/
theorem wireCount_gate_le_idx_of_isSimple {C : PoweringCircuit R σ} (h : C.IsSimple)
    (k : Fin C.numNodes) : (C.gates k).wireCount ≤ k.val := by
  rw [← PoweringGate.length_wireTargets]
  simpa using (h k).length_le_card

private theorem foldr_max_add_one (l : List ℕ) :
    (l.map (· + 1)).foldr max 1 = l.foldr max 0 + 1 := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.foldr_cons, ih]
    omega

private theorem foldr_max_alt_eq_depth {α : Type*} {l : List α} {same : α → Bool}
    {alt dep : α → ℕ} (hsame : ∀ x ∈ l, same x = false) (h : ∀ x ∈ l, alt x = dep x) :
    (l.map fun x => if same x then alt x else alt x + 1).foldr max 1 =
      (l.map dep).foldr max 0 + 1 := by
  have hmap : (l.map fun x => if same x then alt x else alt x + 1) = (l.map dep).map (· + 1) := by
    rw [List.map_map]
    refine List.map_congr_left fun x hx => ?_
    simp [hsame x hx, h x hx]
  rw [hmap, foldr_max_add_one]

/-- In a strictly alternating circuit, alternating depth equals depth at every node. -/
theorem nodeAltDepth_eq_nodeDepth_of_isStrictAlt {C : PoweringCircuit R σ} (h : C.IsStrictAlt)
    (k : Fin C.numNodes) : C.nodeAltDepth k = C.nodeDepth k := by
  induction k using C.node_induction with
  | step k ih =>
    cases hk : C.gates k with
    | const c => rw [C.nodeAltDepth_const hk, C.nodeDepth_const hk]
    | var x => rw [C.nodeAltDepth_var hk, C.nodeDepth_var hk]
    | sum c wires =>
      rw [C.nodeAltDepth_sum hk, C.nodeDepth_sum hk]
      exact foldr_max_alt_eq_depth (((isStrictAlt_iff C).mp h).left k c wires hk) fun p _ =>
        ih p.fst
    | prodPow s wires =>
      rw [C.nodeAltDepth_prodPow hk, C.nodeDepth_prodPow hk]
      exact foldr_max_alt_eq_depth (((isStrictAlt_iff C).mp h).right k s wires hk) fun p _ =>
        ih p.fst

/-- In a strictly alternating circuit, `altDepth` equals `depth`. -/
theorem altDepth_eq_depth_of_isStrictAlt {C : PoweringCircuit R σ} (h : C.IsStrictAlt) :
    C.altDepth = C.depth :=
  C.nodeAltDepth_eq_nodeDepth_of_isStrictAlt h C.output

/-- In a strictly alternating circuit, `prodDepth ≤ altDepth`. -/
theorem prodDepth_le_altDepth_of_isStrictAlt {C : PoweringCircuit R σ} (h : C.IsStrictAlt) :
    C.prodDepth ≤ C.altDepth := by
  rw [C.altDepth_eq_depth_of_isStrictAlt h]
  exact C.prodDepth_le_depth

/-! ### Shared structural-congruence helper for transformations -/

private theorem foldNodes_eq_of_same_numNodes {α : Type*}
    (C₁ : PoweringCircuit R σ) (C₂ : PoweringCircuit S τ)
    (hnum : C₁.numNodes = C₂.numNodes)
    (s₁ : (k : Fin C₁.numNodes) → (Fin k.val → α) → α)
    (s₂ : (k : Fin C₂.numNodes) → (Fin k.val → α) → α)
    (hstep : ∀ (k : Fin C₁.numNodes) (prev : Fin k.val → α),
      s₂ (Fin.cast hnum k) prev = s₁ k prev)
    (k : Fin C₁.numNodes) :
    C₂.foldNodes s₂ (Fin.cast hnum k) = C₁.foldNodes s₁ k := by
  cases C₁ with | mk n g₁ o₁ =>
  cases C₂ with | mk n₂ g₂ o₂ =>
  dsimp only at hnum
  subst hnum
  have hstep' : ∀ (k : Fin n) (prev : Fin k.val → α), s₂ k prev = s₁ k prev := fun k prev => by
    simpa using hstep k prev
  change ({ numNodes := n, gates := g₂, output := o₂ } : PoweringCircuit S τ).foldNodes s₂ k =
    ({ numNodes := n, gates := g₁, output := o₁ } : PoweringCircuit R σ).foldNodes s₁ k
  induction k using (⟨n, g₁, o₁⟩ : PoweringCircuit R σ).node_induction with
  | step k ih =>
    rw [foldNodes_eq, foldNodes_eq, hstep']
    congr 1
    funext j
    exact ih j

private theorem nodeDepth_eq_of_same_graph (C₁ : PoweringCircuit R σ) (C₂ : PoweringCircuit S τ)
    (hnum : C₁.numNodes = C₂.numNodes)
    (hint : ∀ k : Fin C₁.numNodes,
      (C₂.gates (Fin.cast hnum k)).isInternal = (C₁.gates k).isInternal)
    (htgt : ∀ k : Fin C₁.numNodes,
      (C₂.gates (Fin.cast hnum k)).wireTargets = (C₁.gates k).wireTargets)
    (k : Fin C₁.numNodes) : C₂.nodeDepth (Fin.cast hnum k) = C₁.nodeDepth k :=
  foldNodes_eq_of_same_numNodes C₁ C₂ hnum _ _ (fun k _ => by simp only [hint k, htgt k]) k

private theorem nodeProdDepth_eq_of_same_graph (C₁ : PoweringCircuit R σ)
    (C₂ : PoweringCircuit S τ) (hnum : C₁.numNodes = C₂.numNodes)
    (hpp : ∀ k : Fin C₁.numNodes,
      (C₂.gates (Fin.cast hnum k)).isProdPow = (C₁.gates k).isProdPow)
    (htgt : ∀ k : Fin C₁.numNodes,
      (C₂.gates (Fin.cast hnum k)).wireTargets = (C₁.gates k).wireTargets)
    (k : Fin C₁.numNodes) : C₂.nodeProdDepth (Fin.cast hnum k) = C₁.nodeProdDepth k :=
  foldNodes_eq_of_same_numNodes C₁ C₂ hnum _ _ (fun k _ => by simp only [hpp k, htgt k]) k

private theorem nodeAltDepth_eq_of_same_graph (C₁ : PoweringCircuit R σ)
    (C₂ : PoweringCircuit S τ) (hnum : C₁.numNodes = C₂.numNodes)
    (hs : ∀ k : Fin C₁.numNodes,
      (C₂.gates (Fin.cast hnum k)).isSum = (C₁.gates k).isSum)
    (hpp : ∀ k : Fin C₁.numNodes,
      (C₂.gates (Fin.cast hnum k)).isProdPow = (C₁.gates k).isProdPow)
    (htgt : ∀ k : Fin C₁.numNodes,
      (C₂.gates (Fin.cast hnum k)).wireTargets = (C₁.gates k).wireTargets)
    (k : Fin C₁.numNodes) : C₂.nodeAltDepth (Fin.cast hnum k) = C₁.nodeAltDepth k :=
  foldNodes_eq_of_same_numNodes C₁ C₂ hnum _ _ (fun k prev => by
    simp only [hs k, hpp k, htgt k]
    split_ifs
    · exact foldr_max_congr fun j _ => by
        have hj : (C₂.gates ⟨j.val, Nat.lt_trans j.isLt (Fin.cast hnum k).isLt⟩).isSum =
            (C₁.gates ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩).isSum :=
          hs ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩
        rw [hj]
    · exact foldr_max_congr fun j _ => by
        have hj : (C₂.gates ⟨j.val, Nat.lt_trans j.isLt (Fin.cast hnum k).isLt⟩).isProdPow =
            (C₁.gates ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩).isProdPow :=
          hpp ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩
        rw [hj]
    · rfl) k

/-! ### Leaf constructors (`constCircuit`, `varCircuit`) -/

/-- A single-node powering circuit outputting the constant scalar `c`. -/
@[expose] def constCircuit (c : R) : PoweringCircuit R σ where
  numNodes := 1
  gates _ := .const c
  output := ⟨0, Nat.zero_lt_one⟩

/-- A single-node powering circuit outputting the variable `x`. -/
@[expose] def varCircuit (x : σ) : PoweringCircuit R σ where
  numNodes := 1
  gates _ := .var x
  output := ⟨0, Nat.zero_lt_one⟩

@[simp] theorem numNodes_constCircuit (c : R) :
    (constCircuit (σ := σ) c).numNodes = 1 := rfl

@[simp] theorem gates_constCircuit (c : R) (k : Fin 1) :
    (constCircuit (σ := σ) c).gates k = .const c := rfl

@[simp] theorem output_constCircuit (c : R) :
    (constCircuit (σ := σ) c).output = ⟨0, Nat.zero_lt_one⟩ := rfl

@[simp] theorem eval_constCircuit [CommSemiring R] (c : R) :
    (constCircuit (σ := σ) c).eval = MvPolynomial.C c :=
  evalNode_const _ rfl

@[simp] theorem depth_constCircuit (c : R) : (constCircuit (σ := σ) c).depth = 0 :=
  nodeDepth_const _ rfl

@[simp] theorem prodDepth_constCircuit (c : R) : (constCircuit (σ := σ) c).prodDepth = 0 :=
  nodeProdDepth_const _ rfl

@[simp] theorem altDepth_constCircuit (c : R) : (constCircuit (σ := σ) c).altDepth = 0 :=
  nodeAltDepth_const _ rfl

@[simp] theorem wireCount_constCircuit (c : R) : (constCircuit (σ := σ) c).wireCount = 0 := by
  simp [wireCount_eq]

@[simp] theorem totalDegreeBound_constCircuit (c : R) :
    (constCircuit (σ := σ) c).totalDegreeBound = 0 :=
  nodeDegreeBound_const _ rfl

@[simp] theorem numNodes_varCircuit (x : σ) :
    (varCircuit (R := R) x).numNodes = 1 := rfl

@[simp] theorem gates_varCircuit (x : σ) (k : Fin 1) :
    (varCircuit (R := R) x).gates k = .var x := rfl

@[simp] theorem output_varCircuit (x : σ) :
    (varCircuit (R := R) x).output = ⟨0, Nat.zero_lt_one⟩ := rfl

@[simp] theorem eval_varCircuit [CommSemiring R] (x : σ) :
    (varCircuit (R := R) x).eval = MvPolynomial.X x :=
  evalNode_var _ rfl

@[simp] theorem depth_varCircuit (x : σ) : (varCircuit (R := R) x).depth = 0 :=
  nodeDepth_var _ rfl

@[simp] theorem prodDepth_varCircuit (x : σ) : (varCircuit (R := R) x).prodDepth = 0 :=
  nodeProdDepth_var _ rfl

@[simp] theorem altDepth_varCircuit (x : σ) : (varCircuit (R := R) x).altDepth = 0 :=
  nodeAltDepth_var _ rfl

@[simp] theorem wireCount_varCircuit (x : σ) : (varCircuit (R := R) x).wireCount = 0 := by
  simp [wireCount_eq]

@[simp] theorem totalDegreeBound_varCircuit (x : σ) :
    (varCircuit (R := R) x).totalDegreeBound = 1 :=
  nodeDegreeBound_var _ rfl

/-! ### Base change (`mapRing`), variable renaming (`renameVars`), specialization (`assignVars`) -/

/-- Map all scalar constants and sum-gate weights of `C` along `φ : R → S`. -/
@[expose] def mapRing (φ : R → S) (C : PoweringCircuit R σ) : PoweringCircuit S σ where
  numNodes := C.numNodes
  gates k := (C.gates k).mapRing φ
  output := C.output

@[simp] theorem numNodes_mapRing (φ : R → S) (C : PoweringCircuit R σ) :
    (C.mapRing φ).numNodes = C.numNodes := rfl

@[simp] theorem gates_mapRing (φ : R → S) (C : PoweringCircuit R σ) (k : Fin C.numNodes) :
    (C.mapRing φ).gates k = (C.gates k).mapRing φ := rfl

@[simp] theorem output_mapRing (φ : R → S) (C : PoweringCircuit R σ) :
    (C.mapRing φ).output = C.output := rfl

@[simp] theorem internalGateCount_mapRing (φ : R → S) (C : PoweringCircuit R σ) :
    (C.mapRing φ).internalGateCount = C.internalGateCount := by
  simp only [internalGateCount_eq, mapRing, PoweringGate.isInternal_mapRing]

@[simp] theorem nonSumGateCount_mapRing (φ : R → S) (C : PoweringCircuit R σ) :
    (C.mapRing φ).nonSumGateCount = C.nonSumGateCount := by
  simp only [nonSumGateCount_eq, mapRing, PoweringGate.isProdPow_mapRing]

@[simp] theorem nonAddSize_mapRing (φ : R → S) (C : PoweringCircuit R σ) :
    (C.mapRing φ).nonAddSize = C.nonAddSize := by
  simp only [nonAddSize_eq, mapRing, PoweringGate.isSum_mapRing]

@[simp] theorem wireCount_mapRing (φ : R → S) (C : PoweringCircuit R σ) :
    (C.mapRing φ).wireCount = C.wireCount := by
  simp only [wireCount_eq, mapRing, PoweringGate.wireCount_mapRing]

@[simp] theorem altFanIn_mapRing (φ : R → S) (C : PoweringCircuit R σ) :
    (C.mapRing φ).altFanIn = C.altFanIn := by
  simp only [altFanIn_eq, mapRing, PoweringGate.effFanIn_mapRing]

@[simp] theorem nodeDepth_mapRing (φ : R → S) (C : PoweringCircuit R σ) (k : Fin C.numNodes) :
    (C.mapRing φ).nodeDepth k = C.nodeDepth k :=
  nodeDepth_eq_of_same_graph C (C.mapRing φ) rfl (fun _ => PoweringGate.isInternal_mapRing _ _)
    (fun _ => PoweringGate.wireTargets_mapRing _ _) k

@[simp] theorem depth_mapRing (φ : R → S) (C : PoweringCircuit R σ) :
    (C.mapRing φ).depth = C.depth :=
  C.nodeDepth_mapRing φ C.output

@[simp] theorem nodeProdDepth_mapRing (φ : R → S) (C : PoweringCircuit R σ) (k : Fin C.numNodes) :
    (C.mapRing φ).nodeProdDepth k = C.nodeProdDepth k :=
  nodeProdDepth_eq_of_same_graph C (C.mapRing φ) rfl (fun _ => PoweringGate.isProdPow_mapRing _ _)
    (fun _ => PoweringGate.wireTargets_mapRing _ _) k

@[simp] theorem prodDepth_mapRing (φ : R → S) (C : PoweringCircuit R σ) :
    (C.mapRing φ).prodDepth = C.prodDepth :=
  C.nodeProdDepth_mapRing φ C.output

@[simp] theorem nodeAltDepth_mapRing (φ : R → S) (C : PoweringCircuit R σ) (k : Fin C.numNodes) :
    (C.mapRing φ).nodeAltDepth k = C.nodeAltDepth k :=
  nodeAltDepth_eq_of_same_graph C (C.mapRing φ) rfl (fun _ => PoweringGate.isSum_mapRing _ _)
    (fun _ => PoweringGate.isProdPow_mapRing _ _)
    (fun _ => PoweringGate.wireTargets_mapRing _ _) k

@[simp] theorem altDepth_mapRing (φ : R → S) (C : PoweringCircuit R σ) :
    (C.mapRing φ).altDepth = C.altDepth :=
  C.nodeAltDepth_mapRing φ C.output

@[simp] theorem nodeDegreeBound_mapRing (φ : R → S) (C : PoweringCircuit R σ)
    (k : Fin C.numNodes) : (C.mapRing φ).nodeDegreeBound k = C.nodeDegreeBound k :=
  foldNodes_eq_of_same_numNodes C (C.mapRing φ) rfl _ _ (fun k prev => by
    cases hk : C.gates k <;> simp [mapRing, hk, List.map_map, Function.comp_def]) k

@[simp] theorem totalDegreeBound_mapRing (φ : R → S) (C : PoweringCircuit R σ) :
    (C.mapRing φ).totalDegreeBound = C.totalDegreeBound :=
  C.nodeDegreeBound_mapRing φ C.output

@[simp] theorem isStrictAlt_mapRing (φ : R → S) (C : PoweringCircuit R σ) :
    (C.mapRing φ).IsStrictAlt ↔ C.IsStrictAlt := by
  simp only [isStrictAlt_iff, mapRing, PoweringGate.mapRing_eq_sum_iff,
    PoweringGate.mapRing_eq_prodPow_iff, PoweringGate.isSum_mapRing, PoweringGate.isProdPow_mapRing]
  constructor
  · rintro ⟨hs, hp⟩
    exact ⟨fun k c ws hk p hp' => hs k (φ c) _ ⟨c, ws, hk, rfl, rfl⟩ _ (List.mem_map_of_mem hp'),
      fun k s ws hk p hp' => hp k (φ s) ws ⟨s, hk, rfl⟩ p hp'⟩
  · rintro ⟨hs, hp⟩
    refine ⟨fun k c ws ⟨c₀, ws₀, hk, _, hws⟩ p hp' => ?_,
      fun k s ws ⟨s₀, hk, _⟩ p hp' => hp k s₀ ws hk p hp'⟩
    rw [← hws] at hp'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp'
    exact hs k c₀ ws₀ hk q hq

@[simp] theorem hasPosExponents_mapRing (φ : R → S) (C : PoweringCircuit R σ) :
    (C.mapRing φ).HasPosExponents ↔ C.HasPosExponents := by
  simp only [hasPosExponents_iff, mapRing, PoweringGate.mapRing_eq_prodPow_iff]
  exact ⟨fun h k s ws hk p hp => h k (φ s) ws ⟨s, hk, rfl⟩ p hp,
    fun h k _ ws ⟨s₀, hk, _⟩ p hp => h k s₀ ws hk p hp⟩

@[simp] theorem isSimple_mapRing (φ : R → S) (C : PoweringCircuit R σ) :
    (C.mapRing φ).IsSimple ↔ C.IsSimple := by
  simp only [isSimple_iff, mapRing, PoweringGate.wireTargets_mapRing]

theorem IsStandardSumProd.mapRing [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    {C : PoweringCircuit R σ} (h : C.IsStandardSumProd) : (C.mapRing φ).IsStandardSumProd := by
  rw [isStandardSumProd_iff] at h ⊢
  refine ⟨fun k c ws hk => ?_, fun k s ws hk => ?_⟩
  · obtain ⟨c₀, ws₀, hg, hc, _⟩ := PoweringGate.mapRing_eq_sum_iff.mp hk
    rw [← hc, h.left k c₀ ws₀ hg, map_zero]
  · obtain ⟨s₀, hg, hs⟩ := PoweringGate.mapRing_eq_prodPow_iff.mp hk
    have ⟨hs₀, hw⟩ := h.right k s₀ ws hg
    exact ⟨by rw [← hs, hs₀, map_one], hw⟩

theorem evalNodeWith_mapRing {A : Type w} [CommSemiring A] (φ : R → S) (constMap : S → A)
    (varMap : σ → A) (C : PoweringCircuit R σ) (k : Fin C.numNodes) :
    (C.mapRing φ).evalNodeWith constMap varMap k = C.evalNodeWith (constMap ∘ φ) varMap k :=
  foldNodes_eq_of_same_numNodes C (C.mapRing φ) rfl _ _
    (fun k prev => PoweringGate.evalWith_mapRing φ constMap varMap prev (C.gates k)) k

/-- Base change commutes with node evaluation for every semiring homomorphism `φ : R →+* S`. -/
theorem evalNode_mapRing [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (C : PoweringCircuit R σ) (k : Fin C.numNodes) :
    MvPolynomial.map φ (C.evalNode k) = (C.mapRing φ).evalNode k := by
  have h := C.map_evalNodeWith (MvPolynomial.map φ) MvPolynomial.C MvPolynomial.X k
  have h' : MvPolynomial.map φ (C.evalNode k) =
      C.evalNodeWith (MvPolynomial.C ∘ φ) MvPolynomial.X k := by
    simpa only [evalNode, Function.comp_def, MvPolynomial.map_C, MvPolynomial.map_X] using h
  exact h'.trans (C.evalNodeWith_mapRing φ MvPolynomial.C MvPolynomial.X k).symm

/-- Universal base-change law: `MvPolynomial.map φ C.eval = (C.mapRing φ).eval`. -/
theorem eval_mapRing [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (C : PoweringCircuit R σ) :
    MvPolynomial.map φ C.eval = (C.mapRing φ).eval :=
  C.evalNode_mapRing φ C.output

/-- Rename input variables of `C` along `f : σ → τ`. -/
@[expose] def renameVars (f : σ → τ) (C : PoweringCircuit R σ) : PoweringCircuit R τ where
  numNodes := C.numNodes
  gates k := (C.gates k).renameVars f
  output := C.output

@[simp] theorem numNodes_renameVars (f : σ → τ) (C : PoweringCircuit R σ) :
    (C.renameVars f).numNodes = C.numNodes := rfl

@[simp] theorem gates_renameVars (f : σ → τ) (C : PoweringCircuit R σ) (k : Fin C.numNodes) :
    (C.renameVars f).gates k = (C.gates k).renameVars f := rfl

@[simp] theorem output_renameVars (f : σ → τ) (C : PoweringCircuit R σ) :
    (C.renameVars f).output = C.output := rfl

@[simp] theorem internalGateCount_renameVars (f : σ → τ) (C : PoweringCircuit R σ) :
    (C.renameVars f).internalGateCount = C.internalGateCount := by
  simp only [internalGateCount_eq, renameVars, PoweringGate.isInternal_renameVars]

@[simp] theorem nonSumGateCount_renameVars (f : σ → τ) (C : PoweringCircuit R σ) :
    (C.renameVars f).nonSumGateCount = C.nonSumGateCount := by
  simp only [nonSumGateCount_eq, renameVars, PoweringGate.isProdPow_renameVars]

@[simp] theorem nonAddSize_renameVars (f : σ → τ) (C : PoweringCircuit R σ) :
    (C.renameVars f).nonAddSize = C.nonAddSize := by
  simp only [nonAddSize_eq, renameVars, PoweringGate.isSum_renameVars]

@[simp] theorem wireCount_renameVars (f : σ → τ) (C : PoweringCircuit R σ) :
    (C.renameVars f).wireCount = C.wireCount := by
  simp only [wireCount_eq, renameVars, PoweringGate.wireCount_renameVars]

@[simp] theorem altFanIn_renameVars (f : σ → τ) (C : PoweringCircuit R σ) :
    (C.renameVars f).altFanIn = C.altFanIn := by
  simp only [altFanIn_eq, renameVars, PoweringGate.effFanIn_renameVars]

@[simp] theorem nodeDepth_renameVars (f : σ → τ) (C : PoweringCircuit R σ) (k : Fin C.numNodes) :
    (C.renameVars f).nodeDepth k = C.nodeDepth k :=
  nodeDepth_eq_of_same_graph C (C.renameVars f) rfl
    (fun _ => PoweringGate.isInternal_renameVars _ _)
    (fun _ => PoweringGate.wireTargets_renameVars _ _) k

@[simp] theorem depth_renameVars (f : σ → τ) (C : PoweringCircuit R σ) :
    (C.renameVars f).depth = C.depth :=
  C.nodeDepth_renameVars f C.output

@[simp] theorem nodeProdDepth_renameVars (f : σ → τ) (C : PoweringCircuit R σ)
    (k : Fin C.numNodes) : (C.renameVars f).nodeProdDepth k = C.nodeProdDepth k :=
  nodeProdDepth_eq_of_same_graph C (C.renameVars f) rfl
    (fun _ => PoweringGate.isProdPow_renameVars _ _)
    (fun _ => PoweringGate.wireTargets_renameVars _ _) k

@[simp] theorem prodDepth_renameVars (f : σ → τ) (C : PoweringCircuit R σ) :
    (C.renameVars f).prodDepth = C.prodDepth :=
  C.nodeProdDepth_renameVars f C.output

@[simp] theorem nodeAltDepth_renameVars (f : σ → τ) (C : PoweringCircuit R σ)
    (k : Fin C.numNodes) : (C.renameVars f).nodeAltDepth k = C.nodeAltDepth k :=
  nodeAltDepth_eq_of_same_graph C (C.renameVars f) rfl (fun _ => PoweringGate.isSum_renameVars _ _)
    (fun _ => PoweringGate.isProdPow_renameVars _ _)
    (fun _ => PoweringGate.wireTargets_renameVars _ _) k

@[simp] theorem altDepth_renameVars (f : σ → τ) (C : PoweringCircuit R σ) :
    (C.renameVars f).altDepth = C.altDepth :=
  C.nodeAltDepth_renameVars f C.output

@[simp] theorem nodeDegreeBound_renameVars (f : σ → τ) (C : PoweringCircuit R σ)
    (k : Fin C.numNodes) : (C.renameVars f).nodeDegreeBound k = C.nodeDegreeBound k :=
  foldNodes_eq_of_same_numNodes C (C.renameVars f) rfl _ _ (fun k prev => by
    cases hk : C.gates k <;> simp [renameVars, hk]) k

@[simp] theorem totalDegreeBound_renameVars (f : σ → τ) (C : PoweringCircuit R σ) :
    (C.renameVars f).totalDegreeBound = C.totalDegreeBound :=
  C.nodeDegreeBound_renameVars f C.output

@[simp] theorem isStandardSumProd_renameVars [Zero R] [One R] (f : σ → τ)
    (C : PoweringCircuit R σ) : (C.renameVars f).IsStandardSumProd ↔ C.IsStandardSumProd := by
  simp only [isStandardSumProd_iff, renameVars, PoweringGate.renameVars_eq_sum_iff,
    PoweringGate.renameVars_eq_prodPow_iff]

@[simp] theorem isStrictAlt_renameVars (f : σ → τ) (C : PoweringCircuit R σ) :
    (C.renameVars f).IsStrictAlt ↔ C.IsStrictAlt := by
  simp only [isStrictAlt_iff, renameVars, PoweringGate.renameVars_eq_sum_iff,
    PoweringGate.renameVars_eq_prodPow_iff, PoweringGate.isSum_renameVars,
    PoweringGate.isProdPow_renameVars]

@[simp] theorem hasPosExponents_renameVars (f : σ → τ) (C : PoweringCircuit R σ) :
    (C.renameVars f).HasPosExponents ↔ C.HasPosExponents := by
  simp only [hasPosExponents_iff, renameVars, PoweringGate.renameVars_eq_prodPow_iff]

@[simp] theorem isSimple_renameVars (f : σ → τ) (C : PoweringCircuit R σ) :
    (C.renameVars f).IsSimple ↔ C.IsSimple := by
  simp only [isSimple_iff, renameVars, PoweringGate.wireTargets_renameVars]

theorem evalNodeWith_renameVars {A : Type w} [CommSemiring A] (f : σ → τ) (constMap : R → A)
    (varMap : τ → A) (C : PoweringCircuit R σ) (k : Fin C.numNodes) :
    (C.renameVars f).evalNodeWith constMap varMap k = C.evalNodeWith constMap (varMap ∘ f) k :=
  foldNodes_eq_of_same_numNodes C (C.renameVars f) rfl _ _
    (fun k prev => PoweringGate.evalWith_renameVars f constMap varMap prev (C.gates k)) k

/-- Variable renaming commutes with node evaluation. -/
theorem evalNode_renameVars [CommSemiring R] (f : σ → τ) (C : PoweringCircuit R σ)
    (k : Fin C.numNodes) : MvPolynomial.rename f (C.evalNode k) = (C.renameVars f).evalNode k := by
  have h := C.map_evalNodeWith (MvPolynomial.rename f).toRingHom MvPolynomial.C MvPolynomial.X k
  have h' : MvPolynomial.rename f (C.evalNode k) =
      C.evalNodeWith MvPolynomial.C (MvPolynomial.X ∘ f) k := by
    simpa only [evalNode, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Function.comp_def,
      MvPolynomial.rename_C, MvPolynomial.rename_X] using h
  exact h'.trans (C.evalNodeWith_renameVars f MvPolynomial.C MvPolynomial.X k).symm

/-- Variable renaming law: `MvPolynomial.rename f C.eval = (C.renameVars f).eval`. -/
theorem eval_renameVars [CommSemiring R] (f : σ → τ) (C : PoweringCircuit R σ) :
    MvPolynomial.rename f C.eval = (C.renameVars f).eval :=
  C.evalNode_renameVars f C.output

/-- Simultaneously specialize variables of `C` to constants in `R` (`Sum.inl`) or renamed
variables in `τ` (`Sum.inr`). -/
@[expose] def assignVars (g : σ → R ⊕ τ) (C : PoweringCircuit R σ) : PoweringCircuit R τ where
  numNodes := C.numNodes
  gates k := (C.gates k).assignVars g
  output := C.output

@[simp] theorem numNodes_assignVars (g : σ → R ⊕ τ) (C : PoweringCircuit R σ) :
    (C.assignVars g).numNodes = C.numNodes := rfl

@[simp] theorem gates_assignVars (g : σ → R ⊕ τ) (C : PoweringCircuit R σ) (k : Fin C.numNodes) :
    (C.assignVars g).gates k = (C.gates k).assignVars g := rfl

@[simp] theorem output_assignVars (g : σ → R ⊕ τ) (C : PoweringCircuit R σ) :
    (C.assignVars g).output = C.output := rfl

@[simp] theorem internalGateCount_assignVars (g : σ → R ⊕ τ) (C : PoweringCircuit R σ) :
    (C.assignVars g).internalGateCount = C.internalGateCount := by
  simp only [internalGateCount_eq, assignVars, PoweringGate.isInternal_assignVars]

@[simp] theorem nonSumGateCount_assignVars (g : σ → R ⊕ τ) (C : PoweringCircuit R σ) :
    (C.assignVars g).nonSumGateCount = C.nonSumGateCount := by
  simp only [nonSumGateCount_eq, assignVars, PoweringGate.isProdPow_assignVars]

@[simp] theorem nonAddSize_assignVars (g : σ → R ⊕ τ) (C : PoweringCircuit R σ) :
    (C.assignVars g).nonAddSize = C.nonAddSize := by
  simp only [nonAddSize_eq, assignVars, PoweringGate.isSum_assignVars]

@[simp] theorem wireCount_assignVars (g : σ → R ⊕ τ) (C : PoweringCircuit R σ) :
    (C.assignVars g).wireCount = C.wireCount := by
  simp only [wireCount_eq, assignVars, PoweringGate.wireCount_assignVars]

@[simp] theorem altFanIn_assignVars (g : σ → R ⊕ τ) (C : PoweringCircuit R σ) :
    (C.assignVars g).altFanIn = C.altFanIn := by
  simp only [altFanIn_eq, assignVars, PoweringGate.effFanIn_assignVars]

@[simp] theorem nodeDepth_assignVars (g : σ → R ⊕ τ) (C : PoweringCircuit R σ)
    (k : Fin C.numNodes) : (C.assignVars g).nodeDepth k = C.nodeDepth k :=
  nodeDepth_eq_of_same_graph C (C.assignVars g) rfl
    (fun _ => PoweringGate.isInternal_assignVars _ _)
    (fun _ => PoweringGate.wireTargets_assignVars _ _) k

@[simp] theorem depth_assignVars (g : σ → R ⊕ τ) (C : PoweringCircuit R σ) :
    (C.assignVars g).depth = C.depth :=
  C.nodeDepth_assignVars g C.output

@[simp] theorem nodeProdDepth_assignVars (g : σ → R ⊕ τ) (C : PoweringCircuit R σ)
    (k : Fin C.numNodes) : (C.assignVars g).nodeProdDepth k = C.nodeProdDepth k :=
  nodeProdDepth_eq_of_same_graph C (C.assignVars g) rfl
    (fun _ => PoweringGate.isProdPow_assignVars _ _)
    (fun _ => PoweringGate.wireTargets_assignVars _ _) k

@[simp] theorem prodDepth_assignVars (g : σ → R ⊕ τ) (C : PoweringCircuit R σ) :
    (C.assignVars g).prodDepth = C.prodDepth :=
  C.nodeProdDepth_assignVars g C.output

@[simp] theorem nodeAltDepth_assignVars (g : σ → R ⊕ τ) (C : PoweringCircuit R σ)
    (k : Fin C.numNodes) : (C.assignVars g).nodeAltDepth k = C.nodeAltDepth k :=
  nodeAltDepth_eq_of_same_graph C (C.assignVars g) rfl (fun _ => PoweringGate.isSum_assignVars _ _)
    (fun _ => PoweringGate.isProdPow_assignVars _ _)
    (fun _ => PoweringGate.wireTargets_assignVars _ _) k

@[simp] theorem altDepth_assignVars (g : σ → R ⊕ τ) (C : PoweringCircuit R σ) :
    (C.assignVars g).altDepth = C.altDepth :=
  C.nodeAltDepth_assignVars g C.output

theorem nodeDegreeBound_assignVars_le (g : σ → R ⊕ τ) (C : PoweringCircuit R σ)
    (k : Fin C.numNodes) : (C.assignVars g).nodeDegreeBound k ≤ C.nodeDegreeBound k := by
  induction k using C.node_induction with
  | step k ih =>
    unfold nodeDegreeBound
    rw [(C.assignVars g).foldNodes_eq _ k, C.foldNodes_eq _ k]
    dsimp only [assignVars]
    cases hk : C.gates k with
    | const c => simp [PoweringGate.assignVars_const]
    | var x =>
      cases hx : g x with
      | inl c => simp [PoweringGate.assignVars_var_inl hx]
      | inr y => simp [PoweringGate.assignVars_var_inr hx]
    | sum c wires =>
      simp only [PoweringGate.assignVars_sum]
      exact foldr_max_map_mono le_rfl fun p _ => ih p.fst
    | prodPow s wires =>
      simp only [PoweringGate.assignVars_prodPow]
      exact List.sum_le_sum fun p _ => Nat.mul_le_mul_left p.snd (ih p.fst)

theorem totalDegreeBound_assignVars_le (g : σ → R ⊕ τ) (C : PoweringCircuit R σ) :
    (C.assignVars g).totalDegreeBound ≤ C.totalDegreeBound :=
  C.nodeDegreeBound_assignVars_le g C.output

@[simp] theorem isStandardSumProd_assignVars [Zero R] [One R] (g : σ → R ⊕ τ)
    (C : PoweringCircuit R σ) : (C.assignVars g).IsStandardSumProd ↔ C.IsStandardSumProd := by
  simp only [isStandardSumProd_iff, assignVars, PoweringGate.assignVars_eq_sum_iff,
    PoweringGate.assignVars_eq_prodPow_iff]

@[simp] theorem isStrictAlt_assignVars (g : σ → R ⊕ τ) (C : PoweringCircuit R σ) :
    (C.assignVars g).IsStrictAlt ↔ C.IsStrictAlt := by
  simp only [isStrictAlt_iff, assignVars, PoweringGate.assignVars_eq_sum_iff,
    PoweringGate.assignVars_eq_prodPow_iff, PoweringGate.isSum_assignVars,
    PoweringGate.isProdPow_assignVars]

@[simp] theorem hasPosExponents_assignVars (g : σ → R ⊕ τ) (C : PoweringCircuit R σ) :
    (C.assignVars g).HasPosExponents ↔ C.HasPosExponents := by
  simp only [hasPosExponents_iff, assignVars, PoweringGate.assignVars_eq_prodPow_iff]

@[simp] theorem isSimple_assignVars (g : σ → R ⊕ τ) (C : PoweringCircuit R σ) :
    (C.assignVars g).IsSimple ↔ C.IsSimple := by
  simp only [isSimple_iff, assignVars, PoweringGate.wireTargets_assignVars]

/-- Pure renaming via `Sum.inr ∘ f` agrees with `renameVars f`. -/
theorem assignVars_inr (f : σ → τ) (C : PoweringCircuit R σ) :
    C.assignVars (Sum.inr ∘ f) = C.renameVars f := by
  cases C with | mk n gs o =>
  simp only [assignVars, renameVars, PoweringCircuit.mk.injEq, heq_eq_eq, true_and, and_true]
  funext k
  cases gs k <;> rfl

theorem evalNodeWith_assignVars {A : Type w} [CommSemiring A] (g : σ → R ⊕ τ) (constMap : R → A)
    (varMap : τ → A) (C : PoweringCircuit R σ) (k : Fin C.numNodes) :
    (C.assignVars g).evalNodeWith constMap varMap k =
      C.evalNodeWith constMap (Sum.elim constMap varMap ∘ g) k :=
  foldNodes_eq_of_same_numNodes C (C.assignVars g) rfl _ _
    (fun k prev => PoweringGate.evalWith_assignVars g constMap varMap prev (C.gates k)) k

/-- Simultaneous specialization commutes with node evaluation. -/
theorem evalNode_assignVars [CommSemiring R] (g : σ → R ⊕ τ) (C : PoweringCircuit R σ)
    (k : Fin C.numNodes) :
    MvPolynomial.aeval (Sum.elim MvPolynomial.C MvPolynomial.X ∘ g) (C.evalNode k) =
      (C.assignVars g).evalNode k := by
  rw [C.aeval_evalNode _ k]
  exact (C.evalNodeWith_assignVars g MvPolynomial.C MvPolynomial.X k).symm

/-- Simultaneous specialization law for `PoweringCircuit.eval`. -/
theorem eval_assignVars [CommSemiring R] (g : σ → R ⊕ τ) (C : PoweringCircuit R σ) :
    MvPolynomial.aeval (Sum.elim MvPolynomial.C MvPolynomial.X ∘ g) C.eval =
      (C.assignVars g).eval :=
  C.evalNode_assignVars g C.output

/-! ### Topological compilation from arbitrary rank-acyclic DAGs (`ofAcyclic`) -/

/-- Under `Tuple.sort rank`, a strictly smaller rank maps to a strictly earlier index. -/
theorem sort_symm_lt_of_rank_lt {m : ℕ} (rank : Fin m → ℕ) {u k : Fin m}
    (h : rank u < rank (Tuple.sort rank k)) : ((Tuple.sort rank).symm u).val < k.val := by
  by_contra hle
  have hle' : k ≤ (Tuple.sort rank).symm u := Nat.not_lt.mp hle
  have hmono := Tuple.monotone_sort rank hle'
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at hmono
  omega

/-- Compile an arbitrary powering DAG on `Fin m` with a strict topological ranking
`rank : Fin m → ℕ` (decreasing strictly along every incoming wire) into a topologically ordered
`PoweringCircuit` by sorting vertices along `Tuple.sort rank`. -/
@[expose] def ofAcyclic (m : ℕ) (gates : Fin m → PoweringGate R σ m) (output : Fin m)
    (rank : Fin m → ℕ)
    (hacyclic : ∀ v : Fin m, ∀ u ∈ (gates v).wireTargets, rank u < rank v) :
    PoweringCircuit R σ where
  numNodes := m
  gates k :=
    (gates (Tuple.sort rank k)).reindex (Tuple.sort rank).symm fun u hu =>
      sort_symm_lt_of_rank_lt rank (hacyclic (Tuple.sort rank k) u hu)
  output := (Tuple.sort rank).symm output

@[simp] theorem numNodes_ofAcyclic (m : ℕ) (gates : Fin m → PoweringGate R σ m) (output : Fin m)
    (rank : Fin m → ℕ)
    (hacyclic : ∀ v : Fin m, ∀ u ∈ (gates v).wireTargets, rank u < rank v) :
    (ofAcyclic m gates output rank hacyclic).numNodes = m := rfl

@[simp] theorem output_ofAcyclic (m : ℕ) (gates : Fin m → PoweringGate R σ m) (output : Fin m)
    (rank : Fin m → ℕ)
    (hacyclic : ∀ v : Fin m, ∀ u ∈ (gates v).wireTargets, rank u < rank v) :
    (ofAcyclic m gates output rank hacyclic).output = (Tuple.sort rank).symm output := rfl

theorem wireCount_ofAcyclic (m : ℕ) (gates : Fin m → PoweringGate R σ m) (output : Fin m)
    (rank : Fin m → ℕ)
    (hacyclic : ∀ v : Fin m, ∀ u ∈ (gates v).wireTargets, rank u < rank v) :
    (ofAcyclic m gates output rank hacyclic).wireCount = ∑ v : Fin m, (gates v).wireCount := by
  simp only [wireCount_eq, ofAcyclic, PoweringGate.wireCount_reindex]
  exact Equiv.sum_comp (Tuple.sort rank) fun v => (gates v).wireCount

private theorem card_filter_sort_eq {m : ℕ} (rank : Fin m → ℕ) (p : Fin m → Bool) :
    (Finset.univ.filter fun k : Fin m => p (Tuple.sort rank k)).card =
      (Finset.univ.filter fun v : Fin m => p v).card := by
  refine Finset.card_bij (fun k _ => Tuple.sort rank k) ?_ ?_ ?_
  · intro k hk
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hk
  · intro a _ b _ h
    exact (Tuple.sort rank).injective h
  · intro v hv
    refine ⟨(Tuple.sort rank).symm v, ?_, (Tuple.sort rank).apply_symm_apply v⟩
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] using hv

theorem internalGateCount_ofAcyclic (m : ℕ) (gates : Fin m → PoweringGate R σ m) (output : Fin m)
    (rank : Fin m → ℕ)
    (hacyclic : ∀ v : Fin m, ∀ u ∈ (gates v).wireTargets, rank u < rank v) :
    (ofAcyclic m gates output rank hacyclic).internalGateCount =
      (Finset.univ.filter fun v : Fin m => (gates v).isInternal).card := by
  simp only [internalGateCount_eq, ofAcyclic, PoweringGate.isInternal_reindex]
  exact card_filter_sort_eq rank fun v => (gates v).isInternal

theorem nonSumGateCount_ofAcyclic (m : ℕ) (gates : Fin m → PoweringGate R σ m) (output : Fin m)
    (rank : Fin m → ℕ)
    (hacyclic : ∀ v : Fin m, ∀ u ∈ (gates v).wireTargets, rank u < rank v) :
    (ofAcyclic m gates output rank hacyclic).nonSumGateCount =
      (Finset.univ.filter fun v : Fin m => (gates v).isProdPow).card := by
  simp only [nonSumGateCount_eq, ofAcyclic, PoweringGate.isProdPow_reindex]
  exact card_filter_sort_eq rank fun v => (gates v).isProdPow

theorem nonAddSize_ofAcyclic (m : ℕ) (gates : Fin m → PoweringGate R σ m) (output : Fin m)
    (rank : Fin m → ℕ)
    (hacyclic : ∀ v : Fin m, ∀ u ∈ (gates v).wireTargets, rank u < rank v) :
    (ofAcyclic m gates output rank hacyclic).nonAddSize =
      (Finset.univ.filter fun v : Fin m => !(gates v).isSum).card := by
  simp only [nonAddSize_eq, ofAcyclic, PoweringGate.isSum_reindex]
  exact card_filter_sort_eq rank fun v => !(gates v).isSum

theorem altFanIn_ofAcyclic (m : ℕ) (gates : Fin m → PoweringGate R σ m) (output : Fin m)
    (rank : Fin m → ℕ)
    (hacyclic : ∀ v : Fin m, ∀ u ∈ (gates v).wireTargets, rank u < rank v) :
    (ofAcyclic m gates output rank hacyclic).altFanIn =
      Finset.univ.sup fun v : Fin m => (gates v).effFanIn := by
  simp only [altFanIn_eq, ofAcyclic, PoweringGate.effFanIn_reindex]
  refine le_antisymm
    (Finset.sup_le fun k _ =>
      Finset.le_sup (f := fun v : Fin m => (gates v).effFanIn)
        (Finset.mem_univ (Tuple.sort rank k)))
    (Finset.sup_le fun v _ => ?_)
  simpa using Finset.le_sup (f := fun k : Fin m => (gates (Tuple.sort rank k)).effFanIn)
    (Finset.mem_univ ((Tuple.sort rank).symm v))

/-- Any valuation `val : Fin m → A` satisfying the local gate equations of an acyclic DAG agrees
with `evalNodeWith` on `ofAcyclic` at every sorted node. -/
theorem evalNodeWith_ofAcyclic_of_forall {A : Type w} [CommSemiring A] (constMap : R → A)
    (varMap : σ → A) (m : ℕ) (gates : Fin m → PoweringGate R σ m) (output : Fin m)
    (rank : Fin m → ℕ)
    (hacyclic : ∀ v : Fin m, ∀ u ∈ (gates v).wireTargets, rank u < rank v)
    (val : Fin m → A)
    (hval : ∀ v : Fin m, val v = (gates v).evalWith constMap varMap val) (k : Fin m) :
    (ofAcyclic m gates output rank hacyclic).evalNodeWith constMap varMap k =
      val (Tuple.sort rank k) := by
  induction k using (ofAcyclic m gates output rank hacyclic).node_induction with
  | step k ih =>
    rw [evalNodeWith_eq]
    change ((gates (Tuple.sort rank k)).reindex (Tuple.sort rank).symm _).evalWith
      constMap varMap _ = val (Tuple.sort rank k)
    rw [PoweringGate.evalWith_reindex _ constMap varMap _ _ _ val, ← hval]
    intro u hu
    have hlt := sort_symm_lt_of_rank_lt rank (hacyclic (Tuple.sort rank k) u hu)
    have hih := ih ⟨((Tuple.sort rank).symm u).val, hlt⟩
    have hval_u :
        Tuple.sort rank ⟨((Tuple.sort rank).symm u).val, Nat.lt_trans hlt k.isLt⟩ = u := by
      have hfin :
          (⟨((Tuple.sort rank).symm u).val, Nat.lt_trans hlt k.isLt⟩ : Fin m) =
            (Tuple.sort rank).symm u := Fin.ext rfl
      rw [hfin, Equiv.apply_symm_apply]
    exact hih.trans (congrArg val hval_u)

/-- Any formal polynomial valuation satisfying the local gate equations of an acyclic DAG evaluates
at `output` to `(ofAcyclic ...).eval`. -/
theorem eval_ofAcyclic_of_forall [CommSemiring R] (m : ℕ) (gates : Fin m → PoweringGate R σ m)
    (output : Fin m) (rank : Fin m → ℕ)
    (hacyclic : ∀ v : Fin m, ∀ u ∈ (gates v).wireTargets, rank u < rank v)
    (val : Fin m → MvPolynomial σ R)
    (hval : ∀ v : Fin m, val v = (gates v).evalWith MvPolynomial.C MvPolynomial.X val) :
    (ofAcyclic m gates output rank hacyclic).eval = val output := by
  rw [eval_eq, output_ofAcyclic]
  change (ofAcyclic m gates output rank hacyclic).evalNodeWith MvPolynomial.C MvPolynomial.X
    ((Tuple.sort rank).symm output) = val output
  rw [evalNodeWith_ofAcyclic_of_forall MvPolynomial.C MvPolynomial.X m gates output rank
    hacyclic val hval ((Tuple.sort rank).symm output), Equiv.apply_symm_apply]

/-- Conversely, evaluating `ofAcyclic` back through `(Tuple.sort rank).symm` satisfies every local
gate equation of the original acyclic DAG. -/
theorem evalNode_ofAcyclic_eq [CommSemiring R] (m : ℕ) (gates : Fin m → PoweringGate R σ m)
    (output : Fin m) (rank : Fin m → ℕ)
    (hacyclic : ∀ v : Fin m, ∀ u ∈ (gates v).wireTargets, rank u < rank v) (v : Fin m) :
    (ofAcyclic m gates output rank hacyclic).evalNode ((Tuple.sort rank).symm v) =
      (gates v).evalWith MvPolynomial.C MvPolynomial.X
        (fun u =>
          (ofAcyclic m gates output rank hacyclic).evalNode ((Tuple.sort rank).symm u)) := by
  set C := ofAcyclic m gates output rank hacyclic
  set k := (Tuple.sort rank).symm v
  have hk : Tuple.sort rank k = v := Equiv.apply_symm_apply _ _
  rw [C.evalNode_eq k]
  change ((gates (Tuple.sort rank k)).reindex (Tuple.sort rank).symm _).evalWith
      MvPolynomial.C MvPolynomial.X _ = _
  rw [PoweringGate.evalWith_reindex _ MvPolynomial.C MvPolynomial.X _ _ _
    (fun u => C.evalNode ((Tuple.sort rank).symm u))]
  · rw [hk]
  · intro u _
    rfl

/-- If every internal gate has positive rank (`1 ≤ rank v`), then node depth in `ofAcyclic` is at
most `rank`. -/
theorem nodeDepth_ofAcyclic_le_rank (m : ℕ) (gates : Fin m → PoweringGate R σ m) (output : Fin m)
    (rank : Fin m → ℕ)
    (hacyclic : ∀ v : Fin m, ∀ u ∈ (gates v).wireTargets, rank u < rank v)
    (hpos : ∀ v : Fin m, (gates v).isInternal = true → 1 ≤ rank v) (k : Fin m) :
    (ofAcyclic m gates output rank hacyclic).nodeDepth k ≤ rank (Tuple.sort rank k) := by
  induction k using (ofAcyclic m gates output rank hacyclic).node_induction with
  | step k ih =>
    let hlt_fn : ∀ u ∈ (gates (Tuple.sort rank k)).wireTargets,
        ((Tuple.sort rank).symm u).val < k.val :=
      fun u hu => sort_symm_lt_of_rank_lt rank (hacyclic (Tuple.sort rank k) u hu)
    rw [nodeDepth, foldNodes_eq]
    change (if ((gates (Tuple.sort rank k)).reindex (Tuple.sort rank).symm hlt_fn).isInternal then
      (((gates (Tuple.sort rank k)).reindex (Tuple.sort rank).symm hlt_fn).wireTargets.map
        fun j => (ofAcyclic m gates output rank hacyclic).nodeDepth
          ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩).foldr max 0 + 1 else 0) ≤ _
    rw [PoweringGate.isInternal_reindex]
    split_ifs with hint
    · have hrank : 1 ≤ rank (Tuple.sort rank k) := hpos (Tuple.sort rank k) hint
      have hfold :
          (((gates (Tuple.sort rank k)).reindex (Tuple.sort rank).symm hlt_fn).wireTargets.map
            fun j => (ofAcyclic m gates output rank hacyclic).nodeDepth
              ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩).foldr max 0 ≤
          rank (Tuple.sort rank k) - 1 := by
        refine foldr_max_le (Nat.zero_le _) fun y hy => ?_
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
        obtain ⟨u, hu, hju⟩ := PoweringGate.exists_mem_wireTargets_of_mem_reindex
          (Tuple.sort rank).symm (gates (Tuple.sort rank k)) hlt_fn hj
        have hlt := hacyclic (Tuple.sort rank k) u hu
        have hEq : (⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ : Fin m) = (Tuple.sort rank).symm u :=
          Fin.ext hju.symm
        have hrank_eq :
            rank (Tuple.sort rank ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) = rank u := by
          rw [hEq, Equiv.apply_symm_apply]
        have hih' : (ofAcyclic m gates output rank hacyclic).nodeDepth
            ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ ≤ rank u :=
          (ih j).trans_eq hrank_eq
        omega
      omega
    · exact Nat.zero_le _

/-- Circuit depth of `ofAcyclic` is bounded by `rank output` when internal gates have rank `≥ 1`. -/
theorem depth_ofAcyclic_le_rank (m : ℕ) (gates : Fin m → PoweringGate R σ m) (output : Fin m)
    (rank : Fin m → ℕ)
    (hacyclic : ∀ v : Fin m, ∀ u ∈ (gates v).wireTargets, rank u < rank v)
    (hpos : ∀ v : Fin m, (gates v).isInternal = true → 1 ≤ rank v) :
    (ofAcyclic m gates output rank hacyclic).depth ≤ rank output := by
  simpa [depth_eq, output_ofAcyclic] using
    nodeDepth_ofAcyclic_le_rank m gates output rank hacyclic hpos ((Tuple.sort rank).symm output)

/-! ### Exact bridge from `SPCircuit` -/

section SPCircuitBridge

/-- Map a wire of an `N`-input, `S`-gate circuit to its node index in `Fin (N + S)`: input `i`
maps to `Fin.castAdd S i`, and gate `g` maps to `Fin.natAdd N g`. -/
private abbrev spWireToNode {N S : ℕ} : Wire N S → Fin (N + S)
  | .input i => Fin.castAdd S i
  | .gate g => Fin.natAdd N g

private theorem spWireToNode_lt_of_line {K : Type u} {N S : ℕ}
    (p : Program (sigmaPiSignature K) N S) (g : Fin S)
    (a : Fin ((sigmaPiSignature K).Arity (p.lines g).op)) :
    (spWireToNode ((p.lines g).wires a)).val < N + g.val := by
  cases hw : (p.lines g).wires a with
  | input i =>
    simp only [spWireToNode, Fin.val_castAdd]
    exact Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right N g.val)
  | gate j =>
    simp only [spWireToNode, Fin.val_natAdd]
    exact Nat.add_lt_add_left (p.lt_of_lines_wires_eq_gate g a j hw) N

private theorem spWireToNode_injective {N S : ℕ} : Function.Injective (@spWireToNode N S) := by
  intro w₁ w₂ h
  cases w₁ with
  | input i₁ =>
    cases w₂ with
    | input i₂ =>
      simp only [spWireToNode] at h
      exact congrArg Wire.input (Fin.ext (by simpa using congrArg Fin.val h))
    | gate g₂ =>
      have hval := congrArg Fin.val h
      simp only [spWireToNode, Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
  | gate g₁ =>
    cases w₂ with
    | input i₂ =>
      have hval := congrArg Fin.val h
      simp only [spWireToNode, Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
    | gate g₂ =>
      have hval := congrArg Fin.val h
      simp only [spWireToNode, Fin.val_natAdd] at hval
      exact congrArg Wire.gate (Fin.ext (by omega))

private def spLineToGate {K : Type u} [Zero K] [One K] {N S idx : ℕ}
    (op : SigmaPiOp K) (wires : Fin op.arity → Wire N S)
    (hlt : ∀ a, (spWireToNode (wires a)).val < idx) : PoweringGate K (Fin N) idx :=
  match op, wires, hlt with
  | .add m c, wires, hlt =>
    .sum 0 (List.ofFn fun a : Fin m => (⟨(spWireToNode (wires a)).val, hlt a⟩, c a))
  | .mul m, wires, hlt =>
    .prodPow 1 (List.ofFn fun a : Fin m => (⟨(spWireToNode (wires a)).val, hlt a⟩, 1))
  | .const a, _, _ => .const a

private theorem foldr_max_ofFn {m : ℕ} (f : Fin m → ℕ) :
    (List.ofFn f).foldr max 0 = Finset.univ.sup f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.ofFn_succ, List.foldr_cons, ih, Fin.univ_succ, Finset.sup_cons, Finset.sup_map]
    rfl

/-- Embed an unbounded-fan-in `SPCircuit K N` directly into a `PoweringCircuit K (Fin N)` with
`N + C.size` nodes: the first `N` nodes are the input variables and the remaining `C.size` nodes
are the program's gates. -/
def ofSPCircuit {K : Type u} [Zero K] [One K] {N : ℕ} (C : SPCircuit K N) :
    PoweringCircuit K (Fin N) where
  numNodes := N + C.size
  gates k :=
    if h : k.val < N then
      .var ⟨k.val, h⟩
    else
      have hsub : k.val - N < C.size := by have := k.isLt; omega
      have hge : N + (k.val - N) = k.val := by omega
      spLineToGate (C.program.lines ⟨k.val - N, hsub⟩).op
        (C.program.lines ⟨k.val - N, hsub⟩).wires fun a =>
          Nat.lt_of_lt_of_eq (spWireToNode_lt_of_line C.program ⟨k.val - N, hsub⟩ a) hge
  output := spWireToNode (C.outputs 0)

@[simp] theorem numNodes_ofSPCircuit {K : Type u} [Zero K] [One K] {N : ℕ} (C : SPCircuit K N) :
    (ofSPCircuit C).numNodes = N + C.size := by rfl

private abbrev spNode {K : Type u} [Zero K] [One K] {N : ℕ} (C : SPCircuit K N)
    (w : Wire N C.size) : Fin (ofSPCircuit C).numNodes :=
  spWireToNode w

private theorem gates_ofSPCircuit_input {K : Type u} [Zero K] [One K] {N : ℕ} (C : SPCircuit K N)
    (i : Fin N) : (ofSPCircuit C).gates (spNode C (.input i)) = .var i := by
  simp only [ofSPCircuit, spNode, spWireToNode, Fin.val_castAdd, i.isLt, ↓reduceDIte, Fin.eta]

private theorem spLineToGate_congr {K : Type u} [Zero K] [One K] {N S idx : ℕ}
    (p : Program (sigmaPiSignature K) N S) {g₁ g₂ : Fin S} (h : g₁ = g₂)
    (h₁ : ∀ a, (spWireToNode ((p.lines g₁).wires a)).val < idx)
    (h₂ : ∀ a, (spWireToNode ((p.lines g₂).wires a)).val < idx) :
    spLineToGate (p.lines g₁).op (p.lines g₁).wires h₁ =
      spLineToGate (p.lines g₂).op (p.lines g₂).wires h₂ := by
  subst h
  rfl

private theorem gates_ofSPCircuit_gate {K : Type u} [Zero K] [One K] {N : ℕ} (C : SPCircuit K N)
    (g : Fin C.size) :
    (ofSPCircuit C).gates (spNode C (.gate g)) =
      spLineToGate (C.program.lines g).op (C.program.lines g).wires
        (spWireToNode_lt_of_line C.program g) := by
  have hnot : ¬ (N + g.val < N) := by omega
  simp only [ofSPCircuit, spNode, spWireToNode, Fin.val_natAdd, hnot, ↓reduceDIte]
  exact spLineToGate_congr C.program (Fin.ext (Nat.add_sub_cancel_left N g.val)) _ _

private theorem spLineToGate_evalWith {K : Type u} [CommSemiring K] {N S idx : ℕ}
    (op : SigmaPiOp K) (wires : Fin op.arity → Wire N S)
    (hlt : ∀ a, (spWireToNode (wires a)).val < idx) (prev : Fin idx → MvPolynomial (Fin N) K) :
    (spLineToGate op wires hlt).evalWith MvPolynomial.C MvPolynomial.X prev =
      sigmaPiInterpretationWith K MvPolynomial.C op
        (fun a => prev ⟨(spWireToNode (wires a)).val, hlt a⟩) := by
  cases op with
  | add m c =>
    simp only [spLineToGate, PoweringGate.evalWith_sum, map_zero, zero_add, List.map_ofFn,
      sigmaPiInterpretationWith_add, Function.comp_def]
    rw [List.sum_ofFn]
  | mul m =>
    simp only [spLineToGate, PoweringGate.evalWith_prodPow, map_one, one_mul, List.map_ofFn,
      sigmaPiInterpretationWith_mul, Function.comp_def, pow_one]
    rw [List.prod_ofFn]
  | const a =>
    simp only [spLineToGate, PoweringGate.evalWith_const, sigmaPiInterpretationWith_const]

private theorem evalNode_ofSPCircuit_wire {K : Type u} [CommSemiring K] {N : ℕ}
    (C : SPCircuit K N) (w : Wire N C.size) :
    (ofSPCircuit C).evalNode (spNode C w) =
      C.program.trace (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X w := by
  refine C.program.wire_induction (P := fun w =>
    (ofSPCircuit C).evalNode (spNode C w) =
      C.program.trace (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X w)
    (fun i => ?_) (fun g ih => ?_) w
  · rw [(ofSPCircuit C).evalNode_var (gates_ofSPCircuit_input C i), Program.trace_input]
  · rw [Program.trace_gate, (ofSPCircuit C).evalNode_eq, gates_ofSPCircuit_gate C g,
      spLineToGate_evalWith]
    congr 1
    funext a
    exact ih a

/-- Exact evaluation bridge: `ofSPCircuit C` computes the same formal polynomial as `C`. -/
@[simp] theorem eval_ofSPCircuit {K : Type u} [CommSemiring K] {N : ℕ} (C : SPCircuit K N) :
    (ofSPCircuit C).eval = C.polynomial :=
  evalNode_ofSPCircuit_wire C (C.outputs 0)

private theorem spLineToGate_prodDepth {K : Type u} [Zero K] [One K] {N S idx : ℕ}
    (op : SigmaPiOp K) (wires : Fin op.arity → Wire N S)
    (hlt : ∀ a, (spWireToNode (wires a)).val < idx) (prev : Fin idx → ℕ) :
    (if (spLineToGate op wires hlt).isProdPow then
        ((spLineToGate op wires hlt).wireTargets.map prev).foldr max 0 + 1
      else ((spLineToGate op wires hlt).wireTargets.map prev).foldr max 0) =
      (Finset.univ.sup fun a => prev ⟨(spWireToNode (wires a)).val, hlt a⟩) + op.mulCost := by
  cases op with
  | add m c =>
    simp only [spLineToGate, PoweringGate.isProdPow_sum, Bool.false_eq_true, ↓reduceIte,
      PoweringGate.wireTargets_sum, List.map_ofFn, SigmaPiOp.mulCost_add, add_zero,
      Function.comp_def]
    exact foldr_max_ofFn _
  | mul m =>
    simp only [spLineToGate, PoweringGate.isProdPow_prodPow, ↓reduceIte,
      PoweringGate.wireTargets_prodPow, List.map_ofFn, SigmaPiOp.mulCost_mul, Function.comp_def]
    rw [foldr_max_ofFn]
  | const a =>
    simp [spLineToGate, SigmaPiOp.mulCost_const]

private theorem nodeProdDepth_ofSPCircuit_wire {K : Type u} [Zero K] [One K] {N : ℕ}
    (C : SPCircuit K N) (w : Wire N C.size) :
    (ofSPCircuit C).nodeProdDepth (spNode C w) =
      C.program.wireDepthsWith SigmaPiOp.mulCost w := by
  refine C.program.wire_induction (P := fun w =>
    (ofSPCircuit C).nodeProdDepth (spNode C w) =
      C.program.wireDepthsWith SigmaPiOp.mulCost w)
    (fun i => ?_) (fun g ih => ?_) w
  · rw [(ofSPCircuit C).nodeProdDepth_var (gates_ofSPCircuit_input C i),
      Program.wireDepthsWith_input]
  · rw [Program.wireDepthsWith_gateWire, Program.depthsWith_eq_depthWith_lines,
      Line.depthWith_eq_sup, nodeProdDepth, foldNodes_eq, gates_ofSPCircuit_gate C g,
      spLineToGate_prodDepth]
    congr 1
    refine Finset.sup_congr rfl fun a _ => ?_
    exact ih a

/-- `ofSPCircuit C` has the exact same product depth as `C`. -/
@[simp] theorem prodDepth_ofSPCircuit {K : Type u} [Zero K] [One K] {N : ℕ} (C : SPCircuit K N) :
    (ofSPCircuit C).prodDepth = C.productDepth := by
  rw [prodDepth_eq, SPCircuit.productDepth, Circuit.depthWith_eq_sup]
  have h1 : Finset.univ.sup (fun j : Fin 1 =>
      C.program.wireDepthsWith SigmaPiOp.mulCost (C.outputs j)) =
      C.program.wireDepthsWith SigmaPiOp.mulCost (C.outputs 0) := by
    simp [Finset.univ_unique]
  rw [h1]
  exact nodeProdDepth_ofSPCircuit_wire C (C.outputs 0)

private theorem spLineToGate_depth_le {K : Type u} [Zero K] [One K] {N S idx : ℕ}
    (op : SigmaPiOp K) (wires : Fin op.arity → Wire N S)
    (hlt : ∀ a, (spWireToNode (wires a)).val < idx) (prev : Fin idx → ℕ) :
    (if (spLineToGate op wires hlt).isInternal then
        ((spLineToGate op wires hlt).wireTargets.map prev).foldr max 0 + 1
      else 0) ≤
      (Finset.univ.sup fun a => prev ⟨(spWireToNode (wires a)).val, hlt a⟩) + 1 := by
  cases op with
  | add m c =>
    simp only [spLineToGate, PoweringGate.isInternal_sum, ↓reduceIte,
      PoweringGate.wireTargets_sum, List.map_ofFn, Function.comp_def]
    rw [foldr_max_ofFn]
  | mul m =>
    simp only [spLineToGate, PoweringGate.isInternal_prodPow, ↓reduceIte,
      PoweringGate.wireTargets_prodPow, List.map_ofFn, Function.comp_def]
    rw [foldr_max_ofFn]
  | const a =>
    simp [spLineToGate]

private theorem nodeDepth_ofSPCircuit_wire_le {K : Type u} [Zero K] [One K] {N : ℕ}
    (C : SPCircuit K N) (w : Wire N C.size) :
    (ofSPCircuit C).nodeDepth (spNode C w) ≤ C.program.wireDepths w := by
  refine C.program.wire_induction (P := fun w =>
    (ofSPCircuit C).nodeDepth (spNode C w) ≤ C.program.wireDepths w)
    (fun i => ?_) (fun g ih => ?_) w
  · rw [(ofSPCircuit C).nodeDepth_var (gates_ofSPCircuit_input C i)]
    exact Nat.zero_le _
  · rw [← Program.wireDepthsWith_one, Program.wireDepthsWith_gateWire,
      Program.depthsWith_eq_depthWith_lines, Line.depthWith_eq_sup, nodeDepth, foldNodes_eq,
      gates_ofSPCircuit_gate C g]
    refine (spLineToGate_depth_le _ _ _ _).trans (Nat.add_le_add_right ?_ 1)
    refine Finset.sup_mono_fun fun a _ => ?_
    change (ofSPCircuit C).nodeDepth (spNode C ((C.program.lines g).wires a)) ≤ _
    simpa only [Program.wireDepthsWith_one] using ih a

/-- Circuit depth of `ofSPCircuit C` is at most the depth of `C`. -/
theorem depth_ofSPCircuit_le {K : Type u} [Zero K] [One K] {N : ℕ} (C : SPCircuit K N) :
    (ofSPCircuit C).depth ≤ C.depth := by
  rw [depth_eq, ← Circuit.depthWith_one, Circuit.depthWith_eq_sup]
  have h1 : Finset.univ.sup (fun j : Fin 1 =>
      C.program.wireDepthsWith 1 (C.outputs j)) =
      C.program.wireDepths (C.outputs 0) := by
    simp [Finset.univ_unique]
  rw [h1]
  exact nodeDepth_ofSPCircuit_wire_le C (C.outputs 0)

/-- The internal gate count of `ofSPCircuit C` is at most `C.size` (the `N` variable nodes and any
constant leaves are not internal). -/
theorem internalGateCount_ofSPCircuit_le {K : Type u} [Zero K] [One K] {N : ℕ}
    (C : SPCircuit K N) : (ofSPCircuit C).internalGateCount ≤ C.size := by
  rw [internalGateCount_eq]
  have hsub : (Finset.univ.filter fun k : Fin (ofSPCircuit C).numNodes =>
        ((ofSPCircuit C).gates k).isInternal = true) ⊆
      Finset.univ.image (fun g : Fin C.size => spNode C (.gate g)) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hklt : k.val < N + C.size := k.isLt
    by_cases hlt : k.val < N
    · have hk' : k = spNode C (.input ⟨k.val, hlt⟩) := Fin.ext rfl
      rw [hk', gates_ofSPCircuit_input] at hk
      simp at hk
    · refine Finset.mem_image.mpr ⟨⟨k.val - N, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      simp only [spNode, spWireToNode, Fin.val_natAdd]
      omega
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

private theorem spLineToGate_wireCount {K : Type u} [Zero K] [One K] {N S idx : ℕ}
    (op : SigmaPiOp K) (wires : Fin op.arity → Wire N S)
    (hlt : ∀ a, (spWireToNode (wires a)).val < idx) :
    (spLineToGate op wires hlt).wireCount = op.arity := by
  cases op <;> simp [spLineToGate]

/-- Total wire count of `ofSPCircuit C` equals the sum of arities of all gates in `C`. -/
theorem wireCount_ofSPCircuit {K : Type u} [Zero K] [One K] {N : ℕ} (C : SPCircuit K N) :
    (ofSPCircuit C).wireCount =
      ∑ g : Fin C.size, (sigmaPiSignature K).Arity (C.program.lines g).op := by
  rw [wireCount_eq]
  have hsum : ∑ k : Fin (ofSPCircuit C).numNodes, ((ofSPCircuit C).gates k).wireCount =
      (∑ i : Fin N, ((ofSPCircuit C).gates (spNode C (.input i))).wireCount) +
      (∑ g : Fin C.size, ((ofSPCircuit C).gates (spNode C (.gate g))).wireCount) :=
    Fin.sum_univ_add (fun k : Fin (N + C.size) => ((ofSPCircuit C).gates k).wireCount)
  rw [hsum]
  have hin : ∑ i : Fin N, ((ofSPCircuit C).gates (spNode C (.input i))).wireCount = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [gates_ofSPCircuit_input C i, PoweringGate.wireCount_var]
  rw [hin, zero_add]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [gates_ofSPCircuit_gate C g, spLineToGate_wireCount]

private theorem spLineToGate_sum_eq {K : Type u} [Zero K] [One K] {N S idx : ℕ}
    (op : SigmaPiOp K) (wires : Fin op.arity → Wire N S)
    (hlt : ∀ a, (spWireToNode (wires a)).val < idx) {c : K} {ws : List (Fin idx × K)}
    (h : spLineToGate op wires hlt = .sum c ws) : c = 0 := by
  cases op with
  | add m coef =>
    simp only [spLineToGate, PoweringGate.sum.injEq] at h
    exact h.left.symm
  | mul _ | const _ => simp [spLineToGate] at h

private theorem spLineToGate_prodPow_eq {K : Type u} [Zero K] [One K] {N S idx : ℕ}
    (op : SigmaPiOp K) (wires : Fin op.arity → Wire N S)
    (hlt : ∀ a, (spWireToNode (wires a)).val < idx) {s : K} {ws : List (Fin idx × ℕ)}
    (h : spLineToGate op wires hlt = .prodPow s ws) : s = 1 ∧ ∀ p ∈ ws, p.snd = 1 := by
  cases op with
  | mul m =>
    simp only [spLineToGate, PoweringGate.prodPow.injEq] at h
    refine ⟨h.left.symm, fun p hp => ?_⟩
    rw [← h.right] at hp
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hp
    rfl
  | add _ _ | const _ => simp [spLineToGate] at h

/-- Every circuit obtained from `ofSPCircuit` is a standard sum-product circuit. -/
theorem isStandardSumProd_ofSPCircuit {K : Type u} [Zero K] [One K] {N : ℕ}
    (C : SPCircuit K N) : (ofSPCircuit C).IsStandardSumProd := by
  rw [isStandardSumProd_iff]
  refine ⟨fun k => ?_, fun k => ?_⟩
  · refine Fin.addCases (m := N) (n := C.size) (fun i c ws hk => ?_) (fun g c ws hk => ?_) k
    · cases (gates_ofSPCircuit_input C i).symm.trans hk
    · exact spLineToGate_sum_eq _ _ _ ((gates_ofSPCircuit_gate C g).symm.trans hk)
  · refine Fin.addCases (m := N) (n := C.size) (fun i s ws hk => ?_) (fun g s ws hk => ?_) k
    · cases (gates_ofSPCircuit_input C i).symm.trans hk
    · exact spLineToGate_prodPow_eq _ _ _ ((gates_ofSPCircuit_gate C g).symm.trans hk)

/-- Every circuit obtained from `ofSPCircuit` has positive exponents. -/
theorem hasPosExponents_ofSPCircuit {K : Type u} [Zero K] [One K] {N : ℕ}
    (C : SPCircuit K N) : (ofSPCircuit C).HasPosExponents :=
  (isStandardSumProd_ofSPCircuit C).hasPosExponents

private theorem spLineToGate_prodPow_nodup {K : Type u} [Zero K] [One K] {N S idx : ℕ}
    (op : SigmaPiOp K) (wires : Fin op.arity → Wire N S)
    (hlt : ∀ a, (spWireToNode (wires a)).val < idx)
    (hmul : ∀ m, op = .mul m → Function.Injective wires)
    (hpp : (spLineToGate op wires hlt).isProdPow = true) :
    (spLineToGate op wires hlt).wireTargets.Nodup := by
  cases op with
  | add _ _ => simp [spLineToGate] at hpp
  | const _ => simp [spLineToGate] at hpp
  | mul m =>
    have hinj : Function.Injective wires := hmul m rfl
    simp only [spLineToGate, PoweringGate.wireTargets_prodPow, List.map_ofFn, Function.comp_def]
    rw [List.nodup_ofFn]
    intro a b hab
    exact hinj (spWireToNode_injective (Fin.ext (by simpa using congrArg Fin.val hab)))

/-- If `C : SPCircuit K N` is simple (`SPCircuit.IsSimple`), then every `.prodPow` gate of
`ofSPCircuit C` has pairwise distinct wire targets. -/
theorem prodPow_nodup_ofSPCircuit_of_isSimple {K : Type u} [Zero K] [One K] {N : ℕ}
    {C : SPCircuit K N} (hC : C.IsSimple) (k : Fin (ofSPCircuit C).numNodes)
    (hpp : ((ofSPCircuit C).gates k).isProdPow = true) :
    ((ofSPCircuit C).gates k).wireTargets.Nodup := by
  have hklt : k.val < N + C.size := k.isLt
  by_cases hlt : k.val < N
  · have hk : k = spNode C (.input ⟨k.val, hlt⟩) := Fin.ext rfl
    rw [hk, gates_ofSPCircuit_input] at hpp
    simp at hpp
  · let g : Fin C.size := ⟨k.val - N, by omega⟩
    have hk : k = spNode C (.gate g) := Fin.ext (by simp [spNode, spWireToNode, g]; omega)
    rw [hk, gates_ofSPCircuit_gate C g] at hpp ⊢
    exact spLineToGate_prodPow_nodup (C.program.lines g).op (C.program.lines g).wires
      (spWireToNode_lt_of_line C.program g) (hC g) hpp

end SPCircuitBridge

end PoweringCircuit

end Cslib.Circuits.Arithmetic
