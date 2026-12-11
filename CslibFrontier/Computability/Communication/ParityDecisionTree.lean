/-
Copyright (c) 2026 Karn Seth, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Operations
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.Data.BitString.Parity

/-!
# Parity decision trees and two-bit XOR protocol simulation

This module defines deterministic **parity decision trees** (`ParityDecisionTree ι β`) over
Boolean inputs `ι → Bool`, where each internal node queries the `GF(2)` parity `parityOn S x` of
a coordinate subset `S : Finset ι`, together with their complexity and simulation by two-party
communication protocols on XOR-composed functions `F(x, y) = f (x + y)` [TsangWongXieZhang2013].

## Main definitions

* `Cslib.Communication.ParityDecisionTree`: inductive syntax of parity decision trees.
* `Cslib.Communication.ParityDecisionTree.eval`, `.depth`, `.leafCount`, `.Computes`,
  `.complexity`: evaluation, worst-case parity-query depth, leaf count, and minimum-depth parity
  decision tree complexity `PDT(f)`.
* `Cslib.Communication.ParityDecisionTree.ofDecisionTree`: embedding of ordinary coordinate
  decision trees as singleton-parity trees.
* `Cslib.Communication.ParityDecisionTree.mapQueries`, `.queryList`: query-mask pullback and
  fixed-prefix parity querying with coset-dependent subtrees.
* `Cslib.Communication.ParityDecisionTree.toXorProtocol`: two-bit-per-query simulation of a parity
  decision tree on `x + y` by a deterministic two-party `Protocol`.

## Main results

* `Cslib.Communication.ParityDecisionTree.exists_computes`, `.exists_computes_complexity`:
  finiteness and witness extraction for `ParityDecisionTree.complexity`.
* `Cslib.Communication.ParityDecisionTree.ecomplexityFun_xor_le_two_mul_pdt`:
  `D^{cc}(f ∘ XOR) ≤ 2 · PDT(f)` [TsangWongXieZhang2013].

## References

* [H. Y. Tsang, C. H. Wong, N. Xie, S. Zhang, *Fourier Sparsity, Spectral Norm, and the
  Log-Rank Conjecture*][TsangWongXieZhang2013]
-/

public section

namespace Cslib.Communication

open BitString

/-- A **parity decision tree** (`PDT`) over Boolean inputs `ι → Bool` with leaves in `β`. Each
internal node queries the `GF(2)` parity `parityOn query x` of a subset `query : Finset ι` of
coordinates, branching to `ifFalse` (`0`) or `ifTrue` (`1`). -/
inductive ParityDecisionTree (ι β : Type*) : Type _
  | leaf (val : β) : ParityDecisionTree ι β
  | node (query : Finset ι) (ifFalse ifTrue : ParityDecisionTree ι β) : ParityDecisionTree ι β

namespace ParityDecisionTree

section Core

variable {ι ι' β : Type*}

/-- Evaluate a parity decision tree on input `x : ι → Bool`. -/
@[expose] def eval : ParityDecisionTree ι β → (ι → Bool) → β
  | .leaf b, _ => b
  | .node S t₀ t₁, x => if parityOn S x then t₁.eval x else t₀.eval x

/-- The depth (worst-case number of parity queries) of a parity decision tree. -/
@[expose] def depth : ParityDecisionTree ι β → ℕ
  | .leaf _ => 0
  | .node _ t₀ t₁ => 1 + max t₀.depth t₁.depth

/-- The number of leaves of a parity decision tree. -/
@[expose] def leafCount : ParityDecisionTree ι β → ℕ
  | .leaf _ => 1
  | .node _ t₀ t₁ => t₀.leafCount + t₁.leafCount

/-- Predicate asserting that `t` computes `f` on every input `x : ι → Bool`. -/
@[expose] def Computes (t : ParityDecisionTree ι β) (f : (ι → Bool) → β) : Prop :=
  ∀ x : ι → Bool, t.eval x = f x

/-- Deterministic **parity decision tree complexity** `PDT(f)`: the minimum depth of a
`ParityDecisionTree` computing `f`. Finiteness ensures the feasible set is nonempty. -/
-- Finiteness restricts the public domain; `sInf` itself does not require it.
@[expose, nolint unusedArguments]
noncomputable def complexity [Finite ι] (f : (ι → Bool) → β) : ℕ :=
  sInf {d : ℕ | ∃ t : ParityDecisionTree ι β, t.Computes f ∧ t.depth ≤ d}

/-- Embed an ordinary coordinate decision tree as a parity decision tree querying singletons
`{i}`. -/
@[expose] def ofDecisionTree : DecisionTree ι β → ParityDecisionTree ι β
  | .leaf b => .leaf b
  | .node i t₀ t₁ => .node {i} (ofDecisionTree t₀) (ofDecisionTree t₁)

@[simp]
theorem eval_ofDecisionTree (t : DecisionTree ι β) (x : ι → Bool) :
    (ofDecisionTree t).eval x = t.eval x := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
      simp only [ofDecisionTree, eval, DecisionTree.eval, parityOn_singleton]
      cases x i <;> simp [ih₀, ih₁]

@[simp]
theorem depth_ofDecisionTree (t : DecisionTree ι β) : (ofDecisionTree t).depth = t.depth := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
      simp only [ofDecisionTree, depth, DecisionTree.depth, ih₀, ih₁]
      omega

/-- Every function `(ι → Bool) → β` is computed by a parity decision tree of depth at most
`|ι|`. -/
theorem exists_computes [Fintype ι] (f : (ι → Bool) → β) :
    ∃ t : ParityDecisionTree ι β, t.Computes f ∧ t.depth ≤ Fintype.card ι := by
  obtain ⟨t, ht, hd⟩ := DecisionTree.exists_computes f
  exact ⟨ofDecisionTree t, fun x => (eval_ofDecisionTree t x).trans (ht x),
    (depth_ofDecisionTree t).le.trans hd⟩

/-- Witness extraction for `ParityDecisionTree.complexity`: there exists a tree of depth
`complexity f` computing `f`. -/
theorem exists_computes_complexity [Finite ι] (f : (ι → Bool) → β) :
    ∃ t : ParityDecisionTree ι β, t.Computes f ∧ t.depth ≤ complexity f := by
  have := Fintype.ofFinite ι
  obtain ⟨t₀, ht₀, _⟩ := exists_computes f
  have hne : {d : ℕ | ∃ t : ParityDecisionTree ι β, t.Computes f ∧ t.depth ≤ d}.Nonempty :=
    ⟨t₀.depth, t₀, ht₀, le_rfl⟩
  exact Nat.sInf_mem hne

/-- Upper bound `PDT(f) ≤ t.depth` when `t` computes `f`. -/
theorem complexity_le_of_computes [Finite ι] {f : (ι → Bool) → β} {t : ParityDecisionTree ι β}
    (ht : t.Computes f) : complexity f ≤ t.depth :=
  Nat.sInf_le ⟨t, ht, le_rfl⟩

/-- Pull back every parity query along a mask transformation `φ : Finset ι' → Finset ι`. -/
@[expose] def mapQueries (φ : Finset ι' → Finset ι) :
    ParityDecisionTree ι' β → ParityDecisionTree ι β
  | .leaf b => .leaf b
  | .node S t₀ t₁ => .node (φ S) (t₀.mapQueries φ) (t₁.mapQueries φ)

@[simp]
theorem depth_mapQueries (φ : Finset ι' → Finset ι) (t : ParityDecisionTree ι' β) :
    (t.mapQueries φ).depth = t.depth := by
  induction t with
  | leaf _ => rfl
  | node _ _ _ ih₀ ih₁ => simp [mapQueries, depth, ih₀, ih₁]

theorem eval_mapQueries (φ : Finset ι' → Finset ι) (π : (ι → Bool) → (ι' → Bool))
    (hφ : ∀ S x, parityOn (φ S) x = parityOn S (π x))
    (t : ParityDecisionTree ι' β) (x : ι → Bool) :
    (t.mapQueries φ).eval x = t.eval (π x) := by
  induction t with
  | leaf _ => rfl
  | node S t₀ t₁ ih₀ ih₁ =>
      simp only [mapQueries, eval, hφ]
      cases parityOn S (π x) <;> simp [ih₀, ih₁]

open Classical in
/-- Build a parity decision tree that queries every parity in `Ss` and then delegates each
reachable coset to `leafTree a` for an arbitrary representative `a` of that coset. -/
@[expose] noncomputable def queryList (defaultVal : β)
    (leafTree : (ι → Bool) → ParityDecisionTree ι β) :
    List (Finset ι) → List (Finset ι × Bool) → ParityDecisionTree ι β
  | [], eqs =>
      if h : ∃ a : ι → Bool, ∀ p ∈ eqs, parityOn p.1 a = p.2 then
        leafTree h.choose
      else
        .leaf defaultVal
  | S :: Ss, eqs =>
      .node S (queryList defaultVal leafTree Ss ((S, false) :: eqs))
        (queryList defaultVal leafTree Ss ((S, true) :: eqs))

theorem depth_queryList_le (defaultVal : β)
    (leafTree : (ι → Bool) → ParityDecisionTree ι β)
    (M : ℕ) (hM : ∀ a : ι → Bool, (leafTree a).depth ≤ M)
    (Ss : List (Finset ι)) (eqs : List (Finset ι × Bool)) :
    (queryList defaultVal leafTree Ss eqs).depth ≤ Ss.length + M := by
  classical
  induction Ss generalizing eqs with
  | nil =>
      simp only [queryList, List.length_nil, zero_add]
      split_ifs
      · exact hM _
      · simp [depth]
  | cons S Ss ih =>
      simp only [queryList, depth, List.length_cons]
      have h₀ := ih ((S, false) :: eqs)
      have h₁ := ih ((S, true) :: eqs)
      omega

theorem eval_queryList (defaultVal : β)
    (leafTree : (ι → Bool) → ParityDecisionTree ι β)
    (Ss : List (Finset ι)) (eqs : List (Finset ι × Bool)) (x : ι → Bool)
    (hx : ∀ p ∈ eqs, parityOn p.1 x = p.2) :
    ∃ a : ι → Bool,
      (∀ p ∈ eqs, parityOn p.1 a = p.2) ∧
      (∀ S ∈ Ss, parityOn S a = parityOn S x) ∧
      (queryList defaultVal leafTree Ss eqs).eval x = (leafTree a).eval x := by
  classical
  induction Ss generalizing eqs with
  | nil =>
      have hex : ∃ a : ι → Bool, ∀ p ∈ eqs, parityOn p.1 a = p.2 := ⟨x, hx⟩
      refine ⟨hex.choose, hex.choose_spec, by simp, ?_⟩
      simp only [queryList]
      split_ifs
      rfl
  | cons S Ss ih =>
      simp only [queryList, eval]
      have hbranch :
          (if parityOn S x then (queryList defaultVal leafTree Ss ((S, true) :: eqs)).eval x
            else (queryList defaultVal leafTree Ss ((S, false) :: eqs)).eval x) =
          (queryList defaultVal leafTree Ss ((S, parityOn S x) :: eqs)).eval x := by
        cases parityOn S x <;> rfl
      rw [hbranch]
      have hx' : ∀ p ∈ ((S, parityOn S x) :: eqs), parityOn p.1 x = p.2 := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · rfl
        · exact hx p hp
      obtain ⟨a, ha_eqs, ha_Ss, heval⟩ := ih ((S, parityOn S x) :: eqs) hx'
      refine ⟨a, fun p hp => ha_eqs p (List.mem_cons_of_mem _ hp), fun T hT => ?_, heval⟩
      rcases List.mem_cons.mp hT with rfl | hT
      · exact ha_eqs (T, parityOn T x) (List.mem_cons_self ..)
      · exact ha_Ss T hT

/-- Simulate a parity decision tree `t` on `x + y` by a two-party protocol: for each queried
parity `S`, Alice sends `parityOn S x` (1 bit) and Bob sends `parityOn S y` (1 bit), so both
recover `parityOn S (x + y) = parityOn S x + parityOn S y`. -/
@[expose] def toXorProtocol :
    ParityDecisionTree ι β → Protocol (ι → Bool) (ι → Bool) β
  | .leaf b => .output b
  | .node S t₀ t₁ =>
      .alice (parityOn S)
        (.bob (parityOn S) (toXorProtocol t₀) (toXorProtocol t₁))
        (.bob (parityOn S) (toXorProtocol t₁) (toXorProtocol t₀))

theorem depth_toXorProtocol_le (t : ParityDecisionTree ι β) :
    (toXorProtocol t).depth ≤ 2 * t.depth := by
  induction t with
  | leaf _ => simp [toXorProtocol, depth]
  | node _ t₀ t₁ ih₀ ih₁ =>
      simp only [toXorProtocol, depth, Protocol.depth]
      omega

@[simp]
theorem run_toXorProtocol (t : ParityDecisionTree ι β) (x y : ι → Bool) :
    (toXorProtocol t).run x y = t.eval (x + y) := by
  induction t with
  | leaf _ => rfl
  | node S t₀ t₁ ih₀ ih₁ =>
      simp only [toXorProtocol, Protocol.run, eval, parityOn_add]
      cases parityOn S x <;> cases parityOn S y <;> simp [ih₀, ih₁]

end Core

/-- **Two-bit parity-query simulation** ([TsangWongXieZhang2013]): the deterministic
communication complexity of `fun x y => f (x + y)` is at most twice the parity decision tree
complexity `PDT(f)`. -/
theorem ecomplexityFun_xor_le_two_mul_pdt {ι β : Type*} [Finite ι]
    (f : (ι → Bool) → β) :
    Protocol.ecomplexityFun (fun x y : ι → Bool => f (x + y)) ≤
      ((2 * ParityDecisionTree.complexity f : ℕ) : ℕ∞) := by
  obtain ⟨t, ht, htd⟩ := ParityDecisionTree.exists_computes_complexity f
  have hrun : (ParityDecisionTree.toXorProtocol t).run = fun x y : ι → Bool => f (x + y) := by
    funext x y
    simp only [ParityDecisionTree.run_toXorProtocol]
    exact ht (x + y)
  have hle := Protocol.ecomplexityFun_le_depth hrun
  exact hle.trans (by
    exact_mod_cast (ParityDecisionTree.depth_toXorProtocol_le t).trans (Nat.mul_le_mul_left 2 htd))

end ParityDecisionTree

end Cslib.Communication
