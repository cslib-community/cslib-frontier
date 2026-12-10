/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Full
public import CslibFrontier.Foundations.Combinatorics.RectangleFreeMatrix
public import CslibFrontier.Computability.Circuit.Rectifier.NormGraph
public import CslibFrontier.Computability.Circuit.Boolean.AltFormula
public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Computability.Circuit.Boolean.DepthThreeConjecture
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.Basic
public import CslibFrontier.Computability.BranchingProgram.Basic
public import Mathlib.Algebra.Module.Submodule.Defs
import CslibFrontier.Computability.Circuit.Boolean.ACC0
import CslibFrontier.Computability.Circuit.Boolean.NegationNormalForm
import CslibFrontier.Computability.Circuit.Boolean.TCSubsetNC
import CslibFrontier.Computability.Circuit.Boolean.ValiantDepthReduction
import CslibFrontier.Computability.Circuit.Formula.Composition
import CslibFrontier.Computability.Circuit.Unfolding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Tactic.LinarithCast
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.NumberTheory.Bertrand

/-!
# Extremal Graph Biclique Covers and Pudlák–Rödl Projective-Dimension Reductions

This module formalizes pure extremal-graph and linear-algebraic invariants on finite Boolean
matrices—monochromatic biclique cover number `bicliqueCoverNumber`, two-level co-biclique / star
cover cost `bipartiteStarCoverCost`, and Pudlák–Rödl bipartite projective dimension
`bipartiteProjDim`—together with unconditional non-monotone depth-2/depth-3 lower bounds and
reductions to frontier Boolean circuit lower-bound and class-separation targets.

## Mathematical overview

1. **Degree-aware Zarankiewicz biclique and co-biclique bounds** (elementary `K_{s,t}`-free
   degree bound; [PudlakRodlSavicky1988], [Jukna2012]):
   - `boolMatrixWeight_le_bicliqueCoverNumber_mul_max_deg`: if `A` avoids `s × t` all-`true`
     submatrices (`2 ≤ s, t`), then
     `boolMatrixWeight A ≤ bicliqueCoverNumber A * max ((s - 1) * maxRowWeight A)
       ((t - 1) * maxColWeight A)`.
   - `boolMatrixWeight_le_min_pow_cobiclique_of_bipartiteFree`: if `H ≤ A` and
     `bicliqueCoverNumber (H.map (!·)) ≤ d`, boolean-atom partitioning yields both the
     `3 ^ d` degree-aware bound and the `2 ^ d` global-cardinality bound.
2. **Counting non-vacuity bounds** ([PudlakRodlSavicky1988], [PudlakRodl1992]):
   - `exists_bipartiteGraph_starCoverCost_ge`: for every `N ≥ 4`, some `N × N` Boolean matrix has
     `(N - 1) / 2 < bipartiteStarCoverCost A`.
   - `exists_bipartiteGraph_projDim_zmodTwo_ge`: for every `N ≥ 8`, some `N × N` Boolean matrix has
     `Nat.sqrt ((N - 1) / 2) < bipartiteProjDim (ZMod 2) A`.
3. **Unconditional non-monotone depth-2 and bounded-middle-fan-in depth-3 bounds**:
   - `bicliqueCoverNumber_le_altFormula_two_length` and
     `boolMatrixWeight_le_altFormula_three_of_bipartiteFree` reduce non-monotone DNFs and
     depth-3 `AltFormula (m₁ + m₂) 3` formulas of middle `AND` fan-in `≤ d` to biclique and
     co-biclique covers.
   - `bicliqueCoverNumber_projectiveNormMatrix_ge` and
     `exists_normGraph_altFormula_two_and_three_lb` instantiate these bounds on Kollár–Rónyai–Szabó
     projective norm graphs ([KollarRonyaiSzabo1996]) via Bertrand primes.
4. **Two-level star-cover reductions to `SIZE-DEPTH(O(n), O(log n))` over `B₂` and
   `DepthThreeStronglyExpForP`** ([Valiant1977], [PaturiSaksZane2000], [Jukna2006]):
   - `bipartiteStarCoverCost_add_one_le_altFormula_three_size` bounds `sc₂(splitMatrix f) + 1` by
     `AltFormula.size F` for every unrestricted depth-3 `OR ∘ AND ∘ OR` formula `F`.
   - `not_linear_size_log_depth_b2_of_starCoverCost_lb` chains subexponential `sc₂(G m)` bounds into
     Valiant's depth reduction to rule out `O(n)`-size, `O(log n)`-depth `B₂` circuits.
   - `depthThreeStronglyExpForP_of_starCoverCost_exp_lb` reduces strongly exponential `sc₂(G m)`
     lower bounds for `L_G ∈ P` to `DepthThreeStronglyExpForP` via a selector-bit self-dualizing
     language handling both `OR`-rooted (`Σ₃`) and `AND`-rooted (`Π₃`) depth-3 DAGs.
5. **Characteristic-free Pudlák–Rödl projective-dimension bridge** ([PudlakRodl1992]):
   - `bipartiteProjDim_le_branchingProgram_size_add_one` proves `pd_K(splitMatrix bp.eval) ≤
     bp.size + 1` over every division ring `K` and deterministic branching program `bp`.
   - `notMem_NC_one_of_bipartiteProjDim` transfers superpolynomial `bipartiteProjDim K (G m)` to
     `∉ NC 1`, `∉ TC0`, and `∉ ACC0`.

## Main definitions

* `Cslib.maxRowWeight`, `Cslib.maxColWeight`: maximum row and column `true`-weights of a Boolean
  matrix.
* `Cslib.IsBicliqueCover`, `Cslib.bicliqueCoverNumber`: monochromatic biclique covers and `bc(A)`.
* `Cslib.CoBicliqueClause`, `Cslib.IsBipartiteStarCover`, `Cslib.bipartiteStarCoverCost`: two-level
  co-biclique / star covers and `sc₂(A)`.
* `Cslib.IsBipartiteProjRep`, `Cslib.bipartiteProjDim`: Pudlák–Rödl subspace-intersection
  representations and projective dimension `pd_K(A)`.
* `Cslib.Circuits.Boolean.splitMatrix`, `Cslib.Circuits.Boolean.languageOfBipartiteFamily`:
  bipartite truth-table matrix of a Boolean function and all-length language of a bipartite matrix
  family.

## Main results

* `Cslib.boolMatrixWeight_le_bicliqueCoverNumber_mul_max_deg`
* `Cslib.boolMatrixWeight_le_min_pow_cobiclique_of_bipartiteFree`
* `Cslib.exists_bipartiteGraph_starCoverCost_ge`
* `Cslib.exists_bipartiteGraph_projDim_zmodTwo_ge`
* `Cslib.Circuits.Boolean.bicliqueCoverNumber_le_altFormula_two_length`
* `Cslib.Circuits.Boolean.boolMatrixWeight_le_altFormula_three_of_bipartiteFree`
* `Cslib.Circuits.Boolean.bicliqueCoverNumber_projectiveNormMatrix_ge`
* `Cslib.Circuits.Boolean.exists_normGraph_altFormula_two_and_three_lb`
* `Cslib.Circuits.Boolean.bipartiteStarCoverCost_add_one_le_altFormula_three_size`
* `Cslib.Circuits.Boolean.not_linear_size_log_depth_b2_of_starCoverCost_lb`
* `Cslib.Circuits.Boolean.depthThreeStronglyExpForP_of_starCoverCost_exp_lb`
* `Cslib.Circuits.Boolean.bipartiteProjDim_le_branchingProgram_size_add_one`
* `Cslib.Circuits.Boolean.notMem_NC_one_of_bipartiteProjDim`

## References

* [S. Jukna, *On graph complexity*][Jukna2006]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
* [J. Kollár, L. Rónyai, T. Szabó, *Norm-Graphs and Bipartite Turán Numbers*][KollarRonyaiSzabo1996]
* [R. Paturi, M. E. Saks, F. Zane, *Exponential lower bounds for depth 3 Boolean
  circuits*][PaturiSaksZane2000]
* [P. Pudlák, V. Rödl, *A combinatorial approach to complexity*][PudlakRodl1992]
* [P. Pudlák, V. Rödl, P. Savický, *Graph complexity*][PudlakRodlSavicky1988]
* [L. G. Valiant, *Graph-theoretic arguments in low-level complexity*][Valiant1977]
-/

public section

namespace Cslib

open Finset

/-! ### Section 1: Monochromatic biclique covers and co-biclique atom bounds -/

/-- Maximum number of `true` entries in any row of a finite Boolean matrix `A`. -/
@[expose] def maxRowWeight {U V : Type*} [Fintype U] [Fintype V] (A : Matrix U V Bool) : ℕ :=
  univ.sup fun u : U => #(univ.filter fun v : V => A u v = true)

/-- Maximum number of `true` entries in any column of a finite Boolean matrix `A`. -/
@[expose] def maxColWeight {U V : Type*} [Fintype U] [Fintype V] (A : Matrix U V Bool) : ℕ :=
  univ.sup fun v : V => #(univ.filter fun u : U => A u v = true)

/-- A family of `k` combinatorial rectangles `X i × Y i` forms a *monochromatic biclique cover* of
`A : Matrix U V Bool` when every rectangle lies in `A⁻¹(true)` and their union covers all `true`
entries of `A` [Jukna2012]. -/
@[expose] def IsBicliqueCover {U V : Type*} (A : Matrix U V Bool) {k : ℕ}
    (X : Fin k → Set U) (Y : Fin k → Set V) : Prop :=
  (∀ i u v, u ∈ X i → v ∈ Y i → A u v = true) ∧
  (∀ u v, A u v = true → ∃ i, u ∈ X i ∧ v ∈ Y i)

private theorem isBicliqueCover_rowStars {U V : Type*} [Fintype U] (A : Matrix U V Bool) :
    let e := (Fintype.equivFin U).symm
    IsBicliqueCover A (fun i : Fin (Fintype.card U) => {e i})
      (fun i : Fin (Fintype.card U) => {v : V | A (e i) v = true}) := by
  refine ⟨fun i u v hu hv => ?_, fun u v huv => ?_⟩
  · rw [Set.mem_singleton_iff.mp hu]
    exact hv
  · refine ⟨Fintype.equivFin U u, ?_, ?_⟩
    · simp only [Set.mem_singleton_iff, Equiv.symm_apply_apply]
    · simpa only [Set.mem_ofPred_eq, Equiv.symm_apply_apply] using huv

private theorem exists_isBicliqueCover {U V : Type*} [Finite U] (A : Matrix U V Bool) :
    ∃ k : ℕ, ∃ (X : Fin k → Set U) (Y : Fin k → Set V), IsBicliqueCover A X Y := by
  let _ := Fintype.ofFinite U
  exact ⟨Fintype.card U, _, _, isBicliqueCover_rowStars A⟩

/-- The *biclique cover number* `bc(A)` of a row-finite Boolean matrix `A`: the minimum `k : ℕ`
admitting a monochromatic biclique cover of `A` by `k` rectangles [Jukna2012]. -/
noncomputable def bicliqueCoverNumber {U V : Type*} [Finite U]
    (A : Matrix U V Bool) : ℕ :=
  open scoped Classical in
  Nat.find (exists_isBicliqueCover A)

private theorem isBicliqueCover_colStars {U V : Type*} [Fintype V] (A : Matrix U V Bool) :
    let e := (Fintype.equivFin V).symm
    IsBicliqueCover A (fun j : Fin (Fintype.card V) => {u : U | A u (e j) = true})
      (fun j : Fin (Fintype.card V) => {e j}) := by
  refine ⟨fun j u v hu hv => ?_, fun u v huv => ?_⟩
  · rw [Set.mem_singleton_iff.mp hv]
    exact hu
  · refine ⟨Fintype.equivFin V v, ?_, ?_⟩
    · simpa only [Set.mem_ofPred_eq, Equiv.symm_apply_apply] using huv
    · simp only [Set.mem_singleton_iff, Equiv.symm_apply_apply]

/-- Any monochromatic biclique cover of `A` of size `k` bounds `bicliqueCoverNumber A ≤ k`. -/
theorem bicliqueCoverNumber_le_of_isBicliqueCover {U V : Type*} [Finite U]
    {A : Matrix U V Bool} {k : ℕ} {X : Fin k → Set U} {Y : Fin k → Set V}
    (hcov : IsBicliqueCover A X Y) : bicliqueCoverNumber A ≤ k :=
  open scoped Classical in
  Nat.find_min' (exists_isBicliqueCover A) ⟨X, Y, hcov⟩

/-- `bicliqueCoverNumber A` is attained by a monochromatic biclique cover of `A`. -/
theorem exists_isBicliqueCover_bicliqueCoverNumber {U V : Type*} [Finite U]
    (A : Matrix U V Bool) :
    ∃ (X : Fin (bicliqueCoverNumber A) → Set U) (Y : Fin (bicliqueCoverNumber A) → Set V),
      IsBicliqueCover A X Y :=
  open scoped Classical in
  Nat.find_spec (exists_isBicliqueCover A)

/-- Every `U × V` Boolean matrix is covered by at most `min (Fintype.card U) (Fintype.card V)`
row or column stars. -/
theorem bicliqueCoverNumber_le_min_card {U V : Type*} [Fintype U] [Fintype V]
    (A : Matrix U V Bool) :
    bicliqueCoverNumber A ≤ min (Fintype.card U) (Fintype.card V) :=
  le_min (bicliqueCoverNumber_le_of_isBicliqueCover (isBicliqueCover_rowStars A))
    (bicliqueCoverNumber_le_of_isBicliqueCover (isBicliqueCover_colStars A))

/-- Core Zarankiewicz bound on a single monochromatic rectangle `X ×ˢ Y` in `A`. -/
private theorem card_mul_le_max_deg_of_allTrue {U V : Type*} [Fintype U] [Fintype V]
    (A : Matrix U V Bool) {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t)
    (hfree : ∀ (I : Finset U) (J : Finset V), #I = s → #J = t →
      ¬ (∀ u ∈ I, ∀ v ∈ J, A u v = true))
    (X : Finset U) (Y : Finset V) (hrect : ∀ u ∈ X, ∀ v ∈ Y, A u v = true) :
    #X * #Y ≤ max ((s - 1) * maxRowWeight A) ((t - 1) * maxColWeight A) := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · simp
  rcases Y.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · simp
  by_cases hXs : #X < s
  · have hXle : #X ≤ s - 1 := (Nat.lt_iff_le_pred (Nat.zero_lt_of_lt hs)).mp hXs
    have hYsub : Y ⊆ univ.filter fun v : V => A u₀ v = true :=
      fun v hv => mem_filter.mpr ⟨mem_univ v, hrect u₀ hu₀ v hv⟩
    have hYle : #Y ≤ maxRowWeight A :=
      (card_le_card hYsub).trans
        (le_sup (f := fun u : U => #(univ.filter fun v : V => A u v = true)) (mem_univ u₀))
    exact (Nat.mul_le_mul hXle hYle).trans (le_max_left _ _)
  · have hYt : #Y < t := by
      by_contra hYge
      obtain ⟨I, hIX, hIs⟩ := exists_subset_card_eq (Nat.not_lt.mp hXs)
      obtain ⟨J, hJY, hJt⟩ := exists_subset_card_eq (Nat.not_lt.mp hYge)
      exact hfree I J hIs hJt fun u hu v hv => hrect u (hIX hu) v (hJY hv)
    have hYle : #Y ≤ t - 1 := (Nat.lt_iff_le_pred (Nat.zero_lt_of_lt ht)).mp hYt
    have hXsub : X ⊆ univ.filter fun u : U => A u v₀ = true :=
      fun u hu => mem_filter.mpr ⟨mem_univ u, hrect u hu v₀ hv₀⟩
    have hXle : #X ≤ maxColWeight A :=
      (card_le_card hXsub).trans
        (le_sup (f := fun v : V => #(univ.filter fun u : U => A u v = true)) (mem_univ v₀))
    calc #X * #Y ≤ maxColWeight A * (t - 1) := Nat.mul_le_mul hXle hYle
      _ = (t - 1) * maxColWeight A := mul_comm _ _
      _ ≤ max ((s - 1) * maxRowWeight A) ((t - 1) * maxColWeight A) := le_max_right _ _

/-- Elementary degree-aware Zarankiewicz (`K_{s,t}`-free) biclique-cover bound:
if `A : Matrix U V Bool` contains no `s × t` all-`true` submatrix (`2 ≤ s`, `2 ≤ t`), then
`boolMatrixWeight A ≤ bicliqueCoverNumber A * max ((s - 1) * maxRowWeight A)
((t - 1) * maxColWeight A)`. -/
theorem boolMatrixWeight_le_bicliqueCoverNumber_mul_max_deg
    {U V : Type*} [Fintype U] [Fintype V] (A : Matrix U V Bool) {s t : ℕ}
    (hs : 2 ≤ s) (ht : 2 ≤ t)
    (hfree : ∀ (I : Finset U) (J : Finset V), #I = s → #J = t →
      ¬ (∀ u ∈ I, ∀ v ∈ J, A u v = true)) :
    boolMatrixWeight A ≤ bicliqueCoverNumber A *
      max ((s - 1) * maxRowWeight A) ((t - 1) * maxColWeight A) := by
  classical
  obtain ⟨X, Y, hmono, hcov⟩ := exists_isBicliqueCover_bicliqueCoverNumber A
  let Xf : Fin (bicliqueCoverNumber A) → Finset U := fun i => univ.filter (· ∈ X i)
  let Yf : Fin (bicliqueCoverNumber A) → Finset V := fun i => univ.filter (· ∈ Y i)
  have hsub : (univ.filter fun p : U × V => A p.1 p.2 = true) ⊆
      univ.biUnion fun i => Xf i ×ˢ Yf i := by
    rintro ⟨u, v⟩ hp
    obtain ⟨i, hu, hv⟩ := hcov u v (mem_filter.mp hp).2
    exact mem_biUnion.mpr ⟨i, mem_univ i,
      mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ u, hu⟩, mem_filter.mpr ⟨mem_univ v, hv⟩⟩⟩
  calc boolMatrixWeight A
      ≤ #(univ.biUnion fun i => Xf i ×ˢ Yf i) := card_le_card hsub
    _ ≤ ∑ i, #(Xf i ×ˢ Yf i) := card_biUnion_le
    _ = ∑ i, #(Xf i) * #(Yf i) := sum_congr rfl fun i _ => card_product _ _
    _ ≤ ∑ _i : Fin (bicliqueCoverNumber A),
          max ((s - 1) * maxRowWeight A) ((t - 1) * maxColWeight A) := by
        refine sum_le_sum fun i _ => card_mul_le_max_deg_of_allTrue A hs ht hfree (Xf i) (Yf i) ?_
        intro u hu v hv
        exact hmono i u v (mem_filter.mp hu).2 (mem_filter.mp hv).2
    _ = bicliqueCoverNumber A *
          max ((s - 1) * maxRowWeight A) ((t - 1) * maxColWeight A) := by
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

private lemma card_biUnion_filter_card_le {W : Type*} [DecidableEq W] {d : ℕ}
    (part : (Fin d → Bool) → Finset W) (r : ℕ) :
    #((univ.filter fun a : Fin d → Bool => #(part a) ≤ r).biUnion part) ≤ 2 ^ d * r := by
  calc #((univ.filter fun a : Fin d → Bool => #(part a) ≤ r).biUnion part)
      ≤ ∑ a ∈ univ.filter (fun a : Fin d → Bool => #(part a) ≤ r), #(part a) := card_biUnion_le
    _ ≤ ∑ _a ∈ univ.filter (fun a : Fin d → Bool => #(part a) ≤ r), r :=
        sum_le_sum fun a ha => (mem_filter.mp ha).2
    _ = #(univ.filter fun a : Fin d → Bool => #(part a) ≤ r) * r := by
        rw [sum_const, smul_eq_mul]
    _ ≤ Fintype.card (Fin d → Bool) * r := Nat.mul_le_mul_right r (card_le_univ _)
    _ = 2 ^ d * r := by simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

/-- Number of coordinatewise-disjoint pairs of `d`-bit Boolean vectors equals `3 ^ d`. -/
private lemma card_disjointBoolFunPairs (d : ℕ) :
    #(univ.filter fun p : (Fin d → Bool) × (Fin d → Bool) =>
      ∀ i : Fin d, ¬ (p.1 i = true ∧ p.2 i = true)) = 3 ^ d := by
  have hcard3 : Fintype.card (Fin d → Fin 3) = 3 ^ d := by
    simp only [Fintype.card_fun, Fintype.card_fin]
  rw [← hcard3, ← card_univ]
  refine card_bij
    (fun p _ i => if p.1 i then (0 : Fin 3) else if p.2 i then 1 else 2)
    (fun _ _ => mem_univ _)
    (fun p₁ hp₁ p₂ hp₂ heq => by
      have hd₁ := (mem_filter.mp hp₁).2
      have hd₂ := (mem_filter.mp hp₂).2
      have hpair : ∀ i : Fin d, p₁.1 i = p₂.1 i ∧ p₁.2 i = p₂.2 i := fun i => by
        have hi : (if p₁.1 i then (0 : Fin 3) else if p₁.2 i then 1 else 2) =
            (if p₂.1 i then 0 else if p₂.2 i then 1 else 2) := congrFun heq i
        have h1 := hd₁ i
        have h2 := hd₂ i
        cases ha1 : p₁.1 i <;> cases hb1 : p₁.2 i <;>
          cases ha2 : p₂.1 i <;> cases hb2 : p₂.2 i
        all_goals simp only [ha1, hb1, ha2, hb2, and_self, not_true_eq_false] at h1 h2 hi
        all_goals first | contradiction | exact ⟨rfl, rfl⟩
      exact Prod.ext (funext fun i => (hpair i).1) (funext fun i => (hpair i).2))
    (fun f _ => by
      refine ⟨(fun i => decide (f i = 0), fun i => decide (f i = 1)), ?_, ?_⟩
      · refine mem_filter.mpr ⟨mem_univ _, fun i ⟨h0, h1⟩ => ?_⟩
        rw [decide_eq_true_eq] at h0 h1
        rw [h0] at h1
        exact absurd h1 (by decide)
      · ext i
        have hi : (f i).val = 0 ∨ (f i).val = 1 ∨ (f i).val = 2 := by omega
        rcases hi with h | h | h
        · have hf : f i = 0 := Fin.ext h
          simp [hf]
        · have hf : f i = 1 := Fin.ext h
          simp [hf]
        · have hf : f i = 2 := Fin.ext h
          simp [hf])

/-- Pad a `k`-rectangle biclique cover (`k ≤ d`) of `H.map (!·)` into `d` disjointness constraints
characterizing `H u v = true`. -/
private theorem exists_cobiclique_constraints_of_le {U V : Type*} [Finite U]
    (H : Matrix U V Bool) {d : ℕ} (hbc : bicliqueCoverNumber (H.map (!·)) ≤ d) :
    ∃ (X : Fin d → Set U) (Y : Fin d → Set V),
      ∀ u v, H u v = true ↔ ∀ i : Fin d, ¬ (u ∈ X i ∧ v ∈ Y i) := by
  obtain ⟨X₀, Y₀, hmono₀, hcov₀⟩ := exists_isBicliqueCover_bicliqueCoverNumber (H.map (!·))
  let k := bicliqueCoverNumber (H.map (!·))
  refine ⟨fun i => if h : i.val < k then X₀ ⟨i.val, h⟩ else ∅,
    fun i => if h : i.val < k then Y₀ ⟨i.val, h⟩ else ∅, fun u v => ?_⟩
  constructor
  · rintro hH i ⟨hu, hv⟩
    by_cases hi : i.val < k
    · simp only [hi, ↓reduceDIte] at hu hv
      have hc := hmono₀ ⟨i.val, hi⟩ u v hu hv
      simp only [Matrix.map_apply, hH, Bool.not_true, Bool.false_eq_true] at hc
    · simp only [hi, ↓reduceDIte, Set.mem_empty_iff_false] at hu
  · intro hno
    cases hH : H u v with
    | true => rfl
    | false =>
      have hc : (H.map (!·)) u v = true := by simp [hH]
      obtain ⟨i₀, hu₀, hv₀⟩ := hcov₀ u v hc
      have hi₀d : i₀.val < d := i₀.isLt.trans_le hbc
      refine False.elim (hno ⟨i₀.val, hi₀d⟩ ⟨?_, ?_⟩)
      · dsimp only
        rw [dite_eq_left i₀.isLt]
        exact hu₀
      · dsimp only
        rw [dite_eq_left i₀.isLt]
        exact hv₀

/-- Co-biclique boolean-atom partition bound [PudlakRodlSavicky1988], [Jukna2012]: if `A` avoids
`s × t` all-`true` submatrices (`2 ≤ s, t`), `H ≤ A`, and `bicliqueCoverNumber (H.map (!·)) ≤ d`,
then `boolMatrixWeight H` satisfies both the `3 ^ d` degree-aware bound and the `2 ^ d`
global-cardinality bound. -/
theorem boolMatrixWeight_le_min_pow_cobiclique_of_bipartiteFree
    {U V : Type*} [Fintype U] [Fintype V] (A H : Matrix U V Bool) {s t d : ℕ}
    (hs : 2 ≤ s) (ht : 2 ≤ t) (hHA : ∀ u v, H u v = true → A u v = true)
    (hbc : bicliqueCoverNumber (H.map (!·)) ≤ d)
    (hfree : ∀ (I : Finset U) (J : Finset V), #I = s → #J = t →
      ¬ (∀ u ∈ I, ∀ v ∈ J, A u v = true)) :
    boolMatrixWeight H ≤ min
      (3 ^ d * max ((s - 1) * maxRowWeight A) ((t - 1) * maxColWeight A))
      (2 ^ d * ((s - 1) * Fintype.card V + (t - 1) * Fintype.card U)) := by
  classical
  obtain ⟨X, Y, hH_iff⟩ := exists_cobiclique_constraints_of_le H hbc
  let atomU : U → (Fin d → Bool) := fun u i => decide (u ∈ X i)
  let atomV : V → (Fin d → Bool) := fun v i => decide (v ∈ Y i)
  let partU : (Fin d → Bool) → Finset U := fun a => univ.filter fun u => atomU u = a
  let partV : (Fin d → Bool) → Finset V := fun b => univ.filter fun v => atomV v = b
  let Disj : (Fin d → Bool) → (Fin d → Bool) → Prop :=
    fun a b => ∀ i : Fin d, ¬ (a i = true ∧ b i = true)
  have hrect_A : ∀ {a b : Fin d → Bool}, Disj a b →
      ∀ u ∈ partU a, ∀ v ∈ partV b, A u v = true := by
    intro a b hdisj u hu v hv
    have hau : atomU u = a := (mem_filter.mp hu).2
    have hbv : atomV v = b := (mem_filter.mp hv).2
    refine hHA u v ((hH_iff u v).mpr fun i ⟨hux, hvy⟩ => hdisj i ⟨?_, ?_⟩)
    · rw [← hau]; exact decide_eq_true hux
    · rw [← hbv]; exact decide_eq_true hvy
  refine le_min ?_ ?_
  · let validPairs : Finset ((Fin d → Bool) × (Fin d → Bool)) :=
      univ.filter fun p => Disj p.1 p.2
    have hcover1 : (univ.filter fun p : U × V => H p.1 p.2 = true) ⊆
        validPairs.biUnion fun p => partU p.1 ×ˢ partV p.2 := by
      rintro ⟨u, v⟩ hp
      have hno := (hH_iff u v).mp (mem_filter.mp hp).2
      refine mem_biUnion.mpr ⟨(atomU u, atomV v), mem_filter.mpr ⟨mem_univ _, fun i ⟨ha, hb⟩ =>
        hno i ⟨of_decide_eq_true ha, of_decide_eq_true hb⟩⟩, ?_⟩
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ u, rfl⟩, mem_filter.mpr ⟨mem_univ v, rfl⟩⟩
    calc boolMatrixWeight H
        ≤ #(validPairs.biUnion fun p => partU p.1 ×ˢ partV p.2) := card_le_card hcover1
      _ ≤ ∑ p ∈ validPairs, #(partU p.1 ×ˢ partV p.2) := card_biUnion_le
      _ = ∑ p ∈ validPairs, #(partU p.1) * #(partV p.2) :=
          sum_congr rfl fun _ _ => card_product _ _
      _ ≤ ∑ _p ∈ validPairs, max ((s - 1) * maxRowWeight A) ((t - 1) * maxColWeight A) :=
          sum_le_sum fun p hp =>
            card_mul_le_max_deg_of_allTrue A hs ht hfree (partU p.1) (partV p.2)
              (hrect_A (mem_filter.mp hp).2)
      _ = 3 ^ d * max ((s - 1) * maxRowWeight A) ((t - 1) * maxColWeight A) := by
          rw [sum_const, card_disjointBoolFunPairs d, smul_eq_mul]
  · let smallU : Finset U :=
      (univ.filter fun a : Fin d → Bool => #(partU a) ≤ s - 1).biUnion partU
    let smallV : Finset V :=
      (univ.filter fun b : Fin d → Bool => #(partV b) ≤ t - 1).biUnion partV
    have hcover2 : (univ.filter fun p : U × V => H p.1 p.2 = true) ⊆
        (smallU ×ˢ univ) ∪ (univ ×ˢ smallV) := by
      rintro ⟨u, v⟩ hp
      have hno := (hH_iff u v).mp (mem_filter.mp hp).2
      have hdisj : Disj (atomU u) (atomV v) := fun i ⟨ha, hb⟩ =>
        hno i ⟨of_decide_eq_true ha, of_decide_eq_true hb⟩
      by_cases hUs : #(partU (atomU u)) < s
      · refine mem_union_left _ (mem_product.mpr ⟨mem_biUnion.mpr ⟨atomU u,
          mem_filter.mpr ⟨mem_univ _, Nat.le_pred_of_lt hUs⟩,
          mem_filter.mpr ⟨mem_univ u, rfl⟩⟩, mem_univ v⟩)
      · have hVt : #(partV (atomV v)) < t := by
          by_contra hVge
          obtain ⟨I, hIU, hIs⟩ := exists_subset_card_eq (Nat.not_lt.mp hUs)
          obtain ⟨J, hJV, hJt⟩ := exists_subset_card_eq (Nat.not_lt.mp hVge)
          exact hfree I J hIs hJt fun u' hu' v' hv' => hrect_A hdisj u' (hIU hu') v' (hJV hv')
        exact mem_union_right _ (mem_product.mpr ⟨mem_univ u, mem_biUnion.mpr ⟨atomV v,
          mem_filter.mpr ⟨mem_univ _, Nat.le_pred_of_lt hVt⟩,
          mem_filter.mpr ⟨mem_univ v, rfl⟩⟩⟩)
    calc boolMatrixWeight H
        ≤ #((smallU ×ˢ (univ : Finset V)) ∪ ((univ : Finset U) ×ˢ smallV)) := card_le_card hcover2
      _ ≤ #(smallU ×ˢ (univ : Finset V)) + #((univ : Finset U) ×ˢ smallV) := card_union_le _ _
      _ = #smallU * Fintype.card V + Fintype.card U * #smallV := by
          rw [card_product, card_product, card_univ, card_univ]
      _ ≤ (2 ^ d * (s - 1)) * Fintype.card V + Fintype.card U * (2 ^ d * (t - 1)) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (card_biUnion_filter_card_le partU (s - 1)))
            (Nat.mul_le_mul_left _ (card_biUnion_filter_card_le partV (t - 1)))
      _ = 2 ^ d * ((s - 1) * Fintype.card V + (t - 1) * Fintype.card U) := by ring

/-! ### Section 2: Bipartite two-level star covers and Pudlák–Rödl projective dimension -/

/-- A single *co-biclique* `(rowSet × V) ∪ (U × colSet)` on `U × V` [PudlakRodlSavicky1988],
[Jukna2006]. -/
structure CoBicliqueClause (U V : Type*) where
  /-- Covered subset of left vertices `U`. -/
  rowSet : Set U
  /-- Covered subset of right vertices `V`. -/
  colSet : Set V

/-- Two-level union-of-intersections co-biclique cover of `A : Matrix U V Bool`. -/
@[expose] def IsBipartiteStarCover {U V : Type*} (A : Matrix U V Bool)
    (terms : List (List (CoBicliqueClause U V))) : Prop :=
  ∀ u v, A u v = true ↔ ∃ t ∈ terms, ∀ c ∈ t, u ∈ c.rowSet ∨ v ∈ c.colSet

private theorem exists_isBipartiteStarCover {U V : Type*} [Finite U] (A : Matrix U V Bool) :
    ∃ cost : ℕ, ∃ terms : List (List (CoBicliqueClause U V)),
      IsBipartiteStarCover A terms ∧ (terms.map fun t => 1 + t.length).sum ≤ cost := by
  classical
  let _ := Fintype.ofFinite U
  let terms : List (List (CoBicliqueClause U V)) :=
    (univ : Finset U).toList.map fun u => [⟨{u}, ∅⟩, ⟨∅, {v | A u v = true}⟩]
  refine ⟨(terms.map fun t => 1 + t.length).sum, terms, fun u v => ?_, le_rfl⟩
  simp only [terms, List.mem_map, Finset.mem_toList, mem_univ, true_and]
  constructor
  · intro huv
    refine ⟨[⟨{u}, ∅⟩, ⟨∅, {v' | A u v' = true}⟩], ⟨u, rfl⟩, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact Or.inl (Set.mem_singleton u)
    · rcases List.mem_cons.mp hc' with rfl | hc''
      · exact Or.inr huv
      · nomatch hc''
  · rintro ⟨_, ⟨u', rfl⟩, hall⟩
    have h1 := hall ⟨{u'}, ∅⟩ (List.mem_cons_self ..)
    have h2 := hall ⟨∅, {v' | A u' v' = true}⟩ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [Set.mem_singleton_iff, Set.mem_empty_iff_false, or_false, false_or,
      Set.mem_ofPred_eq] at h1 h2
    rwa [h1]

/-- Pure bipartite two-level co-biclique / star cover cost `sc₂(A)` on a row-finite Boolean matrix
`A` [PudlakRodlSavicky1988], [Jukna2006]: minimum of `∑_{t ∈ terms} (1 + t.length)` over all
two-level co-biclique covers `terms` of `A`. -/
noncomputable def bipartiteStarCoverCost {U V : Type*} [Finite U]
    (A : Matrix U V Bool) : ℕ :=
  open scoped Classical in
  Nat.find (exists_isBipartiteStarCover A)

/-- Any two-level co-biclique cover `terms` of `A` bounds `bipartiteStarCoverCost A`. -/
theorem bipartiteStarCoverCost_le_of_isBipartiteStarCover {U V : Type*} [Finite U]
    {A : Matrix U V Bool} {terms : List (List (CoBicliqueClause U V))}
    (hcov : IsBipartiteStarCover A terms) :
    bipartiteStarCoverCost A ≤ (terms.map fun t => 1 + t.length).sum :=
  open scoped Classical in
  Nat.find_min' (exists_isBipartiteStarCover A) ⟨terms, hcov, le_rfl⟩

/-- `bipartiteStarCoverCost A` is attained by a two-level co-biclique cover of `A`. -/
theorem exists_isBipartiteStarCover_bipartiteStarCoverCost {U V : Type*} [Finite U]
    (A : Matrix U V Bool) :
    ∃ terms : List (List (CoBicliqueClause U V)),
      IsBipartiteStarCover A terms ∧
      (terms.map fun t => 1 + t.length).sum ≤ bipartiteStarCoverCost A :=
  open scoped Classical in
  Nat.find_spec (exists_isBipartiteStarCover A)

private def starDecodeStep {N : ℕ} (u v : Fin N) (st : Bool × Bool × Bool)
    (inst : Finset (Fin N) × Finset (Fin N) × Bool) : Bool × Bool × Bool :=
  if inst.2.2 then
    (st.1 || (st.2.1 && st.2.2), true, true)
  else
    (st.1, st.2.1, st.2.2 && decide (u ∈ inst.1 ∨ v ∈ inst.2.1))

private noncomputable def starEncodeTerms {N : ℕ}
    (terms : List (List (CoBicliqueClause (Fin N) (Fin N)))) :
    List (Finset (Fin N) × Finset (Fin N) × Bool) :=
  letI := Classical.propDecidable
  terms.flatMap fun t =>
    (∅, ∅, true) :: t.map fun c => (univ.filter (· ∈ c.rowSet), univ.filter (· ∈ c.colSet), false)

private theorem length_starEncodeTerms {N : ℕ}
    (terms : List (List (CoBicliqueClause (Fin N) (Fin N)))) :
    (starEncodeTerms terms).length = (terms.map fun t => 1 + t.length).sum := by
  induction terms with
  | nil => rfl
  | cons t ts ih =>
    simp only [starEncodeTerms, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_map, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem foldl_starDecode_clauseList {N : ℕ} (u v : Fin N) (acc : Bool)
    (t : List (CoBicliqueClause (Fin N) (Fin N))) (cur : Bool) :
    letI := Classical.propDecidable
    (t.map fun c => (univ.filter (· ∈ c.rowSet), univ.filter (· ∈ c.colSet), false)).foldl
      (starDecodeStep u v) (acc, true, cur) =
      (acc, true, cur && @decide (∀ c ∈ t, u ∈ c.rowSet ∨ v ∈ c.colSet)
        (Classical.propDecidable _)) := by
  induction t generalizing cur with
  | nil =>
    simp only [List.map_nil, List.foldl_nil]
    congr 2
    have htrue : @decide (∀ c ∈ ([] : List (CoBicliqueClause (Fin N) (Fin N))),
        u ∈ c.rowSet ∨ v ∈ c.colSet) (Classical.propDecidable _) = true :=
      @decide_eq_true _ (Classical.propDecidable _) (fun _ hc => nomatch hc)
    rw [htrue, Bool.and_true]
  | cons c cs ih =>
    simp only [List.map_cons, List.foldl_cons, starDecodeStep, Bool.false_eq_true, ↓reduceIte]
    rw [ih]
    congr 2
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, @decide_eq_true_iff _ (Classical.propDecidable _),
      decide_eq_true_eq, mem_filter, mem_univ, true_and, List.mem_cons, forall_eq_or_imp]
    tauto

private theorem eval_foldl_starEncodeTerms_iff {N : ℕ} (u v : Fin N)
    (terms : List (List (CoBicliqueClause (Fin N) (Fin N)))) :
    (let st := (starEncodeTerms terms).foldl (starDecodeStep u v) (false, false, false)
     (st.1 || (st.2.1 && st.2.2)) = true) ↔
      ∃ t ∈ terms, ∀ c ∈ t, u ∈ c.rowSet ∨ v ∈ c.colSet := by
  suffices hgen : ∀ (acc inTerm cur : Bool),
      (let st := (starEncodeTerms terms).foldl (starDecodeStep u v) (acc, inTerm, cur)
       (st.1 || (st.2.1 && st.2.2)) = true) ↔
        ((acc || (inTerm && cur)) = true ∨ ∃ t ∈ terms, ∀ c ∈ t, u ∈ c.rowSet ∨ v ∈ c.colSet) by
    simpa using hgen false false false
  induction terms with
  | nil =>
    intro acc inTerm cur
    simp [starEncodeTerms]
  | cons t ts ih =>
    intro acc inTerm cur
    simp only [starEncodeTerms, List.flatMap_cons, List.foldl_append, List.foldl_cons] at ih ⊢
    have hstep0 : starDecodeStep u v (acc, inTerm, cur) (∅, ∅, true) =
        (acc || (inTerm && cur), true, true) := rfl
    rw [hstep0, foldl_starDecode_clauseList, ih]
    simp only [Bool.true_and, Bool.or_eq_true, @decide_eq_true_iff _ (Classical.propDecidable _),
      List.mem_cons, exists_eq_or_imp]
    tauto

/-- Counting non-vacuity for `bipartiteStarCoverCost` [PudlakRodlSavicky1988]: for every `N ≥ 4`,
there exists an `N × N` Boolean matrix `A` with `(N - 1) / 2 < bipartiteStarCoverCost A`. -/
theorem exists_bipartiteGraph_starCoverCost_ge {N : ℕ} (hN : 4 ≤ N) :
    ∃ A : Matrix (Fin N) (Fin N) Bool, (N - 1) / 2 < bipartiteStarCoverCost A := by
  classical
  set C := (N - 1) / 2
  by_contra hall
  push Not at hall
  let Code := Fin C → Finset (Fin N) × Finset (Fin N) × Bool
  let decode : Code → Matrix (Fin N) (Fin N) Bool := fun code =>
    Matrix.of fun u v =>
      let st := (List.ofFn code).foldl (starDecodeStep u v) (false, false, false)
      st.1 || (st.2.1 && st.2.2)
  have hsurj : Function.Surjective decode := by
    intro A
    obtain ⟨terms, hcov, hlen⟩ := exists_isBipartiteStarCover_bipartiteStarCoverCost A
    let raw := starEncodeTerms terms
    have hleC : raw.length ≤ C := by
      dsimp only [raw]
      rw [length_starEncodeTerms]
      exact hlen.trans (hall A)
    let padded : Code := fun i =>
      if h : i.val < raw.length then raw[i.val] else (univ, univ, false)
    refine ⟨padded, ?_⟩
    ext u v
    have hlist : List.ofFn padded =
        raw ++ List.replicate (C - raw.length) (univ, univ, false) := by
      apply List.ext_getElem
      · simp only [List.length_ofFn, List.length_append, List.length_replicate]
        omega
      · intro i hi1 hi2
        rw [List.getElem_ofFn]
        by_cases hi : i < raw.length
        · simp only [padded, hi, ↓reduceDIte, List.getElem_append_left hi]
        · have hge : raw.length ≤ i := Nat.not_lt.mp hi
          simp only [padded, hi, ↓reduceDIte, List.getElem_append_right hge,
            List.getElem_replicate]
    have hnoop : ∀ (k : ℕ) (st : Bool × Bool × Bool),
        (List.replicate k (univ, univ, false)).foldl (starDecodeStep u v) st = st := by
      intro k
      induction k with
      | zero => intro st; rfl
      | succ k ih =>
        intro st
        rw [List.replicate_succ, List.foldl_cons]
        have h1 : starDecodeStep u v st (univ, univ, false) = st := by
          rcases st with ⟨b1, b2, b3⟩
          simp [starDecodeStep]
        rw [h1, ih]
    rw [Bool.eq_iff_iff]
    simp only [decode, Matrix.of_apply, hlist, List.foldl_append, hnoop, raw]
    exact (eval_foldl_starEncodeTerms_iff u v terms).trans (hcov u v).symm
  have hcard_le := Fintype.card_le_of_surjective decode hsurj
  have hcard_code : Fintype.card Code = 2 ^ ((2 * N + 1) * C) := by
    simp only [Code, Fintype.card_fun, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin,
      Fintype.card_bool]
    have hbase : 2 ^ N * (2 ^ N * 2) = 2 ^ (2 * N + 1) := by
      rw [← mul_assoc, ← pow_add, ← pow_succ, two_mul]
    rw [hbase, ← pow_mul]
  have hcard_mat : Fintype.card (Matrix (Fin N) (Fin N) Bool) = 2 ^ (N * N) := by
    change Fintype.card (Fin N → Fin N → Bool) = 2 ^ (N * N)
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← pow_mul]
  rw [hcard_code, hcard_mat] at hcard_le
  have hexp_lt : (2 * N + 1) * C < N * N := by
    have h2C1 : 2 * C + 1 ≤ N := by omega
    nlinarith
  exact not_lt_of_ge hcard_le (Nat.pow_lt_pow_right (by decide) hexp_lt)

/-- Subspace-intersection representation of `A : Matrix U V Bool` in `K ^ d` [PudlakRodl1992]:
`A u v = true` iff `L u ⊓ R v ≠ ⊥`. -/
@[expose] def IsBipartiteProjRep (K : Type*) [DivisionRing K] {U V : Type*}
    (A : Matrix U V Bool) (d : ℕ)
    (L : U → Submodule K (Fin d → K)) (R : V → Submodule K (Fin d → K)) : Prop :=
  ∀ u v, A u v = true ↔ L u ⊓ R v ≠ ⊥

private theorem exists_projRep_card_left (K : Type*) [DivisionRing K]
    {U V : Type*} [Fintype U] (A : Matrix U V Bool) :
    ∃ (L : U → Submodule K (Fin (Fintype.card U) → K))
      (R : V → Submodule K (Fin (Fintype.card U) → K)),
      IsBipartiteProjRep K A (Fintype.card U) L R := by
  classical
  let e : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
  let L : U → Submodule K (Fin (Fintype.card U) → K) :=
    fun u => Submodule.span K {Pi.single (e u) (1 : K)}
  let R : V → Submodule K (Fin (Fintype.card U) → K) :=
    fun v =>
      { carrier := {w | ∀ u : U, A u v = false → w (e u) = 0}
        add_mem' := fun ha hb u hu => by simp [ha u hu, hb u hu]
        zero_mem' := fun _ _ => rfl
        smul_mem' := fun c _ hx u hu => by simp [hx u hu] }
  refine ⟨L, R, fun u v => ?_⟩
  constructor
  · intro huv hbot
    let x : Fin (Fintype.card U) → K := Pi.single (e u) (1 : K)
    have hxL : x ∈ L u := Submodule.subset_span (Set.mem_singleton x)
    have hxR : x ∈ R v := fun u' hu' => by
      have hne : e u' ≠ e u := fun h => by
        rw [e.injective h, huv] at hu'
        cases hu'
      simp only [x, Pi.single_eq_of_ne hne]
    have hx0 : x = 0 := (Submodule.mem_bot K).mp (hbot ▸ ⟨hxL, hxR⟩)
    have h10 : (1 : K) = 0 := by simpa [x] using congrFun hx0 (e u)
    exact one_ne_zero h10
  · intro hne
    obtain ⟨z, hz, hzne⟩ := (Submodule.ne_bot_iff _).mp hne
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz.1
    cases huv : A u v with
    | true => rfl
    | false =>
      have hc0 : c = 0 := by
        have hz0 : (c • Pi.single (e u) (1 : K)) (e u) = 0 := hz.2 u huv
        simpa using hz0
      exact False.elim (hzne (by simp [hc0]))

private theorem exists_isBipartiteProjRep (K : Type*) [DivisionRing K]
    {U V : Type*} [Finite U] (A : Matrix U V Bool) :
    ∃ d : ℕ, ∃ (L : U → Submodule K (Fin d → K)) (R : V → Submodule K (Fin d → K)),
      IsBipartiteProjRep K A d L R := by
  let _ := Fintype.ofFinite U
  exact ⟨Fintype.card U, exists_projRep_card_left K A⟩

/-- **Pudlák–Rödl bipartite projective dimension** `pd_K(A)` of a row-finite Boolean matrix `A` over
a division ring `K` [PudlakRodl1992]: the minimum ambient dimension `d` admitting subspaces
`L : U → Submodule K (Fin d → K)` and `R : V → Submodule K (Fin d → K)` with
`A u v = true ↔ L u ⊓ R v ≠ ⊥`. -/
noncomputable def bipartiteProjDim (K : Type*) [DivisionRing K]
    {U V : Type*} [Finite U] (A : Matrix U V Bool) : ℕ :=
  open scoped Classical in
  Nat.find (exists_isBipartiteProjRep K A)

private theorem exists_projRep_card_right (K : Type*) [DivisionRing K]
    {U V : Type*} [Fintype V] (A : Matrix U V Bool) :
    ∃ (L : U → Submodule K (Fin (Fintype.card V) → K))
      (R : V → Submodule K (Fin (Fintype.card V) → K)),
      IsBipartiteProjRep K A (Fintype.card V) L R := by
  obtain ⟨R', L', hrep⟩ := exists_projRep_card_left K A.transpose
  refine ⟨L', R', fun u v => ?_⟩
  rw [show A u v = A.transpose v u from rfl, hrep v u, inf_comm]

/-- Any subspace-intersection representation of `A` in `K ^ d` bounds `bipartiteProjDim K A ≤ d`. -/
theorem bipartiteProjDim_le_of_isBipartiteProjRep {K : Type*} [DivisionRing K]
    {U V : Type*} [Finite U] {A : Matrix U V Bool} {d : ℕ}
    {L : U → Submodule K (Fin d → K)} {R : V → Submodule K (Fin d → K)}
    (hrep : IsBipartiteProjRep K A d L R) : bipartiteProjDim K A ≤ d :=
  open scoped Classical in
  Nat.find_min' (exists_isBipartiteProjRep K A) ⟨L, R, hrep⟩

/-- `bipartiteProjDim K A` is attained by a subspace-intersection representation of `A`. -/
theorem exists_isBipartiteProjRep_bipartiteProjDim (K : Type*) [DivisionRing K]
    {U V : Type*} [Finite U] (A : Matrix U V Bool) :
    ∃ (L : U → Submodule K (Fin (bipartiteProjDim K A) → K))
      (R : V → Submodule K (Fin (bipartiteProjDim K A) → K)),
      IsBipartiteProjRep K A (bipartiteProjDim K A) L R :=
  open scoped Classical in
  Nat.find_spec (exists_isBipartiteProjRep K A)

/-- Trivial coordinate-subspace ceiling: over every division ring `K`,
`bipartiteProjDim K A ≤ min (Fintype.card U) (Fintype.card V)`. -/
theorem bipartiteProjDim_le_min_card (K : Type*) [DivisionRing K]
    {U V : Type*} [Fintype U] [Fintype V] (A : Matrix U V Bool) :
    bipartiteProjDim K A ≤ min (Fintype.card U) (Fintype.card V) := by
  obtain ⟨L₁, R₁, h₁⟩ := exists_projRep_card_left K A
  obtain ⟨L₂, R₂, h₂⟩ := exists_projRep_card_right K A
  exact le_min (bipartiteProjDim_le_of_isBipartiteProjRep h₁)
    (bipartiteProjDim_le_of_isBipartiteProjRep h₂)

/-- Counting non-vacuity for `bipartiteProjDim` over `ZMod 2` [PudlakRodl1992]: for every `N ≥ 8`,
there exists an `N × N` Boolean matrix `A` with
`Nat.sqrt ((N - 1) / 2) < bipartiteProjDim (ZMod 2) A`. -/
theorem exists_bipartiteGraph_projDim_zmodTwo_ge {N : ℕ} (hN : 8 ≤ N) :
    ∃ A : Matrix (Fin N) (Fin N) Bool,
      Nat.sqrt ((N - 1) / 2) < bipartiteProjDim (ZMod 2) A := by
  classical
  set D := Nat.sqrt ((N - 1) / 2)
  by_contra hall
  push Not at hall
  let Gen := (Fin N → Fin D → Fin D → ZMod 2) × (Fin N → Fin D → Fin D → ZMod 2)
  let decode : Gen → Matrix (Fin N) (Fin N) Bool := fun g =>
    Matrix.of fun u v =>
      decide (Submodule.span (ZMod 2) (Set.range (g.1 u)) ⊓
              Submodule.span (ZMod 2) (Set.range (g.2 v)) ≠ ⊥)
  have hspan_surj : ∀ S : Submodule (ZMod 2) (Fin D → ZMod 2),
      ∃ b : Fin D → Fin D → ZMod 2, S = Submodule.span (ZMod 2) (Set.range b) := by
    intro S
    set r := Module.finrank (ZMod 2) S
    have hr : r ≤ D := (Submodule.finrank_le S).trans_eq (Module.finrank_fin_fun (ZMod 2))
    let B := Module.finBasis (ZMod 2) S
    let b : Fin D → Fin D → ZMod 2 := fun i =>
      if h : i.val < r then (B ⟨i.val, h⟩).val else 0
    refine ⟨b, le_antisymm ?_ ?_⟩
    · intro x hx
      have hrepr := B.sum_repr ⟨x, hx⟩
      have hxval : x = ∑ j : Fin r, B.repr ⟨x, hx⟩ j • (B j).val := by
        simpa only [Submodule.coe_sum, SetLike.val_smul] using (congrArg Subtype.val hrepr).symm
      rw [hxval]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      have hjb : (B j).val = b ⟨j.val, j.isLt.trans_le hr⟩ := by simp [b, j.isLt]
      rw [hjb]
      exact Submodule.subset_span ⟨⟨j.val, j.isLt.trans_le hr⟩, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      dsimp only [b]
      split_ifs with h
      · exact (B ⟨i.val, h⟩).property
      · exact S.zero_mem
  have hsurj : Function.Surjective decode := by
    intro A
    obtain ⟨L₀, R₀, hrep₀⟩ := exists_isBipartiteProjRep_bipartiteProjDim (ZMod 2) A
    let d := bipartiteProjDim (ZMod 2) A
    have hdD : d ≤ D := hall A
    let ι : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin D → ZMod 2) :=
      { toFun := fun w i => if h : i.val < d then w ⟨i.val, h⟩ else 0
        map_add' := fun x y => by ext i; by_cases h : i.val < d <;> simp [h]
        map_smul' := fun c x => by ext i; by_cases h : i.val < d <;> simp [h] }
    have hι_inj : Function.Injective ι := by
      intro x y hxy
      ext j
      simpa only [ι, LinearMap.coe_mk, AddHom.coe_mk, j.isLt, ↓reduceDIte] using
        congrFun hxy ⟨j.val, j.isLt.trans_le hdD⟩
    choose bL hbL using fun u => hspan_surj ((L₀ u).map ι)
    choose bR hbR using fun v => hspan_surj ((R₀ v).map ι)
    refine ⟨(bL, bR), ?_⟩
    ext u v
    rw [Bool.eq_iff_iff]
    simp only [decode, Matrix.of_apply, ← hbL u, ← hbR v, decide_eq_true_eq]
    rw [hrep₀ u v, ← Submodule.map_inf ι hι_inj]
    constructor
    · intro hmap_ne h0
      rw [h0, Submodule.map_bot] at hmap_ne
      exact hmap_ne rfl
    · intro hne hbot
      obtain ⟨z, hz, hzne⟩ := (Submodule.ne_bot_iff _).mp hne
      have hmem : ι z ∈ (⊥ : Submodule (ZMod 2) (Fin D → ZMod 2)) :=
        hbot ▸ Submodule.mem_map_of_mem hz
      have hz0 : z = 0 := hι_inj (((Submodule.mem_bot _).mp hmem).trans (map_zero ι).symm)
      exact hzne hz0
  have hcard_le := Fintype.card_le_of_surjective decode hsurj
  have hz2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hcard_gen : Fintype.card Gen = 2 ^ (2 * N * (D * D)) := by
    simp only [Gen, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hz2]
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  have hcard_mat : Fintype.card (Matrix (Fin N) (Fin N) Bool) = 2 ^ (N * N) := by
    change Fintype.card (Fin N → Fin N → Bool) = 2 ^ (N * N)
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← pow_mul]
  rw [hcard_gen, hcard_mat] at hcard_le
  have hexp_lt : 2 * N * (D * D) < N * N := by
    have hD2 : D * D ≤ (N - 1) / 2 := Nat.sqrt_le ((N - 1) / 2)
    have h2D2_1 : 2 * (D * D) + 1 ≤ N := by omega
    have hmul : 2 * N * (D * D) = N * (2 * (D * D)) := by ring
    exact hmul ▸ Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  exact not_lt_of_ge hcard_le (Nat.pow_lt_pow_right (by decide) hexp_lt)

end Cslib

namespace Cslib.Circuits.Boolean

open Finset Filter Cslib.Circuits Cslib.BranchingPrograms Cslib.Complexity Turing.MultiTapeTM

/-! ### Section 3: Non-monotone depth-2 and depth-3 `AltFormula` Zarankiewicz bounds -/

/-- Bipartite `2^{m₁} × 2^{m₂}` truth-table matrix of `f : BooleanFunction (m₁ + m₂)` under the
canonical split `Fin.append u v`. -/
@[expose] def splitMatrix {m₁ m₂ : ℕ} (f : BooleanFunction (m₁ + m₂)) :
    Matrix (BitString m₁) (BitString m₂) Bool :=
  Matrix.of fun u v => f (Fin.append u v)

/-- All-length language `L_G : Language Bool` associated to a family of `2^m × 2^m` Boolean
matrices `G m`, evaluating `G (n / 2)` on the first `n / 2` bits and next `n / 2` bits of an `n`-bit
word (projecting odd slices onto `G (n / 2)` by ignoring the trailing bit). -/
@[expose] def languageOfBipartiteFamily
    (G : ∀ m : ℕ, Matrix (BitString m) (BitString m) Bool) : Language Bool :=
  Language.ofSlices fun n x =>
    G (n / 2) (fun i => x ⟨i.val, by omega⟩) (fun j => x ⟨n / 2 + j.val, by omega⟩)

private theorem slice_two_mul_languageOfBipartiteFamily
    (G : ∀ m : ℕ, Matrix (BitString m) (BitString m) Bool) (m : ℕ) (u v : BitString m) :
    (languageOfBipartiteFamily G).slice (2 * m)
      (fun k => (Fin.append u v) (Fin.cast (Nat.two_mul m) k)) = G m u v := by
  rw [languageOfBipartiteFamily, Language.slice_ofSlices]
  have hdiv : (2 * m) / 2 = m := by omega
  have hG_eq : ∀ (m' : ℕ) (hm' : m' = m) (u' v' : BitString m'),
      (∀ i : Fin m, u' (Fin.cast hm'.symm i) = u i) →
      (∀ j : Fin m, v' (Fin.cast hm'.symm j) = v j) →
      G m' u' v' = G m u v := by
    rintro m' rfl u' v' hu hv
    congr 1 <;> ext i <;> [exact hu i; exact hv i]
  refine hG_eq ((2 * m) / 2) hdiv _ _ (fun i => ?_) (fun j => ?_)
  · have hidx : Fin.cast (Nat.two_mul m)
        ⟨(Fin.cast hdiv.symm i).val, by omega⟩ = Fin.castAdd m i := by
      ext; rfl
    simpa only [hidx] using Fin.append_left u v i
  · have hidx : Fin.cast (Nat.two_mul m)
        ⟨(2 * m) / 2 + (Fin.cast hdiv.symm j).val, by omega⟩ = Fin.natAdd m j := by
      ext; dsimp only [Fin.val_cast, Fin.val_natAdd]; omega
    simpa only [hidx] using Fin.append_right u v j

private theorem fin_castAdd_or_natAdd {m₁ m₂ : ℕ} (k : Fin (m₁ + m₂)) :
    (∃ i₁ : Fin m₁, k = Fin.castAdd m₂ i₁) ∨ (∃ i₂ : Fin m₂, k = Fin.natAdd m₁ i₂) :=
  Fin.addCases (fun i₁ => Or.inl ⟨i₁, rfl⟩) (fun i₂ => Or.inr ⟨i₂, rfl⟩) k

/-- Every non-monotone DNF (`F : AltFormula (m₁ + m₂) 2` evaluated with `.or` at the root) induces
a monochromatic biclique cover of `splitMatrix (AltFormula.eval .or F)` of size `≤ F.length`. -/
theorem bicliqueCoverNumber_le_altFormula_two_length {m₁ m₂ : ℕ}
    (F : AltFormula (m₁ + m₂) 2) :
    Cslib.bicliqueCoverNumber (splitMatrix (AltFormula.eval .or F)) ≤ F.length := by
  let X : Fin F.length → Set (BitString m₁) := fun idx =>
    {u | ∀ lit ∈ F[idx.val], ∀ i₁ : Fin m₁, lit.1 = Fin.castAdd m₂ i₁ → u i₁ = lit.2}
  let Y : Fin F.length → Set (BitString m₂) := fun idx =>
    {v | ∀ lit ∈ F[idx.val], ∀ i₂ : Fin m₂, lit.1 = Fin.natAdd m₁ i₂ → v i₂ = lit.2}
  have hterm : ∀ (idx : Fin F.length) (u : BitString m₁) (v : BitString m₂),
      AltFormula.eval .and F[idx.val] (Fin.append u v) = true ↔ u ∈ X idx ∧ v ∈ Y idx := by
    intro idx u v
    simp only [AltFormula.eval, List.all_eq_true, Logic.PL.Literal.eval, beq_iff_eq, X, Y,
      Set.mem_ofPred_eq]
    constructor
    · intro hall
      refine ⟨fun lit hlit i₁ hi₁ => ?_, fun lit hlit i₂ hi₂ => ?_⟩
      · have h := hall lit hlit
        rwa [hi₁, Fin.append_left] at h
      · have h := hall lit hlit
        rwa [hi₂, Fin.append_right] at h
    · rintro ⟨hu, hv⟩ lit hlit
      rcases fin_castAdd_or_natAdd lit.1 with ⟨i₁, hi₁⟩ | ⟨i₂, hi₂⟩
      · rw [hi₁, Fin.append_left]
        exact hu lit hlit i₁ hi₁
      · rw [hi₂, Fin.append_right]
        exact hv lit hlit i₂ hi₂
  refine Cslib.bicliqueCoverNumber_le_of_isBicliqueCover (X := X) (Y := Y)
    ⟨fun idx u v hu hv => ?_, fun u v huv => ?_⟩
  · change (F.any fun t => AltFormula.eval .and t (Fin.append u v)) = true
    rw [List.any_eq_true]
    exact ⟨F[idx.val], List.getElem_mem idx.isLt, (hterm idx u v).mpr ⟨hu, hv⟩⟩
  · change (F.any fun t => AltFormula.eval .and t (Fin.append u v)) = true at huv
    rw [List.any_eq_true] at huv
    obtain ⟨t, htF, hteval⟩ := huv
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp htF
    exact ⟨⟨idx, hidx⟩, (hterm ⟨idx, hidx⟩ u v).mp hteval⟩

/-- Non-monotone bounded-middle-fan-in depth-3 `AltFormula` Zarankiewicz bound: if every middle
`AND`-branch `g ∈ F` has fan-in `≤ d` and `splitMatrix (AltFormula.eval .or F)` avoids `s × t`
all-`true` submatrices (`2 ≤ s, t`), then its weight is bounded via co-biclique atom
partitioning. -/
theorem boolMatrixWeight_le_altFormula_three_of_bipartiteFree {m₁ m₂ s t d : ℕ}
    (F : AltFormula (m₁ + m₂) 3) (hs : 2 ≤ s) (ht : 2 ≤ t)
    (hmid : ∀ g ∈ F, g.length ≤ d)
    (hfree : ∀ (I : Finset (BitString m₁)) (J : Finset (BitString m₂)), #I = s → #J = t →
      ¬ (∀ u ∈ I, ∀ v ∈ J, splitMatrix (AltFormula.eval .or F) u v = true)) :
    Cslib.boolMatrixWeight (splitMatrix (AltFormula.eval .or F)) ≤ F.length * min
      (3 ^ d * max ((s - 1) * Cslib.maxRowWeight (splitMatrix (AltFormula.eval .or F)))
                   ((t - 1) * Cslib.maxColWeight (splitMatrix (AltFormula.eval .or F))))
      (2 ^ d * ((s - 1) * 2 ^ m₂ + (t - 1) * 2 ^ m₁)) := by
  classical
  let A := splitMatrix (AltFormula.eval .or F)
  let B := min
    (3 ^ d * max ((s - 1) * Cslib.maxRowWeight A) ((t - 1) * Cslib.maxColWeight A))
    (2 ^ d * ((s - 1) * 2 ^ m₂ + (t - 1) * 2 ^ m₁))
  let H : Fin F.length → Matrix (BitString m₁) (BitString m₂) Bool :=
    fun idx => splitMatrix (AltFormula.eval .and F[idx.val])
  have hH_le_B : ∀ idx : Fin F.length, Cslib.boolMatrixWeight (H idx) ≤ B := by
    intro idx
    have hHA : ∀ u v, H idx u v = true → A u v = true := by
      intro u v huv
      change (F.any fun g => AltFormula.eval .and g (Fin.append u v)) = true
      rw [List.any_eq_true]
      exact ⟨F[idx.val], List.getElem_mem idx.isLt, huv⟩
    have hcompl :
        (H idx).map (!·) = splitMatrix (AltFormula.eval .or (AltFormula.neg F[idx.val])) := by
      ext u v
      simp only [H, splitMatrix, Matrix.map_apply, Matrix.of_apply]
      exact (AltFormula.eval_neg F[idx.val] .and (Fin.append u v)).symm
    have hbc : Cslib.bicliqueCoverNumber ((H idx).map (!·)) ≤ d := by
      rw [hcompl]
      have hlen : (AltFormula.neg F[idx.val]).length = F[idx.val].length := List.length_map _
      exact (bicliqueCoverNumber_le_altFormula_two_length _).trans
        (hlen.le.trans (hmid F[idx.val] (List.getElem_mem idx.isLt)))
    simpa only [B, BitString.card] using
      Cslib.boolMatrixWeight_le_min_pow_cobiclique_of_bipartiteFree A (H idx) hs ht hHA hbc hfree
  have hcover : (univ.filter fun p : BitString m₁ × BitString m₂ => A p.1 p.2 = true) ⊆
      univ.biUnion fun idx : Fin F.length => univ.filter fun p => H idx p.1 p.2 = true := by
    rintro ⟨u, v⟩ hp
    have ht : (F.any fun g => AltFormula.eval .and g (Fin.append u v)) = true :=
      (mem_filter.mp hp).2
    rw [List.any_eq_true] at ht
    obtain ⟨g, hgF, hgev⟩ := ht
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hgF
    exact mem_biUnion.mpr ⟨⟨idx, hidx⟩, mem_univ _, mem_filter.mpr ⟨mem_univ _, hgev⟩⟩
  calc Cslib.boolMatrixWeight A
      ≤ #(univ.biUnion fun idx : Fin F.length =>
          univ.filter fun p : BitString m₁ × BitString m₂ => H idx p.1 p.2 = true) :=
        card_le_card hcover
    _ ≤ ∑ idx : Fin F.length, Cslib.boolMatrixWeight (H idx) := card_biUnion_le
    _ ≤ ∑ _idx : Fin F.length, B := sum_le_sum fun idx _ => hH_le_B idx
    _ = F.length * B := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

private theorem maxRowWeight_projectiveNormMatrix_le (p : ℕ) [Fact p.Prime] {s : ℕ} (hs : s ≠ 0) :
    Cslib.maxRowWeight (projectiveNormMatrix p s) ≤ p ^ s - 1 :=
  Finset.sup_le fun u _ => (card_row_projectiveNormMatrix p hs u).le

private theorem projectiveNormMatrix_symm (p : ℕ) [Fact p.Prime] (s : ℕ) (u v : NormVertex p s) :
    projectiveNormMatrix p s u v = projectiveNormMatrix p s v u := by
  rw [Bool.eq_iff_iff, projectiveNormMatrix_apply, projectiveNormMatrix_apply,
    add_comm u.coord v.coord, mul_comm u.unit v.unit]

private theorem maxColWeight_projectiveNormMatrix_le (p : ℕ) [Fact p.Prime] {s : ℕ} (hs : s ≠ 0) :
    Cslib.maxColWeight (projectiveNormMatrix p s) ≤ p ^ s - 1 := by
  refine Finset.sup_le fun v _ => ?_
  have heq : (univ.filter fun u : NormVertex p s => projectiveNormMatrix p s u v = true) =
      univ.filter fun u : NormVertex p s => projectiveNormMatrix p s v u = true := by
    ext u
    simp only [mem_filter, projectiveNormMatrix_symm p s u v]
  rw [heq]
  exact (card_row_projectiveNormMatrix p hs v).le

/-- Unconditional Zarankiewicz biclique-cover lower bound on Kollár–Rónyai–Szabó projective norm
graphs ([KollarRonyaiSzabo1996]): for every prime `p` and `s ≠ 0`,
`p ^ s * (p - 1) ≤ s.factorial * Cslib.bicliqueCoverNumber (projectiveNormMatrix p s)`. -/
theorem bicliqueCoverNumber_projectiveNormMatrix_ge (p : ℕ) [Fact p.Prime] {s : ℕ} (hs : s ≠ 0) :
    p ^ s * (p - 1) ≤ s.factorial * Cslib.bicliqueCoverNumber (projectiveNormMatrix p s) := by
  have hs2 : 2 ≤ s + 1 := Nat.succ_le_succ (Nat.pos_of_ne_zero hs)
  have ht2 : 2 ≤ s.factorial + 1 := Nat.succ_le_succ (Nat.factorial_pos s)
  have hlb := Cslib.boolMatrixWeight_le_bicliqueCoverNumber_mul_max_deg
    (projectiveNormMatrix p s) hs2 ht2 (not_exists_allTrue_submatrix_projectiveNormMatrix p hs)
  rw [boolMatrixWeight_projectiveNormMatrix p hs, Nat.add_sub_cancel, Nat.add_sub_cancel] at hlb
  have hmax : max (s * Cslib.maxRowWeight (projectiveNormMatrix p s))
      (s.factorial * Cslib.maxColWeight (projectiveNormMatrix p s)) ≤
      s.factorial * (p ^ s - 1) := by
    refine max_le ?_ (Nat.mul_le_mul_left _ (maxColWeight_projectiveNormMatrix_le p hs))
    exact Nat.mul_le_mul (Nat.self_le_factorial s) (maxRowWeight_projectiveNormMatrix_le p hs)
  have hmul : (p ^ s * (p - 1)) * (p ^ s - 1) ≤
      (s.factorial * Cslib.bicliqueCoverNumber (projectiveNormMatrix p s)) * (p ^ s - 1) := by
    calc p ^ s * (p - 1) * (p ^ s - 1)
        ≤ Cslib.bicliqueCoverNumber (projectiveNormMatrix p s) * (s.factorial * (p ^ s - 1)) :=
          hlb.trans (Nat.mul_le_mul_left _ hmax)
      _ = (s.factorial * Cslib.bicliqueCoverNumber (projectiveNormMatrix p s)) * (p ^ s - 1) := by
          ring
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hps_pos : 0 < p ^ s - 1 := by
    have : 2 ≤ p ^ s := (by simpa using hp2 : 2 ≤ p ^ 1).trans
      (Nat.pow_le_pow_right (by omega) (Nat.pos_of_ne_zero hs))
    omega
  exact Nat.le_of_mul_le_mul_right hmul hps_pos

/-- Zero-padding a matrix `M : Matrix U₀ U₀ Bool` into `Matrix U U Bool` via index bijections
`eV : U₀ ≃ Fin N` and `eB : U ≃ Fin M` (`N ≤ M`). -/
private def zeroPadMatrix {U₀ U : Type*} {N M : ℕ} (eV : U₀ ≃ Fin N) (eB : U ≃ Fin M)
    (A : Matrix U₀ U₀ Bool) : Matrix U U Bool :=
  Matrix.of fun u v =>
    if ha : (eB u).val < N then
      if hb : (eB v).val < N then A (eV.symm ⟨(eB u).val, ha⟩) (eV.symm ⟨(eB v).val, hb⟩)
      else false
    else false

private theorem zeroPadMatrix_boolMatrixWeight {U₀ U : Type*} [Fintype U₀] [Fintype U]
    {N M : ℕ} (eV : U₀ ≃ Fin N) (eB : U ≃ Fin M) (hNM : N ≤ M) (A : Matrix U₀ U₀ Bool) :
    Cslib.boolMatrixWeight (zeroPadMatrix eV eB A) = Cslib.boolMatrixWeight A := by
  unfold Cslib.boolMatrixWeight
  refine card_bij
    (fun q hq =>
      have ht : zeroPadMatrix eV eB A q.1 q.2 = true := (mem_filter.mp hq).2
      have ha : (eB q.1).val < N := by
        dsimp only [zeroPadMatrix, Matrix.of_apply] at ht
        by_contra h
        simp [h] at ht
      have hb : (eB q.2).val < N := by
        dsimp only [zeroPadMatrix, Matrix.of_apply] at ht
        by_contra h
        split_ifs at ht
      (eV.symm ⟨(eB q.1).val, ha⟩, eV.symm ⟨(eB q.2).val, hb⟩))
    (fun q hq => by
      have ht : zeroPadMatrix eV eB A q.1 q.2 = true := (mem_filter.mp hq).2
      dsimp only [zeroPadMatrix, Matrix.of_apply] at ht
      split_ifs at ht with ha hb
      exact mem_filter.mpr ⟨mem_univ _, ht⟩)
    (fun q₁ _ q₂ _ heq => by
      simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Fin.mk.injEq] at heq
      exact Prod.ext (eB.injective (Fin.ext heq.1)) (eB.injective (Fin.ext heq.2)))
    (fun w hw => by
      let u := eB.symm ⟨(eV w.1).val, (eV w.1).isLt.trans_le hNM⟩
      let v := eB.symm ⟨(eV w.2).val, (eV w.2).isLt.trans_le hNM⟩
      refine ⟨(u, v), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · simp only [zeroPadMatrix, Matrix.of_apply, u, v, Equiv.apply_symm_apply, (eV w.1).isLt,
          (eV w.2).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
        exact (mem_filter.mp hw).2
      · simp only [u, v, Equiv.apply_symm_apply, Fin.eta, Equiv.symm_apply_apply, Prod.mk.eta])

private theorem zeroPadMatrix_maxRowWeight_le {U₀ U : Type*} [Fintype U₀] [Fintype U]
    {N M : ℕ} (eV : U₀ ≃ Fin N) (eB : U ≃ Fin M) (A : Matrix U₀ U₀ Bool) :
    Cslib.maxRowWeight (zeroPadMatrix eV eB A) ≤ Cslib.maxRowWeight A := by
  refine Finset.sup_le fun u _ => ?_
  by_cases ha : (eB u).val < N
  · have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) ha
    have hle : #(univ.filter fun v : U => zeroPadMatrix eV eB A u v = true) ≤
        #(univ.filter fun v : U₀ => A (eV.symm ⟨(eB u).val, ha⟩) v = true) := by
      refine card_le_card_of_injOn
        (fun v => if hb : (eB v).val < N then eV.symm ⟨(eB v).val, hb⟩ else eV.symm ⟨0, hNpos⟩)
        (fun v hv => by
          have ht := (mem_filter.mp hv).2
          simp only [zeroPadMatrix, Matrix.of_apply, ha, ↓reduceDIte] at ht
          split_ifs at ht with hb
          simp only [mem_coe, mem_filter, mem_univ, true_and, hb, ↓reduceDIte, ht])
        (fun v₁ hv₁ v₂ hv₂ heq => by
          have ht₁ := (mem_filter.mp hv₁).2
          have ht₂ := (mem_filter.mp hv₂).2
          simp only [zeroPadMatrix, Matrix.of_apply, ha, ↓reduceDIte] at ht₁ ht₂
          split_ifs at ht₁ with hb₁
          split_ifs at ht₂ with hb₂
          simp only [hb₁, hb₂, ↓reduceDIte, EmbeddingLike.apply_eq_iff_eq, Fin.mk.injEq] at heq
          exact eB.injective (Fin.ext heq))
    exact hle.trans (le_sup (f := fun w : U₀ => #(univ.filter fun v => A w v = true)) (mem_univ _))
  · have hempty : (univ.filter fun v : U => zeroPadMatrix eV eB A u v = true) = ∅ := by
      ext v
      simp only [mem_filter, mem_univ, true_and, notMem_empty, zeroPadMatrix, Matrix.of_apply,
        ha, ↓reduceDIte, Bool.false_eq_true]
    rw [hempty]
    exact Nat.zero_le _

private theorem zeroPadMatrix_maxColWeight_le {U₀ U : Type*} [Fintype U₀] [Fintype U]
    {N M : ℕ} (eV : U₀ ≃ Fin N) (eB : U ≃ Fin M) (A : Matrix U₀ U₀ Bool) :
    Cslib.maxColWeight (zeroPadMatrix eV eB A) ≤ Cslib.maxColWeight A := by
  have htr : (zeroPadMatrix eV eB A).transpose = zeroPadMatrix eV eB A.transpose := by
    ext u v
    simp only [Matrix.transpose_apply, zeroPadMatrix, Matrix.of_apply]
    split_ifs <;> rfl
  change Cslib.maxRowWeight (zeroPadMatrix eV eB A).transpose ≤ Cslib.maxRowWeight A.transpose
  rw [htr]
  exact zeroPadMatrix_maxRowWeight_le eV eB A.transpose

private theorem zeroPadMatrix_bipartiteFree {U₀ U : Type*}
    {N M s t : ℕ} (eV : U₀ ≃ Fin N) (eB : U ≃ Fin M) (A : Matrix U₀ U₀ Bool)
    (hs : 0 < s) (ht : 0 < t)
    (hfree : ∀ (I J : Finset U₀), #I = s → #J = t → ¬ (∀ u ∈ I, ∀ v ∈ J, A u v = true)) :
    ∀ (I J : Finset U), #I = s → #J = t →
      ¬ (∀ u ∈ I, ∀ v ∈ J, zeroPadMatrix eV eB A u v = true) := by
  classical
  intro I J hI hJ hall
  obtain ⟨v₀, hv₀⟩ := card_pos.mp (hJ.symm ▸ ht)
  obtain ⟨u₀, hu₀⟩ := card_pos.mp (hI.symm ▸ hs)
  have hIlt : ∀ u ∈ I, (eB u).val < N := fun u hu => by
    have ht' := hall u hu v₀ hv₀
    dsimp only [zeroPadMatrix, Matrix.of_apply] at ht'
    by_contra h
    simp [h] at ht'
  have hJlt : ∀ v ∈ J, (eB v).val < N := fun v hv => by
    have ht' := hall u₀ hu₀ v hv
    dsimp only [zeroPadMatrix, Matrix.of_apply] at ht'
    by_contra h
    split_ifs at ht'
  have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) (hIlt u₀ hu₀)
  let gMap : U → U₀ := fun z =>
    if hz : (eB z).val < N then eV.symm ⟨(eB z).val, hz⟩ else eV.symm ⟨0, hNpos⟩
  have hg_inj : ∀ {S : Finset U}, (∀ z ∈ S, (eB z).val < N) → Set.InjOn gMap (S : Set U) :=
    fun hS z₁ hz₁ z₂ hz₂ heq => by
      simp only [gMap, hS z₁ hz₁, hS z₂ hz₂, ↓reduceDIte, EmbeddingLike.apply_eq_iff_eq,
        Fin.mk.injEq] at heq
      exact eB.injective (Fin.ext heq)
  refine hfree (I.image gMap) (J.image gMap)
    ((card_image_of_injOn (hg_inj hIlt)).trans hI)
    ((card_image_of_injOn (hg_inj hJlt)).trans hJ) ?_
  intro u' hu' v' hv'
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hu'
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hv'
  have ht' := hall u hu v hv
  simpa only [zeroPadMatrix, Matrix.of_apply, gMap, hIlt u hu, hJlt v hv, ↓reduceDIte] using ht'

/-- Unconditional `2 ^ Ω(n / 2)` non-monotone DNF and bounded-middle-fan-in depth-3 `AltFormula`
lower bounds obtained by zero-padding `projectiveNormMatrix p s` ([KollarRonyaiSzabo1996]) into
`BitString m × BitString m` (`m = (s + 1) * q`) at a Bertrand prime `2 ^ (q - 1) < p ≤ 2 ^ q`. -/
theorem exists_normGraph_altFormula_two_and_three_lb {s q : ℕ} (hs : s ≠ 0) (hq : 2 ≤ q) :
    ∃ f : BooleanFunction (((s + 1) * q) + ((s + 1) * q)),
      (∀ F₂ : AltFormula (((s + 1) * q) + ((s + 1) * q)) 2,
        (∀ x, AltFormula.eval .or F₂ x = f x) →
        2 ^ ((s + 1) * (q - 1)) ≤ s.factorial * F₂.length) ∧
      (∀ (d : ℕ) (F₃ : AltFormula (((s + 1) * q) + ((s + 1) * q)) 3),
        (∀ g ∈ F₃, g.length ≤ d) →
        (∀ x, AltFormula.eval .or F₃ x = f x) →
        2 ^ ((s + 1) * (q - 1)) ≤ F₃.length * (3 ^ d * s.factorial)) := by
  classical
  have hpow_ne : 2 ^ (q - 1) ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.pow_pos (by decide))
  obtain ⟨p, hp_prime, hp_gt, hp_le0⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ (q - 1)) hpow_ne
  have hp_le : p ≤ 2 ^ q := by
    have hq1 : (q - 1) + 1 = q := by omega
    calc p ≤ 2 * 2 ^ (q - 1) := hp_le0
      _ = 2 ^ ((q - 1) + 1) := (pow_succ' 2 (q - 1)).symm
      _ = 2 ^ q := by rw [hq1]
  have : Fact p.Prime := ⟨hp_prime⟩
  set m := (s + 1) * q
  set N := Fintype.card (NormVertex p s)
  have hN_eq : N = p ^ s * (p - 1) := card_normVertex p hs
  have hN_le : N ≤ 2 ^ m := by
    rw [hN_eq]
    calc p ^ s * (p - 1) ≤ p ^ s * p := Nat.mul_le_mul_left _ (Nat.sub_le p 1)
      _ = p ^ (s + 1) := (pow_succ p s).symm
      _ ≤ (2 ^ q) ^ (s + 1) := Nat.pow_le_pow_left hp_le (s + 1)
      _ = 2 ^ m := by rw [← pow_mul, mul_comm]
  have hN_ge : 2 ^ ((s + 1) * (q - 1)) ≤ N := by
    rw [hN_eq]
    calc 2 ^ ((s + 1) * (q - 1))
        = (2 ^ (q - 1)) ^ s * 2 ^ (q - 1) := by
          rw [← pow_mul, mul_comm (q - 1) s, ← pow_add, show s * (q - 1) + (q - 1) =
            (s + 1) * (q - 1) by ring]
      _ ≤ p ^ s * (p - 1) := Nat.mul_le_mul (Nat.pow_le_pow_left hp_gt.le s) (by omega)
  let eV : NormVertex p s ≃ Fin N := Fintype.equivFin (NormVertex p s)
  let eB : BitString m ≃ Fin (2 ^ m) :=
    (Fintype.equivFin (BitString m)).trans (finCongr BitString.card)
  let Mpad := zeroPadMatrix eV eB (projectiveNormMatrix p s)
  let f : BooleanFunction (m + m) := fun x =>
    Mpad (fun i => x (Fin.castAdd m i)) (fun j => x (Fin.natAdd m j))
  have hsplit : splitMatrix f = Mpad := by
    ext u v
    simp only [splitMatrix, Matrix.of_apply, f, Fin.append_left, Fin.append_right]
  have hwt : Cslib.boolMatrixWeight (splitMatrix f) = N * (p ^ s - 1) := by
    rw [hsplit, zeroPadMatrix_boolMatrixWeight eV eB hN_le,
      boolMatrixWeight_projectiveNormMatrix p hs, hN_eq]
  have hrow_le : Cslib.maxRowWeight (splitMatrix f) ≤ p ^ s - 1 :=
    hsplit ▸ (zeroPadMatrix_maxRowWeight_le eV eB _).trans
      (maxRowWeight_projectiveNormMatrix_le p hs)
  have hcol_le : Cslib.maxColWeight (splitMatrix f) ≤ p ^ s - 1 :=
    hsplit ▸ (zeroPadMatrix_maxColWeight_le eV eB _).trans
      (maxColWeight_projectiveNormMatrix_le p hs)
  have hfree : ∀ (I J : Finset (BitString m)), #I = s + 1 → #J = s.factorial + 1 →
      ¬ (∀ u ∈ I, ∀ v ∈ J, splitMatrix f u v = true) :=
    hsplit ▸ zeroPadMatrix_bipartiteFree eV eB (projectiveNormMatrix p s) (Nat.succ_pos s)
      (Nat.succ_pos s.factorial) (not_exists_allTrue_submatrix_projectiveNormMatrix p hs)
  have hs2 : 2 ≤ s + 1 := Nat.succ_le_succ (Nat.pos_of_ne_zero hs)
  have ht2 : 2 ≤ s.factorial + 1 := Nat.succ_le_succ (Nat.factorial_pos s)
  have hps_pos : 0 < p ^ s - 1 := by
    have : 2 ≤ p ^ s := (by simpa using hp_prime.two_le : 2 ≤ p ^ 1).trans
      (Nat.pow_le_pow_right (by omega) (Nat.pos_of_ne_zero hs))
    omega
  have hmax_deg : max (((s + 1) - 1) * Cslib.maxRowWeight (splitMatrix f))
      (((s.factorial + 1) - 1) * Cslib.maxColWeight (splitMatrix f)) ≤
      s.factorial * (p ^ s - 1) := by
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
    exact max_le (Nat.mul_le_mul (Nat.self_le_factorial s) hrow_le)
      (Nat.mul_le_mul_left _ hcol_le)
  refine ⟨f, ?_, ?_⟩
  · intro F₂ hF₂
    have heq : splitMatrix (AltFormula.eval .or F₂) = splitMatrix f :=
      Matrix.ext fun u v => hF₂ (Fin.append u v)
    have hbc : Cslib.bicliqueCoverNumber (splitMatrix f) ≤ F₂.length :=
      heq ▸ bicliqueCoverNumber_le_altFormula_two_length F₂
    have hlb := Cslib.boolMatrixWeight_le_bicliqueCoverNumber_mul_max_deg (splitMatrix f)
      hs2 ht2 hfree
    rw [hwt] at hlb
    have hmul : N * (p ^ s - 1) ≤ (s.factorial * F₂.length) * (p ^ s - 1) := by
      calc N * (p ^ s - 1)
          ≤ Cslib.bicliqueCoverNumber (splitMatrix f) * (s.factorial * (p ^ s - 1)) :=
            hlb.trans (Nat.mul_le_mul_left _ hmax_deg)
        _ ≤ F₂.length * (s.factorial * (p ^ s - 1)) := Nat.mul_le_mul_right _ hbc
        _ = (s.factorial * F₂.length) * (p ^ s - 1) := by ring
    exact hN_ge.trans (Nat.le_of_mul_le_mul_right hmul hps_pos)
  · intro d F₃ hmid hF₃
    have heq : splitMatrix (AltFormula.eval .or F₃) = splitMatrix f :=
      Matrix.ext fun u v => hF₃ (Fin.append u v)
    have hlb := boolMatrixWeight_le_altFormula_three_of_bipartiteFree F₃ hs2 ht2 hmid (heq ▸ hfree)
    rw [heq, hwt] at hlb
    have hmin_le : min
        (3 ^ d * max (((s + 1) - 1) * Cslib.maxRowWeight (splitMatrix f))
                     (((s.factorial + 1) - 1) * Cslib.maxColWeight (splitMatrix f)))
        (2 ^ d * (((s + 1) - 1) * 2 ^ m + ((s.factorial + 1) - 1) * 2 ^ m)) ≤
        3 ^ d * (s.factorial * (p ^ s - 1)) :=
      (min_le_left _ _).trans (Nat.mul_le_mul_left _ hmax_deg)
    have hmul : N * (p ^ s - 1) ≤ (F₃.length * (3 ^ d * s.factorial)) * (p ^ s - 1) := by
      calc N * (p ^ s - 1)
          ≤ F₃.length * (3 ^ d * (s.factorial * (p ^ s - 1))) :=
            hlb.trans (Nat.mul_le_mul_left _ hmin_le)
        _ = (F₃.length * (3 ^ d * s.factorial)) * (p ^ s - 1) := by ring
    exact hN_ge.trans (Nat.le_of_mul_le_mul_right hmul hps_pos)

/-! ### Section 4: Star-cover reductions to `SIZE-DEPTH(O(n), O(log n))` `B₂` & depth-3 `P` -/

/-- Every unrestricted depth-3 `OR ∘ AND ∘ OR` formula `F : AltFormula (m₁ + m₂) 3` satisfies
`bipartiteStarCoverCost (splitMatrix (AltFormula.eval .or F)) + 1 ≤ AltFormula.size F`. -/
theorem bipartiteStarCoverCost_add_one_le_altFormula_three_size {m₁ m₂ : ℕ}
    (F : AltFormula (m₁ + m₂) 3) :
    Cslib.bipartiteStarCoverCost (splitMatrix (AltFormula.eval .or F)) + 1 ≤
      AltFormula.size F := by
  let clauseOf (c : AltFormula (m₁ + m₂) 1) :
      Cslib.CoBicliqueClause (BitString m₁) (BitString m₂) :=
    { rowSet := {u | ∃ lit ∈ c, ∃ i₁ : Fin m₁, lit.1 = Fin.castAdd m₂ i₁ ∧ u i₁ = lit.2}
      colSet := {v | ∃ lit ∈ c, ∃ i₂ : Fin m₂, lit.1 = Fin.natAdd m₁ i₂ ∧ v i₂ = lit.2} }
  have hclause : ∀ (c : AltFormula (m₁ + m₂) 1) (u : BitString m₁) (v : BitString m₂),
      AltFormula.eval .or c (Fin.append u v) = true ↔
        u ∈ (clauseOf c).rowSet ∨ v ∈ (clauseOf c).colSet := by
    intro c u v
    simp only [AltFormula.eval, List.any_eq_true, Logic.PL.Literal.eval, beq_iff_eq, clauseOf,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨lit, hlit, hev⟩
      rcases fin_castAdd_or_natAdd lit.1 with ⟨i₁, hi₁⟩ | ⟨i₂, hi₂⟩
      · rw [hi₁, Fin.append_left] at hev
        exact Or.inl ⟨lit, hlit, i₁, hi₁, hev⟩
      · rw [hi₂, Fin.append_right] at hev
        exact Or.inr ⟨lit, hlit, i₂, hi₂, hev⟩
    · rintro (⟨lit, hlit, i₁, hi₁, hu⟩ | ⟨lit, hlit, i₂, hi₂, hv⟩)
      · exact ⟨lit, hlit, by rw [hi₁, Fin.append_left]; exact hu⟩
      · exact ⟨lit, hlit, by rw [hi₂, Fin.append_right]; exact hv⟩
  have hsize_g : ∀ g : AltFormula (m₁ + m₂) 2, 1 + g.length ≤ AltFormula.size g := by
    intro g
    have hsum : g.length ≤ (g.map AltFormula.size).sum := by
      induction g with
      | nil => simp
      | cons c cs ih =>
        have hc1 : 1 ≤ AltFormula.size c := by simp only [AltFormula.size]; omega
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega
    change 1 + g.length ≤ 1 + (g.map AltFormula.size).sum
    omega
  have hsum_list : ∀ l : List (AltFormula (m₁ + m₂) 2),
      ((l.map (List.map clauseOf)).map fun t => 1 + t.length).sum ≤ (l.map AltFormula.size).sum :=
    by
    intro l
    induction l with
    | nil => simp
    | cons g gs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_map]
      exact Nat.add_le_add (hsize_g g) ih
  let terms : List (List (Cslib.CoBicliqueClause (BitString m₁) (BitString m₂))) :=
    F.map (List.map clauseOf)
  have hcov : Cslib.IsBipartiteStarCover (splitMatrix (AltFormula.eval .or F)) terms := by
    intro u v
    change (F.any fun g => g.all fun c => AltFormula.eval .or c (Fin.append u v)) = true ↔ _
    simp only [List.any_eq_true, List.all_eq_true, terms, List.mem_map]
    constructor
    · rintro ⟨g, hgF, hgev⟩
      refine ⟨g.map clauseOf, ⟨g, hgF, rfl⟩, fun cl hcl => ?_⟩
      obtain ⟨c, hcg, rfl⟩ := List.mem_map.mp hcl
      exact (hclause c u v).mp (hgev c hcg)
    · rintro ⟨_, ⟨g, hgF, rfl⟩, hall⟩
      refine ⟨g, hgF, fun c hcg => ?_⟩
      exact (hclause c u v).mpr (hall (clauseOf c) (List.mem_map_of_mem hcg))
  have hle := (Cslib.bipartiteStarCoverCost_le_of_isBipartiteStarCover hcov).trans (hsum_list F)
  change Cslib.bipartiteStarCoverCost _ + 1 ≤ 1 + (F.map AltFormula.size).sum
  omega

/-- Conditional step reducing simultaneous `O(n)`-size, `O(log n)`-depth (`SIZE-DEPTH(O(n),
O(log n))`) `B₂` lower bounds to pure bipartite star-cover lower bounds `bipartiteStarCoverCost`
via Valiant's depth reduction [Valiant1977]. -/
theorem not_linear_size_log_depth_b2_of_starCoverCost_lb
    (G : ∀ m : ℕ, Matrix (BitString m) (BitString m) Bool)
    (hlb : ∀ K : ℕ, ∃ᶠ m : ℕ in Filter.atTop,
      2 ^ (K * (2 * m) / (Nat.log 2 (Nat.log 2 (2 * m + 2) + 2) + 1)) <
        Cslib.bipartiteStarCoverCost (G m)) :
    ¬ ∃ (c_s c_d : ℕ), ∀ n, ∃ C : Circuit (fullSignature 2 Bool) n 1,
      C.Computes fullInterpretation (single ((languageOfBipartiteFamily G).slice n)) ∧
      C.size ≤ c_s * (n + 1) ∧ C.depth ≤ c_d * (Nat.log 2 (n + 1) + 1) := by
  rintro ⟨c_s, c_d, hC⟩
  have hσ : ∀ op : (fullSignature 2 Bool).Op, (fullSignature 2 Bool).Arity op ≤ 2 :=
    fun op => by cases op <;> simp [fullSignature]
  obtain ⟨K, hEv⟩ := valiant_depth_reduction_linear_log hσ (languageOfBipartiteFamily G) hC
    (ε := (1 / 2 : ℝ)) (by norm_num)
  rw [Filter.eventually_atTop] at hEv
  obtain ⟨N₀, hN₀⟩ := hEv
  obtain ⟨m, hm_gt, hm_ge⟩ := ((hlb K).and_eventually (Filter.eventually_ge_atTop N₀)).exists
  obtain ⟨F, -, hFsz, hFev⟩ := hN₀ (2 * m) (by omega)
  let ρ : Fin (2 * m) → Logic.PL.Literal (Fin (m + m)) :=
    fun k => (Fin.cast (Nat.two_mul m) k, true)
  let F' : AltFormula (m + m) 3 := AltFormula.mapInputs ρ F
  have hsplit : splitMatrix (AltFormula.eval .or F') = G m := by
    ext u v
    simp only [splitMatrix, Matrix.of_apply, F', AltFormula.eval_mapInputs, ρ,
      Logic.PL.Literal.eval, beq_true]
    rw [hFev]
    exact slice_two_mul_languageOfBipartiteFamily G m u v
  have hsc_le : Cslib.bipartiteStarCoverCost (G m) + 1 ≤ AltFormula.size F := by
    rw [← hsplit, ← AltFormula.size_mapInputs ρ F]
    exact bipartiteStarCoverCost_add_one_le_altFormula_three_size F'
  omega

section DepthThreeDAGToStarCover

private def wireRankUnb {n g : ℕ} : Wire n g → ℕ
  | .input _ => 0
  | .gate j => j.val + 1

/-- Chase zero-cost `.not` chains in `p : Program Unbounded.signature n g` down to a literal
`Sum.inl (i, pol)` or an `.and`/`.or` gate `Sum.inr (j, pol)`. -/
private def stripNot {n g : ℕ} (p : Program Unbounded.signature n g)
    (w : Wire n g) (pol : Bool) : (Fin n × Bool) ⊕ (Fin g × Bool) :=
  match w with
  | .input i => Sum.inl (i, pol)
  | .gate j =>
    match h : (p.lines j).op with
    | .not =>
      stripNot p ((p.lines j).wires ⟨0, by simp [h]⟩) (!pol)
    | .and _ => Sum.inr (j, pol)
    | .or _ => Sum.inr (j, pol)
termination_by wireRankUnb w
decreasing_by
  cases hw : (p.lines j).wires ⟨0, by simp [h]⟩ with
  | input _ => exact Nat.succ_pos _
  | gate j' => exact Nat.succ_lt_succ (p.lt_of_lines_wires_eq_gate j _ j' hw)

private def evalStripped {n g : ℕ} (p : Program Unbounded.signature n g) (x : BitString n) :
    (Fin n × Bool) ⊕ (Fin g × Bool) → Bool
  | Sum.inl (i, b) => x i == b
  | Sum.inr (j, b) => p.eval Unbounded.interpretation x j == b

private theorem eval_stripNot {n g : ℕ} (p : Program Unbounded.signature n g)
    (x : BitString n) (w : Wire n g) (pol : Bool) :
    evalStripped p x (stripNot p w pol) = (p.trace Unbounded.interpretation x w == pol) := by
  refine p.wire_induction
    (P := fun w => ∀ b : Bool,
      evalStripped p x (stripNot p w b) = (p.trace Unbounded.interpretation x w == b))
    (fun i b => by simp [stripNot, evalStripped, Program.trace]) (fun j ih b => ?_) w pol
  unfold stripNot
  split
  · rename_i hnot
    rw [ih ⟨0, by simp [hnot]⟩ (!b), p.trace_gate,
      Unbounded.interpretation_of_op_eq_not hnot]
    cases p.trace Unbounded.interpretation x ((p.lines j).wires ⟨0, by simp [hnot]⟩) <;>
      cases b <;> rfl
  · rfl
  · rfl

private theorem stripNot_gate_props {n g : ℕ} (p : Program Unbounded.signature n g)
    (w : Wire n g) (pol : Bool) {j : Fin g} {b : Bool}
    (h : stripNot p w pol = Sum.inr (j, b)) :
    (p.lines j).op ≠ .not ∧
    p.depthsWith Unbounded.andOrCost j ≤ p.wireDepthsWith Unbounded.andOrCost w ∧
    j.val < wireRankUnb w := by
  refine p.wire_induction
    (P := fun w => ∀ (pol : Bool) {j : Fin g} {b : Bool},
      stripNot p w pol = Sum.inr (j, b) →
        (p.lines j).op ≠ .not ∧
        p.depthsWith Unbounded.andOrCost j ≤ p.wireDepthsWith Unbounded.andOrCost w ∧
        j.val < wireRankUnb w)
    (fun i pol _ _ hc => by simp [stripNot] at hc)
    (fun k ih pol j' b' hc => ?_) w pol h
  unfold stripNot at hc
  split at hc
  · rename_i hnot
    obtain ⟨hne, hd, hrk⟩ := ih ⟨0, by simp [hnot]⟩ (!pol) hc
    have hle := p.wireDepthsWith_lines_add_le Unbounded.andOrCost k ⟨0, by simp [hnot]⟩
    have hcost0 : Unbounded.andOrCost (p.lines k).op = 0 := by rw [hnot]; rfl
    rw [hcost0, add_zero] at hle
    have hwlt : wireRankUnb ((p.lines k).wires ⟨0, by simp [hnot]⟩) < k.val + 1 := by
      cases hw : (p.lines k).wires ⟨0, by simp [hnot]⟩ with
      | input _ => exact Nat.succ_pos _
      | gate k' => exact Nat.succ_lt_succ (p.lt_of_lines_wires_eq_gate k _ k' hw)
    exact ⟨hne, hd.trans hle, hrk.trans hwlt⟩
  · rename_i m hand
    simp only [Sum.inr.injEq, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl⟩
    exact ⟨by simp [hand], le_rfl, Nat.lt_succ_self _⟩
  · rename_i m hor
    simp only [Sum.inr.injEq, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl⟩
    exact ⟨by simp [hor], le_rfl, Nat.lt_succ_self _⟩

/-- Whether polarized non-`.not` gate `(j, b)` acts as an effective disjunction. -/
private def isEffOrOp : Unbounded.Op → Bool → Bool
  | .not, _ => false
  | .and _, b => !b
  | .or _, b => b

private def childPolOp : Unbounded.Op → Bool → Bool
  | .not, b => !b
  | .and _, b => b
  | .or _, b => b

private theorem eval_effOr {n g : ℕ} (p : Program Unbounded.signature n g) (x : BitString n)
    (j : Fin g) (b : Bool) (hne : (p.lines j).op ≠ .not)
    (hor : isEffOrOp (p.lines j).op b = true) :
    (p.eval Unbounded.interpretation x j == b) = true ↔
      ∃ a : Fin (p.lines j).op.arity,
        evalStripped p x (stripNot p ((p.lines j).wires a) (childPolOp (p.lines j).op b)) = true :=
  by
  simp only [eval_stripNot]
  rw [← p.lines_eval]
  rcases hl : p.lines j with ⟨op, wires⟩
  rw [hl] at hne hor
  cases op with
  | not => exact absurd rfl hne
  | and m =>
    cases b
    · simp only [Line.eval, Unbounded.interpretation_and, childPolOp, beq_false,
        Bool.not_eq_true', decide_eq_false_iff_not, not_forall, Bool.not_eq_true]
      exact Iff.rfl
    · cases hor
  | or m =>
    cases b
    · cases hor
    · simp only [Line.eval, Unbounded.interpretation_or, childPolOp, beq_true, decide_eq_true_eq]
      exact Iff.rfl

private theorem eval_effAnd {n g : ℕ} (p : Program Unbounded.signature n g) (x : BitString n)
    (j : Fin g) (b : Bool) (hne : (p.lines j).op ≠ .not)
    (hand : isEffOrOp (p.lines j).op b = false) :
    (p.eval Unbounded.interpretation x j == b) = true ↔
      ∀ a : Fin (p.lines j).op.arity,
        evalStripped p x (stripNot p ((p.lines j).wires a) (childPolOp (p.lines j).op b)) = true :=
  by
  simp only [eval_stripNot]
  rw [← p.lines_eval]
  rcases hl : p.lines j with ⟨op, wires⟩
  rw [hl] at hne hand
  cases op with
  | not => exact absurd rfl hne
  | and m =>
    cases b
    · cases hand
    · simp only [Line.eval, Unbounded.interpretation_and, childPolOp, beq_true, decide_eq_true_eq]
      exact Iff.rfl
  | or m =>
    cases b
    · simp only [Line.eval, Unbounded.interpretation_or, childPolOp, beq_false, Bool.not_eq_true',
        decide_eq_false_iff_not, not_exists, Bool.not_eq_true]
      exact Iff.rfl
    · cases hand

private def strippedRank {n g : ℕ} : (Fin n × Bool) ⊕ (Fin g × Bool) → ℕ
  | Sum.inl _ => 0
  | Sum.inr (j, _) => j.val + 1

private theorem strippedRank_stripNot_le {n g : ℕ} (p : Program Unbounded.signature n g)
    (j : Fin g) (a : Fin (p.lines j).op.arity) (pol : Bool) :
    strippedRank (stripNot p ((p.lines j).wires a) pol) ≤ j.val := by
  cases hsn : stripNot p ((p.lines j).wires a) pol with
  | inl _ => exact Nat.zero_le _
  | inr _ =>
    obtain ⟨_, _, hrk⟩ := stripNot_gate_props p _ _ hsn
    have hw : wireRankUnb ((p.lines j).wires a) < j.val + 1 := by
      cases hw0 : (p.lines j).wires a with
      | input _ => exact Nat.succ_pos _
      | gate k => exact Nat.succ_lt_succ (p.lt_of_lines_wires_eq_gate j a k hw0)
    dsimp only [strippedRank]
    omega

/-- Fuel-indexed recursive expansion of effective `OR` gates of `andOrCost`-depth `≥ 2`. -/
private def expandEffOrAux {n g : ℕ} (p : Program Unbounded.signature n g) :
    ℕ → (Fin n × Bool) ⊕ (Fin g × Bool) → List ((Fin n × Bool) ⊕ (Fin g × Bool))
  | 0, nd => [nd]
  | _ + 1, Sum.inl lit => [Sum.inl lit]
  | fuel + 1, Sum.inr (j, b) =>
    if (p.lines j).op ≠ .not ∧ isEffOrOp (p.lines j).op b = true ∧
        2 ≤ p.depthsWith Unbounded.andOrCost j then
      (List.finRange (p.lines j).op.arity).flatMap fun a =>
        expandEffOrAux p fuel (stripNot p ((p.lines j).wires a) (childPolOp (p.lines j).op b))
    else
      [Sum.inr (j, b)]

private theorem evalStripped_iff_mem_expandEffOrAux {n g : ℕ} (p : Program Unbounded.signature n g)
    (x : BitString n) :
    ∀ (fuel : ℕ) (nd : (Fin n × Bool) ⊕ (Fin g × Bool)),
      evalStripped p x nd = true ↔
        ∃ item ∈ expandEffOrAux p fuel nd, evalStripped p x item = true
  | 0, nd => by simp [expandEffOrAux]
  | _ + 1, Sum.inl lit => by
    simp only [expandEffOrAux, List.mem_singleton, exists_eq_left]
  | fuel + 1, Sum.inr (j, b) => by
    dsimp only [expandEffOrAux]
    by_cases hcond : (p.lines j).op ≠ .not ∧ isEffOrOp (p.lines j).op b = true ∧
        2 ≤ p.depthsWith Unbounded.andOrCost j
    · rw [ite_eq_left hcond]
      simp only [List.mem_flatMap, List.mem_finRange, true_and]
      change (p.eval Unbounded.interpretation x j == b) = true ↔ _
      rw [eval_effOr p x j b hcond.1 hcond.2.1]
      refine ⟨fun ⟨a, ha⟩ => ?_, fun ⟨item, ⟨a, hmem⟩, hev⟩ => ?_⟩
      · obtain ⟨item, hmem, hev⟩ :=
          (evalStripped_iff_mem_expandEffOrAux p x fuel _).mp ha
        exact ⟨item, ⟨a, hmem⟩, hev⟩
      · exact ⟨a, (evalStripped_iff_mem_expandEffOrAux p x fuel _).mpr ⟨item, hmem, hev⟩⟩
    · rw [ite_eq_right hcond]
      simp only [List.mem_singleton, exists_eq_left]

/-- A stripped child of a non-`.not` gate of depth `≤ D` has depth `≤ D - 1`. -/
private theorem child_stripNot_props {n g : ℕ} (p : Program Unbounded.signature n g)
    {j : Fin g} {D : ℕ} (hne : (p.lines j).op ≠ .not)
    (hjD : p.depthsWith Unbounded.andOrCost j ≤ D) (a : Fin (p.lines j).op.arity) (pol : Bool)
    {k : Fin g} {c : Bool} (hkc : stripNot p ((p.lines j).wires a) pol = Sum.inr (k, c)) :
    (p.lines k).op ≠ .not ∧ p.depthsWith Unbounded.andOrCost k ≤ D - 1 := by
  obtain ⟨hkne, hkd, _⟩ := stripNot_gate_props p _ _ hkc
  have hcost : Unbounded.andOrCost (p.lines j).op = 1 := Unbounded.andOrCost_eq_one_of_ne_not hne
  have hadd := p.wireDepthsWith_lines_add_le Unbounded.andOrCost j a
  exact ⟨hkne, by omega⟩

private theorem mem_expandEffOrAux_props {n g : ℕ} (p : Program Unbounded.signature n g) :
    ∀ (fuel : ℕ) {nd item : (Fin n × Bool) ⊕ (Fin g × Bool)} {D : ℕ},
      strippedRank nd ≤ fuel →
      (∀ j b, nd = Sum.inr (j, b) →
        (p.lines j).op ≠ .not ∧ p.depthsWith Unbounded.andOrCost j ≤ D ∧
        (D = 3 → isEffOrOp (p.lines j).op b = true)) →
      D ≤ 3 →
      item ∈ expandEffOrAux p fuel nd →
      ∀ j' b', item = Sum.inr (j', b') →
        (p.lines j').op ≠ .not ∧
        ((isEffOrOp (p.lines j').op b' = true ∧ p.depthsWith Unbounded.andOrCost j' ≤ 1) ∨
         (isEffOrOp (p.lines j').op b' = false ∧ p.depthsWith Unbounded.andOrCost j' ≤ 2))
  | 0, Sum.inl _, _, _, _, _, _, hmem, _, _, hitem => by
    subst hitem; simp [expandEffOrAux] at hmem
  | 0, Sum.inr _, _, _, hfuel, _, _, _, _, _, _ => by simp [strippedRank] at hfuel
  | _ + 1, Sum.inl _, _, _, _, _, _, hmem, _, _, hitem => by
    subst hitem; simp [expandEffOrAux] at hmem
  | fuel + 1, Sum.inr (j, b), item, D, hfuel, hnd, hD, hmem, j', b', hitem => by
    subst hitem
    obtain ⟨hne, hjD, hD3⟩ := hnd j b rfl
    dsimp only [expandEffOrAux] at hmem
    by_cases hcond : (p.lines j).op ≠ .not ∧ isEffOrOp (p.lines j).op b = true ∧
        2 ≤ p.depthsWith Unbounded.andOrCost j
    · rw [ite_eq_left hcond] at hmem
      simp only [List.mem_flatMap, List.mem_finRange, true_and] at hmem
      obtain ⟨a, hmem_a⟩ := hmem
      exact mem_expandEffOrAux_props p fuel
        ((strippedRank_stripNot_le p j a _).trans (Nat.le_of_succ_le_succ hfuel)) (D := 2)
        (fun k c hkc => by
          obtain ⟨hkne, hkd⟩ := child_stripNot_props p hne (hjD.trans hD) a _ hkc
          exact ⟨hkne, hkd, fun h23 => by omega⟩) (by decide) hmem_a j' b' rfl
    · rw [ite_eq_right hcond] at hmem
      simp only [List.mem_singleton, Sum.inr.injEq, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      refine ⟨hne, ?_⟩
      cases hor : isEffOrOp (p.lines j').op b'
      · refine Or.inr ⟨rfl, ?_⟩
        by_cases h3 : D = 3
        · have := hD3 h3; rw [this] at hor; cases hor
        · omega
      · refine Or.inl ⟨rfl, ?_⟩
        by_contra hgt1
        exact hcond ⟨hne, hor, by omega⟩

/-- Dual fuel-indexed expansion of an effective `AND` gate of `andOrCost`-depth `≤ 2`. -/
private def expandEffAndAux {n g : ℕ} (p : Program Unbounded.signature n g) :
    ℕ → (Fin n × Bool) ⊕ (Fin g × Bool) → List ((Fin n × Bool) ⊕ (Fin g × Bool))
  | 0, nd => [nd]
  | _ + 1, Sum.inl lit => [Sum.inl lit]
  | fuel + 1, Sum.inr (j, b) =>
    if (p.lines j).op ≠ .not ∧ isEffOrOp (p.lines j).op b = false then
      (List.finRange (p.lines j).op.arity).flatMap fun a =>
        expandEffAndAux p fuel (stripNot p ((p.lines j).wires a) (childPolOp (p.lines j).op b))
    else
      [Sum.inr (j, b)]

private theorem evalStripped_iff_forall_expandEffAndAux {n g : ℕ}
    (p : Program Unbounded.signature n g) (x : BitString n) :
    ∀ (fuel : ℕ) (nd : (Fin n × Bool) ⊕ (Fin g × Bool)),
      evalStripped p x nd = true ↔
        ∀ sub ∈ expandEffAndAux p fuel nd, evalStripped p x sub = true
  | 0, nd => by simp [expandEffAndAux]
  | _ + 1, Sum.inl lit => by
    simp only [expandEffAndAux, List.mem_singleton, forall_eq]
  | fuel + 1, Sum.inr (j, b) => by
    dsimp only [expandEffAndAux]
    by_cases hcond : (p.lines j).op ≠ .not ∧ isEffOrOp (p.lines j).op b = false
    · rw [ite_eq_left hcond]
      simp only [List.mem_flatMap, List.mem_finRange, true_and]
      change (p.eval Unbounded.interpretation x j == b) = true ↔ _
      rw [eval_effAnd p x j b hcond.1 hcond.2]
      refine ⟨fun hall sub ⟨a, hmem⟩ => ?_, fun hall a => ?_⟩
      · exact (evalStripped_iff_forall_expandEffAndAux p x fuel _).mp (hall a) sub hmem
      · exact (evalStripped_iff_forall_expandEffAndAux p x fuel _).mpr
          fun sub hmem => hall sub ⟨a, hmem⟩
    · rw [ite_eq_right hcond]
      simp only [List.mem_singleton, forall_eq]

private theorem mem_expandEffAndAux_props {n g : ℕ} (p : Program Unbounded.signature n g) :
    ∀ (fuel : ℕ) {nd sub : (Fin n × Bool) ⊕ (Fin g × Bool)} {D : ℕ},
      strippedRank nd ≤ fuel →
      (∀ j b, nd = Sum.inr (j, b) →
        (p.lines j).op ≠ .not ∧ p.depthsWith Unbounded.andOrCost j ≤ D ∧
        (D = 2 → isEffOrOp (p.lines j).op b = false)) →
      D ≤ 2 →
      sub ∈ expandEffAndAux p fuel nd →
      ∀ j' b', sub = Sum.inr (j', b') →
        (p.lines j').op ≠ .not ∧ isEffOrOp (p.lines j').op b' = true ∧
        p.depthsWith Unbounded.andOrCost j' ≤ 1
  | 0, Sum.inl _, _, _, _, _, _, hmem, _, _, hsub => by
    subst hsub; simp [expandEffAndAux] at hmem
  | 0, Sum.inr _, _, _, hfuel, _, _, _, _, _, _ => by simp [strippedRank] at hfuel
  | _ + 1, Sum.inl _, _, _, _, _, _, hmem, _, _, hsub => by
    subst hsub; simp [expandEffAndAux] at hmem
  | fuel + 1, Sum.inr (j, b), sub, D, hfuel, hnd, hD, hmem, j', b', hsub => by
    subst hsub
    obtain ⟨hne, hjD, hD2⟩ := hnd j b rfl
    dsimp only [expandEffAndAux] at hmem
    by_cases hcond : (p.lines j).op ≠ .not ∧ isEffOrOp (p.lines j).op b = false
    · rw [ite_eq_left hcond] at hmem
      simp only [List.mem_flatMap, List.mem_finRange, true_and] at hmem
      obtain ⟨a, hmem_a⟩ := hmem
      exact mem_expandEffAndAux_props p fuel
        ((strippedRank_stripNot_le p j a _).trans (Nat.le_of_succ_le_succ hfuel)) (D := 1)
        (fun k c hkc => by
          obtain ⟨hkne, hkd⟩ := child_stripNot_props p hne (hjD.trans hD) a _ hkc
          exact ⟨hkne, hkd, fun h12 => by omega⟩) (by decide) hmem_a j' b' rfl
    · rw [ite_eq_right hcond] at hmem
      simp only [List.mem_singleton, Sum.inr.injEq, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      have hor : isEffOrOp (p.lines j').op b' = true := by
        cases h' : isEffOrOp (p.lines j').op b'
        · exact False.elim (hcond ⟨hne, h'⟩)
        · rfl
      have hd1 : p.depthsWith Unbounded.andOrCost j' ≤ 1 := by
        by_cases h2 : D = 2
        · have := hD2 h2; rw [this] at hor; cases hor
        · omega
      exact ⟨hne, hor, hd1⟩

/-- Every depth-`≤ 1` effective `OR` gate or literal is a single co-biclique on `U × V` whenever
each coordinate of `inp u v` depends solely on `u` or solely on `v`. -/
private theorem exists_coBiclique_of_depthOne_effOr {n g m : ℕ}
    (p : Program Unbounded.signature n g)
    (inp : BitString m → BitString m → BitString n)
    (isLeftCoord : Fin n → Bool)
    (hinp_left : ∀ i u v₁ v₂, isLeftCoord i = true → inp u v₁ i = inp u v₂ i)
    (hinp_right : ∀ i u₁ u₂ v, isLeftCoord i = false → inp u₁ v i = inp u₂ v i)
    (item : (Fin n × Bool) ⊕ (Fin g × Bool))
    (hitem : ∀ j b, item = Sum.inr (j, b) →
      (p.lines j).op ≠ .not ∧ isEffOrOp (p.lines j).op b = true ∧
      p.depthsWith Unbounded.andOrCost j ≤ 1) :
    ∃ cl : Cslib.CoBicliqueClause (BitString m) (BitString m),
      ∀ u v : BitString m,
        evalStripped p (inp u v) item = true ↔ u ∈ cl.rowSet ∨ v ∈ cl.colSet := by
  have hlit : ∀ lit : Fin n × Bool,
      ∃ cl : Cslib.CoBicliqueClause (BitString m) (BitString m),
        ∀ u v : BitString m,
          evalStripped p (inp u v) (Sum.inl lit) = true ↔ u ∈ cl.rowSet ∨ v ∈ cl.colSet := by
    rintro ⟨i, b⟩
    by_cases hl : isLeftCoord i = true
    · refine ⟨⟨{u | inp u (fun _ => false) i = b}, ∅⟩, fun u v => ?_⟩
      simp only [evalStripped, beq_iff_eq, Set.mem_ofPred_eq, Set.mem_empty_iff_false, or_false]
      rw [hinp_left i u v (fun _ => false) hl]
    · have hr : isLeftCoord i = false := Bool.eq_false_iff.mpr hl
      refine ⟨⟨∅, {v | inp (fun _ => false) v i = b}⟩, fun u v => ?_⟩
      simp only [evalStripped, beq_iff_eq, Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_or]
      rw [hinp_right i u (fun _ => false) v hr]
  cases item with
  | inl lit => exact hlit lit
  | inr jb =>
    rcases jb with ⟨j, b⟩
    obtain ⟨hne, hor, hd1⟩ := hitem j b rfl
    have hch_lit : ∀ a : Fin (p.lines j).op.arity,
        ∃ lit : Fin n × Bool,
          stripNot p ((p.lines j).wires a) (childPolOp (p.lines j).op b) = Sum.inl lit := by
      intro a
      cases hsn : stripNot p ((p.lines j).wires a) (childPolOp (p.lines j).op b) with
      | inl lit => exact ⟨lit, rfl⟩
      | inr kc =>
        obtain ⟨hkne, hkd, _⟩ := stripNot_gate_props p _ _ hsn
        have hcost := Unbounded.andOrCost_eq_one_of_ne_not hne
        have hadd := p.wireDepthsWith_lines_add_le Unbounded.andOrCost j a
        have hkcost := p.cost_le_depthsWith Unbounded.andOrCost kc.1
        have hkc1 := Unbounded.andOrCost_eq_one_of_ne_not hkne
        omega
    choose chLit hchLit using hch_lit
    choose clCh hclCh using fun a => hlit (chLit a)
    refine ⟨⟨{u | ∃ a, u ∈ (clCh a).rowSet}, {v | ∃ a, v ∈ (clCh a).colSet}⟩, fun u v => ?_⟩
    change (p.eval Unbounded.interpretation (inp u v) j == b) = true ↔ _
    rw [eval_effOr p (inp u v) j b hne hor]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, ha⟩
      rw [hchLit a, hclCh a u v] at ha
      rcases ha with hl | hr
      · exact Or.inl ⟨a, hl⟩
      · exact Or.inr ⟨a, hr⟩
    · rintro (⟨a, hl⟩ | ⟨a, hr⟩)
      · exact ⟨a, by rw [hchLit a, hclCh a u v]; exact Or.inl hl⟩
      · exact ⟨a, by rw [hchLit a, hclCh a u v]; exact Or.inr hr⟩

/-- Unique polarity making a non-`.not` gate act as an effective `OR` (resp. `AND`). -/
private def effOrPol : Unbounded.Op → Bool
  | .not => true
  | .and _ => false
  | .or _ => true

private theorem eq_effOrPol_of_isEffOr {op : Unbounded.Op} {b : Bool} (hne : op ≠ .not)
    (h : isEffOrOp op b = true) : b = effOrPol op := by
  cases op <;> cases b <;> simp_all [isEffOrOp, effOrPol]

private theorem eq_not_effOrPol_of_isEffAnd {op : Unbounded.Op} {b : Bool} (hne : op ≠ .not)
    (h : isEffOrOp op b = false) : b = !effOrPol op := by
  cases op <;> cases b <;> simp_all [isEffOrOp, effOrPol]

/-- Choose the selector bit `sel` so the stripped output of a self-dual depth-`≤ 3` circuit
computing `sel != A u v` is a literal or an effective `OR` gate of `andOrCost`-depth `≤ 3`. -/
private theorem exists_selfDual_effOrRoot {n m : ℕ}
    (A : Matrix (BitString m) (BitString m) Bool)
    (inp : Bool → BitString m → BitString m → BitString n)
    (C : Circuit Unbounded.signature n 1)
    (hdepth : C.depthWith Unbounded.andOrCost ≤ 3)
    (hcomp : ∀ sel u v, C.eval Unbounded.interpretation (inp sel u v) 0 = (sel != A u v)) :
    ∃ (sel : Bool) (root : (Fin n × Bool) ⊕ (Fin C.size × Bool)),
      (∀ u v, evalStripped C.program (inp sel u v) root = A u v) ∧
      (∀ j b, root = Sum.inr (j, b) →
        (C.program.lines j).op ≠ .not ∧ C.program.depthsWith Unbounded.andOrCost j ≤ 3 ∧
        isEffOrOp (C.program.lines j).op b = true) := by
  have houtD : C.program.wireDepthsWith Unbounded.andOrCost (C.outputs 0) ≤ 3 :=
    (C.wireDepthsWith_outputs_le_depthWith Unbounded.andOrCost 0).trans hdepth
  have hev_false {r} (hr : stripNot C.program (C.outputs 0) true = r) :
      ∀ u v, evalStripped C.program (inp false u v) r = A u v := fun u v => by
    have hev := hr ▸ eval_stripNot C.program (inp false u v) (C.outputs 0) true
    have htr :
        C.program.trace Unbounded.interpretation (inp false u v) (C.outputs 0) = A u v := by
      simpa only [Circuit.eval, Function.comp_apply, Bool.false_bne] using hcomp false u v
    simpa only [htr, beq_true] using hev
  cases hsn : stripNot C.program (C.outputs 0) true with
  | inl lit => exact ⟨false, Sum.inl lit, hev_false hsn, fun _ _ hc => nomatch hc⟩
  | inr jb =>
    rcases jb with ⟨j₀, b₀⟩
    obtain ⟨hne₀, hd₀, _⟩ := stripNot_gate_props C.program _ _ hsn
    have hprop_inr (b' : Bool) (hor : isEffOrOp (C.program.lines j₀).op b' = true) :
        ∀ j b, (Sum.inr (j₀, b') : (Fin n × Bool) ⊕ (Fin C.size × Bool)) = Sum.inr (j, b) →
          (C.program.lines j).op ≠ .not ∧ C.program.depthsWith Unbounded.andOrCost j ≤ 3 ∧
          isEffOrOp (C.program.lines j).op b = true := fun j b hc => by
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, rfl⟩
      exact ⟨hne₀, hd₀.trans houtD, hor⟩
    by_cases hor₀ : isEffOrOp (C.program.lines j₀).op b₀ = true
    · exact ⟨false, Sum.inr (j₀, b₀), hev_false hsn, hprop_inr b₀ hor₀⟩
    · have hor_flip : isEffOrOp (C.program.lines j₀).op (!b₀) = true := by
        cases hop : (C.program.lines j₀).op <;> simp_all [isEffOrOp]
      have hev_true :
          ∀ u v, evalStripped C.program (inp true u v) (Sum.inr (j₀, !b₀)) = A u v := fun u v => by
        have hev := hsn ▸ eval_stripNot C.program (inp true u v) (C.outputs 0) true
        have htr :
            C.program.trace Unbounded.interpretation (inp true u v) (C.outputs 0) = !A u v := by
          simpa only [Circuit.eval, Function.comp_apply, Bool.true_bne] using hcomp true u v
        simp only [evalStripped, htr, beq_true] at hev ⊢
        revert hev
        cases C.program.eval Unbounded.interpretation (inp true u v) j₀ <;>
          cases b₀ <;> cases A u v <;> decide
      exact ⟨true, Sum.inr (j₀, !b₀), hev_true, hprop_inr (!b₀) hor_flip⟩

/-- Any depth-`≤ 2` effective `AND` gate in an `S`-gate unbounded circuit evaluates equivalently to
a conjunction of at most `S + 2` co-biclique clauses on `(u, v)`. -/
private theorem exists_starTerm_of_depthTwo_effAnd {n S m : ℕ}
    (p : Program Unbounded.signature n S)
    (inp : BitString m → BitString m → BitString n)
    (isLeftCoord : Fin n → Bool)
    (hinp_left : ∀ i u v₁ v₂, isLeftCoord i = true → inp u v₁ i = inp u v₂ i)
    (hinp_right : ∀ i u₁ u₂ v, isLeftCoord i = false → inp u₁ v i = inp u₂ v i)
    (j : Fin S) (hne : (p.lines j).op ≠ .not) (hj2 : p.depthsWith Unbounded.andOrCost j ≤ 2) :
    ∃ t : List (Cslib.CoBicliqueClause (BitString m) (BitString m)),
      t.length ≤ S + 2 ∧
      ∀ u v, evalStripped p (inp u v) (Sum.inr (j, !effOrPol (p.lines j).op)) = true ↔
        ∀ c ∈ t, u ∈ c.rowSet ∨ v ∈ c.colSet := by
  classical
  have hand : isEffOrOp (p.lines j).op (!effOrPol (p.lines j).op) = false := by
    cases hop : (p.lines j).op <;> simp_all [isEffOrOp, effOrPol]
  let ndB : (Fin n × Bool) ⊕ (Fin S × Bool) := Sum.inr (j, !effOrPol (p.lines j).op)
  let subs := expandEffAndAux p (strippedRank ndB) ndB
  have hsubs_prop : ∀ sub ∈ subs, ∀ j' b', sub = Sum.inr (j', b') →
      (p.lines j').op ≠ .not ∧ isEffOrOp (p.lines j').op b' = true ∧
      p.depthsWith Unbounded.andOrCost j' ≤ 1 :=
    fun sub hsub => mem_expandEffAndAux_props p (strippedRank ndB) le_rfl (D := 2)
      (fun k c hkc => by
        simp only [ndB, Sum.inr.injEq, Prod.mk.injEq] at hkc
        rcases hkc with ⟨rfl, rfl⟩
        exact ⟨hne, hj2, fun _ => hand⟩) le_rfl hsub
  let litX : Set (BitString m) :=
    {u | ∀ i b, Sum.inl (i, b) ∈ subs → isLeftCoord i = true → inp u (fun _ => false) i = b}
  let litY : Set (BitString m) :=
    {v | ∀ i b, Sum.inl (i, b) ∈ subs → isLeftCoord i = false → inp (fun _ => false) v i = b}
  let subGates : List (Fin S) :=
    (List.finRange S).filter fun j' => decide (Sum.inr (j', effOrPol (p.lines j').op) ∈ subs)
  have hgate_cl : ∀ j' : Fin S, Sum.inr (j', effOrPol (p.lines j').op) ∈ subs →
      ∃ cl : Cslib.CoBicliqueClause (BitString m) (BitString m),
        ∀ u v, evalStripped p (inp u v) (Sum.inr (j', effOrPol (p.lines j').op)) = true ↔
          u ∈ cl.rowSet ∨ v ∈ cl.colSet := fun j' hmem =>
    exists_coBiclique_of_depthOne_effOr p inp isLeftCoord hinp_left hinp_right _ fun k c hkc => by
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hkc
      rcases hkc with ⟨rfl, rfl⟩
      exact hsubs_prop _ hmem _ _ rfl
  let clOfGate (j' : Fin S) : Cslib.CoBicliqueClause (BitString m) (BitString m) :=
    if h : Sum.inr (j', effOrPol (p.lines j').op) ∈ subs then Classical.choose (hgate_cl j' h)
    else ⟨Set.univ, Set.univ⟩
  let t : List (Cslib.CoBicliqueClause (BitString m) (BitString m)) :=
    ⟨litX, ∅⟩ :: ⟨∅, litY⟩ :: subGates.map clOfGate
  refine ⟨t, ?_, fun u v => ?_⟩
  · simp only [t, List.length_cons, List.length_map]
    have hlen : subGates.length ≤ S :=
      (List.length_filter_le _ _).trans_eq List.length_finRange
    omega
  · rw [evalStripped_iff_forall_expandEffAndAux p (inp u v) (strippedRank ndB) ndB]
    simp only [t, List.mem_cons, List.mem_map, forall_eq_or_imp, Set.mem_empty_iff_false,
      or_false, false_or]
    constructor
    · intro hall
      refine ⟨fun i b hmem hl => ?_, fun i b hmem hr => ?_, fun cl ⟨j', hj'mem, hcl_eq⟩ => ?_⟩
      · have hev := hall (Sum.inl (i, b)) hmem
        simp only [evalStripped, beq_iff_eq] at hev
        rwa [hinp_left i u (fun _ => false) v hl]
      · have hev := hall (Sum.inl (i, b)) hmem
        simp only [evalStripped, beq_iff_eq] at hev
        rwa [hinp_right i (fun _ => false) u v hr]
      · rw [← hcl_eq]
        simp only [subGates, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq] at hj'mem
        dsimp only [clOfGate]
        rw [dite_eq_left hj'mem]
        exact (Classical.choose_spec (hgate_cl j' hj'mem) u v).mp (hall _ hj'mem)
    · rintro ⟨hX, hY, hG⟩ sub hsub
      cases sub with
      | inl lit =>
        rcases lit with ⟨i, b⟩
        simp only [evalStripped, beq_iff_eq]
        cases hl : isLeftCoord i
        · rw [hinp_right i u (fun _ => false) v hl]
          exact hY i b hsub hl
        · rw [hinp_left i u v (fun _ => false) hl]
          exact hX i b hsub hl
      | inr jb' =>
        rcases jb' with ⟨j', b'⟩
        obtain ⟨hne', hor', _⟩ := hsubs_prop _ hsub j' b' rfl
        have hb'_eq : b' = effOrPol (p.lines j').op := eq_effOrPol_of_isEffOr hne' hor'
        subst hb'_eq
        have hj'mem : j' ∈ subGates := by
          simp only [subGates, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
          exact hsub
        have hcl := hG (clOfGate j') ⟨j', hj'mem, rfl⟩
        dsimp only [clOfGate] at hcl
        rw [dite_eq_left hsub] at hcl
        exact (Classical.choose_spec (hgate_cl j' hsub) u v).mpr hcl

private theorem starCover_append_cost_le {U V : Type*} {S : ℕ}
    (termA : List (List (Cslib.CoBicliqueClause U V)))
    (kindBGates : List (Fin S))
    (termOfGateB : Fin S → List (Cslib.CoBicliqueClause U V))
    (hcostA : (termA.map fun t => 1 + t.length).sum ≤ 2)
    (hB_len : kindBGates.length ≤ S)
    (htermB : ∀ j : Fin S, 1 + (termOfGateB j).length ≤ S + 3) :
    ((termA ++ kindBGates.map termOfGateB).map fun t => 1 + t.length).sum ≤ (S + 2) ^ 2 := by
  have hcostB : ∀ l : List (Fin S),
      ((l.map termOfGateB).map fun t => 1 + t.length).sum ≤ l.length * (S + 3) := by
    intro l
    induction l with
    | nil => simp
    | cons j js ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
      have := htermB j
      omega
  calc ((termA ++ kindBGates.map termOfGateB).map fun t => 1 + t.length).sum
      = (termA.map fun t => 1 + t.length).sum +
          ((kindBGates.map termOfGateB).map fun t => 1 + t.length).sum := by
        simp only [List.map_append, List.sum_append]
    _ ≤ 2 + kindBGates.length * (S + 3) := Nat.add_le_add hcostA (hcostB kindBGates)
    _ ≤ 2 + S * (S + 3) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hB_len) 2
    _ ≤ (S + 2) ^ 2 := by nlinarith

/-- Leaf predicate for depth-`≤ 1` effective-OR leaves (input literals or depth-`≤ 1` OR gates). -/
private def isDepthOneEffOrLeaf {n S : ℕ} (p : Program Unbounded.signature n S) :
    (Fin n × Bool) ⊕ (Fin S × Bool) → Prop
  | Sum.inl _ => True
  | Sum.inr (j, b) =>
    (p.lines j).op ≠ .not ∧ isEffOrOp (p.lines j).op b = true ∧
    p.depthsWith Unbounded.andOrCost j ≤ 1

/-- Combine all depth-`≤ 1` effective-OR leaves in `leaves` into at most one single-clause star
term whose union equals the disjunction of those leaves. -/
private theorem exists_starTerm_of_depthOne_effOr_leaves {n S m : ℕ}
    (p : Program Unbounded.signature n S)
    (inp : BitString m → BitString m → BitString n)
    (isLeftCoord : Fin n → Bool)
    (hinp_left : ∀ i u v₁ v₂, isLeftCoord i = true → inp u v₁ i = inp u v₂ i)
    (hinp_right : ∀ i u₁ u₂ v, isLeftCoord i = false → inp u₁ v i = inp u₂ v i)
    (leaves : List ((Fin n × Bool) ⊕ (Fin S × Bool))) :
    ∃ termA : List (List (Cslib.CoBicliqueClause (BitString m) (BitString m))),
      (termA.map fun t => 1 + t.length).sum ≤ 2 ∧
      ∀ u v, (∃ t ∈ termA, ∀ c ∈ t, u ∈ c.rowSet ∨ v ∈ c.colSet) ↔
        ∃ item ∈ leaves, isDepthOneEffOrLeaf p item ∧ evalStripped p (inp u v) item = true := by
  classical
  have hcl : ∀ item : {it // it ∈ leaves ∧ isDepthOneEffOrLeaf p it},
      ∃ cl : Cslib.CoBicliqueClause (BitString m) (BitString m),
        ∀ u v, evalStripped p (inp u v) item.val = true ↔ u ∈ cl.rowSet ∨ v ∈ cl.colSet :=
    fun item => exists_coBiclique_of_depthOne_effOr p inp isLeftCoord hinp_left hinp_right
      item.val fun j b hjb => by
        have hA := item.property.2
        rw [hjb] at hA
        exact hA
  choose clA hclA using hcl
  let singleA : List (Cslib.CoBicliqueClause (BitString m) (BitString m)) :=
    [{ rowSet := {u | ∃ it : {it // it ∈ leaves ∧ isDepthOneEffOrLeaf p it}, u ∈ (clA it).rowSet}
       colSet := {v | ∃ it : {it // it ∈ leaves ∧ isDepthOneEffOrLeaf p it}, v ∈ (clA it).colSet} }]
  refine ⟨if Nonempty {it // it ∈ leaves ∧ isDepthOneEffOrLeaf p it} then [singleA] else [],
    ?_, fun u v => ?_⟩
  · split_ifs
    · simp only [singleA, List.map_cons, List.map_nil, List.length_cons, List.length_nil,
        List.sum_cons, List.sum_nil, add_zero, le_refl]
    · simp only [List.map_nil, List.sum_nil, Nat.zero_le]
  · constructor
    · rintro ⟨t, ht, hall⟩
      by_cases hne : Nonempty {it // it ∈ leaves ∧ isDepthOneEffOrLeaf p it}
      · simp only [hne, ↓reduceIte, List.mem_singleton] at ht
        subst ht
        rcases hall _ (List.mem_singleton_self _) with ⟨it, hl⟩ | ⟨it, hr⟩
        · exact ⟨it.val, it.property.1, it.property.2, (hclA it u v).mpr (Or.inl hl)⟩
        · exact ⟨it.val, it.property.1, it.property.2, (hclA it u v).mpr (Or.inr hr)⟩
      · simp only [hne, ↓reduceIte] at ht
        nomatch ht
    · rintro ⟨item, hmem, hA, hev⟩
      have hne : Nonempty {it // it ∈ leaves ∧ isDepthOneEffOrLeaf p it} := ⟨⟨item, hmem, hA⟩⟩
      refine ⟨singleA, by simp only [hne, ↓reduceIte, List.mem_singleton], fun c hc => ?_⟩
      simp only [singleA, List.mem_singleton] at hc
      subst hc
      rcases (hclA ⟨item, hmem, hA⟩ u v).mp hev with hl | hr
      · exact Or.inl ⟨⟨item, hmem, hA⟩, hl⟩
      · exact Or.inr ⟨⟨item, hmem, hA⟩, hr⟩

/-- Key DAG bound: if `C : Circuit Unbounded.signature n 1` (`C.depthWith andOrCost ≤ 3`) computes
a selector-switched wrapper around `G m`, then `bipartiteStarCoverCost (G m) ≤ (C.size + 2) ^ 2`. -/
private theorem starCoverCost_le_sq_of_depthThree_selfDual {n m : ℕ}
    (A : Matrix (BitString m) (BitString m) Bool)
    (inp : Bool → BitString m → BitString m → BitString n)
    (isLeftCoord : Fin n → Bool)
    (hinp_left : ∀ sel i u v₁ v₂, isLeftCoord i = true → inp sel u v₁ i = inp sel u v₂ i)
    (hinp_right : ∀ sel i u₁ u₂ v, isLeftCoord i = false → inp sel u₁ v i = inp sel u₂ v i)
    (C : Circuit Unbounded.signature n 1)
    (hdepth : C.depthWith Unbounded.andOrCost ≤ 3)
    (hcomp : ∀ sel u v, C.eval Unbounded.interpretation (inp sel u v) 0 = (sel != A u v)) :
    Cslib.bipartiteStarCoverCost A ≤ (C.size + 2) ^ 2 := by
  classical
  let p := C.program
  let S := C.size
  obtain ⟨sel, root, hroot_eval, hroot_props⟩ :=
    exists_selfDual_effOrRoot A inp C hdepth hcomp
  let leaves := expandEffOrAux p (strippedRank root) root
  obtain ⟨termA, hcostA, htermA_iff⟩ := exists_starTerm_of_depthOne_effOr_leaves p (inp sel)
    isLeftCoord (hinp_left sel) (hinp_right sel) leaves
  let kindBGates : List (Fin S) :=
    (List.finRange S).filter fun j =>
      decide (Sum.inr (j, !effOrPol (p.lines j).op) ∈ leaves ∧
        (p.lines j).op ≠ .not ∧ p.depthsWith Unbounded.andOrCost j ≤ 2)
  let htermB_build (j : Fin S) (hne : (p.lines j).op ≠ .not)
      (hj2 : p.depthsWith Unbounded.andOrCost j ≤ 2) :=
    exists_starTerm_of_depthTwo_effAnd p (inp sel) isLeftCoord (hinp_left sel) (hinp_right sel)
      j hne hj2
  let termOfGateB (j : Fin S) : List (Cslib.CoBicliqueClause (BitString m) (BitString m)) :=
    if h : (p.lines j).op ≠ .not ∧ p.depthsWith Unbounded.andOrCost j ≤ 2 then
      Classical.choose (htermB_build j h.1 h.2)
    else [⟨∅, ∅⟩]
  let terms := termA ++ kindBGates.map termOfGateB
  have hcov : Cslib.IsBipartiteStarCover A terms := by
    intro u v
    rw [← hroot_eval u v,
      evalStripped_iff_mem_expandEffOrAux p (inp sel u v) (strippedRank root) root]
    simp only [terms, List.mem_append, List.mem_map]
    constructor
    · rintro ⟨item, hmem, hev⟩
      cases item with
      | inl lit =>
        obtain ⟨t, ht, hall⟩ := (htermA_iff u v).mpr ⟨Sum.inl lit, hmem, trivial, hev⟩
        exact ⟨t, Or.inl ht, hall⟩
      | inr jb =>
        rcases jb with ⟨j, b⟩
        obtain ⟨hne, hcases⟩ := mem_expandEffOrAux_props p (strippedRank root) le_rfl (D := 3)
          (fun j₀ b₀ h0 => let ⟨h1, h2, h3⟩ := hroot_props j₀ b₀ h0; ⟨h1, h2, fun _ => h3⟩)
          le_rfl hmem j b rfl
        rcases hcases with ⟨hor, hd1⟩ | ⟨hand, hd2⟩
        · obtain ⟨t, ht, hall⟩ := (htermA_iff u v).mpr ⟨Sum.inr (j, b), hmem, ⟨hne, hor, hd1⟩, hev⟩
          exact ⟨t, Or.inl ht, hall⟩
        · have hb_eq : b = !effOrPol (p.lines j).op := eq_not_effOrPol_of_isEffAnd hne hand
          subst hb_eq
          have hjB : j ∈ kindBGates := by
            simp only [kindBGates, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
            exact ⟨hmem, hne, hd2⟩
          refine ⟨termOfGateB j, Or.inr ⟨j, hjB, rfl⟩, ?_⟩
          have hcond : (p.lines j).op ≠ .not ∧ p.depthsWith Unbounded.andOrCost j ≤ 2 := ⟨hne, hd2⟩
          dsimp only [termOfGateB]
          rw [dite_eq_left hcond]
          exact ((Classical.choose_spec (htermB_build j hne hd2)).2 u v).mp hev
    · rintro ⟨t, htA | ⟨j, hjB, rfl⟩, hall⟩
      · obtain ⟨item, hmem, _, hev⟩ := (htermA_iff u v).mp ⟨t, htA, hall⟩
        exact ⟨item, hmem, hev⟩
      · simp only [kindBGates, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq] at hjB
        obtain ⟨hmem, hne, hd2⟩ := hjB
        have hcond : (p.lines j).op ≠ .not ∧ p.depthsWith Unbounded.andOrCost j ≤ 2 := ⟨hne, hd2⟩
        dsimp only [termOfGateB] at hall
        rw [dite_eq_left hcond] at hall
        exact ⟨_, hmem, ((Classical.choose_spec (htermB_build j hne hd2)).2 u v).mpr hall⟩
  refine (Cslib.bipartiteStarCoverCost_le_of_isBipartiteStarCover hcov).trans
    (starCover_append_cost_le termA kindBGates termOfGateB hcostA
      ((List.length_filter_le _ _).trans_eq List.length_finRange)
      fun j => by
        dsimp only [termOfGateB]
        split_ifs with h
        · have := (Classical.choose_spec (htermB_build j h.1 h.2)).1
          omega
        · simp only [List.length_singleton]
          omega)

end DepthThreeDAGToStarCover

/-- Selector-bit input packing `(sel, u, v, 0…)` into `BitString n` (`n ≥ 7`, `m = (n - 1) / 2`)
and its evaluation on the self-dualized language `{w | (w.headD false != fG (w.drop 1)) = true}`. -/
private def selfDualInp {n : ℕ} (sel : Bool) (u v : BitString ((n - 1) / 2)) : BitString n :=
  fun idx =>
    if idx.val = 0 then sel
    else if h1 : idx.val - 1 < (n - 1) / 2 then u ⟨idx.val - 1, h1⟩
    else if h2 : idx.val - 1 - (n - 1) / 2 < (n - 1) / 2 then v ⟨idx.val - 1 - (n - 1) / 2, h2⟩
    else false

private theorem selfDualInp_slice_eq
    (G : ∀ m : ℕ, Matrix (BitString m) (BitString m) Bool)
    {fG : List Bool → Bool}
    (hfG_iff : ∀ w, w ∈ (languageOfBipartiteFamily G : Set (List Bool)) ↔ fG w = true)
    {n : ℕ} (hn7 : 7 ≤ n) (sel : Bool) (u v : BitString ((n - 1) / 2)) :
    Language.slice ({w : List Bool | (w.headD false != fG (w.drop 1)) = true} : Language Bool) n
        (selfDualInp sel u v) = (sel != G ((n - 1) / 2) u v) := by
  let m := (n - 1) / 2
  have hhead_eq : (List.ofFn (selfDualInp (n := n) sel u v)).headD false = sel := by
    have hn_pos : 0 < n := by omega
    cases hlist : List.ofFn (selfDualInp (n := n) sel u v) with
    | nil =>
      have hlen := congrArg List.length hlist
      simp only [List.length_ofFn, List.length_nil] at hlen
      omega
    | cons b bs =>
      have hget : (List.ofFn (selfDualInp (n := n) sel u v))[0]'(by
          rw [List.length_ofFn]; exact hn_pos) = b := by simp [hlist]
      rw [List.getElem_ofFn] at hget
      simpa only [List.headD_cons, selfDualInp, ↓reduceIte] using hget.symm
  have hfG_eq : fG ((List.ofFn (selfDualInp (n := n) sel u v)).drop 1) = G m u v := by
    rw [Bool.eq_iff_iff, ← hfG_iff, languageOfBipartiteFamily, Language.mem_ofSlices]
    have hdiv_eq : ((List.ofFn (selfDualInp (n := n) sel u v)).drop 1).length / 2 = m := by
      rw [List.length_drop, List.length_ofFn]
    have hG_congr : ∀ (m' : ℕ) (hm' : m' = m) (u' v' : BitString m'),
        (∀ i : Fin m, u' (Fin.cast hm'.symm i) = u i) →
        (∀ j : Fin m, v' (Fin.cast hm'.symm j) = v j) →
        (G m' u' v' = true ↔ G m u v = true) := by
      rintro m' rfl u' v' hu hv
      have hu_eq : u' = u := funext hu
      have hv_eq : v' = v := funext hv
      rw [hu_eq, hv_eq]
    refine hG_congr _ hdiv_eq _ _ (fun i => ?_) (fun j => ?_)
    · dsimp only [Fin.val_cast]
      rw [Fin.getElem_fin, List.getElem_drop, List.getElem_ofFn]
      dsimp only [selfDualInp]
      have h0 : 1 + i.val ≠ 0 := by omega
      have h1 : (1 + i.val) - 1 < m := by omega
      rw [ite_eq_right h0, dite_eq_left h1]
      congr 1
      ext
      dsimp only
      omega
    · dsimp only [Fin.val_cast]
      rw [Fin.getElem_fin, List.getElem_drop, List.getElem_ofFn]
      have hidx_eq :
          (⟨1 + (((List.ofFn (selfDualInp (n := n) sel u v)).drop 1).length / 2 + j.val),
            by omega⟩ : Fin n) = ⟨1 + (m + j.val), by omega⟩ := by
        ext
        dsimp only
        rw [hdiv_eq]
      rw [hidx_eq]
      dsimp only [selfDualInp]
      have h0 : 1 + (m + j.val) ≠ 0 := by omega
      have hnot1 : ¬ ((1 + (m + j.val)) - 1 < m) := by omega
      have h2 : (1 + (m + j.val)) - 1 - m < m := by omega
      rw [ite_eq_right h0, dite_eq_right hnot1, dite_eq_left h2]
      congr 1
      ext
      dsimp only
      omega
  rw [Bool.eq_iff_iff,
    Language.slice_eq_true_iff (L := ({w : List Bool | (w.headD false != fG (w.drop 1)) = true} :
      Language Bool))]
  change ((List.ofFn (selfDualInp (n := n) sel u v)).headD false !=
    fG ((List.ofFn (selfDualInp (n := n) sel u v)).drop 1)) = true ↔ _
  rw [hhead_eq, hfG_eq]

private theorem starCoverCost_exp_to_circuitSize_gt {c : ℝ} {n s : ℕ} (hc : 0 < c)
    (hn7 : 7 ≤ n) (hn_ceil : ⌈(48 : ℝ) / c⌉₊ ≤ n)
    (hsc_gt : (2 : ℝ) ^ (c * (((n - 1) / 2 : ℕ) : ℝ)) < ((s + 2 : ℕ) : ℝ) ^ 2) :
    (2 : ℝ) ^ ((c / 8) * (n : ℝ)) < (s : ℝ) := by
  by_contra hle
  push Not at hle
  have h1_le_pow : (1 : ℝ) ≤ (2 : ℝ) ^ ((c / 8) * (n : ℝ)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hsz2 : ((s + 2 : ℕ) : ℝ) ≤ 3 * (2 : ℝ) ^ ((c / 8) * (n : ℝ)) := by cast_linarith
  have hpow_sq : ((2 : ℝ) ^ ((c / 8) * (n : ℝ))) ^ 2 = (2 : ℝ) ^ ((c / 4) * (n : ℝ)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  have hsq_le : ((s + 2 : ℕ) : ℝ) ^ 2 ≤ 9 * (2 : ℝ) ^ ((c / 4) * (n : ℝ)) :=
    calc ((s + 2 : ℕ) : ℝ) ^ 2
        ≤ (3 * (2 : ℝ) ^ ((c / 8) * (n : ℝ))) ^ 2 := pow_le_pow_left₀ (by positivity) hsz2 2
      _ = 9 * ((2 : ℝ) ^ ((c / 8) * (n : ℝ))) ^ 2 := by ring
      _ = 9 * (2 : ℝ) ^ ((c / 4) * (n : ℝ)) := by rw [hpow_sq]
  have h48_le : (48 : ℝ) / c ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn_ceil)
  have h4_le : (4 : ℝ) ≤ (c / 12) * (n : ℝ) := by
    have hcn : (48 : ℝ) ≤ (n : ℝ) * c := (div_le_iff₀ hc).mp h48_le
    linarith
  have h9_lt : (9 : ℝ) < (2 : ℝ) ^ ((c / 12) * (n : ℝ)) := by
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
    have hle16 : (16 : ℝ) ≤ (2 : ℝ) ^ ((c / 12) * (n : ℝ)) :=
      h16 ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num) h4_le
    linarith
  have h3m_ge_n : (n : ℝ) ≤ 3 * (((n - 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n ≤ 3 * ((n - 1) / 2))
  have hcm_ge : (c / 3) * (n : ℝ) ≤ c * (((n - 1) / 2 : ℕ) : ℝ) := by
    have := mul_le_mul_of_nonneg_left h3m_ge_n hc.le
    linarith
  have hpow_lt : 9 * (2 : ℝ) ^ ((c / 4) * (n : ℝ)) <
      (2 : ℝ) ^ (c * (((n - 1) / 2 : ℕ) : ℝ)) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ((c / 4) * (n : ℝ)) :=
      Real.rpow_pos_of_pos (by norm_num) _
    calc 9 * (2 : ℝ) ^ ((c / 4) * (n : ℝ))
        < (2 : ℝ) ^ ((c / 12) * (n : ℝ)) * (2 : ℝ) ^ ((c / 4) * (n : ℝ)) :=
          mul_lt_mul_of_pos_right h9_lt hpos
      _ = (2 : ℝ) ^ ((c / 3) * (n : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (c * (((n - 1) / 2 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hcm_ge
  linarith

/-- Conditional step reducing `DepthThreeStronglyExpForP` [Valiant1977], [PaturiSaksZane2000] to
strongly exponential bipartite star-cover lower bounds `2 ^ (c * m) < bipartiteStarCoverCost (G m)`
for a bipartite family with `languageOfBipartiteFamily G ∈ P` [Jukna2006]. -/
theorem depthThreeStronglyExpForP_of_starCoverCost_exp_lb
    (G : ∀ m : ℕ, Matrix (BitString m) (BitString m) Bool) {c : ℝ} {M₀ : ℕ} (hc : 0 < c)
    (hP : (languageOfBipartiteFamily G : Set (List Bool)) ∈
      Cslib.Complexity.P Turing.MultiTapeTM.encBits)
    (hlb : ∀ m ≥ M₀, (2 : ℝ) ^ (c * (m : ℝ)) < (Cslib.bipartiteStarCoverCost (G m) : ℝ)) :
    DepthThreeStronglyExpForP := by
  obtain ⟨fG, hfG_poly, hfG_iff⟩ := hP
  let L_sd : Language Bool := {w : List Bool | (w.headD false != fG (w.drop 1)) = true}
  have hL_P : (L_sd : Set (List Bool)) ∈ Cslib.Complexity.P encBits := by
    refine ⟨fun w => w.headD false != fG (w.drop 1), ?_, fun _ => Iff.rfl⟩
    have hdrop : ComputableInPolyTime (fun w : List Bool => w.drop 1) encBits encBits :=
      ComputableInPolyTime.bitsDropWithInput ComputableInPolyTime.id'
        (ComputableInPolyTime.const 1)
    have hhead : ComputableInPolyTime (fun w : List Bool => w.headD false) encBits encBool :=
      ComputableInPolyTime.headD false
    have hfG_drop : ComputableInPolyTime (fun w : List Bool => fG (w.drop 1)) encBits encBool :=
      hfG_poly.comp hdrop
    fun_prop
  let N : ℕ := max (2 * M₀ + 7) (⌈(48 : ℝ) / c⌉₊ + 7)
  refine ⟨L_sd, c / 8, N, by positivity, hL_P, fun n hn C hComp hDepth => ?_⟩
  have hn7 : 7 ≤ n := (Nat.le_add_left 7 _).trans ((le_max_left _ _).trans hn)
  let m := (n - 1) / 2
  have hm_M0 : M₀ ≤ m := by
    have : 2 * M₀ + 7 ≤ n := (le_max_left _ _).trans hn
    omega
  let isLeftCoord (idx : Fin n) : Bool := decide (0 < idx.val ∧ idx.val - 1 < m)
  have hinp_left : ∀ sel i u v₁ v₂, isLeftCoord i = true →
      selfDualInp (n := n) sel u v₁ i = selfDualInp (n := n) sel u v₂ i := by
    intro sel i u v₁ v₂ hl
    simp only [isLeftCoord, decide_eq_true_eq] at hl
    have h0 : i.val ≠ 0 := by omega
    have h1 : i.val - 1 < (n - 1) / 2 := hl.2
    simp only [selfDualInp, h0, ↓reduceIte, h1, ↓reduceDIte]
  have hinp_right : ∀ sel i u₁ u₂ v, isLeftCoord i = false →
      selfDualInp (n := n) sel u₁ v i = selfDualInp (n := n) sel u₂ v i := by
    intro sel i u₁ u₂ v hr
    simp only [isLeftCoord, decide_eq_false_iff_not, not_and] at hr
    by_cases h0 : i.val = 0
    · simp only [selfDualInp, h0, ↓reduceIte]
    · have hnot1 : ¬ (i.val - 1 < (n - 1) / 2) := hr (Nat.pos_of_ne_zero h0)
      simp only [selfDualInp, h0, ↓reduceIte, hnot1, ↓reduceDIte]
  have hC_eval : ∀ sel u v,
      C.eval Unbounded.interpretation (selfDualInp (n := n) sel u v) 0 = (sel != G m u v) :=
    fun sel u v =>
      (congrFun (hComp (selfDualInp (n := n) sel u v)) 0).trans
        (selfDualInp_slice_eq G hfG_iff hn7 sel u v)
  have hsc_sq : Cslib.bipartiteStarCoverCost (G m) ≤ (C.size + 2) ^ 2 :=
    starCoverCost_le_sq_of_depthThree_selfDual (G m) (selfDualInp (n := n)) isLeftCoord
      hinp_left hinp_right C hDepth hC_eval
  exact starCoverCost_exp_to_circuitSize_gt hc hn7
    ((Nat.le_add_right _ 7).trans ((le_max_right _ _).trans hn))
    ((hlb m hm_M0).trans_le (by exact_mod_cast hsc_sq))

/-! ### Section 5: Characteristic-free Pudlák–Rödl projective-dimension bridge -/

section PudlakRodlBridge

private def stepLeftCond {K : Type*} [Zero K] {m₁ m₂ s n : ℕ}
    (step : BranchingProgram.Step (Fin (m₁ + m₂)) Bool (Fin n))
    (emb : Fin (n + 1) → Fin (s + 1)) (u : BitString m₁) (ψ : Fin (s + 1) → K) : Prop :=
  match step with
  | .sink true => ψ (emb (Fin.last n)) = ψ (Fin.last s)
  | .sink false => ψ (emb (Fin.last n)) = 0
  | .branch i next =>
    Fin.addCases
      (fun i₁ => ψ (emb (Fin.last n)) = ψ (emb (next (u i₁)).castSucc))
      (fun _ => True) i

private def stepRightCond {K : Type*} {m₁ m₂ s n : ℕ}
    (step : BranchingProgram.Step (Fin (m₁ + m₂)) Bool (Fin n))
    (emb : Fin (n + 1) → Fin (s + 1)) (v : BitString m₂) (ψ : Fin (s + 1) → K) : Prop :=
  match step with
  | .sink _ => True
  | .branch i next =>
    Fin.addCases
      (fun _ => True)
      (fun i₂ => ψ (emb (Fin.last n)) = ψ (emb (next (v i₂)).castSucc)) i

private def bpLeftCond {K : Type*} [Zero K] {m₁ m₂ s : ℕ} :
    {n : ℕ} → BranchingProgram.Nodes (Fin (m₁ + m₂)) Bool n →
      (Fin n → Fin (s + 1)) → BitString m₁ → (Fin (s + 1) → K) → Prop
  | _, .empty, _, _, _ => True
  | _, .node P step, emb, u, ψ =>
    bpLeftCond P (emb ∘ Fin.castSucc) u ψ ∧ stepLeftCond step emb u ψ

private def bpRightCond {K : Type*} {m₁ m₂ s : ℕ} :
    {n : ℕ} → BranchingProgram.Nodes (Fin (m₁ + m₂)) Bool n →
      (Fin n → Fin (s + 1)) → BitString m₂ → (Fin (s + 1) → K) → Prop
  | _, .empty, _, _, _ => True
  | _, .node P step, emb, v, ψ =>
    bpRightCond P (emb ∘ Fin.castSucc) v ψ ∧ stepRightCond step emb v ψ

private theorem bpLeftCond_zero {K : Type*} [Zero K] {m₁ m₂ s : ℕ} :
    ∀ {n : ℕ} (P : BranchingProgram.Nodes (Fin (m₁ + m₂)) Bool n)
      (emb : Fin n → Fin (s + 1)) (u : BitString m₁),
      bpLeftCond P emb u (0 : Fin (s + 1) → K)
  | _, .empty, _, _ => trivial
  | _, .node P step, emb, u => by
    simp only [bpLeftCond]
    refine ⟨bpLeftCond_zero P _ u, ?_⟩
    cases step with
    | sink b => cases b <;> rfl
    | branch i _ =>
      dsimp only [stepLeftCond]
      induction i using Fin.addCases with
      | left _ => simp only [Fin.addCases_left]; rfl
      | right _ => simp only [Fin.addCases_right]

private theorem bpLeftCond_add {K : Type*} [AddZeroClass K] {m₁ m₂ s : ℕ} :
    ∀ {n : ℕ} (P : BranchingProgram.Nodes (Fin (m₁ + m₂)) Bool n)
      (emb : Fin n → Fin (s + 1)) (u : BitString m₁) {ψ₁ ψ₂ : Fin (s + 1) → K},
      bpLeftCond P emb u ψ₁ → bpLeftCond P emb u ψ₂ → bpLeftCond P emb u (ψ₁ + ψ₂)
  | _, .empty, _, _, _, _, _, _ => trivial
  | _, .node P step, emb, u, _, _, h₁, h₂ => by
    simp only [bpLeftCond] at h₁ h₂ ⊢
    rcases h₁ with ⟨hP₁, hs₁⟩
    rcases h₂ with ⟨hP₂, hs₂⟩
    refine ⟨bpLeftCond_add P _ u hP₁ hP₂, ?_⟩
    cases step with
    | sink b =>
      cases b
      · simp only [stepLeftCond, Pi.add_apply] at hs₁ hs₂ ⊢
        rw [hs₁, hs₂, add_zero]
      · simp only [stepLeftCond, Pi.add_apply] at hs₁ hs₂ ⊢
        rw [hs₁, hs₂]
    | branch i next =>
      dsimp only [stepLeftCond] at hs₁ hs₂ ⊢
      induction i using Fin.addCases with
      | left i₁ =>
        simp only [Fin.addCases_left, Pi.add_apply] at hs₁ hs₂ ⊢
        rw [hs₁, hs₂]
      | right _ => simp only [Fin.addCases_right]

private theorem bpLeftCond_smul {K : Type*} [Semiring K] {m₁ m₂ s : ℕ} :
    ∀ {n : ℕ} (P : BranchingProgram.Nodes (Fin (m₁ + m₂)) Bool n)
      (emb : Fin n → Fin (s + 1)) (u : BitString m₁) (c : K) {ψ : Fin (s + 1) → K},
      bpLeftCond P emb u ψ → bpLeftCond P emb u (c • ψ)
  | _, .empty, _, _, _, _, _ => trivial
  | _, .node P step, emb, u, c, _, h => by
    simp only [bpLeftCond] at h ⊢
    rcases h with ⟨hP, hs⟩
    refine ⟨bpLeftCond_smul P _ u c hP, ?_⟩
    cases step with
    | sink b =>
      cases b
      · simp only [stepLeftCond, Pi.smul_apply, smul_eq_mul] at hs ⊢
        rw [hs, mul_zero]
      · simp only [stepLeftCond, Pi.smul_apply, smul_eq_mul] at hs ⊢
        rw [hs]
    | branch i next =>
      dsimp only [stepLeftCond] at hs ⊢
      induction i using Fin.addCases with
      | left i₁ =>
        simp only [Fin.addCases_left, Pi.smul_apply, smul_eq_mul] at hs ⊢
        rw [hs]
      | right _ => simp only [Fin.addCases_right]

private theorem bpRightCond_zero {K : Type*} [Zero K] {m₁ m₂ s : ℕ} :
    ∀ {n : ℕ} (P : BranchingProgram.Nodes (Fin (m₁ + m₂)) Bool n)
      (emb : Fin n → Fin (s + 1)) (v : BitString m₂),
      bpRightCond P emb v (0 : Fin (s + 1) → K)
  | _, .empty, _, _ => trivial
  | _, .node P step, emb, v => by
    simp only [bpRightCond]
    refine ⟨bpRightCond_zero P _ v, ?_⟩
    cases step with
    | sink _ => trivial
    | branch i _ =>
      dsimp only [stepRightCond]
      induction i using Fin.addCases with
      | left _ => simp only [Fin.addCases_left]
      | right _ => simp only [Fin.addCases_right]; rfl

private theorem bpRightCond_add {K : Type*} [AddZeroClass K] {m₁ m₂ s : ℕ} :
    ∀ {n : ℕ} (P : BranchingProgram.Nodes (Fin (m₁ + m₂)) Bool n)
      (emb : Fin n → Fin (s + 1)) (v : BitString m₂) {ψ₁ ψ₂ : Fin (s + 1) → K},
      bpRightCond P emb v ψ₁ → bpRightCond P emb v ψ₂ → bpRightCond P emb v (ψ₁ + ψ₂)
  | _, .empty, _, _, _, _, _, _ => trivial
  | _, .node P step, emb, v, _, _, h₁, h₂ => by
    simp only [bpRightCond] at h₁ h₂ ⊢
    rcases h₁ with ⟨hP₁, hs₁⟩
    rcases h₂ with ⟨hP₂, hs₂⟩
    refine ⟨bpRightCond_add P _ v hP₁ hP₂, ?_⟩
    cases step with
    | sink _ => trivial
    | branch i next =>
      dsimp only [stepRightCond] at hs₁ hs₂ ⊢
      induction i using Fin.addCases with
      | left _ => simp only [Fin.addCases_left]
      | right i₂ =>
        simp only [Fin.addCases_right, Pi.add_apply] at hs₁ hs₂ ⊢
        rw [hs₁, hs₂]

private theorem bpRightCond_smul {K : Type*} [Semiring K] {m₁ m₂ s : ℕ} :
    ∀ {n : ℕ} (P : BranchingProgram.Nodes (Fin (m₁ + m₂)) Bool n)
      (emb : Fin n → Fin (s + 1)) (v : BitString m₂) (c : K) {ψ : Fin (s + 1) → K},
      bpRightCond P emb v ψ → bpRightCond P emb v (c • ψ)
  | _, .empty, _, _, _, _, _ => trivial
  | _, .node P step, emb, v, c, _, h => by
    simp only [bpRightCond] at h ⊢
    rcases h with ⟨hP, hs⟩
    refine ⟨bpRightCond_smul P _ v c hP, ?_⟩
    cases step with
    | sink _ => trivial
    | branch i next =>
      dsimp only [stepRightCond] at hs ⊢
      induction i using Fin.addCases with
      | left _ => simp only [Fin.addCases_left]
      | right i₂ =>
        simp only [Fin.addCases_right, Pi.smul_apply, smul_eq_mul] at hs ⊢
        rw [hs]

private theorem bpCond_iff_eval {K : Type*} [Zero K] {m₁ m₂ s : ℕ}
    (u : BitString m₁) (v : BitString m₂) (ψ : Fin (s + 1) → K) :
    ∀ {n : ℕ} (P : BranchingProgram.Nodes (Fin (m₁ + m₂)) Bool n) (emb : Fin n → Fin (s + 1)),
      (bpLeftCond P emb u ψ ∧ bpRightCond P emb v ψ) ↔
        ∀ q : Fin n, ψ (emb q) = if P.eval (Fin.append u v) q then ψ (Fin.last s) else 0
  | _, .empty, _ => ⟨fun _ q => q.elim0, fun _ => ⟨trivial, trivial⟩⟩
  | _, .node P step, emb => by
    constructor
    · rintro ⟨⟨hLP, hLs⟩, ⟨hRP, hRs⟩⟩
      have ih := (bpCond_iff_eval u v ψ P (emb ∘ Fin.castSucc)).mp ⟨hLP, hRP⟩
      intro q
      refine Fin.lastCases ?_ (fun q' => ?_) q
      · cases step with
        | sink b =>
          cases b <;> simpa [stepLeftCond, BranchingProgram.Nodes.eval_node_last_sink] using hLs
        | branch i next =>
          rw [BranchingProgram.Nodes.eval_node_last_branch]
          dsimp only [stepLeftCond] at hLs
          dsimp only [stepRightCond] at hRs
          induction i using Fin.addCases with
          | left i₁ =>
            simp only [Fin.addCases_left] at hLs
            rw [hLs, Fin.append_left]
            exact ih (next (u i₁))
          | right i₂ =>
            simp only [Fin.addCases_right] at hRs
            rw [hRs, Fin.append_right]
            exact ih (next (v i₂))
      · rw [BranchingProgram.Nodes.eval_node_castSucc]
        exact ih q'
    · intro hall
      have ih := (bpCond_iff_eval u v ψ P (emb ∘ Fin.castSucc)).mpr fun q' => by
        simpa only [Function.comp_apply, BranchingProgram.Nodes.eval_node_castSucc] using
          hall q'.castSucc
      refine ⟨⟨ih.1, ?_⟩, ⟨ih.2, ?_⟩⟩
      · cases step with
        | sink b =>
          have hlast := hall (Fin.last _)
          rw [BranchingProgram.Nodes.eval_node_last_sink] at hlast
          cases b <;> simpa [stepLeftCond] using hlast
        | branch i next =>
          dsimp only [stepLeftCond]
          induction i using Fin.addCases with
          | left i₁ =>
            simp only [Fin.addCases_left]
            have hlast := hall (Fin.last _)
            have hprev := hall (next (u i₁)).castSucc
            rw [BranchingProgram.Nodes.eval_node_last_branch, Fin.append_left] at hlast
            rw [BranchingProgram.Nodes.eval_node_castSucc] at hprev
            exact hlast.trans hprev.symm
          | right _ => simp only [Fin.addCases_right]
      · cases step with
        | sink _ => trivial
        | branch i next =>
          dsimp only [stepRightCond]
          induction i using Fin.addCases with
          | left _ => simp only [Fin.addCases_left]
          | right i₂ =>
            simp only [Fin.addCases_right]
            have hlast := hall (Fin.last _)
            have hprev := hall (next (v i₂)).castSucc
            rw [BranchingProgram.Nodes.eval_node_last_branch, Fin.append_right] at hlast
            rw [BranchingProgram.Nodes.eval_node_castSucc] at hprev
            exact hlast.trans hprev.symm

end PudlakRodlBridge

/-- **Characteristic-free Pudlák–Rödl projective-dimension bound** [PudlakRodl1992]: over every
division ring `K`, every deterministic branching program
`bp : BranchingProgram (Fin (m₁ + m₂)) Bool` satisfies
`bipartiteProjDim K (splitMatrix bp.eval) ≤ bp.size + 1`. -/
theorem bipartiteProjDim_le_branchingProgram_size_add_one (K : Type*) [DivisionRing K] {m₁ m₂ : ℕ}
    (bp : Cslib.BranchingPrograms.BranchingProgram (Fin (m₁ + m₂)) Bool) :
    Cslib.bipartiteProjDim K (splitMatrix bp.eval) ≤ bp.size + 1 := by
  let s := bp.size
  let L (u : BitString m₁) : Submodule K (Fin (s + 1) → K) :=
    { carrier := {ψ | bpLeftCond bp.nodes Fin.castSucc u ψ}
      zero_mem' := bpLeftCond_zero bp.nodes Fin.castSucc u
      add_mem' := bpLeftCond_add bp.nodes Fin.castSucc u
      smul_mem' := fun c _ h => bpLeftCond_smul bp.nodes Fin.castSucc u c h }
  let R (v : BitString m₂) : Submodule K (Fin (s + 1) → K) :=
    { carrier := {ψ | bpRightCond bp.nodes Fin.castSucc v ψ ∧
        ψ bp.start.castSucc = ψ (Fin.last s)}
      zero_mem' := ⟨bpRightCond_zero bp.nodes Fin.castSucc v, rfl⟩
      add_mem' := fun ⟨h₁, e₁⟩ ⟨h₂, e₂⟩ =>
        ⟨bpRightCond_add bp.nodes Fin.castSucc v h₁ h₂, by simp [e₁, e₂]⟩
      smul_mem' := fun c _ ⟨h, e⟩ =>
        ⟨bpRightCond_smul bp.nodes Fin.castSucc v c h, by simp [e]⟩ }
  refine Cslib.bipartiteProjDim_le_of_isBipartiteProjRep (L := L) (R := R) fun u v => ?_
  simp only [splitMatrix, Matrix.of_apply, BranchingProgram.eval]
  constructor
  · intro hev hbot
    let ψ : Fin (s + 1) → K :=
      Fin.lastCases (1 : K) fun q => if bp.nodes.eval (Fin.append u v) q then (1 : K) else 0
    have hψ_cond : bpLeftCond bp.nodes Fin.castSucc u ψ ∧ bpRightCond bp.nodes Fin.castSucc v ψ :=
      (bpCond_iff_eval u v ψ bp.nodes Fin.castSucc).mpr fun q => by
        simp [ψ]
    have hψ_start : ψ bp.start.castSucc = ψ (Fin.last s) := by
      simp [ψ, hev]
    have hψ_mem : ψ ∈ L u ⊓ R v := ⟨hψ_cond.1, hψ_cond.2, hψ_start⟩
    have hψ0 : ψ = 0 := (Submodule.mem_bot K).mp (hbot ▸ hψ_mem)
    have h10 : (1 : K) = 0 := by simpa [ψ] using congrFun hψ0 (Fin.last s)
    exact one_ne_zero h10
  · intro hne
    obtain ⟨ψ, ⟨hL, hR, hstart⟩, hψ_ne⟩ := (Submodule.ne_bot_iff _).mp hne
    have hall := (bpCond_iff_eval u v ψ bp.nodes Fin.castSucc).mp ⟨hL, hR⟩
    cases hev : bp.nodes.eval (Fin.append u v) bp.start with
    | true => rfl
    | false =>
      have h0_start : ψ bp.start.castSucc = 0 := by
        have h1 := hall bp.start
        simpa only [hev, Bool.false_eq_true, ↓reduceIte] using h1
      have hlast0 : ψ (Fin.last bp.size) = 0 := hstart.symm.trans h0_start
      have hψ_eq0 : ψ = 0 := by
        ext w
        refine Fin.lastCases ?_ (fun q => ?_) w
        · simpa only [Pi.zero_apply] using hlast0
        · simp only [Pi.zero_apply, hall q, hlast0, ite_self]
      exact False.elim (hψ_ne hψ_eq0)

section FormulaToBranchingProgram

/-- Sequential composition of branching-program node lists: run `P`, jumping to `qStart` in `Q`
whenever `P` reaches `.sink jumpVal`. -/
private def seqNodes {n q : ℕ} (i₀ : Fin n) (jumpVal : Bool)
    (Q : BranchingProgram.Nodes (Fin n) Bool q) (qStart : Fin q) :
    {p : ℕ} → BranchingProgram.Nodes (Fin n) Bool p →
      BranchingProgram.Nodes (Fin n) Bool (q + p)
  | _, .empty => Q
  | @Nat.succ p, .node P step =>
    let prev := seqNodes i₀ jumpVal Q qStart P
    let step' : BranchingProgram.Step (Fin n) Bool (Fin (q + p)) :=
      match step with
      | .sink b =>
        if b == jumpVal then .branch i₀ fun _ => qStart.castAdd p
        else .sink b
      | .branch i next => .branch i fun b => Fin.natAdd q (next b)
    prev.node step'

private theorem eval_seqNodes_left {n q : ℕ} (i₀ : Fin n) (jumpVal : Bool)
    (Q : BranchingProgram.Nodes (Fin n) Bool q) (qStart : Fin q) (x : BitString n) :
    ∀ {p : ℕ} (P : BranchingProgram.Nodes (Fin n) Bool p) (v : Fin q),
      (seqNodes i₀ jumpVal Q qStart P).eval x (v.castAdd p) = Q.eval x v
  | _, .empty, _ => rfl
  | @Nat.succ p, .node P _, v => by
    have hcast : v.castAdd (p + 1) = (v.castAdd p).castSucc := by ext; rfl
    rw [hcast]
    change ((seqNodes i₀ jumpVal Q qStart P).node _).eval x (v.castAdd p).castSucc = _
    rw [BranchingProgram.Nodes.eval_node_castSucc]
    exact eval_seqNodes_left i₀ jumpVal Q qStart x P v

private theorem eval_seqNodes_right {n q : ℕ} (i₀ : Fin n) (jumpVal : Bool)
    (Q : BranchingProgram.Nodes (Fin n) Bool q) (qStart : Fin q) (x : BitString n) :
    ∀ {p : ℕ} (P : BranchingProgram.Nodes (Fin n) Bool p) (w : Fin p),
      (seqNodes i₀ jumpVal Q qStart P).eval x (Fin.natAdd q w) =
        if P.eval x w == jumpVal then Q.eval x qStart else P.eval x w
  | _, .empty, w => w.elim0
  | @Nat.succ p, .node P step, w => by
    refine Fin.lastCases ?_ (fun w' => ?_) w
    · have hlast : Fin.natAdd q (Fin.last p) = Fin.last (q + p) := by ext; simp
      rw [hlast]
      cases step with
      | sink b =>
        rw [BranchingProgram.Nodes.eval_node_last_sink]
        by_cases hb : b == jumpVal
        · change ((seqNodes i₀ jumpVal Q qStart P).node
            (if b == jumpVal then .branch i₀ fun _ => qStart.castAdd p else .sink b)).eval x
            (Fin.last (q + p)) = _
          simp only [hb, ↓reduceIte, BranchingProgram.Nodes.eval_node_last_branch]
          exact eval_seqNodes_left i₀ jumpVal Q qStart x P qStart
        · change ((seqNodes i₀ jumpVal Q qStart P).node
            (if b == jumpVal then .branch i₀ fun _ => qStart.castAdd p else .sink b)).eval x
            (Fin.last (q + p)) = _
          simp only [hb, Bool.false_eq_true, ↓reduceIte,
            BranchingProgram.Nodes.eval_node_last_sink]
      | branch i next =>
        change ((seqNodes i₀ jumpVal Q qStart P).node
          (.branch i fun b => Fin.natAdd q (next b))).eval x (Fin.last (q + p)) = _
        rw [BranchingProgram.Nodes.eval_node_last_branch,
          BranchingProgram.Nodes.eval_node_last_branch]
        exact eval_seqNodes_right i₀ jumpVal Q qStart x P (next (x i))
    · have hcast : Fin.natAdd q w'.castSucc = (Fin.natAdd q w').castSucc := by ext; simp
      rw [hcast]
      change ((seqNodes i₀ jumpVal Q qStart P).node _).eval x (Fin.natAdd q w').castSucc = _
      rw [BranchingProgram.Nodes.eval_node_castSucc, BranchingProgram.Nodes.eval_node_castSucc]
      exact eval_seqNodes_right i₀ jumpVal Q qStart x P w'

private def bpLit {n : ℕ} (i : Fin n) (pol : Bool) : BranchingProgram (Fin n) Bool where
  nodes :=
    ((BranchingProgram.Nodes.empty.node (.sink false)).node (.sink true)).node
      (.branch i fun b => if b == pol then Fin.last 1 else (Fin.last 0).castSucc)
  start := Fin.last 2

private theorem eval_bpLit {n : ℕ} (i : Fin n) (pol : Bool) (x : BitString n) :
    (bpLit i pol).eval x = (x i == pol) := by
  change (((BranchingProgram.Nodes.empty.node (.sink false)).node (.sink true)).node
    (.branch i fun b => if b == pol then Fin.last 1 else (Fin.last 0).castSucc)).eval x
    (Fin.last 2) = (x i == pol)
  rw [BranchingProgram.Nodes.eval_node_last_branch]
  cases h : x i == pol
  · simp only [Bool.false_eq_true, ↓reduceIte, BranchingProgram.Nodes.eval_node_castSucc,
      BranchingProgram.Nodes.eval_node_last_sink]
  · simp only [↓reduceIte, BranchingProgram.Nodes.eval_node_last_sink]

private theorem bp_seq_combine {n : ℕ} (i₀ : Fin n) (jumpVal : Bool)
    (P₁ P₂ : BranchingProgram (Fin n) Bool) {d₁ d₂ : ℕ}
    (hsz₁ : P₁.size ≤ 3 * 2 ^ d₁) (hsz₂ : P₂.size ≤ 3 * 2 ^ d₂) :
    let bp : BranchingProgram (Fin n) Bool :=
      { nodes := seqNodes i₀ jumpVal P₂.nodes P₂.start P₁.nodes
        start := Fin.natAdd P₂.size P₁.start }
    (∀ x, bp.eval x = if P₁.eval x == jumpVal then P₂.eval x else P₁.eval x) ∧
      bp.size ≤ 3 * 2 ^ (max d₁ d₂ + 1) := by
  refine ⟨fun x => eval_seqNodes_right i₀ jumpVal P₂.nodes P₂.start x P₁.nodes P₁.start, ?_⟩
  change P₂.size + P₁.size ≤ 3 * 2 ^ (max d₁ d₂ + 1)
  rw [pow_succ, mul_two]
  have h1 : P₁.size ≤ 3 * 2 ^ max d₁ d₂ :=
    hsz₁.trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
  have h2 : P₂.size ≤ 3 * 2 ^ max d₁ d₂ :=
    hsz₂.trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))
  omega

private theorem exists_bp_of_isNNF {n : ℕ} (i₀ : Fin n) :
    ∀ (F : Formula Boolean.signature n), F.IsNNF →
      ∃ bp : BranchingProgram (Fin n) Bool,
        (∀ x, bp.eval x = F.eval Boolean.interpretation x) ∧ bp.size ≤ 3 * 2 ^ F.depth := by
  intro F hF
  induction hF with
  | input i =>
    exact ⟨bpLit i true, fun x => (eval_bpLit i true x).trans (by simp), by simp [bpLit]⟩
  | not_input i =>
    refine ⟨bpLit i false, fun x => (eval_bpLit i false x).trans ?_, by simp [bpLit]⟩
    rw [Formula.eval_not, Formula.eval_input]
    cases x i <;> rfl
  | const b =>
    refine ⟨BranchingProgram.const (Fin n) Bool b, fun x => by simp, ?_⟩
    simp only [BranchingProgram.size_const, Formula.depth_const]
    omega
  | @and F₁ F₂ _ _ ih₁ ih₂ =>
    obtain ⟨P₁, hP₁, hsz₁⟩ := ih₁
    obtain ⟨P₂, hP₂, hsz₂⟩ := ih₂
    obtain ⟨hev, hsz⟩ := bp_seq_combine i₀ true P₁ P₂ hsz₁ hsz₂
    refine ⟨_, fun x => ?_, by rwa [Formula.depth_and]⟩
    rw [hev x, hP₁ x, hP₂ x, Formula.eval_and]
    cases F₁.eval Boolean.interpretation x <;> rfl
  | @or F₁ F₂ _ _ ih₁ ih₂ =>
    obtain ⟨P₁, hP₁, hsz₁⟩ := ih₁
    obtain ⟨P₂, hP₂, hsz₂⟩ := ih₂
    obtain ⟨hev, hsz⟩ := bp_seq_combine i₀ false P₁ P₂ hsz₁ hsz₂
    refine ⟨_, fun x => ?_, by rwa [Formula.depth_or]⟩
    rw [hev x, hP₁ x, hP₂ x, Formula.eval_or]
    cases F₁.eval Boolean.interpretation x <;> rfl

private theorem isNNF_rename {n₁ n₂ : ℕ} (f : Fin n₁ → Fin n₂)
    (H : Formula Boolean.signature n₁) (hH : H.IsNNF) : (H.rename f).IsNNF := by
  induction hH with
  | input i => exact .input (f i)
  | not_input i =>
    have heq : ((Formula.input i).not).rename f = (Formula.input (f i)).not := by
      simp only [Formula.rename, Formula.not, Formula.gate_bind]
      congr 1
      funext j
      fin_cases j
      rfl
    rw [heq]
    exact .not_input (f i)
  | const b =>
    have heq : (Formula.const b : Formula Boolean.signature n₁).rename f = Formula.const b := by
      simp only [Formula.rename, Formula.const, Formula.gate_bind]
      congr 1
      funext j
      exact j.elim0
    rw [heq]
    exact .const b
  | @and G₁ G₂ _ _ ih₁ ih₂ =>
    have heq : (G₁.and G₂).rename f = (G₁.rename f).and (G₂.rename f) := by
      simp only [Formula.rename, Formula.and, Formula.gate_bind]
      congr 1
      funext j
      fin_cases j <;> rfl
    rw [heq]
    exact .and ih₁ ih₂
  | @or G₁ G₂ _ _ ih₁ ih₂ =>
    have heq : (G₁.or G₂).rename f = (G₁.rename f).or (G₂.rename f) := by
      simp only [Formula.rename, Formula.or, Formula.gate_bind]
      congr 1
      funext j
      fin_cases j <;> rfl
    rw [heq]
    exact .or ih₁ ih₂

end FormulaToBranchingProgram

/-- Conditional step transferring superpolynomial `bipartiteProjDim K (G m)` over any division ring
`K` to non-membership of `languageOfBipartiteFamily G` in nonuniform `NC 1`, `TC0`, and `ACC0`
[PudlakRodl1992]. -/
theorem notMem_NC_one_of_bipartiteProjDim (K : Type*) [DivisionRing K]
    (G : ∀ m : ℕ, Matrix (BitString m) (BitString m) Bool)
    (hlb : ∀ k : ℕ, ∃ᶠ m : ℕ in Filter.atTop, m ^ k < Cslib.bipartiteProjDim K (G m)) :
    languageOfBipartiteFamily G ∉ NC 1 ∧
    languageOfBipartiteFamily G ∉ TC0 ∧
    languageOfBipartiteFamily G ∉ ACC0 := by
  have hnot_NC1 : languageOfBipartiteFamily G ∉ NC 1 := by
    rintro ⟨c, s, -, hC⟩
    let k_exp : ℕ := 3 * c + 3
    obtain ⟨m, hgt, hm4⟩ := ((hlb k_exp).and_eventually (Filter.eventually_ge_atTop 4)).exists
    obtain ⟨C, hComp, hCd, -⟩ := hC (2 * m)
    dsimp only at hCd
    rw [pow_one] at hCd
    let F₀ : Formula Boolean.signature (m + m) :=
      ((C.toFormula 0).nnf false).rename (Fin.cast (Nat.two_mul m))
    have hF₀_nnf : F₀.IsNNF := isNNF_rename _ _ ((C.toFormula 0).isNNF_nnf false)
    have hF₀_depth : F₀.depth ≤ c * (Nat.log 2 (2 * m) + 1) + 1 := by
      rw [Formula.depth_rename]
      calc ((C.toFormula 0).nnf false).depth
          ≤ (C.toFormula 0).depthWith binaryCost + 1 := (C.toFormula 0).depth_nnf_le false
        _ ≤ (C.toFormula 0).depth + 1 :=
          Nat.add_le_add_right ((C.toFormula 0).depthWith_le_depth binaryCost_le_one) 1
        _ ≤ C.depth + 1 := Nat.add_le_add_right (C.depth_toFormula_le 0) 1
        _ ≤ c * (Nat.log 2 (2 * m) + 1) + 1 := Nat.add_le_add_right hCd 1
    obtain ⟨bp, hbp_ev, hbp_sz⟩ := exists_bp_of_isNNF ⟨0, by omega⟩ F₀ hF₀_nnf
    have hsplit_eq : splitMatrix bp.eval = G m := by
      ext u v
      simp only [splitMatrix, Matrix.of_apply, hbp_ev, F₀, Formula.eval_rename, Formula.eval_nnf,
        Bool.bne_false, Function.comp_def, Circuit.eval_toFormula]
      have hc0 := congrFun (hComp (fun k => (Fin.append u v) (Fin.cast (Nat.two_mul m) k))) 0
      rw [hc0, single_apply]
      exact slice_two_mul_languageOfBipartiteFamily G m u v
    have hpd_le : Cslib.bipartiteProjDim K (G m) ≤ bp.size + 1 :=
      hsplit_eq ▸ bipartiteProjDim_le_branchingProgram_size_add_one K bp
    have h2log : 2 ^ (Nat.log 2 (2 * m) + 1) ≤ m ^ 3 := by
      have h1 : 2 ^ Nat.log 2 (2 * m) ≤ 2 * m := Nat.pow_log_le_self 2 (by omega)
      have hm2 : 4 ≤ m * m := Nat.mul_le_mul (by omega : 2 ≤ m) (by omega : 2 ≤ m)
      calc 2 ^ (Nat.log 2 (2 * m) + 1) = 2 * 2 ^ Nat.log 2 (2 * m) := pow_succ' 2 _
        _ ≤ 4 * m := by omega
        _ ≤ (m * m) * m := Nat.mul_le_mul_right m hm2
        _ = m ^ 3 := by ring
    have hpow_le : 3 * 2 ^ F₀.depth + 1 ≤ m ^ (3 * c + 3) := by
      calc 3 * 2 ^ F₀.depth + 1
          ≤ 3 * 2 ^ (c * (Nat.log 2 (2 * m) + 1) + 1) + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul_left 3
              (Nat.pow_le_pow_right (by decide) hF₀_depth)) 1
        _ = 6 * (2 ^ (Nat.log 2 (2 * m) + 1)) ^ c + 1 := by
            rw [pow_succ, pow_mul']
            ring
        _ ≤ 6 * (m ^ 3) ^ c + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left h2log c)) 1
        _ = 6 * m ^ (3 * c) + 1 := by rw [← pow_mul]
        _ ≤ m ^ 3 * m ^ (3 * c) := by
            have hm3 : 64 ≤ m ^ 3 :=
              (by decide : 64 ≤ 4 ^ 3).trans (Nat.pow_le_pow_left hm4 3)
            have hmc_pos : 1 ≤ m ^ (3 * c) := Nat.one_le_pow _ _ (by omega)
            have h6 : 6 * m ^ (3 * c) + 1 ≤ 7 * m ^ (3 * c) := by omega
            exact h6.trans (Nat.mul_le_mul_right _ (by omega))
        _ = m ^ (3 * c + 3) := by rw [← pow_add, add_comm]
    have hfinal : Cslib.bipartiteProjDim K (G m) ≤ m ^ k_exp :=
      hpd_le.trans ((Nat.add_le_add_right hbp_sz 1).trans hpow_le)
    omega
  exact ⟨hnot_NC1, fun h => hnot_NC1 (TC0_subset_NC_one h),
    fun h => hnot_NC1 (ACC0_subset_NC_one h)⟩

end Cslib.Circuits.Boolean
