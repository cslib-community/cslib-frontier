/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination
public import CslibFrontier.Computability.WordRAM.Multiword
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# LP-Free Order-Based Simple Stochastic Games: Theory and Exact M-Matrix Bareiss Elimination

This module develops the mathematical theory underlying the LP-free permutation-order method for
Simple Stochastic Games (SSGs): sharpening the integer bit-complexity of fraction-free
Bareiss–Jordan elimination on absorbing half-average Markov systems to the exact uniform `2 ^ r`
bound, establishing positional determinacy for arbitrary (possibly non-stopping) SSGs, and
repairing naive monotonicity on non-stopping SSGs via an exact combinatorial trap-exclusion
characterization.

## Overview

1. **SSG semantics and stopping uniqueness**: `SSGVertexType`, `SimpleStochasticGame`,
   `SimpleStochasticGame.IsStopping`, the Bellman operator `SimpleStochasticGame.bellmanOp`, and
   `SimpleStochasticGame.stopping_unique_value`.
2. **Sharp `2 ^ r` no-pivot M-matrix Bareiss theorem**: for every absorbing `r × r` half-average
   transition matrix `A` (`IsHalfAvgAbsorbing A`), `2I - A` is a nonsingular M-matrix whose
   Bareiss–Jordan elimination (`Cslib.LinearAlgebra.bareissElimCols`) needs zero row pivoting,
   preserves M-matrix off-diagonal signs, satisfies `1 ≤ det (2I - A) ≤ 2 ^ r`, and keeps every
   intermediate entry bounded in magnitude by `2 ^ r` (`mmatrix_bareiss_nopivot_bound`),
   bridging directly to `Cslib.WordRAM.Multiword` half-word limbs
   (`mmatrix_bareiss_multiword_digits`).
3. **Positional determinacy and exact LP-free characterizations**: every finite SSG (stopping or
   non-stopping) has a unique rational positional saddle-point value
   (`SimpleStochasticGame.exists_gameValue`, `SimpleStochasticGame.gameValue_unique`). Ordering
   the `r` random vertices by a permutation `π` induces nested MAX-attractors and a no-pivot
   M-matrix Bareiss valuation `SimpleStochasticGame.evalPerm`. Adding the combinatorial
   `SimpleStochasticGame.NoMinZeroTrap` check yields a sound and complete characterization for
   general non-stopping SSGs (`SimpleStochasticGame.lpFree_trapAugmented_sound_and_complete`),
   specializing to plain monotonicity on stopping SSGs
   (`SimpleStochasticGame.lpFree_exact_iff_stopping`).

## References

* A. Condon, *The Complexity of Stochastic Games*, Information and Computation 96(2),
  pp. 203–224, 1992.
* H. Gimbert and F. Horn, *Solving Simple Stochastic Games with Few Random Vertices*,
  Logical Methods in Computer Science 5(2:9), 2009.
* [A. Schrijver, *Theory of Linear and Integer Programming*][Schrijver1986].
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to
  Algorithms*][CLRS2009].
-/

public section

namespace Cslib.Algorithms.WordRAM.StochasticGame

open Finset Matrix
open scoped BigOperators Matrix

/-! ## Section 1: Simple Stochastic Games and Stopping Uniqueness -/

/-- Role of each vertex in a Simple Stochastic Game. -/
inductive SSGVertexType where
  /-- Absorbing sink with payoff `0`. -/
  | sink0
  /-- Absorbing sink with payoff `1`. -/
  | sink1
  /-- Player MAX vertex (maximizes successor value). -/
  | max
  /-- Player MIN vertex (minimizes successor value). -/
  | min
  /-- Fair `1/2`–`1/2` random (average) vertex. -/
  | avg
  deriving DecidableEq, Repr

/-- Numeric tag of an `SSGVertexType` used in word-list encodings. -/
@[expose] def SSGVertexType.tag : SSGVertexType → ℕ
  | .sink0 => 0
  | .sink1 => 1
  | .max => 2
  | .min => 3
  | .avg => 4

/-- Decode a numeric tag back into an `SSGVertexType` (defaulting to `.sink0`). -/
@[expose] def SSGVertexType.ofTag : ℕ → SSGVertexType
  | 0 => .sink0
  | 1 => .sink1
  | 2 => .max
  | 3 => .min
  | 4 => .avg
  | _ => .sink0

/-- Round-trip identity decoding `SSGVertexType.tag`. -/
theorem SSGVertexType.ofTag_tag (t : SSGVertexType) :
    SSGVertexType.ofTag t.tag = t := by
  cases t <;> rfl

/-- Every vertex type tag lies in `{0, 1, 2, 3, 4}`. -/
theorem SSGVertexType.tag_le_four (t : SSGVertexType) : t.tag ≤ 4 := by
  cases t <;> decide

/-- A finite Simple Stochastic Game on `Fin n` with `sink0`, `sink1`, `max`, `min`, and binary
fair `avg` vertices. -/
structure SimpleStochasticGame where
  /-- Number of vertices. -/
  n : ℕ
  /-- Vertex role assignment. -/
  vtype : Fin n → SSGVertexType
  /-- Outgoing adjacency list of each vertex. -/
  adj : Fin n → List (Fin n)
  /-- Left equiprobable successor for `avg` vertices. -/
  avgLeft : Fin n → Fin n
  /-- Right equiprobable successor for `avg` vertices. -/
  avgRight : Fin n → Fin n
  /-- Every vertex has at least one outgoing edge. -/
  adj_ne_nil : ∀ u, adj u ≠ []
  /-- Every `avg` vertex has adjacency list `[avgLeft u, avgRight u]`. -/
  avg_adj : ∀ u, vtype u = .avg → adj u = [avgLeft u, avgRight u]

namespace SimpleStochasticGame

/-- Total number of directed edges in `G`. -/
@[expose] def m (G : SimpleStochasticGame) : ℕ :=
  ∑ u : Fin G.n, (G.adj u).length

/-- Canonical ascending list of all random (`avg`) vertices of `G`. -/
@[expose] def randomVertices (G : SimpleStochasticGame) : List (Fin G.n) :=
  (List.finRange G.n).filter fun u => G.vtype u == .avg

/-- Number of random (`avg`) vertices in `G`. -/
@[expose] def r (G : SimpleStochasticGame) : ℕ :=
  G.randomVertices.length

/-- The `i`-th random vertex of `G` in canonical order. -/
@[expose] def randomVertex (G : SimpleStochasticGame) (i : Fin G.r) : Fin G.n :=
  G.randomVertices[i.val]'i.isLt

private theorem randomVertices_nodup (G : SimpleStochasticGame) : G.randomVertices.Nodup :=
  (List.nodup_finRange G.n).filter _

private theorem mem_randomVertices_iff (G : SimpleStochasticGame) (u : Fin G.n) :
    u ∈ G.randomVertices ↔ G.vtype u = .avg := by
  simp [randomVertices]

/-- Every indexed random vertex has vertex type `.avg`. -/
theorem vtype_randomVertex (G : SimpleStochasticGame) (i : Fin G.r) :
    G.vtype (G.randomVertex i) = .avg :=
  (G.mem_randomVertices_iff _).mp (List.getElem_mem i.isLt)

private theorem randomVertex_injective (G : SimpleStochasticGame) :
    Function.Injective G.randomVertex := by
  intro i j hij
  exact Fin.ext ((List.Nodup.getElem_inj_iff G.randomVertices_nodup).mp hij)

/-- The number of random vertices `G.r` is at most the total vertex count `G.n`. -/
theorem r_le_n (G : SimpleStochasticGame) : G.r ≤ G.n := by
  calc G.r = G.randomVertices.length := rfl
    _ ≤ (List.finRange G.n).length := List.length_filter_le _ _
    _ = G.n := List.length_finRange

private theorem exists_randomVertex_eq (G : SimpleStochasticGame) {u : Fin G.n}
    (hu : G.vtype u = .avg) : ∃ i : Fin G.r, G.randomVertex i = u := by
  have hmem : u ∈ G.randomVertices := (G.mem_randomVertices_iff u).mpr hu
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
  exact ⟨⟨k, hk⟩, hget⟩

/-- Every vertex's outgoing adjacency finset is nonempty. -/
theorem adj_toFinset_nonempty (G : SimpleStochasticGame) (u : Fin G.n) :
    (G.adj u).toFinset.Nonempty :=
  ⟨(G.adj u).head (G.adj_ne_nil u), List.mem_toFinset.mpr (List.head_mem (G.adj_ne_nil u))⟩

/-- A positional MAX strategy chooses a valid successor at every `max` vertex. -/
@[expose] def IsMaxStrategy (G : SimpleStochasticGame) (σ : Fin G.n → Fin G.n) : Prop :=
  ∀ u, G.vtype u = .max → σ u ∈ G.adj u

/-- A positional MIN strategy chooses a valid successor at every `min` vertex. -/
@[expose] def IsMinStrategy (G : SimpleStochasticGame) (ρ : Fin G.n → Fin G.n) : Prop :=
  ∀ u, G.vtype u = .min → ρ u ∈ G.adj u

/-- A nonempty sink-free subset `S` closed under strategy pair `(σ, ρ)` (a non-absorbing trap). -/
@[expose] def IsTrap (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n)
    (S : Finset (Fin G.n)) : Prop :=
  S.Nonempty ∧
  (∀ u ∈ S, G.vtype u ≠ .sink0 ∧ G.vtype u ≠ .sink1) ∧
  (∀ u ∈ S, match G.vtype u with
    | .sink0 | .sink1 => False
    | .max => σ u ∈ S
    | .min => ρ u ∈ S
    | .avg => G.avgLeft u ∈ S ∧ G.avgRight u ∈ S)

/-- An SSG is **stopping** if no positional strategy pair `(σ, ρ)` admits a sink-free trap
(equivalently, every vertex reaches `{sink0, sink1}` with probability `1` under every `(σ, ρ)`). -/
@[expose] def IsStopping (G : SimpleStochasticGame) : Prop :=
  ∀ σ ρ, G.IsMaxStrategy σ → G.IsMinStrategy ρ → ∀ S : Finset (Fin G.n), ¬G.IsTrap σ ρ S

/-- The Bellman optimality operator on `Fin G.n → K` over any linearly ordered field `K`. -/
@[expose] def bellmanOp {K : Type*} [Field K] [LinearOrder K]
    (G : SimpleStochasticGame) (v : Fin G.n → K) (u : Fin G.n) : K :=
  match G.vtype u with
  | .sink0 => 0
  | .sink1 => 1
  | .max => (G.adj u).toFinset.sup' (G.adj_toFinset_nonempty u) v
  | .min => (G.adj u).toFinset.inf' (G.adj_toFinset_nonempty u) v
  | .avg => (v (G.avgLeft u) + v (G.avgRight u)) / 2

private theorem exists_mem_adj_eq_sup' {K : Type*} [LinearOrder K]
    (G : SimpleStochasticGame) (v : Fin G.n → K) (u : Fin G.n) :
    ∃ w ∈ G.adj u, v w = (G.adj u).toFinset.sup' (G.adj_toFinset_nonempty u) v := by
  obtain ⟨w, hw, heq⟩ := Finset.exists_mem_eq_sup' (G.adj_toFinset_nonempty u) v
  exact ⟨w, List.mem_toFinset.mp hw, heq.symm⟩

private theorem exists_mem_adj_eq_inf' {K : Type*} [LinearOrder K]
    (G : SimpleStochasticGame) (v : Fin G.n → K) (u : Fin G.n) :
    ∃ w ∈ G.adj u, v w = (G.adj u).toFinset.inf' (G.adj_toFinset_nonempty u) v := by
  obtain ⟨w, hw, heq⟩ := Finset.exists_mem_eq_inf' (G.adj_toFinset_nonempty u) v
  exact ⟨w, List.mem_toFinset.mp hw, heq.symm⟩

private theorem bellmanOp_le_of_stopping {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {G : SimpleStochasticGame} (hstop : G.IsStopping)
    {v w : Fin G.n → K} (hv : G.bellmanOp v = v) (hw : G.bellmanOp w = w) :
    ∀ u, v u ≤ w u := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨u₀, hu₀⟩ := hnot
  have hne : (Finset.univ : Finset (Fin G.n)).Nonempty := ⟨u₀, Finset.mem_univ u₀⟩
  let M : K := Finset.univ.sup' hne fun u => v u - w u
  have hMpos : 0 < M := by
    have hle : v u₀ - w u₀ ≤ M := Finset.le_sup' (fun u => v u - w u) (Finset.mem_univ u₀)
    linarith
  have hleM : ∀ u, v u - w u ≤ M := fun u =>
    Finset.le_sup' (fun x => v x - w x) (Finset.mem_univ u)
  let S : Finset (Fin G.n) := Finset.univ.filter fun u => v u - w u = M
  have hSne : S.Nonempty := by
    obtain ⟨u₁, _, hu₁⟩ := Finset.exists_mem_eq_sup' hne fun u => v u - w u
    exact ⟨u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, hu₁.symm⟩⟩
  let σ : Fin G.n → Fin G.n := fun u =>
    Classical.choose (exists_mem_adj_eq_sup' G v u)
  let ρ : Fin G.n → Fin G.n := fun u =>
    Classical.choose (exists_mem_adj_eq_inf' G w u)
  have hσ : G.IsMaxStrategy σ := fun u _ =>
    (Classical.choose_spec (exists_mem_adj_eq_sup' G v u)).1
  have hρ : G.IsMinStrategy ρ := fun u _ =>
    (Classical.choose_spec (exists_mem_adj_eq_inf' G w u)).1
  refine hstop σ ρ hσ hρ S ⟨hSne, ?_, ?_⟩
  · intro u hu
    have hdiff : v u - w u = M := (Finset.mem_filter.mp hu).2
    have hvu := congrFun hv u
    have hwu := congrFun hw u
    constructor <;> intro ht <;> simp [bellmanOp, ht] at hvu hwu <;> linarith
  · intro u hu
    have hdiff : v u - w u = M := (Finset.mem_filter.mp hu).2
    have hvu := congrFun hv u
    have hwu := congrFun hw u
    cases ht : G.vtype u with
    | sink0 => simp [bellmanOp, ht] at hvu hwu; linarith
    | sink1 => simp [bellmanOp, ht] at hvu hwu; linarith
    | max =>
      have hσ_mem : σ u ∈ G.adj u :=
        (Classical.choose_spec (exists_mem_adj_eq_sup' G v u)).1
      have hσ_val : v (σ u) = v u := by
        have hspec := (Classical.choose_spec (exists_mem_adj_eq_sup' G v u)).2
        have hvu' : (G.adj u).toFinset.sup' (G.adj_toFinset_nonempty u) v = v u := by
          simpa [bellmanOp, ht] using hvu
        exact hspec.trans hvu'
      have hw_ge : w (σ u) ≤ w u := by
        rw [← hwu]; simp only [bellmanOp, ht]
        exact Finset.le_sup' w (List.mem_toFinset.mpr hσ_mem)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm (hleM (σ u)) (by linarith)⟩
    | min =>
      have hρ_mem : ρ u ∈ G.adj u :=
        (Classical.choose_spec (exists_mem_adj_eq_inf' G w u)).1
      have hρ_val : w (ρ u) = w u := by
        have hspec := (Classical.choose_spec (exists_mem_adj_eq_inf' G w u)).2
        have hwu' : (G.adj u).toFinset.inf' (G.adj_toFinset_nonempty u) w = w u := by
          simpa [bellmanOp, ht] using hwu
        exact hspec.trans hwu'
      have hv_le : v u ≤ v (ρ u) := by
        rw [← hvu]; simp only [bellmanOp, ht]
        exact Finset.inf'_le v (List.mem_toFinset.mpr hρ_mem)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm (hleM (ρ u)) (by linarith)⟩
    | avg =>
      simp only [bellmanOp, ht] at hvu hwu
      have hl : v (G.avgLeft u) - w (G.avgLeft u) ≤ M := hleM (G.avgLeft u)
      have hr : v (G.avgRight u) - w (G.avgRight u) ≤ M := hleM (G.avgRight u)
      have hsum : (v (G.avgLeft u) - w (G.avgLeft u)) + (v (G.avgRight u) - w (G.avgRight u)) =
          2 * M := by linarith
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩⟩

/-- **Uniqueness of the Bellman fixed point on stopping SSGs**: over any linearly ordered field
(including `ℚ` and `ℝ`), a stopping SSG has at most one Bellman fixed point. -/
theorem stopping_unique_value {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {G : SimpleStochasticGame} (hstop : G.IsStopping)
    {v w : Fin G.n → K} (hv : G.bellmanOp v = v) (hw : G.bellmanOp w = w) :
    v = w :=
  funext fun u =>
    le_antisymm (bellmanOp_le_of_stopping hstop hv hw u) (bellmanOp_le_of_stopping hstop hw hv u)

end SimpleStochasticGame

/-! ## Section 2: Sharp `2 ^ r` No-Pivot M-Matrix Bareiss Theorem -/

/-- A square integer matrix `A` of order `r` represents an absorbing half-average Markov
sub-transition system: nonnegative entries, row sums at most `2`, and no nonempty closed subset
with full row sum `2`. -/
@[expose] def IsHalfAvgAbsorbing {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧
  (∀ i, ∑ j : Fin r, A i j ≤ 2) ∧
  (∀ S : Finset (Fin r), S.Nonempty → ∃ i ∈ S, ∑ j ∈ S, A i j < 2)

/-- The integer M-matrix `2I - A` associated with an absorbing half-average system `A`. -/
@[expose] def halfAvgMMatrix {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) : Matrix (Fin r) (Fin r) ℤ :=
  (2 : ℤ) • (1 : Matrix (Fin r) (Fin r) ℤ) - A

/-- Rational cast of `halfAvgMMatrix A`. -/
@[expose] def halfAvgMMatrixQ {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) : Matrix (Fin r) (Fin r) ℚ :=
  (halfAvgMMatrix A).map (Int.cast : ℤ → ℚ)

/-- Row-major integer table `[2I - A | b]` of size `r × (r + 1)` passed to Bareiss–Jordan
elimination. -/
@[expose] def halfAvgSystemTable {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (b : Fin r → ℤ) :
    Cslib.LinearAlgebra.IntTable :=
  Cslib.RowTable.tabulate r (r + 1) fun i j =>
    if hi : i < r then
      if hj : j < r then
        halfAvgMMatrix A ⟨i, hi⟩ ⟨j, hj⟩
      else
        b ⟨i, hi⟩
    else 0

/-- Number of half-word limbs of radix `2 ^ (w / 2)` needed to hold any signed integer bounded in
magnitude by `2 ^ r` (including sign/offset headroom `r + 2` bits). -/
@[expose] def bareissLimbs (r w : ℕ) : ℕ :=
  if w / 2 = 0 then r + 2 else (r + 2 + (w / 2 - 1)) / (w / 2)

/-- `bareissLimbs r w` is always at least `1`. -/
theorem bareissLimbs_pos (r w : ℕ) : 1 ≤ bareissLimbs r w := by
  unfold bareissLimbs
  split_ifs with h
  · omega
  · exact Nat.div_pos (by omega) (by omega)

/-- When the word width satisfies `2 * (r + 2) ≤ w`, a single half-word limb suffices. -/
theorem bareissLimbs_eq_one_of_le {r w : ℕ} (hw : 2 * (r + 2) ≤ w) :
    bareissLimbs r w = 1 := by
  unfold bareissLimbs
  have hhalf : r + 2 ≤ w / 2 := by omega
  have hne : w / 2 ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

private theorem two_pow_le_radix_pow_bareissLimbs {r w : ℕ} (hw : 2 ≤ w) :
    2 ^ (r + 2) ≤ (Cslib.WordRAM.Multiword.radix w) ^ bareissLimbs r w := by
  rw [Cslib.WordRAM.Multiword.radix, ← pow_mul]
  refine Nat.pow_le_pow_right (by decide) ?_
  unfold bareissLimbs
  have hpos : 0 < w / 2 := by omega
  have hne : w / 2 ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  have hmod := Nat.div_add_mod (r + 2 + (w / 2 - 1)) (w / 2)
  have hlt := Nat.mod_lt (r + 2 + (w / 2 - 1)) hpos
  omega

namespace IsHalfAvgAbsorbing

private theorem submatrix_of_injective {r k : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : IsHalfAvgAbsorbing A) {f : Fin k → Fin r} (hf : Function.Injective f) :
    IsHalfAvgAbsorbing (A.submatrix f f) := by
  refine ⟨fun i j => hA.1 (f i) (f j), fun i => ?_, fun S hS => ?_⟩
  · calc ∑ j : Fin k, A (f i) (f j)
        = ∑ x ∈ Finset.univ.image f, A (f i) x :=
          (Finset.sum_image fun a _ b _ hab => hf hab).symm
      _ ≤ ∑ x : Fin r, A (f i) x :=
          Finset.sum_le_univ_sum_of_nonneg fun x => hA.1 (f i) x
      _ ≤ 2 := hA.2.1 (f i)
  · obtain ⟨y, hy, hlt⟩ := hA.2.2 (S.image f) (hS.image f)
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    refine ⟨i, hi, ?_⟩
    simpa only [Matrix.submatrix_apply,
      Finset.sum_image (f := fun x => A (f i) x) (fun a _ b _ hab => hf hab)] using hlt

private theorem nonneg_of_mulVec_nonneg {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : IsHalfAvgAbsorbing A) {x : Fin r → ℚ}
    (hx : ∀ i, 0 ≤ (halfAvgMMatrixQ A *ᵥ x) i) : ∀ i, 0 ≤ x i := by
  by_contra hnot
  push Not at hnot
  obtain ⟨i₀, hi₀⟩ := hnot
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  let m : ℚ := Finset.univ.inf' hne x
  have hm_neg : m < 0 := lt_of_le_of_lt (Finset.inf'_le x (Finset.mem_univ i₀)) hi₀
  have hge_m : ∀ j, m ≤ x j := fun j => Finset.inf'_le x (Finset.mem_univ j)
  let S : Finset (Fin r) := Finset.univ.filter fun i => x i = m
  have hSne : S.Nonempty := by
    obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_inf' hne x
    exact ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hi₁.symm⟩⟩
  obtain ⟨i, hiS, hsumS⟩ := hA.2.2 S hSne
  have hxi : x i = m := (Finset.mem_filter.mp hiS).2
  have hrow : (halfAvgMMatrixQ A *ᵥ x) i = 2 * x i - ∑ j : Fin r, (A i j : ℚ) * x j := by
    simp only [halfAvgMMatrixQ, halfAvgMMatrix, mulVec, dotProduct, Matrix.map_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Int.cast_sub,
      Int.cast_mul, Int.cast_ofNat]
    simp only [sub_mul, Finset.sum_sub_distrib]
    congr 1
    simp [mul_ite]
  have hge_row : 0 ≤ 2 * m - ∑ j : Fin r, (A i j : ℚ) * x j := by
    rw [← hxi, ← hrow]; exact hx i
  have hA_nonneg : ∀ j, (0 : ℚ) ≤ (A i j : ℚ) := fun j => by exact_mod_cast hA.1 i j
  have hA_sum : ∑ j : Fin r, (A i j : ℚ) ≤ 2 := by exact_mod_cast hA.2.1 i
  have hA_sumS : ∑ j ∈ S, (A i j : ℚ) < 2 := by exact_mod_cast hsumS
  have hsplit : ∑ j : Fin r, (A i j : ℚ) * x j =
      ∑ j ∈ S, (A i j : ℚ) * m + ∑ j ∈ Sᶜ, (A i j : ℚ) * x j := by
    rw [← Finset.sum_add_sum_compl S (f := fun j => (A i j : ℚ) * x j)]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.mp hj).2]
  have hlt_2m : 2 * m < ∑ j : Fin r, (A i j : ℚ) * x j := by
    rw [hsplit]
    by_cases hcompl : ∃ j ∈ Sᶜ, 0 < (A i j : ℚ)
    · obtain ⟨j₀, hj₀, hpos⟩ := hcompl
      have hxj₀ : m < x j₀ := by
        have hne_m : x j₀ ≠ m := by
          intro heq
          exact (Finset.mem_compl.mp hj₀) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
        exact lt_of_le_of_ne (hge_m j₀) hne_m.symm
      have hstrict : ∑ j ∈ Sᶜ, (A i j : ℚ) * m < ∑ j ∈ Sᶜ, (A i j : ℚ) * x j := by
        refine Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hge_m j) (hA_nonneg j)) ?_
        exact ⟨j₀, hj₀, mul_lt_mul_of_pos_left hxj₀ hpos⟩
      have htot : ∑ j ∈ S, (A i j : ℚ) * m + ∑ j ∈ Sᶜ, (A i j : ℚ) * m =
          (∑ j : Fin r, (A i j : ℚ)) * m := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, Finset.sum_add_sum_compl]
      have h2m : 2 * m ≤ (∑ j : Fin r, (A i j : ℚ)) * m :=
        mul_le_mul_of_nonpos_right hA_sum hm_neg.le
      linarith
    · push Not at hcompl
      have hzero : ∑ j ∈ Sᶜ, (A i j : ℚ) * x j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have h0 : (A i j : ℚ) = 0 := le_antisymm (hcompl j hj) (hA_nonneg j)
        simp [h0]
      rw [hzero, add_zero, ← Finset.sum_mul]
      exact mul_lt_mul_of_neg_right hA_sumS hm_neg
  linarith

private theorem det_ne_zero_rat {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : IsHalfAvgAbsorbing A) : (halfAvgMMatrixQ A).det ≠ 0 := by
  intro hdet
  obtain ⟨x, hx0, hMx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hpos : ∀ i, 0 ≤ x i := hA.nonneg_of_mulVec_nonneg fun i => by simp [hMx]
  have hneg : ∀ i, 0 ≤ (-x) i := hA.nonneg_of_mulVec_nonneg fun i => by
    simp [Matrix.mulVec_neg, hMx]
  apply hx0
  funext i
  change x i = 0
  have h1 := hpos i
  have h2 : 0 ≤ -x i := hneg i
  linarith

private theorem inv_apply_nonneg {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : IsHalfAvgAbsorbing A) (i j : Fin r) :
    0 ≤ (halfAvgMMatrixQ A)⁻¹ i j := by
  have hdet := hA.det_ne_zero_rat
  have hcol : ∀ k, (halfAvgMMatrixQ A *ᵥ fun t => (halfAvgMMatrixQ A)⁻¹ t j) k =
      if k = j then 1 else 0 := by
    intro k
    have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv (halfAvgMMatrixQ A)
      (isUnit_iff_ne_zero.mpr hdet)) k) j
    simpa [Matrix.mul_apply, mulVec, dotProduct, Matrix.one_apply] using hmul
  exact hA.nonneg_of_mulVec_nonneg (fun k => by rw [hcol k]; split_ifs <;> norm_num) i

private theorem inv_mulVec_mem_Icc {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : IsHalfAvgAbsorbing A) {y : Fin r → ℚ}
    (hy0 : ∀ i, 0 ≤ y i) (hy1 : ∀ i, y i ≤ 2 - ∑ j : Fin r, (A i j : ℚ)) :
    ∀ i, 0 ≤ ((halfAvgMMatrixQ A)⁻¹ *ᵥ y) i ∧ ((halfAvgMMatrixQ A)⁻¹ *ᵥ y) i ≤ 1 := by
  have hdet := hA.det_ne_zero_rat
  have hMy : halfAvgMMatrixQ A *ᵥ ((halfAvgMMatrixQ A)⁻¹ *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  have hM1 : ∀ i, (halfAvgMMatrixQ A *ᵥ (fun _ => (1 : ℚ))) i = 2 - ∑ j : Fin r, (A i j : ℚ) := by
    intro i
    simp only [halfAvgMMatrixQ, halfAvgMMatrix, mulVec, dotProduct, Matrix.map_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Int.cast_sub,
      Int.cast_mul, Int.cast_ofNat, mul_one, Finset.sum_sub_distrib]
    congr 1
    simp [mul_ite]
  have hlow : ∀ i, 0 ≤ ((halfAvgMMatrixQ A)⁻¹ *ᵥ y) i :=
    hA.nonneg_of_mulVec_nonneg fun i => by rw [hMy]; exact hy0 i
  have hhi : ∀ i, 0 ≤ (((fun _ : Fin r => (1 : ℚ)) - (halfAvgMMatrixQ A)⁻¹ *ᵥ y) i) :=
    hA.nonneg_of_mulVec_nonneg fun i => by
      rw [Matrix.mulVec_sub, Pi.sub_apply, hMy, hM1 i]
      linarith [hy1 i]
  intro i
  have hi' := hhi i
  simp only [Pi.sub_apply] at hi'
  exact ⟨hlow i, by linarith⟩

private def finSumUnitEquiv (k : ℕ) : Fin k ⊕ Unit ≃ Fin (k + 1) where
  toFun := Sum.elim Fin.castSucc fun _ => Fin.last k
  invFun := Fin.lastCases (Sum.inr ()) Sum.inl
  left_inv := by
    rintro (i | ⟨⟩)
    · simp
    · simp
  right_inv := fun i => Fin.lastCases (by simp) (fun j => by simp) i

private theorem cast_det_halfAvgMMatrix {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) :
    ((halfAvgMMatrix A).det : ℚ) = (halfAvgMMatrixQ A).det := by
  exact RingHom.map_det (Int.castRingHom ℚ) (halfAvgMMatrix A)

private theorem halfAvgMMatrix_apply {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (i j : Fin r) :
    halfAvgMMatrix A i j = (if i = j then (2 : ℤ) else 0) - A i j := by
  simp only [halfAvgMMatrix, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]

private theorem halfAvgMMatrixQ_apply {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (i j : Fin r) :
    halfAvgMMatrixQ A i j = (if i = j then (2 : ℚ) else 0) - (A i j : ℚ) := by
  rw [halfAvgMMatrixQ, Matrix.map_apply, halfAvgMMatrix_apply]
  split_ifs <;> push_cast <;> rfl

private theorem det_border_halfAvg {k : ℕ} {A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ}
    (hA : IsHalfAvgAbsorbing A) :
    (halfAvgMMatrixQ A).det =
      (halfAvgMMatrixQ (A.submatrix Fin.castSucc Fin.castSucc)).det *
        ((2 - (A (Fin.last k) (Fin.last k) : ℚ)) -
          (fun j : Fin k => (A (Fin.last k) j.castSucc : ℚ)) ⬝ᵥ
            ((halfAvgMMatrixQ (A.submatrix Fin.castSucc Fin.castSucc))⁻¹ *ᵥ
              fun i : Fin k => (A i.castSucc (Fin.last k) : ℚ))) := by
  let A₀ := A.submatrix Fin.castSucc Fin.castSucc
  have hA₀ : IsHalfAvgAbsorbing A₀ := hA.submatrix_of_injective (Fin.castSucc_injective k)
  let e := finSumUnitEquiv k
  have hre : (halfAvgMMatrixQ A).submatrix e e =
      Matrix.border (halfAvgMMatrixQ A₀)
        (fun i : Fin k => -(A i.castSucc (Fin.last k) : ℚ))
        (fun j : Fin k => -(A (Fin.last k) j.castSucc : ℚ))
        (2 - (A (Fin.last k) (Fin.last k) : ℚ)) := by
    ext i j
    rcases i with i | ⟨⟩ <;> rcases j with j | ⟨⟩
    · simp [e, finSumUnitEquiv, Matrix.border, halfAvgMMatrixQ_apply, A₀]
    · have hne : (Fin.castSucc i : Fin (k + 1)) ≠ Fin.last k := Fin.castSucc_ne_last i
      simp [e, finSumUnitEquiv, Matrix.border, halfAvgMMatrixQ_apply, hne]
    · have hne : Fin.last k ≠ (Fin.castSucc j : Fin (k + 1)) := (Fin.castSucc_ne_last j).symm
      simp [e, finSumUnitEquiv, Matrix.border, halfAvgMMatrixQ_apply, hne]
    · simp [e, finSumUnitEquiv, Matrix.border, halfAvgMMatrixQ_apply]
  have hdet_eq : (halfAvgMMatrixQ A).det = ((halfAvgMMatrixQ A).submatrix e e).det :=
    (Matrix.det_submatrix_equiv_self e (halfAvgMMatrixQ A)).symm
  rw [hdet_eq, hre, Matrix.det_border hA₀.det_ne_zero_rat]
  congr 1
  have hneg : (fun j : Fin k => -(A (Fin.last k) j.castSucc : ℚ)) ⬝ᵥ
      ((halfAvgMMatrixQ A₀)⁻¹ *ᵥ fun i : Fin k => -(A i.castSucc (Fin.last k) : ℚ)) =
      (fun j : Fin k => (A (Fin.last k) j.castSucc : ℚ)) ⬝ᵥ
      ((halfAvgMMatrixQ A₀)⁻¹ *ᵥ fun i : Fin k => (A i.castSucc (Fin.last k) : ℚ)) := by
    change (-(fun j : Fin k => (A (Fin.last k) j.castSucc : ℚ))) ⬝ᵥ
      ((halfAvgMMatrixQ A₀)⁻¹ *ᵥ -(fun i : Fin k => (A i.castSucc (Fin.last k) : ℚ))) = _
    rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
  rw [hneg]

private theorem det_pos_and_le {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : IsHalfAvgAbsorbing A) :
    1 ≤ (halfAvgMMatrix A).det ∧ (halfAvgMMatrix A).det ≤ (2 : ℤ) ^ r := by
  induction r with
  | zero =>
    simp [halfAvgMMatrix]
  | succ k ih =>
    let A₀ := A.submatrix Fin.castSucc Fin.castSucc
    have hA₀ : IsHalfAvgAbsorbing A₀ := hA.submatrix_of_injective (Fin.castSucc_injective k)
    obtain ⟨hpos₀, hle₀⟩ := ih hA₀
    have hdetQ := det_border_halfAvg hA
    let u : Fin k → ℚ := fun i => (A i.castSucc (Fin.last k) : ℚ)
    let c : Fin k → ℚ := fun j => (A (Fin.last k) j.castSucc : ℚ)
    have hu0 : ∀ i, 0 ≤ u i := fun i => by dsimp [u]; exact_mod_cast hA.1 i.castSucc (Fin.last k)
    have hu1 : ∀ i, u i ≤ 2 - ∑ j : Fin k, (A₀ i j : ℚ) := fun i => by
      have htot : ∑ j : Fin (k + 1), A i.castSucc j ≤ 2 := hA.2.1 i.castSucc
      rw [Fin.sum_univ_castSucc] at htot
      have htotQ : (∑ j : Fin k, (A i.castSucc j.castSucc : ℚ)) +
          (A i.castSucc (Fin.last k) : ℚ) ≤ 2 := by exact_mod_cast htot
      simpa [u, A₀] using (sub_le_sub_right htotQ (∑ j : Fin k, (A i.castSucc j.castSucc : ℚ)))
    have hsol := hA₀.inv_mulVec_mem_Icc hu0 hu1
    set s : ℚ := (2 - (A (Fin.last k) (Fin.last k) : ℚ)) - c ⬝ᵥ ((halfAvgMMatrixQ A₀)⁻¹ *ᵥ u)
    have hc_nonneg : ∀ j, 0 ≤ c j := fun j => by
      dsimp [c]; exact_mod_cast hA.1 (Fin.last k) j.castSucc
    have hdot_nonneg : 0 ≤ c ⬝ᵥ ((halfAvgMMatrixQ A₀)⁻¹ *ᵥ u) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hc_nonneg j) (hsol j).1
    have hdot_le : c ⬝ᵥ ((halfAvgMMatrixQ A₀)⁻¹ *ᵥ u) ≤ ∑ j : Fin k, c j := by
      refine Finset.sum_le_sum fun j _ => ?_
      calc c j * ((halfAvgMMatrixQ A₀)⁻¹ *ᵥ u) j ≤ c j * 1 :=
            mul_le_mul_of_nonneg_left (hsol j).2 (hc_nonneg j)
        _ = c j := mul_one _
    have hlast_sum : ∑ j : Fin k, c j + (A (Fin.last k) (Fin.last k) : ℚ) ≤ 2 := by
      have htot := hA.2.1 (Fin.last k)
      rw [Fin.sum_univ_castSucc] at htot
      have htotQ : (∑ j : Fin k, (A (Fin.last k) j.castSucc : ℚ)) +
          (A (Fin.last k) (Fin.last k) : ℚ) ≤ 2 := by exact_mod_cast htot
      simpa [c] using htotQ
    have hs_nonneg : 0 ≤ s := by dsimp [s]; linarith
    have hs_le : s ≤ 2 := by
      have hdiag0 : (0 : ℚ) ≤ (A (Fin.last k) (Fin.last k) : ℚ) := by
        exact_mod_cast hA.1 (Fin.last k) (Fin.last k)
      dsimp [s]; linarith
    have hs_ne : s ≠ 0 := by
      intro hs0
      have hdet0 : (halfAvgMMatrixQ A).det = 0 := by rw [hdetQ, hs0, mul_zero]
      exact hA.det_ne_zero_rat hdet0
    have hs_pos : 0 < s := lt_of_le_of_ne hs_nonneg hs_ne.symm
    have hcast := cast_det_halfAvgMMatrix A
    have hcast₀ := cast_det_halfAvgMMatrix A₀
    have hdetQ_pos : (0 : ℚ) < ((halfAvgMMatrix A).det : ℚ) := by
      rw [hcast, hdetQ, ← hcast₀]
      have h0 : (0 : ℚ) < ((halfAvgMMatrix A₀).det : ℚ) := by exact_mod_cast hpos₀
      exact mul_pos h0 hs_pos
    have hdetQ_le : ((halfAvgMMatrix A).det : ℚ) ≤ ((2 : ℤ) ^ (k + 1) : ℚ) := by
      rw [hcast, hdetQ, ← hcast₀]
      have hle₀Q : ((halfAvgMMatrix A₀).det : ℚ) ≤ ((2 : ℤ) ^ k : ℚ) := by exact_mod_cast hle₀
      calc ((halfAvgMMatrix A₀).det : ℚ) * s
          ≤ ((2 : ℤ) ^ k : ℚ) * 2 := mul_le_mul hle₀Q hs_le hs_nonneg (by positivity)
        _ = ((2 : ℤ) ^ (k + 1) : ℚ) := by push_cast; ring
    have hdetZ_pos : (0 : ℤ) < (halfAvgMMatrix A).det := by exact_mod_cast hdetQ_pos
    have hdetZ_le : (halfAvgMMatrix A).det ≤ (2 : ℤ) ^ (k + 1) := by exact_mod_cast hdetQ_le
    exact ⟨by omega, hdetZ_le⟩

end IsHalfAvgAbsorbing

/-! ### Exact stage-by-stage no-pivot Bareiss–Jordan bounds for `[2I - A | b]` -/

private theorem snoc_prefixFin {r k : ℕ} (hk : k < r) :
    Fin.snoc (Fin.castLE (Nat.le_of_lt hk)) (⟨k, hk⟩ : Fin r) =
      Fin.castLE (Nat.succ_le_of_lt hk) := by
  ext a
  refine Fin.lastCases ?_ (fun b => ?_) a
  · simp
  · simp

/-- Augmented `r × (r + 1)` integer matrix `[2I - A | b]` for an absorbing half-average system. -/
@[expose] def halfAvgSystemMatrix {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (b : Fin r → ℤ) :
    Matrix (Fin r) (Fin (r + 1)) ℤ :=
  Matrix.of fun i j =>
    if hj : j.val < r then halfAvgMMatrix A i ⟨j.val, hj⟩ else b i

/-- Entrywise agreement between `halfAvgSystemTable A b` and `halfAvgSystemMatrix A b`. -/
theorem halfAvgSystemTable_entry {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (b : Fin r → ℤ)
    (i : Fin r) (j : Fin (r + 1)) :
    (halfAvgSystemTable A b).entry i.val j.val = halfAvgSystemMatrix A b i j := by
  simp only [halfAvgSystemTable, halfAvgSystemMatrix, Matrix.of_apply,
    Cslib.RowTable.entry_tabulate_of_lt _ i.isLt j.isLt, i.isLt, ↓reduceDIte]

private theorem det_snoc_border_eq {k : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin k) (Fin k) K) (col row : Fin k → K) (d : K) :
    (Matrix.of fun (i j : Fin (k + 1)) =>
      Fin.lastCases (Fin.lastCases d row j)
        (fun a => Fin.lastCases (col a) (fun b => M a b) j) i).det =
      (Matrix.border M col row d).det := by
  let e := IsHalfAvgAbsorbing.finSumUnitEquiv k
  rw [← Matrix.det_submatrix_equiv_self e]
  congr 1
  ext i j
  rcases i with i | ⟨⟩ <;> rcases j with j | ⟨⟩ <;>
    simp [e, IsHalfAvgAbsorbing.finSumUnitEquiv, Matrix.border]

private theorem cramer_updateCol_rat {k : ℕ} (M : Matrix (Fin k) (Fin k) ℚ)
    (hM : M.det ≠ 0) (v : Fin k → ℚ) (a : Fin k) :
    (M.updateCol a v).det = M.det * (M⁻¹ *ᵥ v) a := by
  rw [← Matrix.cramer_apply, ← Matrix.det_smul_inv_mulVec_eq_cramer M v
    (isUnit_iff_ne_zero.mpr hM)]
  rfl

/-- Off-diagonal entry of `halfAvgMMatrix A = 2I - A` is `-A i j`. -/
theorem halfAvgMMatrix_apply_ne {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    {i j : Fin r} (hij : i ≠ j) :
    halfAvgMMatrix A i j = -A i j := by
  rw [IsHalfAvgAbsorbing.halfAvgMMatrix_apply, ite_eq_right hij, zero_sub]

/-- Stage-`k` Bareiss–Jordan sign, pivot-positivity, and `2 ^ r` magnitude bounds for the initial
`k`-prefix elimination of `[2I - A | b]`. -/
theorem bareissMatrix_prefix_bounds {r k : ℕ} (hk : k ≤ r)
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : IsHalfAvgAbsorbing A)
    {b : Fin r → ℤ} (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, ∑ j : Fin r, A i j + b i ≤ 2) :
    let M := halfAvgSystemMatrix A b
    let S : Fin k → Fin r := Fin.castLE hk
    let C : Fin k → Fin (r + 1) := Fin.castLE (Nat.le_trans hk (Nat.le_succ r))
    let B := Matrix.bareissMatrix M S C
    (1 ≤ Matrix.pivotDet M S C ∧ Matrix.pivotDet M S C ≤ (2 : ℤ) ^ k) ∧
    (∀ i : Fin r, k ≤ i.val → 1 ≤ B i ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ∧
    (∀ i j : Fin r, i ≠ j → B i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ≤ 0) ∧
    (∀ i : Fin r, 0 ≤ B i (Fin.last r)) ∧
    (∀ i : Fin r, ∀ j : Fin (r + 1), |B i j| ≤ (2 : ℤ) ^ r) := by
  intro M S C B
  let A₀ : Matrix (Fin k) (Fin k) ℤ := A.submatrix S S
  have hA₀ : IsHalfAvgAbsorbing A₀ := hA.submatrix_of_injective (Fin.castLE_injective hk)
  have hsub_eq : M.submatrix S C = halfAvgMMatrix A₀ := by
    ext a b'
    have hlt : b'.val < r := Nat.lt_of_lt_of_le b'.isLt hk
    simp only [Matrix.submatrix_apply, M, halfAvgSystemMatrix, Matrix.of_apply, S, C,
      Fin.val_castLE, hlt, ↓reduceDIte, A₀, halfAvgMMatrix, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Fin.ext_iff]
    rfl
  have hpdet_eq : Matrix.pivotDet M S C = (halfAvgMMatrix A₀).det := by
    change (M.submatrix S C).det = _
    rw [hsub_eq]
  have ⟨hd_pos, hd_le⟩ := hA₀.det_pos_and_le
  have hd_le_r : (halfAvgMMatrix A₀).det ≤ (2 : ℤ) ^ r :=
    hd_le.trans (pow_le_pow_right₀ (by norm_num) hk)
  have hM₀_det : (halfAvgMMatrixQ A₀).det ≠ 0 := hA₀.det_ne_zero_rat
  have hcast_d : ((halfAvgMMatrix A₀).det : ℚ) = (halfAvgMMatrixQ A₀).det :=
    IsHalfAvgAbsorbing.cast_det_halfAvgMMatrix A₀
  have hdQ_pos : (0 : ℚ) < (halfAvgMMatrixQ A₀).det := by
    rw [← hcast_d]; exact_mod_cast (by omega : (0 : ℤ) < (halfAvgMMatrix A₀).det)
  have hS_inj : Function.Injective S := Fin.castLE_injective hk
  have hcol_mat : ∀ j : Fin r, k ≤ j.val →
      ∀ a : Fin k, 0 ≤ ((halfAvgMMatrixQ A₀)⁻¹ *ᵥ fun t : Fin k => (A (S t) j : ℚ)) a ∧
        ((halfAvgMMatrixQ A₀)⁻¹ *ᵥ fun t : Fin k => (A (S t) j : ℚ)) a ≤ 1 := by
    intro j hj
    refine hA₀.inv_mulVec_mem_Icc (fun t => by exact_mod_cast hA.1 (S t) j) fun t => ?_
    have hnotmem : j ∉ Finset.univ.image S := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro a ha
      have : a.val = j.val := by simpa [S] using congrArg Fin.val ha
      omega
    have hsum_le : ∑ s : Fin k, A (S t) (S s) + A (S t) j ≤ 2 := by
      have h1 : ∑ s : Fin k, A (S t) (S s) = ∑ x ∈ Finset.univ.image S, A (S t) x :=
        (Finset.sum_image fun a _ b' _ hab => hS_inj hab).symm
      rw [h1, add_comm, ← Finset.sum_insert hnotmem]
      exact (Finset.sum_le_univ_sum_of_nonneg fun x => hA.1 (S t) x).trans (hA.2.1 (S t))
    have hsumQ : ∑ s : Fin k, (A₀ t s : ℚ) + (A (S t) j : ℚ) ≤ 2 := by
      simpa [A₀] using (show (∑ s : Fin k, (A (S t) (S s) : ℚ)) + (A (S t) j : ℚ) ≤ 2 by
        exact_mod_cast hsum_le)
    linarith
  have hcol_rhs : ∀ a : Fin k,
      0 ≤ ((halfAvgMMatrixQ A₀)⁻¹ *ᵥ fun t : Fin k => (b (S t) : ℚ)) a ∧
        ((halfAvgMMatrixQ A₀)⁻¹ *ᵥ fun t : Fin k => (b (S t) : ℚ)) a ≤ 1 := by
    refine hA₀.inv_mulVec_mem_Icc (fun t => by exact_mod_cast hb0 (S t)) fun t => ?_
    have hsum_le : ∑ s : Fin k, A (S t) (S s) + b (S t) ≤ 2 := by
      have h1 : ∑ s : Fin k, A (S t) (S s) ≤ ∑ x : Fin r, A (S t) x := by
        rw [← Finset.sum_image (f := fun x => A (S t) x) (fun a _ b' _ hab => hS_inj hab)]
        exact Finset.sum_le_univ_sum_of_nonneg fun x => hA.1 (S t) x
      linarith [hb1 (S t)]
    have hsumQ : ∑ s : Fin k, (A₀ t s : ℚ) + (b (S t) : ℚ) ≤ 2 := by
      simpa [A₀] using (show (∑ s : Fin k, (A (S t) (S s) : ℚ)) + (b (S t) : ℚ) ≤ 2 by
        exact_mod_cast hsum_le)
    linarith
  have hpivot_mat : ∀ (a : Fin k) (j : Fin r), k ≤ j.val →
      (B (S a) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : ℚ) =
        -((halfAvgMMatrixQ A₀).det *
          ((halfAvgMMatrixQ A₀)⁻¹ *ᵥ fun t : Fin k => (A (S t) j : ℚ)) a) := by
    intro a j hj
    have hB : B (S a) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ =
        (M.submatrix S (Function.update C a ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).det :=
      Matrix.bareissMatrix_pivot M hS_inj C a ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    rw [hB]
    change (Int.castRingHom ℚ)
      (M.submatrix S (Function.update C a ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).det = _
    rw [RingHom.map_det (Int.castRingHom ℚ)]
    have hupd : (Int.castRingHom ℚ).mapMatrix
        (M.submatrix S (Function.update C a ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) =
        (halfAvgMMatrixQ A₀).updateCol a (fun t : Fin k => -(A (S t) j : ℚ)) := by
      ext t s
      by_cases hsa : s = a
      · subst hsa
        have hne : S t ≠ j := fun h => by
          have : t.val = j.val := by simpa [S] using congrArg Fin.val h
          omega
        simp [M, halfAvgSystemMatrix, j.isLt, halfAvgMMatrix_apply_ne A hne]
      · have hlt : s.val < r := Nat.lt_of_lt_of_le s.isLt hk
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
          Function.update_of_ne hsa, Matrix.updateCol_ne hsa, M, halfAvgSystemMatrix,
          Matrix.of_apply, C, S, Fin.val_castLE, hlt, ↓reduceDIte,
          IsHalfAvgAbsorbing.halfAvgMMatrixQ_apply, IsHalfAvgAbsorbing.halfAvgMMatrix_apply, A₀,
          Fin.ext_iff, eq_intCast]
        split_ifs <;> push_cast <;> rfl
    rw [hupd, cramer_updateCol_rat _ hM₀_det]
    change (halfAvgMMatrixQ A₀).det *
      ((halfAvgMMatrixQ A₀)⁻¹ *ᵥ -(fun t : Fin k => (A (S t) j : ℚ))) a = _
    rw [Matrix.mulVec_neg, Pi.neg_apply, mul_neg]
  have hpivot_rhs : ∀ (a : Fin k),
      (B (S a) (Fin.last r) : ℚ) =
        (halfAvgMMatrixQ A₀).det *
          ((halfAvgMMatrixQ A₀)⁻¹ *ᵥ fun t : Fin k => (b (S t) : ℚ)) a := by
    intro a
    have hB : B (S a) (Fin.last r) = (M.submatrix S (Function.update C a (Fin.last r))).det :=
      Matrix.bareissMatrix_pivot M hS_inj C a (Fin.last r)
    rw [hB]
    change (Int.castRingHom ℚ) (M.submatrix S (Function.update C a (Fin.last r))).det = _
    rw [RingHom.map_det (Int.castRingHom ℚ)]
    have hupd : (Int.castRingHom ℚ).mapMatrix
        (M.submatrix S (Function.update C a (Fin.last r))) =
        (halfAvgMMatrixQ A₀).updateCol a (fun t : Fin k => (b (S t) : ℚ)) := by
      ext t s
      by_cases hsa : s = a
      · subst hsa
        simp [M, halfAvgSystemMatrix]
      · have hlt : s.val < r := Nat.lt_of_lt_of_le s.isLt hk
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
          Function.update_of_ne hsa, Matrix.updateCol_ne hsa, M, halfAvgSystemMatrix,
          Matrix.of_apply, C, S, Fin.val_castLE, hlt, ↓reduceDIte,
          IsHalfAvgAbsorbing.halfAvgMMatrixQ_apply, IsHalfAvgAbsorbing.halfAvgMMatrix_apply, A₀,
          Fin.ext_iff, eq_intCast]
        split_ifs <;> push_cast <;> rfl
    rw [hupd, cramer_updateCol_rat _ hM₀_det]
  have hnonpiv : ∀ i : Fin r, k ≤ i.val → ∀ a : Fin k, S a ≠ i := fun i hi a ha => by
    have : a.val = i.val := by simpa [S] using congrArg Fin.val ha
    omega
  have hnonpiv_mat : ∀ (i j : Fin r), k ≤ i.val → k ≤ j.val →
      (B i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : ℚ) =
        (halfAvgMMatrixQ A₀).det *
          (((halfAvgMMatrix A i j : ℤ) : ℚ) -
            (fun s : Fin k => (A i (S s) : ℚ)) ⬝ᵥ
              ((halfAvgMMatrixQ A₀)⁻¹ *ᵥ fun t : Fin k => (A (S t) j : ℚ))) := by
    intro i j hi hj
    dsimp only [B]
    rw [Matrix.bareissMatrix_nonPivot M C (hnonpiv i hi) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩]
    change (Int.castRingHom ℚ)
      (M.submatrix (Fin.snoc S i) (Fin.snoc C ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).det = _
    rw [RingHom.map_det (Int.castRingHom ℚ)]
    have hmat : (Int.castRingHom ℚ).mapMatrix
        (M.submatrix (Fin.snoc S i) (Fin.snoc C ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) =
        Matrix.of fun (p q : Fin (k + 1)) =>
          Fin.lastCases
            (Fin.lastCases ((halfAvgMMatrix A i j : ℤ) : ℚ)
              (fun s : Fin k => -(A i (S s) : ℚ)) q)
            (fun t : Fin k =>
              Fin.lastCases (-(A (S t) j : ℚ))
                (fun s : Fin k => halfAvgMMatrixQ A₀ t s) q) p := by
      ext p q
      refine Fin.lastCases ?_ (fun t => ?_) p <;> refine Fin.lastCases ?_ (fun s => ?_) q
      · simp [M, halfAvgSystemMatrix, j.isLt]
      · have hne : i ≠ S s := (hnonpiv i hi s).symm
        have hlt : s.val < r := Nat.lt_of_lt_of_le s.isLt hk
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
          Fin.snoc_last, Fin.snoc_castSucc, Matrix.of_apply, Fin.lastCases_last,
          Fin.lastCases_castSucc, M, halfAvgSystemMatrix, C, Fin.val_castLE, hlt, ↓reduceDIte,
          eq_intCast]
        change ((halfAvgMMatrix A i (S s) : ℤ) : ℚ) = -(A i (S s) : ℚ)
        rw [halfAvgMMatrix_apply_ne A hne, Int.cast_neg]
      · have hne : S t ≠ j := hnonpiv j hj t
        simp [M, halfAvgSystemMatrix, j.isLt, halfAvgMMatrix_apply_ne A hne]
      · have hlt : s.val < r := Nat.lt_of_lt_of_le s.isLt hk
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
          Fin.snoc_castSucc, Matrix.of_apply, Fin.lastCases_castSucc, M, halfAvgSystemMatrix,
          C, S, Fin.val_castLE, hlt, ↓reduceDIte, IsHalfAvgAbsorbing.halfAvgMMatrixQ_apply,
          IsHalfAvgAbsorbing.halfAvgMMatrix_apply, A₀, Fin.ext_iff, eq_intCast]
        split_ifs <;> push_cast <;> rfl
    rw [hmat, det_snoc_border_eq, Matrix.det_border hM₀_det]
    congr 1
    have hneg : (fun s : Fin k => -(A i (S s) : ℚ)) ⬝ᵥ
        ((halfAvgMMatrixQ A₀)⁻¹ *ᵥ fun t : Fin k => -(A (S t) j : ℚ)) =
        (fun s : Fin k => (A i (S s) : ℚ)) ⬝ᵥ
        ((halfAvgMMatrixQ A₀)⁻¹ *ᵥ fun t : Fin k => (A (S t) j : ℚ)) := by
      change (-(fun s : Fin k => (A i (S s) : ℚ))) ⬝ᵥ
        ((halfAvgMMatrixQ A₀)⁻¹ *ᵥ -(fun t : Fin k => (A (S t) j : ℚ))) = _
      rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
    rw [hneg]
  have hnonpiv_rhs : ∀ (i : Fin r), k ≤ i.val →
      (B i (Fin.last r) : ℚ) =
        (halfAvgMMatrixQ A₀).det *
          ((b i : ℚ) +
            (fun s : Fin k => (A i (S s) : ℚ)) ⬝ᵥ
              ((halfAvgMMatrixQ A₀)⁻¹ *ᵥ fun t : Fin k => (b (S t) : ℚ))) := by
    intro i hi
    dsimp only [B]
    rw [Matrix.bareissMatrix_nonPivot M C (hnonpiv i hi) (Fin.last r)]
    change (Int.castRingHom ℚ) (M.submatrix (Fin.snoc S i) (Fin.snoc C (Fin.last r))).det = _
    rw [RingHom.map_det (Int.castRingHom ℚ)]
    have hmat : (Int.castRingHom ℚ).mapMatrix
        (M.submatrix (Fin.snoc S i) (Fin.snoc C (Fin.last r))) =
        Matrix.of fun (p q : Fin (k + 1)) =>
          Fin.lastCases
            (Fin.lastCases (b i : ℚ) (fun s : Fin k => -(A i (S s) : ℚ)) q)
            (fun t : Fin k =>
              Fin.lastCases (b (S t) : ℚ)
                (fun s : Fin k => halfAvgMMatrixQ A₀ t s) q) p := by
      ext p q
      refine Fin.lastCases ?_ (fun t => ?_) p <;> refine Fin.lastCases ?_ (fun s => ?_) q
      · simp [M, halfAvgSystemMatrix]
      · have hne : i ≠ S s := (hnonpiv i hi s).symm
        have hlt : s.val < r := Nat.lt_of_lt_of_le s.isLt hk
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
          Fin.snoc_last, Fin.snoc_castSucc, Matrix.of_apply, Fin.lastCases_last,
          Fin.lastCases_castSucc, M, halfAvgSystemMatrix, C, Fin.val_castLE, hlt, ↓reduceDIte,
          eq_intCast]
        change ((halfAvgMMatrix A i (S s) : ℤ) : ℚ) = -(A i (S s) : ℚ)
        rw [halfAvgMMatrix_apply_ne A hne, Int.cast_neg]
      · simp [M, halfAvgSystemMatrix]
      · have hlt : s.val < r := Nat.lt_of_lt_of_le s.isLt hk
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
          Fin.snoc_castSucc, Matrix.of_apply, Fin.lastCases_castSucc, M, halfAvgSystemMatrix,
          C, S, Fin.val_castLE, hlt, ↓reduceDIte, IsHalfAvgAbsorbing.halfAvgMMatrixQ_apply,
          IsHalfAvgAbsorbing.halfAvgMMatrix_apply, A₀, Fin.ext_iff, eq_intCast]
        split_ifs <;> push_cast <;> rfl
    rw [hmat, det_snoc_border_eq, Matrix.det_border hM₀_det]
    congr 1
    change (b i : ℚ) - (-(fun s : Fin k => (A i (S s) : ℚ))) ⬝ᵥ _ = _
    rw [neg_dotProduct, sub_neg_eq_add]
  have hnonpiv_diag : ∀ i : Fin r, k ≤ i.val →
      1 ≤ B i ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ∧
        B i ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≤ (2 : ℤ) ^ (k + 1) := by
    intro i hi
    have hsnoc_inj : Function.Injective (Fin.snoc S i) := by
      intro p q
      refine Fin.lastCases ?_ (fun a => ?_) p <;> refine Fin.lastCases ?_ (fun b' => ?_) q <;>
        intro hpq
      · rfl
      · rw [Fin.snoc_last, Fin.snoc_castSucc] at hpq
        exact absurd hpq.symm (hnonpiv i hi b')
      · rw [Fin.snoc_last, Fin.snoc_castSucc] at hpq
        exact absurd hpq (hnonpiv i hi a)
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hpq
        exact congrArg Fin.castSucc (hS_inj hpq)
    have hAi : IsHalfAvgAbsorbing (A.submatrix (Fin.snoc S i) (Fin.snoc S i)) :=
      hA.submatrix_of_injective hsnoc_inj
    have hEq : B i ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ =
        (halfAvgMMatrix (A.submatrix (Fin.snoc S i) (Fin.snoc S i))).det := by
      dsimp only [B]
      rw [Matrix.bareissMatrix_nonPivot M C (hnonpiv i hi) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩]
      congr 1
      ext p q
      refine Fin.lastCases ?_ (fun t => ?_) p <;> refine Fin.lastCases ?_ (fun s => ?_) q
      · simp [M, halfAvgSystemMatrix, i.isLt, IsHalfAvgAbsorbing.halfAvgMMatrix_apply]
      · have hne : i ≠ S s := (hnonpiv i hi s).symm
        have hlt : s.val < r := Nat.lt_of_lt_of_le s.isLt hk
        simp only [Matrix.submatrix_apply, Fin.snoc_last, Fin.snoc_castSucc, M,
          halfAvgSystemMatrix, Matrix.of_apply, C, Fin.val_castLE, hlt, ↓reduceDIte,
          IsHalfAvgAbsorbing.halfAvgMMatrix_apply, (Fin.castSucc_ne_last s).symm, ↓reduceIte,
          zero_sub]
        change (if i = S s then (2 : ℤ) else 0) - A i (S s) = -A i (S s)
        rw [ite_eq_right hne, zero_sub]
      · have hne : S t ≠ i := hnonpiv i hi t
        simp only [Matrix.submatrix_apply, Fin.snoc_last, Fin.snoc_castSucc, M,
          halfAvgSystemMatrix, Matrix.of_apply, i.isLt, ↓reduceDIte,
          IsHalfAvgAbsorbing.halfAvgMMatrix_apply, Fin.castSucc_ne_last, ↓reduceIte, zero_sub]
        rw [ite_eq_right hne, zero_sub]
      · have hlt : s.val < r := Nat.lt_of_lt_of_le s.isLt hk
        simp only [Matrix.submatrix_apply, Fin.snoc_castSucc, M, halfAvgSystemMatrix,
          Matrix.of_apply, C, S, Fin.val_castLE, hlt, ↓reduceDIte,
          IsHalfAvgAbsorbing.halfAvgMMatrix_apply, Fin.ext_iff]
        rfl
    rw [hEq]
    exact hAi.det_pos_and_le
  refine ⟨⟨hpdet_eq ▸ hd_pos, hpdet_eq ▸ hd_le⟩,
    fun i hi => (hnonpiv_diag i hi).1, ?_, ?_, ?_⟩
  · intro i j hij
    by_cases hi : i.val < k
    · let a : Fin k := ⟨i.val, hi⟩
      have hSa : S a = i := Fin.ext rfl
      rw [← hSa]
      by_cases hj : j.val < k
      · let b' : Fin k := ⟨j.val, hj⟩
        have hCb : C b' = ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := Fin.ext rfl
        have hab : a ≠ b' := fun h => hij (Fin.ext (by simpa [a, b'] using congrArg Fin.val h))
        dsimp only [B]
        rw [← hCb, Matrix.bareissMatrix_pivot_col_ne M hS_inj C hab]
      · have hj' : k ≤ j.val := Nat.le_of_not_lt hj
        have hQ : (B (S a) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : ℚ) ≤ 0 := by
          rw [hpivot_mat a j hj']
          have := (hcol_mat j hj' a).1
          nlinarith
        exact_mod_cast hQ
    · have hi' : k ≤ i.val := Nat.le_of_not_lt hi
      by_cases hj : j.val < k
      · let b' : Fin k := ⟨j.val, hj⟩
        have hCb : C b' = ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := Fin.ext rfl
        dsimp only [B]
        rw [← hCb, Matrix.bareissMatrix_nonPivot_col M C (hnonpiv i hi') b']
      · have hj' : k ≤ j.val := Nat.le_of_not_lt hj
        have hQ : (B i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : ℚ) ≤ 0 := by
          rw [hnonpiv_mat i j hi' hj', halfAvgMMatrix_apply_ne A hij]
          have hAij : (0 : ℚ) ≤ (A i j : ℚ) := by exact_mod_cast hA.1 i j
          have hdot : 0 ≤ (fun s : Fin k => (A i (S s) : ℚ)) ⬝ᵥ
              ((halfAvgMMatrixQ A₀)⁻¹ *ᵥ fun t : Fin k => (A (S t) j : ℚ)) :=
            Finset.sum_nonneg fun s _ =>
              mul_nonneg (by dsimp only; exact_mod_cast hA.1 i (S s)) (hcol_mat j hj' s).1
          push_cast
          nlinarith
        exact_mod_cast hQ
  · intro i
    by_cases hi : i.val < k
    · let a : Fin k := ⟨i.val, hi⟩
      have hSa : S a = i := Fin.ext rfl
      rw [← hSa]
      have hQ : (0 : ℚ) ≤ (B (S a) (Fin.last r) : ℚ) := by
        rw [hpivot_rhs a]
        exact mul_nonneg hdQ_pos.le (hcol_rhs a).1
      exact_mod_cast hQ
    · have hi' : k ≤ i.val := Nat.le_of_not_lt hi
      have hQ : (0 : ℚ) ≤ (B i (Fin.last r) : ℚ) := by
        rw [hnonpiv_rhs i hi']
        have hbi : (0 : ℚ) ≤ (b i : ℚ) := by exact_mod_cast hb0 i
        have hdot : 0 ≤ (fun s : Fin k => (A i (S s) : ℚ)) ⬝ᵥ
            ((halfAvgMMatrixQ A₀)⁻¹ *ᵥ fun t : Fin k => (b (S t) : ℚ)) :=
          Finset.sum_nonneg fun s _ =>
            mul_nonneg (by dsimp only; exact_mod_cast hA.1 i (S s)) (hcol_rhs s).1
        exact mul_nonneg hdQ_pos.le (by linarith)
      exact_mod_cast hQ
  · have hd_leQ : (halfAvgMMatrixQ A₀).det ≤ ((2 : ℤ) ^ r : ℚ) := by
      rw [← hcast_d]; exact_mod_cast hd_le_r
    have hpivot_abs : ∀ {y : ℚ}, 0 ≤ y → y ≤ 1 →
        |(halfAvgMMatrixQ A₀).det * y| ≤ ((2 : ℤ) ^ r : ℚ) := fun {y} hy0 hy1 => by
      rw [abs_mul, abs_of_pos hdQ_pos, abs_of_nonneg hy0]
      calc (halfAvgMMatrixQ A₀).det * y ≤ (halfAvgMMatrixQ A₀).det * 1 :=
            mul_le_mul_of_nonneg_left hy1 hdQ_pos.le
        _ = (halfAvgMMatrixQ A₀).det := mul_one _
        _ ≤ ((2 : ℤ) ^ r : ℚ) := hd_leQ
    have hnonpiv_abs : ∀ (i : Fin r) (hi' : k ≤ i.val) (c : ℚ) (y : Fin k → ℚ),
        0 ≤ c → (∀ s, 0 ≤ y s ∧ y s ≤ 1) → c + ∑ s : Fin k, (A i (S s) : ℚ) ≤ 2 →
        |(halfAvgMMatrixQ A₀).det * (c + (fun s : Fin k => (A i (S s) : ℚ)) ⬝ᵥ y)| ≤
          ((2 : ℤ) ^ r : ℚ) := fun i hi' c y hc0 hy hsum2 => by
      have hk_lt_r : k + 1 ≤ r := by omega
      have h2d_le : 2 * (halfAvgMMatrix A₀).det ≤ (2 : ℤ) ^ r := by
        calc 2 * (halfAvgMMatrix A₀).det ≤ 2 * (2 : ℤ) ^ k := by linarith
          _ = (2 : ℤ) ^ (k + 1) := by ring
          _ ≤ (2 : ℤ) ^ r := pow_le_pow_right₀ (by norm_num) hk_lt_r
      have h2dQ : 2 * (halfAvgMMatrixQ A₀).det ≤ ((2 : ℤ) ^ r : ℚ) := by
        rw [← hcast_d]; exact_mod_cast h2d_le
      have hdot0 : 0 ≤ (fun s : Fin k => (A i (S s) : ℚ)) ⬝ᵥ y :=
        Finset.sum_nonneg fun s _ =>
          mul_nonneg (by dsimp only; exact_mod_cast hA.1 i (S s)) (hy s).1
      have hdot_le : (fun s : Fin k => (A i (S s) : ℚ)) ⬝ᵥ y ≤ ∑ s : Fin k, (A i (S s) : ℚ) :=
        Finset.sum_le_sum fun s _ => by
          have hAs : (0 : ℚ) ≤ (A i (S s) : ℚ) := by exact_mod_cast hA.1 i (S s)
          calc (A i (S s) : ℚ) * y s ≤ (A i (S s) : ℚ) * 1 :=
                mul_le_mul_of_nonneg_left (hy s).2 hAs
            _ = (A i (S s) : ℚ) := mul_one _
      rw [abs_mul, abs_of_pos hdQ_pos, abs_of_nonneg (by linarith)]
      calc (halfAvgMMatrixQ A₀).det * (c + (fun s : Fin k => (A i (S s) : ℚ)) ⬝ᵥ y)
          ≤ (halfAvgMMatrixQ A₀).det * 2 := mul_le_mul_of_nonneg_left (by linarith) hdQ_pos.le
        _ = 2 * (halfAvgMMatrixQ A₀).det := mul_comm _ _
        _ ≤ ((2 : ℤ) ^ r : ℚ) := h2dQ
    intro i j
    by_cases hjl : j.val < r
    · let jf : Fin r := ⟨j.val, hjl⟩
      have hj_eq : j = ⟨jf.val, Nat.lt_succ_of_lt jf.isLt⟩ := Fin.ext rfl
      rw [hj_eq]
      by_cases hi : i.val < k
      · let a : Fin k := ⟨i.val, hi⟩
        have hSa : S a = i := Fin.ext rfl
        rw [← hSa]
        by_cases hj : jf.val < k
        · let b' : Fin k := ⟨jf.val, hj⟩
          have hCb : C b' = ⟨jf.val, Nat.lt_succ_of_lt jf.isLt⟩ := Fin.ext rfl
          dsimp only [B]; rw [← hCb]
          by_cases hab : a = b'
          · rw [hab, Matrix.bareissMatrix_pivot_col_self M hS_inj C b', hpdet_eq,
              abs_of_nonneg (by omega)]
            exact hd_le_r
          · rw [Matrix.bareissMatrix_pivot_col_ne M hS_inj C hab, abs_zero]; positivity
        · have hj' : k ≤ jf.val := Nat.le_of_not_lt hj
          have hQ : |(B (S a) ⟨jf.val, Nat.lt_succ_of_lt jf.isLt⟩ : ℚ)| ≤ ((2 : ℤ) ^ r : ℚ) := by
            rw [hpivot_mat a jf hj', abs_neg]
            exact hpivot_abs (hcol_mat jf hj' a).1 (hcol_mat jf hj' a).2
          exact_mod_cast hQ
      · have hi' : k ≤ i.val := Nat.le_of_not_lt hi
        by_cases hj : jf.val < k
        · let b' : Fin k := ⟨jf.val, hj⟩
          have hCb : C b' = ⟨jf.val, Nat.lt_succ_of_lt jf.isLt⟩ := Fin.ext rfl
          dsimp only [B]
          rw [← hCb, Matrix.bareissMatrix_nonPivot_col M C (hnonpiv i hi') b', abs_zero]; positivity
        · have hj' : k ≤ jf.val := Nat.le_of_not_lt hj
          by_cases hij : i = jf
          · rw [← hij]
            obtain ⟨h1, h2⟩ := hnonpiv_diag i hi'
            rw [abs_of_nonneg (by omega)]
            exact h2.trans (pow_le_pow_right₀ (by norm_num) (by omega))
          · have hQ : |(B i ⟨jf.val, Nat.lt_succ_of_lt jf.isLt⟩ : ℚ)| ≤ ((2 : ℤ) ^ r : ℚ) := by
              rw [hnonpiv_mat i jf hi' hj', halfAvgMMatrix_apply_ne A hij]
              push_cast
              have hnotmem : jf ∉ Finset.univ.image S := by
                simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
                intro a ha
                have : a.val = jf.val := by simpa [S] using congrArg Fin.val ha
                omega
              have hsum2 : (A i jf : ℚ) + ∑ s : Fin k, (A i (S s) : ℚ) ≤ 2 := by
                have hZ : A i jf + ∑ s : Fin k, A i (S s) ≤ 2 := by
                  rw [← Finset.sum_image (f := fun x => A i x) (fun a _ b' _ hab => hS_inj hab),
                    ← Finset.sum_insert hnotmem]
                  exact (Finset.sum_le_univ_sum_of_nonneg fun x => hA.1 i x).trans (hA.2.1 i)
                exact_mod_cast hZ
              have hneg : (halfAvgMMatrixQ A₀).det *
                  (-(A i jf : ℚ) - (fun s : Fin k => (A i (S s) : ℚ)) ⬝ᵥ
                    ((halfAvgMMatrixQ A₀)⁻¹ *ᵥ fun t : Fin k => (A (S t) jf : ℚ))) =
                  -((halfAvgMMatrixQ A₀).det * ((A i jf : ℚ) + (fun s : Fin k => (A i (S s) : ℚ)) ⬝ᵥ
                    ((halfAvgMMatrixQ A₀)⁻¹ *ᵥ fun t : Fin k => (A (S t) jf : ℚ)))) := by ring
              rw [hneg, abs_neg]
              exact hnonpiv_abs i hi' (A i jf : ℚ) _ (by exact_mod_cast hA.1 i jf)
                (hcol_mat jf hj') hsum2
            exact_mod_cast hQ
    · have hj_eq : j = Fin.last r := Fin.ext (by simp only [Fin.val_last]; omega)
      rw [hj_eq]
      by_cases hi : i.val < k
      · let a : Fin k := ⟨i.val, hi⟩
        have hSa : S a = i := Fin.ext rfl
        rw [← hSa]
        have hQ : |(B (S a) (Fin.last r) : ℚ)| ≤ ((2 : ℤ) ^ r : ℚ) := by
          rw [hpivot_rhs a]; exact hpivot_abs (hcol_rhs a).1 (hcol_rhs a).2
        exact_mod_cast hQ
      · have hi' : k ≤ i.val := Nat.le_of_not_lt hi
        have hQ : |(B i (Fin.last r) : ℚ)| ≤ ((2 : ℤ) ^ r : ℚ) := by
          rw [hnonpiv_rhs i hi']
          have hsum2 : (b i : ℚ) + ∑ s : Fin k, (A i (S s) : ℚ) ≤ 2 := by
            have hZ : ∑ s : Fin k, A i (S s) + b i ≤ 2 := by
              have h1 : ∑ s : Fin k, A i (S s) ≤ ∑ x : Fin r, A i x := by
                rw [← Finset.sum_image (f := fun x => A i x) (fun a _ b' _ hab => hS_inj hab)]
                exact Finset.sum_le_univ_sum_of_nonneg fun x => hA.1 i x
              linarith [hb1 i]
            have hQ' : ∑ s : Fin k, (A i (S s) : ℚ) + (b i : ℚ) ≤ 2 := by exact_mod_cast hZ
            linarith
          exact hnonpiv_abs i hi' (b i : ℚ) _ (by exact_mod_cast hb0 i) hcol_rhs hsum2
        exact_mod_cast hQ

/-- When the first `k` rows are already pivoted and entry `(k, k)` is nonzero, `findPivotRow`
selects row `k` without pivoting. -/
theorem findPivotRow_range_eq_some {st : Cslib.LinearAlgebra.BareissState} {k : ℕ}
    (hk : k < st.table.numRows) (hrows : st.pivotRows = List.range k)
    (hnz : st.table.entry k k ≠ 0) :
    Cslib.LinearAlgebra.findPivotRow st k = some k := by
  unfold Cslib.LinearAlgebra.findPivotRow
  rw [hrows, List.find?_eq_some_iff_append]
  refine ⟨by simp [hnz], List.range k, (List.range (st.table.numRows - (k + 1))).map (· + (k + 1)),
    ?_, ?_⟩
  · have hlen : k + 1 + (st.table.numRows - (k + 1)) = st.table.numRows := by omega
    conv_lhs => rw [← hlen, List.range_add, List.range_succ]
    simp [List.append_assoc, Nat.add_comm]
  · intro x hx
    simp [hx]

/-- Stage-by-stage identification of `bareissElimCols (halfAvgSystemTable A b) k` with the prefix
Bareiss matrix `Matrix.bareissMatrix (halfAvgSystemMatrix A b)`. -/
theorem bareissElimCols_halfAvgSystemTable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : IsHalfAvgAbsorbing A) {b : Fin r → ℤ}
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, ∑ j : Fin r, A i j + b i ≤ 2) {k : ℕ} (hk : k ≤ r) :
    let st := Cslib.LinearAlgebra.bareissElimCols (halfAvgSystemTable A b) k
    st.table.numRows = r ∧ st.table.numCols = r + 1 ∧
    st.pivotRows = List.range k ∧ st.pivotCols = List.range k ∧
    st.pivotDet = Matrix.pivotDet (halfAvgSystemMatrix A b)
      (Fin.castLE hk) (Fin.castLE (Nat.le_trans hk (Nat.le_succ r))) ∧
    ∀ (i : Fin r) (j : Fin (r + 1)),
      st.table.entry i.val j.val = Matrix.bareissMatrix (halfAvgSystemMatrix A b)
        (Fin.castLE hk) (Fin.castLE (Nat.le_trans hk (Nat.le_succ r))) i j := by
  let T := halfAvgSystemTable A b
  let M := halfAvgSystemMatrix A b
  induction k with
  | zero =>
    refine ⟨rfl, rfl, rfl, rfl, (Matrix.pivotDet_zero M _ _).symm, fun i j => ?_⟩
    rw [Matrix.bareissMatrix_zero]
    exact halfAvgSystemTable_entry A b i j
  | succ k ih =>
    have hk_le : k ≤ r := Nat.le_of_succ_le hk
    obtain ⟨hrows_dim, hcols_dim, hrows, hcols, hpdet, htab⟩ := ih hk_le
    set st := Cslib.LinearAlgebra.bareissElimCols T k
    let S : Fin k → Fin r := Fin.castLE hk_le
    let C : Fin k → Fin (r + 1) := Fin.castLE (Nat.le_trans hk_le (Nat.le_succ r))
    have hbnd := bareissMatrix_prefix_bounds hk_le hA hb0 hb1
    have hΔ : Matrix.pivotDet M S C ≠ 0 := by
      have h1 : 1 ≤ Matrix.pivotDet M S C := hbnd.1.1; omega
    have hΔ' : Matrix.bareissMatrix M S C ⟨k, hk⟩ ⟨k, Nat.lt_succ_of_lt hk⟩ ≠ 0 := by
      have h2 : 1 ≤ Matrix.bareissMatrix M S C ⟨k, hk⟩ ⟨k, Nat.lt_succ_of_lt hk⟩ :=
        hbnd.2.1 ⟨k, hk⟩ le_rfl
      omega
    have hfind : Cslib.LinearAlgebra.findPivotRow st k = some k :=
      findPivotRow_range_eq_some (hrows_dim.symm ▸ hk) hrows
        (by rw [htab ⟨k, hk⟩ ⟨k, Nat.lt_succ_of_lt hk⟩]; exact hΔ')
    have hp_notMem : ∀ a : Fin k, S a ≠ ⟨k, hk⟩ := fun a ha => by
      have : a.val = k := by simpa [S] using congrArg Fin.val ha
      omega
    have hstep_eq : Cslib.LinearAlgebra.bareissElimCols T (k + 1) =
        Cslib.LinearAlgebra.bareissStep st k := by
      simp [Cslib.LinearAlgebra.bareissElimCols, st, List.range_succ]
    rw [hstep_eq]
    simp only [Cslib.LinearAlgebra.bareissStep, hfind, hrows_dim, hcols_dim, hrows, hcols,
      List.range_succ]
    refine ⟨rfl, rfl, trivial, trivial, ?_, fun i j => ?_⟩
    · rw [htab ⟨k, hk⟩ ⟨k, Nat.lt_succ_of_lt hk⟩,
        Matrix.bareissMatrix_nonPivot M C hp_notMem ⟨k, Nat.lt_succ_of_lt hk⟩,
        ← snoc_prefixFin hk, ← snoc_prefixFin (Nat.lt_succ_of_lt hk)]
      rfl
    · rw [Cslib.RowTable.entry_tabulate_of_lt _ i.isLt j.isLt,
        ← snoc_prefixFin hk, ← snoc_prefixFin (Nat.lt_succ_of_lt hk)]
      by_cases hik : i.val = k
      · have hi_eq : i = ⟨k, hk⟩ := Fin.ext hik
        rw [ite_eq_left hik, hi_eq, htab ⟨k, hk⟩ j]
        exact ((Matrix.pivotDet_mul_bareissMatrix_snoc_int M hΔ hp_notMem
          ⟨k, Nat.lt_succ_of_lt hk⟩ hΔ' ⟨k, hk⟩ j).1 rfl).symm
      · have hi_ne : i ≠ ⟨k, hk⟩ := fun h => hik (congrArg Fin.val h)
        rw [ite_eq_right hik, htab ⟨k, hk⟩ ⟨k, Nat.lt_succ_of_lt hk⟩, htab i j,
          htab i ⟨k, Nat.lt_succ_of_lt hk⟩, htab ⟨k, hk⟩ j, hpdet]
        exact Matrix.bareissStep_ediv_eq_int M hΔ hp_notMem ⟨k, Nat.lt_succ_of_lt hk⟩ hΔ' hi_ne j

/-- **Sharp `2 ^ r` no-pivot M-matrix Bareiss theorem**: for every absorbing `r × r` half-average
Markov matrix `A` and valid RHS `b`, fraction-free Bareiss–Jordan elimination
(`Cslib.LinearAlgebra.bareissElimCols`) on `[2I - A | b]` requires zero row pivoting, preserves
M-matrix off-diagonal signs, satisfies `1 ≤ det (2I - A) ≤ 2 ^ r`, keeps every entry at every
stage `k ≤ r` bounded in absolute value by `2 ^ r`, and returns the exact unique solution
`x ∈ [0, 1]^r` of `(2I - A) x = b`. -/
theorem mmatrix_bareiss_nopivot_bound {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : IsHalfAvgAbsorbing A) {b : Fin r → ℤ}
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, ∑ j : Fin r, A i j + b i ≤ 2) :
    (∀ k, k ≤ r →
      let st := Cslib.LinearAlgebra.bareissElimCols (halfAvgSystemTable A b) k
      st.pivotRows = List.range k ∧
      st.pivotCols = List.range k ∧
      1 ≤ st.pivotDet ∧ st.pivotDet ≤ (2 : ℤ) ^ k ∧
      (∀ i : Fin r, k ≤ i.val → 1 ≤ st.table.entry i.val i.val) ∧
      (∀ i j : Fin r, i ≠ j → st.table.entry i.val j.val ≤ 0) ∧
      (∀ i : Fin r, 0 ≤ st.table.entry i.val r) ∧
      (∀ i : Fin r, ∀ j : Fin (r + 1), |st.table.entry i.val j.val| ≤ (2 : ℤ) ^ r)) ∧
    (1 ≤ (halfAvgMMatrix A).det ∧ (halfAvgMMatrix A).det ≤ (2 : ℤ) ^ r) ∧
    (let final := Cslib.LinearAlgebra.bareissElimCols (halfAvgSystemTable A b) r
     let x : Fin r → ℚ := fun i => (final.table.entry i.val r : ℚ) / (final.pivotDet : ℚ)
     final.pivotDet = (halfAvgMMatrix A).det ∧
     halfAvgMMatrixQ A *ᵥ x = (fun i => (b i : ℚ)) ∧
     ∀ i : Fin r, 0 ≤ x i ∧ x i ≤ 1) := by
  let M := halfAvgSystemMatrix A b
  have hstage : ∀ k (hk : k ≤ r),
      let st := Cslib.LinearAlgebra.bareissElimCols (halfAvgSystemTable A b) k
      st.pivotRows = List.range k ∧
      st.pivotCols = List.range k ∧
      1 ≤ st.pivotDet ∧ st.pivotDet ≤ (2 : ℤ) ^ k ∧
      (∀ i : Fin r, k ≤ i.val → 1 ≤ st.table.entry i.val i.val) ∧
      (∀ i j : Fin r, i ≠ j → st.table.entry i.val j.val ≤ 0) ∧
      (∀ i : Fin r, 0 ≤ st.table.entry i.val r) ∧
      (∀ i : Fin r, ∀ j : Fin (r + 1), |st.table.entry i.val j.val| ≤ (2 : ℤ) ^ r) := by
    intro k hk
    obtain ⟨_, _, hrows, hcols, hpdet, htab⟩ := bareissElimCols_halfAvgSystemTable hA hb0 hb1 hk
    obtain ⟨⟨hd1, hd2⟩, hdiag, hoff, hrhs, habs⟩ := bareissMatrix_prefix_bounds hk hA hb0 hb1
    exact ⟨hrows, hcols, hpdet ▸ hd1, hpdet ▸ hd2,
      fun i hi => by rw [htab i ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩]; exact hdiag i hi,
      fun i j hij => by rw [htab i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩]; exact hoff i j hij,
      fun i => by
        have htr := htab i (Fin.last r); simp only [Fin.val_last] at htr; rw [htr]; exact hrhs i,
      fun i j => by rw [htab i j]; exact habs i j⟩
  refine ⟨hstage, hA.det_pos_and_le, ?_⟩
  intro final x
  obtain ⟨_, _, _, _, hpdet_r, htab_r⟩ := bareissElimCols_halfAvgSystemTable hA hb0 hb1 le_rfl
  have hsub_id : M.submatrix (Fin.castLE (le_refl r)) (Fin.castLE (Nat.le_succ r)) =
      halfAvgMMatrix A := by
    ext i j
    simp [M, halfAvgSystemMatrix, j.isLt]
  have hpdet_final : final.pivotDet = (halfAvgMMatrix A).det := by
    rw [hpdet_r]
    change (M.submatrix (Fin.castLE (le_refl r)) (Fin.castLE (Nat.le_succ r))).det = _
    rw [hsub_id]
  have hx_eq : x = (halfAvgMMatrixQ A)⁻¹ *ᵥ (fun i => (b i : ℚ)) := by
    funext i
    have hB : (final.table.entry i.val r : ℚ) =
        (halfAvgMMatrixQ A).det * ((halfAvgMMatrixQ A)⁻¹ *ᵥ fun t => (b t : ℚ)) i := by
      have htr := htab_r i (Fin.last r)
      simp only [Fin.val_last] at htr
      rw [htr]
      have hS_i : Fin.castLE (le_refl r) i = i := Fin.ext rfl
      conv_lhs => rw [← hS_i]
      rw [Matrix.bareissMatrix_pivot M (Fin.castLE_injective (le_refl r))
        (Fin.castLE (Nat.le_succ r)) i (Fin.last r)]
      change (Int.castRingHom ℚ)
        (M.submatrix (Fin.castLE (le_refl r))
          (Function.update (Fin.castLE (Nat.le_succ r)) i (Fin.last r))).det = _
      rw [RingHom.map_det (Int.castRingHom ℚ)]
      have hupd : (Int.castRingHom ℚ).mapMatrix
          (M.submatrix (Fin.castLE (le_refl r))
            (Function.update (Fin.castLE (Nat.le_succ r)) i (Fin.last r))) =
          (halfAvgMMatrixQ A).updateCol i (fun t => (b t : ℚ)) := by
        ext t s
        by_cases hsi : s = i
        · subst hsi
          simp [M, halfAvgSystemMatrix]
        · simp [M, halfAvgSystemMatrix, Function.update_of_ne hsi, Matrix.updateCol_ne hsi,
            s.isLt, halfAvgMMatrixQ]
      rw [hupd, cramer_updateCol_rat _ hA.det_ne_zero_rat]
    have hdpQ : (final.pivotDet : ℚ) = (halfAvgMMatrixQ A).det := by
      rw [hpdet_final, IsHalfAvgAbsorbing.cast_det_halfAvgMMatrix]
    dsimp only [x]
    rw [hB, hdpQ, mul_div_cancel_left₀ _ hA.det_ne_zero_rat]
  refine ⟨hpdet_final, ?_, ?_⟩
  · rw [hx_eq, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_ne_zero_rat), Matrix.one_mulVec]
  · rw [hx_eq]
    refine hA.inv_mulVec_mem_Icc (fun i => by exact_mod_cast hb0 i) fun i => ?_
    have hQ : ∑ j : Fin r, (A i j : ℚ) + (b i : ℚ) ≤ 2 := by exact_mod_cast hb1 i
    linarith

/-- **Multiword limb representation bridge**: at any word width `w ≥ 2`, every intermediate integer
entry produced by Bareiss–Jordan elimination on an absorbing half-average system `[2I - A | b]`
has magnitude representable in `bareissLimbs r w` half-word digits of radix
`Cslib.WordRAM.Multiword.radix w`. -/
theorem mmatrix_bareiss_multiword_digits {r w : ℕ} (hw : 2 ≤ w)
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : IsHalfAvgAbsorbing A)
    {b : Fin r → ℤ} (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, ∑ j : Fin r, A i j + b i ≤ 2)
    (k : ℕ) (hk : k ≤ r) (i : Fin r) (j : Fin (r + 1)) :
    let st := Cslib.LinearAlgebra.bareissElimCols (halfAvgSystemTable A b) k
    ∃ digits : Fin (bareissLimbs r w) → ℕ,
      (∀ t, digits t < Cslib.WordRAM.Multiword.radix w) ∧
      Nat.ofDigits (Cslib.WordRAM.Multiword.radix w) (List.ofFn digits) =
        (st.table.entry i.val j.val).natAbs := by
  intro st
  have habs := (mmatrix_bareiss_nopivot_bound hA hb0 hb1).1 k hk
  have hle : |st.table.entry i.val j.val| ≤ (2 : ℤ) ^ r := habs.2.2.2.2.2.2.2 i j
  have hnat : (st.table.entry i.val j.val).natAbs ≤ 2 ^ r := by
    have : ((st.table.entry i.val j.val).natAbs : ℤ) ≤ ((2 ^ r : ℕ) : ℤ) := by
      simpa [Int.natCast_natAbs] using hle
    exact_mod_cast this
  have hlt : (st.table.entry i.val j.val).natAbs <
      (Cslib.WordRAM.Multiword.radix w) ^ bareissLimbs r w :=
    lt_of_le_of_lt hnat (lt_of_lt_of_le
      (Nat.pow_lt_pow_right (by decide) (by omega : r < r + 2))
      (two_pow_le_radix_pow_bareissLimbs hw))
  exact Nat.exists_ofDigits_ofFn hlt

/-! ## Section 3: Positional Determinacy and Trap-Augmented LP-Free Characterizations -/

/-! ### Finite monotone fixed points on `Finset (Fin n)` -/

private theorem iterate_mono_subset {α : Type*} {f : Finset α → Finset α}
    (hinc : ∀ S, S ⊆ f S) (S : Finset α) :
    ∀ k, S ⊆ f^[k] S
  | 0 => Finset.Subset.refl S
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact (iterate_mono_subset hinc S k).trans (hinc _)

private theorem iterate_step_subset {α : Type*} {f : Finset α → Finset α}
    (hinc : ∀ S, S ⊆ f S) (S : Finset α) (k : ℕ) :
    f^[k] S ⊆ f^[k + 1] S := by
  rw [Function.iterate_succ_apply']
  exact hinc _

/-- Monotonicity of iterating an inflationary `Finset` endomorphism. -/
theorem iterate_le_subset {α : Type*} {f : Finset α → Finset α}
    (hinc : ∀ S, S ⊆ f S) (S : Finset α) {a b : ℕ} (hab : a ≤ b) :
    f^[a] S ⊆ f^[b] S := by
  induction hab with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (iterate_step_subset hinc S _)

private theorem iterate_fixed_of_card {α : Type*} [Fintype α]
    {f : Finset α → Finset α} (hinc : ∀ S, S ⊆ f S) (S : Finset α) :
    f (f^[Fintype.card α] S) = f^[Fintype.card α] S := by
  by_contra hne
  have hstrict : ∀ k ≤ Fintype.card α, (f^[k] S).card < (f^[k + 1] S).card := by
    intro k hk
    have hsub := iterate_step_subset hinc S k
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hne ?_⟩)
    have hstay : ∀ m, f^[k + m] S = f^[k] S := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply', ih]
        simpa [Function.iterate_succ_apply'] using heq.symm
    have h1 := hstay (Fintype.card α - k)
    have h2 := hstay (Fintype.card α - k + 1)
    rw [show k + (Fintype.card α - k) = Fintype.card α by omega] at h1
    rw [show k + (Fintype.card α - k + 1) = Fintype.card α + 1 by omega,
      Function.iterate_succ_apply'] at h2
    rw [h2, h1]
  have hgrow : ∀ k ≤ Fintype.card α + 1, k ≤ (f^[k] S).card := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have := ih (by omega)
      have := hstrict k (by omega)
      omega
  have hcard_le : (f^[Fintype.card α + 1] S).card ≤ Fintype.card α := Finset.card_le_univ _
  have := hgrow (Fintype.card α + 1) le_rfl
  omega

namespace SimpleStochasticGame

/-! ### Exact Markov-chain value `chainVal G σ ρ` for general (possibly non-stopping) SSGs -/

/-- One-step evaluation operator of a fixed strategy pair `(σ, ρ)`. -/
@[expose] def evalStep (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n)
    (x : Fin G.n → ℚ) (u : Fin G.n) : ℚ :=
  match G.vtype u with
  | .sink0 => 0
  | .sink1 => 1
  | .max => x (σ u)
  | .min => x (ρ u)
  | .avg => (x (G.avgLeft u) + x (G.avgRight u)) / 2

/-- One backward reachability step toward `sink1` under strategy pair `(σ, ρ)`. -/
@[expose] def chainReachStep (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n)
    (S : Finset (Fin G.n)) : Finset (Fin G.n) :=
  Finset.univ.filter fun u =>
    decide (u ∈ S) ||
    match G.vtype u with
    | .sink0 => false
    | .sink1 => true
    | .max => decide (σ u ∈ S)
    | .min => decide (ρ u ∈ S)
    | .avg => decide (G.avgLeft u ∈ S) || decide (G.avgRight u ∈ S)

private theorem mem_chainReachStep_iff (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n)
    (S : Finset (Fin G.n)) (u : Fin G.n) :
    u ∈ G.chainReachStep σ ρ S ↔
      u ∈ S ∨
      match G.vtype u with
      | .sink0 => False
      | .sink1 => True
      | .max => σ u ∈ S
      | .min => ρ u ∈ S
      | .avg => G.avgLeft u ∈ S ∨ G.avgRight u ∈ S := by
  simp only [chainReachStep, Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true,
    decide_eq_true_eq]
  cases G.vtype u <;> simp

/-- Vertices that can reach `sink1` with positive probability under `(σ, ρ)`. -/
@[expose] def chainReach1 (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n) :
    Finset (Fin G.n) :=
  (G.chainReachStep σ ρ)^[G.n] (Finset.univ.filter fun u => G.vtype u = .sink1)

private theorem chainReachStep_inc (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n)
    (S : Finset (Fin G.n)) : S ⊆ G.chainReachStep σ ρ S := by
  intro u hu; rw [mem_chainReachStep_iff]; exact Or.inl hu

private theorem chainReachStep_chainReach1 (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n) :
    G.chainReachStep σ ρ (G.chainReach1 σ ρ) = G.chainReach1 σ ρ := by
  simpa [chainReach1, Fintype.card_fin] using
    iterate_fixed_of_card (G.chainReachStep_inc σ ρ)
      (Finset.univ.filter fun u => G.vtype u = .sink1)

private theorem sink1_mem_chainReach1 (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n)
    {u : Fin G.n} (hu : G.vtype u = .sink1) : u ∈ G.chainReach1 σ ρ := by
  have hsub := iterate_mono_subset (G.chainReachStep_inc σ ρ)
    (Finset.univ.filter fun w => G.vtype w = .sink1) G.n
  exact hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)

private theorem sink0_notMem_chainReach1 (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n)
    {u : Fin G.n} (hu : G.vtype u = .sink0) : u ∉ G.chainReach1 σ ρ := by
  have haux : ∀ k, u ∉ (G.chainReachStep σ ρ)^[k]
      (Finset.univ.filter fun w => G.vtype w = .sink1) := by
    intro k
    induction k with
    | zero => simp [hu]
    | succ k ih =>
      rw [Function.iterate_succ_apply', mem_chainReachStep_iff]
      simp [hu, ih]
  exact haux G.n

private def chainMatrix (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n) :
    Matrix (Fin G.n) (Fin G.n) ℤ :=
  Matrix.of fun u v =>
    if u ∈ G.chainReach1 σ ρ ∧ G.vtype u ≠ .sink1 ∧
        v ∈ G.chainReach1 σ ρ ∧ G.vtype v ≠ .sink1 then
      match G.vtype u with
      | .sink0 | .sink1 => 0
      | .max => if σ u = v then 2 else 0
      | .min => if ρ u = v then 2 else 0
      | .avg => (if G.avgLeft u = v then 1 else 0) + (if G.avgRight u = v then 1 else 0)
    else 0

private def chainRhs (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n) (u : Fin G.n) : ℤ :=
  if G.vtype u = .sink1 then 2
  else if u ∈ G.chainReach1 σ ρ then
    match G.vtype u with
    | .sink0 | .sink1 => 0
    | .max => if G.vtype (σ u) = .sink1 then 2 else 0
    | .min => if G.vtype (ρ u) = .sink1 then 2 else 0
    | .avg =>
      (if G.vtype (G.avgLeft u) = .sink1 then 1 else 0) +
      (if G.vtype (G.avgRight u) = .sink1 then 1 else 0)
  else 0

private theorem chainRhs_nonneg (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n) (u : Fin G.n) :
    0 ≤ G.chainRhs σ ρ u := by
  unfold chainRhs
  by_cases h1 : G.vtype u = .sink1
  · rw [ite_eq_left h1]; norm_num
  · rw [ite_eq_right h1]
    by_cases h2 : u ∈ G.chainReach1 σ ρ
    · rw [ite_eq_left h2]
      cases G.vtype u with
      | sink0 | sink1 => norm_num
      | max => split_ifs <;> norm_num
      | min => split_ifs <;> norm_num
      | avg => split_ifs <;> norm_num
    · rw [ite_eq_right h2]

private theorem sum_chainMatrix_mul_eq (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n)
    (x : Fin G.n → ℚ) {u : Fin G.n} (hR : u ∈ G.chainReach1 σ ρ) (ht1 : G.vtype u ≠ .sink1) :
    let f (w : Fin G.n) : ℚ := if w ∈ G.chainReach1 σ ρ ∧ G.vtype w ≠ .sink1 then x w else 0
    ∑ v : Fin G.n, (G.chainMatrix σ ρ u v : ℚ) * x v =
      match G.vtype u with
      | .sink0 | .sink1 => 0
      | .max => 2 * f (σ u)
      | .min => 2 * f (ρ u)
      | .avg => f (G.avgLeft u) + f (G.avgRight u) := by
  intro f
  have hsingle : ∀ (w : Fin G.n),
      (∑ v : Fin G.n, ((if u ∈ G.chainReach1 σ ρ ∧ G.vtype u ≠ .sink1 ∧
          v ∈ G.chainReach1 σ ρ ∧ G.vtype v ≠ .sink1 then
          if w = v then (2 : ℤ) else 0 else 0 : ℤ) : ℚ) * x v) = 2 * f w := fun w => by
    trans ∑ v : Fin G.n, if v = w then (2 : ℚ) * f w else 0
    · refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hveq : w = v
      · subst hveq; dsimp only [f]; split_ifs <;> simp_all
      · simp [hveq, Ne.symm hveq]
    · simp
  cases ht : G.vtype u with
  | sink0 => simp [chainMatrix, ht]
  | sink1 => exact absurd ht ht1
  | max => simpa only [chainMatrix, Matrix.of_apply, ht] using hsingle (σ u)
  | min => simpa only [chainMatrix, Matrix.of_apply, ht] using hsingle (ρ u)
  | avg =>
    trans (∑ v : Fin G.n, if v = G.avgLeft u then f (G.avgLeft u) else 0) +
      (∑ v : Fin G.n, if v = G.avgRight u then f (G.avgRight u) else 0)
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [chainMatrix, Matrix.of_apply, hR, ht, ne_eq, reduceCtorEq, not_false_eq_true,
        true_and, f]
      by_cases hl : G.avgLeft u = v <;> by_cases hr : G.avgRight u = v
      · subst hl; rw [hr]; split_ifs <;> push_cast <;> ring
      · subst hl; split_ifs <;> simp_all [Ne.symm hr]
      · subst hr; split_ifs <;> simp_all [Ne.symm hl]
      · split_ifs <;> simp_all [Ne.symm hl, Ne.symm hr]
    · simp

private theorem sum_chainMatrix_add_rhs_eq (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n)
    {x : Fin G.n → ℚ} (hzero : ∀ w, w ∉ G.chainReach1 σ ρ → x w = 0)
    (hsink1 : ∀ w, G.vtype w = .sink1 → x w = 1)
    {u : Fin G.n} (hR : u ∈ G.chainReach1 σ ρ) (ht1 : G.vtype u ≠ .sink1) :
    ∑ v : Fin G.n, (G.chainMatrix σ ρ u v : ℚ) * x v + (G.chainRhs σ ρ u : ℚ) =
      2 * G.evalStep σ ρ x u := by
  have hval_split : ∀ w : Fin G.n,
      (if w ∈ G.chainReach1 σ ρ ∧ G.vtype w ≠ .sink1 then x w else 0) +
      (if G.vtype w = .sink1 then (1 : ℚ) else 0) = x w := fun w => by
    by_cases hw1 : G.vtype w = .sink1
    · simp [hw1, hsink1 w hw1]
    · by_cases hwR : w ∈ G.chainReach1 σ ρ <;> simp [hw1, hwR, hzero w]
  have hsum := G.sum_chainMatrix_mul_eq σ ρ x hR ht1
  dsimp only at hsum
  cases ht : G.vtype u with
  | sink0 => exact absurd hR (G.sink0_notMem_chainReach1 σ ρ ht)
  | sink1 => exact absurd ht ht1
  | max =>
    simp only [ht] at hsum; rw [hsum]
    have hrhs : (G.chainRhs σ ρ u : ℚ) = 2 * (if G.vtype (σ u) = .sink1 then (1 : ℚ) else 0) := by
      simp only [chainRhs, ht, hR, reduceCtorEq, ↓reduceIte]; split_ifs <;> norm_num
    rw [hrhs]; simp only [evalStep, ht]; linarith [hval_split (σ u)]
  | min =>
    simp only [ht] at hsum; rw [hsum]
    have hrhs : (G.chainRhs σ ρ u : ℚ) = 2 * (if G.vtype (ρ u) = .sink1 then (1 : ℚ) else 0) := by
      simp only [chainRhs, ht, hR, reduceCtorEq, ↓reduceIte]; split_ifs <;> norm_num
    rw [hrhs]; simp only [evalStep, ht]; linarith [hval_split (ρ u)]
  | avg =>
    simp only [ht] at hsum; rw [hsum]
    have hrhs : (G.chainRhs σ ρ u : ℚ) =
        (if G.vtype (G.avgLeft u) = .sink1 then (1 : ℚ) else 0) +
        (if G.vtype (G.avgRight u) = .sink1 then (1 : ℚ) else 0) := by
      simp only [chainRhs, ht, hR, reduceCtorEq, ↓reduceIte]; split_ifs <;> norm_num
    rw [hrhs]; simp only [evalStep, ht]
    linarith [hval_split (G.avgLeft u), hval_split (G.avgRight u)]

private theorem chainMatrix_isHalfAvgAbsorbing
    (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n) :
    IsHalfAvgAbsorbing (G.chainMatrix σ ρ) ∧
      ∀ u, ∑ v : Fin G.n, G.chainMatrix σ ρ u v + G.chainRhs σ ρ u ≤ 2 := by
  have hnonneg : ∀ u v, 0 ≤ G.chainMatrix σ ρ u v := fun u v => by
    unfold chainMatrix; simp only [Matrix.of_apply]
    split_ifs <;> cases G.vtype u <;> norm_num
  have hsum_rhs : ∀ u, ∑ v : Fin G.n, G.chainMatrix σ ρ u v + G.chainRhs σ ρ u ≤ 2 := by
    intro u
    by_cases ht1 : G.vtype u = .sink1
    · have h0 : ∀ v, G.chainMatrix σ ρ u v = 0 := fun v => by simp [chainMatrix, ht1]
      simp [h0, chainRhs, ht1]
    · by_cases hR : u ∈ G.chainReach1 σ ρ
      · have hQ : ∑ v : Fin G.n, (G.chainMatrix σ ρ u v : ℚ) + (G.chainRhs σ ρ u : ℚ) ≤ 2 := by
          have hsum := G.sum_chainMatrix_mul_eq σ ρ (fun _ => 1) hR ht1
          simp only [mul_one] at hsum; rw [hsum]
          have hpair : ∀ w : Fin G.n,
              (if w ∈ G.chainReach1 σ ρ ∧ G.vtype w ≠ .sink1 then (1 : ℚ) else 0) +
              (if G.vtype w = .sink1 then (1 : ℚ) else 0) ≤ 1 := fun w => by
            split_ifs with h1 h2
            · exact absurd h2 h1.2
            · norm_num
            · norm_num
            · norm_num
          cases ht : G.vtype u with
          | sink0 => simp [chainRhs, ht]
          | sink1 => exact absurd ht ht1
          | max =>
            simp only [chainRhs, ht, hR, reduceCtorEq, ↓reduceIte]
            have := hpair (σ u); split_ifs at this ⊢ <;> push_cast <;> linarith
          | min =>
            simp only [chainRhs, ht, hR, reduceCtorEq, ↓reduceIte]
            have := hpair (ρ u); split_ifs at this ⊢ <;> push_cast <;> linarith
          | avg =>
            simp only [chainRhs, ht, hR, reduceCtorEq, ↓reduceIte]
            have hl := hpair (G.avgLeft u); have hr := hpair (G.avgRight u)
            split_ifs at hl hr ⊢ <;> push_cast <;> linarith
        exact_mod_cast hQ
      · have h0 : ∀ v, G.chainMatrix σ ρ u v = 0 := fun v => by simp [chainMatrix, hR]
        simp [h0, chainRhs, hR, ht1]
  refine ⟨⟨hnonneg, fun u => by linarith [hsum_rhs u, G.chainRhs_nonneg σ ρ u], ?_⟩, hsum_rhs⟩
  -- Absorbing property: no nonempty `S` has full row sum `2` inside `S`.
  intro S hS
  by_cases hbad : ∃ u ∈ S, ¬(u ∈ G.chainReach1 σ ρ ∧ G.vtype u ≠ .sink1)
  · obtain ⟨u, huS, hnot⟩ := hbad
    refine ⟨u, huS, ?_⟩
    have h0 : ∀ v, G.chainMatrix σ ρ u v = 0 := fun v => by
      simp only [chainMatrix, Matrix.of_apply]
      rw [ite_eq_right (fun h => hnot ⟨h.1, h.2.1⟩)]
    simp [h0]
  · push Not at hbad
    classical
    let base := Finset.univ.filter fun w => G.vtype w = .sink1
    let stepOf : Fin G.n → ℕ := fun u =>
      if h : ∃ t, u ∈ (G.chainReachStep σ ρ)^[t] base then Nat.find h else G.n + 1
    obtain ⟨u, huS, hmin⟩ := Finset.exists_min_image S stepOf hS
    have hu_ex : ∃ t, u ∈ (G.chainReachStep σ ρ)^[t] base :=
      ⟨G.n, (hbad u huS).1⟩
    have hu_not0 : u ∉ base := by simp [base, (hbad u huS).2]
    have hstep_eq : stepOf u = Nat.find hu_ex := dite_eq_left hu_ex
    have hfind_mem : u ∈ (G.chainReachStep σ ρ)^[Nat.find hu_ex] base := Nat.find_spec hu_ex
    have hfind_pos : 0 < Nat.find hu_ex := by
      cases hz : Nat.find hu_ex with
      | zero => rw [hz] at hfind_mem; exact absurd hfind_mem hu_not0
      | succ _ => exact Nat.succ_pos _
    obtain ⟨t, ht_eq⟩ := Nat.exists_eq_succ_of_ne_zero hfind_pos.ne'
    have hu_not_t : u ∉ (G.chainReachStep σ ρ)^[t] base :=
      Nat.find_min hu_ex (by omega)
    have hu_in_succ : u ∈ G.chainReachStep σ ρ ((G.chainReachStep σ ρ)^[t] base) := by
      simpa [ht_eq, Function.iterate_succ_apply'] using hfind_mem
    have hnot_in_S : ∀ w, w ∈ (G.chainReachStep σ ρ)^[t] base → w ∉ S := by
      intro w hw hwS
      have hw_ex : ∃ k, w ∈ (G.chainReachStep σ ρ)^[k] base := ⟨t, hw⟩
      have hle := hmin w hwS
      have hfw : Nat.find hw_ex ≤ t := Nat.find_min' hw_ex hw
      have hsw : stepOf w = Nat.find hw_ex := dite_eq_left hw_ex
      omega
    refine ⟨u, huS, ?_⟩
    rw [mem_chainReachStep_iff] at hu_in_succ
    have hu_step := hu_in_succ.resolve_left hu_not_t
    cases ht : G.vtype u with
    | sink0 => simp [ht] at hu_step
    | sink1 => exact absurd ht (hbad u huS).2
    | max =>
      simp only [ht] at hu_step
      have hnotS : σ u ∉ S := hnot_in_S (σ u) hu_step
      have h0 : ∀ v ∈ S, G.chainMatrix σ ρ u v = 0 := fun v hv => by
        have hne : σ u ≠ v := fun heq => hnotS (heq ▸ hv)
        simp [chainMatrix, ht, hne]
      rw [Finset.sum_eq_zero h0]; norm_num
    | min =>
      simp only [ht] at hu_step
      have hnotS : ρ u ∉ S := hnot_in_S (ρ u) hu_step
      have h0 : ∀ v ∈ S, G.chainMatrix σ ρ u v = 0 := fun v hv => by
        have hne : ρ u ≠ v := fun heq => hnotS (heq ▸ hv)
        simp [chainMatrix, ht, hne]
      rw [Finset.sum_eq_zero h0]; norm_num
    | avg =>
      simp only [ht] at hu_step
      have hle1 : ∑ v ∈ S, G.chainMatrix σ ρ u v ≤ 1 := by
        have hbound (w : Fin G.n)
            (hb : ∀ v ∈ S, G.chainMatrix σ ρ u v ≤ if w = v then (1 : ℤ) else 0) :
            ∑ v ∈ S, G.chainMatrix σ ρ u v ≤ 1 :=
          calc ∑ v ∈ S, G.chainMatrix σ ρ u v
              ≤ ∑ v ∈ S, (if w = v then (1 : ℤ) else 0) := Finset.sum_le_sum hb
            _ ≤ ∑ v : Fin G.n, (if w = v then (1 : ℤ) else 0) :=
                Finset.sum_le_univ_sum_of_nonneg fun v => by split_ifs <;> omega
            _ = 1 := by simp
        rcases hu_step with hl | hr
        · refine hbound (G.avgRight u) fun v hv => ?_
          have hne : G.avgLeft u ≠ v := fun heq => hnot_in_S (G.avgLeft u) hl (heq ▸ hv)
          simp only [chainMatrix, Matrix.of_apply, ht, hne, ↓reduceIte, zero_add]
          split_ifs <;> omega
        · refine hbound (G.avgLeft u) fun v hv => ?_
          have hne : G.avgRight u ≠ v := fun heq => hnot_in_S (G.avgRight u) hr (heq ▸ hv)
          simp only [chainMatrix, Matrix.of_apply, ht, hne, ↓reduceIte, add_zero]
          split_ifs <;> omega
      omega

/-- Exact rational Markov-chain valuation `chainVal G σ ρ u ∈ [0, 1]` (probability of reaching
`sink1` from `u` under positional strategies `(σ, ρ)`). -/
noncomputable def chainVal (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n) :
    Fin G.n → ℚ :=
  (halfAvgMMatrixQ (G.chainMatrix σ ρ))⁻¹ *ᵥ fun u => (G.chainRhs σ ρ u : ℚ)

private theorem chainVal_mem_Icc (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n)
    (u : Fin G.n) :
    0 ≤ G.chainVal σ ρ u ∧ G.chainVal σ ρ u ≤ 1 := by
  obtain ⟨hA, hsum⟩ := G.chainMatrix_isHalfAvgAbsorbing σ ρ
  refine hA.inv_mulVec_mem_Icc (fun i => by exact_mod_cast G.chainRhs_nonneg σ ρ i) (fun i => ?_) u
  have hQ : ∑ j : Fin G.n, (G.chainMatrix σ ρ i j : ℚ) + (G.chainRhs σ ρ i : ℚ) ≤ 2 := by
    exact_mod_cast hsum i
  linarith

private theorem chainVal_mulVec (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n) :
    halfAvgMMatrixQ (G.chainMatrix σ ρ) *ᵥ G.chainVal σ ρ =
      fun i => (G.chainRhs σ ρ i : ℚ) := by
  obtain ⟨hA, _⟩ := G.chainMatrix_isHalfAvgAbsorbing σ ρ
  rw [chainVal, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_ne_zero_rat), Matrix.one_mulVec]

private theorem chainVal_eq_zero_of_notMem (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n)
    {u : Fin G.n} (hu : u ∉ G.chainReach1 σ ρ) : G.chainVal σ ρ u = 0 := by
  have hu_row := congrFun (G.chainVal_mulVec σ ρ) u
  have hne1 : G.vtype u ≠ .sink1 := fun h => hu (G.sink1_mem_chainReach1 σ ρ h)
  have hA0 : ∀ v, G.chainMatrix σ ρ u v = 0 := fun v => by simp [chainMatrix, hu]
  have hb0 : G.chainRhs σ ρ u = 0 := by simp [chainRhs, hu, hne1]
  simp only [mulVec, dotProduct, IsHalfAvgAbsorbing.halfAvgMMatrixQ_apply, hA0, hb0, Int.cast_zero,
    sub_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hu_row
  linarith

private theorem chainVal_sink1 (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n)
    {u : Fin G.n} (hu : G.vtype u = .sink1) : G.chainVal σ ρ u = 1 := by
  have hu_row := congrFun (G.chainVal_mulVec σ ρ) u
  have hA0 : ∀ v, G.chainMatrix σ ρ u v = 0 := fun v => by simp [chainMatrix, hu]
  have hb2 : G.chainRhs σ ρ u = 2 := by simp [chainRhs, hu]
  simp only [mulVec, dotProduct, IsHalfAvgAbsorbing.halfAvgMMatrixQ_apply, hA0, hb2, Int.cast_zero,
    Int.cast_ofNat, sub_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte] at hu_row
  linarith

private theorem chainVal_evalStep (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n)
    (u : Fin G.n) :
    G.chainVal σ ρ u = G.evalStep σ ρ (G.chainVal σ ρ) u := by
  by_cases hR : u ∈ G.chainReach1 σ ρ
  · by_cases ht1 : G.vtype u = .sink1
    · rw [G.chainVal_sink1 σ ρ ht1]; simp [evalStep, ht1]
    · have hu_row := congrFun (G.chainVal_mulVec σ ρ) u
      have h2x : (halfAvgMMatrixQ (G.chainMatrix σ ρ) *ᵥ G.chainVal σ ρ) u =
          2 * G.chainVal σ ρ u - ∑ v : Fin G.n, (G.chainMatrix σ ρ u v : ℚ) * G.chainVal σ ρ v := by
        simp only [mulVec, dotProduct, IsHalfAvgAbsorbing.halfAvgMMatrixQ_apply, sub_mul,
          Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have htot := G.sum_chainMatrix_add_rhs_eq σ ρ
        (fun _ hw => G.chainVal_eq_zero_of_notMem σ ρ hw)
        (fun _ hw => G.chainVal_sink1 σ ρ hw) hR ht1
      linarith
  · -- Outside `chainReach1`: `u` and its successors are outside `chainReach1`, so both sides `0`.
    have hfix := G.chainReachStep_chainReach1 σ ρ
    have hnot : u ∉ G.chainReachStep σ ρ (G.chainReach1 σ ρ) := by rwa [hfix]
    rw [mem_chainReachStep_iff, not_or] at hnot
    have hnot2 := hnot.2
    rw [G.chainVal_eq_zero_of_notMem σ ρ hR]
    cases ht : G.vtype u with
    | sink0 => simp [evalStep, ht]
    | sink1 => simp [ht] at hnot2
    | max =>
      simp only [ht] at hnot2
      simp [evalStep, ht, G.chainVal_eq_zero_of_notMem σ ρ hnot2]
    | min =>
      simp only [ht] at hnot2
      simp [evalStep, ht, G.chainVal_eq_zero_of_notMem σ ρ hnot2]
    | avg =>
      simp only [ht, not_or] at hnot2
      simp [evalStep, ht, G.chainVal_eq_zero_of_notMem σ ρ hnot2.1,
        G.chainVal_eq_zero_of_notMem σ ρ hnot2.2]

private theorem chainVal_eq_zero_of_closed_avoid_sink1
    {G : SimpleStochasticGame} {σ ρ : Fin G.n → Fin G.n}
    {S : Finset (Fin G.n)} (hns : ∀ u ∈ S, G.vtype u ≠ .sink1)
    (hclosed : ∀ u ∈ S, match G.vtype u with
      | .sink0 | .sink1 => True
      | .max => σ u ∈ S
      | .min => ρ u ∈ S
      | .avg => G.avgLeft u ∈ S ∧ G.avgRight u ∈ S) :
    ∀ u ∈ S, u ∉ G.chainReach1 σ ρ := by
  have haux : ∀ k, ∀ u ∈ S,
      u ∉ (G.chainReachStep σ ρ)^[k] (Finset.univ.filter fun w => G.vtype w = .sink1) := by
    intro k
    induction k with
    | zero =>
      intro u hu; simp [hns u hu]
    | succ k ih =>
      intro u hu
      rw [Function.iterate_succ_apply', mem_chainReachStep_iff, not_or]
      refine ⟨ih u hu, ?_⟩
      have hc := hclosed u hu
      cases ht : G.vtype u with
      | sink0 => exact id
      | sink1 => exact absurd ht (hns u hu)
      | max => simp only [ht] at hc; exact ih (σ u) hc
      | min => simp only [ht] at hc; exact ih (ρ u) hc
      | avg => simp only [ht] at hc; exact not_or.mpr ⟨ih _ hc.1, ih _ hc.2⟩
  exact haux G.n

/-- Uniqueness characterization of `chainVal G σ ρ`: any valuation vanishing outside
`chainReach1 G σ ρ` and harmonic (`x u = evalStep G σ ρ x u`) on `chainReach1 G σ ρ` equals
`chainVal G σ ρ`. -/
theorem chainVal_eq_of_harmonic {G : SimpleStochasticGame} {σ ρ : Fin G.n → Fin G.n}
    {x : Fin G.n → ℚ}
    (hzero : ∀ u, u ∉ G.chainReach1 σ ρ → x u = 0)
    (heval : ∀ u, u ∈ G.chainReach1 σ ρ → x u = G.evalStep σ ρ x u) :
    x = G.chainVal σ ρ := by
  obtain ⟨hA, _⟩ := G.chainMatrix_isHalfAvgAbsorbing σ ρ
  have hmul : halfAvgMMatrixQ (G.chainMatrix σ ρ) *ᵥ x = fun i => (G.chainRhs σ ρ i : ℚ) := by
    funext u
    have h2x : (halfAvgMMatrixQ (G.chainMatrix σ ρ) *ᵥ x) u =
        2 * x u - ∑ v : Fin G.n, (G.chainMatrix σ ρ u v : ℚ) * x v := by
      simp only [mulVec, dotProduct, IsHalfAvgAbsorbing.halfAvgMMatrixQ_apply, sub_mul,
        Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [h2x]
    by_cases hR : u ∈ G.chainReach1 σ ρ
    · have hxu := heval u hR
      by_cases ht1 : G.vtype u = .sink1
      · have hA0 : ∀ v, G.chainMatrix σ ρ u v = 0 := fun v => by simp [chainMatrix, ht1]
        simp only [evalStep, ht1] at hxu
        simp [hA0, chainRhs, ht1, hxu]
      · have htot := G.sum_chainMatrix_add_rhs_eq σ ρ hzero (fun w hw1 => by
          have := heval w (G.sink1_mem_chainReach1 σ ρ hw1); simpa [evalStep, hw1] using this)
          hR ht1
        linarith
    · have hne1 : G.vtype u ≠ .sink1 := fun h => hR (G.sink1_mem_chainReach1 σ ρ h)
      have hA0 : ∀ v, G.chainMatrix σ ρ u v = 0 := fun v => by simp [chainMatrix, hR]
      simp [hA0, chainRhs, hR, hne1, hzero u hR]
  rw [chainVal, ← hmul, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA.det_ne_zero_rat), Matrix.one_mulVec]

/-- Positional saddle-point game value predicate for general (possibly non-stopping) SSGs. -/
@[expose] def IsGameValue (G : SimpleStochasticGame) (v : Fin G.n → ℚ) : Prop :=
  ∃ σ ρ, G.IsMaxStrategy σ ∧ G.IsMinStrategy ρ ∧
    (∀ ρ', G.IsMinStrategy ρ' → ∀ u, v u ≤ G.chainVal σ ρ' u) ∧
    (∀ σ', G.IsMaxStrategy σ' → ∀ u, G.chainVal σ' ρ u ≤ v u)

/-- Uniqueness of the positional saddle-point game value on any SSG. -/
theorem gameValue_unique {G : SimpleStochasticGame} {v w : Fin G.n → ℚ}
    (hv : G.IsGameValue v) (hw : G.IsGameValue w) : v = w := by
  obtain ⟨σ₁, ρ₁, hσ₁, hρ₁, hmin₁, hmax₁⟩ := hv
  obtain ⟨σ₂, ρ₂, hσ₂, hρ₂, hmin₂, hmax₂⟩ := hw
  funext u
  exact le_antisymm ((hmin₁ ρ₂ hρ₂ u).trans (hmax₂ σ₁ hσ₁ u))
    ((hmin₂ ρ₁ hρ₁ u).trans (hmax₁ σ₂ hσ₂ u))

/-! ### Discounted `λ`-SSGs (`0 < λ < 1`) and algebraic `λ → 1⁻` positional determinacy -/

private def discMMatrix (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n) (lam : ℚ) :
    Matrix (Fin G.n) (Fin G.n) ℚ :=
  (2 : ℚ) • (1 : Matrix (Fin G.n) (Fin G.n) ℚ) -
    lam • (G.chainMatrix σ ρ).map (Int.cast : ℤ → ℚ)

private def discRhs (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n) (lam : ℚ)
    (u : Fin G.n) : ℚ :=
  if G.vtype u = .sink1 then 2 else lam * (G.chainRhs σ ρ u : ℚ)

private theorem discMMatrix_nonneg_of_mulVec_nonneg {G : SimpleStochasticGame}
    {σ ρ : Fin G.n → Fin G.n} {lam : ℚ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    {x : Fin G.n → ℚ} (hx : ∀ u, 0 ≤ (G.discMMatrix σ ρ lam *ᵥ x) u) : ∀ u, 0 ≤ x u := by
  by_contra hnot
  push Not at hnot
  obtain ⟨u₀, hu₀⟩ := hnot
  have hne : (Finset.univ : Finset (Fin G.n)).Nonempty := ⟨u₀, Finset.mem_univ u₀⟩
  let m : ℚ := Finset.univ.inf' hne x
  have hm_neg : m < 0 := lt_of_le_of_lt (Finset.inf'_le x (Finset.mem_univ u₀)) hu₀
  obtain ⟨u, _, hu_eq⟩ := Finset.exists_mem_eq_inf' hne x
  obtain ⟨hA, _⟩ := G.chainMatrix_isHalfAvgAbsorbing σ ρ
  have hrow : (G.discMMatrix σ ρ lam *ᵥ x) u =
      2 * x u - lam * ∑ v : Fin G.n, (G.chainMatrix σ ρ u v : ℚ) * x v := by
    simp only [discMMatrix, mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.map_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Finset.mul_sum, mul_assoc]
  have hsum_ge : ∑ v : Fin G.n, (G.chainMatrix σ ρ u v : ℚ) * x v ≥
      (∑ v : Fin G.n, (G.chainMatrix σ ρ u v : ℚ)) * m := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (Finset.inf'_le x (Finset.mem_univ v)) (by exact_mod_cast hA.1 u v)
  have hA_le : ∑ v : Fin G.n, (G.chainMatrix σ ρ u v : ℚ) ≤ 2 := by exact_mod_cast hA.2.1 u
  have hge_2m : (∑ v : Fin G.n, (G.chainMatrix σ ρ u v : ℚ)) * m ≥ 2 * m :=
    mul_le_mul_of_nonpos_right hA_le hm_neg.le
  have hmul_ge : lam * ∑ v : Fin G.n, (G.chainMatrix σ ρ u v : ℚ) * x v ≥ lam * (2 * m) :=
    mul_le_mul_of_nonneg_left (hge_2m.trans hsum_ge) hlam0
  have hxu : x u = m := hu_eq.symm
  have hge0 := hx u
  rw [hrow, hxu] at hge0
  nlinarith

private theorem discMMatrix_det_ne_zero (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n)
    {lam : ℚ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) : (G.discMMatrix σ ρ lam).det ≠ 0 := by
  intro hdet
  obtain ⟨x, hx0, hMx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have h1 := G.discMMatrix_nonneg_of_mulVec_nonneg hlam0 hlam1 (x := x)
    (fun u => by rw [hMx]; simp)
  have h2 := G.discMMatrix_nonneg_of_mulVec_nonneg hlam0 hlam1 (x := -x)
    (fun u => by rw [Matrix.mulVec_neg, hMx]; simp)
  apply hx0
  funext u
  change x u = 0
  have ha := h1 u; have hb : 0 ≤ -x u := h2 u; linarith

private noncomputable def discVal (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n) (lam : ℚ) :
    Fin G.n → ℚ :=
  (G.discMMatrix σ ρ lam)⁻¹ *ᵥ G.discRhs σ ρ lam

private theorem discVal_mem_Icc {G : SimpleStochasticGame} {σ ρ : Fin G.n → Fin G.n}
    {lam : ℚ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (u : Fin G.n) :
    0 ≤ G.discVal σ ρ lam u ∧ G.discVal σ ρ lam u ≤ 1 := by
  have hdet := G.discMMatrix_det_ne_zero σ ρ hlam0 hlam1
  obtain ⟨hA, hsum⟩ := G.chainMatrix_isHalfAvgAbsorbing σ ρ
  have hmul : G.discMMatrix σ ρ lam *ᵥ G.discVal σ ρ lam = G.discRhs σ ρ lam := by
    rw [discVal, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  have hlow : ∀ i, 0 ≤ G.discVal σ ρ lam i :=
    G.discMMatrix_nonneg_of_mulVec_nonneg hlam0 hlam1 fun i => by
      rw [hmul]; unfold discRhs
      split_ifs
      · norm_num
      · exact mul_nonneg hlam0 (by exact_mod_cast G.chainRhs_nonneg σ ρ i)
  have hM1 : ∀ i, (G.discMMatrix σ ρ lam *ᵥ fun _ : Fin G.n => (1 : ℚ)) i =
      2 - lam * ∑ j : Fin G.n, (G.chainMatrix σ ρ i j : ℚ) := by
    intro i
    simp only [discMMatrix, mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.map_apply, smul_eq_mul, Finset.sum_sub_distrib,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Finset.mul_sum]
  have hhi : ∀ i, 0 ≤ ((fun _ : Fin G.n => (1 : ℚ)) - G.discVal σ ρ lam) i :=
    G.discMMatrix_nonneg_of_mulVec_nonneg hlam0 hlam1 fun i => by
      rw [Matrix.mulVec_sub, Pi.sub_apply, hmul, hM1 i]
      unfold discRhs
      split_ifs with ht1
      · have h0 : ∀ j, G.chainMatrix σ ρ i j = 0 := fun j => by simp [chainMatrix, ht1]
        simp [h0]
      · have hQ : ∑ j : Fin G.n, (G.chainMatrix σ ρ i j : ℚ) + (G.chainRhs σ ρ i : ℚ) ≤ 2 := by
          exact_mod_cast hsum i
        have hsum_nn : 0 ≤ ∑ j : Fin G.n, (G.chainMatrix σ ρ i j : ℚ) + (G.chainRhs σ ρ i : ℚ) :=
          add_nonneg (Finset.sum_nonneg fun j _ => by exact_mod_cast hA.1 i j)
            (by exact_mod_cast G.chainRhs_nonneg σ ρ i)
        nlinarith
  have hi' := hhi u; simp only [Pi.sub_apply] at hi'
  exact ⟨hlow u, by linarith⟩

private theorem discVal_eq_zero_of_notMem {G : SimpleStochasticGame} {σ ρ : Fin G.n → Fin G.n}
    {lam : ℚ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) {u : Fin G.n} (hu : u ∉ G.chainReach1 σ ρ) :
    G.discVal σ ρ lam u = 0 := by
  have hdet := G.discMMatrix_det_ne_zero σ ρ hlam0 hlam1
  have hmul : G.discMMatrix σ ρ lam *ᵥ G.discVal σ ρ lam = G.discRhs σ ρ lam := by
    rw [discVal, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  have hu_row := congrFun hmul u
  have hne1 : G.vtype u ≠ .sink1 := fun h => hu (G.sink1_mem_chainReach1 σ ρ h)
  have hA0 : ∀ v, G.chainMatrix σ ρ u v = 0 := fun v => by simp [chainMatrix, hu]
  have hb0 : G.discRhs σ ρ lam u = 0 := by simp [discRhs, chainRhs, hu, hne1]
  simp only [discMMatrix, mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.map_apply, smul_eq_mul, hA0, hb0, Int.cast_zero, mul_zero, sub_zero, mul_ite, mul_one,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hu_row
  linarith

private theorem discVal_sink1 {G : SimpleStochasticGame} {σ ρ : Fin G.n → Fin G.n}
    {lam : ℚ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) {u : Fin G.n} (hu : G.vtype u = .sink1) :
    G.discVal σ ρ lam u = 1 := by
  have hdet := G.discMMatrix_det_ne_zero σ ρ hlam0 hlam1
  have hmul : G.discMMatrix σ ρ lam *ᵥ G.discVal σ ρ lam = G.discRhs σ ρ lam := by
    rw [discVal, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  have hu_row := congrFun hmul u
  have hA0 : ∀ v, G.chainMatrix σ ρ u v = 0 := fun v => by simp [chainMatrix, hu]
  have hb2 : G.discRhs σ ρ lam u = 2 := by simp [discRhs, hu]
  simp only [discMMatrix, mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.map_apply, smul_eq_mul, hA0, hb2, Int.cast_zero, mul_zero, sub_zero, mul_ite, mul_one,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hu_row
  linarith

private theorem discVal_evalStep (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n)
    {lam : ℚ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (u : Fin G.n) :
    G.discVal σ ρ lam u =
      match G.vtype u with
      | .sink0 => 0
      | .sink1 => 1
      | .max => lam * G.discVal σ ρ lam (σ u)
      | .min => lam * G.discVal σ ρ lam (ρ u)
      | .avg =>
        lam * ((G.discVal σ ρ lam (G.avgLeft u) + G.discVal σ ρ lam (G.avgRight u)) / 2) := by
  by_cases hR : u ∈ G.chainReach1 σ ρ
  · by_cases ht1 : G.vtype u = .sink1
    · rw [G.discVal_sink1 hlam0 hlam1 ht1]; simp [ht1]
    · have hdet := G.discMMatrix_det_ne_zero σ ρ hlam0 hlam1
      have hmul : G.discMMatrix σ ρ lam *ᵥ G.discVal σ ρ lam = G.discRhs σ ρ lam := by
        rw [discVal, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
      have hu_row := congrFun hmul u
      have h2x : (G.discMMatrix σ ρ lam *ᵥ G.discVal σ ρ lam) u =
          2 * G.discVal σ ρ lam u -
            lam * ∑ v : Fin G.n, (G.chainMatrix σ ρ u v : ℚ) * G.discVal σ ρ lam v := by
        simp only [discMMatrix, mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, Matrix.map_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
          mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte, Finset.mul_sum, mul_assoc]
      have htot := G.sum_chainMatrix_add_rhs_eq σ ρ
        (fun _ hw => G.discVal_eq_zero_of_notMem hlam0 hlam1 hw)
        (fun _ hw => G.discVal_sink1 hlam0 hlam1 hw) hR ht1
      have hrhs : G.discRhs σ ρ lam u = lam * (G.chainRhs σ ρ u : ℚ) := by
        simp [discRhs, ht1]
      have hlam_eq : G.discVal σ ρ lam u = lam * G.evalStep σ ρ (G.discVal σ ρ lam) u := by
        have hscaled := congrArg (lam * ·) htot
        linarith
      rw [hlam_eq]
      cases ht : G.vtype u with
      | sink0 => exact absurd hR (G.sink0_notMem_chainReach1 σ ρ ht)
      | sink1 => exact absurd ht ht1
      | max | min | avg => simp [evalStep, ht]
  · have hfix := G.chainReachStep_chainReach1 σ ρ
    have hnot : u ∉ G.chainReachStep σ ρ (G.chainReach1 σ ρ) := by rwa [hfix]
    rw [mem_chainReachStep_iff, not_or] at hnot
    have hnot2 := hnot.2
    rw [G.discVal_eq_zero_of_notMem hlam0 hlam1 hR]
    cases ht : G.vtype u with
    | sink0 => rfl
    | sink1 => simp [ht] at hnot2
    | max =>
      simp only [ht] at hnot2
      simp [G.discVal_eq_zero_of_notMem hlam0 hlam1 hnot2]
    | min =>
      simp only [ht] at hnot2
      simp [G.discVal_eq_zero_of_notMem hlam0 hlam1 hnot2]
    | avg =>
      simp only [ht, not_or] at hnot2
      simp [G.discVal_eq_zero_of_notMem hlam0 hlam1 hnot2.1,
        G.discVal_eq_zero_of_notMem hlam0 hlam1 hnot2.2]

/-- Algebraic `λ → 1⁻` error bound: `0 ≤ chainVal G σ ρ u - discVal G σ ρ lam u ≤ (1 - lam) * C`. -/
private theorem chainVal_sub_discVal_bound (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n) :
    ∃ C : ℚ, 0 ≤ C ∧ ∀ lam : ℚ, 0 ≤ lam → lam < 1 → ∀ u : Fin G.n,
      0 ≤ G.chainVal σ ρ u - G.discVal σ ρ lam u ∧
        G.chainVal σ ρ u - G.discVal σ ρ lam u ≤ (1 - lam) * C := by
  obtain ⟨hA, _⟩ := G.chainMatrix_isHalfAvgAbsorbing σ ρ
  let M₁ := halfAvgMMatrixQ (G.chainMatrix σ ρ)
  let C : ℚ := 4 * ∑ u : Fin G.n, ∑ v : Fin G.n, M₁⁻¹ u v
  have hInv_nn : ∀ u v, 0 ≤ M₁⁻¹ u v := fun u v => hA.inv_apply_nonneg u v
  refine ⟨C, mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hInv_nn u v), ?_⟩
  intro lam hlam0 hlam1 u
  have hdet₁ := hA.det_ne_zero_rat
  have hdet_lam := G.discMMatrix_det_ne_zero σ ρ hlam0 hlam1
  have hMx₁ : M₁ *ᵥ G.chainVal σ ρ = fun i => (G.chainRhs σ ρ i : ℚ) := by
    rw [chainVal, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet₁), Matrix.one_mulVec]
  have hMx_lam : G.discMMatrix σ ρ lam *ᵥ G.discVal σ ρ lam = G.discRhs σ ρ lam := by
    rw [discVal, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_lam), Matrix.one_mulVec]
  -- Compute `M₁ *ᵥ (chainVal - discVal)`.
  let diff := G.chainVal σ ρ - G.discVal σ ρ lam
  have hMdiff : ∀ i, (M₁ *ᵥ diff) i =
      ((G.chainRhs σ ρ i : ℚ) - G.discRhs σ ρ lam i) +
        (1 - lam) * ∑ j : Fin G.n, (G.chainMatrix σ ρ i j : ℚ) * G.discVal σ ρ lam j := by
    intro i
    have h1 := congrFun hMx₁ i
    have h2 := congrFun hMx_lam i
    have hsub : (M₁ *ᵥ diff) i = (M₁ *ᵥ G.chainVal σ ρ) i - (M₁ *ᵥ G.discVal σ ρ lam) i := by
      simp [diff, Matrix.mulVec_sub]
    have hM1_x : (M₁ *ᵥ G.discVal σ ρ lam) i =
        2 * G.discVal σ ρ lam i -
          ∑ j : Fin G.n, (G.chainMatrix σ ρ i j : ℚ) * G.discVal σ ρ lam j := by
      simp only [M₁, mulVec, dotProduct, IsHalfAvgAbsorbing.halfAvgMMatrixQ_apply, sub_mul,
        Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hMl_x : (G.discMMatrix σ ρ lam *ᵥ G.discVal σ ρ lam) i =
        2 * G.discVal σ ρ lam i -
          lam * ∑ j : Fin G.n, (G.chainMatrix σ ρ i j : ℚ) * G.discVal σ ρ lam j := by
      simp only [discMMatrix, mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.map_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
        mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, Finset.mul_sum, mul_assoc]
    rw [hsub, h1, hM1_x]
    rw [hMl_x] at h2
    linarith
  have hMdiff_bounds : ∀ i, 0 ≤ (M₁ *ᵥ diff) i ∧ (M₁ *ᵥ diff) i ≤ 4 * (1 - lam) := by
    intro i
    rw [hMdiff i]
    have hrhs_diff : 0 ≤ (G.chainRhs σ ρ i : ℚ) - G.discRhs σ ρ lam i ∧
        (G.chainRhs σ ρ i : ℚ) - G.discRhs σ ρ lam i ≤ 2 * (1 - lam) := by
      unfold discRhs
      split_ifs with ht1
      · simp [chainRhs, ht1]; linarith
      · have hnn : (0 : ℚ) ≤ (G.chainRhs σ ρ i : ℚ) := by
          exact_mod_cast G.chainRhs_nonneg σ ρ i
        have hle2 : (G.chainRhs σ ρ i : ℚ) ≤ 2 := by
          have := (G.chainMatrix_isHalfAvgAbsorbing σ ρ).2 i
          have hA_nn : 0 ≤ ∑ j : Fin G.n, G.chainMatrix σ ρ i j :=
            Finset.sum_nonneg fun j _ => hA.1 i j
          have : G.chainRhs σ ρ i ≤ 2 := by linarith
          exact_mod_cast this
        constructor <;> nlinarith
    have hAx_nn : 0 ≤ ∑ j : Fin G.n, (G.chainMatrix σ ρ i j : ℚ) * G.discVal σ ρ lam j :=
      Finset.sum_nonneg fun j _ =>
        mul_nonneg (by exact_mod_cast hA.1 i j) (G.discVal_mem_Icc hlam0 hlam1 j).1
    have hAx_le : ∑ j : Fin G.n, (G.chainMatrix σ ρ i j : ℚ) * G.discVal σ ρ lam j ≤ 2 := by
      calc ∑ j : Fin G.n, (G.chainMatrix σ ρ i j : ℚ) * G.discVal σ ρ lam j
          ≤ ∑ j : Fin G.n, (G.chainMatrix σ ρ i j : ℚ) * 1 :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (G.discVal_mem_Icc hlam0 hlam1 j).2
                (by exact_mod_cast hA.1 i j)
        _ = ∑ j : Fin G.n, (G.chainMatrix σ ρ i j : ℚ) := by simp
        _ ≤ 2 := by exact_mod_cast hA.2.1 i
    constructor <;> nlinarith
  have hdiff_eq : diff = M₁⁻¹ *ᵥ (M₁ *ᵥ diff) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet₁),
      Matrix.one_mulVec]
  have hlow : 0 ≤ diff u := hA.nonneg_of_mulVec_nonneg (fun i => (hMdiff_bounds i).1) u
  have hhi : diff u ≤ (1 - lam) * C := by
    rw [hdiff_eq]
    simp only [mulVec, dotProduct]
    calc ∑ v : Fin G.n, M₁⁻¹ u v * (M₁ *ᵥ diff) v
        ≤ ∑ v : Fin G.n, M₁⁻¹ u v * (4 * (1 - lam)) :=
          Finset.sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_left (hMdiff_bounds v).2 (hInv_nn u v)
      _ = (1 - lam) * (4 * ∑ v : Fin G.n, M₁⁻¹ u v) := by rw [← Finset.sum_mul]; ring
      _ ≤ (1 - lam) * C := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          dsimp only [C]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hInv_nn i j)
            (Finset.mem_univ u)
  exact ⟨hlow, hhi⟩

/-- Discounted comparison lemma: if `x` is `lam`-subharmonic/superharmonic under `(σ, ρ)`,
it compares globally with `discVal G σ ρ lam`. -/
private theorem discVal_le_of_super {G : SimpleStochasticGame} {σ ρ : Fin G.n → Fin G.n}
    {lam : ℚ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) {v : Fin G.n → ℚ}
    (hv : ∀ u, match G.vtype u with
      | .sink0 => 0 ≤ v u
      | .sink1 => 1 ≤ v u
      | .max => lam * v (σ u) ≤ v u
      | .min => lam * v (ρ u) ≤ v u
      | .avg => lam * ((v (G.avgLeft u) + v (G.avgRight u)) / 2) ≤ v u) :
    ∀ u, G.discVal σ ρ lam u ≤ v u := by
  by_contra hnot
  push Not at hnot
  obtain ⟨u₀, hu₀⟩ := hnot
  have hne : (Finset.univ : Finset (Fin G.n)).Nonempty := ⟨u₀, Finset.mem_univ u₀⟩
  set M : ℚ := Finset.univ.sup' hne fun u => G.discVal σ ρ lam u - v u
  have hMpos : 0 < M := lt_of_lt_of_le (by linarith)
    (Finset.le_sup' (fun u => G.discVal σ ρ lam u - v u) (Finset.mem_univ u₀))
  obtain ⟨u, _, hu_eq⟩ := Finset.exists_mem_eq_sup' hne fun u => G.discVal σ ρ lam u - v u
  have hle : ∀ w, G.discVal σ ρ lam w - v w ≤ M := fun w =>
    Finset.le_sup' (fun x => G.discVal σ ρ lam x - v x) (Finset.mem_univ w)
  have hdu := G.discVal_evalStep σ ρ hlam0 hlam1 u
  have hvu := hv u
  cases ht : G.vtype u <;> simp only [ht] at hdu hvu
  · linarith
  · linarith
  · have := hle (σ u); nlinarith
  · have := hle (ρ u); nlinarith
  · have hl := hle (G.avgLeft u); have hr := hle (G.avgRight u)
    have havg : (G.discVal σ ρ lam (G.avgLeft u) + G.discVal σ ρ lam (G.avgRight u)) / 2 -
        (v (G.avgLeft u) + v (G.avgRight u)) / 2 ≤ M := by linarith
    have hml := mul_le_mul_of_nonneg_left havg hlam0
    rw [mul_sub] at hml
    have hMle : G.discVal σ ρ lam u - v u ≤ lam * M := by
      rw [hdu]; exact (sub_le_sub_left hvu _).trans hml
    have hltM : lam * M < M := by nlinarith
    linarith

private theorem le_discVal_of_sub {G : SimpleStochasticGame} {σ ρ : Fin G.n → Fin G.n}
    {lam : ℚ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) {v : Fin G.n → ℚ}
    (hv : ∀ u, match G.vtype u with
      | .sink0 => v u ≤ 0
      | .sink1 => v u ≤ 1
      | .max => v u ≤ lam * v (σ u)
      | .min => v u ≤ lam * v (ρ u)
      | .avg => v u ≤ lam * ((v (G.avgLeft u) + v (G.avgRight u)) / 2)) :
    ∀ u, v u ≤ G.discVal σ ρ lam u := by
  by_contra hnot
  push Not at hnot
  obtain ⟨u₀, hu₀⟩ := hnot
  have hne : (Finset.univ : Finset (Fin G.n)).Nonempty := ⟨u₀, Finset.mem_univ u₀⟩
  set M : ℚ := Finset.univ.sup' hne fun u => v u - G.discVal σ ρ lam u
  have hMpos : 0 < M := lt_of_lt_of_le (by linarith)
    (Finset.le_sup' (fun u => v u - G.discVal σ ρ lam u) (Finset.mem_univ u₀))
  obtain ⟨u, _, hu_eq⟩ := Finset.exists_mem_eq_sup' hne fun u => v u - G.discVal σ ρ lam u
  have hle : ∀ w, v w - G.discVal σ ρ lam w ≤ M := fun w =>
    Finset.le_sup' (fun x => v x - G.discVal σ ρ lam x) (Finset.mem_univ w)
  have hdu := G.discVal_evalStep σ ρ hlam0 hlam1 u
  have hvu := hv u
  cases ht : G.vtype u <;> simp only [ht] at hdu hvu
  · linarith
  · linarith
  · have := hle (σ u); nlinarith
  · have := hle (ρ u); nlinarith
  · have hl := hle (G.avgLeft u); have hr := hle (G.avgRight u)
    have havg : (v (G.avgLeft u) + v (G.avgRight u)) / 2 -
        (G.discVal σ ρ lam (G.avgLeft u) + G.discVal σ ρ lam (G.avgRight u)) / 2 ≤ M := by linarith
    have hml := mul_le_mul_of_nonneg_left havg hlam0
    rw [mul_sub] at hml
    have hMle : v u - G.discVal σ ρ lam u ≤ lam * M := by
      rw [hdu]; exact (sub_le_sub_right hvu _).trans hml
    have hltM : lam * M < M := by nlinarith
    linarith

private def excessEdges (G : SimpleStochasticGame) : ℕ :=
  ∑ u : Fin G.n,
    if G.vtype u = .max ∨ G.vtype u = .min then (G.adj u).length - 1 else 0

private def replaceAdj (G : SimpleStochasticGame) (u₀ : Fin G.n) (l : List (Fin G.n))
    (hl : l ≠ []) (hnotavg : G.vtype u₀ ≠ .avg) : SimpleStochasticGame where
  n := G.n
  vtype := G.vtype
  adj := fun u => if u = u₀ then l else G.adj u
  avgLeft := G.avgLeft
  avgRight := G.avgRight
  adj_ne_nil := fun u => by by_cases h : u = u₀ <;> simp [h, hl, G.adj_ne_nil]
  avg_adj := fun u hu => by
    have hne : u ≠ u₀ := fun heq => hnotavg (heq ▸ hu)
    simp [hne, G.avg_adj u hu]

private theorem replaceAdj_adj_self (G : SimpleStochasticGame) (u₀ : Fin G.n) (l : List (Fin G.n))
    (hl : l ≠ []) (hnotavg : G.vtype u₀ ≠ .avg) :
    (G.replaceAdj u₀ l hl hnotavg).adj u₀ = l := by
  simp [replaceAdj]

private theorem replaceAdj_excessEdges_lt (G : SimpleStochasticGame) (u₀ : Fin G.n)
    (l : List (Fin G.n)) (hl : l ≠ []) (hnotavg : G.vtype u₀ ≠ .avg)
    (htype₀ : G.vtype u₀ = .max ∨ G.vtype u₀ = .min) (hlen : l.length < (G.adj u₀).length) :
    (G.replaceAdj u₀ l hl hnotavg).excessEdges < G.excessEdges := by
  unfold excessEdges
  refine Finset.sum_lt_sum (fun (u : Fin G.n) _ => ?_) ⟨u₀, Finset.mem_univ u₀, ?_⟩
  · change (if G.vtype u = .max ∨ G.vtype u = .min then
        (if u = u₀ then l else G.adj u).length - 1 else 0) ≤ _
    by_cases h : u = u₀
    · subst h; simp only [htype₀, ↓reduceIte]; omega
    · rw [ite_eq_right h]
  · change (if G.vtype u₀ = .max ∨ G.vtype u₀ = .min then
        (if u₀ = u₀ then l else G.adj u₀).length - 1 else 0) < _
    simp only [htype₀, ↓reduceIte]
    have : 1 ≤ l.length := List.length_pos_of_ne_nil hl
    omega

/-- **Positional determinacy for every discounted `λ`-SSG (`0 < λ < 1`)**, proved by induction on
`excessEdges G`. -/
private theorem exists_disc_saddle (G : SimpleStochasticGame) {lam : ℚ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    ∃ σ ρ, G.IsMaxStrategy σ ∧ G.IsMinStrategy ρ ∧
      (∀ ρ', G.IsMinStrategy ρ' → ∀ u, G.discVal σ ρ lam u ≤ G.discVal σ ρ' lam u) ∧
      (∀ σ', G.IsMaxStrategy σ' → ∀ u, G.discVal σ' ρ lam u ≤ G.discVal σ ρ lam u) := by
  suffices ∀ k (G : SimpleStochasticGame), G.excessEdges = k →
      ∃ σ ρ, G.IsMaxStrategy σ ∧ G.IsMinStrategy ρ ∧
        (∀ ρ', G.IsMinStrategy ρ' → ∀ u, G.discVal σ ρ lam u ≤ G.discVal σ ρ' lam u) ∧
        (∀ σ', G.IsMaxStrategy σ' → ∀ u, G.discVal σ' ρ lam u ≤ G.discVal σ ρ lam u) by
    exact this G.excessEdges G rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro G hk
    by_cases hctrl : ∃ u₀ : Fin G.n, (G.vtype u₀ = .max ∨ G.vtype u₀ = .min) ∧ 2 ≤ (G.adj u₀).length
    · obtain ⟨u₀, htype₀, hlen₀⟩ := hctrl
      have hnotavg : G.vtype u₀ ≠ .avg := by rcases htype₀ with h | h <;> simp [h]
      cases hadj : G.adj u₀ with
      | nil => simp [hadj] at hlen₀
      | cons w ws =>
        have hws_ne : ws ≠ [] := by intro h; simp [hadj, h] at hlen₀
        let G₁ := G.replaceAdj u₀ [w] (List.cons_ne_nil _ _) hnotavg
        let G₂ := G.replaceAdj u₀ ws hws_ne hnotavg
        have hG₁_self : G₁.adj u₀ = [w] := G.replaceAdj_adj_self u₀ [w] _ hnotavg
        have hG₁_ne : ∀ {u : Fin G.n}, u ≠ u₀ → G₁.adj u = G.adj u := fun h => by
          simp [G₁, replaceAdj, h]
        have hG₂_self : G₂.adj u₀ = ws := G.replaceAdj_adj_self u₀ ws _ hnotavg
        have hG₂_ne : ∀ {u : Fin G.n}, u ≠ u₀ → G₂.adj u = G.adj u := fun h => by
          simp [G₂, replaceAdj, h]
        have hex₁ : G₁.excessEdges < k := hk ▸ G.replaceAdj_excessEdges_lt u₀ [w] _ hnotavg htype₀
          (by rw [hadj]; simp [List.length_pos_of_ne_nil hws_ne])
        have hex₂ : G₂.excessEdges < k := hk ▸ G.replaceAdj_excessEdges_lt u₀ ws _ hnotavg htype₀
          (by rw [hadj]; simp)
        obtain ⟨(σ₁ : Fin G.n → Fin G.n), (ρ₁ : Fin G.n → Fin G.n), hσ₁, hρ₁, hmin₁, hmax₁⟩ :=
          ih G₁.excessEdges hex₁ G₁ rfl
        obtain ⟨(σ₂ : Fin G.n → Fin G.n), (ρ₂ : Fin G.n → Fin G.n), hσ₂, hρ₂, hmin₂, hmax₂⟩ :=
          ih G₂.excessEdges hex₂ G₂ rfl
        change ∀ ρ', G₁.IsMinStrategy ρ' → ∀ u,
          G.discVal σ₁ ρ₁ lam u ≤ G.discVal σ₁ ρ' lam u at hmin₁
        change ∀ σ', G₁.IsMaxStrategy σ' → ∀ u,
          G.discVal σ' ρ₁ lam u ≤ G.discVal σ₁ ρ₁ lam u at hmax₁
        change ∀ ρ', G₂.IsMinStrategy ρ' → ∀ u,
          G.discVal σ₂ ρ₂ lam u ≤ G.discVal σ₂ ρ' lam u at hmin₂
        change ∀ σ', G₂.IsMaxStrategy σ' → ∀ u,
          G.discVal σ' ρ₂ lam u ≤ G.discVal σ₂ ρ₂ lam u at hmax₂
        let v₁ := G.discVal σ₁ ρ₁ lam
        let v₂ := G.discVal σ₂ ρ₂ lam
        have hbell_max : ∀ (H : SimpleStochasticGame) (σ ρ : Fin H.n → Fin H.n),
            H.IsMaxStrategy σ → H.IsMinStrategy ρ →
            (∀ σ', H.IsMaxStrategy σ' → ∀ u, H.discVal σ' ρ lam u ≤ H.discVal σ ρ lam u) →
            ∀ u, H.vtype u = .max → ∀ b ∈ H.adj u,
              lam * H.discVal σ ρ lam b ≤ H.discVal σ ρ lam u := by
          intro H σ ρ hσ hρ hmax u htu b hb
          let σ' := Function.update σ u b
          have hσ' : H.IsMaxStrategy σ' := fun x htx => by
            by_cases hx : x = u
            · subst hx; simpa [σ'] using hb
            · simpa [σ', hx] using hσ x htx
          by_contra hlt; push Not at hlt
          have hsub : ∀ x, H.discVal σ ρ lam x ≤ H.discVal σ' ρ lam x :=
            H.le_discVal_of_sub hlam0 hlam1 fun x => by
              have hx := H.discVal_evalStep σ ρ hlam0 hlam1 x
              by_cases hxu : x = u
              · subst hxu; simp only [htu, σ', Function.update_self] at hx ⊢; linarith
              · have hupd : σ' x = σ x := Function.update_of_ne hxu b σ
                cases htx : H.vtype x with
                | sink0 => simp only [htx] at hx; exact hx.le
                | sink1 => simp only [htx] at hx; exact hx.le
                | max => simp only [htx] at hx; rw [hupd]; exact hx.le
                | min => simp only [htx] at hx; exact hx.le
                | avg => simp only [htx] at hx; exact hx.le
          have hstep := H.discVal_evalStep σ' ρ hlam0 hlam1 u
          simp only [htu, σ', Function.update_self] at hstep
          have hge : lam * H.discVal σ ρ lam b ≤ lam * H.discVal σ' ρ lam b :=
            mul_le_mul_of_nonneg_left (hsub b) hlam0
          have hle := hmax σ' hσ' u
          linarith
        have hbell_min : ∀ (H : SimpleStochasticGame) (σ ρ : Fin H.n → Fin H.n),
            H.IsMaxStrategy σ → H.IsMinStrategy ρ →
            (∀ ρ', H.IsMinStrategy ρ' → ∀ u, H.discVal σ ρ lam u ≤ H.discVal σ ρ' lam u) →
            ∀ u, H.vtype u = .min → ∀ b ∈ H.adj u,
              H.discVal σ ρ lam u ≤ lam * H.discVal σ ρ lam b := by
          intro H σ ρ hσ hρ hmin u htu b hb
          let ρ' := Function.update ρ u b
          have hρ' : H.IsMinStrategy ρ' := fun x htx => by
            by_cases hx : x = u
            · subst hx; simpa [ρ'] using hb
            · simpa [ρ', hx] using hρ x htx
          by_contra hlt; push Not at hlt
          have hsup : ∀ x, H.discVal σ ρ' lam x ≤ H.discVal σ ρ lam x :=
            H.discVal_le_of_super hlam0 hlam1 fun x => by
              have hx := H.discVal_evalStep σ ρ hlam0 hlam1 x
              by_cases hxu : x = u
              · subst hxu; simp only [htu, ρ', Function.update_self] at hx ⊢; linarith
              · have hupd : ρ' x = ρ x := Function.update_of_ne hxu b ρ
                cases htx : H.vtype x with
                | sink0 => simp only [htx] at hx; exact hx.ge
                | sink1 => simp only [htx] at hx; exact hx.ge
                | max => simp only [htx] at hx; exact hx.ge
                | min => simp only [htx] at hx; rw [hupd]; exact hx.ge
                | avg => simp only [htx] at hx; exact hx.ge
          have hstep := H.discVal_evalStep σ ρ' hlam0 hlam1 u
          simp only [htu, ρ', Function.update_self] at hstep
          have hle_b : lam * H.discVal σ ρ' lam b ≤ lam * H.discVal σ ρ lam b :=
            mul_le_mul_of_nonneg_left (hsup b) hlam0
          have hle := hmin ρ' hρ' u
          linarith
        have hsub1 : ∀ x ∈ [w], x ∈ G.adj u₀ := fun x hx => by
          rw [List.mem_singleton] at hx; rw [hx, hadj]; exact List.mem_cons_self
        have hsub2 : ∀ x ∈ ws, x ∈ G.adj u₀ := fun x hx => by
          rw [hadj]; exact List.mem_cons_of_mem w hx
        have hcov12 : ∀ x ∈ G.adj u₀, x ∈ [w] ∨ x ∈ ws := fun x hx => by
          rw [hadj, List.mem_cons] at hx; simp [hx]
        have hcov21 : ∀ x ∈ G.adj u₀, x ∈ ws ∨ x ∈ [w] := fun x hx => (hcov12 x hx).symm
        rcases htype₀ with hmax₀ | hmin₀
        · -- Case 1: `u₀` is a `max` vertex.
          have hmax_pick : ∀ {A B : List (Fin G.n)} (hA : A ≠ []) (hB : B ≠ [])
              (_ : ∀ x ∈ A, x ∈ G.adj u₀) (_ : ∀ x ∈ G.adj u₀, x ∈ A ∨ x ∈ B)
              (σA ρA σB ρB : Fin G.n → Fin G.n),
              (G.replaceAdj u₀ A hA hnotavg).IsMaxStrategy σA →
              (G.replaceAdj u₀ A hA hnotavg).IsMinStrategy ρA →
              (∀ ρ', (G.replaceAdj u₀ A hA hnotavg).IsMinStrategy ρ' → ∀ u,
                G.discVal σA ρA lam u ≤ G.discVal σA ρ' lam u) →
              (∀ σ', (G.replaceAdj u₀ A hA hnotavg).IsMaxStrategy σ' → ∀ u,
                G.discVal σ' ρA lam u ≤ G.discVal σA ρA lam u) →
              (G.replaceAdj u₀ B hB hnotavg).IsMinStrategy ρB →
              (∀ σ', (G.replaceAdj u₀ B hB hnotavg).IsMaxStrategy σ' → ∀ u,
                G.discVal σ' ρB lam u ≤ G.discVal σB ρB lam u) →
              G.discVal σB ρB lam u₀ ≤ G.discVal σA ρA lam u₀ →
              ∃ σ ρ, G.IsMaxStrategy σ ∧ G.IsMinStrategy ρ ∧
                (∀ ρ', G.IsMinStrategy ρ' → ∀ u, G.discVal σ ρ lam u ≤ G.discVal σ ρ' lam u) ∧
                (∀ σ', G.IsMaxStrategy σ' → ∀ u, G.discVal σ' ρ lam u ≤ G.discVal σ ρ lam u) := by
            intro A B hA hB hAsub hcov σA ρA σB ρB hσA hρA hminA hmaxA hρB hmaxB hcmp
            let GA := G.replaceAdj u₀ A hA hnotavg
            let GB := G.replaceAdj u₀ B hB hnotavg
            have hGA_self : GA.adj u₀ = A := G.replaceAdj_adj_self u₀ A hA hnotavg
            have hGA_ne : ∀ {u : Fin G.n}, u ≠ u₀ → GA.adj u = G.adj u := fun h => by
              simp [GA, replaceAdj, h]
            have hGB_self : GB.adj u₀ = B := G.replaceAdj_adj_self u₀ B hB hnotavg
            have hGB_ne : ∀ {u : Fin G.n}, u ≠ u₀ → GB.adj u = G.adj u := fun h => by
              simp [GB, replaceAdj, h]
            have hσAG : G.IsMaxStrategy σA := fun u hu => by
              have h1 := hσA u hu
              by_cases h : u = u₀
              · rw [h] at h1 ⊢; rw [hGA_self] at h1; exact hAsub _ h1
              · change σA u ∈ GA.adj u at h1; rwa [hGA_ne h] at h1
            have hρAG : G.IsMinStrategy ρA := fun u hu => by
              have hne : u ≠ u₀ := fun h => by rw [h, hmax₀] at hu; cases hu
              have h1 := hρA u hu; rwa [hGA_ne hne] at h1
            have hρBG : G.IsMinStrategy ρB := fun u hu => by
              have hne : u ≠ u₀ := fun h => by rw [h, hmax₀] at hu; cases hu
              have h2 := hρB u hu; rwa [hGB_ne hne] at h2
            refine ⟨σA, ρA, hσAG, hρAG, fun ρ' hρ' u => hminA ρ' (fun (x : Fin G.n) hx => by
              have hne : x ≠ u₀ := fun h => by
                rw [h] at hx; change G.vtype u₀ = .min at hx; rw [hmax₀] at hx; cases hx
              change ρ' x ∈ GA.adj x; rw [hGA_ne hne]; exact hρ' x hx) u, ?_⟩
            have hB_le : ∀ b ∈ B, lam * G.discVal σA ρA lam b ≤ G.discVal σA ρA lam u₀ := by
              intro b hb; by_contra hlt; push Not at hlt
              let σ' := Function.update σA u₀ b
              have hσ' : GB.IsMaxStrategy σ' := fun (x : Fin G.n) hx => by
                change σ' x ∈ GB.adj x
                by_cases hxu : x = u₀
                · rw [hxu, hGB_self]; change Function.update σA u₀ b u₀ ∈ B
                  rw [Function.update_self]; exact hb
                · rw [hGB_ne hxu]; change Function.update σA u₀ b x ∈ G.adj x
                  rw [Function.update_of_ne hxu]; exact hσAG x hx
              have hsub : ∀ x, G.discVal σA ρA lam x ≤ G.discVal σ' ρB lam x :=
                G.le_discVal_of_sub hlam0 hlam1 fun x => by
                  have hx := G.discVal_evalStep σA ρA hlam0 hlam1 x
                  by_cases hxu : x = u₀
                  · rw [hxu] at hx ⊢
                    have hupd : σ' u₀ = b := Function.update_self u₀ b σA
                    simp only [hmax₀, hupd] at hx ⊢; linarith
                  · have hupd : σ' x = σA x := Function.update_of_ne hxu b σA
                    cases htx : G.vtype x with
                    | sink0 | sink1 | avg => simp only [htx] at hx; exact hx.le
                    | max => simp only [htx] at hx; rw [hupd]; exact hx.le
                    | min =>
                      exact hbell_min GA σA ρA hσA hρA hminA x htx (ρB x)
                        (by rw [hGA_ne hxu]; exact hρBG x htx)
              have hstep := G.discVal_evalStep σ' ρB hlam0 hlam1 u₀
              have hupd : σ' u₀ = b := Function.update_self u₀ b σA
              simp only [hmax₀, hupd] at hstep
              linarith [mul_le_mul_of_nonneg_left (hsub b) hlam0, hmaxB σ' hσ' u₀]
            intro σ' hσ'
            exact G.discVal_le_of_super hlam0 hlam1 fun x => by
              have hx := G.discVal_evalStep σA ρA hlam0 hlam1 x
              cases htx : G.vtype x with
              | sink0 | sink1 | min | avg => simp only [htx] at hx; exact hx.ge
              | max =>
                by_cases hxu : x = u₀
                · rw [hxu] at htx ⊢
                  rcases hcov (σ' u₀) (hσ' u₀ htx) with hA' | hB'
                  · exact hbell_max GA σA ρA hσA hρA hmaxA u₀ htx (σ' u₀)
                      (by rw [hGA_self]; exact hA')
                  · exact hB_le (σ' u₀) hB'
                · exact hbell_max GA σA ρA hσA hρA hmaxA x htx (σ' x)
                    (by rw [hGA_ne hxu]; exact hσ' x htx)
          by_cases hcmp : v₂ u₀ ≤ v₁ u₀
          · exact hmax_pick (List.cons_ne_nil _ _) hws_ne hsub1 hcov12 σ₁ ρ₁ σ₂ ρ₂
              hσ₁ hρ₁ hmin₁ hmax₁ hρ₂ hmax₂ hcmp
          · exact hmax_pick hws_ne (List.cons_ne_nil _ _) hsub2 hcov21 σ₂ ρ₂ σ₁ ρ₁
              hσ₂ hρ₂ hmin₂ hmax₂ hρ₁ hmax₁ (le_of_not_ge hcmp)
        · -- Case 2: `u₀` is a `min` vertex (completely symmetric for `lam < 1`).
          have hmin_pick : ∀ {A B : List (Fin G.n)} (hA : A ≠ []) (hB : B ≠ [])
              (_ : ∀ x ∈ A, x ∈ G.adj u₀) (_ : ∀ x ∈ G.adj u₀, x ∈ A ∨ x ∈ B)
              (σA ρA σB ρB : Fin G.n → Fin G.n),
              (G.replaceAdj u₀ A hA hnotavg).IsMaxStrategy σA →
              (G.replaceAdj u₀ A hA hnotavg).IsMinStrategy ρA →
              (∀ ρ', (G.replaceAdj u₀ A hA hnotavg).IsMinStrategy ρ' → ∀ u,
                G.discVal σA ρA lam u ≤ G.discVal σA ρ' lam u) →
              (∀ σ', (G.replaceAdj u₀ A hA hnotavg).IsMaxStrategy σ' → ∀ u,
                G.discVal σ' ρA lam u ≤ G.discVal σA ρA lam u) →
              (G.replaceAdj u₀ B hB hnotavg).IsMaxStrategy σB →
              (∀ ρ', (G.replaceAdj u₀ B hB hnotavg).IsMinStrategy ρ' → ∀ u,
                G.discVal σB ρB lam u ≤ G.discVal σB ρ' lam u) →
              G.discVal σA ρA lam u₀ ≤ G.discVal σB ρB lam u₀ →
              ∃ σ ρ, G.IsMaxStrategy σ ∧ G.IsMinStrategy ρ ∧
                (∀ ρ', G.IsMinStrategy ρ' → ∀ u, G.discVal σ ρ lam u ≤ G.discVal σ ρ' lam u) ∧
                (∀ σ', G.IsMaxStrategy σ' → ∀ u, G.discVal σ' ρ lam u ≤ G.discVal σ ρ lam u) := by
            intro A B hA hB hAsub hcov σA ρA σB ρB hσA hρA hminA hmaxA hσB hminB hcmp
            let GA := G.replaceAdj u₀ A hA hnotavg
            let GB := G.replaceAdj u₀ B hB hnotavg
            have hGA_self : GA.adj u₀ = A := G.replaceAdj_adj_self u₀ A hA hnotavg
            have hGA_ne : ∀ {u : Fin G.n}, u ≠ u₀ → GA.adj u = G.adj u := fun h => by
              simp [GA, replaceAdj, h]
            have hGB_self : GB.adj u₀ = B := G.replaceAdj_adj_self u₀ B hB hnotavg
            have hGB_ne : ∀ {u : Fin G.n}, u ≠ u₀ → GB.adj u = G.adj u := fun h => by
              simp [GB, replaceAdj, h]
            have hρAG : G.IsMinStrategy ρA := fun u hu => by
              have h1 := hρA u hu
              by_cases h : u = u₀
              · rw [h] at h1 ⊢; rw [hGA_self] at h1; exact hAsub _ h1
              · change ρA u ∈ GA.adj u at h1; rwa [hGA_ne h] at h1
            have hσAG : G.IsMaxStrategy σA := fun u hu => by
              have hne : u ≠ u₀ := fun h => by rw [h, hmin₀] at hu; cases hu
              have h1 := hσA u hu; rwa [hGA_ne hne] at h1
            have hσBG : G.IsMaxStrategy σB := fun u hu => by
              have hne : u ≠ u₀ := fun h => by rw [h, hmin₀] at hu; cases hu
              have h2 := hσB u hu; rwa [hGB_ne hne] at h2
            refine ⟨σA, ρA, hσAG, hρAG, ?_, fun σ' hσ' u => hmaxA σ' (fun (x : Fin G.n) hx => by
              have hne : x ≠ u₀ := fun h => by
                rw [h] at hx; change G.vtype u₀ = .max at hx; rw [hmin₀] at hx; cases hx
              change σ' x ∈ GA.adj x; rw [hGA_ne hne]; exact hσ' x hx) u⟩
            have hB_ge : ∀ b ∈ B, G.discVal σA ρA lam u₀ ≤ lam * G.discVal σA ρA lam b := by
              intro b hb; by_contra hlt; push Not at hlt
              let ρ' := Function.update ρA u₀ b
              have hρ' : GB.IsMinStrategy ρ' := fun (x : Fin G.n) hx => by
                change ρ' x ∈ GB.adj x
                by_cases hxu : x = u₀
                · rw [hxu, hGB_self]; change Function.update ρA u₀ b u₀ ∈ B
                  rw [Function.update_self]; exact hb
                · rw [hGB_ne hxu]; change Function.update ρA u₀ b x ∈ G.adj x
                  rw [Function.update_of_ne hxu]; exact hρAG x hx
              have hsup : ∀ x, G.discVal σB ρ' lam x ≤ G.discVal σA ρA lam x :=
                G.discVal_le_of_super hlam0 hlam1 fun x => by
                  have hx := G.discVal_evalStep σA ρA hlam0 hlam1 x
                  by_cases hxu : x = u₀
                  · rw [hxu] at hx ⊢
                    have hupd : ρ' u₀ = b := Function.update_self u₀ b ρA
                    simp only [hmin₀, hupd] at hx ⊢; linarith
                  · have hupd : ρ' x = ρA x := Function.update_of_ne hxu b ρA
                    cases htx : G.vtype x with
                    | sink0 | sink1 | avg => simp only [htx] at hx; exact hx.ge
                    | min => simp only [htx] at hx; rw [hupd]; exact hx.ge
                    | max =>
                      exact hbell_max GA σA ρA hσA hρA hmaxA x htx (σB x)
                        (by rw [hGA_ne hxu]; exact hσBG x htx)
              have hstep := G.discVal_evalStep σB ρ' hlam0 hlam1 u₀
              have hupd : ρ' u₀ = b := Function.update_self u₀ b ρA
              simp only [hmin₀, hupd] at hstep
              linarith [mul_le_mul_of_nonneg_left (hsup b) hlam0, hminB ρ' hρ' u₀]
            intro ρ' hρ'
            exact G.le_discVal_of_sub hlam0 hlam1 fun x => by
              have hx := G.discVal_evalStep σA ρA hlam0 hlam1 x
              cases htx : G.vtype x with
              | sink0 | sink1 | max | avg => simp only [htx] at hx; exact hx.le
              | min =>
                by_cases hxu : x = u₀
                · rw [hxu] at htx ⊢
                  rcases hcov (ρ' u₀) (hρ' u₀ htx) with hA' | hB'
                  · exact hbell_min GA σA ρA hσA hρA hminA u₀ htx (ρ' u₀)
                      (by rw [hGA_self]; exact hA')
                  · exact hB_ge (ρ' u₀) hB'
                · exact hbell_min GA σA ρA hσA hρA hminA x htx (ρ' x)
                    (by rw [hGA_ne hxu]; exact hρ' x htx)
          by_cases hcmp : v₁ u₀ ≤ v₂ u₀
          · exact hmin_pick (List.cons_ne_nil _ _) hws_ne hsub1 hcov12 σ₁ ρ₁ σ₂ ρ₂
              hσ₁ hρ₁ hmin₁ hmax₁ hσ₂ hmin₂ hcmp
          · exact hmin_pick hws_ne (List.cons_ne_nil _ _) hsub2 hcov21 σ₂ ρ₂ σ₁ ρ₁
              hσ₂ hρ₂ hmin₂ hmax₂ hσ₁ hmin₁ (le_of_not_ge hcmp)
    · -- Base case: every `max` and `min` vertex has outdegree `1`, so there is a unique strategy!
      push Not at hctrl
      let σ : Fin G.n → Fin G.n := fun u => (G.adj u).head (G.adj_ne_nil u)
      let ρ : Fin G.n → Fin G.n := fun u => (G.adj u).head (G.adj_ne_nil u)
      have huniq : ∀ u, (G.vtype u = .max ∨ G.vtype u = .min) →
          ∀ w ∈ G.adj u, w = (G.adj u).head (G.adj_ne_nil u) := by
        intro u htu w hw
        have hlen := hctrl u htu
        obtain ⟨a, as, hadj⟩ := List.exists_cons_of_ne_nil (G.adj_ne_nil u)
        cases as with
        | nil =>
          simp only [hadj, List.mem_singleton] at hw
          simp only [hadj, List.head_cons]
          exact hw
        | cons b bs =>
          simp [hadj] at hlen
      have hσ : G.IsMaxStrategy σ := fun u _ => List.head_mem (G.adj_ne_nil u)
      have hρ : G.IsMinStrategy ρ := fun u _ => List.head_mem (G.adj_ne_nil u)
      have hdisc_eq : ∀ σ' ρ', G.IsMaxStrategy σ' → G.IsMinStrategy ρ' →
          G.discVal σ' ρ' lam = G.discVal σ ρ lam := by
        intro σ' ρ' hσ' hρ'
        have hr : G.chainReach1 σ' ρ' = G.chainReach1 σ ρ := by
          have hstep : G.chainReachStep σ' ρ' = G.chainReachStep σ ρ := by
            funext S; ext u
            rw [mem_chainReachStep_iff, mem_chainReachStep_iff]
            cases ht : G.vtype u with
            | sink0 | sink1 | avg => rfl
            | max =>
              have h1 : σ' u = σ u := huniq u (Or.inl ht) (σ' u) (hσ' u ht)
              rw [h1]
            | min =>
              have h1 : ρ' u = ρ u := huniq u (Or.inr ht) (ρ' u) (hρ' u ht)
              rw [h1]
          simp [chainReach1, hstep]
        have hmat : G.chainMatrix σ' ρ' = G.chainMatrix σ ρ := by
          ext u v
          simp only [chainMatrix, Matrix.of_apply, hr]
          by_cases hcond : u ∈ G.chainReach1 σ ρ ∧ G.vtype u ≠ .sink1 ∧
              v ∈ G.chainReach1 σ ρ ∧ G.vtype v ≠ .sink1
          · rw [ite_eq_left hcond, ite_eq_left hcond]
            cases ht : G.vtype u with
            | sink0 | sink1 | avg => rfl
            | max =>
              have h1 : σ' u = σ u := huniq u (Or.inl ht) (σ' u) (hσ' u ht)
              rw [h1]
            | min =>
              have h1 : ρ' u = ρ u := huniq u (Or.inr ht) (ρ' u) (hρ' u ht)
              rw [h1]
          · rw [ite_eq_right hcond, ite_eq_right hcond]
        have hrhs : G.chainRhs σ' ρ' = G.chainRhs σ ρ := by
          funext u
          simp only [chainRhs, hr]
          by_cases ht1 : G.vtype u = .sink1
          · rw [ite_eq_left ht1, ite_eq_left ht1]
          · rw [ite_eq_right ht1, ite_eq_right ht1]
            by_cases hR : u ∈ G.chainReach1 σ ρ
            · rw [ite_eq_left hR, ite_eq_left hR]
              cases ht : G.vtype u with
              | sink0 | sink1 | avg => rfl
              | max =>
                have h1 : σ' u = σ u := huniq u (Or.inl ht) (σ' u) (hσ' u ht)
                rw [h1]
              | min =>
                have h1 : ρ' u = ρ u := huniq u (Or.inr ht) (ρ' u) (hρ' u ht)
                rw [h1]
            · rw [ite_eq_right hR, ite_eq_right hR]
        have hdiscRhs : G.discRhs σ' ρ' lam = G.discRhs σ ρ lam :=
          funext fun u => by simp only [discRhs, hrhs]
        rw [discVal, discVal, discMMatrix, discMMatrix, hmat, hdiscRhs]
      refine ⟨σ, ρ, hσ, hρ, fun ρ' hρ' u => by rw [hdisc_eq σ ρ' hσ hρ'],
        fun σ' hσ' u => by rw [hdisc_eq σ' ρ hσ' hρ]⟩

/-- **Positional determinacy of general (possibly non-stopping) Simple Stochastic Games**:
every finite SSG admits a positional saddle-point value `v : Fin G.n → ℚ`. -/
theorem exists_gameValue (G : SimpleStochasticGame) :
    ∃ v : Fin G.n → ℚ, G.IsGameValue v := by
  classical
  -- For each `k : ℕ`, let `lam k := 1 - 1 / (k + 2)` and pick a `lam k`-optimal pair `(σ_k, ρ_k)`.
  let lam : ℕ → ℚ := fun k => 1 - 1 / ((k : ℚ) + 2)
  have hlam : ∀ k : ℕ, 0 ≤ lam k ∧ lam k < 1 := fun k => by
    have hpos : (0 : ℚ) < (k : ℚ) + 2 := by positivity
    have hge2 : (2 : ℚ) ≤ (k : ℚ) + 2 := by linarith [Nat.cast_nonneg (α := ℚ) k]
    have hdiv_le : 1 / ((k : ℚ) + 2) ≤ 1 := by
      rw [div_le_one hpos]; linarith
    have hdiv_pos : (0 : ℚ) < 1 / ((k : ℚ) + 2) := div_pos zero_lt_one hpos
    dsimp [lam]
    exact ⟨by linarith, by linarith⟩
  let stratPair : ℕ → (Fin G.n → Fin G.n) × (Fin G.n → Fin G.n) := fun k =>
    let h := G.exists_disc_saddle (hlam k).1 (hlam k).2
    (Classical.choose h, Classical.choose (Classical.choose_spec h))
  -- By Pigeonhole on finite strategy pairs, one pair `(σ, ρ)` repeats infinitely often.
  have hinf : ∃ p : (Fin G.n → Fin G.n) × (Fin G.n → Fin G.n),
      ∀ N : ℕ, ∃ k ≥ N, stratPair k = p := by
    by_contra hnot
    push Not at hnot
    let bound : (Fin G.n → Fin G.n) × (Fin G.n → Fin G.n) → ℕ :=
      fun p => Classical.choose (hnot p)
    let M : ℕ := Finset.univ.sup bound
    have hlt := Classical.choose_spec (hnot (stratPair M)) M
      (Finset.le_sup (f := bound) (Finset.mem_univ (stratPair M)))
    exact hlt rfl
  obtain ⟨⟨σ, ρ⟩, hfreq⟩ := hinf
  have hspec : ∀ k, stratPair k = (σ, ρ) →
      G.IsMaxStrategy σ ∧ G.IsMinStrategy ρ ∧
      (∀ ρ', G.IsMinStrategy ρ' → ∀ u, G.discVal σ ρ (lam k) u ≤ G.discVal σ ρ' (lam k) u) ∧
      (∀ σ', G.IsMaxStrategy σ' → ∀ u, G.discVal σ' ρ (lam k) u ≤ G.discVal σ ρ (lam k) u) := by
    intro k hk
    have h := G.exists_disc_saddle (hlam k).1 (hlam k).2
    have h1 := Classical.choose_spec (Classical.choose_spec h)
    have hσeq : Classical.choose h = σ := congrArg Prod.fst hk
    have hρeq : Classical.choose (Classical.choose_spec h) = ρ := congrArg Prod.snd hk
    refine ⟨hσeq ▸ h1.1, hρeq ▸ h1.2.1, fun ρ' hρ' u => ?_, fun σ' hσ' u => ?_⟩
    · have hle := h1.2.2.1 ρ' hρ' u
      rw [hρeq, hσeq] at hle
      exact hle
    · have hle := h1.2.2.2 σ' hσ' u
      rw [hρeq, hσeq] at hle
      exact hle
  obtain ⟨k₀, _, hk₀⟩ := hfreq 0
  obtain ⟨hσ, hρ, _, _⟩ := hspec k₀ hk₀
  have hlim : ∀ (σ₁ ρ₁ σ₂ ρ₂ : Fin G.n → Fin G.n) (u : Fin G.n),
      (∀ k, stratPair k = (σ, ρ) →
        G.discVal σ₁ ρ₁ (lam k) u ≤ G.discVal σ₂ ρ₂ (lam k) u) →
      G.chainVal σ₁ ρ₁ u ≤ G.chainVal σ₂ ρ₂ u := by
    intro σ₁ ρ₁ σ₂ ρ₂ u hdisc
    obtain ⟨C₁, hC₁0, hC₁b⟩ := G.chainVal_sub_discVal_bound σ₁ ρ₁
    obtain ⟨_, _, hC₂b⟩ := G.chainVal_sub_discVal_bound σ₂ ρ₂
    by_contra hlt; push Not at hlt
    set δ : ℚ := G.chainVal σ₁ ρ₁ u - G.chainVal σ₂ ρ₂ u
    have hδ : 0 < δ := by linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (C₁ / δ)
    obtain ⟨k, hkN, hk⟩ := hfreq N
    have hopt := hdisc k hk
    have hb1 := (hC₁b (lam k) (hlam k).1 (hlam k).2 u).2
    have hb2 := (hC₂b (lam k) (hlam k).1 (hlam k).2 u).1
    have h1ml : 1 - lam k = 1 / ((k : ℚ) + 2) := by dsimp [lam]; ring
    have hpos : (0 : ℚ) < (k : ℚ) + 2 := by positivity
    have hle : δ ≤ C₁ / ((k : ℚ) + 2) := by rw [← mul_one_div, ← h1ml]; linarith
    have hk_ge : (N : ℚ) ≤ (k : ℚ) := by exact_mod_cast hkN
    have hC_lt : C₁ / ((k : ℚ) + 2) < δ := by
      rw [div_lt_iff₀ hpos]
      have h1 : C₁ < (N : ℚ) * δ := (div_lt_iff₀ hδ).mp hN
      nlinarith
    linarith
  exact ⟨G.chainVal σ ρ, σ, ρ, hσ, hρ,
    fun ρ' hρ' u => hlim σ ρ σ ρ' u fun k hk => (hspec k hk).2.2.1 ρ' hρ' u,
    fun σ' hσ' u => hlim σ' ρ σ ρ u fun k hk => (hspec k hk).2.2.2 σ' hσ' u⟩

/-! ### Bellman optimality of `IsGameValue` -/

private theorem isGameValue_mem_Icc {G : SimpleStochasticGame} {v : Fin G.n → ℚ}
    (hv : G.IsGameValue v) (u : Fin G.n) : 0 ≤ v u ∧ v u ≤ 1 := by
  obtain ⟨σ, ρ, hσ, hρ, hmin, hmax⟩ := hv
  have heq : v u = G.chainVal σ ρ u := le_antisymm (hmin ρ hρ u) (hmax σ hσ u)
  rw [heq]
  exact G.chainVal_mem_Icc σ ρ u

private theorem exists_argmax_diff_pos {n : ℕ} {a b : Fin n → ℚ} (hnot : ¬∀ x, a x ≤ b x) :
    ∃ M : ℚ, 0 < M ∧
      (Finset.univ.filter fun x => a x - b x = M).Nonempty ∧
      ∀ x, a x - b x ≤ M := by
  push Not at hnot
  obtain ⟨x₀, hx₀⟩ := hnot
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨x₀, Finset.mem_univ x₀⟩
  let M : ℚ := Finset.univ.sup' hne fun x => a x - b x
  refine ⟨M, lt_of_lt_of_le (by linarith)
      (Finset.le_sup' (fun x => a x - b x) (Finset.mem_univ x₀)), ?_,
    fun x => Finset.le_sup' (fun t => a t - b t) (Finset.mem_univ x)⟩
  obtain ⟨x₁, _, hx₁⟩ := Finset.exists_mem_eq_sup' hne fun x => a x - b x
  exact ⟨x₁, Finset.mem_filter.mpr ⟨Finset.mem_univ x₁, hx₁.symm⟩⟩

private theorem chainVal_le_of_argmax_step_le {G : SimpleStochasticGame}
    {σ ρ : Fin G.n → Fin G.n} {b : Fin G.n → ℚ}
    (hb0 : ∀ x, 0 ≤ b x) (hb1 : ∀ x, G.vtype x = .sink1 → b x = 1)
    (hstep : ∀ (M : ℚ), 0 < M → (∀ t, G.chainVal σ ρ t - b t ≤ M) →
      ∀ x, G.chainVal σ ρ x - b x = M → G.evalStep σ ρ b x ≤ b x) :
    ∀ x, G.chainVal σ ρ x ≤ b x := by
  by_contra hnot
  obtain ⟨M, hMpos, hSne, hleM⟩ := exists_argmax_diff_pos hnot
  let S : Finset (Fin G.n) := Finset.univ.filter fun x => G.chainVal σ ρ x - b x = M
  have hns : ∀ x ∈ S, G.vtype x ≠ .sink1 := fun x hx ht1 => by
    have hdiff : G.chainVal σ ρ x - b x = M := (Finset.mem_filter.mp hx).2
    rw [G.chainVal_sink1 σ ρ ht1, hb1 x ht1] at hdiff; linarith
  have hclosed : ∀ x ∈ S, match G.vtype x with
      | .sink0 | .sink1 => True
      | .max => σ x ∈ S
      | .min => ρ x ∈ S
      | .avg => G.avgLeft x ∈ S ∧ G.avgRight x ∈ S := fun x hx => by
    have hdiff : G.chainVal σ ρ x - b x = M := (Finset.mem_filter.mp hx).2
    have hax := G.chainVal_evalStep σ ρ x
    have hbx := hstep M hMpos hleM x hdiff
    cases htx : G.vtype x with
    | sink0 | sink1 => trivial
    | max =>
      simp only [evalStep, htx] at hax hbx
      have := hleM (σ x)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
    | min =>
      simp only [evalStep, htx] at hax hbx
      have := hleM (ρ x)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
    | avg =>
      simp only [evalStep, htx] at hax hbx
      have hl := hleM (G.avgLeft x); have hr := hleM (G.avgRight x)
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩⟩
  obtain ⟨x₁, hx₁⟩ := hSne
  have hnotR := G.chainVal_eq_zero_of_closed_avoid_sink1 hns hclosed x₁ hx₁
  have ha0 : G.chainVal σ ρ x₁ = 0 := G.chainVal_eq_zero_of_notMem σ ρ hnotR
  have hdiff : G.chainVal σ ρ x₁ - b x₁ = M := (Finset.mem_filter.mp hx₁).2
  linarith [hb0 x₁]

private theorem isGameValue_bellmanOp {G : SimpleStochasticGame} {v : Fin G.n → ℚ}
    (hv : G.IsGameValue v) : G.bellmanOp v = v := by
  obtain ⟨σ, ρ, hσ, hρ, hmin, hmax⟩ := hv
  have hveq : v = G.chainVal σ ρ := funext fun u => le_antisymm (hmin ρ hρ u) (hmax σ hσ u)
  -- Helper: at `max u`, `v w ≤ v u` for all `w ∈ G.adj u`.
  have hmax_le : ∀ u, G.vtype u = .max → ∀ w ∈ G.adj u, v w ≤ v u := by
    intro u htu w hw
    by_contra hlt; push Not at hlt
    let σ' := Function.update σ u w
    have hσ' : G.IsMaxStrategy σ' := fun x htx => by
      by_cases hx : x = u
      · subst hx; simpa [σ'] using hw
      · simpa [σ', hx] using hσ x htx
    let z := G.chainVal σ' ρ
    have hzu : z u = z w := by
      have := G.chainVal_evalStep σ' ρ u; simpa [evalStep, htu, σ'] using this
    have hvz : ∀ x, v x ≤ z x := by
      rw [hveq]
      refine G.chainVal_le_of_argmax_step_le (fun x => (G.chainVal_mem_Icc σ' ρ x).1)
        (fun x ht1 => G.chainVal_sink1 σ' ρ ht1) fun M _ hleM x hdiff => ?_
      have hne_u : x ≠ u := fun heq => by
        subst heq; rw [← hveq] at hdiff; have := hleM w; rw [← hveq] at this; linarith
      have hzx := G.chainVal_evalStep σ' ρ x
      cases htx : G.vtype x <;>
        simp only [evalStep, htx, σ', Function.update_of_ne hne_u] at hzx ⊢ <;> linarith
    linarith [hmax σ' hσ' u, hvz w]
  -- Dual: at `min u`, `v u ≤ v w` for all `w ∈ G.adj u`.
  have hmin_ge : ∀ u, G.vtype u = .min → ∀ w ∈ G.adj u, v u ≤ v w := by
    intro u htu w hw
    by_contra hlt; push Not at hlt
    let ρ' := Function.update ρ u w
    have hρ' : G.IsMinStrategy ρ' := fun x htx => by
      by_cases hx : x = u
      · subst hx; simpa [ρ'] using hw
      · simpa [ρ', hx] using hρ x htx
    let z := G.chainVal σ ρ'
    have hzu : z u = z w := by
      have := G.chainVal_evalStep σ ρ' u; simpa [evalStep, htu, ρ'] using this
    have hzv : ∀ x, z x ≤ v x := G.chainVal_le_of_argmax_step_le
      (fun x => (G.isGameValue_mem_Icc ⟨σ, ρ, hσ, hρ, hmin, hmax⟩ x).1)
      (fun x ht1 => by rw [hveq]; exact G.chainVal_sink1 σ ρ ht1) fun M _ hleM x hdiff => by
        have hne_u : x ≠ u := fun heq => by subst heq; have := hleM w; linarith
        have hvx := G.chainVal_evalStep σ ρ x; rw [← hveq] at hvx
        cases htx : G.vtype x <;>
          simp only [evalStep, htx, ρ', Function.update_of_ne hne_u] at hvx ⊢ <;> linarith
    linarith [hmin ρ' hρ' u, hzv w]
  funext u
  have hev := G.chainVal_evalStep σ ρ u
  rw [← hveq] at hev
  cases ht : G.vtype u with
  | sink0 => simp only [bellmanOp, evalStep, ht] at hev ⊢; exact hev.symm
  | sink1 => simp only [bellmanOp, evalStep, ht] at hev ⊢; exact hev.symm
  | max =>
    simp only [bellmanOp, evalStep, ht] at hev ⊢
    refine le_antisymm ?_ ?_
    · exact Finset.sup'_le _ _ fun w hw => hmax_le u ht w (List.mem_toFinset.mp hw)
    · rw [hev]; exact Finset.le_sup' v (List.mem_toFinset.mpr (hσ u ht))
  | min =>
    simp only [bellmanOp, evalStep, ht] at hev ⊢
    refine le_antisymm ?_ ?_
    · rw [hev]; exact Finset.inf'_le v (List.mem_toFinset.mpr (hρ u ht))
    · exact Finset.le_inf' _ _ fun w hw => hmin_ge u ht w (List.mem_toFinset.mp hw)
  | avg => simp only [bellmanOp, evalStep, ht] at hev ⊢; exact hev.symm

/-! ### Nested MAX-attractors, LP-free permutation evaluation, and trap-augmented exactness -/

/-- One step of the MAX-attractor operator in the random-cut graph (random and sink vertices are
cut and never added by the step). -/
@[expose] def maxAttrStep (G : SimpleStochasticGame) (S : Finset (Fin G.n)) : Finset (Fin G.n) :=
  Finset.univ.filter fun u =>
    decide (u ∈ S) ||
    match G.vtype u with
    | .sink0 | .sink1 | .avg => false
    | .max => (G.adj u).any fun w => decide (w ∈ S)
    | .min => (G.adj u).all fun w => decide (w ∈ S)

/-- Membership characterization of one MAX-attractor step `maxAttrStep G S`. -/
theorem mem_maxAttrStep_iff (G : SimpleStochasticGame) (S : Finset (Fin G.n))
    (u : Fin G.n) :
    u ∈ G.maxAttrStep S ↔
      u ∈ S ∨
      match G.vtype u with
      | .sink0 | .sink1 | .avg => False
      | .max => ∃ w ∈ G.adj u, w ∈ S
      | .min => ∀ w ∈ G.adj u, w ∈ S := by
  simp only [maxAttrStep, Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true,
    decide_eq_true_eq]
  cases G.vtype u <;> simp

/-- Least fixed point of `maxAttrStep` starting from target set `T` (the MAX-attractor in the
random-cut graph). -/
@[expose] def maxAttr (G : SimpleStochasticGame) (T : Finset (Fin G.n)) : Finset (Fin G.n) :=
  (G.maxAttrStep)^[G.n] T

private theorem maxAttrStep_inc (G : SimpleStochasticGame) (S : Finset (Fin G.n)) :
    S ⊆ G.maxAttrStep S := by
  intro u hu; rw [mem_maxAttrStep_iff]; exact Or.inl hu

private theorem maxAttrStep_mono (G : SimpleStochasticGame) : Monotone G.maxAttrStep := by
  intro S T hST u hu
  rw [mem_maxAttrStep_iff] at hu ⊢
  rcases hu with h | h
  · exact Or.inl (hST h)
  · right
    cases ht : G.vtype u with
    | sink0 | sink1 | avg => simp only [ht] at h
    | max => simp only [ht] at h; obtain ⟨w, hw, hwS⟩ := h; exact ⟨w, hw, hST hwS⟩
    | min => simp only [ht] at h; exact fun w hw => hST (h w hw)

/-- `maxAttr G T` is a fixed point of `maxAttrStep`. -/
theorem maxAttr_fixed (G : SimpleStochasticGame) (T : Finset (Fin G.n)) :
    G.maxAttrStep (G.maxAttr T) = G.maxAttr T := by
  simpa [maxAttr, Fintype.card_fin] using iterate_fixed_of_card G.maxAttrStep_inc T

private theorem subset_maxAttr (G : SimpleStochasticGame) (T : Finset (Fin G.n)) :
    T ⊆ G.maxAttr T :=
  iterate_mono_subset G.maxAttrStep_inc T G.n

private theorem maxAttr_mono (G : SimpleStochasticGame) {T₁ T₂ : Finset (Fin G.n)} (h : T₁ ⊆ T₂) :
    G.maxAttr T₁ ⊆ G.maxAttr T₂ := by
  unfold maxAttr
  have haux : ∀ k, (G.maxAttrStep)^[k] T₁ ⊆ (G.maxAttrStep)^[k] T₂ := by
    intro k
    induction k with
    | zero => exact h
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact G.maxAttrStep_mono ih
  exact haux G.n

private theorem maxAttr_mem_cut_iff (G : SimpleStochasticGame) (T : Finset (Fin G.n))
    {u : Fin G.n} (hcut : G.vtype u = .sink0 ∨ G.vtype u = .sink1 ∨ G.vtype u = .avg) :
    u ∈ G.maxAttr T ↔ u ∈ T := by
  constructor
  · intro hu
    have haux : ∀ k, u ∈ (G.maxAttrStep)^[k] T → u ∈ T := by
      intro k
      induction k with
      | zero => exact id
      | succ k ih =>
        intro hk
        rw [Function.iterate_succ_apply', mem_maxAttrStep_iff] at hk
        rcases hk with h | h
        · exact ih h
        · rcases hcut with ht | ht | ht <;> simp [ht] at h
    exact haux G.n hu
  · exact fun hu => G.subset_maxAttr T hu

/-- Computable attractor distance: smallest `t ≤ G.n` such that `u ∈ maxAttrStep^[t] T` (or
`G.n + 1` if `u ∉ maxAttr T`). -/
@[expose] def maxAttrDist (G : SimpleStochasticGame) (T : Finset (Fin G.n)) (u : Fin G.n) : ℕ :=
  ((List.range (G.n + 1)).find? fun t => decide (u ∈ (G.maxAttrStep)^[t] T)).getD (G.n + 1)

private theorem maxAttrDist_spec (G : SimpleStochasticGame) (T : Finset (Fin G.n)) {u : Fin G.n}
    (hu : u ∈ G.maxAttr T) :
    G.maxAttrDist T u ≤ G.n ∧
    u ∈ (G.maxAttrStep)^[G.maxAttrDist T u] T ∧
    ∀ t < G.maxAttrDist T u, u ∉ (G.maxAttrStep)^[t] T := by
  unfold maxAttrDist
  have hex : ∃ t ∈ List.range (G.n + 1), decide (u ∈ (G.maxAttrStep)^[t] T) = true :=
    ⟨G.n, List.mem_range.mpr (Nat.lt_succ_self G.n), decide_eq_true hu⟩
  obtain ⟨t, hfind⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  rw [hfind, Option.getD_some]
  have hmem := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
  have hsat : u ∈ (G.maxAttrStep)^[t] T := of_decide_eq_true (by simpa using List.find?_some hfind)
  refine ⟨Nat.lt_succ_iff.mp hmem, hsat, fun s hs => ?_⟩
  have hnone := List.find?_eq_some_iff_append.mp hfind
  obtain ⟨_, pre, suf, hrange, hpre⟩ := hnone
  have hs_mem : s ∈ pre := by
    have hs_in : s ∈ pre ++ t :: suf := hrange ▸ List.mem_range.mpr (by omega)
    rcases List.mem_append.mp hs_in with hp | hts
    · exact hp
    · exfalso
      -- `List.range (G.n + 1)` is strictly increasing, so every element in `t :: suf` is `≥ t`.
      have hpw : (pre ++ t :: suf).Pairwise (· < ·) := hrange ▸ List.pairwise_lt_range
      rcases List.mem_cons.mp hts with rfl | hsuf
      · omega
      · have hpw2 := (List.pairwise_append.mp hpw).2.1
        have hlt := (List.pairwise_cons.mp hpw2).1 s hsuf
        omega
  have hf := hpre s hs_mem
  simpa using hf

private theorem maxAttrDist_le_of_mem (G : SimpleStochasticGame) (T : Finset (Fin G.n))
    {u : Fin G.n} {t : ℕ} (ht : t ≤ G.n) (hu : u ∈ (G.maxAttrStep)^[t] T) :
    G.maxAttrDist T u ≤ t := by
  have huA : u ∈ G.maxAttr T := iterate_le_subset G.maxAttrStep_inc T ht hu
  by_contra hlt; push Not at hlt
  exact (G.maxAttrDist_spec T huA).2.2 t hlt hu

/-- Nested target set `T_k = {sink1} ∪ {a_j | k ≤ j}` for permutation `π` of `Fin G.r`. -/
@[expose] def permTarget (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) (k : ℕ) :
    Finset (Fin G.n) :=
  Finset.univ.filter fun u =>
    decide (G.vtype u = .sink1) ||
      (List.finRange G.r).any fun j => decide (k ≤ j.val ∧ G.randomVertex (π j) = u)

/-- Membership characterization of the `k`-th nested target set `permTarget G π k`. -/
theorem mem_permTarget_iff (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    (k : ℕ) (u : Fin G.n) :
    u ∈ G.permTarget π k ↔
      G.vtype u = .sink1 ∨ ∃ j : Fin G.r, k ≤ j.val ∧ G.randomVertex (π j) = u := by
  simp [permTarget]

private theorem permTarget_antitone (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : G.permTarget π k₂ ⊆ G.permTarget π k₁ := by
  intro u hu
  rw [mem_permTarget_iff] at hu ⊢
  rcases hu with h1 | ⟨j, hj, rfl⟩
  · exact Or.inl h1
  · exact Or.inr ⟨j, le_trans h hj, rfl⟩

/-- The `k`-th nested MAX-attractor `A_k = maxAttr (T_k)` (`0 ≤ k ≤ G.r`). -/
@[expose] def permAttr (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) (k : ℕ) :
    Finset (Fin G.n) :=
  G.maxAttr (G.permTarget π k)

private theorem permAttr_antitone (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : G.permAttr π k₂ ⊆ G.permAttr π k₁ :=
  G.maxAttr_mono (G.permTarget_antitone π h)

/-- Nested attractor rank of `u` under `π`:
`0` outside `A_0`, `k + 1` in `A_k \ A_{k+1}` (`0 ≤ k < G.r`), and `G.r + 1` in `A_r`. -/
@[expose] def permRank (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) (u : Fin G.n) : ℕ :=
  ((List.range (G.r + 1)).filter fun k => decide (u ∈ G.permAttr π k)).length

/-- Every vertex's nested attractor rank is at most `G.r + 1`. -/
theorem permRank_le (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) (u : Fin G.n) :
    G.permRank π u ≤ G.r + 1 := by
  unfold permRank
  calc ((List.range (G.r + 1)).filter _).length ≤ (List.range (G.r + 1)).length :=
        List.length_filter_le _ _
    _ = G.r + 1 := List.length_range

/-- For `k ≤ G.r`, `k < permRank G π u` holds iff `u` belongs to the `k`-th nested attractor. -/
theorem lt_permRank_iff_mem_permAttr (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    (u : Fin G.n) {k : ℕ} (hk : k ≤ G.r) :
    k < G.permRank π u ↔ u ∈ G.permAttr π k := by
  -- Show the filtered list is `List.range m` where `m = permRank G π u`.
  have hdown : ∀ a b, a ≤ b → b ≤ G.r → u ∈ G.permAttr π b → u ∈ G.permAttr π a :=
    fun a b hab _ hb => G.permAttr_antitone π hab hb
  -- The prefix of `List.range (G.r + 1)` matching a downward-closed predicate has length `> k`
  -- iff `k` satisfies the predicate.
  have haux : ∀ n : ℕ, ∀ (P : ℕ → Bool), (∀ a b, a ≤ b → P b = true → P a = true) →
      ∀ k < n, k < ((List.range n).filter P).length ↔ P k = true := by
    intro n P hP
    induction n with
    | zero => intro k hk; omega
    | succ n ih =>
      intro k hk
      rw [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil]
      cases hPn : P n with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero]
        by_cases hkn : k < n
        · exact ih k hkn
        · have heq : k = n := by omega
          subst heq; simp only [hPn, Bool.false_eq_true, iff_false]
          have : ((List.range k).filter P).length ≤ k :=
            (List.length_filter_le _ _).trans (by simp)
          omega
      | true =>
        have hall : ∀ j < n, P j = true := fun j hj => hP j n (Nat.le_of_lt hj) hPn
        have hfull : (List.range n).filter P = List.range n :=
          List.filter_eq_self.mpr fun j hj => hall j (List.mem_range.mp hj)
        rw [hfull, List.length_range]
        simp only [↓reduceIte, List.length_singleton]
        by_cases hkn : k < n
        · simp [hk, hall k hkn]
        · have heq : k = n := by omega
          subst heq; simp [hPn]
  simpa [permRank] using haux (G.r + 1) (fun j => decide (u ∈ G.permAttr π j))
    (fun a b hab hb => decide_eq_true (G.permAttr_antitone π hab (decide_eq_true_eq.mp hb)))
    k (Nat.lt_succ_of_le hk)

/-- Every `sink0` vertex has nested attractor rank `0`. -/
theorem permRank_sink0 (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) {u : Fin G.n}
    (hu : G.vtype u = .sink0) : G.permRank π u = 0 := by
  by_contra hne
  have hpos : 0 < G.permRank π u := Nat.pos_of_ne_zero hne
  have hmem := (G.lt_permRank_iff_mem_permAttr π u (Nat.zero_le G.r)).mp hpos
  rw [permAttr, G.maxAttr_mem_cut_iff _ (Or.inl hu), mem_permTarget_iff] at hmem
  rcases hmem with h1 | ⟨j, _, hj⟩
  · rw [hu] at h1; cases h1
  · have := G.vtype_randomVertex (π j); rw [hj, hu] at this; cases this

/-- Every `sink1` vertex has nested attractor rank `G.r + 1`. -/
theorem permRank_sink1 (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) {u : Fin G.n}
    (hu : G.vtype u = .sink1) : G.permRank π u = G.r + 1 := by
  have hle := G.permRank_le π u
  have hgt : G.r < G.permRank π u :=
    (G.lt_permRank_iff_mem_permAttr π u le_rfl).mpr
      (G.subset_maxAttr _ ((G.mem_permTarget_iff π G.r u).mpr (Or.inl hu)))
  omega

/-- The `i`-th random vertex in `π`-order has nested attractor rank `i.val + 1`. -/
theorem permRank_randomVertex (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    (i : Fin G.r) : G.permRank π (G.randomVertex (π i)) = i.val + 1 := by
  have hgt : i.val < G.permRank π (G.randomVertex (π i)) :=
    (G.lt_permRank_iff_mem_permAttr π _ (Nat.le_of_lt i.isLt)).mpr
      (G.subset_maxAttr _ ((G.mem_permTarget_iff π i.val _).mpr (Or.inr ⟨i, le_rfl, rfl⟩)))
  have hnot : ¬(i.val + 1 < G.permRank π (G.randomVertex (π i))) := by
    intro hlt
    have hmem := (G.lt_permRank_iff_mem_permAttr π _ (Nat.succ_le_of_lt i.isLt)).mp hlt
    rw [permAttr, G.maxAttr_mem_cut_iff _ (Or.inr (Or.inr (G.vtype_randomVertex (π i)))),
      mem_permTarget_iff] at hmem
    rcases hmem with h1 | ⟨j, hj, heq⟩
    · have := G.vtype_randomVertex (π i); rw [h1] at this; cases this
    · have hij : j = i := π.injective (G.randomVertex_injective heq)
      subst hij; omega
  omega

/-- Induced MAX strategy `σ_π`: at every `max` vertex with `permRank u = k + 1`, step to a
neighbor of strictly smaller attractor distance in `A_k`. -/
@[expose] def permMaxStrategy (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    (u : Fin G.n) : Fin G.n :=
  match G.permRank π u with
  | 0 => (G.adj u).head (G.adj_ne_nil u)
  | k + 1 =>
    ((G.adj u).find? fun w =>
      decide (G.maxAttrDist (G.permTarget π k) w < G.maxAttrDist (G.permTarget π k) u)).getD
      ((G.adj u).head (G.adj_ne_nil u))

/-- Induced MIN strategy `ρ_π`: at every `min` vertex with `permRank u = k ≤ G.r`, step to a
neighbor outside `A_k` (preserving rank `k`). -/
@[expose] def permMinStrategy (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    (u : Fin G.n) : Fin G.n :=
  let k := G.permRank π u
  if k ≤ G.r then
    ((G.adj u).find? fun w => decide (w ∉ G.permAttr π k)).getD ((G.adj u).head (G.adj_ne_nil u))
  else
    (G.adj u).head (G.adj_ne_nil u)

private theorem permMaxStrategy_isMax (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) :
    G.IsMaxStrategy (G.permMaxStrategy π) := by
  intro u _
  dsimp only [permMaxStrategy]
  cases G.permRank π u with
  | zero => exact List.head_mem (G.adj_ne_nil u)
  | succ k =>
    dsimp only
    cases hf : (G.adj u).find?
        (fun w => decide
          (G.maxAttrDist (G.permTarget π k) w < G.maxAttrDist (G.permTarget π k) u)) with
    | none => exact List.head_mem (G.adj_ne_nil u)
    | some w => exact List.mem_of_find?_eq_some hf

private theorem permMinStrategy_isMin (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) :
    G.IsMinStrategy (G.permMinStrategy π) := by
  intro u _
  dsimp only [permMinStrategy]
  split_ifs
  · cases hf : (G.adj u).find? (fun w => decide (w ∉ G.permAttr π (G.permRank π u))) with
    | none => exact List.head_mem (G.adj_ne_nil u)
    | some w => exact List.mem_of_find?_eq_some hf
  · exact List.head_mem (G.adj_ne_nil u)

private theorem permRank_adj_le_of_max (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    {u w : Fin G.n} (hu : G.vtype u = .max) (hw : w ∈ G.adj u) :
    G.permRank π w ≤ G.permRank π u := by
  by_contra hlt; push Not at hlt
  have hle : G.permRank π u ≤ G.r := by have := G.permRank_le π w; omega
  have hw_in : w ∈ G.permAttr π (G.permRank π u) :=
    (G.lt_permRank_iff_mem_permAttr π w hle).mp hlt
  have hu_in : u ∈ G.permAttr π (G.permRank π u) := by
    rw [permAttr, ← G.maxAttr_fixed, mem_maxAttrStep_iff]
    right; simp only [hu]; exact ⟨w, hw, hw_in⟩
  have := (G.lt_permRank_iff_mem_permAttr π u hle).mpr hu_in
  omega

private theorem permAttr_step_pred (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    {u : Fin G.n} {k : ℕ} (hrk : G.permRank π u = k + 1)
    (hnot1 : G.vtype u ≠ .sink1) (hnotAvg : G.vtype u ≠ .avg) :
    let T := G.permTarget π k
    let d := G.maxAttrDist T u
    k ≤ G.r ∧ d ≤ G.n ∧ 0 < d ∧
      match G.vtype u with
      | .sink0 | .sink1 | .avg => False
      | .max => ∃ w ∈ G.adj u, w ∈ (G.maxAttrStep)^[d - 1] T
      | .min => ∀ w ∈ G.adj u, w ∈ (G.maxAttrStep)^[d - 1] T := by
  have hk : k ≤ G.r := by have := G.permRank_le π u; omega
  have hu_in : u ∈ G.permAttr π k := (G.lt_permRank_iff_mem_permAttr π u hk).mp (by omega)
  have ⟨hd_le, hmem_d, hmin_d⟩ := G.maxAttrDist_spec (G.permTarget π k) hu_in
  have hu_notT : u ∉ G.permTarget π k := by
    rw [mem_permTarget_iff]; rintro (h1 | ⟨j, _, hj⟩)
    · exact hnot1 h1
    · exact hnotAvg (hj ▸ G.vtype_randomVertex (π j))
  have hd_pos : 0 < G.maxAttrDist (G.permTarget π k) u := by
    cases hz : G.maxAttrDist (G.permTarget π k) u with
    | zero => rw [hz] at hmem_d; exact absurd hmem_d hu_notT
    | succ _ => exact Nat.succ_pos _
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
  have hu_nott : u ∉ (G.maxAttrStep)^[t] (G.permTarget π k) := hmin_d t (by omega)
  have hu_step : u ∈ G.maxAttrStep ((G.maxAttrStep)^[t] (G.permTarget π k)) := by
    simpa [ht, Function.iterate_succ_apply'] using hmem_d
  rw [mem_maxAttrStep_iff] at hu_step
  have hstep' := hu_step.resolve_left hu_nott
  have ht_eq : G.maxAttrDist (G.permTarget π k) u - 1 = t := by omega
  refine ⟨hk, hd_le, hd_pos, ?_⟩
  simpa only [ht_eq] using hstep'

private theorem permRank_le_adj_of_min (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    {u w : Fin G.n} (hu : G.vtype u = .min) (hw : w ∈ G.adj u) :
    G.permRank π u ≤ G.permRank π w := by
  cases hru : G.permRank π u with
  | zero => exact Nat.zero_le _
  | succ k =>
    obtain ⟨hk, hd_le, _, hstep⟩ := G.permAttr_step_pred π hru (by simp [hu]) (by simp [hu])
    simp only [hu] at hstep
    have hw_in : w ∈ G.permAttr π k :=
      iterate_le_subset G.maxAttrStep_inc _ (by omega) (hstep w hw)
    have := (G.lt_permRank_iff_mem_permAttr π w hk).mpr hw_in
    omega

private theorem permMaxStrategy_dist_lt (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    {u : Fin G.n} (hu : G.vtype u = .max) {k : ℕ} (hrk : G.permRank π u = k + 1) :
    G.maxAttrDist (G.permTarget π k) (G.permMaxStrategy π u) <
      G.maxAttrDist (G.permTarget π k) u ∧
    G.permRank π (G.permMaxStrategy π u) = k + 1 := by
  obtain ⟨hk, hd_le, hd_pos, hstep⟩ := G.permAttr_step_pred π hrk (by simp [hu]) (by simp [hu])
  simp only [hu] at hstep
  obtain ⟨w₀, hw₀_adj, hw₀_t⟩ := hstep
  have hw₀_dist : G.maxAttrDist (G.permTarget π k) w₀ < G.maxAttrDist (G.permTarget π k) u := by
    have := G.maxAttrDist_le_of_mem (G.permTarget π k) (by omega) hw₀_t
    omega
  have hex : ∃ w ∈ G.adj u,
      decide (G.maxAttrDist (G.permTarget π k) w < G.maxAttrDist (G.permTarget π k) u) = true :=
    ⟨w₀, hw₀_adj, decide_eq_true hw₀_dist⟩
  obtain ⟨w, hfind⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  have hσ_eq : G.permMaxStrategy π u = w := by simp [permMaxStrategy, hrk, hfind]
  have hw_adj : w ∈ G.adj u := List.mem_of_find?_eq_some hfind
  have hw_dist : G.maxAttrDist (G.permTarget π k) w < G.maxAttrDist (G.permTarget π k) u :=
    of_decide_eq_true (by simpa using List.find?_some hfind)
  have hw_in : w ∈ G.permAttr π k := by
    by_contra hnot
    have : G.maxAttrDist (G.permTarget π k) w = G.n + 1 := by
      unfold maxAttrDist
      have hnone : (List.range (G.n + 1)).find?
          (fun s => decide (w ∈ (G.maxAttrStep)^[s] (G.permTarget π k))) = none := by
        rw [List.find?_eq_none]
        intro s hs; simp only [decide_eq_true_eq]
        intro hws
        exact hnot (iterate_le_subset G.maxAttrStep_inc _
          (Nat.lt_succ_iff.mp (List.mem_range.mp hs)) hws)
      simp [hnone]
    omega
  have hle_rk := G.permRank_adj_le_of_max π hu hw_adj
  have hge_rk := (G.lt_permRank_iff_mem_permAttr π w hk).mpr hw_in
  rw [hσ_eq]
  exact ⟨hw_dist, by omega⟩

private theorem permMin_adj_dist_lt (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    {u : Fin G.n} (hu : G.vtype u = .min) {k : ℕ} (hrk : G.permRank π u = k + 1)
    {w : Fin G.n} (hw : w ∈ G.adj u) :
    G.maxAttrDist (G.permTarget π k) w < G.maxAttrDist (G.permTarget π k) u := by
  obtain ⟨_, hd_le, hd_pos, hstep⟩ := G.permAttr_step_pred π hrk (by simp [hu]) (by simp [hu])
  simp only [hu] at hstep
  have := G.maxAttrDist_le_of_mem (G.permTarget π k) (by omega) (hstep w hw)
  omega

private theorem permMinStrategy_rank_and_dist (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    {u : Fin G.n} (hu : G.vtype u = .min) :
    G.permRank π (G.permMinStrategy π u) = G.permRank π u ∧
    ∀ k, G.permRank π u = k + 1 →
      G.maxAttrDist (G.permTarget π k) (G.permMinStrategy π u) <
        G.maxAttrDist (G.permTarget π k) u := by
  have hrk_eq : G.permRank π (G.permMinStrategy π u) = G.permRank π u := by
    by_cases hle : G.permRank π u ≤ G.r
    · have hu_not : u ∉ G.permAttr π (G.permRank π u) := by
        intro hmem
        have := (G.lt_permRank_iff_mem_permAttr π u hle).mpr hmem
        omega
      have hex : ∃ w ∈ G.adj u, decide (w ∉ G.permAttr π (G.permRank π u)) = true := by
        by_contra hnone; push Not at hnone
        have hall : ∀ w ∈ G.adj u, w ∈ G.permAttr π (G.permRank π u) := fun w hw => by
          have := hnone w hw; simpa using this
        apply hu_not
        rw [permAttr, ← G.maxAttr_fixed, mem_maxAttrStep_iff]
        right; simp only [hu]; exact hall
      obtain ⟨w, hfind⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
      have hρ_eq : G.permMinStrategy π u = w := by
        dsimp only [permMinStrategy]; rw [ite_eq_left hle, hfind]; rfl
      have hw_adj : w ∈ G.adj u := List.mem_of_find?_eq_some hfind
      have hw_not : w ∉ G.permAttr π (G.permRank π u) :=
        of_decide_eq_true (by simpa using List.find?_some hfind)
      have hge := G.permRank_le_adj_of_min π hu hw_adj
      have hlt_not : ¬(G.permRank π u < G.permRank π w) := fun hlt =>
        hw_not ((G.lt_permRank_iff_mem_permAttr π w hle).mp hlt)
      rw [hρ_eq]; omega
    · have htop : G.permRank π u = G.r + 1 := by have := G.permRank_le π u; omega
      have hge := G.permRank_le_adj_of_min π hu (G.permMinStrategy_isMin π u hu)
      have hle' := G.permRank_le π (G.permMinStrategy π u)
      omega
  exact ⟨hrk_eq, fun k hrk => G.permMin_adj_dist_lt π hu hrk (G.permMinStrategy_isMin π u hu)⟩

/-- Reduced `r × r` integer transition matrix `A_π` on random vertices ordered by `π`. -/
@[expose] def permMatrix (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) :
    Matrix (Fin G.r) (Fin G.r) ℤ :=
  Matrix.of fun i j =>
    let u := G.randomVertex (π i)
    (if G.permRank π (G.avgLeft u) = j.val + 1 then 1 else 0) +
    (if G.permRank π (G.avgRight u) = j.val + 1 then 1 else 0)

/-- Reduced RHS `b_π` on random vertices ordered by `π`. -/
@[expose] def permRhs (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) (i : Fin G.r) : ℤ :=
  let u := G.randomVertex (π i)
  (if G.permRank π (G.avgLeft u) = G.r + 1 then 1 else 0) +
  (if G.permRank π (G.avgRight u) = G.r + 1 then 1 else 0)

/-- One backward reachability step in the reduced `r`-vertex chain `A_π` toward `{b_π > 0}`. -/
@[expose] def permReachStep (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    (S : Finset (Fin G.r)) : Finset (Fin G.r) :=
  Finset.univ.filter fun i =>
    decide (i ∈ S) || decide (0 < G.permRhs π i) ||
      (List.finRange G.r).any fun j => decide (0 < G.permMatrix π i j ∧ j ∈ S)

/-- Random indices (in `π`-order) that can reach `sink1` in the reduced chain `A_π`. -/
@[expose] def permReach1 (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) :
    Finset (Fin G.r) :=
  (G.permReachStep π)^[G.r] (Finset.univ.filter fun i => 0 < G.permRhs π i)

/-- Active reduced transition matrix `A_π` zeroed outside `permReach1 G π` (always
`IsHalfAvgAbsorbing` on `Fin G.r`). -/
@[expose] def permActiveMatrix (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) :
    Matrix (Fin G.r) (Fin G.r) ℤ :=
  Matrix.of fun i j =>
    if i ∈ G.permReach1 π ∧ j ∈ G.permReach1 π then G.permMatrix π i j else 0

/-- Active reduced RHS `b_π` zeroed outside `permReach1 G π`. -/
@[expose] def permActiveRhs (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    (i : Fin G.r) : ℤ :=
  if i ∈ G.permReach1 π then G.permRhs π i else 0

/-- Membership characterization of one reduced reachability step `permReachStep G π S`. -/
theorem mem_permReachStep_iff (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    (S : Finset (Fin G.r)) (i : Fin G.r) :
    i ∈ G.permReachStep π S ↔
      i ∈ S ∨ 0 < G.permRhs π i ∨ ∃ j : Fin G.r, 0 < G.permMatrix π i j ∧ j ∈ S := by
  simp [permReachStep, or_assoc]

/-- `permReachStep G π` is inflationary (`S ⊆ permReachStep G π S`). -/
theorem permReachStep_inc (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    (S : Finset (Fin G.r)) : S ⊆ G.permReachStep π S := by
  intro i hi; rw [mem_permReachStep_iff]; exact Or.inl hi

/-- `permReach1 G π` is a fixed point of `permReachStep G π`. -/
theorem permReachStep_permReach1 (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) :
    G.permReachStep π (G.permReach1 π) = G.permReach1 π := by
  simpa [permReach1, Fintype.card_fin] using
    iterate_fixed_of_card (G.permReachStep_inc π) (Finset.univ.filter fun i => 0 < G.permRhs π i)

/-- The active reduced system `(permActiveMatrix G π, permActiveRhs G π)` is always absorbing
half-average with nonnegative RHS and row sums at most `2`. -/
theorem permActiveMatrix_isHalfAvgAbsorbing (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) :
    IsHalfAvgAbsorbing (G.permActiveMatrix π) ∧
      (∀ i, 0 ≤ G.permActiveRhs π i) ∧
      (∀ i, ∑ j : Fin G.r, G.permActiveMatrix π i j + G.permActiveRhs π i ≤ 2) := by
  have hM_nn : ∀ i j, 0 ≤ G.permMatrix π i j := fun i j => by
    unfold permMatrix; simp only [Matrix.of_apply]; split_ifs <;> norm_num
  have hb_nn : ∀ i, 0 ≤ G.permRhs π i := fun i => by
    dsimp only [permRhs]; split_ifs <;> norm_num
  have hsum_raw : ∀ i, ∑ j : Fin G.r, G.permMatrix π i j + G.permRhs π i ≤ 2 := by
    intro i
    let u := G.randomVertex (π i)
    have hsum_one : ∀ w : Fin G.n,
        (∑ j : Fin G.r, if G.permRank π w = j.val + 1 then (1 : ℤ) else 0) +
        (if G.permRank π w = G.r + 1 then (1 : ℤ) else 0) ≤ 1 := by
      intro w
      by_cases htop : G.permRank π w = G.r + 1
      · have h0 : ∀ j : Fin G.r, G.permRank π w ≠ j.val + 1 := fun j => by omega
        have hsum0 : ∑ j : Fin G.r, (if G.permRank π w = j.val + 1 then (1 : ℤ) else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => ite_eq_right (h0 j)
        rw [hsum0, zero_add, ite_eq_left htop]
      · rw [ite_eq_right htop, add_zero]
        by_cases h0 : G.permRank π w = 0
        · have hne : ∀ j : Fin G.r, G.permRank π w ≠ j.val + 1 := fun j => by omega
          simp [hne]
        · have hlt : G.permRank π w - 1 < G.r := by have := G.permRank_le π w; omega
          let j₀ : Fin G.r := ⟨G.permRank π w - 1, hlt⟩
          have hsum_eq : ∑ j : Fin G.r, (if G.permRank π w = j.val + 1 then (1 : ℤ) else 0) =
              ∑ j : Fin G.r, if j = j₀ then (1 : ℤ) else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hiff : G.permRank π w = j.val + 1 ↔ j = j₀ := by
              simp only [Fin.ext_iff, j₀]; omega
            simp [hiff]
          rw [hsum_eq]; simp
    have hsplit : ∑ j : Fin G.r, G.permMatrix π i j =
        (∑ j : Fin G.r, if G.permRank π (G.avgLeft u) = j.val + 1 then (1 : ℤ) else 0) +
        (∑ j : Fin G.r, if G.permRank π (G.avgRight u) = j.val + 1 then (1 : ℤ) else 0) := by
      simp only [permMatrix, Matrix.of_apply, Finset.sum_add_distrib, u]
    rw [hsplit]
    dsimp only [permRhs]
    linarith [hsum_one (G.avgLeft u), hsum_one (G.avgRight u)]
  have hA_nn : ∀ i j, 0 ≤ G.permActiveMatrix π i j := fun i j => by
    unfold permActiveMatrix; simp only [Matrix.of_apply]
    split_ifs
    · exact hM_nn i j
    · norm_num
  have hArhs_nn : ∀ i, 0 ≤ G.permActiveRhs π i := fun i => by
    unfold permActiveRhs; split_ifs
    · exact hb_nn i
    · norm_num
  have hsum_act : ∀ i, ∑ j : Fin G.r, G.permActiveMatrix π i j + G.permActiveRhs π i ≤ 2 := by
    intro i
    have h1 : ∑ j : Fin G.r, G.permActiveMatrix π i j ≤ ∑ j : Fin G.r, G.permMatrix π i j := by
      refine Finset.sum_le_sum fun j _ => ?_
      unfold permActiveMatrix; simp only [Matrix.of_apply]
      split_ifs
      · exact le_rfl
      · exact hM_nn i j
    have h2 : G.permActiveRhs π i ≤ G.permRhs π i := by
      unfold permActiveRhs; split_ifs
      · exact le_rfl
      · exact hb_nn i
    linarith [hsum_raw i]
  refine ⟨⟨hA_nn, fun i => by linarith [hsum_act i, hArhs_nn i], ?_⟩, hArhs_nn, hsum_act⟩
  intro S hS
  by_cases hbad : ∃ i ∈ S, i ∉ G.permReach1 π
  · obtain ⟨i, hiS, hnot⟩ := hbad
    refine ⟨i, hiS, ?_⟩
    have h0 : ∀ j, G.permActiveMatrix π i j = 0 := fun j => by
      simp [permActiveMatrix, hnot]
    simp [h0]
  · push Not at hbad
    classical
    let base := Finset.univ.filter fun j => 0 < G.permRhs π j
    let stepOf : Fin G.r → ℕ := fun i =>
      if h : ∃ t, i ∈ (G.permReachStep π)^[t] base then Nat.find h else G.r + 1
    obtain ⟨i, hiS, hmin⟩ := Finset.exists_min_image S stepOf hS
    have hi_ex : ∃ t, i ∈ (G.permReachStep π)^[t] base := ⟨G.r, hbad i hiS⟩
    have hfind_mem : i ∈ (G.permReachStep π)^[Nat.find hi_ex] base := Nat.find_spec hi_ex
    refine ⟨i, hiS, ?_⟩
    cases hz : Nat.find hi_ex with
    | zero =>
      rw [hz] at hfind_mem
      have hpos : 0 < G.permRhs π i := (Finset.mem_filter.mp hfind_mem).2
      have hact_pos : 0 < G.permActiveRhs π i := by simp [permActiveRhs, hbad i hiS, hpos]
      have hsub : ∑ j ∈ S, G.permActiveMatrix π i j ≤ ∑ j : Fin G.r, G.permActiveMatrix π i j :=
        Finset.sum_le_univ_sum_of_nonneg fun j => hA_nn i j
      linarith [hsum_act i]
    | succ t =>
      have hi_nott : i ∉ (G.permReachStep π)^[t] base := Nat.find_min hi_ex (by omega)
      have hi_step : i ∈ G.permReachStep π ((G.permReachStep π)^[t] base) := by
        simpa [hz, Function.iterate_succ_apply'] using hfind_mem
      rw [mem_permReachStep_iff] at hi_step
      rcases hi_step.resolve_left hi_nott with hpos | ⟨j₀, hMpos, hj₀_t⟩
      · have hact_pos : 0 < G.permActiveRhs π i := by simp [permActiveRhs, hbad i hiS, hpos]
        have hsub : ∑ j ∈ S, G.permActiveMatrix π i j ≤ ∑ j : Fin G.r, G.permActiveMatrix π i j :=
          Finset.sum_le_univ_sum_of_nonneg fun j => hA_nn i j
        linarith [hsum_act i]
      · have hj₀_notS : j₀ ∉ S := by
          intro hj₀S
          have hj_ex : ∃ k, j₀ ∈ (G.permReachStep π)^[k] base := ⟨t, hj₀_t⟩
          have hle := hmin j₀ hj₀S
          have hfi : stepOf i = Nat.find hi_ex := dite_eq_left hi_ex
          have hfj : stepOf j₀ = Nat.find hj_ex := dite_eq_left hj_ex
          have hlt := Nat.find_min' hj_ex hj₀_t
          omega
        have hj₀_R : j₀ ∈ G.permReach1 π := by
          have ht_le : t ≤ G.r := by
            have := Nat.find_min' hi_ex (hbad i hiS)
            omega
          exact iterate_le_subset (G.permReachStep_inc π) base ht_le hj₀_t
        have hA_j₀ : 0 < G.permActiveMatrix π i j₀ := by
          simp [permActiveMatrix, hbad i hiS, hj₀_R, hMpos]
        have hsum_ins : ∑ j ∈ insert j₀ S, G.permActiveMatrix π i j ≤ 2 :=
          (Finset.sum_le_univ_sum_of_nonneg fun j => hA_nn i j).trans
            (by linarith [hsum_act i, hArhs_nn i])
        rw [Finset.sum_insert hj₀_notS] at hsum_ins
        linarith

/-- Bareiss–Jordan state on the active reduced system `[2I - A_π | b_π]` for permutation `π`. -/
@[expose] def permBareissState (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) :
    Cslib.LinearAlgebra.BareissState :=
  Cslib.LinearAlgebra.bareissElimCols
    (halfAvgSystemTable (G.permActiveMatrix π) (G.permActiveRhs π)) G.r

/-- Exact rational valuation of the `i`-th random vertex under permutation `π` computed by
no-pivot M-matrix Bareiss elimination. -/
@[expose] def permRandVal (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    (i : Fin G.r) : ℚ :=
  let st := G.permBareissState π
  (st.table.entry i.val G.r : ℚ) / (st.pivotDet : ℚ)

/-- LP-free valuation `evalPerm G π : Fin G.n → ℚ` induced by permutation `π` via nested
MAX-attractors and no-pivot M-matrix Bareiss elimination. -/
@[expose] def evalPerm (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    (u : Fin G.n) : ℚ :=
  let rk := G.permRank π u
  if rk = 0 then 0
  else if h : rk - 1 < G.r then G.permRandVal π ⟨rk - 1, h⟩
  else 1

/-- Evaluating `evalPerm G π` at the `i`-th random vertex in `π`-order returns
`permRandVal G π i`. -/
theorem evalPerm_randomVertex (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    (i : Fin G.r) : G.evalPerm π (G.randomVertex (π i)) = G.permRandVal π i := by
  unfold evalPerm
  rw [G.permRank_randomVertex π i]
  simp [i.isLt]

/-- Every coordinate of `evalPerm G π` lies in `[0, 1]`. -/
theorem evalPerm_mem_Icc (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) (u : Fin G.n) :
    0 ≤ G.evalPerm π u ∧ G.evalPerm π u ≤ 1 := by
  obtain ⟨hA, hb0, hb1⟩ := G.permActiveMatrix_isHalfAvgAbsorbing π
  have hsol := (mmatrix_bareiss_nopivot_bound hA hb0 hb1).2.2.2.2
  dsimp only [evalPerm]
  split_ifs with h0 hlt
  · norm_num
  · exact hsol ⟨G.permRank π u - 1, hlt⟩
  · norm_num

private theorem permRandVal_eq_zero_of_notMem (G : SimpleStochasticGame)
    (π : Equiv.Perm (Fin G.r)) {i : Fin G.r} (hi : i ∉ G.permReach1 π) :
    G.permRandVal π i = 0 := by
  obtain ⟨hA, hb0, hb1⟩ := G.permActiveMatrix_isHalfAvgAbsorbing π
  have hmul := (mmatrix_bareiss_nopivot_bound hA hb0 hb1).2.2.2.1
  have hrow := congrFun hmul i
  have hA0 : ∀ j, G.permActiveMatrix π i j = 0 := fun j => by simp [permActiveMatrix, hi]
  have hb_0 : G.permActiveRhs π i = 0 := by simp [permActiveRhs, hi]
  simp only [mulVec, dotProduct, IsHalfAvgAbsorbing.halfAvgMMatrixQ_apply, hA0, hb_0,
    Int.cast_zero, sub_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte] at hrow
  change 2 * G.permRandVal π i = 0 at hrow
  linarith

private theorem sum_permMatrix_add_rhs_eq (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    (i : Fin G.r) (f : Fin G.r → ℚ) :
    let u := G.randomVertex (π i)
    ∑ j : Fin G.r, (G.permMatrix π i j : ℚ) * f j + (G.permRhs π i : ℚ) =
      ((∑ j : Fin G.r, (if G.permRank π (G.avgLeft u) = j.val + 1 then (1 : ℚ) else 0) * f j) +
        if G.permRank π (G.avgLeft u) = G.r + 1 then (1 : ℚ) else 0) +
      ((∑ j : Fin G.r, (if G.permRank π (G.avgRight u) = j.val + 1 then (1 : ℚ) else 0) * f j) +
        if G.permRank π (G.avgRight u) = G.r + 1 then (1 : ℚ) else 0) := by
  intro u
  have hM : ∑ j : Fin G.r, (G.permMatrix π i j : ℚ) * f j =
      (∑ j : Fin G.r, (if G.permRank π (G.avgLeft u) = j.val + 1 then (1 : ℚ) else 0) * f j) +
      (∑ j : Fin G.r, (if G.permRank π (G.avgRight u) = j.val + 1 then (1 : ℚ) else 0) * f j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [permMatrix, Matrix.of_apply, u, Int.cast_add, add_mul]
    congr 1 <;> split_ifs <;> simp
  have hR : (G.permRhs π i : ℚ) =
      (if G.permRank π (G.avgLeft u) = G.r + 1 then (1 : ℚ) else 0) +
      (if G.permRank π (G.avgRight u) = G.r + 1 then (1 : ℚ) else 0) := by
    simp only [permRhs, u, Int.cast_add]
    congr 1 <;> split_ifs <;> simp
  rw [hM, hR]; ring

private theorem permRandVal_eq_avg (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    (i : Fin G.r) :
    G.permRandVal π i =
      (G.evalPerm π (G.avgLeft (G.randomVertex (π i))) +
        G.evalPerm π (G.avgRight (G.randomVertex (π i)))) / 2 := by
  let u := G.randomVertex (π i)
  have heval_w : ∀ w : Fin G.n,
      (∑ j : Fin G.r, (if G.permRank π w = j.val + 1 then (1 : ℚ) else 0) * G.permRandVal π j) +
      (if G.permRank π w = G.r + 1 then (1 : ℚ) else 0) = G.evalPerm π w := by
    intro w
    unfold evalPerm
    by_cases h0 : G.permRank π w = 0
    · simp [h0]
    · by_cases hlt : G.permRank π w - 1 < G.r
      · have hnt : G.permRank π w ≠ G.r + 1 := by omega
        let j₀ : Fin G.r := ⟨G.permRank π w - 1, hlt⟩
        have hsum_eq : ∑ j : Fin G.r,
            (if G.permRank π w = j.val + 1 then (1 : ℚ) else 0) * G.permRandVal π j =
            ∑ j : Fin G.r, if j = j₀ then G.permRandVal π j else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hiff : G.permRank π w = j.val + 1 ↔ j = j₀ := by
            simp only [Fin.ext_iff, j₀]; omega
          by_cases hj : j = j₀
          · rw [ite_eq_left (hiff.mpr hj), ite_eq_left hj, one_mul]
          · rw [ite_eq_right (fun h => hj (hiff.mp h)), ite_eq_right hj, zero_mul]
        rw [hsum_eq, ite_eq_right hnt, add_zero, ite_eq_right h0, dite_eq_left hlt]
        simp [j₀]
      · have htop : G.permRank π w = G.r + 1 := by have := G.permRank_le π w; omega
        have hne : ∀ j : Fin G.r, G.permRank π w ≠ j.val + 1 := fun j => by omega
        have hsum0 : ∑ j : Fin G.r,
            (if G.permRank π w = j.val + 1 then (1 : ℚ) else 0) * G.permRandVal π j = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (hne j), zero_mul]
        rw [hsum0, zero_add, ite_eq_left htop, ite_eq_right h0, dite_eq_right hlt]
  by_cases hi : i ∈ G.permReach1 π
  · obtain ⟨hA, hb0, hb1⟩ := G.permActiveMatrix_isHalfAvgAbsorbing π
    have hmul := (mmatrix_bareiss_nopivot_bound hA hb0 hb1).2.2.2.1
    have hrow := congrFun hmul i
    have h2x : (halfAvgMMatrixQ (G.permActiveMatrix π) *ᵥ G.permRandVal π) i =
        2 * G.permRandVal π i -
          ∑ j : Fin G.r, (G.permActiveMatrix π i j : ℚ) * G.permRandVal π j := by
      simp only [mulVec, dotProduct, IsHalfAvgAbsorbing.halfAvgMMatrixQ_apply, sub_mul,
        Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    change (halfAvgMMatrixQ (G.permActiveMatrix π) *ᵥ G.permRandVal π) i =
        (G.permActiveRhs π i : ℚ) at hrow
    rw [h2x] at hrow
    have hsum_act : ∑ j : Fin G.r, (G.permActiveMatrix π i j : ℚ) * G.permRandVal π j =
        ∑ j : Fin G.r, (G.permMatrix π i j : ℚ) * G.permRandVal π j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold permActiveMatrix; simp only [Matrix.of_apply, hi, true_and]
      by_cases hj : j ∈ G.permReach1 π
      · rw [ite_eq_left hj]
      · rw [ite_eq_right hj, G.permRandVal_eq_zero_of_notMem π hj]; simp
    rw [hsum_act] at hrow
    have hrhs_eq : (G.permActiveRhs π i : ℚ) = (G.permRhs π i : ℚ) := by
      simp [permActiveRhs, hi]
    rw [hrhs_eq] at hrow
    have hexpand : ∑ j : Fin G.r, (G.permMatrix π i j : ℚ) * G.permRandVal π j +
        (G.permRhs π i : ℚ) = G.evalPerm π (G.avgLeft u) + G.evalPerm π (G.avgRight u) := by
      rw [← heval_w (G.avgLeft u), ← heval_w (G.avgRight u)]
      exact G.sum_permMatrix_add_rhs_eq π i (G.permRandVal π)
    linarith
  · -- Outside `permReach1 π`: neither successor can have rank `r + 1` or rank `j + 1` with
    -- `j ∈ permReach1 π`, so both `evalPerm` values are `0`.
    rw [G.permRandVal_eq_zero_of_notMem π hi]
    have hfix := G.permReachStep_permReach1 π
    have hnot : i ∉ G.permReachStep π (G.permReach1 π) := by rwa [hfix]
    rw [mem_permReachStep_iff, not_or, not_or] at hnot
    have hrhs0 : G.permRhs π i = 0 := by
      have hnn : 0 ≤ G.permRhs π i := by dsimp only [permRhs]; split_ifs <;> norm_num
      omega
    have hzero_w : ∀ w : Fin G.n,
        (w = G.avgLeft u ∨ w = G.avgRight u) → G.evalPerm π w = 0 := by
      intro w hw
      dsimp only [evalPerm]
      by_cases h0 : G.permRank π w = 0
      · rw [ite_eq_left h0]
      · rw [ite_eq_right h0]
        by_cases hlt : G.permRank π w - 1 < G.r
        · rw [dite_eq_left hlt]
          let j : Fin G.r := ⟨G.permRank π w - 1, hlt⟩
          have hj_not : j ∉ G.permReach1 π := by
            intro hjR
            apply hnot.2.2
            refine ⟨j, ?_, hjR⟩
            unfold permMatrix; simp only [Matrix.of_apply]
            have hjeq : G.permRank π w = j.val + 1 := by simp only [j]; omega
            rcases hw with rfl | rfl
            · rw [ite_eq_left hjeq]; split_ifs <;> norm_num
            · rw [ite_eq_left hjeq]; split_ifs <;> norm_num
          exact G.permRandVal_eq_zero_of_notMem π hj_not
        · exfalso
          have htop : G.permRank π w = G.r + 1 := by have := G.permRank_le π w; omega
          have hpos : 0 < G.permRhs π i := by
            dsimp only [permRhs]
            rcases hw with rfl | rfl
            · rw [ite_eq_left htop]; split_ifs <;> norm_num
            · rw [ite_eq_left htop]; split_ifs <;> norm_num
          omega
    rw [hzero_w _ (Or.inl rfl), hzero_w _ (Or.inr rfl)]; norm_num

/-- A witness ordering `ord : Fin G.n → ℕ` and MAX strategy `σ` produced by monotonic nested
attractor BFS for permutation `π`. -/
@[expose] def IsAttrWitness (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    (σ : Fin G.n → Fin G.n) (ord : Fin G.n → ℕ) : Prop :=
  G.IsMaxStrategy σ ∧
  (∀ u, G.vtype u = .max → 0 < G.permRank π u →
    G.permRank π (σ u) = G.permRank π u ∧ ord (σ u) < ord u) ∧
  (∀ u, G.vtype u = .min → 0 < G.permRank π u →
    ∀ w ∈ G.adj u, G.permRank π w = G.permRank π u → ord w < ord u)

/-- The induced MAX strategy `permMaxStrategy G π` and layer-local attractor distance satisfy
`IsAttrWitness G π`. -/
theorem permMaxStrategy_isAttrWitness (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) :
    G.IsAttrWitness π (G.permMaxStrategy π)
      (fun u => G.maxAttrDist (G.permTarget π (G.permRank π u - 1)) u) := by
  refine ⟨G.permMaxStrategy_isMax π, ?_, ?_⟩
  · intro u hu hpos
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    obtain ⟨hdist, hrk'⟩ := G.permMaxStrategy_dist_lt π hu hk
    refine ⟨by omega, ?_⟩
    simpa only [hk, hrk', Nat.succ_sub_one, Nat.add_sub_cancel] using hdist
  · intro u hu hpos w hw hrkw
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hdist := G.permMin_adj_dist_lt π hu hk hw
    simpa only [hk, hrkw, Nat.succ_sub_one, Nat.add_sub_cancel] using hdist

/-- **Strategy-parametric identity `evalPerm G π = chainVal G σ (permMinStrategy G π)`**:
for any attractor witness `(σ, ord)` of `π`, the LP-free permutation valuation equals the exact
Markov-chain valuation of `(σ, permMinStrategy G π)`. -/
theorem evalPerm_eq_chainVal_of_attrWitness {G : SimpleStochasticGame} {π : Equiv.Perm (Fin G.r)}
    {σ : Fin G.n → Fin G.n} {ord : Fin G.n → ℕ} (hw : G.IsAttrWitness π σ ord) :
    G.evalPerm π = G.chainVal σ (G.permMinStrategy π) := by
  let ρ := G.permMinStrategy π
  have ⟨hσ_max, hσ_ord, hmin_ord⟩ := hw
  refine G.chainVal_eq_of_harmonic ?_ ?_
  · intro u hu
    -- Any positive rank layer whose random vertex (if any) reaches `sink1` reaches `sink1`.
    have hrank_reach : ∀ {rk : ℕ}, 0 < rk →
        (∀ v, G.vtype v = .avg → G.permRank π v = rk → v ∈ G.chainReach1 σ ρ) →
        ∀ w, G.permRank π w = rk → w ∈ G.chainReach1 σ ρ := by
      intro rk hrk_pos havg w hrk
      suffices ∀ d, ∀ w, ord w = d → G.permRank π w = rk → w ∈ G.chainReach1 σ ρ from
        this (ord w) w rfl hrk
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro w hd hrkw
        cases ht : G.vtype w with
        | sink0 => have := G.permRank_sink0 π ht; omega
        | sink1 => exact G.sink1_mem_chainReach1 σ ρ ht
        | avg => exact havg w ht hrkw
        | max =>
          obtain ⟨hrk', hlt⟩ := hσ_ord w ht (by omega)
          have hσR := ih (ord (σ w)) (by omega) (σ w) rfl (by omega)
          rw [← G.chainReachStep_chainReach1, mem_chainReachStep_iff]
          exact Or.inr (by simp [ht, hσR])
        | min =>
          have hρrk := (G.permMinStrategy_rank_and_dist π ht).1
          have hlt := hmin_ord w ht (by omega) (ρ w) (G.permMinStrategy_isMin π w ht)
            (by dsimp [ρ]; omega)
          have hρR := ih (ord (ρ w)) (by omega) (ρ w) rfl (by dsimp [ρ]; omega)
          rw [← G.chainReachStep_chainReach1, mem_chainReachStep_iff]
          exact Or.inr (by simp [ht, hρR])
    have htop_reach : ∀ w, G.permRank π w = G.r + 1 → w ∈ G.chainReach1 σ ρ :=
      hrank_reach (Nat.succ_pos _) fun v htv hrkv => by
        obtain ⟨j, hj⟩ := G.exists_randomVertex_eq htv
        have := G.permRank_randomVertex π (π.symm j)
        simp only [Equiv.apply_symm_apply, hj] at this; omega
    have hlayer_reach : ∀ (k : Fin G.r) (w : Fin G.n), G.permRank π w = k.val + 1 →
        G.randomVertex (π k) ∈ G.chainReach1 σ ρ → w ∈ G.chainReach1 σ ρ := fun k w hrkw hR =>
      hrank_reach (Nat.succ_pos _) (fun v htv hrkv => by
        obtain ⟨j, hj⟩ := G.exists_randomVertex_eq htv
        have hjeq : π.symm j = k := by
          have := G.permRank_randomVertex π (π.symm j)
          simp only [Equiv.apply_symm_apply, hj] at this; exact Fin.ext (by omega)
        rwa [show v = G.randomVertex (π k) by rw [← hjeq, Equiv.apply_symm_apply, hj]]) w hrkw
    have havg_step : ∀ (i : Fin G.r),
        (G.avgLeft (G.randomVertex (π i)) ∈ G.chainReach1 σ ρ ∨
          G.avgRight (G.randomVertex (π i)) ∈ G.chainReach1 σ ρ) →
        G.randomVertex (π i) ∈ G.chainReach1 σ ρ := fun i hlr => by
      rw [← G.chainReachStep_chainReach1, mem_chainReachStep_iff]
      exact Or.inr (by simp only [G.vtype_randomVertex]; exact hlr)
    have hrhs_reach : ∀ (i : Fin G.r), 0 < G.permRhs π i →
        G.randomVertex (π i) ∈ G.chainReach1 σ ρ := fun i hpos => by
      have hlr : G.permRank π (G.avgLeft (G.randomVertex (π i))) = G.r + 1 ∨
          G.permRank π (G.avgRight (G.randomVertex (π i))) = G.r + 1 := by
        by_contra hnot; push Not at hnot
        have : G.permRhs π i = 0 := by simp [permRhs, hnot.1, hnot.2]
        omega
      exact havg_step i (hlr.imp (htop_reach _) (htop_reach _))
    have hrand_reach : ∀ t, ∀ i : Fin G.r,
        i ∈ (G.permReachStep π)^[t] (Finset.univ.filter fun j => 0 < G.permRhs π j) →
        G.randomVertex (π i) ∈ G.chainReach1 σ ρ := by
      intro t
      induction t with
      | zero => intro i hi; exact hrhs_reach i (Finset.mem_filter.mp hi).2
      | succ t ih =>
        intro i hi
        rw [Function.iterate_succ_apply', mem_permReachStep_iff] at hi
        rcases hi with h | hpos | ⟨j, hMpos, hj⟩
        · exact ih i h
        · exact hrhs_reach i hpos
        · have hj_R := ih j hj
          have hlr : G.permRank π (G.avgLeft (G.randomVertex (π i))) = j.val + 1 ∨
              G.permRank π (G.avgRight (G.randomVertex (π i))) = j.val + 1 := by
            by_contra hnot; push Not at hnot
            have : G.permMatrix π i j = 0 := by simp [permMatrix, hnot.1, hnot.2]
            omega
          exact havg_step i (hlr.imp (fun h => hlayer_reach j _ h hj_R)
            (fun h => hlayer_reach j _ h hj_R))
    dsimp only [evalPerm]
    by_cases h0 : G.permRank π u = 0
    · rw [ite_eq_left h0]
    · rw [ite_eq_right h0]
      by_cases hlt : G.permRank π u - 1 < G.r
      · rw [dite_eq_left hlt]
        let k : Fin G.r := ⟨G.permRank π u - 1, hlt⟩
        have hk_not : k ∉ G.permReach1 π := fun hkR =>
          hu (hlayer_reach k u (by dsimp [k]; omega) (hrand_reach G.r k hkR))
        exact G.permRandVal_eq_zero_of_notMem π hk_not
      · exfalso
        exact hu (htop_reach u (by have := G.permRank_le π u; omega))
  · intro u _
    cases ht : G.vtype u with
    | sink0 => simp [evalStep, ht, evalPerm, G.permRank_sink0 π ht]
    | sink1 => simp [evalStep, ht, evalPerm, G.permRank_sink1 π ht]
    | max =>
      simp only [evalStep, ht]
      by_cases h0 : G.permRank π u = 0
      · have hle := G.permRank_adj_le_of_max π ht (hσ_max u ht)
        have hσ0 : G.permRank π (σ u) = 0 := by omega
        simp [evalPerm, h0, hσ0]
      · have hσrk := (hσ_ord u ht (Nat.pos_of_ne_zero h0)).1
        simp [evalPerm, hσrk]
    | min =>
      simp only [evalStep, ht]
      have hρrk := (G.permMinStrategy_rank_and_dist π ht).1
      simp [evalPerm, hρrk]
    | avg =>
      obtain ⟨j, hj⟩ := G.exists_randomVertex_eq ht
      have hu_eq : u = G.randomVertex (π (π.symm j)) := by simp [hj]
      rw [hu_eq, G.evalPerm_randomVertex π (π.symm j), G.permRandVal_eq_avg π (π.symm j)]
      simp only [evalStep, G.vtype_randomVertex]

/-- **Exact identity `evalPerm G π = chainVal G (permMaxStrategy G π) (permMinStrategy G π)`**:
the LP-free permutation valuation equals the exact Markov-chain valuation of its induced
attractor strategy pair. -/
theorem evalPerm_eq_chainVal (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) :
    G.evalPerm π = G.chainVal (G.permMaxStrategy π) (G.permMinStrategy π) :=
  G.evalPerm_eq_chainVal_of_attrWitness (G.permMaxStrategy_isAttrWitness π)

/-- Monotonicity of `evalPerm G π` along the permutation order `π`. -/
@[expose] def IsMonotonePerm (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) : Prop :=
  ∀ i j : Fin G.r, i ≤ j →
    G.evalPerm π (G.randomVertex (π i)) ≤ G.evalPerm π (G.randomVertex (π j))

/-- Trap-exclusion predicate for an arbitrary attractor MAX strategy `σ`. -/
@[expose] def NoMinZeroTrapFor (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r))
    (σ : Fin G.n → Fin G.n) : Prop :=
  ∀ S : Finset (Fin G.n), S.Nonempty →
    (∀ u ∈ S, G.vtype u ≠ .sink1 ∧ 0 < G.evalPerm π u) →
    ¬(∀ u ∈ S, match G.vtype u with
      | .sink0 | .sink1 => False
      | .max => σ u ∈ S
      | .min => ∃ w ∈ G.adj u, w ∈ S
      | .avg => G.avgLeft u ∈ S ∧ G.avgRight u ∈ S)

/-- Combinatorial trap-exclusion condition for general (non-stopping) SSGs: under fixed MAX
strategy `permMaxStrategy G π`, there is no nonempty subset `S ⊆ {u ≠ sink1 | evalPerm G π u > 0}`
closed under `permMaxStrategy G π`, all `avg` edges, and at least one `min` edge per `min`
vertex in `S`. -/
@[expose] def NoMinZeroTrap (G : SimpleStochasticGame) (π : Equiv.Perm (Fin G.r)) : Prop :=
  G.NoMinZeroTrapFor π (G.permMaxStrategy π)

private theorem evalPerm_mono_of_rank {G : SimpleStochasticGame} {π : Equiv.Perm (Fin G.r)}
    (hmono : G.IsMonotonePerm π) {u w : Fin G.n} (h : G.permRank π u ≤ G.permRank π w) :
    G.evalPerm π u ≤ G.evalPerm π w := by
  have hbnd_u := G.evalPerm_mem_Icc π u
  have hbnd_w := G.evalPerm_mem_Icc π w
  unfold evalPerm
  by_cases hu0 : G.permRank π u = 0
  · rw [ite_eq_left hu0]; exact hbnd_w.1
  · rw [ite_eq_right hu0]
    have hw0 : G.permRank π w ≠ 0 := by omega
    rw [ite_eq_right hw0]
    by_cases hwlt : G.permRank π w - 1 < G.r
    · have hult : G.permRank π u - 1 < G.r := by omega
      rw [dite_eq_left hult, dite_eq_left hwlt]
      have hle_fin : (⟨G.permRank π u - 1, hult⟩ : Fin G.r) ≤ ⟨G.permRank π w - 1, hwlt⟩ :=
        Fin.le_iff_val_le_val.mpr (by dsimp only; omega)
      have hmo := hmono ⟨G.permRank π u - 1, hult⟩ ⟨G.permRank π w - 1, hwlt⟩ hle_fin
      simpa [G.evalPerm_randomVertex] using hmo
    · rw [dite_eq_right hwlt]
      by_cases hult : G.permRank π u - 1 < G.r
      · rw [dite_eq_left hult]
        simpa [evalPerm, hu0, hult] using hbnd_u.2
      · rw [dite_eq_right hult]

/-- **Strategy-parametric soundness of trap-augmented LP-free characterization**: for any
attractor witness `(σ, ord)` of a monotone permutation `π`, `NoMinZeroTrapFor G π σ` guarantees
that `evalPerm G π` is the exact game value. -/
theorem lpFree_sound_of_attrWitness {G : SimpleStochasticGame} {π : Equiv.Perm (Fin G.r)}
    {σ : Fin G.n → Fin G.n} {ord : Fin G.n → ℕ} (hw : G.IsAttrWitness π σ ord)
    (hmono : G.IsMonotonePerm π) (hnotrap : G.NoMinZeroTrapFor π σ) :
    G.IsGameValue (G.evalPerm π) := by
  let ρ := G.permMinStrategy π
  let v := G.evalPerm π
  have hveq : v = G.chainVal σ ρ := G.evalPerm_eq_chainVal_of_attrWitness hw
  refine ⟨σ, ρ, hw.1, G.permMinStrategy_isMin π, ?_, ?_⟩
  · -- Lower bound: `∀ ρ', v ≤ chainVal σ ρ'` (uses `hmono` and `hnotrap`).
    intro ρ' hρ'
    by_contra hnot
    let z := G.chainVal σ ρ'
    obtain ⟨M, hMpos, hSne, hleM⟩ := exists_argmax_diff_pos hnot
    let S : Finset (Fin G.n) := Finset.univ.filter fun u => v u - z u = M
    refine hnotrap S hSne ?_ ?_
    · intro u huS
      have hdiff : v u - z u = M := (Finset.mem_filter.mp huS).2
      have hz0 : 0 ≤ z u := (G.chainVal_mem_Icc σ ρ' u).1
      refine ⟨fun ht1 => ?_, by linarith⟩
      have hv1 : v u = 1 := by rw [hveq]; exact G.chainVal_sink1 σ ρ ht1
      have hz1 : z u = 1 := G.chainVal_sink1 σ ρ' ht1
      linarith
    · intro u huS
      have hdiff : v u - z u = M := (Finset.mem_filter.mp huS).2
      have hvu := G.chainVal_evalStep σ ρ u
      have hzu := G.chainVal_evalStep σ ρ' u
      rw [← hveq] at hvu
      cases ht : G.vtype u with
      | sink0 =>
        have hv0 : v u = 0 := by simp [v, evalPerm, G.permRank_sink0 π ht]
        have hz0 : 0 ≤ z u := (G.chainVal_mem_Icc σ ρ' u).1
        linarith
      | sink1 =>
        have hv1 : v u = 1 := by rw [hveq]; exact G.chainVal_sink1 σ ρ ht
        have hz1 : z u = 1 := G.chainVal_sink1 σ ρ' ht
        linarith
      | max =>
        simp only [evalStep, ht] at hvu hzu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
      | min =>
        simp only [evalStep, ht] at hzu
        have hmem := hρ' u ht
        have hle_v : v u ≤ v (ρ' u) :=
          evalPerm_mono_of_rank hmono (G.permRank_le_adj_of_min π ht hmem)
        have hle' := hleM (ρ' u)
        exact ⟨ρ' u, hmem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩⟩
      | avg =>
        simp only [evalStep, ht] at hvu hzu
        have hl := hleM (G.avgLeft u); have hr := hleM (G.avgRight u)
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩⟩
  · -- Upper bound: `∀ σ', chainVal σ' ρ ≤ v` (uses only `hmono`).
    intro σ' hσ'
    refine G.chainVal_le_of_argmax_step_le (fun u => (G.evalPerm_mem_Icc π u).1)
      (fun u ht1 => by change v u = 1; rw [hveq]; exact G.chainVal_sink1 σ ρ ht1)
      fun _ _ _ u _ => ?_
    have hvu := G.chainVal_evalStep σ ρ u; rw [← hveq] at hvu
    cases ht : G.vtype u with
    | sink0 | sink1 | min | avg => simp only [evalStep, ht] at hvu ⊢; exact hvu.ge
    | max =>
      simp only [evalStep, ht]
      exact evalPerm_mono_of_rank hmono (G.permRank_adj_le_of_max π ht (hσ' u ht))

/-- **Soundness of trap-augmented LP-free characterization** (general non-stopping SSGs). -/
theorem lpFree_trapAugmented_sound {G : SimpleStochasticGame} {π : Equiv.Perm (Fin G.r)}
    (hmono : G.IsMonotonePerm π) (hnotrap : G.NoMinZeroTrap π) :
    G.IsGameValue (G.evalPerm π) :=
  G.lpFree_sound_of_attrWitness (G.permMaxStrategy_isAttrWitness π) hmono hnotrap

private theorem exists_monotone_perm {r : ℕ} {α : Type*} [LinearOrder α] (f : Fin r → α) :
    ∃ π : Equiv.Perm (Fin r), Monotone (f ∘ π) := by
  induction r with
  | zero => exact ⟨Equiv.refl _, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    let sw : Equiv.Perm (Fin (k + 1)) := Equiv.swap (Fin.last k) m
    let g : Fin k → α := fun i => f (sw i.castSucc)
    obtain ⟨π₀, hπ₀⟩ := ih g
    let π₁ : Equiv.Perm (Fin (k + 1)) :=
      { toFun := Fin.lastCases (Fin.last k) (fun i => (π₀ i).castSucc)
        invFun := Fin.lastCases (Fin.last k) (fun i => (π₀.symm i).castSucc)
        left_inv := fun i => Fin.lastCases (by simp) (fun j => by simp) i
        right_inv := fun i => Fin.lastCases (by simp) (fun j => by simp) i }
    refine ⟨π₁.trans sw, fun a b => ?_⟩
    refine Fin.lastCases ?_ (fun i => ?_) a <;> refine Fin.lastCases ?_ (fun j => ?_) b <;>
      intro hab
    · exact le_rfl
    · exfalso; have : k ≤ j.val := hab; omega
    · simp only [Function.comp_apply, Equiv.trans_apply, π₁, Equiv.coe_fn_mk, Fin.lastCases_last,
        Fin.lastCases_castSucc, sw, Equiv.swap_apply_left]
      exact hm _ (Finset.mem_univ _)
    · simp only [Function.comp_apply, Equiv.trans_apply, π₁, Equiv.coe_fn_mk,
        Fin.lastCases_castSucc]
      exact hπ₀ (Fin.le_iff_val_le_val.mpr (by simpa using hab))

private theorem noMinZeroTrapFor_of_avgEscape {G : SimpleStochasticGame}
    {π : Equiv.Perm (Fin G.r)} {σ : Fin G.n → Fin G.n} {ord : Fin G.n → ℕ}
    (hw : G.IsAttrWitness π σ ord)
    (havg_esc : ∀ i : Fin G.r, 0 < G.evalPerm π (G.randomVertex (π i)) →
      i.val + 1 < G.permRank π (G.avgLeft (G.randomVertex (π i))) ∨
      i.val + 1 < G.permRank π (G.avgRight (G.randomVertex (π i)))) :
    G.NoMinZeroTrapFor π σ := by
  intro S hSne hSpos hSclosed
  obtain ⟨u₁, hu₁S, hmax_rk⟩ := Finset.exists_max_image S (G.permRank π) hSne
  set rk := G.permRank π u₁
  have hrk_pos : 0 < rk := by
    by_contra h0
    have hrk0 : G.permRank π u₁ = 0 := by omega
    have hv0 : G.evalPerm π u₁ = 0 := by simp [evalPerm, hrk0]
    linarith [(hSpos u₁ hu₁S).2]
  obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hrk_pos.ne'
  let S_top := S.filter fun u => G.permRank π u = k + 1
  have hStop_ne : S_top.Nonempty := ⟨u₁, Finset.mem_filter.mpr ⟨hu₁S, hk_eq⟩⟩
  obtain ⟨u, hu_top, hmin_ord⟩ := Finset.exists_min_image S_top ord hStop_ne
  have huS : u ∈ S := (Finset.mem_filter.mp hu_top).1
  have hu_rk : G.permRank π u = k + 1 := (Finset.mem_filter.mp hu_top).2
  have hcl := hSclosed u huS
  cases htu : G.vtype u with
  | sink0 => simp only [htu] at hcl
  | sink1 => exact (hSpos u huS).1 htu
  | max =>
    simp only [htu] at hcl
    obtain ⟨hrk', hlt⟩ := hw.2.1 u htu (by omega)
    have := hmin_ord (σ u) (Finset.mem_filter.mpr ⟨hcl, by omega⟩)
    omega
  | min =>
    simp only [htu] at hcl
    obtain ⟨w, hw_adj, hwS⟩ := hcl
    have hw_ge := G.permRank_le_adj_of_min π htu hw_adj
    have hw_le : G.permRank π w ≤ k + 1 := by have := hmax_rk w hwS; omega
    have hw_rk : G.permRank π w = k + 1 := by omega
    have hlt := hw.2.2 u htu (by omega) w hw_adj (by omega)
    have := hmin_ord w (Finset.mem_filter.mpr ⟨hwS, hw_rk⟩)
    omega
  | avg =>
    simp only [htu] at hcl
    obtain ⟨j, hj⟩ := G.exists_randomVertex_eq htu
    let i := π.symm j
    have hu_eq : G.randomVertex (π i) = u := by simp [i, hj]
    have hik : i.val = k := by
      have := G.permRank_randomVertex π i; rw [hu_eq] at this; omega
    have hpos_i : 0 < G.evalPerm π (G.randomVertex (π i)) := by rw [hu_eq]; exact (hSpos u huS).2
    have hesc := havg_esc i hpos_i
    rw [hu_eq, hik] at hesc
    rcases hesc with hl | hr
    · have := hmax_rk (G.avgLeft u) hcl.1; omega
    · have := hmax_rk (G.avgRight u) hcl.2; omega

private theorem lpFree_trapAugmented_complete_aux (G : SimpleStochasticGame) :
    ∃ π : Equiv.Perm (Fin G.r),
      G.IsMonotonePerm π ∧ G.NoMinZeroTrap π ∧ G.IsGameValue (G.evalPerm π) ∧
      ∀ i : Fin G.r, 0 < G.evalPerm π (G.randomVertex (π i)) →
        i.val + 1 < G.permRank π (G.avgLeft (G.randomVertex (π i))) ∨
        i.val + 1 < G.permRank π (G.avgRight (G.randomVertex (π i))) := by
  classical
  obtain ⟨v, hv⟩ := G.exists_gameValue
  obtain ⟨σ, ρ, hσ, hρ, hmin, hmax⟩ := hv
  have hveq : v = G.chainVal σ ρ := funext fun u => le_antisymm (hmin ρ hρ u) (hmax σ hσ u)
  have hbell := G.isGameValue_bellmanOp ⟨σ, ρ, hσ, hρ, hmin, hmax⟩
  have hmem := G.isGameValue_mem_Icc ⟨σ, ρ, hσ, hρ, hmin, hmax⟩
  -- For any `c > 0`, define the level-set reachability sequence `reachSeq c t` into
  -- `H_c = {u | v u > c} ∪ {sink1}` under `σ`.
  let H : ℚ → Finset (Fin G.n) := fun c =>
    Finset.univ.filter fun u => c < v u ∨ G.vtype u = .sink1
  let reachStep : ℚ → Finset (Fin G.n) → Finset (Fin G.n) := fun c S =>
    Finset.univ.filter fun u =>
      u ∈ S ∨
      (v u = c ∧ match G.vtype u with
        | .sink0 => False
        | .sink1 => True
        | .max => σ u ∈ S
        | .min => ∀ w ∈ G.adj u, w ∈ S
        | .avg => G.avgLeft u ∈ S ∨ G.avgRight u ∈ S)
  have hreach_inc : ∀ c S, S ⊆ reachStep c S := fun c S u hu =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inl hu⟩
  have hreach_fix : ∀ c, reachStep c ((reachStep c)^[G.n] (H c)) = (reachStep c)^[G.n] (H c) :=
    fun c => by simpa [Fintype.card_fin] using iterate_fixed_of_card (hreach_inc c) (H c)
  -- Every vertex `u` with `v u = c > 0` enters `(reachStep c)^[G.n] (H c)`.
  have hreach_all : ∀ c, 0 < c → ∀ u, v u = c → u ∈ (reachStep c)^[G.n] (H c) := by
    intro c hc
    set R := (reachStep c)^[G.n] (H c)
    let S := Finset.univ.filter fun u => v u = c ∧ u ∉ R
    by_contra hnot; push Not at hnot
    obtain ⟨u₀, hu₀_v, hu₀_nR⟩ := hnot
    have hSne : S.Nonempty := ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hu₀_v, hu₀_nR⟩⟩
    -- Build a MIN strategy `ρ'` trapping `S` inside `S`.
    have hmin_esc : ∀ u ∈ S, G.vtype u = .min → ∃ w ∈ G.adj u, w ∈ S := by
      intro u huS htu
      have ⟨hvu, hu_nR⟩ := (Finset.mem_filter.mp huS).2
      have hu_nstep : u ∉ reachStep c R := by rwa [hreach_fix c]
      have hnot_all : ¬(∀ w ∈ G.adj u, w ∈ R) := fun hall =>
        hu_nstep (Finset.mem_filter.mpr
          ⟨Finset.mem_univ u, Or.inr ⟨hvu, by simpa [htu] using hall⟩⟩)
      push Not at hnot_all
      obtain ⟨w, hw_adj, hw_nR⟩ := hnot_all
      have hw_ge : c ≤ v w := by
        have hb := congrFun hbell u; simp only [bellmanOp, htu] at hb
        rw [← hvu, ← hb]; exact Finset.inf'_le v (List.mem_toFinset.mpr hw_adj)
      have hw_le : v w ≤ c := by
        by_contra hgt; push Not at hgt
        exact hw_nR (iterate_mono_subset (hreach_inc c) (H c) G.n
          (Finset.mem_filter.mpr ⟨Finset.mem_univ w, Or.inl hgt⟩))
      exact ⟨w, hw_adj, Finset.mem_filter.mpr ⟨Finset.mem_univ w, le_antisymm hw_le hw_ge, hw_nR⟩⟩
    let ρ' : Fin G.n → Fin G.n := fun u =>
      if h : u ∈ S ∧ G.vtype u = .min then Classical.choose (hmin_esc u h.1 h.2)
      else ρ u
    have hρ' : G.IsMinStrategy ρ' := fun u htu => by
      dsimp only [ρ']
      by_cases huS : u ∈ S
      · rw [dite_eq_left ⟨huS, htu⟩]; exact (Classical.choose_spec (hmin_esc u huS htu)).1
      · rw [dite_eq_right (fun h => huS h.1)]; exact hρ u htu
    have hns : ∀ u ∈ S, G.vtype u ≠ .sink1 := fun u huS ht1 =>
      (Finset.mem_filter.mp huS).2.2 (iterate_mono_subset (hreach_inc c) (H c) G.n
        (Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inr ht1⟩))
    have hclosed : ∀ u ∈ S, match G.vtype u with
        | .sink0 | .sink1 => True
        | .max => σ u ∈ S
        | .min => ρ' u ∈ S
        | .avg => G.avgLeft u ∈ S ∧ G.avgRight u ∈ S := by
      intro u huS
      have ⟨hvu, hu_nR⟩ := (Finset.mem_filter.mp huS).2
      have hu_nstep : u ∉ reachStep c R := by rwa [hreach_fix c]
      have hev := G.chainVal_evalStep σ ρ u; rw [← hveq] at hev
      cases htu : G.vtype u with
      | sink0 | sink1 => trivial
      | max =>
        simp only [evalStep, htu] at hev
        have hσ_nR : σ u ∉ R := fun hσR =>
          hu_nstep (Finset.mem_filter.mpr
            ⟨Finset.mem_univ u, Or.inr ⟨hvu, by simpa [htu] using hσR⟩⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith, hσ_nR⟩
      | min =>
        dsimp only [ρ']; rw [dite_eq_left ⟨huS, htu⟩]
        exact (Classical.choose_spec (hmin_esc u huS htu)).2
      | avg =>
        simp only [evalStep, htu] at hev
        have hl_nR : G.avgLeft u ∉ R := fun hlR =>
          hu_nstep (Finset.mem_filter.mpr
            ⟨Finset.mem_univ u, Or.inr ⟨hvu, by simpa [htu] using Or.inl hlR⟩⟩)
        have hr_nR : G.avgRight u ∉ R := fun hrR =>
          hu_nstep (Finset.mem_filter.mpr
            ⟨Finset.mem_univ u, Or.inr ⟨hvu, by simpa [htu] using Or.inr hrR⟩⟩)
        have hl_le : v (G.avgLeft u) ≤ c := by
          by_contra hgt; push Not at hgt
          exact hl_nR (iterate_mono_subset (hreach_inc c) (H c) G.n
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hgt⟩))
        have hr_le : v (G.avgRight u) ≤ c := by
          by_contra hgt; push Not at hgt
          exact hr_nR (iterate_mono_subset (hreach_inc c) (H c) G.n
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hgt⟩))
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith, hl_nR⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith, hr_nR⟩⟩
    have hnotR1 := G.chainVal_eq_zero_of_closed_avoid_sink1 hns hclosed u₀
      (Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hu₀_v, hu₀_nR⟩)
    have hz0 : G.chainVal σ ρ' u₀ = 0 := G.chainVal_eq_zero_of_notMem σ ρ' hnotR1
    have hge := hmin ρ' hρ' u₀
    linarith
  -- Define the level-set attractor distance `lvlDist u` (for `v u > 0`).
  let lvlDist : Fin G.n → ℕ := fun u =>
    if h : ∃ t, u ∈ (reachStep (v u))^[t] (H (v u)) then Nat.find h else G.n + 1
  -- Sort `Fin G.r` lexicographically by `(v (randomVertex j), -lvlDist (randomVertex j))`.
  let key : Fin G.r → Lex (ℚ × ℤ) := fun j =>
    let u := G.randomVertex j
    toLex (v u, -(lvlDist u : ℤ))
  obtain ⟨π, hπ_mono⟩ := exists_monotone_perm key
  have hπ_v : ∀ {i j : Fin G.r}, i ≤ j →
      v (G.randomVertex (π i)) ≤ v (G.randomVertex (π j)) := by
    intro i j hij
    have h := Prod.Lex.le_iff.mp (hπ_mono hij)
    rcases h with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq
  have hπ_tie : ∀ {i j : Fin G.r}, i ≤ j →
      v (G.randomVertex (π i)) = v (G.randomVertex (π j)) →
      lvlDist (G.randomVertex (π j)) ≤ lvlDist (G.randomVertex (π i)) := by
    intro i j hij heq
    have h := Prod.Lex.le_iff.mp (hπ_mono hij)
    rcases h with hlt | ⟨_, h2⟩
    · exact absurd heq (ne_of_lt hlt)
    · dsimp only [key, Function.comp_apply, ofLex_toLex] at h2; omega
  -- Key properties of the nested MAX-attractors `permAttr G π k` for this `π`!
  -- 1. Upper containment: `permAttr G π k ⊆ {u | v u ≥ c}` whenever every `w ∈ permTarget G π k`
  --    has `v w ≥ c`.
  have hattr_v_ge : ∀ (T : Finset (Fin G.n)) (c : ℚ), (∀ w ∈ T, c ≤ v w) →
      ∀ u ∈ G.maxAttr T, c ≤ v u := by
    intro T c hc
    have haux : ∀ t, ∀ u ∈ (G.maxAttrStep)^[t] T, c ≤ v u := by
      intro t
      induction t with
      | zero => exact hc
      | succ t ih =>
        intro u hu
        rw [Function.iterate_succ_apply', mem_maxAttrStep_iff] at hu
        rcases hu with h | h
        · exact ih u h
        · have hb := congrFun hbell u
          cases htu : G.vtype u with
          | sink0 | sink1 | avg => simp only [htu] at h
          | max =>
            simp only [htu] at h; obtain ⟨w, hw_adj, hw_t⟩ := h
            simp only [bellmanOp, htu] at hb
            rw [← hb]; exact (ih w hw_t).trans (Finset.le_sup' v (List.mem_toFinset.mpr hw_adj))
          | min =>
            simp only [htu] at h
            simp only [bellmanOp, htu] at hb
            rw [← hb]; exact Finset.le_inf' _ _ fun w hw => ih w (h w (List.mem_toFinset.mp hw))
    exact haux G.n
  -- 2. Lower containment: for any `k ≤ G.r` and threshold `(c, d)` with `0 < c`, every vertex `u`
  --    with `v u > c`, OR (`v u = c` and `lvlDist u < d`), is in `permAttr G π k` provided every
  --    `avg` vertex satisfying that condition is in `permTarget G π k`!
  have hattr_lower : ∀ (k : ℕ) (c : ℚ) (d : ℕ), 0 < c →
      (∀ i : Fin G.r, (c < v (G.randomVertex (π i)) ∨
        (v (G.randomVertex (π i)) = c ∧ lvlDist (G.randomVertex (π i)) < d)) → k ≤ i.val) →
      ∀ u : Fin G.n, (c < v u ∨ (v u = c ∧ lvlDist u < d)) → u ∈ G.permAttr π k := by
    intro k c d hc havg_in
    -- Induct over all distinct values `val > c` in the finite image of `v`, and then on `lvlDist`.
    have hstep_level : ∀ (c' : ℚ) (d' : ℕ), 0 < c' →
        (∀ w, c' < v w → w ∈ G.permAttr π k) →
        (∀ i : Fin G.r, v (G.randomVertex (π i)) = c' → lvlDist (G.randomVertex (π i)) < d' →
          k ≤ i.val) →
        ∀ t < d', ∀ u, u ∈ (reachStep c')^[t] (H c') → u ∈ G.permAttr π k := by
      intro c' d' hc' habove havg_lvl t
      induction t with
      | zero =>
        intro _ u hu
        have hH := (Finset.mem_filter.mp hu).2
        rcases hH with hgt | ht1
        · exact habove u hgt
        · exact G.subset_maxAttr _ ((G.mem_permTarget_iff π k u).mpr (Or.inl ht1))
      | succ t ih =>
        intro ht_lt u hu_orig
        have hu := hu_orig
        rw [Function.iterate_succ_apply'] at hu
        have hu' := (Finset.mem_filter.mp hu).2
        rcases hu' with hprev | ⟨hvu, hstep⟩
        · exact ih (by omega) u hprev
        · cases htu : G.vtype u with
          | sink0 => simp only [htu] at hstep
          | sink1 => exact G.subset_maxAttr _ ((G.mem_permTarget_iff π k u).mpr (Or.inl htu))
          | max =>
            simp only [htu] at hstep
            have hσ_in := ih (by omega) (σ u) hstep
            rw [permAttr, ← G.maxAttr_fixed, mem_maxAttrStep_iff]
            exact Or.inr (by simp only [htu]; exact ⟨σ u, hσ u htu, hσ_in⟩)
          | min =>
            simp only [htu] at hstep
            rw [permAttr, ← G.maxAttr_fixed, mem_maxAttrStep_iff]
            exact Or.inr (by simp only [htu]; exact fun w hw => ih (by omega) w (hstep w hw))
          | avg =>
            obtain ⟨j, hj⟩ := G.exists_randomVertex_eq htu
            let i := π.symm j
            have hu_eq : G.randomVertex (π i) = u := by simp [i, hj]
            have hld_le : lvlDist u ≤ t + 1 := by
              have hex : ∃ s, u ∈ (reachStep (v u))^[s] (H (v u)) := ⟨t + 1, hvu ▸ hu_orig⟩
              dsimp only [lvlDist]; rw [dite_eq_left hex]
              exact Nat.find_min' hex (hvu ▸ hu_orig)
            have hi_ge : k ≤ i.val := havg_lvl i (by rw [hu_eq]; exact hvu) (by rw [hu_eq]; omega)
            exact G.subset_maxAttr _ ((G.mem_permTarget_iff π k u).mpr (Or.inr ⟨i, hi_ge, hu_eq⟩))
    -- First prove `∀ u, c < v u → u ∈ permAttr G π k` by strong induction on `|{w | v w > v u}|`.
    have habove_c : ∀ m, ∀ u, c < v u →
        (Finset.univ.filter fun w => v u < v w).card = m → u ∈ G.permAttr π k := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro u hcu hcard
        have hu_reach := hreach_all (v u) (by linarith) u rfl
        have habove : ∀ w, v u < v w → w ∈ G.permAttr π k := by
          intro w hvw
          have hsub : (Finset.univ.filter fun x => v w < v x) ⊂
              (Finset.univ.filter fun x => v u < v x) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x,
              lt_trans hvw (Finset.mem_filter.mp hx).2⟩, fun heq => ?_⟩
            have hmem : w ∈ Finset.univ.filter fun x => v u < v x :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ w, hvw⟩
            rw [← heq, Finset.mem_filter] at hmem
            exact lt_irrefl _ hmem.2
          exact ih _ (hcard ▸ Finset.card_lt_card hsub) w (lt_trans hcu hvw) rfl
        exact hstep_level (v u) (G.n + 1) (by linarith) habove
          (fun i hi _ => havg_in i (Or.inl (by linarith))) G.n (Nat.lt_succ_self G.n) u hu_reach
    intro u hu
    rcases hu with hgt | ⟨hvu, hlt⟩
    · exact habove_c _ u hgt rfl
    · have hex : ∃ s, u ∈ (reachStep c)^[s] (H c) := ⟨G.n, hreach_all c hc u hvu⟩
      have hld : lvlDist u = Nat.find hex := by
        dsimp only [lvlDist]; rw [hvu, dite_eq_left hex]
      have hmem_f : u ∈ (reachStep c)^[Nat.find hex] (H c) := Nat.find_spec hex
      exact hstep_level c d hc (fun w hw => habove_c _ w hw rfl)
        (fun i hi hli => havg_in i (Or.inr ⟨hi, hli⟩)) (Nat.find hex) (by omega) u hmem_f
  -- 3. `v` is constant on every layer `permRank G π u`, and `v (a_i) > 0 → i ∈ permReach1 π`!
  have hv_layer : ∀ u,
      (G.permRank π u = 0 → v u = 0) ∧
      (G.permRank π u = G.r + 1 → v u = 1) ∧
      (∀ i : Fin G.r, G.permRank π u = i.val + 1 → v u = v (G.randomVertex (π i))) := by
    intro u
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      have hnn := (hmem u).1
      by_contra hne
      have hpos : 0 < v u := lt_of_le_of_ne hnn (Ne.symm hne)
      have hu_in : u ∈ G.permAttr π 0 :=
        hattr_lower 0 (v u / 2) 0 (by linarith) (fun _ _ => Nat.zero_le _) u (Or.inl (by linarith))
      have := (G.lt_permRank_iff_mem_permAttr π u (Nat.zero_le G.r)).mpr hu_in
      omega
    · intro htop
      have hle := (hmem u).2
      have hu_in : u ∈ G.permAttr π G.r :=
        (G.lt_permRank_iff_mem_permAttr π u le_rfl).mp (by omega)
      have hge : 1 ≤ v u := hattr_v_ge (G.permTarget π G.r) 1 (fun w hw => by
        rw [mem_permTarget_iff] at hw
        rcases hw with ht1 | ⟨j, hj, _⟩
        · rw [hveq, G.chainVal_sink1 σ ρ ht1]
        · omega) u hu_in
      linarith
    · intro i hrk
      have hu_in : u ∈ G.permAttr π i.val :=
        (G.lt_permRank_iff_mem_permAttr π u (Nat.le_of_lt i.isLt)).mp (by omega)
      have hge' : v (G.randomVertex (π i)) ≤ v u :=
        hattr_v_ge (G.permTarget π i.val) (v (G.randomVertex (π i))) (fun w hw => by
          rw [mem_permTarget_iff] at hw
          rcases hw with ht1 | ⟨j, hj, rfl⟩
          · rw [show v w = 1 by rw [hveq, G.chainVal_sink1 σ ρ ht1]]; exact (hmem _).2
          · exact hπ_v (Fin.le_iff_val_le_val.mpr hj)) u hu_in
      have hle' : v u ≤ v (G.randomVertex (π i)) := by
        by_contra hgt; push Not at hgt
        have hpos : 0 < v u := lt_of_le_of_lt (hmem _).1 hgt
        let c := (v (G.randomVertex (π i)) + v u) / 2
        have hc_pos : 0 < c := by dsimp [c]; linarith [(hmem (G.randomVertex (π i))).1]
        have hu_next : u ∈ G.permAttr π (i.val + 1) :=
          hattr_lower (i.val + 1) c 0 hc_pos (fun j hj => by
            rcases hj with hlt | ⟨_, h0⟩
            · by_contra hle_j; push Not at hle_j
              have hj_le : j ≤ i := Fin.le_iff_val_le_val.mpr (by omega)
              have hvk := hπ_v hj_le
              dsimp only [c] at hlt
              linarith
            · omega) u (Or.inl (by dsimp [c]; linarith))
        have := (G.lt_permRank_iff_mem_permAttr π u (Nat.succ_le_of_lt i.isLt)).mpr hu_next
        omega
      exact le_antisymm hle' hge'
  -- 4. Every `i : Fin G.r` with `0 < v (randomVertex (π i))` has an outgoing edge to rank `> i + 1`
  --    (so `i ∈ permReach1 π` and NO `avg` vertex of rank `i + 1` can be in a max-rank trap!).
  have havg_escape : ∀ i : Fin G.r, 0 < v (G.randomVertex (π i)) →
      i.val + 1 < G.permRank π (G.avgLeft (G.randomVertex (π i))) ∨
      i.val + 1 < G.permRank π (G.avgRight (G.randomVertex (π i))) := by
    intro i hpos
    let u := G.randomVertex (π i)
    let c := v u
    have hex : ∃ s, u ∈ (reachStep c)^[s] (H c) := ⟨G.n, hreach_all c hpos u rfl⟩
    have hld : lvlDist u = Nat.find hex := by dsimp only [lvlDist]; rw [dite_eq_left hex]
    have hmem_f : u ∈ (reachStep c)^[Nat.find hex] (H c) := Nat.find_spec hex
    have hu_notH : u ∉ H c := by
      simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
      refine ⟨lt_irrefl c, ?_⟩
      have := G.vtype_randomVertex (π i); rw [this]; decide
    have hf_pos : 0 < Nat.find hex := by
      cases hz : Nat.find hex with
      | zero => rw [hz] at hmem_f; exact absurd hmem_f hu_notH
      | succ _ => exact Nat.succ_pos _
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hf_pos.ne'
    have hu_nott : u ∉ (reachStep c)^[t] (H c) := Nat.find_min hex (by omega)
    have hu_step : u ∈ reachStep c ((reachStep c)^[t] (H c)) := by
      simpa [ht, Function.iterate_succ_apply'] using hmem_f
    have hstep' := ((Finset.mem_filter.mp hu_step).2).resolve_left hu_nott
    have htu : G.vtype u = .avg := G.vtype_randomVertex (π i)
    simp only [htu] at hstep'
    have hwin : ∀ w : Fin G.n, w ∈ (reachStep c)^[t] (H c) → i.val + 1 < G.permRank π w := by
      intro w hwt
      have hw_in : w ∈ G.permAttr π (i.val + 1) := by
        -- Every `j` with `v (a_j) > c` or (`v (a_j) = c` and `lvlDist < lvlDist u`) has `i < j`.
        have havg_cond : ∀ j : Fin G.r, (c < v (G.randomVertex (π j)) ∨
            (v (G.randomVertex (π j)) = c ∧ lvlDist (G.randomVertex (π j)) < lvlDist u)) →
            i.val + 1 ≤ j.val := by
          intro j hj
          by_contra hle; push Not at hle
          have hj_le : j ≤ i := Fin.le_iff_val_le_val.mpr (by omega)
          rcases hj with hgt | ⟨heq, hlt⟩
          · have := hπ_v hj_le; dsimp only [c, u] at hgt; linarith
          · have := hπ_tie hj_le (by dsimp only [c, u] at heq; exact heq)
            dsimp only [u] at hlt; omega
        by_cases hvw : c < v w
        · exact hattr_lower (i.val + 1) c (lvlDist u) hpos havg_cond w (Or.inl hvw)
        · have hw_eq : v w = c ∨ G.vtype w = .sink1 := by
            have haux : ∀ s, ∀ x ∈ (reachStep c)^[s] (H c),
                c < v x ∨ v x = c ∨ G.vtype x = .sink1 := by
              intro s
              induction s with
              | zero =>
                intro x hx
                rcases (Finset.mem_filter.mp hx).2 with h1 | h2
                · exact Or.inl h1
                · exact Or.inr (Or.inr h2)
              | succ s ih =>
                intro x hx
                rw [Function.iterate_succ_apply'] at hx
                rcases (Finset.mem_filter.mp hx).2 with hprev | ⟨hvx, _⟩
                · exact ih x hprev
                · exact Or.inr (Or.inl hvx)
            rcases haux t w hwt with h1 | h2
            · exact absurd h1 hvw
            · exact h2
          rcases hw_eq with hvc | hts1
          · have hex_w : ∃ s, w ∈ (reachStep (v w))^[s] (H (v w)) := ⟨t, hvc ▸ hwt⟩
            have hld_w : lvlDist w ≤ t := by
              dsimp only [lvlDist]; rw [dite_eq_left hex_w]
              exact Nat.find_min' hex_w (hvc ▸ hwt)
            exact hattr_lower (i.val + 1) c (lvlDist u) hpos havg_cond w
              (Or.inr ⟨hvc, by omega⟩)
          · exact G.subset_maxAttr _ ((G.mem_permTarget_iff π (i.val + 1) w).mpr (Or.inl hts1))
      exact (G.lt_permRank_iff_mem_permAttr π w (Nat.succ_le_of_lt i.isLt)).mpr hw_in
    rcases hstep'.2 with hl | hr
    · exact Or.inl (hwin _ hl)
    · exact Or.inr (hwin _ hr)
  -- 5. Hence every `i` with `v (a_i) > 0` lies in `permReach1 π` (backward induction on `r - i`).
  have hpos_mem_reach : ∀ d, ∀ i : Fin G.r, G.r - i.val ≤ d →
      0 < v (G.randomVertex (π i)) → i ∈ G.permReach1 π := by
    intro d
    induction d with
    | zero => intro i hi; omega
    | succ d ih =>
      intro i hi hpos
      have hesc := havg_escape i hpos
      let u := G.randomVertex (π i)
      have hfrom : ∀ w : Fin G.n, (w = G.avgLeft u ∨ w = G.avgRight u) →
          i.val + 1 < G.permRank π w → i ∈ G.permReach1 π := by
        intro w hw hrk
        by_cases htop : G.permRank π w = G.r + 1
        · rw [← G.permReachStep_permReach1, mem_permReachStep_iff]
          refine Or.inr (Or.inl ?_)
          dsimp only [permRhs]
          rcases hw with rfl | rfl
          · rw [ite_eq_left htop]; split_ifs <;> norm_num
          · rw [ite_eq_left htop]; split_ifs <;> norm_num
        · have hlt : G.permRank π w - 1 < G.r := by have := G.permRank_le π w; omega
          let j : Fin G.r := ⟨G.permRank π w - 1, hlt⟩
          have hj_gt : i.val < j.val := by simp only [j]; omega
          have hj_pos : 0 < v (G.randomVertex (π j)) := by
            have hle := hπ_v (Fin.le_iff_val_le_val.mpr (Nat.le_of_lt hj_gt))
            linarith
          have hj_R := ih j (by omega) hj_pos
          rw [← G.permReachStep_permReach1, mem_permReachStep_iff]
          refine Or.inr (Or.inr ⟨j, ?_, hj_R⟩)
          dsimp only [permMatrix]; simp only [Matrix.of_apply]
          have hjeq : G.permRank π w = j.val + 1 := by simp only [j]; omega
          rcases hw with rfl | rfl
          · rw [ite_eq_left hjeq]; split_ifs <;> norm_num
          · rw [ite_eq_left hjeq]; split_ifs <;> norm_num
      rcases hesc with hl | hr
      · exact hfrom _ (Or.inl rfl) hl
      · exact hfrom _ (Or.inr rfl) hr
  -- 6. Show `evalPerm G π = v` by uniqueness of the solution to `(2I - permActiveMatrix) x = b`.
  have heval_eq : G.evalPerm π = v := by
    obtain ⟨hA, hb0, hb1⟩ := G.permActiveMatrix_isHalfAvgAbsorbing π
    have hrand_eq : G.permRandVal π = fun i => v (G.randomVertex (π i)) := by
      have hmul_v : halfAvgMMatrixQ (G.permActiveMatrix π) *ᵥ (fun i => v (G.randomVertex (π i))) =
          fun i => (G.permActiveRhs π i : ℚ) := by
        funext i
        have h2x : (halfAvgMMatrixQ (G.permActiveMatrix π) *ᵥ
            (fun j => v (G.randomVertex (π j)))) i =
            2 * v (G.randomVertex (π i)) -
              ∑ j : Fin G.r, (G.permActiveMatrix π i j : ℚ) * v (G.randomVertex (π j)) := by
          simp only [mulVec, dotProduct, IsHalfAvgAbsorbing.halfAvgMMatrixQ_apply, sub_mul,
            Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
            ↓reduceIte]
        rw [h2x]
        by_cases hi : i ∈ G.permReach1 π
        · have hv_zero_out : ∀ j : Fin G.r,
              j ∉ G.permReach1 π → v (G.randomVertex (π j)) = 0 := by
            intro j hj
            have hnn := (hmem (G.randomVertex (π j))).1
            by_contra hne
            exact hj (hpos_mem_reach G.r j (Nat.sub_le _ _) (lt_of_le_of_ne hnn (Ne.symm hne)))
          have hsum_eq : ∑ j : Fin G.r,
              (G.permActiveMatrix π i j : ℚ) * v (G.randomVertex (π j)) =
              ∑ j : Fin G.r, (G.permMatrix π i j : ℚ) * v (G.randomVertex (π j)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            unfold permActiveMatrix; simp only [Matrix.of_apply, hi, true_and]
            by_cases hj : j ∈ G.permReach1 π
            · rw [ite_eq_left hj]
            · rw [ite_eq_right hj, hv_zero_out j hj]; simp
          rw [hsum_eq]
          have hrhs_eq : (G.permActiveRhs π i : ℚ) = (G.permRhs π i : ℚ) := by
            simp [permActiveRhs, hi]
          rw [hrhs_eq]
          let u := G.randomVertex (π i)
          have hvu_w : ∀ w : Fin G.n,
              (∑ j : Fin G.r, (if G.permRank π w = j.val + 1 then (1 : ℚ) else 0) *
                v (G.randomVertex (π j))) +
              (if G.permRank π w = G.r + 1 then (1 : ℚ) else 0) = v w := by
            intro w
            by_cases h0 : G.permRank π w = 0
            · have hne : ∀ j : Fin G.r, G.permRank π w ≠ j.val + 1 := fun j => by omega
              have hnt : G.permRank π w ≠ G.r + 1 := by omega
              simp [hne, hnt, (hv_layer w).1 h0]
            · by_cases hlt : G.permRank π w - 1 < G.r
              · have hnt : G.permRank π w ≠ G.r + 1 := by omega
                let j₀ : Fin G.r := ⟨G.permRank π w - 1, hlt⟩
                have hsum_j : ∑ j : Fin G.r,
                    (if G.permRank π w = j.val + 1 then (1 : ℚ) else 0) *
                      v (G.randomVertex (π j)) =
                    ∑ j : Fin G.r, if j = j₀ then v (G.randomVertex (π j)) else 0 := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  have hiff : G.permRank π w = j.val + 1 ↔ j = j₀ := by
                    simp only [Fin.ext_iff, j₀]; omega
                  by_cases hj : j = j₀
                  · rw [ite_eq_left (hiff.mpr hj), ite_eq_left hj, one_mul]
                  · rw [ite_eq_right (fun h => hj (hiff.mp h)), ite_eq_right hj, zero_mul]
                rw [hsum_j, ite_eq_right hnt, add_zero]
                simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
                exact ((hv_layer w).2.2 j₀ (by simp only [j₀]; omega)).symm
              · have htop : G.permRank π w = G.r + 1 := by have := G.permRank_le π w; omega
                have hne : ∀ j : Fin G.r, G.permRank π w ≠ j.val + 1 := fun j => by omega
                have hsum0 : ∑ j : Fin G.r,
                    (if G.permRank π w = j.val + 1 then (1 : ℚ) else 0) *
                      v (G.randomVertex (π j)) = 0 :=
                  Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (hne j), zero_mul]
                rw [hsum0, zero_add, ite_eq_left htop, (hv_layer w).2.1 htop]
          have hbu := congrFun hbell u
          have htu_avg : G.vtype u = .avg := G.vtype_randomVertex (π i)
          simp only [bellmanOp, htu_avg] at hbu
          have hexp : ∑ j : Fin G.r, (G.permMatrix π i j : ℚ) * v (G.randomVertex (π j)) +
              (G.permRhs π i : ℚ) = v (G.avgLeft u) + v (G.avgRight u) := by
            rw [← hvu_w (G.avgLeft u), ← hvu_w (G.avgRight u)]
            exact G.sum_permMatrix_add_rhs_eq π i fun j => v (G.randomVertex (π j))
          dsimp only [u] at hbu hexp; linarith
        · have hv0 : v (G.randomVertex (π i)) = 0 := by
            have hnn := (hmem (G.randomVertex (π i))).1
            by_contra hne
            exact hi (hpos_mem_reach G.r i (Nat.sub_le _ _) (lt_of_le_of_ne hnn (Ne.symm hne)))
          have hA0 : ∀ j, G.permActiveMatrix π i j = 0 := fun j => by simp [permActiveMatrix, hi]
          have hb0' : G.permActiveRhs π i = 0 := by simp [permActiveRhs, hi]
          simp [hv0, hA0, hb0']
      have hmul_b := (mmatrix_bareiss_nopivot_bound hA hb0 hb1).2.2.2.1
      have hdet := hA.det_ne_zero_rat
      have h1 : G.permRandVal π = (halfAvgMMatrixQ (G.permActiveMatrix π))⁻¹ *ᵥ
          fun i => (G.permActiveRhs π i : ℚ) := by
        have hmul_b' : halfAvgMMatrixQ (G.permActiveMatrix π) *ᵥ G.permRandVal π =
            fun i => (G.permActiveRhs π i : ℚ) := hmul_b
        rw [← hmul_b', Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
      have h2 : (fun i => v (G.randomVertex (π i))) = (halfAvgMMatrixQ (G.permActiveMatrix π))⁻¹ *ᵥ
          fun i => (G.permActiveRhs π i : ℚ) := by
        rw [← hmul_v, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
      exact h1.trans h2.symm
    funext u
    dsimp only [evalPerm]
    by_cases h0 : G.permRank π u = 0
    · rw [ite_eq_left h0, (hv_layer u).1 h0]
    · rw [ite_eq_right h0]
      by_cases hlt : G.permRank π u - 1 < G.r
      · rw [dite_eq_left hlt, hrand_eq]
        exact ((hv_layer u).2.2 ⟨G.permRank π u - 1, hlt⟩ (by dsimp only; omega)).symm
      · rw [dite_eq_right hlt]
        exact ((hv_layer u).2.1 (by have := G.permRank_le π u; omega)).symm
  -- 7. Assemble `IsMonotonePerm G π`, `avgEscape`, `NoMinZeroTrap G π`, and `IsGameValue`.
  have havg_esc_eval : ∀ i : Fin G.r, 0 < G.evalPerm π (G.randomVertex (π i)) →
      i.val + 1 < G.permRank π (G.avgLeft (G.randomVertex (π i))) ∨
      i.val + 1 < G.permRank π (G.avgRight (G.randomVertex (π i))) := by
    intro i hpos; rw [heval_eq] at hpos; exact havg_escape i hpos
  exact ⟨π, fun i j hij => by rw [heval_eq]; exact hπ_v hij,
    noMinZeroTrapFor_of_avgEscape (G.permMaxStrategy_isAttrWitness π) havg_esc_eval,
    heval_eq ▸ ⟨σ, ρ, hσ, hρ, hmin, hmax⟩, havg_esc_eval⟩

/-- **Completeness of trap-augmented LP-free characterization**: every finite SSG (stopping or
non-stopping) admits a permutation `π` of its random vertices satisfying both `IsMonotonePerm G π`
and `NoMinZeroTrap G π`, with `IsGameValue G (evalPerm G π)`. -/
theorem lpFree_trapAugmented_complete (G : SimpleStochasticGame) :
    ∃ π : Equiv.Perm (Fin G.r),
      G.IsMonotonePerm π ∧ G.NoMinZeroTrap π ∧ G.IsGameValue (G.evalPerm π) := by
  obtain ⟨π, hm, hn, hv, _⟩ := G.lpFree_trapAugmented_complete_aux
  exact ⟨π, hm, hn, hv⟩

/-- **Trap-augmented LP-free exact characterization for general (non-stopping) SSGs**:
monotonicity plus `NoMinZeroTrap` is both sound and complete for computing the exact game value
without linear programming. -/
theorem lpFree_trapAugmented_sound_and_complete (G : SimpleStochasticGame) :
    (∀ π : Equiv.Perm (Fin G.r),
      G.IsMonotonePerm π → G.NoMinZeroTrap π → G.IsGameValue (G.evalPerm π)) ∧
    (∃ π : Equiv.Perm (Fin G.r),
      G.IsMonotonePerm π ∧ G.NoMinZeroTrap π ∧ G.IsGameValue (G.evalPerm π)) :=
  ⟨fun _ hmono hnotrap => G.lpFree_trapAugmented_sound hmono hnotrap,
    G.lpFree_trapAugmented_complete⟩

/-- On a stopping SSG, every permutation satisfies `NoMinZeroTrap` automatically. -/
theorem noMinZeroTrap_of_stopping {G : SimpleStochasticGame} (hstop : G.IsStopping)
    (π : Equiv.Perm (Fin G.r)) : G.NoMinZeroTrap π := by
  intro S hSne hSpos hSclosed
  classical
  have hmin_ex : ∀ u ∈ S, G.vtype u = .min → ∃ w ∈ G.adj u, w ∈ S := fun u huS htu => by
    have := hSclosed u huS; simp only [htu] at this; exact this
  let ρ' : Fin G.n → Fin G.n := fun u =>
    if h : u ∈ S ∧ G.vtype u = .min then Classical.choose (hmin_ex u h.1 h.2)
    else (G.adj u).head (G.adj_ne_nil u)
  have hρ' : G.IsMinStrategy ρ' := fun u htu => by
    dsimp only [ρ']
    by_cases huS : u ∈ S
    · rw [dite_eq_left ⟨huS, htu⟩]
      exact (Classical.choose_spec (hmin_ex u huS htu)).1
    · rw [dite_eq_right (fun h => huS h.1)]
      exact List.head_mem (G.adj_ne_nil u)
  refine hstop (G.permMaxStrategy π) ρ' (G.permMaxStrategy_isMax π) hρ' S ⟨hSne, ?_, ?_⟩
  · intro u huS
    refine ⟨fun ht0 => ?_, (hSpos u huS).1⟩
    have := hSclosed u huS; simp [ht0] at this
  · intro u huS
    have hcl := hSclosed u huS
    cases htu : G.vtype u with
    | sink0 | sink1 => simp only [htu] at hcl
    | max => simp only [htu] at hcl; exact hcl
    | min =>
      dsimp only [ρ']; rw [dite_eq_left ⟨huS, htu⟩]
      exact (Classical.choose_spec (hmin_ex u huS htu)).2
    | avg => simp only [htu] at hcl; exact hcl

/-- **Exact LP-free characterization on stopping SSGs** (Gimbert–Horn): on any stopping SSG,
a valuation `v : Fin G.n → ℚ` is the unique game value (equivalently, the unique Bellman fixed
point) if and only if `v = evalPerm G π` for some monotone permutation `π` (with no trap check
required). -/
theorem lpFree_exact_iff_stopping {G : SimpleStochasticGame} (hstop : G.IsStopping)
    (v : Fin G.n → ℚ) :
    (G.IsGameValue v ↔ G.bellmanOp v = v) ∧
    (G.IsGameValue v ↔ ∃ π : Equiv.Perm (Fin G.r), G.IsMonotonePerm π ∧ G.evalPerm π = v) := by
  constructor
  · constructor
    · exact G.isGameValue_bellmanOp
    · intro hbell
      obtain ⟨vstar, hvstar⟩ := G.exists_gameValue
      have heq : v = vstar := G.stopping_unique_value hstop hbell (G.isGameValue_bellmanOp hvstar)
      rwa [heq]
  · constructor
    · intro hv
      obtain ⟨π, hmono, _, hvπ⟩ := G.lpFree_trapAugmented_complete
      exact ⟨π, hmono, G.gameValue_unique hvπ hv⟩
    · rintro ⟨π, hmono, rfl⟩
      exact G.lpFree_trapAugmented_sound hmono (G.noMinZeroTrap_of_stopping hstop π)

/-! ### Strategy-parametric trap-exclusion completeness -/

/-- **Strategy-parametric completeness**: every finite SSG admits a monotone permutation `π`
whose valuation `evalPerm G π` is the exact game value and satisfies `NoMinZeroTrapFor G π σ`
simultaneously for every attractor witness `(σ, ord)` of `π`. -/
theorem exists_perm_complete_for_attrWitness (G : SimpleStochasticGame) :
    ∃ π : Equiv.Perm (Fin G.r),
      G.IsMonotonePerm π ∧ G.IsGameValue (G.evalPerm π) ∧
      ∀ σ ord, G.IsAttrWitness π σ ord → G.NoMinZeroTrapFor π σ := by
  obtain ⟨π, hmono, _, hval, havg_esc⟩ := G.lpFree_trapAugmented_complete_aux
  exact ⟨π, hmono, hval, fun _ _ hw => noMinZeroTrapFor_of_avgEscape hw havg_esc⟩

end SimpleStochasticGame


end Cslib.Algorithms.WordRAM.StochasticGame
