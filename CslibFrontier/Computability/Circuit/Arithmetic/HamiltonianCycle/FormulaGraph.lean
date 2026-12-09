/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Arithmetic.SubstMatrix
public import CslibFrontier.Computability.Circuit.Arithmetic.VNP
public import CslibFrontier.Computability.Circuit.Formula
public import CslibFrontier.Foundations.Data.Matrix.HamiltonianCycle
import Mathlib.Data.List.Chain

/-!
# Gated Two-Terminal Series-Parallel DAGs and Hamiltonian Cycle Projection Padding

This module provides two characteristic-free (`[CommSemiring K]`) ingredients for Valiant's
all-characteristic `VNP`-completeness of the directed Hamiltonian cycle polynomial `hcFamily K`:

1. **Hamiltonian cycle specialization matrices and vertex-subdivision padding**
   (`IsSubstMatrix.isProjection_hamiltonianCycleSum`, `subdivideMatrix`,
   `hamiltonianCycleSum_subdivideMatrix`, `IsSubstMatrix.isProjection_hamiltonianCycleSum_of_le`):
   any specialization matrix `M` over `MvPolynomial (Fin n) K` on a nonempty type `α` yields a
   Valiant projection of `(genericMatrix K N).hamiltonianCycleSum` for every dimension
   `N ≥ Fintype.card α`, by subdividing a vertex `v₀` into a forced weight-`1` chain.
2. **Gated two-terminal series-parallel DAG compilation of arithmetic formulas** (`GatedDAG`,
   `GatedDAG.ofFormula`, `GatedDAG.evalPoly_ofFormula`, `GatedDAG.numInternal_ofFormula_le`,
   `GatedDAG.gatedEdgeCount_ofFormula_le`):
   every formula `F : Formula (arithSignature K) (n + m)` compiles inductively into a simple,
   strictly topologically ordered acyclic graph on `k + 2` vertices (`0` = source, `1..k` =
   internal vertices, `k + 1` = sink) with `1 ≤ k ≤ 2 * F.size + 1`, at most `F.size + 1`
   Boolean-gated edges, no direct source-to-sink edge, and exact active-path sum equal to
   `projection (booleanAssignment α) (F.eval ...)`.

## Main definitions

* `Cslib.Circuits.Arithmetic.subdivideMatrix`: vertex subdivision of a matrix at `v₀` inserting a
  forced weight-`1` outgoing step `some v₀ → none`.
* `Cslib.Circuits.Arithmetic.GatedDAG`: simple, topologically ordered two-terminal DAG on `k`
  internal vertices with substitution-entry edge weights and optional Boolean variable gates.
* `Cslib.Circuits.Arithmetic.GatedDAG.ofFormula`: inductive compilation of arithmetic formulas.

## Main results

* `Cslib.Circuits.Arithmetic.hamiltonianCycleSum_subdivideMatrix`: vertex subdivision preserves
  `Matrix.hamiltonianCycleSum` over every commutative semiring.
* `Cslib.Circuits.Arithmetic.IsSubstMatrix.isProjection_hamiltonianCycleSum_of_le`: monotone
  dimension padding for projections of `hcFamily K`.
* `Cslib.Circuits.Arithmetic.GatedDAG.evalPoly_ofFormula`: exact active-path evaluation identity
  for `GatedDAG.ofFormula F`.
* `Cslib.Circuits.Arithmetic.GatedDAG.numInternal_ofFormula_le`,
  `Cslib.Circuits.Arithmetic.GatedDAG.gatedEdgeCount_ofFormula_le`: linear size bounds.

## References

* [L. G. Valiant, *Completeness classes in algebra*][Valiant1979Algebra]
* [P. Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*][Burgisser2000],
  Chapter 2
-/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial Finset Equiv Cslib.Circuits

universe u

/-! ### 1. Specialization Matrices and Vertex-Subdivision Padding for `hamiltonianCycleSum` -/

section HCPadding

/-- Applying `projection ρ` to `(genericMatrix K m).hamiltonianCycleSum` yields the Hamiltonian
cycle sum of the specialized matrix. -/
private theorem projection_hamiltonianCycleSum_genericMatrix {K : Type u} [CommSemiring K]
    {σ : Type*} {m : ℕ} (ρ : Fin (m * m) → σ ⊕ K) :
    projection ρ (genericMatrix K m).hamiltonianCycleSum =
      (Matrix.of fun i j : Fin m =>
        Sum.elim X (fun a => C a) (ρ (finProdFinEquiv (i, j)))).hamiltonianCycleSum := by
  rw [AlgHom.map_hamiltonianCycleSum]
  exact congrArg Matrix.hamiltonianCycleSum (Matrix.ext fun i j => by
    simp only [genericMatrix, Matrix.map_apply, Matrix.of_apply, projection_X])

/-- The Hamiltonian cycle sum of a square specialization matrix on a finite type `α` is a Valiant
projection of `(genericMatrix K (Fintype.card α)).hamiltonianCycleSum`. -/
theorem IsSubstMatrix.isProjection_hamiltonianCycleSum {K : Type u} [CommSemiring K]
    {α σ : Type*} [Fintype α] [DecidableEq α] {M : Matrix α α (MvPolynomial σ K)}
    (hM : IsSubstMatrix M) :
    IsProjection M.hamiltonianCycleSum
      (genericMatrix K (Fintype.card α)).hamiltonianCycleSum := by
  choose ρ hρ using hM
  let e := (Fintype.equivFin α).symm
  refine ⟨fun idx =>
    let pq := finProdFinEquiv.symm idx
    ρ (e pq.1) (e pq.2), ?_⟩
  rw [projection_hamiltonianCycleSum_genericMatrix, ← M.hamiltonianCycleSum_submatrix_equiv e]
  exact congrArg Matrix.hamiltonianCycleSum (Matrix.ext fun i j => by
    simpa only [Matrix.of_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply] using
      hρ (e i) (e j))

/-- Vertex subdivision of `M : Matrix α α R` at `v₀ : α`: replaces outgoing edges of `some v₀` with
a forced weight-`1` step `some v₀ → none` followed by `none → some j` of weight `M v₀ j`. -/
@[expose] def subdivideMatrix {α R : Type*} [DecidableEq α] [Zero R] [One R]
    (M : Matrix α α R) (v₀ : α) : Matrix (Option α) (Option α) R :=
  Matrix.of fun x y =>
    match x, y with
    | some i, none => if i = v₀ then 1 else 0
    | none, some j => M v₀ j
    | some i, some j => if i = v₀ then 0 else M i j
    | none, none => 0

theorem isSubstMatrix_subdivideMatrix {K : Type u} [CommSemiring K] {α σ : Type*} [DecidableEq α]
    {M : Matrix α α (MvPolynomial σ K)} (hM : IsSubstMatrix M) (v₀ : α) :
    IsSubstMatrix (subdivideMatrix M v₀) := by
  intro x y
  cases x with
  | none =>
    cases y with
    | none => exact .zero
    | some j => exact hM v₀ j
  | some i =>
    cases y with
    | none =>
      dsimp only [subdivideMatrix, Matrix.of_apply]
      split_ifs <;> [exact .one; exact .zero]
    | some j =>
      dsimp only [subdivideMatrix, Matrix.of_apply]
      split_ifs <;> [exact .zero; exact hM i j]

private def liftOptionPerm {α : Type*} [DecidableEq α] (v₀ : α) (σ : Perm α) :
    Perm (Option α) :=
  (Equiv.optionCongr σ : Perm (Option α)) * Equiv.swap (none : Option α) (some v₀)

private theorem isCycleOn_liftOptionPerm {α : Type*} [Fintype α] [DecidableEq α]
    (v₀ : α) {σ : Perm α} (hσ : σ.IsCycleOn ((univ : Finset α) : Set α)) :
    (liftOptionPerm v₀ σ).IsCycleOn Set.univ := by
  let τ : Perm (Option α) := liftOptionPerm v₀ σ
  have hτ_v₀ : τ (some v₀) = none := by
    simp only [τ, liftOptionPerm, Perm.mul_apply, swap_apply_right, optionCongr_apply,
      Option.map_none]
  have hτ_ne : ∀ i : α, i ≠ v₀ → τ (some i) = some (σ i) := fun i hi => by
    have hne : (some i : Option α) ≠ some v₀ := fun h => hi (Option.some.inj h)
    simp only [τ, liftOptionPerm, Perm.mul_apply,
      swap_apply_of_ne_of_ne (Option.some_ne_none i) hne, optionCongr_apply, Option.map_some]
  have hreach : ∀ x : Option α, τ.SameCycle x (some v₀) := by
    intro x
    cases x with
    | none =>
      exact ⟨-1, by rw [zpow_neg_one, Perm.inv_eq_iff_eq]; exact hτ_v₀.symm⟩
    | some i =>
      classical
      have hex : ∃ k : ℕ, (σ ^ k) i = v₀ := by
        obtain ⟨k, _, hk⟩ := hσ.exists_pow_eq (mem_univ i) (mem_univ v₀)
        exact ⟨k, hk⟩
      let k := Nat.find hex
      have hk_eq : (σ ^ k) i = v₀ := Nat.find_spec hex
      have hk_min : ∀ j < k, (σ ^ j) i ≠ v₀ := fun j hj => Nat.find_min hex hj
      have hpow : ∀ m ≤ k, (τ ^ m) (some i) = some ((σ ^ m) i) := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro hm
          rw [pow_succ', Perm.mul_apply, ih (by omega), hτ_ne _ (hk_min m (by omega)),
            pow_succ', Perm.mul_apply]
      exact ⟨(k : ℤ), by rw [zpow_natCast, hpow k le_rfl, hk_eq]⟩
  exact ⟨Set.bijOn_univ.2 τ.bijective, fun x _ y _ => (hreach x).trans (hreach y).symm⟩

private theorem isCycleOn_of_liftOptionPerm {α : Type*} [Fintype α] [DecidableEq α]
    (v₀ : α) {σ : Perm α}
    (hτ : (liftOptionPerm v₀ σ).IsCycleOn ((univ : Finset (Option α)) : Set (Option α))) :
    σ.IsCycleOn Set.univ := by
  let τ : Perm (Option α) := liftOptionPerm v₀ σ
  have hτ_v₀ : τ (some v₀) = none := by
    simp only [τ, liftOptionPerm, Perm.mul_apply, swap_apply_right, optionCongr_apply,
      Option.map_none]
  have hτ_none : τ none = some (σ v₀) := by
    simp only [τ, liftOptionPerm, Perm.mul_apply, swap_apply_left, optionCongr_apply,
      Option.map_some]
  have hτ_ne : ∀ i : α, i ≠ v₀ → τ (some i) = some (σ i) := fun i hi => by
    have hne : (some i : Option α) ≠ some v₀ := fun h => hi (Option.some.inj h)
    simp only [τ, liftOptionPerm, Perm.mul_apply,
      swap_apply_of_ne_of_ne (Option.some_ne_none i) hne, optionCongr_apply, Option.map_some]
  have hstep : ∀ (t : ℕ) (i : α),
      (∃ j : α, (τ ^ t) (some i) = some j ∧ σ.SameCycle i j) ∨
        ((τ ^ t) (some i) = none ∧ σ.SameCycle i v₀) := by
    intro t
    induction t with
    | zero => intro i; exact Or.inl ⟨i, rfl, Perm.SameCycle.refl _ _⟩
    | succ t ih =>
      intro i
      rw [pow_succ', Perm.mul_apply]
      rcases ih i with ⟨j, hj, hsc⟩ | ⟨hnone, hsc⟩
      · rw [hj]
        by_cases hjv : j = v₀
        · subst hjv; exact Or.inr ⟨hτ_v₀, hsc⟩
        · exact Or.inl ⟨σ j, hτ_ne j hjv, hsc.trans ⟨1, by rw [zpow_one]⟩⟩
      · rw [hnone, hτ_none]
        exact Or.inl ⟨σ v₀, rfl, hsc.trans ⟨1, by rw [zpow_one]⟩⟩
  refine ⟨Set.bijOn_univ.2 σ.bijective, fun i _ j _ => ?_⟩
  obtain ⟨t, _, ht⟩ := hτ.exists_pow_eq (mem_univ (some i)) (mem_univ (some j))
  rcases hstep t i with ⟨j', hj', hsc⟩ | ⟨hnone, _⟩
  · rw [ht] at hj'
    exact (Option.some.inj hj') ▸ hsc
  · rw [ht] at hnone; cases hnone

/-- **Vertex subdivision preserves `Matrix.hamiltonianCycleSum`**: subdividing `v₀` into
`some v₀ → none` leaves the Hamiltonian cycle sum unchanged over every commutative semiring `R`. -/
theorem hamiltonianCycleSum_subdivideMatrix {α R : Type*} [Fintype α] [DecidableEq α]
    [CommSemiring R] (M : Matrix α α R) (v₀ : α) :
    (subdivideMatrix M v₀).hamiltonianCycleSum = M.hamiltonianCycleSum := by
  classical
  unfold Matrix.hamiltonianCycleSum
  let S_good := univ.filter fun τ : Perm (Option α) => τ.IsCycleOn Set.univ ∧ τ (some v₀) = none
  have hrestrict :
      (∑ τ : Perm (Option α) with τ.IsCycleOn Set.univ, ∏ x, subdivideMatrix M v₀ x (τ x)) =
        ∑ τ ∈ S_good, ∏ x, subdivideMatrix M v₀ x (τ x) := by
    symm
    refine Finset.sum_subset (fun τ hτ => by
      simp only [S_good, mem_filter, mem_univ, true_and] at hτ ⊢; exact hτ.1) ?_
    intro τ hτ hnot
    simp only [S_good, mem_filter, mem_univ, true_and] at hτ hnot
    have hne : τ (some v₀) ≠ none := fun h => hnot ⟨hτ, h⟩
    refine Finset.prod_eq_zero (mem_univ (some v₀)) ?_
    cases hval : τ (some v₀) with
    | none => exact absurd hval hne
    | some j =>
      dsimp only [subdivideMatrix, Matrix.of_apply]
      exact ite_eq_left rfl
  rw [hrestrict]
  symm
  refine Finset.sum_bij (fun σ _ => liftOptionPerm v₀ σ)
    (fun σ hσ => by
      simp only [S_good, mem_filter, mem_univ, true_and] at hσ ⊢
      exact ⟨isCycleOn_liftOptionPerm v₀ (by simpa only [Finset.coe_univ] using hσ), by
        simp only [liftOptionPerm, Perm.mul_apply, swap_apply_right, optionCongr_apply,
          Option.map_none]⟩)
    (fun σ₁ _ σ₂ _ heq => by
      have h1 : (Equiv.optionCongr σ₁ : Perm (Option α)) = Equiv.optionCongr σ₂ :=
        mul_right_cancel heq
      ext i
      have h2 := Equiv.congr_fun h1 (some i)
      simp only [optionCongr_apply, Option.map_some] at h2
      exact Option.some.inj h2)
    (fun τ hτ => by
      simp only [S_good, mem_filter, mem_univ, true_and] at hτ
      let τ' : Perm (Option α) := τ * Equiv.swap none (some v₀)
      have hfix : τ' none = none := by
        simp only [τ', Perm.mul_apply, swap_apply_left, hτ.2]
      have hsome : ∀ i : α, ∃ j : α, τ' (some i) = some j := fun i => by
        cases hval : τ' (some i) with
        | none =>
          have := τ'.injective (hval.trans hfix.symm)
          cases this
        | some j => exact ⟨j, rfl⟩
      choose f hf using hsome
      have hinj : Function.Injective f := fun i₁ i₂ h =>
        Option.some.inj (τ'.injective ((hf i₁).trans (by rw [h, ← hf i₂])))
      let σ : Perm α := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj)
      have hcong : (Equiv.optionCongr σ : Perm (Option α)) = τ' := by
        apply Equiv.ext
        intro x
        cases x with
        | none =>
          change (Option.map σ none) = τ' none
          rw [Option.map_none, hfix]
        | some i =>
          change (Option.map σ (some i)) = τ' (some i)
          rw [Option.map_some, hf i]
          rfl
      have hτ_eq : liftOptionPerm v₀ σ = τ := by
        dsimp only [liftOptionPerm]
        rw [hcong]; dsimp only [τ']; rw [mul_assoc, swap_mul_self, mul_one]
      refine ⟨σ, mem_filter.2 ⟨mem_univ _, isCycleOn_of_liftOptionPerm v₀
        (by simpa only [Finset.coe_univ, hτ_eq] using hτ.1)⟩, hτ_eq⟩)
    (fun σ _ => ?_)
  let τ : Perm (Option α) := liftOptionPerm v₀ σ
  rw [Fintype.prod_option, ← Finset.mul_prod_erase univ (fun i => M i (σ i)) (mem_univ v₀),
    ← Finset.mul_prod_erase univ (fun i => subdivideMatrix M v₀ (some i) (τ (some i)))
      (mem_univ v₀)]
  have hnone : subdivideMatrix M v₀ none (τ none) = M v₀ (σ v₀) := by
    simp only [τ, liftOptionPerm, Perm.mul_apply, swap_apply_left, optionCongr_apply,
      Option.map_some, subdivideMatrix, Matrix.of_apply]
  have hv₀ : subdivideMatrix M v₀ (some v₀) (τ (some v₀)) = 1 := by
    simp only [τ, liftOptionPerm, Perm.mul_apply, swap_apply_right, optionCongr_apply,
      Option.map_none, subdivideMatrix, Matrix.of_apply, ↓reduceIte]
  have hrest : (∏ i ∈ univ.erase v₀, subdivideMatrix M v₀ (some i) (τ (some i))) =
      ∏ i ∈ univ.erase v₀, M i (σ i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ v₀ := (mem_erase.1 hi).1
    have hne' : (some i : Option α) ≠ some v₀ := fun h => hne (Option.some.inj h)
    simp only [τ, liftOptionPerm, Perm.mul_apply,
      swap_apply_of_ne_of_ne (Option.some_ne_none i) hne', optionCongr_apply, Option.map_some,
      subdivideMatrix, Matrix.of_apply, hne, ↓reduceIte]
  rw [hnone, hv₀, one_mul, hrest]

/-- **Monotone dimension padding for specialization-matrix `hamiltonianCycleSum` projections**:
if `M : Matrix α α (MvPolynomial σ K)` satisfies `IsSubstMatrix M` on a nonempty type `α`, then
`M.hamiltonianCycleSum` is a Valiant projection of `(genericMatrix K N).hamiltonianCycleSum` for
every dimension `N ≥ Fintype.card α`. -/
theorem IsSubstMatrix.isProjection_hamiltonianCycleSum_of_le {K : Type u} [CommSemiring K]
    {α σ : Type*} [Fintype α] [DecidableEq α] {M : Matrix α α (MvPolynomial σ K)}
    (hM : IsSubstMatrix M) (v₀ : α) {N : ℕ} (hN : Fintype.card α ≤ N) :
    IsProjection M.hamiltonianCycleSum (genericMatrix K N).hamiltonianCycleSum := by
  have hpad : ∀ (p : ℕ), ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β)
      (B : Matrix β β (MvPolynomial σ K)),
      Fintype.card β = Fintype.card α + p ∧ IsSubstMatrix B ∧
        B.hamiltonianCycleSum = M.hamiltonianCycleSum ∧ Nonempty β := by
    intro p
    induction p with
    | zero =>
      let e := (Fintype.equivFin α).symm
      exact ⟨Fin (Fintype.card α), inferInstance, inferInstance, M.submatrix e e,
        by rw [Fintype.card_fin, add_zero], hM.submatrix e e,
        M.hamiltonianCycleSum_submatrix_equiv e, ⟨e.symm v₀⟩⟩
    | succ p ih =>
      obtain ⟨β, _, _, B, hcard, hB, hsum, ⟨b₀⟩⟩ := ih
      exact ⟨Option β, inferInstance, inferInstance, subdivideMatrix B b₀,
        by rw [Fintype.card_option, hcard]; omega,
        isSubstMatrix_subdivideMatrix hB b₀,
        (hamiltonianCycleSum_subdivideMatrix B b₀).trans hsum, ⟨none⟩⟩
  obtain ⟨β, _, _, B, hcard, hB, hsum, _⟩ := hpad (N - Fintype.card α)
  have hproj := hB.isProjection_hamiltonianCycleSum
  rw [hsum, hcard, Nat.add_sub_of_le hN] at hproj
  exact hproj

end HCPadding

/-! ### 2. Gated Two-Terminal Series-Parallel DAG Compilation of Arithmetic Formulas -/

/-- A simple, strictly topologically ordered two-terminal directed acyclic graph on `k + 2`
vertices (`0` = source, `1..k` = internal vertices, `k + 1` = sink), with `k ≥ 1`, no direct
source-to-sink edge, and each edge labeled by a substitution weight (`Fin n ⊕ K`) and optional
Boolean variable gate (`Option (Fin m)`). -/
structure GatedDAG (K : Type u) (n m k : ℕ) where
  /-- Every compiled formula DAG has at least one internal vertex. -/
  pos : 0 < k
  /-- Partial edge table mapping `(u, v)` to `some (weight, gate)` or `none`. -/
  edge : Fin (k + 2) → Fin (k + 2) → Option ((Fin n ⊕ K) × Option (Fin m))
  /-- Strict topological ordering: every edge increases the vertex index. -/
  acyclic : ∀ u v, (edge u v).isSome → u.val < v.val
  /-- No direct source-to-sink edge (preserves simplicity under parallel addition). -/
  no_st : edge 0 (Fin.last (k + 1)) = none

namespace GatedDAG

variable {K : Type u} {n m k k₁ k₂ : ℕ}

/-- Source vertex `0` of a `GatedDAG`. -/
@[expose] def src (_G : GatedDAG K n m k) : Fin (k + 2) := 0

/-- Internal vertex `i` embedded at index `i + 1`. -/
@[expose] def internal (_G : GatedDAG K n m k) (i : Fin k) : Fin (k + 2) :=
  ⟨i.val + 1, by omega⟩

/-- Sink vertex `k + 1` of a `GatedDAG`. -/
@[expose] def snk (_G : GatedDAG K n m k) : Fin (k + 2) :=
  Fin.last (k + 1)

/-- Whether edge `(u, v)` is syntactically present and enabled under Boolean assignment `α`. -/
@[expose] def IsActiveEdge (G : GatedDAG K n m k) (α : Fin m → Bool)
    (u v : Fin (k + 2)) : Prop :=
  ∃ wt g, G.edge u v = some (wt, g) ∧ ∀ r, g = some r → α r = true

/-- Polynomial weight of edge `(u, v)` under Boolean assignment `α` (`0` if absent or disabled). -/
@[expose] noncomputable def edgeWeight [CommSemiring K] (G : GatedDAG K n m k) (α : Fin m → Bool)
    (u v : Fin (k + 2)) : MvPolynomial (Fin n) K :=
  match G.edge u v with
  | none => 0
  | some (wt, none) => Sum.elim X C wt
  | some (wt, some r) => if α r then Sum.elim X C wt else 0

/-- Vertex sequence `0 < v₁ < ... < vᵣ < k + 1` of the path visiting internal set `S`, in strictly
increasing index order via `List.finRange`. -/
@[expose] def chainNodes (G : GatedDAG K n m k) (S : Finset (Fin k)) : List (Fin (k + 2)) :=
  G.src :: (((List.finRange k).filter fun i => decide (i ∈ S)).map G.internal) ++ [G.snk]

/-- Product of `w a b` over consecutive pairs `(a, b)` of a vertex list. -/
@[expose] def listEdgeProd {α R : Type*} [CommSemiring R] (w : α → α → R) : List α → R
  | a :: b :: rest => w a b * listEdgeProd w (b :: rest)
  | _ => 1

/-- Whether `S` forms a valid active `src → snk` path in `G` under Boolean assignment `α`. -/
@[expose] def IsActivePath (G : GatedDAG K n m k) (α : Fin m → Bool) (S : Finset (Fin k)) : Prop :=
  List.IsChain (G.IsActiveEdge α) (G.chainNodes S)

/-- Polynomial weight of the candidate path `S` under Boolean assignment `α`. -/
@[expose] noncomputable def pathWeight [CommSemiring K] (G : GatedDAG K n m k) (α : Fin m → Bool)
    (S : Finset (Fin k)) : MvPolynomial (Fin n) K :=
  listEdgeProd (G.edgeWeight α) (G.chainNodes S)

/-- Sum of `pathWeight α S` over all internal-vertex subsets `S`. -/
@[expose] noncomputable def evalPoly [CommSemiring K] (G : GatedDAG K n m k) (α : Fin m → Bool) :
    MvPolynomial (Fin n) K :=
  ∑ S : Finset (Fin k), G.pathWeight α S

/-- Total number of Boolean-gated edges in `G`. -/
@[expose] def gatedEdgeCount (G : GatedDAG K n m k) : ℕ :=
  (Finset.univ.filter fun p : Fin (k + 2) × Fin (k + 2) =>
    ((G.edge p.1 p.2).bind Prod.snd).isSome).card

/-- Splitting `listEdgeProd` at an intermediate vertex `mid`. -/
theorem listEdgeProd_append_mid {α R : Type*} [CommSemiring R] (w : α → α → R)
    (l₁ : List α) (mid : α) (l₂ : List α) :
    listEdgeProd w (l₁ ++ mid :: l₂) =
      listEdgeProd w (l₁ ++ [mid]) * listEdgeProd w (mid :: l₂) := by
  induction l₁ with
  | nil => simp only [List.nil_append, listEdgeProd, one_mul]
  | cons a rest ih =>
    cases rest with
    | nil => simp only [List.singleton_append, listEdgeProd, mul_one]
    | cons b rest' =>
      simp only [List.cons_append, listEdgeProd] at ih ⊢
      rw [ih, mul_assoc]

private theorem listEdgeProd_map {α β R : Type*} [CommSemiring R] (f : α → β)
    (w : β → β → R) (l : List α) :
    listEdgeProd w (l.map f) = listEdgeProd (fun a b => w (f a) (f b)) l := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rest' =>
      simp only [List.map_cons, listEdgeProd] at ih ⊢
      rw [ih]

private theorem listEdgeProd_eq_zero_of_exists_zero {α R : Type*} [CommSemiring R]
    {w : α → α → R} : ∀ {l : List α}, ¬ List.IsChain (fun a b => w a b ≠ 0) l →
      listEdgeProd w l = 0
  | [], h => absurd List.IsChain.nil h
  | [_], h => absurd (List.IsChain.singleton _) h
  | a :: b :: rest, h => by
    rw [List.isChain_cons_cons] at h
    dsimp only [listEdgeProd]
    by_cases hw : w a b = 0
    · rw [hw, zero_mul]
    · have hrest : ¬ List.IsChain (fun a b => w a b ≠ 0) (b :: rest) := fun hr => h ⟨hw, hr⟩
      rw [listEdgeProd_eq_zero_of_exists_zero hrest, mul_zero]

private theorem list_isChain_map_iff {α β : Type*} (f : α → β) (R : β → β → Prop) (l : List α) :
    List.IsChain R (l.map f) ↔ List.IsChain (fun a b => R (f a) (f b)) l := by
  induction l with
  | nil => simp only [List.map_nil, List.IsChain.nil]
  | cons a rest ih =>
    cases rest with
    | nil => simp only [List.map_cons, List.map_nil, List.isChain_singleton]
    | cons b rest' =>
      simp only [List.map_cons, List.isChain_cons_cons] at ih ⊢
      rw [ih]

private theorem filter_finRange_add (a b : ℕ) (p : Fin (a + b) → Bool) :
    (List.finRange (a + b)).filter p =
      ((List.finRange a).filter (p ∘ Fin.castAdd b)).map (Fin.castAdd b) ++
        ((List.finRange b).filter (p ∘ Fin.natAdd a)).map (Fin.natAdd a) := by
  have hfr : List.finRange (a + b) =
      (List.finRange a).map (Fin.castAdd b) ++ (List.finRange b).map (Fin.natAdd a) := by
    refine List.ext_getElem (by simp only [List.length_finRange, List.length_append,
      List.length_map]) fun i hi _ => ?_
    rw [List.length_finRange] at hi
    rw [List.getElem_finRange]
    by_cases h : i < a
    · rw [List.getElem_append_left (by simp only [List.length_map, List.length_finRange]; exact h),
        List.getElem_map, List.getElem_finRange]
      exact Fin.ext rfl
    · rw [List.getElem_append_right (by simp only [List.length_map, List.length_finRange]; omega),
        List.getElem_map, List.getElem_finRange]
      ext; simp only [List.length_map, List.length_finRange, Fin.val_natAdd, Fin.val_cast]; omega
  rw [hfr, List.filter_append, List.filter_map, List.filter_map]

private theorem filter_eq_nil_of_forall_false {α : Type*} (p : α → Bool) (l : List α)
    (h : ∀ x ∈ l, p x = false) : l.filter p = [] := by
  rw [List.filter_eq_nil_iff]
  intro x hx
  simp only [h x hx, Bool.false_eq_true, not_false_eq_true]

private theorem zip_mem_of_isChain {β : Type*} {R : β → β → Prop} {l : List β} {u v : β}
    (hc : List.IsChain R l) (hmem : (u, v) ∈ l.zip l.tail) : R u v := by
  induction l with
  | nil => cases hmem
  | cons a tl ih =>
    cases tl with
    | nil => cases hmem
    | cons b rest =>
      rw [List.isChain_cons_cons] at hc
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | htl
      · exact hc.1
      · exact ih hc.2 htl

private theorem edgeWeight_eq_zero_of_not_isActiveEdge [CommSemiring K] (G : GatedDAG K n m k)
    (α : Fin m → Bool) {u v : Fin (k + 2)} (h : ¬ G.IsActiveEdge α u v) :
    G.edgeWeight α u v = 0 := by
  dsimp only [edgeWeight]
  cases he : G.edge u v with
  | none => rfl
  | some p =>
    rcases p with ⟨wt, g⟩
    cases g with
    | none => exact absurd ⟨wt, none, he, fun _ hr => by cases hr⟩ h
    | some r =>
      cases hα : α r
      · simp only [hα, Bool.false_eq_true, ↓reduceIte]
      · exact absurd ⟨wt, some r, he, fun r' hr' => by cases hr'; exact hα⟩ h

theorem pathWeight_eq_zero_of_not_isActivePath [CommSemiring K] (G : GatedDAG K n m k)
    (α : Fin m → Bool) {S : Finset (Fin k)} (h : ¬ G.IsActivePath α S) :
    G.pathWeight α S = 0 := by
  refine listEdgeProd_eq_zero_of_exists_zero fun hc => h (hc.imp fun u v hw => ?_)
  by_contra hna
  exact hw (G.edgeWeight_eq_zero_of_not_isActiveEdge α hna)

private theorem pathWeight_empty [CommSemiring K] (G : GatedDAG K n m k) (α : Fin m → Bool) :
    G.pathWeight α ∅ = 0 := by
  have hnil : ((List.finRange k).filter fun i => decide (i ∈ (∅ : Finset _))) = [] :=
    filter_eq_nil_of_forall_false _ _ fun _ _ => by simp only [Finset.notMem_empty, decide_false]
  simp only [pathWeight, chainNodes, hnil, List.map_nil, List.cons_append, List.nil_append,
    listEdgeProd, edgeWeight, src, snk, G.no_st, zero_mul]

/-- Single-leaf gated DAG `0 → 1 → 2` (`k = 1`, weight `wt` and gate `g` on `0 → 1`, weight `1`
and ungated on `1 → 2`). -/
private def leaf [One K] (wt : Fin n ⊕ K) (g : Option (Fin m)) : GatedDAG K n m 1 where
  pos := Nat.zero_lt_one
  edge u v :=
    if u.val = 0 ∧ v.val = 1 then some (wt, g)
    else if u.val = 1 ∧ v.val = 2 then some (.inr 1, none)
    else none
  acyclic u v h := by
    split_ifs at h with h1 h2
    · omega
    · omega
    · simp only [Option.isSome_none, Bool.false_eq_true] at h
  no_st := by
    change (if (0 : Fin 3).val = 0 ∧ (Fin.last 2).val = 1 then some (wt, g)
      else if (0 : Fin 3).val = 1 ∧ (Fin.last 2).val = 2 then some (.inr 1, none) else none) = none
    rw [ite_eq_right (by decide), ite_eq_right (by decide)]

private theorem evalPoly_leaf [CommSemiring K] (wt : Fin n ⊕ K) (g : Option (Fin m))
    (α : Fin m → Bool) :
    (leaf (K := K) wt g).evalPoly α =
      match g with
      | none => Sum.elim X C wt
      | some r => if α r then Sum.elim X C wt else 0 := by
  have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  rw [evalPoly, huniv, Finset.sum_pair (by decide), pathWeight_empty, zero_add]
  have hflt : ((List.finRange 1).filter fun i => decide (i ∈ ({0} : Finset (Fin 1)))) = [0] := by
    decide
  simp only [pathWeight, chainNodes, hflt, List.map_singleton, List.cons_append, List.nil_append,
    listEdgeProd, mul_one, edgeWeight, leaf, src, internal, snk]
  change (match (if (0 : Fin 3).val = 0 ∧ (1 : Fin 3).val = 1 then some (wt, g)
      else if (0 : Fin 3).val = 1 ∧ (1 : Fin 3).val = 2 then some (.inr 1, none) else none) with
    | none => 0
    | some (wt, none) => Sum.elim X C wt
    | some (wt, some r) => if α r then Sum.elim X C wt else 0) *
    (match (if (1 : Fin 3).val = 0 ∧ (2 : Fin 3).val = 1 then some (wt, g)
      else if (1 : Fin 3).val = 1 ∧ (2 : Fin 3).val = 2 then some (.inr 1, none) else none) with
    | none => 0
    | some (wt, none) => Sum.elim X C wt
    | some (wt, some r) => if α r then Sum.elim X C wt else 0) = _
  rw [ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
  simp only [Sum.elim_inr, map_one, mul_one]
  cases g <;> rfl

/-- Map a vertex of `G₁` into `parAdd G₁ G₂` (`0 ↦ 0`, `i+1 ↦ i+1`, `k₁+1 ↦ k₁+k₂+1`). -/
private def parLeftMap (k₁ k₂ : ℕ) (u : Fin (k₁ + 2)) : Fin (k₁ + k₂ + 2) :=
  if h : u.val ≤ k₁ then ⟨u.val, by omega⟩ else ⟨k₁ + k₂ + 1, by omega⟩

private theorem parLeftMap_val_of_le (k₁ k₂ : ℕ) {u : Fin (k₁ + 2)} (h : u.val ≤ k₁) :
    (parLeftMap k₁ k₂ u).val = u.val := by
  dsimp only [parLeftMap]; rw [dite_eq_left h]

private theorem parLeftMap_val_of_gt (k₁ k₂ : ℕ) {u : Fin (k₁ + 2)} (h : ¬ u.val ≤ k₁) :
    (parLeftMap k₁ k₂ u).val = k₁ + k₂ + 1 := by
  dsimp only [parLeftMap]; rw [dite_eq_right h]

/-- Map a vertex of `G₂` into `parAdd G₁ G₂` (`0 ↦ 0`, `j+1 ↦ k₁+j+1`, `k₂+1 ↦ k₁+k₂+1`). -/
private def parRightMap (k₁ k₂ : ℕ) (u : Fin (k₂ + 2)) : Fin (k₁ + k₂ + 2) :=
  if h : u.val = 0 then ⟨0, by omega⟩ else ⟨k₁ + u.val, by omega⟩

private theorem parRightMap_val_of_zero (k₁ k₂ : ℕ) {u : Fin (k₂ + 2)} (h : u.val = 0) :
    (parRightMap k₁ k₂ u).val = 0 := by
  dsimp only [parRightMap]; rw [dite_eq_left h]

private theorem parRightMap_val_of_ne_zero (k₁ k₂ : ℕ) {u : Fin (k₂ + 2)} (h : u.val ≠ 0) :
    (parRightMap k₁ k₂ u).val = k₁ + u.val := by
  dsimp only [parRightMap]; rw [dite_eq_right h]

/-- Parallel disjoint union of two gated DAGs sharing source `0` and sink `k₁ + k₂ + 1`. -/
private def parAdd (G₁ : GatedDAG K n m k₁) (G₂ : GatedDAG K n m k₂) :
    GatedDAG K n m (k₁ + k₂) where
  pos := Nat.add_pos_left G₁.pos _
  edge u v :=
    if hu : u.val = 0 then
      if hv1 : 1 ≤ v.val ∧ v.val ≤ k₁ then
        G₁.edge 0 ⟨v.val, by omega⟩
      else if hv2 : k₁ + 1 ≤ v.val ∧ v.val ≤ k₁ + k₂ then
        G₂.edge 0 ⟨v.val - k₁, by omega⟩
      else none
    else if hu1 : 1 ≤ u.val ∧ u.val ≤ k₁ then
      if hv1 : 1 ≤ v.val ∧ v.val ≤ k₁ then
        G₁.edge ⟨u.val, by omega⟩ ⟨v.val, by omega⟩
      else if hvT : v.val = k₁ + k₂ + 1 then
        G₁.edge ⟨u.val, by omega⟩ (Fin.last (k₁ + 1))
      else none
    else if hu2 : k₁ + 1 ≤ u.val ∧ u.val ≤ k₁ + k₂ then
      if hv2 : k₁ + 1 ≤ v.val ∧ v.val ≤ k₁ + k₂ + 1 then
        G₂.edge ⟨u.val - k₁, by omega⟩ ⟨v.val - k₁, by omega⟩
      else none
    else none
  acyclic u v h := by
    split_ifs at h with hu hv1 hv2 hu1 hv1' hvT hu2 hv2'
    · omega
    · omega
    · simp only [Option.isSome_none, Bool.false_eq_true] at h
    · exact G₁.acyclic ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ h
    · omega
    · simp only [Option.isSome_none, Bool.false_eq_true] at h
    · have := G₂.acyclic ⟨u.val - k₁, by omega⟩ ⟨v.val - k₁, by omega⟩ h
      dsimp only at this; omega
    · simp only [Option.isSome_none, Bool.false_eq_true] at h
    · simp only [Option.isSome_none, Bool.false_eq_true] at h
  no_st := by
    have h0 : (0 : Fin (k₁ + k₂ + 2)).val = 0 := rfl
    have h1 : ¬(1 ≤ (Fin.last (k₁ + k₂ + 1)).val ∧ (Fin.last (k₁ + k₂ + 1)).val ≤ k₁) := by
      simp only [Fin.val_last]; omega
    have h2 : ¬(k₁ + 1 ≤ (Fin.last (k₁ + k₂ + 1)).val ∧
        (Fin.last (k₁ + k₂ + 1)).val ≤ k₁ + k₂) := by
      simp only [Fin.val_last]; omega
    rw [dite_eq_left h0, dite_eq_right h1, dite_eq_right h2]

private theorem evalPoly_parAdd [CommSemiring K] (G₁ : GatedDAG K n m k₁) (G₂ : GatedDAG K n m k₂)
    (α : Fin m → Bool) :
    (parAdd G₁ G₂).evalPoly α = G₁.evalPoly α + G₂.evalPoly α := by
  let embL : Fin k₁ ↪ Fin (k₁ + k₂) := ⟨Fin.castAdd k₂, Fin.castAdd_injective k₁ k₂⟩
  let embR : Fin k₂ ↪ Fin (k₁ + k₂) := ⟨Fin.natAdd k₁, Fin.natAdd_injective k₂ k₁⟩
  let A₁ : Finset (Finset (Fin (k₁ + k₂))) :=
    (univ.erase (∅ : Finset (Fin k₁))).image fun S => S.map embL
  let A₂ : Finset (Finset (Fin (k₁ + k₂))) :=
    (univ.erase (∅ : Finset (Fin k₂))).image fun S => S.map embR
  have hdisj : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    obtain ⟨S₁, hS1ne, rfl⟩ := mem_image.1 hS1
    obtain ⟨S₂, _, hEq⟩ := mem_image.1 hS2
    obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.1 (mem_erase.1 hS1ne).1
    have hmem : embL x ∈ S₂.map embR := hEq ▸ Finset.mem_map.2 ⟨x, hx, rfl⟩
    obtain ⟨y, _, hy⟩ := Finset.mem_map.1 hmem
    have hv := congrArg Fin.val hy
    dsimp only [embL, embR, Function.Embedding.coeFn_mk] at hv
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
  have hzero_out : ∀ S : Finset (Fin (k₁ + k₂)), S ∉ A₁ ∪ A₂ →
      (parAdd G₁ G₂).pathWeight α S = 0 := by
    intro S hnot
    by_cases hS0 : S = ∅
    · rw [hS0]; exact (parAdd G₁ G₂).pathWeight_empty α
    · have hboth : (∃ x ∈ S, x.val < k₁) ∧ (∃ y ∈ S, k₁ ≤ y.val) := by
        constructor
        · by_contra hno; push Not at hno
          apply hnot; refine mem_union_right _ (mem_image.2 ?_)
          let S₂ : Finset (Fin k₂) := univ.filter fun y => embR y ∈ S
          have hS₂_map : S₂.map embR = S := by
            ext z; simp only [S₂, mem_map, mem_filter, mem_univ, true_and]
            constructor
            · rintro ⟨y, hy, rfl⟩; exact hy
            · intro hz
              have hge := hno z hz
              have heq : embR ⟨z.val - k₁, by omega⟩ = z :=
                Fin.ext (by simp only [embR, Function.Embedding.coeFn_mk, Fin.val_natAdd]; omega)
              exact ⟨⟨z.val - k₁, by omega⟩, heq.symm ▸ hz, heq⟩
          have hne2 : S₂ ≠ ∅ := fun h => hS0 (by rw [← hS₂_map, h, Finset.map_empty])
          exact ⟨S₂, mem_erase.2 ⟨hne2, mem_univ _⟩, hS₂_map⟩
        · by_contra hno; push Not at hno
          apply hnot; refine mem_union_left _ (mem_image.2 ?_)
          let S₁ : Finset (Fin k₁) := univ.filter fun x => embL x ∈ S
          have hS₁_map : S₁.map embL = S := by
            ext z; simp only [S₁, mem_map, mem_filter, mem_univ, true_and]
            constructor
            · rintro ⟨x, hx, rfl⟩; exact hx
            · intro hz
              have hlt := hno z hz
              have heq : embL ⟨z.val, hlt⟩ = z := Fin.ext rfl
              exact ⟨⟨z.val, hlt⟩, heq.symm ▸ hz, heq⟩
          have hne1 : S₁ ≠ ∅ := fun h => hS0 (by rw [← hS₁_map, h, Finset.map_empty])
          exact ⟨S₁, mem_erase.2 ⟨hne1, mem_univ _⟩, hS₁_map⟩
      refine (parAdd G₁ G₂).pathWeight_eq_zero_of_not_isActivePath α fun hact => ?_
      have hsub : ∀ l : List (Fin (k₁ + k₂)), l.Pairwise (· ≤ ·) →
          (∃ x ∈ l, x.val < k₁) → (∃ y ∈ l, k₁ ≤ y.val) →
          ∃ x y, (x, y) ∈ l.zip l.tail ∧ x.val < k₁ ∧ k₁ ≤ y.val := by
        intro l
        induction l with
        | nil => intro _ ⟨_, h, _⟩; cases h
        | cons a tl ih =>
          intro hpw ⟨x, hx, hxlt⟩ ⟨y, hy, hyge⟩
          cases tl with
          | nil => simp only [List.mem_singleton] at hx hy; subst hx; subst hy; omega
          | cons b rest =>
            by_cases ha : a.val < k₁
            · by_cases hb : k₁ ≤ b.val
              · exact ⟨a, b, List.mem_cons_self, ha, hb⟩
              · have hpw_tl := (List.pairwise_cons.1 hpw).2
                have hy_tl : ∃ y' ∈ b :: rest, k₁ ≤ y'.val := by
                  rcases List.mem_cons.1 hy with rfl | htl; · omega
                  · exact ⟨y, htl, hyge⟩
                obtain ⟨u, v, huv, hu, hv⟩ := ih hpw_tl ⟨b, List.mem_cons_self, by omega⟩ hy_tl
                exact ⟨u, v, List.mem_cons_of_mem _ huv, hu, hv⟩
            · exfalso
              rcases List.mem_cons.1 hx with rfl | htl; · omega
              · have hle : a.val ≤ x.val := (List.pairwise_cons.1 hpw).1 x htl; omega
      let flt := (List.finRange (k₁ + k₂)).filter fun i => decide (i ∈ S)
      obtain ⟨x, y, hxy, hxlt, hyge⟩ := hsub flt ((List.pairwise_le_finRange _).filter _)
        (by obtain ⟨x, hx, h⟩ := hboth.1
            exact ⟨x, List.mem_filter.2 ⟨List.mem_finRange x, decide_eq_true hx⟩, h⟩)
        (by obtain ⟨y, hy, h⟩ := hboth.2
            exact ⟨y, List.mem_filter.2 ⟨List.mem_finRange y, decide_eq_true hy⟩, h⟩)
      have hch_inner : List.IsChain (fun a b => (parAdd G₁ G₂).IsActiveEdge α
          ((parAdd G₁ G₂).internal a) ((parAdd G₁ G₂).internal b)) flt := by
        dsimp only [IsActivePath, chainNodes] at hact
        have h1 : List.IsChain ((parAdd G₁ G₂).IsActiveEdge α)
            (flt.map (parAdd G₁ G₂).internal ++ [(parAdd G₁ G₂).snk]) := by
          cases hmap : flt.map (parAdd G₁ G₂).internal ++ [(parAdd G₁ G₂).snk] with
          | nil => exact List.IsChain.nil
          | cons hd tl =>
            rw [List.cons_append, hmap, List.isChain_cons_cons] at hact; exact hact.2
        exact (list_isChain_map_iff _ _ _).1 (List.isChain_append.1 h1).1
      obtain ⟨wt, g, hedge, _⟩ := zip_mem_of_isChain hch_inner hxy
      dsimp only [parAdd, internal] at hedge
      rw [dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega)] at hedge
      cases hedge
  have hL_eq : ∀ S₁ : Finset (Fin k₁),
      (parAdd G₁ G₂).pathWeight α (S₁.map embL) = G₁.pathWeight α S₁ := by
    intro S₁
    have hflt : ((List.finRange (k₁ + k₂)).filter fun i => decide (i ∈ S₁.map embL)) =
        ((List.finRange k₁).filter fun i => decide (i ∈ S₁)).map embL := by
      rw [filter_finRange_add]
      have hnil :
          ((List.finRange k₂).filter ((fun i => decide (i ∈ S₁.map embL)) ∘ Fin.natAdd k₁)) =
          [] := filter_eq_nil_of_forall_false _ _ fun y _ => by
        simp only [Function.comp_apply, decide_eq_false_iff_not, mem_map]
        rintro ⟨x, _, hx⟩
        have hv := congrArg Fin.val hx
        simp only [embL, Function.Embedding.coeFn_mk, Fin.val_castAdd, Fin.val_natAdd] at hv; omega
      rw [hnil, List.map_nil, List.append_nil]
      congr 1; refine List.filter_congr fun x _ => ?_
      simp only [Function.comp_apply, decide_eq_decide, mem_map]
      exact ⟨fun ⟨a, ha, hax⟩ => (Fin.castAdd_injective k₁ k₂ hax) ▸ ha, fun hx => ⟨x, hx, rfl⟩⟩
    dsimp only [pathWeight, chainNodes]
    rw [hflt, List.map_map]
    have hmap : ((parAdd G₁ G₂).src ::
        ((List.finRange k₁).filter fun i => decide (i ∈ S₁)).map ((parAdd G₁ G₂).internal ∘ embL) ++
        [(parAdd G₁ G₂).snk]) =
        (G₁.src :: ((List.finRange k₁).filter fun i => decide (i ∈ S₁)).map G₁.internal ++
          [G₁.snk]).map (parLeftMap k₁ k₂) := by
      simp only [List.cons_append, List.map_cons, List.map_append, List.map_map]
      refine congrArg₂ List.cons ?_ (congrArg₂ List.append ?_ (congrArg List.singleton ?_))
      · exact Fin.ext (parLeftMap_val_of_le k₁ k₂ (u := G₁.src) (Nat.zero_le _)).symm
      · refine List.map_congr_left fun x _ => Fin.ext ?_
        have hx : (G₁.internal x).val ≤ k₁ := by dsimp only [internal]; omega
        rw [Function.comp_apply, Function.comp_apply, parLeftMap_val_of_le k₁ k₂ hx]; rfl
      · exact Fin.ext (by
          rw [parLeftMap_val_of_gt k₁ k₂ (by dsimp only [snk, Fin.last]; omega)]; rfl)
    rw [hmap, listEdgeProd_map]
    have hedge : ∀ u v : Fin (k₁ + 2),
        (parAdd G₁ G₂).edgeWeight α (parLeftMap k₁ k₂ u) (parLeftMap k₁ k₂ v) =
          G₁.edgeWeight α u v := by
      intro u v
      dsimp only [edgeWeight]
      have he : (parAdd G₁ G₂).edge (parLeftMap k₁ k₂ u) (parLeftMap k₁ k₂ v) = G₁.edge u v := by
        dsimp only [parAdd]
        by_cases hu0 : u.val = 0
        · have huV : (parLeftMap k₁ k₂ u).val = 0 :=
            (parLeftMap_val_of_le k₁ k₂ (by omega)).trans hu0
          rw [dite_eq_left huV]
          by_cases hv1 : 1 ≤ v.val ∧ v.val ≤ k₁
          · have hvV : (parLeftMap k₁ k₂ v).val = v.val := parLeftMap_val_of_le k₁ k₂ hv1.2
            rw [dite_eq_left (by omega)]
            congr 1
            · exact Fin.ext (by simp only [Fin.val_zero]; omega)
            · exact Fin.ext (by dsimp only; omega)
          · by_cases hv0 : v.val = 0
            · have hvV : (parLeftMap k₁ k₂ v).val = 0 :=
                (parLeftMap_val_of_le k₁ k₂ (by omega)).trans hv0
              rw [dite_eq_right (by omega), dite_eq_right (by omega)]
              symm; cases h : G₁.edge u v with
              | none => rfl
              | some _ => have := G₁.acyclic u v (by rw [h]; rfl); omega
            · have hvT : v.val = k₁ + 1 := by omega
              have hvV : (parLeftMap k₁ k₂ v).val = k₁ + k₂ + 1 :=
                parLeftMap_val_of_gt k₁ k₂ (by omega)
              rw [dite_eq_right (by omega), dite_eq_right (by omega)]
              have hu_eq : u = 0 := Fin.ext hu0
              have hv_eq : v = Fin.last (k₁ + 1) := Fin.ext hvT
              rw [hu_eq, hv_eq, G₁.no_st]
        · by_cases hu1 : u.val ≤ k₁
          · have huV : (parLeftMap k₁ k₂ u).val = u.val := parLeftMap_val_of_le k₁ k₂ hu1
            rw [dite_eq_right (by omega), dite_eq_left (by omega)]
            by_cases hv1 : 1 ≤ v.val ∧ v.val ≤ k₁
            · have hvV : (parLeftMap k₁ k₂ v).val = v.val := parLeftMap_val_of_le k₁ k₂ hv1.2
              rw [dite_eq_left (by omega)]
              congr 1 <;> exact Fin.ext (by dsimp only; omega)
            · by_cases hv0 : v.val = 0
              · have hvV : (parLeftMap k₁ k₂ v).val = 0 :=
                  (parLeftMap_val_of_le k₁ k₂ (by omega)).trans hv0
                rw [dite_eq_right (by omega), dite_eq_right (by omega)]
                symm; cases h : G₁.edge u v with
                | none => rfl
                | some _ => have := G₁.acyclic u v (by rw [h]; rfl); omega
              · have hvT : v.val = k₁ + 1 := by omega
                have hvV : (parLeftMap k₁ k₂ v).val = k₁ + k₂ + 1 :=
                  parLeftMap_val_of_gt k₁ k₂ (by omega)
                rw [dite_eq_right (by omega), dite_eq_left hvV]
                congr 1
                · exact Fin.ext huV
                · exact Fin.ext hvT.symm
          · have huT : u.val = k₁ + 1 := by omega
            have huV : (parLeftMap k₁ k₂ u).val = k₁ + k₂ + 1 :=
              parLeftMap_val_of_gt k₁ k₂ hu1
            rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
            symm; cases h : G₁.edge u v with
            | none => rfl
            | some _ => have := G₁.acyclic u v (by rw [h]; rfl); omega
      rw [he]
    simp_rw [hedge]
  have hR_eq : ∀ S₂ : Finset (Fin k₂),
      (parAdd G₁ G₂).pathWeight α (S₂.map embR) = G₂.pathWeight α S₂ := by
    intro S₂
    have hflt : ((List.finRange (k₁ + k₂)).filter fun i => decide (i ∈ S₂.map embR)) =
        ((List.finRange k₂).filter fun i => decide (i ∈ S₂)).map embR := by
      rw [filter_finRange_add]
      have hnil :
          ((List.finRange k₁).filter ((fun i => decide (i ∈ S₂.map embR)) ∘ Fin.castAdd k₂)) =
          [] := filter_eq_nil_of_forall_false _ _ fun x _ => by
        simp only [Function.comp_apply, decide_eq_false_iff_not, mem_map]
        rintro ⟨y, _, hy⟩
        have hv := congrArg Fin.val hy
        simp only [embR, Function.Embedding.coeFn_mk, Fin.val_castAdd, Fin.val_natAdd] at hv; omega
      rw [hnil, List.map_nil, List.nil_append]
      congr 1; refine List.filter_congr fun y _ => ?_
      simp only [Function.comp_apply, decide_eq_decide, mem_map]
      exact ⟨fun ⟨a, ha, hay⟩ => (Fin.natAdd_injective k₂ k₁ hay) ▸ ha, fun hy => ⟨y, hy, rfl⟩⟩
    dsimp only [pathWeight, chainNodes]
    rw [hflt, List.map_map]
    have hmap : ((parAdd G₁ G₂).src ::
        ((List.finRange k₂).filter fun i => decide (i ∈ S₂)).map ((parAdd G₁ G₂).internal ∘ embR) ++
        [(parAdd G₁ G₂).snk]) =
        (G₂.src :: ((List.finRange k₂).filter fun i => decide (i ∈ S₂)).map G₂.internal ++
          [G₂.snk]).map (parRightMap k₁ k₂) := by
      simp only [List.cons_append, List.map_cons, List.map_append, List.map_map]
      refine congrArg₂ List.cons ?_ (congrArg₂ List.append ?_ (congrArg List.singleton ?_))
      · exact Fin.ext (parRightMap_val_of_zero k₁ k₂ rfl).symm
      · refine List.map_congr_left fun x _ => Fin.ext ?_
        have hx : (G₂.internal x).val ≠ 0 := by dsimp only [internal]; omega
        rw [Function.comp_apply, Function.comp_apply, parRightMap_val_of_ne_zero k₁ k₂ hx]
        dsimp only [internal, embR, Function.Embedding.coeFn_mk]; simp only [Fin.val_natAdd]; omega
      · exact Fin.ext (by
          rw [parRightMap_val_of_ne_zero k₁ k₂ (by dsimp only [snk, Fin.last]; omega)]
          dsimp only [snk, Fin.last]; omega)
    rw [hmap, listEdgeProd_map]
    have hedge : ∀ u v : Fin (k₂ + 2),
        (parAdd G₁ G₂).edgeWeight α (parRightMap k₁ k₂ u) (parRightMap k₁ k₂ v) =
          G₂.edgeWeight α u v := by
      intro u v
      dsimp only [edgeWeight]
      have he : (parAdd G₁ G₂).edge (parRightMap k₁ k₂ u) (parRightMap k₁ k₂ v) = G₂.edge u v := by
        dsimp only [parAdd]
        by_cases hu0 : u.val = 0
        · have huV : (parRightMap k₁ k₂ u).val = 0 := parRightMap_val_of_zero k₁ k₂ hu0
          rw [dite_eq_left huV]
          by_cases hv0 : v.val = 0
          · have hvV : (parRightMap k₁ k₂ v).val = 0 := parRightMap_val_of_zero k₁ k₂ hv0
            rw [dite_eq_right (by omega), dite_eq_right (by omega)]
            symm; cases h : G₂.edge u v with
            | none => rfl
            | some _ => have := G₂.acyclic u v (by rw [h]; rfl); omega
          · have hvV : (parRightMap k₁ k₂ v).val = k₁ + v.val :=
              parRightMap_val_of_ne_zero k₁ k₂ hv0
            by_cases hv2 : v.val ≤ k₂
            · rw [dite_eq_right (by omega), dite_eq_left (by omega)]
              congr 1
              · exact Fin.ext (by simp only [Fin.val_zero]; omega)
              · exact Fin.ext (by dsimp only; omega)
            · have hvT : v.val = k₂ + 1 := by omega
              rw [dite_eq_right (by omega), dite_eq_right (by omega)]
              have hu_eq : u = 0 := Fin.ext hu0
              have hv_eq : v = Fin.last (k₂ + 1) := Fin.ext hvT
              rw [hu_eq, hv_eq, G₂.no_st]
        · have huV : (parRightMap k₁ k₂ u).val = k₁ + u.val :=
            parRightMap_val_of_ne_zero k₁ k₂ hu0
          rw [dite_eq_right (by omega), dite_eq_right (by omega)]
          by_cases hu2 : u.val ≤ k₂
          · rw [dite_eq_left (by omega)]
            by_cases hv0 : v.val = 0
            · have hvV : (parRightMap k₁ k₂ v).val = 0 := parRightMap_val_of_zero k₁ k₂ hv0
              rw [dite_eq_right (by omega)]
              symm; cases h : G₂.edge u v with
              | none => rfl
              | some _ => have := G₂.acyclic u v (by rw [h]; rfl); omega
            · have hvV : (parRightMap k₁ k₂ v).val = k₁ + v.val :=
                parRightMap_val_of_ne_zero k₁ k₂ hv0
              rw [dite_eq_left (by omega)]
              congr 1 <;> exact Fin.ext (by dsimp only; omega)
          · have huT : u.val = k₂ + 1 := by omega
            rw [dite_eq_right (by omega)]
            symm; cases h : G₂.edge u v with
            | none => rfl
            | some _ => have := G₂.acyclic u v (by rw [h]; rfl); omega
      rw [he]
    simp_rw [hedge]
  rw [evalPoly, ← Finset.sum_subset (Finset.subset_univ (A₁ ∪ A₂)) (fun S _ h => hzero_out S h),
    Finset.sum_union hdisj]
  have hsum1 : ∑ S ∈ A₁, (parAdd G₁ G₂).pathWeight α S = G₁.evalPoly α := by
    rw [Finset.sum_image (fun _ _ _ _ h => Finset.map_injective embL h)]
    simp_rw [hL_eq]
    rw [evalPoly, ← Finset.sum_erase_add _ _ (mem_univ (∅ : Finset (Fin k₁))),
      G₁.pathWeight_empty α, add_zero]
  have hsum2 : ∑ S ∈ A₂, (parAdd G₁ G₂).pathWeight α S = G₂.evalPoly α := by
    rw [Finset.sum_image (fun _ _ _ _ h => Finset.map_injective embR h)]
    simp_rw [hR_eq]
    rw [evalPoly, ← Finset.sum_erase_add _ _ (mem_univ (∅ : Finset (Fin k₂))),
      G₂.pathWeight_empty α, add_zero]
  rw [hsum1, hsum2]

/-- Map a vertex of `G₁` into `serMul G₁ G₂` (`0..k₁+1 ↦ 0..k₁+1`, sending `G₁.snk` to `mid`). -/
private def serLeftMap (k₁ k₂ : ℕ) (u : Fin (k₁ + 2)) : Fin (k₁ + 1 + k₂ + 2) :=
  ⟨u.val, by omega⟩

/-- Map a vertex of `G₂` into `serMul G₁ G₂` (`0..k₂+1 ↦ (k₁+1)..(k₁+1+k₂+1)`). -/
private def serRightMap (k₁ k₂ : ℕ) (u : Fin (k₂ + 2)) : Fin (k₁ + 1 + k₂ + 2) :=
  ⟨k₁ + 1 + u.val, by omega⟩

/-- Series composition of two gated DAGs identifying `G₁.snk` with `G₂.src` at internal junction
vertex `mid = k₁`. -/
private def serMul (G₁ : GatedDAG K n m k₁) (G₂ : GatedDAG K n m k₂) :
    GatedDAG K n m (k₁ + 1 + k₂) where
  pos := by omega
  edge u v :=
    if h1 : u.val ≤ k₁ ∧ v.val ≤ k₁ + 1 then
      G₁.edge ⟨u.val, by omega⟩ ⟨v.val, by omega⟩
    else if h2 : k₁ + 1 ≤ u.val ∧ k₁ + 1 ≤ v.val then
      G₂.edge ⟨u.val - (k₁ + 1), by omega⟩ ⟨v.val - (k₁ + 1), by omega⟩
    else none
  acyclic u v h := by
    split_ifs at h with h1 h2
    · exact G₁.acyclic ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ h
    · have := G₂.acyclic ⟨u.val - (k₁ + 1), by omega⟩ ⟨v.val - (k₁ + 1), by omega⟩ h
      dsimp only at this; omega
    · simp only [Option.isSome_none, Bool.false_eq_true] at h
  no_st := by
    have h1 : ¬((0 : Fin (k₁ + 1 + k₂ + 2)).val ≤ k₁ ∧
        (Fin.last (k₁ + 1 + k₂ + 1)).val ≤ k₁ + 1) := by
      simp only [Fin.val_last]; have := G₂.pos; omega
    have h2 : ¬(k₁ + 1 ≤ (0 : Fin (k₁ + 1 + k₂ + 2)).val ∧
        k₁ + 1 ≤ (Fin.last (k₁ + 1 + k₂ + 1)).val) := by
      change ¬(k₁ + 1 ≤ 0 ∧ _); omega
    rw [dite_eq_right h1, dite_eq_right h2]

private theorem evalPoly_serMul [CommSemiring K] (G₁ : GatedDAG K n m k₁) (G₂ : GatedDAG K n m k₂)
    (α : Fin m → Bool) :
    (serMul G₁ G₂).evalPoly α = G₁.evalPoly α * G₂.evalPoly α := by
  let mid : Fin (k₁ + 1 + k₂) := ⟨k₁, by omega⟩
  let embL : Fin k₁ ↪ Fin (k₁ + 1 + k₂) :=
    ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let embR : Fin k₂ ↪ Fin (k₁ + 1 + k₂) :=
    ⟨fun j => ⟨k₁ + 1 + j.val, by omega⟩, fun _ _ h => Fin.ext (by
      have hv := congrArg Fin.val h; dsimp only at hv; omega)⟩
  have hmid_val : mid.val = k₁ := rfl
  have hembL_val : ∀ x : Fin k₁, (embL x).val = x.val := fun _ => rfl
  have hembR_val : ∀ y : Fin k₂, (embR y).val = k₁ + 1 + y.val := fun _ => rfl
  let comb (p : Finset (Fin k₁) × Finset (Fin k₂)) : Finset (Fin (k₁ + 1 + k₂)) :=
    insert mid (p.1.map embL ∪ p.2.map embR)
  have hcomb_inj : Function.Injective comb := by
    rintro ⟨A₁, A₂⟩ ⟨B₁, B₂⟩ heq
    refine Prod.ext (Finset.ext fun x => ?_) (Finset.ext fun y => ?_)
    · have hmem := Finset.ext_iff.1 heq (embL x)
      have hneL : embL x ≠ mid := fun h => by
        have hv := congrArg Fin.val h; rw [hembL_val, hmid_val] at hv; omega
      have hnotR : ∀ S : Finset (Fin k₂), embL x ∉ S.map embR := fun S h => by
        obtain ⟨y, _, hy⟩ := mem_map.1 h
        have hv := congrArg Fin.val hy; rw [hembL_val, hembR_val] at hv; omega
      simp only [comb, mem_insert, mem_union, hneL, false_or, hnotR, or_false, mem_map,
        embL.injective.eq_iff, exists_eq_right] at hmem
      exact hmem
    · have hmem := Finset.ext_iff.1 heq (embR y)
      have hneR : embR y ≠ mid := fun h => by
        have hv := congrArg Fin.val h; rw [hembR_val, hmid_val] at hv; omega
      have hnotL : ∀ S : Finset (Fin k₁), embR y ∉ S.map embL := fun S h => by
        obtain ⟨x, _, hx⟩ := mem_map.1 h
        have hv := congrArg Fin.val hx; rw [hembL_val, hembR_val] at hv; omega
      simp only [comb, mem_insert, mem_union, hneR, false_or, hnotL, mem_map,
        embR.injective.eq_iff, exists_eq_right] at hmem
      exact hmem
  have hzero_no_mid : ∀ S : Finset (Fin (k₁ + 1 + k₂)), mid ∉ S →
      (serMul G₁ G₂).pathWeight α S = 0 := by
    intro S hnomid
    refine (serMul G₁ G₂).pathWeight_eq_zero_of_not_isActivePath α fun hact => ?_
    have hjump : ∀ l : List (Fin (k₁ + 1 + k₂ + 2)), l.Pairwise (· ≤ ·) →
        (∃ a ∈ l, a.val < k₁ + 1) → (∃ b ∈ l, k₁ + 1 < b.val) →
        (∀ c ∈ l, c.val ≠ k₁ + 1) →
        ∃ u v, (u, v) ∈ l.zip l.tail ∧ u.val < k₁ + 1 ∧ k₁ + 1 < v.val := by
      intro l
      induction l with
      | nil => intro _ ⟨_, h, _⟩; cases h
      | cons a tl ih =>
        intro hpw ⟨x, hx, hxlt⟩ ⟨y, hy, hygt⟩ hne
        cases tl with
        | nil => simp only [List.mem_singleton] at hx hy; subst hx; subst hy; omega
        | cons b rest =>
          have ha_ne : a.val ≠ k₁ + 1 := hne a List.mem_cons_self
          have hb_ne : b.val ≠ k₁ + 1 := hne b (List.mem_cons_of_mem _ List.mem_cons_self)
          by_cases ha : a.val < k₁ + 1
          · by_cases hb : k₁ + 1 < b.val
            · exact ⟨a, b, List.mem_cons_self, ha, hb⟩
            · have hpw_tl := (List.pairwise_cons.1 hpw).2
              have hy_tl : ∃ y' ∈ b :: rest, k₁ + 1 < y'.val := by
                rcases List.mem_cons.1 hy with rfl | htl; · omega
                · exact ⟨y, htl, hygt⟩
              obtain ⟨u, v, huv, hu, hv⟩ := ih hpw_tl ⟨b, List.mem_cons_self, by omega⟩ hy_tl
                (fun c hc => hne c (List.mem_cons_of_mem _ hc))
              exact ⟨u, v, List.mem_cons_of_mem _ huv, hu, hv⟩
          · exfalso
            rcases List.mem_cons.1 hx with rfl | htl; · omega
            · have hle : a.val ≤ x.val := (List.pairwise_cons.1 hpw).1 x htl; omega
    have hpw_nodes : ((serMul G₁ G₂).chainNodes S).Pairwise (· ≤ ·) := by
      dsimp only [chainNodes]
      rw [List.cons_append, List.pairwise_cons]
      refine ⟨fun x _ => Fin.zero_le x, ?_⟩
      rw [List.pairwise_append]
      refine ⟨((List.pairwise_le_finRange _).filter _).map (serMul G₁ G₂).internal
        (fun _ _ h => Nat.succ_le_succ h),
        List.pairwise_singleton _ _, fun x _ y hy => ?_⟩
      simp only [List.mem_singleton] at hy; subst hy; exact Fin.le_last x
    have hno_mid_nodes : ∀ c ∈ (serMul G₁ G₂).chainNodes S, c.val ≠ k₁ + 1 := by
      intro c hc
      dsimp only [chainNodes] at hc
      rw [List.cons_append, List.mem_cons] at hc
      rcases hc with rfl | hc
      · change 0 ≠ k₁ + 1; omega
      · rw [List.mem_append] at hc
        rcases hc with hc | hc
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
          have hxS : x ∈ S := by
            simpa only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] using hx
          intro heq
          have : x = mid := Fin.ext (by dsimp only [internal, mid] at heq ⊢; omega)
          exact hnomid (this ▸ hxS)
        · rw [List.mem_singleton] at hc; subst hc
          change k₁ + 1 + k₂ + 1 ≠ k₁ + 1; have := G₂.pos; omega
    obtain ⟨u, v, huv, hult, hvgt⟩ := hjump ((serMul G₁ G₂).chainNodes S) hpw_nodes
      ⟨(serMul G₁ G₂).src, List.mem_cons_self, by change 0 < k₁ + 1; omega⟩
      ⟨(serMul G₁ G₂).snk, by
        dsimp only [chainNodes]
        exact List.mem_append_right _ List.mem_cons_self, by
        change k₁ + 1 < k₁ + 1 + k₂ + 1; have := G₂.pos; omega⟩
      hno_mid_nodes
    obtain ⟨_, _, hedge, _⟩ := zip_mem_of_isChain hact huv
    dsimp only [serMul] at hedge
    rw [dite_eq_right (by omega), dite_eq_right (by omega)] at hedge
    cases hedge
  have hcomb_eq : ∀ p : Finset (Fin k₁) × Finset (Fin k₂),
      (serMul G₁ G₂).pathWeight α (comb p) = G₁.pathWeight α p.1 * G₂.pathWeight α p.2 := by
    rintro ⟨S₁, S₂⟩
    have hflt : ((List.finRange (k₁ + 1 + k₂)).filter fun i => decide (i ∈ comb (S₁, S₂))) =
        ((List.finRange k₁).filter fun i => decide (i ∈ S₁)).map embL ++
          mid :: ((List.finRange k₂).filter fun i => decide (i ∈ S₂)).map embR := by
      rw [filter_finRange_add (k₁ + 1) k₂, filter_finRange_add k₁ 1, List.map_append,
        List.append_assoc, List.map_map]
      have h1 : List.finRange 1 = [0] := rfl
      have hmid_in : decide (mid ∈ comb (S₁, S₂)) = true :=
        decide_eq_true (mem_insert_self mid _)
      refine congrArg₂ List.append ?_ ?_
      · rw [show (Fin.castAdd k₂ ∘ Fin.castAdd 1 : Fin k₁ → Fin (k₁ + 1 + k₂)) = embL from
          funext fun x => Fin.ext rfl]
        refine congrArg (List.map embL) (List.filter_congr fun x _ => ?_)
        have hneL : embL x ≠ mid := fun h => by
          have hv := congrArg Fin.val h; rw [hembL_val, hmid_val] at hv; omega
        have hnotR : embL x ∉ S₂.map embR := fun h => by
          obtain ⟨y, _, hy⟩ := mem_map.1 h
          have hv := congrArg Fin.val hy; rw [hembL_val, hembR_val] at hv; omega
        have hcomp : Fin.castAdd k₂ (Fin.castAdd 1 x) = embL x := Fin.ext rfl
        simp only [Function.comp_apply, hcomp, comb, mem_insert, mem_union, hneL, false_or, hnotR,
          or_false]
        simp only [mem_map, embL.injective.eq_iff, exists_eq_right]
      · have h0eq : Fin.castAdd k₂ (Fin.natAdd k₁ (0 : Fin 1)) = mid :=
          Fin.ext (by simp only [mid, Fin.val_castAdd, Fin.val_natAdd, Fin.val_zero, add_zero])
        rw [h1, List.filter_cons, List.filter_nil, Function.comp_apply, Function.comp_apply,
          h0eq, hmid_in, ite_eq_left rfl, List.map_singleton, List.map_singleton,
          List.singleton_append]
        refine congrArg (List.cons mid) ?_
        rw [show (Fin.natAdd (k₁ + 1) : Fin k₂ → Fin (k₁ + 1 + k₂)) = embR from
          funext fun y => Fin.ext (by rw [hembR_val]; exact Fin.val_natAdd (k₁ + 1) y)]
        refine congrArg (List.map embR) (List.filter_congr fun y _ => ?_)
        have hneR : embR y ≠ mid := fun h => by
          have hv := congrArg Fin.val h; rw [hembR_val, hmid_val] at hv; omega
        have hnotL : embR y ∉ S₁.map embL := fun h => by
          obtain ⟨x, _, hx⟩ := mem_map.1 h
          have hv := congrArg Fin.val hx; rw [hembL_val, hembR_val] at hv; omega
        simp only [Function.comp_apply, comb, mem_insert, mem_union, hneR, false_or, hnotL]
        simp only [mem_map, embR.injective.eq_iff, exists_eq_right]
    dsimp only [pathWeight, chainNodes]
    have hsplit : (serMul G₁ G₂).src ::
        ((List.finRange (k₁ + 1 + k₂)).filter fun i => decide (i ∈ comb (S₁, S₂))).map
          (serMul G₁ G₂).internal ++ [(serMul G₁ G₂).snk] =
        ((serMul G₁ G₂).src ::
          (((List.finRange k₁).filter fun i => decide (i ∈ S₁)).map embL).map
            (serMul G₁ G₂).internal) ++
          (serMul G₁ G₂).internal mid ::
          ((((List.finRange k₂).filter fun i => decide (i ∈ S₂)).map embR).map
            (serMul G₁ G₂).internal ++ [(serMul G₁ G₂).snk]) := by
      rw [hflt, List.map_append, List.map_cons, List.cons_append, List.append_assoc]
      rfl
    rw [hsplit, listEdgeProd_append_mid]
    congr 1
    · have hmapL : ((serMul G₁ G₂).src ::
          (((List.finRange k₁).filter fun i => decide (i ∈ S₁)).map embL).map
            (serMul G₁ G₂).internal) ++ [(serMul G₁ G₂).internal mid] =
          (G₁.src :: ((List.finRange k₁).filter fun i => decide (i ∈ S₁)).map G₁.internal ++
            [G₁.snk]).map (serLeftMap k₁ k₂) := by
        simp only [List.cons_append, List.map_cons, List.map_append, List.map_map]
        refine congrArg₂ List.cons (Fin.ext rfl)
          (congrArg₂ List.append (List.map_congr_left fun x _ => Fin.ext rfl)
            (congrArg List.singleton (Fin.ext rfl)))
      rw [hmapL, listEdgeProd_map]
      have hedgeL : ∀ u v : Fin (k₁ + 2),
          (serMul G₁ G₂).edgeWeight α (serLeftMap k₁ k₂ u) (serLeftMap k₁ k₂ v) =
            G₁.edgeWeight α u v := by
        intro u v
        dsimp only [edgeWeight, serMul, serLeftMap]
        by_cases hu : u.val ≤ k₁
        · rw [dite_eq_left ⟨hu, by omega⟩]
        · rw [dite_eq_right (fun h => hu h.1)]
          by_cases hv : k₁ + 1 ≤ v.val
          · have huT : u.val = k₁ + 1 := by omega
            have hvT : v.val = k₁ + 1 := by omega
            rw [dite_eq_left ⟨by omega, hv⟩]
            have h1' :
                G₂.edge ⟨u.val - (k₁ + 1), by omega⟩ ⟨v.val - (k₁ + 1), by omega⟩ = none := by
              cases h : G₂.edge ⟨u.val - (k₁ + 1), by omega⟩ ⟨v.val - (k₁ + 1), by omega⟩ with
              | none => rfl
              | some _ => have := G₂.acyclic _ _ (by rw [h]; rfl); dsimp only at this; omega
            have h2' : G₁.edge u v = none := by
              cases h : G₁.edge u v with
              | none => rfl
              | some _ => have := G₁.acyclic u v (by rw [h]; rfl); omega
            rw [h1', h2']
          · rw [dite_eq_right (fun h => hv h.2)]
            have h2' : G₁.edge u v = none := by
              cases h : G₁.edge u v with
              | none => rfl
              | some _ => have := G₁.acyclic u v (by rw [h]; rfl); omega
            rw [h2']
      simp_rw [hedgeL]
    · have hmapR : (serMul G₁ G₂).internal mid ::
          ((((List.finRange k₂).filter fun i => decide (i ∈ S₂)).map embR).map
            (serMul G₁ G₂).internal ++ [(serMul G₁ G₂).snk]) =
          (G₂.src :: ((List.finRange k₂).filter fun i => decide (i ∈ S₂)).map G₂.internal ++
            [G₂.snk]).map (serRightMap k₁ k₂) := by
        simp only [List.cons_append, List.map_cons, List.map_append, List.map_map]
        refine congrArg₂ List.cons
          (Fin.ext (by simp only [internal, mid, serRightMap, src, Fin.val_zero, add_zero]))
          (congrArg₂ List.append
            (List.map_congr_left fun y _ => Fin.ext (by
              simp only [Function.comp_apply, internal, serRightMap, hembR_val]; omega))
            (congrArg List.singleton
              (Fin.ext (by dsimp only [snk, serRightMap, Fin.last]; omega))))
      rw [hmapR, listEdgeProd_map]
      have hedgeR : ∀ u v : Fin (k₂ + 2),
          (serMul G₁ G₂).edgeWeight α (serRightMap k₁ k₂ u) (serRightMap k₁ k₂ v) =
            G₂.edgeWeight α u v := by
        intro u v
        dsimp only [edgeWeight, serMul, serRightMap]
        rw [dite_eq_right (by omega), dite_eq_left ⟨by omega, by omega⟩]
        congr 2 <;> exact Fin.ext (by dsimp only; omega)
      simp_rw [hedgeR]
  have himg :
      Finset.univ.image comb = univ.filter fun S : Finset (Fin (k₁ + 1 + k₂)) => mid ∈ S := by
    ext S; simp only [mem_image, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨p, rfl⟩; exact mem_insert_self mid _
    · intro hmid
      let S₁ : Finset (Fin k₁) := univ.filter fun x => embL x ∈ S
      let S₂ : Finset (Fin k₂) := univ.filter fun y => embR y ∈ S
      refine ⟨(S₁, S₂), Finset.ext fun z => ?_⟩
      simp only [comb, S₁, S₂, mem_insert, mem_union, mem_map, mem_filter, mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
        · exact hmid
        · exact hx
        · exact hy
      · intro hz
        by_cases hlt : z.val < k₁
        · exact Or.inr (Or.inl ⟨⟨z.val, hlt⟩, by convert hz, Fin.ext rfl⟩)
        · by_cases heq : z.val = k₁
          · exact Or.inl (Fin.ext heq)
          · have heqR : embR ⟨z.val - (k₁ + 1), by omega⟩ = z :=
              Fin.ext (by rw [hembR_val]; dsimp only; omega)
            exact Or.inr (Or.inr ⟨⟨z.val - (k₁ + 1), by omega⟩, heqR.symm ▸ hz, heqR⟩)
  rw [evalPoly,
    ← Finset.sum_subset (Finset.subset_univ (univ.filter fun S => mid ∈ S))
      (fun S _ h => hzero_no_mid S (by simpa only [mem_filter, mem_univ, true_and] using h)),
    ← himg, Finset.sum_image (fun _ _ _ _ h => hcomb_inj h)]
  simp_rw [hcomb_eq]
  rw [Fintype.sum_prod_type, evalPoly, evalPoly, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S₁ _ => by rw [Finset.mul_sum]

/-- Compiled formula DAG carrying its internal vertex count `numInternal` alongside `dag`. -/
structure CompiledDAG (K : Type u) (n m : ℕ) where
  /-- Number of internal DAG vertices (`≥ 1`). -/
  numInternal : ℕ
  /-- Underlying `GatedDAG` on `numInternal` internal vertices. -/
  dag : GatedDAG K n m numInternal

/-- Compile any arithmetic formula `F : Formula (arithSignature K) (n + m)` into a simple,
topologically ordered `CompiledDAG K n m`. -/
def ofFormula [One K] : Formula (arithSignature K) (n + m) → CompiledDAG K n m
  | .input i =>
    if h : i.val < n then ⟨1, leaf (.inl ⟨i.val, h⟩) none⟩
    else ⟨1, leaf (.inr 1) (some ⟨i.val - n, by omega⟩)⟩
  | .gate op args =>
    match op with
    | .const c => ⟨1, leaf (.inr c) none⟩
    | .add =>
      let G₁ := ofFormula (args 0)
      let G₂ := ofFormula (args 1)
      ⟨G₁.numInternal + G₂.numInternal, parAdd G₁.dag G₂.dag⟩
    | .mul =>
      let G₁ := ofFormula (args 0)
      let G₂ := ofFormula (args 1)
      ⟨G₁.numInternal + 1 + G₂.numInternal, serMul G₁.dag G₂.dag⟩

/-- **Exact evaluation identity for `GatedDAG.ofFormula`**: for every Boolean assignment `α`,
the active-path sum of `(ofFormula F).dag` equals the projected formula evaluation. -/
theorem evalPoly_ofFormula [CommSemiring K] (F : Formula (arithSignature K) (n + m))
    (α : Fin m → Bool) :
    (ofFormula F).dag.evalPoly α =
      projection (booleanAssignment α) (F.eval (arithInterpretationWith K C) X) := by
  induction F with
  | input i =>
    simp only [ofFormula, Formula.eval_input, projection_X]
    by_cases h : i.val < n
    · rw [dite_eq_left h]
      dsimp only
      rw [evalPoly_leaf]
      have hval : booleanAssignment (K := K) (n := n) α i = Sum.inl ⟨i.val, h⟩ := by
        have hcast : i = Fin.castAdd m ⟨i.val, h⟩ := Fin.ext rfl
        conv_lhs => rw [hcast]
        simp only [booleanAssignment, Fin.append_left]
      rw [hval, Sum.elim_inl]
    · rw [dite_eq_right h]
      dsimp only
      rw [evalPoly_leaf]
      have hval : booleanAssignment (K := K) (n := n) α i =
          Sum.inr (bif α ⟨i.val - n, by omega⟩ then 1 else 0) := by
        have hnat : i = Fin.natAdd n ⟨i.val - n, by omega⟩ := Fin.ext (by
          dsimp only [Fin.val_natAdd]; omega)
        conv_lhs => rw [hnat]
        simp only [booleanAssignment, Fin.append_right]
      rw [hval, Sum.elim_inr]
      cases hα : α ⟨i.val - n, by omega⟩ <;> simp only [hα, Bool.cond_false, Bool.cond_true,
        Bool.false_eq_true, ↓reduceIte, Sum.elim_inr, map_zero, map_one]
  | gate op args ih =>
    cases op with
    | const c =>
      simp only [ofFormula, Formula.eval_gate, arithInterpretationWith, evalPoly_leaf,
        Sum.elim_inr, projection_C]
    | add =>
      simp only [ofFormula, evalPoly_parAdd, Formula.eval_gate, arithInterpretationWith,
        map_add, ih 0, ih 1]
    | mul =>
      simp only [ofFormula, evalPoly_serMul, Formula.eval_gate, arithInterpretationWith,
        map_mul, ih 0, ih 1]

/-- Linear internal-vertex bound: `(ofFormula F).numInternal ≤ 2 * F.size + 1`. -/
theorem numInternal_ofFormula_le [One K] (F : Formula (arithSignature K) (n + m)) :
    (ofFormula F).numInternal ≤ 2 * F.size + 1 := by
  induction F with
  | input i =>
    dsimp only [ofFormula]; split_ifs <;> simp only [Formula.size_input] <;> omega
  | gate op args ih =>
    cases op with
    | const c => simp only [ofFormula, Formula.size_gate]; omega
    | add =>
      have h0 := ih 0; have h1 := ih 1
      simp only [ofFormula, Formula.size_gate, Fin.sum_univ_two]; omega
    | mul =>
      have h0 := ih 0; have h1 := ih 1
      simp only [ofFormula, Formula.size_gate, Fin.sum_univ_two]; omega

private theorem gatedEdgeCount_leaf_le [One K] (wt : Fin n ⊕ K) (g : Option (Fin m)) :
    (leaf (K := K) wt g).gatedEdgeCount ≤ 1 := by
  dsimp only [gatedEdgeCount]
  refine (Finset.card_le_card (t := {((0 : Fin 3), (1 : Fin 3))}) fun ⟨u, v⟩ hp => ?_).trans
    (by rw [Finset.card_singleton])
  simp only [mem_filter, mem_univ, true_and, mem_singleton, Prod.ext_iff, Fin.ext_iff] at hp ⊢
  dsimp only [leaf] at hp
  by_cases h1 : u.val = 0 ∧ v.val = 1
  · exact h1
  · rw [ite_eq_right h1] at hp
    by_cases h2 : u.val = 1 ∧ v.val = 2
    · rw [ite_eq_left h2] at hp; cases hp
    · rw [ite_eq_right h2] at hp; cases hp

private theorem gatedEdgeCount_parAdd_le (G₁ : GatedDAG K n m k₁) (G₂ : GatedDAG K n m k₂) :
    (parAdd G₁ G₂).gatedEdgeCount ≤ G₁.gatedEdgeCount + G₂.gatedEdgeCount := by
  dsimp only [gatedEdgeCount]
  let S := Finset.univ.filter fun p : Fin (k₁ + k₂ + 2) × Fin (k₁ + k₂ + 2) =>
    (((parAdd G₁ G₂).edge p.1 p.2).bind Prod.snd).isSome
  let S₁ := Finset.univ.filter fun p : Fin (k₁ + 2) × Fin (k₁ + 2) =>
    ((G₁.edge p.1 p.2).bind Prod.snd).isSome
  let S₂ := Finset.univ.filter fun p : Fin (k₂ + 2) × Fin (k₂ + 2) =>
    ((G₂.edge p.1 p.2).bind Prod.snd).isSome
  let f₁ (p : Fin (k₁ + 2) × Fin (k₁ + 2)) : Fin (k₁ + k₂ + 2) × Fin (k₁ + k₂ + 2) :=
    (parLeftMap k₁ k₂ p.1, parLeftMap k₁ k₂ p.2)
  let f₂ (p : Fin (k₂ + 2) × Fin (k₂ + 2)) : Fin (k₁ + k₂ + 2) × Fin (k₁ + k₂ + 2) :=
    (parRightMap k₁ k₂ p.1, parRightMap k₁ k₂ p.2)
  have hsub : S ⊆ S₁.image f₁ ∪ S₂.image f₂ := by
    intro ⟨u, v⟩ hp
    simp only [S, mem_filter, mem_univ, true_and] at hp
    dsimp only [parAdd] at hp
    by_cases hu : u.val = 0
    · rw [dite_eq_left hu] at hp
      by_cases hv1 : 1 ≤ v.val ∧ v.val ≤ k₁
      · rw [dite_eq_left hv1] at hp
        refine mem_union_left _ (mem_image.2 ⟨(0, ⟨v.val, by omega⟩),
          mem_filter.2 ⟨mem_univ _, hp⟩, Prod.ext (Fin.ext (by
            dsimp only [f₁, parLeftMap]; rw [dite_eq_left (by change 0 ≤ k₁; omega)]
            exact hu.symm))
            (Fin.ext (by dsimp only [f₁, parLeftMap]; rw [dite_eq_left hv1.2]))⟩)
      · rw [dite_eq_right hv1] at hp
        by_cases hv2 : k₁ + 1 ≤ v.val ∧ v.val ≤ k₁ + k₂
        · rw [dite_eq_left hv2] at hp
          refine mem_union_right _ (mem_image.2 ⟨(0, ⟨v.val - k₁, by omega⟩),
            mem_filter.2 ⟨mem_univ _, hp⟩, Prod.ext (Fin.ext (by
              dsimp only [f₂, parRightMap]
              rw [dite_eq_left (by rfl : (0 : Fin (k₂ + 2)).val = 0)]; exact hu.symm))
              (Fin.ext (by
                dsimp only [f₂, parRightMap]
                rw [dite_eq_right (by omega)]; dsimp only; omega))⟩)
        · rw [dite_eq_right hv2] at hp; cases hp
    · rw [dite_eq_right hu] at hp
      by_cases hu1 : 1 ≤ u.val ∧ u.val ≤ k₁
      · rw [dite_eq_left hu1] at hp
        by_cases hv1 : 1 ≤ v.val ∧ v.val ≤ k₁
        · rw [dite_eq_left hv1] at hp
          refine mem_union_left _ (mem_image.2 ⟨(⟨u.val, by omega⟩, ⟨v.val, by omega⟩),
            mem_filter.2 ⟨mem_univ _, hp⟩, Prod.ext (Fin.ext (by
              dsimp only [f₁, parLeftMap]; rw [dite_eq_left hu1.2]))
              (Fin.ext (by dsimp only [f₁, parLeftMap]; rw [dite_eq_left hv1.2]))⟩)
        · rw [dite_eq_right hv1] at hp
          by_cases hvT : v.val = k₁ + k₂ + 1
          · rw [dite_eq_left hvT] at hp
            refine mem_union_left _ (mem_image.2 ⟨(⟨u.val, by omega⟩, Fin.last (k₁ + 1)),
              mem_filter.2 ⟨mem_univ _, hp⟩, Prod.ext (Fin.ext (by
                dsimp only [f₁, parLeftMap]; rw [dite_eq_left hu1.2]))
                (Fin.ext (by
                  dsimp only [f₁, parLeftMap, Fin.last]
                  rw [dite_eq_right (by omega)]; dsimp only; omega))⟩)
          · rw [dite_eq_right hvT] at hp; cases hp
      · rw [dite_eq_right hu1] at hp
        by_cases hu2 : k₁ + 1 ≤ u.val ∧ u.val ≤ k₁ + k₂
        · rw [dite_eq_left hu2] at hp
          by_cases hv2 : k₁ + 1 ≤ v.val ∧ v.val ≤ k₁ + k₂ + 1
          · rw [dite_eq_left hv2] at hp
            refine mem_union_right _ (mem_image.2
              ⟨(⟨u.val - k₁, by omega⟩, ⟨v.val - k₁, by omega⟩),
                mem_filter.2 ⟨mem_univ _, hp⟩,
                Prod.ext
                  (Fin.ext (by
                    dsimp only [f₂, parRightMap]
                    rw [dite_eq_right (by omega)]; dsimp only; omega))
                  (Fin.ext (by
                    dsimp only [f₂, parRightMap]
                    rw [dite_eq_right (by omega)]; dsimp only; omega))⟩)
          · rw [dite_eq_right hv2] at hp; cases hp
        · rw [dite_eq_right hu2] at hp; cases hp
  change S.card ≤ S₁.card + S₂.card
  calc S.card ≤ (S₁.image f₁ ∪ S₂.image f₂).card := Finset.card_le_card hsub
    _ ≤ (S₁.image f₁).card + (S₂.image f₂).card := Finset.card_union_le _ _
    _ ≤ S₁.card + S₂.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le

private theorem gatedEdgeCount_serMul_le (G₁ : GatedDAG K n m k₁) (G₂ : GatedDAG K n m k₂) :
    (serMul G₁ G₂).gatedEdgeCount ≤ G₁.gatedEdgeCount + G₂.gatedEdgeCount := by
  dsimp only [gatedEdgeCount]
  let S := Finset.univ.filter fun p : Fin (k₁ + 1 + k₂ + 2) × Fin (k₁ + 1 + k₂ + 2) =>
    (((serMul G₁ G₂).edge p.1 p.2).bind Prod.snd).isSome
  let S₁ := Finset.univ.filter fun p : Fin (k₁ + 2) × Fin (k₁ + 2) =>
    ((G₁.edge p.1 p.2).bind Prod.snd).isSome
  let S₂ := Finset.univ.filter fun p : Fin (k₂ + 2) × Fin (k₂ + 2) =>
    ((G₂.edge p.1 p.2).bind Prod.snd).isSome
  let f₁ (p : Fin (k₁ + 2) × Fin (k₁ + 2)) : Fin (k₁ + 1 + k₂ + 2) × Fin (k₁ + 1 + k₂ + 2) :=
    (serLeftMap k₁ k₂ p.1, serLeftMap k₁ k₂ p.2)
  let f₂ (p : Fin (k₂ + 2) × Fin (k₂ + 2)) : Fin (k₁ + 1 + k₂ + 2) × Fin (k₁ + 1 + k₂ + 2) :=
    (serRightMap k₁ k₂ p.1, serRightMap k₁ k₂ p.2)
  have hsub : S ⊆ S₁.image f₁ ∪ S₂.image f₂ := by
    intro ⟨u, v⟩ hp
    simp only [S, mem_filter, mem_univ, true_and] at hp
    dsimp only [serMul] at hp
    by_cases h1 : u.val ≤ k₁ ∧ v.val ≤ k₁ + 1
    · rw [dite_eq_left h1] at hp
      refine mem_union_left _ (mem_image.2 ⟨(⟨u.val, by omega⟩, ⟨v.val, by omega⟩),
        mem_filter.2 ⟨mem_univ _, hp⟩, Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩)
    · rw [dite_eq_right h1] at hp
      by_cases h2 : k₁ + 1 ≤ u.val ∧ k₁ + 1 ≤ v.val
      · rw [dite_eq_left h2] at hp
        refine mem_union_right _ (mem_image.2
          ⟨(⟨u.val - (k₁ + 1), by omega⟩, ⟨v.val - (k₁ + 1), by omega⟩),
            mem_filter.2 ⟨mem_univ _, hp⟩,
            Prod.ext (Fin.ext (by dsimp only [f₂, serRightMap]; omega))
              (Fin.ext (by dsimp only [f₂, serRightMap]; omega))⟩)
      · rw [dite_eq_right h2] at hp; cases hp
  change S.card ≤ S₁.card + S₂.card
  calc S.card ≤ (S₁.image f₁ ∪ S₂.image f₂).card := Finset.card_le_card hsub
    _ ≤ (S₁.image f₁).card + (S₂.image f₂).card := Finset.card_union_le _ _
    _ ≤ S₁.card + S₂.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le

/-- Linear gated-edge bound: `(ofFormula F).dag.gatedEdgeCount ≤ F.size + 1`. -/
theorem gatedEdgeCount_ofFormula_le [One K] (F : Formula (arithSignature K) (n + m)) :
    (ofFormula F).dag.gatedEdgeCount ≤ F.size + 1 := by
  induction F with
  | input i =>
    dsimp only [ofFormula, Formula.size_input]
    simp only [Nat.zero_add]
    by_cases h : i.val < n
    · rw [dite_eq_left h]; exact gatedEdgeCount_leaf_le (K := K) _ _
    · rw [dite_eq_right h]; exact gatedEdgeCount_leaf_le (K := K) _ _
  | gate op args ih =>
    cases op with
    | const c =>
      have h1 := gatedEdgeCount_leaf_le (K := K) (n := n) (m := m) (.inr c) none
      simp only [ofFormula, Formula.size_gate]; omega
    | add =>
      have h0 := ih 0; have h1 := ih 1
      have h2 := gatedEdgeCount_parAdd_le (ofFormula (args 0)).dag (ofFormula (args 1)).dag
      simp only [ofFormula, Formula.size_gate, Fin.sum_univ_two]; omega
    | mul =>
      have h0 := ih 0; have h1 := ih 1
      have h2 := gatedEdgeCount_serMul_le (ofFormula (args 0)).dag (ofFormula (args 1)).dag
      simp only [ofFormula, Formula.size_gate, Fin.sum_univ_two]; omega

end GatedDAG

end Cslib.Circuits.Arithmetic
