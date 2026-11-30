/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Matrix.HamiltonianCycle
public import Mathlib.Logic.Equiv.Option

/-!
# Splitting a vertex keeps the Hamiltonian cycle sum

Read a square matrix `M` over `α` as arc weights of the complete directed graph on `α`. Split a
vertex `a` into `a` and a new vertex `none`: the only arc leaving `a` goes to `none`, with weight
`1`, and `none` takes over the arcs that left `a` (`Matrix.splitVertex`). Every Hamiltonian cycle
of the new graph of nonzero weight enters `none` from `a`, so contracting that arc is a bijection
onto the Hamiltonian cycles of the old graph that keeps the weights
(`Matrix.hamiltonianCycleSum_splitVertex`).

This is the padding step in the proof of Corollary 6 of the manuscript of #8623
[Anonymous, Section 11][Anonymous2026MonotoneCNF]: splitting a vertex into a forced path pads a
projection of `HC_m` to any larger order, and each entry of `M` labels at most one arc of the new
matrix.

## Main definitions

* `Matrix.splitVertex`: the matrix with vertex `a` split along a forced arc.

## Main results

* `Matrix.hamiltonianCycleSum_splitVertex`: splitting a vertex keeps the Hamiltonian cycle sum.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Section 11][Anonymous2026MonotoneCNF]
-/

public section

namespace Matrix

open Equiv Finset

variable {α : Type*} [Fintype α] [DecidableEq α] {R : Type*} [CommSemiring R]

/-- Split vertex `a` of the arc weights `M` along a forced arc `a → none` of weight `1`: the new
vertex `none` takes over the arcs leaving `a`, and `a` keeps only the forced arc. -/
@[expose] def splitVertex (M : Matrix α α R) (a : α) : Matrix (Option α) (Option α) R
  | some i, some j => if i = a then 0 else M i j
  | some i, none => if i = a then 1 else 0
  | none, some j => M a j
  | none, none => 0

/-- A permutation is one cycle through all of a type when every two elements are in the same
cycle. -/
private theorem isCycleOn_univ_iff {β : Type*} (f : Perm β) :
    f.IsCycleOn Set.univ ↔ ∀ x y, f.SameCycle x y :=
  ⟨fun h x y => h.2 (Set.mem_univ x) (Set.mem_univ y),
    fun h => ⟨Set.bijOn_univ.2 f.bijective, fun x _ y _ => h x y⟩⟩

/-- The cycle through the split graph: `σ` with the forced arc `a → none` inserted. -/
private def lift (a : α) (σ : Perm α) : Perm (Option α) := σ.optionCongr * swap (some a) none

omit [Fintype α] in
private theorem lift_some_self (a : α) (σ : Perm α) : lift a σ (some a) = none := by
  simp [lift]

omit [Fintype α] in
private theorem lift_none (a : α) (σ : Perm α) : lift a σ none = some (σ a) := by
  simp [lift]

omit [Fintype α] in
private theorem lift_some_of_ne {a i : α} (σ : Perm α) (h : i ≠ a) :
    lift a σ (some i) = some (σ i) := by
  simp [lift, swap_apply_of_ne_of_ne (by simpa using h : some i ≠ some a) (Option.some_ne_none i)]

omit [Fintype α] in
/-- Every vertex is in the cycle of `lift a σ` through its image under `σ`. -/
private theorem sameCycle_lift (a : α) (σ : Perm α) (x : α) :
    (lift a σ).SameCycle (some x) (some (σ x)) := by
  by_cases hx : x = a
  · subst hx
    have h : (lift x σ) (lift x σ (some x)) = some (σ x) := by
      rw [lift_some_self, lift_none]
    rw [← h, Perm.sameCycle_apply_right, Perm.sameCycle_apply_right]
  · rw [← lift_some_of_ne σ hx, Perm.sameCycle_apply_right]

omit [Fintype α] in
private theorem isCycleOn_lift_iff [Finite α] (a : α) (σ : Perm α) :
    (lift a σ).IsCycleOn Set.univ ↔ σ.IsCycleOn Set.univ := by
  rw [isCycleOn_univ_iff, isCycleOn_univ_iff]
  constructor
  · intro h x y
    obtain ⟨n, hn⟩ := (h (some x) (some y)).exists_nat_pow_eq
    -- the invariant: the `n`-th successor of `some x` is in the `σ`-cycle of `x`, reading `none`
    -- as `a`
    have key : ∀ n : ℕ, σ.SameCycle x (((lift a σ ^ n) (some x)).getD a) := by
      intro n
      induction n with
      | zero => exact Perm.SameCycle.refl σ x
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply]
        rcases hv : (lift a σ ^ n) (some x) with _ | z
        · rw [hv] at ih
          rw [lift_none]
          exact Perm.sameCycle_apply_right.2 ih
        · rw [hv] at ih
          by_cases hz : z = a
          · subst hz
            rw [lift_some_self]
            exact ih
          · rw [lift_some_of_ne σ hz]
            exact Perm.sameCycle_apply_right.2 ih
    simpa [hn] using key n
  · intro h
    have hsome : ∀ x y, (lift a σ).SameCycle (some x) (some y) := by
      intro x y
      obtain ⟨n, rfl⟩ := (h x y).exists_nat_pow_eq
      induction n with
      | zero => exact Perm.SameCycle.refl _ _
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply]
        exact ih.trans (sameCycle_lift a σ _)
    have hnone : (lift a σ).SameCycle none (some a) := by
      rw [← lift_some_self a σ, Perm.sameCycle_apply_left]
    intro u v
    rcases u with _ | x <;> rcases v with _ | y
    · exact Perm.SameCycle.refl _ _
    · exact hnone.trans (hsome a y)
    · exact (hsome x a).trans hnone.symm
    · exact hsome x y

omit [Fintype α] in
private theorem lift_injective (a : α) : Function.Injective (lift a) := by
  intro σ τ h
  refine Equiv.ext fun i => ?_
  by_cases hi : i = a
  · subst hi
    have := congrArg (· none) h
    simpa [lift_none] using this
  · have := congrArg (· (some i)) h
    simpa [lift_some_of_ne _ hi] using this

/-- The weight of `lift a σ` in the split graph is the weight of `σ`. -/
private theorem prod_splitVertex_lift (M : Matrix α α R) (a : α) (σ : Perm α) :
    ∏ o, splitVertex M a o (lift a σ o) = ∏ i, M i (σ i) := by
  rw [Fintype.prod_option, lift_none, Fintype.prod_eq_mul_prod_compl a,
    Fintype.prod_eq_mul_prod_compl a, lift_some_self]
  simp only [splitVertex, ite_true, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi : i ≠ a := by simpa using hi
  rw [lift_some_of_ne σ hi]
  simp [hi]

/-- **Splitting a vertex keeps the Hamiltonian cycle sum.** -/
theorem hamiltonianCycleSum_splitVertex (M : Matrix α α R) (a : α) :
    (splitVertex M a).hamiltonianCycleSum = M.hamiltonianCycleSum := by
  classical
  unfold hamiltonianCycleSum
  symm
  refine Finset.sum_bij_ne_zero (fun σ _ _ => lift a σ) (fun σ hσ _ => ?_)
    (fun σ _ _ τ _ _ h => lift_injective a h) (fun τ hτ hne => ?_)
    (fun σ _ _ => (prod_splitVertex_lift M a σ).symm)
  · simpa [isCycleOn_lift_iff] using hσ
  · -- a cycle of nonzero weight takes the forced arc out of `a`
    have hfor : τ (some a) = none := by
      by_contra hne'
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hne'
      exact hne (Finset.prod_eq_zero (Finset.mem_univ (some a)) (by simp [hj, splitVertex]))
    set ρ := τ * swap (some a) none
    have hρ : ∀ x, ∃ x', ρ (some x) = some x' := by
      intro x
      refine Option.ne_none_iff_exists'.1 fun h => ?_
      have : ρ none = none := by simp [ρ, hfor]
      exact Option.some_ne_none x (ρ.injective (h.trans this.symm))
    let σ : Perm α := removeNone ρ
    have hlift : lift a σ = τ := by
      have hc : σ.optionCongr = ρ := by
        refine Equiv.ext fun o => ?_
        rcases o with _ | x
        · simp [ρ, hfor]
        · simpa [σ] using removeNone_some ρ (hρ x)
      simp [lift, hc, ρ, mul_assoc]
    refine ⟨σ, ?_, ?_, hlift⟩
    · have hτc : τ.IsCycleOn Set.univ := by simpa using hτ
      rw [← hlift, isCycleOn_lift_iff] at hτc
      simpa using hτc
    · rw [prod_splitVertex_lift M a σ |>.symm, hlift]
      exact hne

end Matrix
