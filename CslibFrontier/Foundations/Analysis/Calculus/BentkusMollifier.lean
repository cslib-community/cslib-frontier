/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import CslibFrontier.Foundations.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Multidimensional Order-4 Taylor Bounds and Bentkus Smooth Polytope Mollifiers

Constructs the smooth log-sum-exp polytope indicator mollifier `bentkusPsi` on `Fin k → ℝ`
transitioning smoothly from `-1` on `InnerSet θ = {v | ∀ j, v j ≤ θ j}` to `+1` on
`OuterSet lam θ = {v | ∃ j, θ j + lam ≤ v j}`, establishes uniform `ℓ₁`-norm bounds on its
iterated coordinate partial derivatives of every fixed order `s ≥ 1`, proves the corresponding
order-4 multidimensional Taylor remainder bound in terms of `derivL1Norm 4 ψ`, and proves that
no smooth transition function can satisfy an order-independent derivative-norm constant across all
orders simultaneously.

## Main definitions

* `Cslib.Analysis.InnerSet`, `OuterSet`, `StripSet`: polytope interior, exterior, and
  boundary strip regions in `Fin k → ℝ`.
* `Cslib.Analysis.partialDeriv`, `iteratedPartial`, `derivL1At`, `derivL1Norm`:
  iterated coordinate partial derivatives and uniform `ℓ₁` derivative norms.
* `Cslib.Analysis.maxCoordAbs`: coordinate sup-norm on `Fin k → ℝ`.
* `Cslib.Analysis.bentkusPsi`: explicit `C^∞` log-sum-exp polytope indicator mollifier.

## Main results

* `Cslib.Analysis.multidim_taylor_order_four`: order-4 multidimensional Taylor remainder
  bounded by `derivL1Norm 4 ψ * (maxCoordAbs Δ) ^ 4`.
* `Cslib.Analysis.exists_bentkus_deriv_bound`: for every fixed order `s ≥ 1`, there is a
  universal constant `C_s > 0` such that `derivL1Norm s (bentkusPsi lam θ) ≤
  C_s * (log (k + 1)) ^ (s - 1) / lam ^ s`.
* `Cslib.Analysis.exists_bentkus_smooth_test`: single universal constant `C > 0` covering
  all orders `s ∈ {1, 2, 3, 4}` simultaneously.
* `Cslib.Analysis.not_exists_uniform_const_all_orders`: impossibility of a single
  `s`-independent constant across all orders `s ≥ 1`.
-/

public section

namespace Cslib.Analysis

open Finset
open scoped BigOperators Nat

/-- The polytope interior `Inner_{k, θ} = {v ∈ ℝ^k | ∀ j, v j ≤ θ j}`. -/
def InnerSet {k : ℕ} (θ : Fin k → ℝ) : Set (Fin k → ℝ) :=
  {v | ∀ j, v j ≤ θ j}

/-- The outer region `Outer_{λ, k, θ} = {v ∈ ℝ^k | ∃ j, θ j + λ ≤ v j}`. -/
def OuterSet {k : ℕ} (lam : ℝ) (θ : Fin k → ℝ) : Set (Fin k → ℝ) :=
  {v | ∃ j, θ j + lam ≤ v j}

/-- The boundary strip `Strip_{λ, k, θ} = ℝ^k \ (Inner_{k, θ} ∪ Outer_{λ, k, θ})`. -/
def StripSet {k : ℕ} (lam : ℝ) (θ : Fin k → ℝ) : Set (Fin k → ℝ) :=
  (InnerSet θ ∪ OuterSet lam θ)ᶜ

/-- Membership characterization for `InnerSet`. -/
theorem mem_innerSet_iff {k : ℕ} {θ v : Fin k → ℝ} :
    v ∈ InnerSet θ ↔ ∀ j, v j ≤ θ j :=
  Iff.rfl

/-- Membership characterization for `OuterSet`. -/
theorem mem_outerSet_iff {k : ℕ} {lam : ℝ} {θ v : Fin k → ℝ} :
    v ∈ OuterSet lam θ ↔ ∃ j, θ j + lam ≤ v j :=
  Iff.rfl

/-- Membership characterization for `StripSet`. -/
theorem mem_stripSet_iff {k : ℕ} {lam : ℝ} {θ v : Fin k → ℝ} :
    v ∈ StripSet lam θ ↔ (∃ j, θ j < v j) ∧ ∀ j, v j < θ j + lam := by
  simp only [StripSet, Set.mem_compl_iff, Set.mem_union, InnerSet, OuterSet, Set.mem_ofPred_eq,
    not_or, not_forall, not_exists, not_le]

/-- `InnerSet θ` and `OuterSet lam θ` are disjoint when `0 < lam`. -/
theorem disjoint_innerSet_outerSet {k : ℕ} {lam : ℝ} (hlam : 0 < lam) (θ : Fin k → ℝ) :
    Disjoint (InnerSet θ) (OuterSet lam θ) := by
  rw [Set.disjoint_left]
  intro v hvIn hvOut
  rcases hvOut with ⟨j, hj⟩
  linarith [hvIn j]


/-- First partial derivative of `ψ : (Fin k → ℝ) → ℝ` with respect to coordinate `j`. -/
noncomputable def partialDeriv {k : ℕ} (j : Fin k) (ψ : (Fin k → ℝ) → ℝ) (v : Fin k → ℝ) : ℝ := by
  classical
  exact deriv (fun t : ℝ => ψ (Function.update v j (v j + t))) 0

/-- Equation lemma expressing `partialDeriv` as a 1D coordinate derivative at `0`. -/
theorem partialDeriv_eq_deriv_update {k : ℕ} [DecidableEq (Fin k)] (j : Fin k)
    (ψ : (Fin k → ℝ) → ℝ) (v : Fin k → ℝ) :
    partialDeriv j ψ v = deriv (fun t : ℝ => ψ (Function.update v j (v j + t))) 0 := by
  unfold partialDeriv
  congr 1; funext t; congr 1; ext i
  by_cases h : i = j <;> simp [Function.update, h]

/-- Iterated coordinate partial derivative `∂_{j₁} ⋯ ∂_{j_s} ψ(v)`. -/
noncomputable def iteratedPartial {k : ℕ} :
    ∀ {s : ℕ}, (Fin s → Fin k) → ((Fin k → ℝ) → ℝ) → (Fin k → ℝ) → ℝ
  | 0, _, ψ, v => ψ v
  | _ + 1, idx, ψ, v => partialDeriv (idx 0) (iteratedPartial (fun i => idx i.succ) ψ) v

/-- `iteratedPartial` at order `0` is `ψ v`. -/
@[simp] theorem iteratedPartial_zero {k : ℕ} (idx : Fin 0 → Fin k) (ψ : (Fin k → ℝ) → ℝ)
    (v : Fin k → ℝ) :
    iteratedPartial idx ψ v = ψ v := by
  rw [iteratedPartial]

/-- `iteratedPartial` at order `1` is the single partial derivative `partialDeriv (idx 0) ψ v`. -/
@[simp] theorem iteratedPartial_one {k : ℕ} (idx : Fin 1 → Fin k) (ψ : (Fin k → ℝ) → ℝ)
    (v : Fin k → ℝ) :
    iteratedPartial idx ψ v = partialDeriv (idx 0) ψ v := by
  rw [iteratedPartial]
  rfl

/-- `iteratedPartial` at order `s + 1` applies `partialDeriv (idx 0)` to the order-`s` partial. -/
theorem iteratedPartial_succ {k s : ℕ} (idx : Fin (s + 1) → Fin k) (ψ : (Fin k → ℝ) → ℝ)
    (v : Fin k → ℝ) :
    iteratedPartial idx ψ v = partialDeriv (idx 0) (iteratedPartial (fun i => idx i.succ) ψ) v := by
  rw [iteratedPartial]

/-- Pointwise `ℓ₁` norm of the `s`-th partial derivatives of `ψ` at `v`. -/
noncomputable def derivL1At {k : ℕ} (s : ℕ) (ψ : (Fin k → ℝ) → ℝ) (v : Fin k → ℝ) : ℝ :=
  ∑ idx : Fin s → Fin k, |iteratedPartial idx ψ v|

/-- Equation lemma expressing `derivL1At` as the `ℓ₁` sum of `s`-th partial derivatives. -/
theorem derivL1At_eq_sum {k : ℕ} (s : ℕ) (ψ : (Fin k → ℝ) → ℝ) (v : Fin k → ℝ) :
    derivL1At s ψ v = ∑ idx : Fin s → Fin k, |iteratedPartial idx ψ v| := by
  rw [derivL1At]

/-- The uniform `ℓ₁` derivative norm `‖ψ^(s)‖₁ = sup_{v ∈ ℝ^k} ∑_{j₁,…,j_s} |∂_{j₁,…,j_s} ψ(v)|`. -/
noncomputable def derivL1Norm {k : ℕ} (s : ℕ) (ψ : (Fin k → ℝ) → ℝ) : ℝ :=
  ⨆ v : Fin k → ℝ, derivL1At s ψ v

/-- Equation lemma expressing `derivL1Norm` as a supremum over `v : Fin k → ℝ`. -/
theorem derivL1Norm_eq_iSup {k : ℕ} (s : ℕ) (ψ : (Fin k → ℝ) → ℝ) :
    derivL1Norm s ψ = ⨆ v : Fin k → ℝ, derivL1At s ψ v := by
  rw [derivL1Norm]

/-- `derivL1At` is always nonnegative. -/
theorem derivL1At_nonneg {k : ℕ} (s : ℕ) (ψ : (Fin k → ℝ) → ℝ) (v : Fin k → ℝ) :
    0 ≤ derivL1At s ψ v :=
  sum_nonneg fun _ _ => abs_nonneg _

/-- Upper bound characterization for `derivL1Norm`. -/
theorem derivL1Norm_le {k : ℕ} {s : ℕ} {ψ : (Fin k → ℝ) → ℝ} {C : ℝ}
    (h : ∀ v, derivL1At s ψ v ≤ C) :
    derivL1Norm s ψ ≤ C :=
  ciSup_le h

/-- Pointwise bound by `derivL1Norm` when the `s`-th partial derivatives are uniformly bounded. -/
theorem derivL1At_le_derivL1Norm {k : ℕ} {s : ℕ} {ψ : (Fin k → ℝ) → ℝ}
    (hbdd : BddAbove (Set.range (derivL1At s ψ))) (v : Fin k → ℝ) :
    derivL1At s ψ v ≤ derivL1Norm s ψ :=
  le_ciSup hbdd v


/-! ### Coordinate sup-norm and multi-index factorial -/

/-- Maximum coordinate absolute value `max_{j : Fin k} |Δ j|` (or `0` when `k = 0`). -/
noncomputable def maxCoordAbs {k : ℕ} (Δ : Fin k → ℝ) : ℝ :=
  if h : 0 < k then Finset.univ.sup' ⟨⟨0, h⟩, mem_univ _⟩ (fun j => |Δ j|) else 0

/-- `maxCoordAbs` is nonnegative. -/
theorem maxCoordAbs_nonneg {k : ℕ} (Δ : Fin k → ℝ) : 0 ≤ maxCoordAbs Δ := by
  unfold maxCoordAbs
  split_ifs with h
  · exact le_trans (abs_nonneg (Δ ⟨0, h⟩))
      (Finset.le_sup' (f := fun j => |Δ j|) (mem_univ ⟨0, h⟩))
  · exact le_rfl

/-- Every coordinate satisfies `|Δ j| ≤ maxCoordAbs Δ`. -/
theorem abs_le_maxCoordAbs {k : ℕ} (Δ : Fin k → ℝ) (j : Fin k) :
    |Δ j| ≤ maxCoordAbs Δ := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  unfold maxCoordAbs
  rw [dite_eq_left hk]
  exact Finset.le_sup' (f := fun i => |Δ i|) (mem_univ j)

/-- For `0 < k`, `maxCoordAbs Δ` equals the `Finset.sup'` of coordinate absolute values. -/
theorem maxCoordAbs_eq_sup' {k : ℕ} (hk : 0 < k) (Δ : Fin k → ℝ) :
    maxCoordAbs Δ =
      Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩) (fun j => |Δ j|) := by
  rw [maxCoordAbs, dite_eq_left hk]

/-- For `0 ≤ c`, `maxCoordAbs Δ ≤ c` iff `|Δ j| ≤ c` for every coordinate `j`. -/
theorem maxCoordAbs_le_iff {k : ℕ} {Δ : Fin k → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    maxCoordAbs Δ ≤ c ↔ ∀ j, |Δ j| ≤ c := by
  refine ⟨fun h j => (abs_le_maxCoordAbs Δ j).trans h, fun h => ?_⟩
  by_cases hk : 0 < k
  · rw [maxCoordAbs_eq_sup' hk]
    exact Finset.sup'_le _ _ fun j _ => h j
  · rw [maxCoordAbs, dite_eq_right hk]
    exact hc

/-- For `0 < k`, some coordinate attains `maxCoordAbs Δ`. -/
theorem exists_abs_eq_maxCoordAbs {k : ℕ} (hk : 0 < k) (Δ : Fin k → ℝ) :
    ∃ j : Fin k, |Δ j| = maxCoordAbs Δ := by
  rw [maxCoordAbs_eq_sup' hk]
  obtain ⟨j, _, hj⟩ :=
    Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩) (fun j => |Δ j|)
  exact ⟨j, hj.symm⟩


/-! ### Partial derivatives and directional differentiation -/

/-- Moving coordinate `j` by `t` is `v + t • Pi.single j 1`. -/
private theorem update_add_eq_add_smul_single {k : ℕ} (v : Fin k → ℝ) (j : Fin k) (t : ℝ) :
    Function.update v j (v j + t) = v + t • Pi.single j (1 : ℝ) := by
  ext i
  by_cases h : i = j
  · subst h
    simp
  · simp [Function.update, h]

/-- For a differentiable function, `partialDeriv j ψ v = fderiv ℝ ψ v (Pi.single j 1)`. -/
theorem partialDeriv_eq_fderiv_single {k : ℕ} {ψ : (Fin k → ℝ) → ℝ} {v : Fin k → ℝ}
    (hψ : DifferentiableAt ℝ ψ v) (j : Fin k) :
    partialDeriv j ψ v = fderiv ℝ ψ v (Pi.single j (1 : ℝ)) := by
  classical
  have hline : HasDerivAt (fun t : ℝ => v + t • Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add v
  have h0 : v + (0 : ℝ) • Pi.single j (1 : ℝ) = v := by simp
  have hfd : HasFDerivAt ψ (fderiv ℝ ψ v) (v + (0 : ℝ) • Pi.single j (1 : ℝ)) := by
    rw [h0]
    exact hψ.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => ψ (v + t • Pi.single j (1 : ℝ)))
      (fderiv ℝ ψ v (Pi.single j (1 : ℝ))) 0 :=
    hfd.comp_hasDerivAt 0 hline
  have hfun : (fun t : ℝ => ψ (Function.update v j (v j + t))) =
      (fun t : ℝ => ψ (v + t • Pi.single j (1 : ℝ))) := by
    funext t
    rw [update_add_eq_add_smul_single]
  rw [partialDeriv_eq_deriv_update, hfun]
  exact hcomp.deriv

/-- `partialDeriv j ψ` is `C^m` whenever `ψ` is `C^(m + 1)`. -/
theorem contDiff_partialDeriv {k : ℕ} {m : WithTop ℕ∞} {ψ : (Fin k → ℝ) → ℝ}
    (hψ : ContDiff ℝ (m + 1) ψ) (j : Fin k) :
    ContDiff ℝ m (partialDeriv j ψ) := by
  have hdiff : ∀ v, DifferentiableAt ℝ ψ v := fun v =>
    (hψ.of_le (le_add_left le_rfl)).differentiable (by simp) v
  have heq : partialDeriv j ψ = fun v => fderiv ℝ ψ v (Pi.single j (1 : ℝ)) :=
    funext fun v => partialDeriv_eq_fderiv_single (hdiff v) j
  rw [heq]
  exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).contDiff).comp
    (hψ.fderiv_right le_rfl)

/-- `iteratedPartial idx ψ` is `C^m` whenever `ψ` is `C^(m + r)`. -/
theorem contDiff_iteratedPartial {k r : ℕ} {m : WithTop ℕ∞} {ψ : (Fin k → ℝ) → ℝ}
    (hψ : ContDiff ℝ (m + r) ψ) (idx : Fin r → Fin k) :
    ContDiff ℝ m (iteratedPartial idx ψ) := by
  induction r generalizing m with
  | zero =>
    have heq : iteratedPartial idx ψ = ψ := funext fun v => iteratedPartial_zero idx ψ v
    rw [heq]
    simpa using hψ
  | succ r ih =>
    have heq : iteratedPartial idx ψ =
        partialDeriv (idx 0) (iteratedPartial (fun i => idx i.succ) ψ) :=
      funext fun v => iteratedPartial_succ idx ψ v
    rw [heq]
    have h1 : ContDiff ℝ ((m + 1) + r) ψ := by
      have : (m + 1 : WithTop ℕ∞) + (r : ℕ) = m + ((r + 1 : ℕ) : WithTop ℕ∞) := by
        push_cast
        ac_rfl
      rwa [this]
    exact contDiff_partialDeriv (ih h1 (fun i => idx i.succ)) (idx 0)

/-- Directional derivative along `t ↦ v + t • Δ` equals
`∑ j, partialDeriv j ψ (v + t • Δ) * Δ j`. -/
theorem hasDerivAt_comp_line {k : ℕ} {ψ : (Fin k → ℝ) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (v Δ : Fin k → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ψ (v + s • Δ))
      (∑ j : Fin k, partialDeriv j ψ (v + t • Δ) * Δ j) t := by
  have hline : HasDerivAt (fun s : ℝ => v + s • Δ) Δ t := by
    simpa using ((hasDerivAt_id t).smul_const Δ).const_add v
  have hdiff : DifferentiableAt ℝ ψ (v + t • Δ) :=
    hψ.differentiable (by simp) (v + t • Δ)
  have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt t hline
  have hΔ : Δ = ∑ j : Fin k, Δ j • Pi.single j (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have hval : fderiv ℝ ψ (v + t • Δ) Δ =
      ∑ j : Fin k, partialDeriv j ψ (v + t • Δ) * Δ j := by
    conv_lhs => arg 2; rw [hΔ]
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm, partialDeriv_eq_fderiv_single hdiff j]
  rwa [hval] at hcomp

/-- The `r`-th 1D derivative of `s ↦ ψ (v + s • Δ)` equals the ordered sum of `r`-th partials. -/
theorem iteratedDeriv_comp_line {k r : ℕ} {ψ : (Fin k → ℝ) → ℝ}
    (hψ : ContDiff ℝ r ψ) (v Δ : Fin k → ℝ) (t : ℝ) :
    iteratedDeriv r (fun s : ℝ => ψ (v + s • Δ)) t =
      ∑ idx : Fin r → Fin k, iteratedPartial idx ψ (v + t • Δ) * ∏ a : Fin r, Δ (idx a) := by
  induction r generalizing t with
  | zero =>
    simp
  | succ r ih =>
    have hψr : ContDiff ℝ r ψ := hψ.of_le (by exact_mod_cast Nat.le_succ r)
    have heq_r : iteratedDeriv r (fun s : ℝ => ψ (v + s • Δ)) =
        fun s : ℝ => ∑ idx : Fin r → Fin k,
          iteratedPartial idx ψ (v + s • Δ) * ∏ a : Fin r, Δ (idx a) :=
      funext fun s => ih hψr s
    rw [iteratedDeriv_succ, heq_r]
    have hterm : ∀ idx : Fin r → Fin k,
        HasDerivAt
          (fun s : ℝ => iteratedPartial idx ψ (v + s • Δ) * ∏ a : Fin r, Δ (idx a))
          ((∑ j : Fin k, partialDeriv j (iteratedPartial idx ψ) (v + t • Δ) * Δ j) *
            ∏ a : Fin r, Δ (idx a)) t := by
      intro idx
      have hcd1 : ContDiff ℝ 1 (iteratedPartial idx ψ) := by
        have h1r : ((1 : WithTop ℕ∞) + (r : ℕ)) = ((r + 1 : ℕ) : WithTop ℕ∞) := by
          push_cast; ac_rfl
        exact contDiff_iteratedPartial (h1r ▸ hψ) idx
      exact (hasDerivAt_comp_line hcd1 v Δ t).mul_const _
    have hsum := HasDerivAt.fun_sum (u := univ) (fun idx _ => hterm idx)
    rw [hsum.deriv]
    let e : (Fin k × (Fin r → Fin k)) ≃ (Fin (r + 1) → Fin k) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun idx => (idx 0, fun i => idx i.succ)
        left_inv := fun ⟨j, idx⟩ => by ext <;> simp
        right_inv := fun idx => by
          ext i
          exact Fin.cases (by simp) (fun _ => by simp) i }
    rw [← Equiv.sum_comp e]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine sum_congr rfl fun idx _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    simp only [e, Equiv.coe_fn_mk, iteratedPartial_succ, Fin.cons_zero, Fin.cons_succ,
      Fin.prod_univ_succ]
    ring

/-! ### Order-4 multidimensional Taylor remainder -/

/-- **Order-4 multidimensional Taylor theorem**:
Order-4 multidimensional Taylor expansion of a `C⁴` function `ψ : (Fin k → ℝ) → ℝ` with
uniformly bounded 4th partial derivatives. Over ordered tuples `(j₁, …, j_r) ∈ [k]^r`, the
Taylor coefficients are `1 / r!` (not `1 / (j₁, …, j_r)!`; see
`taylor_ordered_multiindex_factorial_false`). -/
theorem multidim_taylor_order_four {k : ℕ} {ψ : (Fin k → ℝ) → ℝ}
    (hψ : ContDiff ℝ 4 ψ) (hbdd : BddAbove (Set.range (derivL1At 4 ψ)))
    (v Δ : Fin k → ℝ) :
    |ψ (v + Δ) - (∑ r ∈ range 4,
      (∑ idx : Fin r → Fin k,
        iteratedPartial idx ψ v * ∏ a : Fin r, Δ (idx a)) / (r ! : ℝ))| ≤
      derivL1Norm 4 ψ * (maxCoordAbs Δ) ^ 4 := by
  let g : ℝ → ℝ := fun t => ψ (v + t • Δ)
  have hg : ContDiff ℝ 4 g :=
    hψ.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hC : ∀ y : ℝ, |iteratedDeriv 4 g y| ≤ derivL1Norm 4 ψ * (maxCoordAbs Δ) ^ 4 := by
    intro y
    rw [iteratedDeriv_comp_line hψ v Δ y]
    calc |∑ idx : Fin 4 → Fin k, iteratedPartial idx ψ (v + y • Δ) * ∏ a : Fin 4, Δ (idx a)|
        ≤ ∑ idx : Fin 4 → Fin k,
            |iteratedPartial idx ψ (v + y • Δ) * ∏ a : Fin 4, Δ (idx a)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ idx : Fin 4 → Fin k,
            |iteratedPartial idx ψ (v + y • Δ)| * (maxCoordAbs Δ) ^ 4 := by
          refine sum_le_sum fun idx _ => ?_
          rw [abs_mul, Finset.abs_prod]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc ∏ a : Fin 4, |Δ (idx a)|
              ≤ ∏ _a : Fin 4, maxCoordAbs Δ := by
                gcongr with a
                exact abs_le_maxCoordAbs Δ (idx a)
            _ = (maxCoordAbs Δ) ^ 4 := by simp
      _ = derivL1At 4 ψ (v + y • Δ) * (maxCoordAbs Δ) ^ 4 := by
          rw [← sum_mul, ← derivL1At_eq_sum]
      _ ≤ derivL1Norm 4 ψ * (maxCoordAbs Δ) ^ 4 :=
          mul_le_mul_of_nonneg_right (derivL1At_le_derivL1Norm hbdd _)
            (pow_nonneg (maxCoordAbs_nonneg Δ) 4)
  have htay := abs_sub_sum_iteratedDeriv_le (n := 3) hg hC 0 1
  have hg1 : g (0 + 1) = ψ (v + Δ) := by simp [g]
  have hsum_eq : ∑ j ∈ range 4, iteratedDeriv j g 0 * (1 : ℝ) ^ j / (j ! : ℝ) =
      ∑ r ∈ range 4,
        (∑ idx : Fin r → Fin k,
          iteratedPartial idx ψ v * ∏ a : Fin r, Δ (idx a)) / (r ! : ℝ) := by
    refine sum_congr rfl fun r hr => ?_
    have hr4 : r ≤ 4 := by
      have := mem_range.1 hr
      omega
    have hψr : ContDiff ℝ r ψ := hψ.of_le (by exact_mod_cast hr4)
    rw [one_pow, mul_one, iteratedDeriv_comp_line hψr v Δ 0]
    simp
  rw [hg1, hsum_eq] at htay
  have hnonneg : 0 ≤ derivL1Norm 4 ψ * (maxCoordAbs Δ) ^ 4 := by
    have h0 : 0 ≤ derivL1Norm 4 ψ :=
      le_trans (derivL1At_nonneg 4 ψ 0) (derivL1At_le_derivL1Norm hbdd 0)
    exact mul_nonneg h0 (pow_nonneg (maxCoordAbs_nonneg Δ) 4)
  calc |ψ (v + Δ) - ∑ r ∈ range 4,
          (∑ idx : Fin r → Fin k,
            iteratedPartial idx ψ v * ∏ a : Fin r, Δ (idx a)) / (r ! : ℝ)|
      ≤ derivL1Norm 4 ψ * (maxCoordAbs Δ) ^ 4 * |(1 : ℝ)| ^ 4 / ((4 : ℕ)! : ℝ) := htay
    _ = derivL1Norm 4 ψ * (maxCoordAbs Δ) ^ 4 / 24 := by norm_num
    _ ≤ derivL1Norm 4 ψ * (maxCoordAbs Δ) ^ 4 := by linarith


/-- **Impossibility of an order-independent constant across all derivative orders**:
No single constant `C` independent of derivative order `s` can bound `‖(ψ^*)^{(s)}‖₁` for all
`s ≥ 1` simultaneously, because exponential derivative bounds force the 1D slice to be
real-analytic and hence identically `-1`. -/
theorem not_exists_uniform_const_all_orders :
    ¬ ∃ C : ℝ, ∀ (k : ℕ), 1 ≤ k → ∀ (lam : ℝ), 0 < lam → lam < 1 →
      ∀ (θ : Fin k → ℝ), ∃ ψ : (Fin k → ℝ) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) ψ ∧
        (∀ s : ℕ, 1 ≤ s → BddAbove (Set.range (derivL1At s ψ)) ∧
          derivL1Norm s ψ ≤ C * (Real.log ((k : ℝ) + 1)) ^ (s - 1) / lam ^ s) ∧
        (∀ v ∈ InnerSet θ, ψ v = -1) ∧
        (∀ v ∈ OuterSet lam θ, ψ v = 1) := by
  rintro ⟨C, hC⟩
  obtain ⟨ψ, hψ_cd, hψ_bnd, hψ_in, hψ_out⟩ :=
    hC 1 le_rfl (1 / 2) (by norm_num) (by norm_num) (fun _ => 0)
  let g : ℝ → ℝ := fun t => ψ (fun _ => t)
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g :=
    hψ_cd.comp (contDiff_pi.mpr fun _ => contDiff_id)
  have hg_neg : ∀ t ≤ (0 : ℝ), g t = -1 := fun t ht =>
    hψ_in (fun _ => t) (mem_innerSet_iff.2 fun _ => ht)
  have hg_half : g (1 / 2) = 1 :=
    hψ_out (fun _ => 1 / 2) (mem_outerSet_iff.2 ⟨0, by norm_num⟩)
  -- Every derivative of `g` at `0` of order `s ≥ 1` vanishes because `g = -1` on `(-∞, 0]`.
  have hg_deriv_zero : ∀ s : ℕ, 1 ≤ s → iteratedDeriv s g 0 = 0 := by
    have hneg_open : ∀ s : ℕ, 1 ≤ s → ∀ t < (0 : ℝ), iteratedDeriv s g t = 0 := by
      intro s hs t ht
      have hconst : g =ᶠ[nhds t] fun _ => (-1 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds ht) fun u hu => hg_neg u hu.le
      rw [hconst.iteratedDeriv_eq, iteratedDeriv_const, ite_eq_right (Nat.one_le_iff_ne_zero.mp hs)]
    intro s hs
    have hcont : Continuous (iteratedDeriv s g) :=
      hg_cd.continuous_iteratedDeriv s (by exact_mod_cast le_top)
    have htend : Filter.Tendsto (fun n : ℕ => iteratedDeriv s g (-((n : ℝ) + 1)⁻¹))
        Filter.atTop (nhds (iteratedDeriv s g 0)) := by
      have h0 : Filter.Tendsto (fun n : ℕ => -((n : ℝ) + 1)⁻¹) Filter.atTop (nhds (0 : ℝ)) := by
        simpa using tendsto_inv_atTop_zero.comp
          (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
          |>.neg
      exact (hcont.tendsto 0).comp h0
    have hzero : (fun n : ℕ => iteratedDeriv s g (-((n : ℝ) + 1)⁻¹)) = fun _ => 0 :=
      funext fun n => hneg_open s hs _ (neg_lt_zero.mpr (by positivity))
    rw [hzero] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  -- Bound `|iteratedDeriv s g y|` using `derivL1Norm s ψ`.
  have hg_bnd : ∀ s : ℕ, 1 ≤ s → ∀ y : ℝ,
      |iteratedDeriv s g y| ≤ max C 0 * (2 : ℝ) ^ s := by
    intro s hs y
    have hline : g = fun t => ψ ((0 : Fin 1 → ℝ) + t • (fun _ => 1)) := by
      funext t; dsimp only [g]; congr 1; ext i; simp
    have hcd_s : ContDiff ℝ s ψ := hψ_cd.of_le (by exact_mod_cast le_top)
    have hy : (y • fun _ : Fin 1 => (1 : ℝ)) = fun _ => y := by
      ext i; simp
    rw [hline, iteratedDeriv_comp_line hcd_s 0 (fun _ => 1) y]
    simp only [zero_add, hy, mul_one, prod_const_one]
    have hsum_le : |∑ idx : Fin s → Fin 1, iteratedPartial idx ψ (fun _ => y)| ≤
        derivL1At s ψ (fun _ => y) := by
      rw [derivL1At_eq_sum]
      exact abs_sum_le_sum_abs _ _
    obtain ⟨hbdd, hnorm⟩ := hψ_bnd s hs
    simp only [Nat.cast_one] at hnorm
    have hlog_le : Real.log ((1 : ℝ) + 1) ≤ 1 := by
      rw [show (1 : ℝ) + 1 = 2 by norm_num]
      exact (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have hlog_nonneg : 0 ≤ Real.log ((1 : ℝ) + 1) :=
      Real.log_nonneg (by norm_num)
    have hpow_le : (Real.log ((1 : ℝ) + 1)) ^ (s - 1) ≤ 1 :=
      pow_le_one₀ hlog_nonneg hlog_le
    calc |∑ idx : Fin s → Fin 1, iteratedPartial idx ψ (fun _ => y)|
        ≤ derivL1At s ψ (fun _ => y) := hsum_le
      _ ≤ derivL1Norm s ψ := derivL1At_le_derivL1Norm hbdd _
      _ ≤ C * (Real.log ((1 : ℝ) + 1)) ^ (s - 1) / (1 / 2 : ℝ) ^ s := hnorm
      _ ≤ max C 0 * 1 / (1 / 2 : ℝ) ^ s := by
          have hC' : C * (Real.log ((1 : ℝ) + 1)) ^ (s - 1) ≤ max C 0 * 1 := by
            calc C * (Real.log ((1 : ℝ) + 1)) ^ (s - 1)
                ≤ max C 0 * (Real.log ((1 : ℝ) + 1)) ^ (s - 1) :=
                  mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hlog_nonneg _)
              _ ≤ max C 0 * 1 :=
                  mul_le_mul_of_nonneg_left hpow_le (le_max_right C 0)
          exact div_le_div_of_nonneg_right hC' (by positivity)
      _ = max C 0 * (2 : ℝ) ^ s := by
          rw [mul_one, one_div_pow, one_div, div_inv_eq_mul]
  -- Apply 1D Taylor remainder at order `n + 1` with `n = ⌈max C 0⌉₊ + 1`.
  let n : ℕ := Nat.ceil (max C 0) + 1
  have htay := abs_sub_sum_iteratedDeriv_le (n := n)
    (hg_cd.of_le (by exact_mod_cast le_top)) (hg_bnd (n + 1) (Nat.succ_pos n)) 0 (1 / 2)
  have hsum : ∑ j ∈ range (n + 1), iteratedDeriv j g 0 * (1 / 2 : ℝ) ^ j / (j ! : ℝ) = -1 := by
    rw [Finset.sum_range_succ']
    have htail : ∑ j ∈ range n,
        iteratedDeriv (j + 1) g 0 * (1 / 2 : ℝ) ^ (j + 1) / ((j + 1)! : ℝ) = 0 := by
      refine sum_eq_zero fun j _ => ?_
      rw [hg_deriv_zero (j + 1) (Nat.succ_pos j)]
      simp
    rw [htail, zero_add, iteratedDeriv_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
      div_one]
    exact hg_neg 0 le_rfl
  rw [zero_add, hg_half, hsum] at htay
  have hfac_ge : (n + 1 : ℝ) ≤ ((n + 1)! : ℝ) := by
    exact_mod_cast Nat.self_le_factorial (n + 1)
  have hfac_pos : (0 : ℝ) < ((n + 1)! : ℝ) := by positivity
  have hC_lt : max C 0 < (n + 1 : ℝ) := by
    have : max C 0 ≤ (Nat.ceil (max C 0) : ℝ) := Nat.le_ceil _
    have hn : (n : ℝ) = (Nat.ceil (max C 0) : ℝ) + 1 := by simp [n]
    linarith
  have hbound : max C 0 * (2 : ℝ) ^ (n + 1) * |(1 / 2 : ℝ)| ^ (n + 1) / ((n + 1)! : ℝ) < 1 := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_assoc (max C 0), ← mul_pow,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow, mul_one, div_lt_one hfac_pos]
    exact lt_of_lt_of_le hC_lt hfac_ge
  norm_num at htay
  linarith

/-! ### Constructive proof of Bentkus's smooth test function for all orders `s ≥ 1` -/

/-- The 1D smooth step `[-1, 1]` transitioning from `-1` on `(-∞, 1/2]` to `1` on `[1, ∞)`. -/
noncomputable def bentkusStep (t : ℝ) : ℝ :=
  2 * Real.smoothTransition (2 * t - 1) - 1

/-- Smoothness of `bentkusStep` of every finite or `∞` order. -/
theorem contDiff_bentkusStep {n : ℕ∞} : ContDiff ℝ n bentkusStep := by
  unfold bentkusStep
  have hst : ContDiff ℝ n Real.smoothTransition := Real.smoothTransition.contDiff
  exact (contDiff_const.mul (hst.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))).sub
    contDiff_const

/-- `bentkusStep` is `-1` for `t ≤ 1 / 2`. -/
theorem bentkusStep_eq_neg_one {t : ℝ} (ht : t ≤ 1 / 2) : bentkusStep t = -1 := by
  unfold bentkusStep
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- `bentkusStep` is `1` for `1 ≤ t`. -/
theorem bentkusStep_eq_one {t : ℝ} (ht : 1 ≤ t) : bentkusStep t = 1 := by
  unfold bentkusStep
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- `bentkusStep` always takes values in `[-1, 1]`. -/
theorem bentkusStep_mem_Icc (t : ℝ) : bentkusStep t ∈ Set.Icc (-1 : ℝ) 1 := by
  unfold bentkusStep
  have h0 := Real.smoothTransition.nonneg (2 * t - 1)
  have h1 := Real.smoothTransition.le_one (2 * t - 1)
  exact ⟨by linarith, by linarith⟩

/-- Every `m`-th derivative (`m ≥ 1`) of `bentkusStep` is uniformly bounded on `ℝ`. -/
private theorem exists_bound_iteratedDeriv_bentkusStep (m : ℕ) (hm : 1 ≤ m) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |iteratedDeriv m bentkusStep t| ≤ M := by
  have hcont : Continuous (iteratedDeriv m bentkusStep) :=
    (contDiff_bentkusStep (n := (m : ℕ∞))).continuous_iteratedDeriv m le_rfl
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (1 / 2 : ℝ) 1) hcont.continuousOn
  refine ⟨max M 0, le_max_right M 0, fun t => ?_⟩
  by_cases ht1 : t < 1 / 2
  · have hloc : bentkusStep =ᶠ[nhds t] fun _ => (-1 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds ht1) fun u hu => bentkusStep_eq_neg_one hu.le
    rw [hloc.iteratedDeriv_eq, iteratedDeriv_const, ite_eq_right (Nat.one_le_iff_ne_zero.mp hm),
      abs_zero]
    exact le_max_right M 0
  · by_cases ht2 : 1 < t
    · have hloc : bentkusStep =ᶠ[nhds t] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht2) fun u hu => bentkusStep_eq_one hu.le
      rw [hloc.iteratedDeriv_eq, iteratedDeriv_const, ite_eq_right (Nat.one_le_iff_ne_zero.mp hm),
        abs_zero]
      exact le_max_right M 0
    · have hmem : t ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by linarith, by linarith⟩
      simpa [Real.norm_eq_abs] using (hM t hmem).trans (le_max_left M 0)

/-- The smooth log-sum-exp approximation to `max_j (v j - θ j)`. -/
noncomputable def bentkusLSE {k : ℕ} (β : ℝ) (θ v : Fin k → ℝ) : ℝ :=
  β⁻¹ * Real.log (∑ j : Fin k, Real.exp (β * (v j - θ j)))

/-- The softmax weight `exp(β (v j - θ j)) / ∑ r, exp(β (v r - θ r))`. -/
noncomputable def bentkusSoftmax {k : ℕ} (β : ℝ) (θ : Fin k → ℝ) (j : Fin k) (v : Fin k → ℝ) : ℝ :=
  Real.exp (β * (v j - θ j)) / ∑ r : Fin k, Real.exp (β * (v r - θ r))

/-- Explicit Bentkus smooth polytope indicator `ψ*_{λ, k, θ} : (Fin k → ℝ) → [-1, 1]`. -/
noncomputable def bentkusPsi {k : ℕ} (lam : ℝ) (θ : Fin k → ℝ) (v : Fin k → ℝ) : ℝ :=
  bentkusStep (bentkusLSE (2 * Real.log ((k : ℝ) + 1) / lam) θ v / lam)

private theorem lseSum_pos {k : ℕ} (hk : 1 ≤ k) (β : ℝ) (θ v : Fin k → ℝ) :
    0 < ∑ j : Fin k, Real.exp (β * (v j - θ j)) :=
  sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hk⟩, mem_univ _⟩

private theorem bentkusSoftmax_nonneg {k : ℕ} (hk : 1 ≤ k) (β : ℝ) (θ : Fin k → ℝ)
    (j : Fin k) (v : Fin k → ℝ) :
    0 ≤ bentkusSoftmax β θ j v :=
  div_nonneg (Real.exp_pos _).le (lseSum_pos hk β θ v).le

private theorem sum_bentkusSoftmax {k : ℕ} (hk : 1 ≤ k) (β : ℝ) (θ v : Fin k → ℝ) :
    ∑ j : Fin k, bentkusSoftmax β θ j v = 1 := by
  unfold bentkusSoftmax
  rw [← sum_div, div_self (lseSum_pos hk β θ v).ne']

private theorem contDiff_bentkusLSE {k : ℕ} (hk : 1 ≤ k) (β : ℝ) (θ : Fin k → ℝ)
    {n : ℕ∞} :
    ContDiff ℝ n (bentkusLSE β θ) := by
  unfold bentkusLSE
  have hsum : ContDiff ℝ n (fun v : Fin k → ℝ => ∑ j : Fin k, Real.exp (β * (v j - θ j))) :=
    ContDiff.sum fun j _ =>
      Real.contDiff_exp.comp
        (contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin k => ℝ) j).sub contDiff_const))
  exact contDiff_const.mul (hsum.log fun v => (lseSum_pos hk β θ v).ne')

/-- `bentkusPsi lam θ` is `C^∞` for `k ≥ 1`. -/
theorem contDiff_bentkusPsi {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (θ : Fin k → ℝ)
    {n : ℕ∞} :
    ContDiff ℝ n (bentkusPsi lam θ) :=
  contDiff_bentkusStep.comp ((contDiff_bentkusLSE hk _ θ).div_const lam)

/-- `bentkusPsi` takes values in `[-1, 1]`. -/
theorem bentkusPsi_mem_Icc {k : ℕ} (lam : ℝ) (θ v : Fin k → ℝ) :
    bentkusPsi lam θ v ∈ Set.Icc (-1 : ℝ) 1 :=
  bentkusStep_mem_Icc _

/-- `bentkusPsi` equals `-1` on `InnerSet θ`. -/
theorem bentkusPsi_eq_neg_one_of_mem_inner {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam)
    {θ v : Fin k → ℝ} (hv : v ∈ InnerSet θ) :
    bentkusPsi lam θ v = -1 := by
  let β : ℝ := 2 * Real.log ((k : ℝ) + 1) / lam
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog_pos : 0 < Real.log ((k : ℝ) + 1) := Real.log_pos (by linarith)
  have hβ_pos : 0 < β := div_pos (mul_pos (by norm_num) hlog_pos) hlam
  have hsum_le : ∑ j : Fin k, Real.exp (β * (v j - θ j)) ≤ (k : ℝ) := by
    calc ∑ j : Fin k, Real.exp (β * (v j - θ j))
        ≤ ∑ _j : Fin k, (1 : ℝ) := by
          refine sum_le_sum fun j _ => ?_
          rw [Real.exp_le_one_iff]
          exact mul_nonpos_of_nonneg_of_nonpos hβ_pos.le (sub_nonpos.mpr (mem_innerSet_iff.1 hv j))
      _ = (k : ℝ) := by simp
  have hlog_le : Real.log (∑ j : Fin k, Real.exp (β * (v j - θ j))) ≤ Real.log ((k : ℝ) + 1) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    exact (Real.log_le_log (lseSum_pos hk β θ v) hsum_le).trans
      (Real.log_le_log hk_pos (by linarith))
  have hlse_le : bentkusLSE β θ v / lam ≤ 1 / 2 := by
    unfold bentkusLSE
    rw [div_le_iff₀ hlam]
    have hmul : β⁻¹ * Real.log (∑ j : Fin k, Real.exp (β * (v j - θ j))) ≤
        β⁻¹ * Real.log ((k : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hβ_pos.le)
    refine hmul.trans_eq ?_
    dsimp only [β]
    field_simp
  exact bentkusStep_eq_neg_one hlse_le

/-- `bentkusPsi` equals `1` on `OuterSet lam θ`. -/
theorem bentkusPsi_eq_one_of_mem_outer {k : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {θ v : Fin k → ℝ} (hv : v ∈ OuterSet lam θ) :
    bentkusPsi lam θ v = 1 := by
  rcases mem_outerSet_iff.1 hv with ⟨j₀, hj₀⟩
  have hk : 1 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le j₀.val) j₀.isLt)
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  let β : ℝ := 2 * Real.log ((k : ℝ) + 1) / lam
  have hlog_pos : 0 < Real.log ((k : ℝ) + 1) := Real.log_pos (by linarith)
  have hβ_pos : 0 < β := div_pos (mul_pos (by norm_num) hlog_pos) hlam
  have hterm_le : Real.exp (β * lam) ≤ ∑ j : Fin k, Real.exp (β * (v j - θ j)) := by
    calc Real.exp (β * lam)
        ≤ Real.exp (β * (v j₀ - θ j₀)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hβ_pos.le)
      _ ≤ ∑ j : Fin k, Real.exp (β * (v j - θ j)) :=
          single_le_sum (f := fun j => Real.exp (β * (v j - θ j)))
            (fun j _ => (Real.exp_pos _).le) (mem_univ j₀)
  have hlse_ge : 1 ≤ bentkusLSE β θ v / lam := by
    unfold bentkusLSE
    rw [le_div_iff₀ hlam, one_mul]
    have hlog := Real.log_le_log (Real.exp_pos _) hterm_le
    rw [Real.log_exp] at hlog
    calc lam = β⁻¹ * (β * lam) := by field_simp
      _ ≤ β⁻¹ * Real.log (∑ j : Fin k, Real.exp (β * (v j - θ j))) :=
          mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hβ_pos.le)
  exact bentkusStep_eq_one hlse_ge

/-! #### Exact partial derivatives of `bentkusLSE`, `bentkusSoftmax`, and `bentkusPsi` -/

private theorem hasDerivAt_lseSum_update {k : ℕ} (β : ℝ) (θ v : Fin k → ℝ) (a : Fin k) :
    HasDerivAt (fun t : ℝ => ∑ j : Fin k, Real.exp (β * (Function.update v a (v a + t) j - θ j)))
      (β * Real.exp (β * (v a - θ a))) 0 := by
  have hterm : ∀ j : Fin k,
      HasDerivAt (fun t : ℝ => Real.exp (β * (Function.update v a (v a + t) j - θ j)))
        (if j = a then β * Real.exp (β * (v a - θ a)) else 0) 0 := by
    intro j
    by_cases hja : j = a
    · subst hja
      have hfun : (fun t : ℝ => Real.exp (β * (Function.update v j (v j + t) j - θ j))) =
          fun t : ℝ => Real.exp (β * (v j + t - θ j)) := by
        funext t; simp
      rw [hfun, ite_eq_left rfl]
      have hlin : HasDerivAt (fun t : ℝ => β * (v j + t - θ j)) β 0 := by
        have h1 : HasDerivAt (fun t : ℝ => v j + t - θ j) 1 0 :=
          ((hasDerivAt_id (0 : ℝ)).const_add (v j)).sub_const (θ j)
        simpa using h1.const_mul β
      simpa [mul_comm] using hlin.exp
    · have hfun : (fun t : ℝ => Real.exp (β * (Function.update v a (v a + t) j - θ j))) =
          fun _ : ℝ => Real.exp (β * (v j - θ j)) := by
        funext t; simp [Function.update_of_ne hja]
      rw [hfun, ite_eq_right hja]
      exact hasDerivAt_const 0 _
  have hsum := HasDerivAt.fun_sum (u := univ) (fun j _ => hterm j)
  simpa using hsum

private theorem hasDerivAt_bentkusLSE_update {k : ℕ} (hk : 1 ≤ k) {β : ℝ} (hβ : β ≠ 0)
    (θ v : Fin k → ℝ) (a : Fin k) :
    HasDerivAt (fun t : ℝ => bentkusLSE β θ (Function.update v a (v a + t)))
      (bentkusSoftmax β θ a v) 0 := by
  unfold bentkusLSE bentkusSoftmax
  have hpos : ∑ j : Fin k, Real.exp (β * (Function.update v a (v a + 0) j - θ j)) ≠ 0 := by
    simpa using (lseSum_pos hk β θ v).ne'
  have hlog := (hasDerivAt_lseSum_update β θ v a).log hpos
  have hmul := hlog.const_mul β⁻¹
  convert hmul using 1
  simp only [add_zero, Function.update_eq_self]
  field_simp

private theorem hasDerivAt_bentkusSoftmax_update {k : ℕ} (hk : 1 ≤ k) (β : ℝ)
    (θ v : Fin k → ℝ) (a b : Fin k) :
    HasDerivAt (fun t : ℝ => bentkusSoftmax β θ b (Function.update v a (v a + t)))
      ((if a = b then β * bentkusSoftmax β θ b v else 0) -
        β * bentkusSoftmax β θ a v * bentkusSoftmax β θ b v) 0 := by
  unfold bentkusSoftmax
  have hnum : HasDerivAt (fun t : ℝ => Real.exp (β * (Function.update v a (v a + t) b - θ b)))
      (if a = b then β * Real.exp (β * (v b - θ b)) else 0) 0 := by
    by_cases hab : a = b
    · subst hab
      have hfun : (fun t : ℝ => Real.exp (β * (Function.update v a (v a + t) a - θ a))) =
          fun t : ℝ => Real.exp (β * (v a + t - θ a)) := by
        funext t; simp
      rw [hfun, ite_eq_left rfl]
      have hlin : HasDerivAt (fun t : ℝ => β * (v a + t - θ a)) β 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_add (v a)).sub_const (θ a)).const_mul β
      simpa [mul_comm] using hlin.exp
    · have hfun : (fun t : ℝ => Real.exp (β * (Function.update v a (v a + t) b - θ b))) =
          fun _ : ℝ => Real.exp (β * (v b - θ b)) := by
        funext t; simp [Function.update_of_ne (Ne.symm hab)]
      rw [hfun, ite_eq_right hab]
      exact hasDerivAt_const 0 _
  have hden := hasDerivAt_lseSum_update β θ v a
  have hpos : ∑ j : Fin k, Real.exp (β * (Function.update v a (v a + 0) j - θ j)) ≠ 0 := by
    simpa using (lseSum_pos hk β θ v).ne'
  have hdiv := hnum.div hden hpos
  convert hdiv using 1
  simp only [add_zero, Function.update_eq_self]
  have hS : ∑ j : Fin k, Real.exp (β * (v j - θ j)) ≠ 0 := (lseSum_pos hk β θ v).ne'
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    field_simp
  · simp only [hab, ↓reduceIte]
    field_simp
    ring

/-! #### Inductive `BentkusAtom` algebra for all derivative orders `s ≥ 1` -/

/-- A single atomic term in the expansion of `∂_{j₁} ⋯ ∂_{j_r} bentkusPsi`. -/
private structure BentkusAtom (r : ℕ) where
  coeff : ℝ
  hOrder : ℕ
  betaPow : ℕ
  rep : Fin r → Fin r
  idem : ∀ a, rep (rep a) = rep a
  hm_pos : 1 ≤ hOrder
  hsum : hOrder + betaPow = r

/-- Evaluate a `BentkusAtom` at index tuple `idx` and point `v`. -/
private noncomputable def BentkusAtom.eval {r k : ℕ} (A : BentkusAtom r) (lam β : ℝ)
    (θ : Fin k → ℝ) (idx : Fin r → Fin k) (v : Fin k → ℝ) : ℝ := by
  classical
  exact if ∀ a : Fin r, idx a = idx (A.rep a) then
    A.coeff * (iteratedDeriv A.hOrder bentkusStep (bentkusLSE β θ v / lam) / lam ^ A.hOrder) *
      β ^ A.betaPow *
      ∏ u ∈ Finset.univ.image A.rep, bentkusSoftmax β θ (idx u) v
  else 0

/-- Lift an idempotent representative map `rep : Fin r → Fin r` to `Fin (r + 1)` by assigning `0`
to `0` (new singleton block). -/
private def liftRepNew {r : ℕ} (rep : Fin r → Fin r) : Fin (r + 1) → Fin (r + 1) :=
  Fin.cons 0 fun a => (rep a).succ

private theorem liftRepNew_idem {r : ℕ} {rep : Fin r → Fin r} (hidem : ∀ a, rep (rep a) = rep a)
    (a : Fin (r + 1)) :
    liftRepNew rep (liftRepNew rep a) = liftRepNew rep a := by
  refine Fin.cases ?_ (fun i => ?_) a
  · simp [liftRepNew]
  · simp [liftRepNew, hidem i]

/-- Lift an idempotent representative map `rep : Fin r → Fin r` to `Fin (r + 1)` by merging `0`
into the block of `u ∈ image rep univ`. -/
private def liftRepMerge {r : ℕ} (rep : Fin r → Fin r) (u : Fin r) : Fin (r + 1) → Fin (r + 1) :=
  Fin.cons u.succ fun a => (rep a).succ

private theorem liftRepMerge_idem {r : ℕ} {rep : Fin r → Fin r} (hidem : ∀ a, rep (rep a) = rep a)
    {u : Fin r} (hu : rep u = u) (a : Fin (r + 1)) :
    liftRepMerge rep u (liftRepMerge rep u a) = liftRepMerge rep u a := by
  refine Fin.cases ?_ (fun i => ?_) a
  · simp [liftRepMerge, hu]
  · simp [liftRepMerge, hidem i]

private theorem image_liftRepNew {r : ℕ} (rep : Fin r → Fin r) :
    Finset.univ.image (liftRepNew rep) =
      insert (0 : Fin (r + 1)) ((Finset.univ.image rep).image Fin.succ) := by
  ext x
  simp only [mem_image, mem_univ, true_and, mem_insert]
  constructor
  · rintro ⟨a, rfl⟩
    refine Fin.cases (Or.inl rfl) (fun i => Or.inr ⟨rep i, ⟨i, rfl⟩, rfl⟩) a
  · rintro (rfl | ⟨y, ⟨i, rfl⟩, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨i.succ, rfl⟩

private theorem image_liftRepMerge {r : ℕ} {rep : Fin r → Fin r} {u : Fin r}
    (hu : u ∈ Finset.univ.image rep) :
    Finset.univ.image (liftRepMerge rep u) = (Finset.univ.image rep).image Fin.succ := by
  ext x
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl⟩
    refine Fin.cases ?_ (fun i => ⟨rep i, ⟨i, rfl⟩, rfl⟩) a
    exact ⟨u, by simpa using hu, rfl⟩
  · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
    exact ⟨i.succ, rfl⟩

/-- Differentiating one `BentkusAtom r` produces a list of `BentkusAtom (r + 1)`s. -/
private noncomputable def BentkusAtom.diff {r : ℕ} (A : BentkusAtom r) :
    List (BentkusAtom (r + 1)) :=
  let aStep : BentkusAtom (r + 1) :=
    { coeff := A.coeff
      hOrder := A.hOrder + 1
      betaPow := A.betaPow
      rep := liftRepNew A.rep
      idem := liftRepNew_idem A.idem
      hm_pos := by omega
      hsum := by have := A.hsum; omega }
  let repsList : List (Fin r) := (Finset.univ.image A.rep).toList
  let aProd : List (BentkusAtom (r + 1)) := repsList.attach.flatMap fun ⟨u, hu⟩ =>
    have huImg : u ∈ Finset.univ.image A.rep := (Finset.mem_toList).1 hu
    have hru : A.rep u = u := by
      rcases mem_image.1 huImg with ⟨a, _, rfl⟩
      exact A.idem a
    [ { coeff := A.coeff
        hOrder := A.hOrder
        betaPow := A.betaPow + 1
        rep := liftRepMerge A.rep u
        idem := liftRepMerge_idem A.idem hru
        hm_pos := A.hm_pos
        hsum := by have := A.hsum; omega },
      { coeff := -A.coeff
        hOrder := A.hOrder
        betaPow := A.betaPow + 1
        rep := liftRepNew A.rep
        idem := liftRepNew_idem A.idem
        hm_pos := A.hm_pos
        hsum := by have := A.hsum; omega } ]
  aStep :: aProd

/-- List of atoms expanding `iteratedPartial idx (bentkusPsi lam θ)` for order `s ≥ 1`. -/
private noncomputable def bentkusAtoms : (s : ℕ) → List (BentkusAtom (s + 1))
  | 0 =>
    [ { coeff := 1
        hOrder := 1
        betaPow := 0
        rep := fun _ => 0
        idem := fun _ => rfl
        hm_pos := le_rfl
        hsum := rfl } ]
  | s + 1 => (bentkusAtoms s).flatMap BentkusAtom.diff

/-- Product rule for a finite product of differentiable real functions. -/
private theorem hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {f' : ι → ℝ} {x : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t => ∏ i ∈ s, f i t)
      (∑ i ∈ s, (∏ j ∈ s.erase i, f j x) * f' i) x := by
  induction s using Finset.induction with
  | empty => simpa using hasDerivAt_const x (1 : ℝ)
  | @insert a s ha ih =>
    have ha' := hf a (mem_insert_self a s)
    have hs' := ih fun i hi => hf i (mem_insert_of_mem hi)
    have hfun : (fun t => ∏ i ∈ insert a s, f i t) = fun t => f a t * ∏ i ∈ s, f i t := by
      funext t; exact prod_insert ha
    rw [hfun]
    have hmul := ha'.mul hs'
    convert hmul using 1
    rw [sum_insert ha, erase_insert ha, mul_comm (f' a)]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hne : a ≠ i := fun h => ha (h ▸ hi)
    have ha_not : a ∉ s.erase i := fun h => ha (mem_of_mem_erase h)
    rw [erase_insert_of_ne hne, prod_insert ha_not]
    ring

/-- Sum of a `flatMap` of lists of reals equals the sum of the inner list sums. -/
private theorem list_sum_flatMap {α : Type*} (l : List α) (f : α → List ℝ) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- Every `m`-th derivative of `bentkusStep` is `C^n` for every finite `n`. -/
private theorem contDiff_iteratedDeriv_bentkusStep (m n : ℕ) :
    ContDiff ℝ (n : ℕ∞) (iteratedDeriv m bentkusStep) := by
  induction m generalizing n with
  | zero => simpa using (contDiff_bentkusStep (n := (n : ℕ∞)))
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have h1 : ContDiff ℝ ((n : WithTop ℕ∞) + 1) (iteratedDeriv m bentkusStep) := by
      have hcast : ((n : WithTop ℕ∞) + 1) = (((n + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) := by
        norm_cast
      rw [hcast]
      exact ih (n + 1)
    exact (contDiff_succ_iff_deriv.mp h1).2.2

/-- Every `m`-th derivative of `bentkusStep` is differentiable everywhere. -/
private theorem differentiableAt_iteratedDeriv_bentkusStep (m : ℕ) (x : ℝ) :
    DifferentiableAt ℝ (iteratedDeriv m bentkusStep) x :=
  (contDiff_iteratedDeriv_bentkusStep m 1).differentiable (by simp) x

/-- Derivative of a `BentkusAtom.eval` equals the sum of its `diff` atoms. -/
private theorem hasDerivAt_atom_eval {r k : ℕ} (hk : 1 ≤ k) (lam : ℝ) {β : ℝ}
    (hβ : β ≠ 0) (θ v : Fin k → ℝ) (A : BentkusAtom r) (idx : Fin (r + 1) → Fin k) :
    HasDerivAt
      (fun t : ℝ => A.eval lam β θ (fun i => idx i.succ)
        (Function.update v (idx 0) (v (idx 0) + t)))
      ((A.diff.map fun B => B.eval lam β θ idx v).sum) 0 := by
  classical
  let idx' : Fin r → Fin k := fun i => idx i.succ
  let j : Fin k := idx 0
  by_cases hcond : ∀ a : Fin r, idx' a = idx' (A.rep a)
  · -- Precondition holds; compute the product derivative.
    have hfun : (fun t : ℝ => A.eval lam β θ idx' (Function.update v j (v j + t))) =
        fun t : ℝ =>
          (A.coeff * β ^ A.betaPow / lam ^ A.hOrder) *
          (iteratedDeriv A.hOrder bentkusStep
              (bentkusLSE β θ (Function.update v j (v j + t)) / lam) *
            ∏ u ∈ Finset.univ.image A.rep,
              bentkusSoftmax β θ (idx' u) (Function.update v j (v j + t))) := by
      funext t
      simp only [BentkusAtom.eval, ite_eq_left hcond]
      ring
    rw [hfun]
    -- Derivative of the `bentkusStep` factor
    have hstep_inner : HasDerivAt
        (fun t : ℝ => bentkusLSE β θ (Function.update v j (v j + t)) / lam)
        (bentkusSoftmax β θ j v / lam) 0 :=
      (hasDerivAt_bentkusLSE_update hk hβ θ v j).div_const lam
    have hstep_outer : HasDerivAt (iteratedDeriv A.hOrder bentkusStep)
        (iteratedDeriv (A.hOrder + 1) bentkusStep (bentkusLSE β θ v / lam))
        (bentkusLSE β θ (Function.update v j (v j + 0)) / lam) := by
      simp only [add_zero, Function.update_eq_self]
      rw [iteratedDeriv_succ]
      exact (differentiableAt_iteratedDeriv_bentkusStep A.hOrder _).hasDerivAt
    have hstep : HasDerivAt
        (fun t : ℝ =>
          iteratedDeriv A.hOrder bentkusStep (bentkusLSE β θ (Function.update v j (v j + t)) / lam))
        (iteratedDeriv (A.hOrder + 1) bentkusStep (bentkusLSE β θ v / lam) *
          (bentkusSoftmax β θ j v / lam)) 0 := by
      simpa [Function.comp_def] using hstep_outer.comp 0 hstep_inner
    -- Derivative of the product of softmaxes
    have hprod := hasDerivAt_finset_prod (Finset.univ.image A.rep)
      (fun u _ => hasDerivAt_bentkusSoftmax_update hk β θ v j (idx' u))
    have hmul := (hstep.mul hprod).const_mul (A.coeff * β ^ A.betaPow / lam ^ A.hOrder)
    convert hmul using 1
    -- Match the LHS list sum against the product rule RHS
    simp only [add_zero, Function.update_eq_self]
    unfold BentkusAtom.diff
    simp only [List.map_cons, List.sum_cons]
    have hcond_new : ∀ a : Fin (r + 1), idx a = idx (liftRepNew A.rep a) := fun a =>
      Fin.cases rfl (fun i => hcond i) a
    have hzero_notMem : (0 : Fin (r + 1)) ∉ (Finset.univ.image A.rep).image Fin.succ := by
      simp
    have hprod_new : ∏ u ∈ Finset.univ.image (liftRepNew A.rep), bentkusSoftmax β θ (idx u) v =
        bentkusSoftmax β θ j v *
          ∏ u ∈ Finset.univ.image A.rep, bentkusSoftmax β θ (idx' u) v := by
      rw [image_liftRepNew, prod_insert hzero_notMem,
        prod_image (fun _ _ _ _ h => Fin.succ_inj.mp h)]
    have hstep_val :
        BentkusAtom.eval
          { coeff := A.coeff, hOrder := A.hOrder + 1, betaPow := A.betaPow,
            rep := liftRepNew A.rep, idem := liftRepNew_idem A.idem,
            hm_pos := by omega, hsum := by have := A.hsum; omega } lam β θ idx v =
        (A.coeff * β ^ A.betaPow / lam ^ A.hOrder) *
          (iteratedDeriv (A.hOrder + 1) bentkusStep (bentkusLSE β θ v / lam) *
            (bentkusSoftmax β θ j v / lam) *
            ∏ u ∈ Finset.univ.image A.rep, bentkusSoftmax β θ (idx' u) v) := by
      simp only [BentkusAtom.eval, ite_eq_left hcond_new, hprod_new, pow_succ]
      ring
    -- Evaluate the flatMap sum over `repsList`
    have hflat_val :
        (List.map (fun B : BentkusAtom (r + 1) => B.eval lam β θ idx v)
          ((Finset.univ.image A.rep).toList.attach.flatMap fun ⟨u, hu⟩ =>
            ([ { coeff := A.coeff, hOrder := A.hOrder, betaPow := A.betaPow + 1,
                 rep := liftRepMerge A.rep u,
                 idem := liftRepMerge_idem A.idem (by
                   rcases mem_image.1 ((Finset.mem_toList).1 hu) with ⟨a, _, rfl⟩
                   exact A.idem a),
                 hm_pos := A.hm_pos, hsum := by have := A.hsum; omega },
               { coeff := -A.coeff, hOrder := A.hOrder, betaPow := A.betaPow + 1,
                 rep := liftRepNew A.rep, idem := liftRepNew_idem A.idem,
                 hm_pos := A.hm_pos, hsum := by have := A.hsum; omega } ] :
               List (BentkusAtom (r + 1))))).sum =
        (A.coeff * β ^ A.betaPow / lam ^ A.hOrder) *
          (iteratedDeriv A.hOrder bentkusStep (bentkusLSE β θ v / lam) *
            ∑ u ∈ Finset.univ.image A.rep,
              (∏ u' ∈ (Finset.univ.image A.rep).erase u, bentkusSoftmax β θ (idx' u') v) *
              ((if j = idx' u then β * bentkusSoftmax β θ (idx' u) v else 0) -
                β * bentkusSoftmax β θ j v * bentkusSoftmax β θ (idx' u) v)) := by
      rw [List.map_flatMap, list_sum_flatMap]
      have hterm_eq : ∀ p : {u // u ∈ (Finset.univ.image A.rep).toList},
          (List.map (fun B : BentkusAtom (r + 1) => B.eval lam β θ idx v)
            ([ { coeff := A.coeff, hOrder := A.hOrder, betaPow := A.betaPow + 1,
                 rep := liftRepMerge A.rep p.val,
                 idem := liftRepMerge_idem A.idem (by
                   rcases mem_image.1 ((Finset.mem_toList).1 p.property) with ⟨a, _, ha⟩
                   rw [← ha]
                   exact A.idem a),
                 hm_pos := A.hm_pos, hsum := by have := A.hsum; omega },
               { coeff := -A.coeff, hOrder := A.hOrder, betaPow := A.betaPow + 1,
                 rep := liftRepNew A.rep, idem := liftRepNew_idem A.idem,
                 hm_pos := A.hm_pos, hsum := by have := A.hsum; omega } ] :
               List (BentkusAtom (r + 1)))).sum =
          (A.coeff * β ^ A.betaPow / lam ^ A.hOrder) *
            (iteratedDeriv A.hOrder bentkusStep (bentkusLSE β θ v / lam) *
              ((∏ u' ∈ (Finset.univ.image A.rep).erase p.val, bentkusSoftmax β θ (idx' u') v) *
                ((if j = idx' p.val then β * bentkusSoftmax β θ (idx' p.val) v else 0) -
                  β * bentkusSoftmax β θ j v * bentkusSoftmax β θ (idx' p.val) v))) := by
        rintro ⟨u, hu⟩
        have huImg : u ∈ Finset.univ.image A.rep := (Finset.mem_toList).1 hu
        have hprod_erase :
            (∏ u' ∈ (Finset.univ.image A.rep).erase u, bentkusSoftmax β θ (idx' u') v) *
              bentkusSoftmax β θ (idx' u) v =
            ∏ u' ∈ Finset.univ.image A.rep, bentkusSoftmax β θ (idx' u') v := by
          rw [mul_comm]
          exact Finset.mul_prod_erase (Finset.univ.image A.rep)
            (fun u' => bentkusSoftmax β θ (idx' u') v) huImg
        have hcond_merge : (∀ a : Fin (r + 1), idx a = idx (liftRepMerge A.rep u a)) ↔
            j = idx' u := by
          constructor
          · intro h; exact h 0
          · intro hj a; exact Fin.cases hj (fun i => hcond i) a
        have hprod_merge :
            ∏ w ∈ Finset.univ.image (liftRepMerge A.rep u), bentkusSoftmax β θ (idx w) v =
            ∏ u' ∈ Finset.univ.image A.rep, bentkusSoftmax β θ (idx' u') v := by
          rw [image_liftRepMerge huImg, prod_image (fun _ _ _ _ h => Fin.succ_inj.mp h)]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          BentkusAtom.eval, ite_eq_left hcond_new, hprod_new, hprod_merge]
        by_cases hju : j = idx' u
        · rw [ite_eq_left (hcond_merge.2 hju), ite_eq_left hju, pow_succ]
          have h1 : (∏ u' ∈ (Finset.univ.image A.rep).erase u, bentkusSoftmax β θ (idx' u') v) *
              (β * bentkusSoftmax β θ (idx' u) v -
                β * bentkusSoftmax β θ j v * bentkusSoftmax β θ (idx' u) v) =
              β * (∏ u' ∈ Finset.univ.image A.rep, bentkusSoftmax β θ (idx' u') v) -
              β * bentkusSoftmax β θ j v *
                (∏ u' ∈ Finset.univ.image A.rep, bentkusSoftmax β θ (idx' u') v) := by
            rw [← hprod_erase]; ring
          rw [h1]; ring
        · rw [ite_eq_right (mt hcond_merge.1 hju), ite_eq_right hju, zero_add, zero_sub, pow_succ]
          have h1 : (∏ u' ∈ (Finset.univ.image A.rep).erase u, bentkusSoftmax β θ (idx' u') v) *
              -(β * bentkusSoftmax β θ j v * bentkusSoftmax β θ (idx' u) v) =
              -(β * bentkusSoftmax β θ j v *
                ∏ u' ∈ Finset.univ.image A.rep, bentkusSoftmax β θ (idx' u') v) := by
            rw [← hprod_erase]; ring
          rw [h1]; ring
      rw [List.map_congr_left fun p _ => hterm_eq p]
      have hmap_attach :
          ((Finset.univ.image A.rep).toList.attach.map fun p =>
            (A.coeff * β ^ A.betaPow / lam ^ A.hOrder) *
              (iteratedDeriv A.hOrder bentkusStep (bentkusLSE β θ v / lam) *
                ((∏ u' ∈ (Finset.univ.image A.rep).erase p.val, bentkusSoftmax β θ (idx' u') v) *
                  ((if j = idx' p.val then β * bentkusSoftmax β θ (idx' p.val) v else 0) -
                    β * bentkusSoftmax β θ j v * bentkusSoftmax β θ (idx' p.val) v)))).sum =
          ∑ u ∈ Finset.univ.image A.rep,
            (A.coeff * β ^ A.betaPow / lam ^ A.hOrder) *
              (iteratedDeriv A.hOrder bentkusStep (bentkusLSE β θ v / lam) *
                ((∏ u' ∈ (Finset.univ.image A.rep).erase u, bentkusSoftmax β θ (idx' u') v) *
                  ((if j = idx' u then β * bentkusSoftmax β θ (idx' u) v else 0) -
                    β * bentkusSoftmax β θ j v * bentkusSoftmax β θ (idx' u) v))) := by
        rw [List.map_attach_eq_pmap]
        simp only [List.pmap_eq_map]
        rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
        rfl
      rw [hmap_attach, ← mul_sum, ← mul_sum]
    rw [hstep_val, hflat_val]
    ring
  · -- Precondition fails: both the function and every lifted atom vanish identically!
    have hfun : (fun t : ℝ => A.eval lam β θ idx' (Function.update v j (v j + t))) =
        fun _ => 0 := by
      funext t
      simp [BentkusAtom.eval, hcond]
    have hzero_list : ∀ B ∈ A.diff, B.eval lam β θ idx v = 0 := by
      intro B hB
      unfold BentkusAtom.diff at hB
      rcases List.mem_cons.1 hB with rfl | hB'
      · have hnc : ¬∀ a : Fin (r + 1), idx a = idx (liftRepNew A.rep a) := fun h =>
          hcond fun i => h i.succ
        simp [BentkusAtom.eval, hnc]
      · obtain ⟨⟨u, hu⟩, _, hBu⟩ := List.mem_flatMap.1 hB'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hBu
        rcases hBu with rfl | rfl
        · have hnc : ¬∀ a : Fin (r + 1), idx a = idx (liftRepMerge A.rep u a) := fun h =>
            hcond fun i => h i.succ
          simp [BentkusAtom.eval, hnc]
        · have hnc : ¬∀ a : Fin (r + 1), idx a = idx (liftRepNew A.rep a) := fun h =>
            hcond fun i => h i.succ
          simp [BentkusAtom.eval, hnc]
    have hsum0 : (A.diff.map fun B => B.eval lam β θ idx v).sum = 0 :=
      List.sum_eq_zero fun x hx => by
        obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hx
        exact hzero_list B hB
    rw [hfun, hsum0]
    exact hasDerivAt_const 0 0

/-- Exact expansion of every `(s + 1)`-th partial derivative of `bentkusPsi` as a sum of atoms. -/
private theorem iteratedPartial_bentkusPsi_eq_sum_atoms {k : ℕ} (hk : 1 ≤ k) {lam : ℝ}
    (hlam : 0 < lam) (θ : Fin k → ℝ) (s : ℕ) (idx : Fin (s + 1) → Fin k) (v : Fin k → ℝ) :
    iteratedPartial idx (bentkusPsi lam θ) v =
      ((bentkusAtoms s).map fun A =>
        A.eval lam (2 * Real.log ((k : ℝ) + 1) / lam) θ idx v).sum := by
  let β : ℝ := 2 * Real.log ((k : ℝ) + 1) / lam
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog_pos : 0 < Real.log ((k : ℝ) + 1) := Real.log_pos (by linarith)
  have hβ_ne : β ≠ 0 := (div_pos (mul_pos (by norm_num) hlog_pos) hlam).ne'
  induction s generalizing v with
  | zero =>
    rw [iteratedPartial_one, partialDeriv_eq_deriv_update]
    unfold bentkusPsi bentkusAtoms
    have hinner : HasDerivAt
        (fun t : ℝ => bentkusLSE β θ (Function.update v (idx 0) (v (idx 0) + t)) / lam)
        (bentkusSoftmax β θ (idx 0) v / lam) 0 :=
      (hasDerivAt_bentkusLSE_update hk hβ_ne θ v (idx 0)).div_const lam
    have houter : HasDerivAt bentkusStep
        (iteratedDeriv 1 bentkusStep (bentkusLSE β θ v / lam))
        (bentkusLSE β θ (Function.update v (idx 0) (v (idx 0) + 0)) / lam) := by
      simp only [add_zero, Function.update_eq_self, iteratedDeriv_one]
      exact ((contDiff_bentkusStep (n := 1)).differentiable (by simp) _).hasDerivAt
    have hcomp : HasDerivAt
        (fun t : ℝ =>
          bentkusStep (bentkusLSE β θ (Function.update v (idx 0) (v (idx 0) + t)) / lam))
        (iteratedDeriv 1 bentkusStep (bentkusLSE β θ v / lam) *
          (bentkusSoftmax β θ (idx 0) v / lam)) 0 := by
      simpa [Function.comp_def] using houter.comp 0 hinner
    change deriv (fun t : ℝ =>
        bentkusStep (bentkusLSE β θ (Function.update v (idx 0) (v (idx 0) + t)) / lam)) 0 = _
    rw [hcomp.deriv]
    have hcond : ∀ a : Fin 1, idx a = idx 0 := fun a => by rw [Fin.eq_zero a]
    simp [BentkusAtom.eval, hcond, β]
    ring
  | succ s ih =>
    rw [iteratedPartial_succ]
    have hprev : iteratedPartial (fun i : Fin (s + 1) => idx i.succ) (bentkusPsi lam θ) =
        fun w => ((bentkusAtoms s).map fun A => A.eval lam β θ (fun i => idx i.succ) w).sum :=
      funext fun w => ih (fun i => idx i.succ) w
    rw [hprev, partialDeriv_eq_deriv_update]
    have hsum_deriv : HasDerivAt
        (fun t : ℝ => ((bentkusAtoms s).map fun A =>
          A.eval lam β θ (fun i => idx i.succ) (Function.update v (idx 0) (v (idx 0) + t))).sum)
        (((bentkusAtoms s).map fun A => (A.diff.map fun B => B.eval lam β θ idx v).sum).sum) 0 := by
      clear ih hprev
      induction bentkusAtoms s with
      | nil => simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      | cons A As ihL =>
        simp only [List.map_cons, List.sum_cons]
        exact (hasDerivAt_atom_eval hk lam hβ_ne θ v A idx).add ihL
    rw [hsum_deriv.deriv]
    simp only [bentkusAtoms, List.map_flatMap, list_sum_flatMap]
    rfl

/-- The `ℓ₁` sum over all `idx : Fin r → Fin k` of `|A.eval lam β θ idx v|` equals
`|A.coeff| * |iteratedDeriv A.hOrder bentkusStep (bentkusLSE β θ v / lam)| / lam ^ A.hOrder`
times `β ^ A.betaPow`. -/
private theorem sum_abs_atom_eval_eq {r k : ℕ} (hk : 1 ≤ k) {lam β : ℝ} (hlam : 0 < lam)
    (hβ : 0 < β) (θ v : Fin k → ℝ) (A : BentkusAtom r) :
    ∑ idx : Fin r → Fin k, |A.eval lam β θ idx v| =
      |A.coeff| * (|iteratedDeriv A.hOrder bentkusStep (bentkusLSE β θ v / lam)| / lam ^ A.hOrder) *
        β ^ A.betaPow := by
  classical
  let R : Finset (Fin r) := Finset.univ.image A.rep
  let c : ℝ := |A.coeff| *
      (|iteratedDeriv A.hOrder bentkusStep (bentkusLSE β θ v / lam)| / lam ^ A.hOrder) *
      β ^ A.betaPow
  have hc_nonneg : 0 ≤ c := by
    dsimp only [c]; positivity
  have hterm : ∀ idx : Fin r → Fin k, |A.eval lam β θ idx v| =
      if ∀ a : Fin r, idx a = idx (A.rep a) then
        c * ∏ u ∈ R, bentkusSoftmax β θ (idx u) v
      else 0 := by
    intro idx
    unfold BentkusAtom.eval
    split_ifs
    · have hprod_nonneg : 0 ≤ ∏ u ∈ R, bentkusSoftmax β θ (idx u) v :=
        prod_nonneg fun u _ => bentkusSoftmax_nonneg hk β θ (idx u) v
      rw [abs_mul, abs_mul, abs_mul, abs_div, abs_pow, abs_pow,
        abs_of_pos hlam, abs_of_pos hβ, abs_of_nonneg hprod_nonneg]
    · simp
  simp_rw [hterm, ← sum_filter]
  -- Bijection between `{idx | ∀ a, idx a = idx (A.rep a)}` and `R → Fin k`.
  let S : Finset (Fin r → Fin k) := univ.filter fun idx => ∀ a : Fin r, idx a = idx (A.rep a)
  let e : (R → Fin k) ≃ S :=
    { toFun := fun g =>
        ⟨fun a => g ⟨A.rep a, mem_image_of_mem A.rep (mem_univ a)⟩,
          mem_filter.2 ⟨mem_univ _, fun a =>
            congrArg g (Subtype.ext (A.idem a).symm)⟩⟩
      invFun := fun idx u => idx.val u.val
      left_inv := fun g => by
        funext ⟨u, hu⟩
        rcases mem_image.1 hu with ⟨a, _, rfl⟩
        have hsub : (⟨A.rep (A.rep a), mem_image_of_mem A.rep (mem_univ (A.rep a))⟩ : R) =
            ⟨A.rep a, mem_image_of_mem A.rep (mem_univ a)⟩ := Subtype.ext (A.idem a)
        exact congrArg g hsub
      right_inv := fun ⟨idx, hidx⟩ => by
        apply Subtype.ext
        funext a
        exact ((mem_filter.1 hidx).2 a).symm }
  have hsumS : ∑ idx ∈ S, c * ∏ u ∈ R, bentkusSoftmax β θ (idx u) v =
      ∑ g : R → Fin k, c * ∏ u : R, bentkusSoftmax β θ (g u) v := by
    rw [← Finset.sum_coe_sort S]
    rw [← Equiv.sum_comp e]
    refine sum_congr rfl fun g _ => ?_
    congr 1
    rw [← Finset.prod_coe_sort R]
    refine prod_congr rfl fun ⟨u, hu⟩ _ => ?_
    rcases mem_image.1 hu with ⟨a, _, rfl⟩
    dsimp only [e, Equiv.coe_fn_mk]
    have hsub : (⟨A.rep (A.rep a), mem_image_of_mem A.rep (mem_univ (A.rep a))⟩ : R) =
        ⟨A.rep a, mem_image_of_mem A.rep (mem_univ a)⟩ := Subtype.ext (A.idem a)
    rw [hsub]
  rw [hsumS, ← mul_sum]
  have hprod_sum : ∑ g : R → Fin k, ∏ u : R, bentkusSoftmax β θ (g u) v = 1 := by
    rw [← Fintype.prod_sum (fun (_ : R) (j : Fin k) => bentkusSoftmax β θ j v)]
    exact prod_eq_one fun _ _ => sum_bentkusSoftmax hk β θ v
  rw [hprod_sum, mul_one]

/-- **Bentkus `ℓ₁` derivative bound for every fixed order `s ≥ 1`**:
For every derivative order `s ≥ 1`, there is a universal constant `C_s > 0` (independent of
`k, λ, θ`) such that for all `k ≥ 1`, `0 < λ < 1`, and `θ : Fin k → ℝ`, the explicit smooth
function `bentkusPsi lam θ : (Fin k → ℝ) → [-1, 1]` satisfies
`‖(ψ^*)^{(s)}‖₁ ≤ C_s · (log (k + 1))^{s - 1} / λ^s`. -/
theorem exists_bentkus_deriv_bound (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), 1 ≤ k → ∀ (lam : ℝ), 0 < lam →
      ∀ (θ : Fin k → ℝ),
        BddAbove (Set.range (derivL1At s (bentkusPsi lam θ))) ∧
        derivL1Norm s (bentkusPsi lam θ) ≤
          C * (Real.log ((k : ℝ) + 1)) ^ (s - 1) / lam ^ s := by
  obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le' hs
  -- Uniform derivative bounds `M m` for `bentkusStep` of order `m ≥ 1`.
  have hM : ∀ m : ℕ, ∃ M : ℝ, 0 ≤ M ∧ (1 ≤ m → ∀ t, |iteratedDeriv m bentkusStep t| ≤ M) := by
    intro m
    by_cases hm : 1 ≤ m
    · obtain ⟨M, hM0, hMb⟩ := exists_bound_iteratedDeriv_bentkusStep m hm
      exact ⟨M, hM0, fun _ => hMb⟩
    · exact ⟨0, le_rfl, fun h => absurd h hm⟩
  choose M hM0 hMb using hM
  let C : ℝ := ((bentkusAtoms s').map fun A =>
    |A.coeff| * M A.hOrder * (2 : ℝ) ^ A.betaPow * (Real.log 2)⁻¹ ^ (A.hOrder - 1)).sum + 1
  have hC_pos : 0 < C := by
    have hsum_nn : 0 ≤ ((bentkusAtoms s').map fun A =>
        |A.coeff| * M A.hOrder * (2 : ℝ) ^ A.betaPow * (Real.log 2)⁻¹ ^ (A.hOrder - 1)).sum := by
      refine List.sum_nonneg fun x hx => ?_
      obtain ⟨A, _, rfl⟩ := List.mem_map.1 hx
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hM_nn := hM0 A.hOrder
      positivity
    linarith
  refine ⟨C, hC_pos, fun k hk lam hlam θ => ?_⟩
  let β : ℝ := 2 * Real.log ((k : ℝ) + 1) / lam
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge : Real.log 2 ≤ Real.log ((k : ℝ) + 1) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlog_pos : 0 < Real.log ((k : ℝ) + 1) := lt_of_lt_of_le hlog2_pos hlog_ge
  have hβ_pos : 0 < β := div_pos (mul_pos (by norm_num) hlog_pos) hlam
  have hpt : ∀ v : Fin k → ℝ, derivL1At (s' + 1) (bentkusPsi lam θ) v ≤
      C * (Real.log ((k : ℝ) + 1)) ^ s' / lam ^ (s' + 1) := by
    intro v
    rw [derivL1At_eq_sum]
    have htri : ∀ idx : Fin (s' + 1) → Fin k,
        |iteratedPartial idx (bentkusPsi lam θ) v| ≤
          ((bentkusAtoms s').map fun A => |A.eval lam β θ idx v|).sum := by
      intro idx
      rw [iteratedPartial_bentkusPsi_eq_sum_atoms hk hlam θ s' idx v]
      change |((bentkusAtoms s').map fun A => A.eval lam β θ idx v).sum| ≤ _
      induction bentkusAtoms s' with
      | nil => simp
      | cons A As ih =>
        simp only [List.map_cons, List.sum_cons]
        exact (abs_add_le _ _).trans (add_le_add le_rfl ih)
    have hswap : ∑ idx : Fin (s' + 1) → Fin k,
        ((bentkusAtoms s').map fun A => |A.eval lam β θ idx v|).sum =
        ((bentkusAtoms s').map fun A =>
          ∑ idx : Fin (s' + 1) → Fin k, |A.eval lam β θ idx v|).sum := by
      induction bentkusAtoms s' with
      | nil => simp
      | cons A As ih =>
        simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]
    have hle1 : ∑ idx : Fin (s' + 1) → Fin k, |iteratedPartial idx (bentkusPsi lam θ) v| ≤
        ((bentkusAtoms s').map fun A =>
          |A.coeff| * M A.hOrder * (2 : ℝ) ^ A.betaPow * (Real.log 2)⁻¹ ^ (A.hOrder - 1)).sum *
          ((Real.log ((k : ℝ) + 1)) ^ s' / lam ^ (s' + 1)) := by
      calc ∑ idx : Fin (s' + 1) → Fin k, |iteratedPartial idx (bentkusPsi lam θ) v|
          ≤ ∑ idx : Fin (s' + 1) → Fin k,
              ((bentkusAtoms s').map fun A => |A.eval lam β θ idx v|).sum :=
            sum_le_sum fun idx _ => htri idx
        _ = ((bentkusAtoms s').map fun A =>
              ∑ idx : Fin (s' + 1) → Fin k, |A.eval lam β θ idx v|).sum := hswap
        _ ≤ ((bentkusAtoms s').map fun A =>
              (|A.coeff| * M A.hOrder * (2 : ℝ) ^ A.betaPow * (Real.log 2)⁻¹ ^ (A.hOrder - 1)) *
              ((Real.log ((k : ℝ) + 1)) ^ s' / lam ^ (s' + 1))).sum := by
            refine List.sum_le_sum fun A _ => ?_
            rw [sum_abs_atom_eval_eq hk hlam hβ_pos θ v A]
            have hstepM : |iteratedDeriv A.hOrder bentkusStep (bentkusLSE β θ v / lam)| ≤
                M A.hOrder :=
              hMb A.hOrder A.hm_pos _
            have hstep1 : |A.coeff| *
                (|iteratedDeriv A.hOrder bentkusStep (bentkusLSE β θ v / lam)| / lam ^ A.hOrder) *
                β ^ A.betaPow ≤
                |A.coeff| * (M A.hOrder / lam ^ A.hOrder) * β ^ A.betaPow := by
              gcongr
            refine hstep1.trans ?_
            have hpow_sum : A.hOrder + A.betaPow = s' + 1 := A.hsum
            have hexp_log : A.betaPow + (A.hOrder - 1) = s' := by
              have := A.hm_pos; omega
            have h1_le : (1 : ℝ) ≤ ((Real.log 2)⁻¹ * Real.log ((k : ℝ) + 1)) ^ (A.hOrder - 1) := by
              refine one_le_pow₀ ?_
              rw [inv_mul_eq_div, one_le_div hlog2_pos]
              exact hlog_ge
            have hβ_eq : β ^ A.betaPow =
                (2 : ℝ) ^ A.betaPow * (Real.log ((k : ℝ) + 1)) ^ A.betaPow / lam ^ A.betaPow := by
              dsimp only [β]
              rw [div_pow, mul_pow]
            rw [hβ_eq]
            have hlam_pow : lam ^ A.hOrder * lam ^ A.betaPow = lam ^ (s' + 1) := by
              rw [← pow_add, hpow_sum]
            have hlog_pow : (Real.log ((k : ℝ) + 1)) ^ A.betaPow *
                (Real.log ((k : ℝ) + 1)) ^ (A.hOrder - 1) = (Real.log ((k : ℝ) + 1)) ^ s' := by
              rw [← pow_add, hexp_log]
            have hnn : 0 ≤ |A.coeff| * M A.hOrder * (2 : ℝ) ^ A.betaPow *
                (Real.log ((k : ℝ) + 1)) ^ A.betaPow / lam ^ (s' + 1) := by
              have hM_nn := hM0 A.hOrder
              positivity
            calc |A.coeff| * (M A.hOrder / lam ^ A.hOrder) *
                  ((2 : ℝ) ^ A.betaPow * (Real.log ((k : ℝ) + 1)) ^ A.betaPow / lam ^ A.betaPow)
                = (|A.coeff| * M A.hOrder * (2 : ℝ) ^ A.betaPow *
                    (Real.log ((k : ℝ) + 1)) ^ A.betaPow / lam ^ (s' + 1)) * 1 := by
                  rw [← hlam_pow]; ring
              _ ≤ (|A.coeff| * M A.hOrder * (2 : ℝ) ^ A.betaPow *
                    (Real.log ((k : ℝ) + 1)) ^ A.betaPow / lam ^ (s' + 1)) *
                    ((Real.log 2)⁻¹ * Real.log ((k : ℝ) + 1)) ^ (A.hOrder - 1) :=
                  mul_le_mul_of_nonneg_left h1_le hnn
              _ = (|A.coeff| * M A.hOrder * (2 : ℝ) ^ A.betaPow *
                    (Real.log 2)⁻¹ ^ (A.hOrder - 1)) *
                    ((Real.log ((k : ℝ) + 1)) ^ s' / lam ^ (s' + 1)) := by
                  rw [mul_pow, ← hlog_pow]; ring
        _ = ((bentkusAtoms s').map fun A =>
              |A.coeff| * M A.hOrder * (2 : ℝ) ^ A.betaPow *
                (Real.log 2)⁻¹ ^ (A.hOrder - 1)).sum *
            ((Real.log ((k : ℝ) + 1)) ^ s' / lam ^ (s' + 1)) := by
            rw [← List.sum_map_mul_right]
    refine hle1.trans ?_
    have hfac_nn : 0 ≤ (Real.log ((k : ℝ) + 1)) ^ s' / lam ^ (s' + 1) := by positivity
    have hleC : ((bentkusAtoms s').map fun A =>
        |A.coeff| * M A.hOrder * (2 : ℝ) ^ A.betaPow *
          (Real.log 2)⁻¹ ^ (A.hOrder - 1)).sum ≤ C := by
      dsimp only [C]; linarith
    calc _ ≤ C * ((Real.log ((k : ℝ) + 1)) ^ s' / lam ^ (s' + 1)) :=
          mul_le_mul_of_nonneg_right hleC hfac_nn
      _ = C * (Real.log ((k : ℝ) + 1)) ^ s' / lam ^ (s' + 1) := by ring
  exact ⟨⟨_, Set.forall_mem_range.2 hpt⟩, derivL1Norm_le hpt⟩

/-- **Smooth polytope mollifier with uniform `ℓ₁` derivative bounds for orders `1 ≤ s ≤ 4`**:
There is a single universal constant `C > 0` such that for all `k ≥ 1`, `0 < λ < 1`, and
`θ : Fin k → ℝ`, the smooth function `bentkusPsi lam θ : (Fin k → ℝ) → [-1, 1]` is `C^∞`,
equals `-1` on `InnerSet θ`, equals `1` on `OuterSet lam θ`, and satisfies
`‖(ψ^*)^{(s)}‖₁ ≤ C · (log (k + 1))^{s - 1} / λ^s` for all `s ∈ {1, 2, 3, 4}`. -/
theorem exists_bentkus_smooth_test :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), 1 ≤ k → ∀ (lam : ℝ), 0 < lam →
      ∀ (θ : Fin k → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) (bentkusPsi lam θ) ∧
        (∀ v, bentkusPsi lam θ v ∈ Set.Icc (-1 : ℝ) 1) ∧
        (∀ v ∈ InnerSet θ, bentkusPsi lam θ v = -1) ∧
        (∀ v ∈ OuterSet lam θ, bentkusPsi lam θ v = 1) ∧
        (∀ s : ℕ, 1 ≤ s → s ≤ 4 →
          BddAbove (Set.range (derivL1At s (bentkusPsi lam θ))) ∧
          derivL1Norm s (bentkusPsi lam θ) ≤
            C * (Real.log ((k : ℝ) + 1)) ^ (s - 1) / lam ^ s) := by
  obtain ⟨C1, hC1p, hC1⟩ := exists_bentkus_deriv_bound 1 (by norm_num)
  obtain ⟨C2, _, hC2⟩ := exists_bentkus_deriv_bound 2 (by norm_num)
  obtain ⟨C3, _, hC3⟩ := exists_bentkus_deriv_bound 3 (by norm_num)
  obtain ⟨C4, _, hC4⟩ := exists_bentkus_deriv_bound 4 (by norm_num)
  let C : ℝ := max (max C1 C2) (max C3 C4)
  have hC_pos : 0 < C := lt_of_lt_of_le hC1p (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨C, hC_pos, fun k hk lam hlam θ =>
    ⟨contDiff_bentkusPsi hk θ, bentkusPsi_mem_Icc lam θ,
     fun v hv => bentkusPsi_eq_neg_one_of_mem_inner hk hlam hv,
     fun v hv => bentkusPsi_eq_one_of_mem_outer hlam hv, fun s hs1 hs4 => ?_⟩⟩
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog_nn : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith)
  interval_cases s
  · obtain ⟨hb, hn⟩ := hC1 k hk lam hlam θ
    exact ⟨hb, hn.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) (by positivity))
      (by positivity))⟩
  · obtain ⟨hb, hn⟩ := hC2 k hk lam hlam θ
    exact ⟨hb, hn.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _)) (by positivity))
      (by positivity))⟩
  · obtain ⟨hb, hn⟩ := hC3 k hk lam hlam θ
    exact ⟨hb, hn.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) (by positivity))
      (by positivity))⟩
  · obtain ⟨hb, hn⟩ := hC4 k hk lam hlam θ
    exact ⟨hb, hn.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) (by positivity))
      (by positivity))⟩


end Cslib.Analysis
