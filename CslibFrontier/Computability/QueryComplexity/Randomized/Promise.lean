/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
public import CslibFrontier.Computability.QueryComplexity.Yao
public import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
public import CslibFrontier.Foundations.Data.BitString.Parity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Promise query complexity: randomized trees, Yao's minimax, and promise degree

Many query separations—most notably Deutsch–Jozsa [DeutschJozsa1992] and Recursive Fourier
Sampling [BernsteinVazirani1997]—are formulated on **promise problems**, where a decision tree
or polynomial is constrained only on inputs `x ∈ P` (or `x ∈ prob.yes ∪ prob.no` for
`Cslib.Complexity.PromiseProblem`).

We extend the canonical `DecisionTree.randomizedCost` framework without duplicating cost
models:

* **Deterministic and randomized promise complexity**:
  `Cslib.DecisionTree.ComputesOn`, `Cslib.DecisionTree.complexityOn`,
  `Cslib.RandomizedDecisionTree.ComputesOn`, `Cslib.RandomizedDecisionTree.SolvesPromise`,
  `Cslib.QueryComplexity.randomizedComplexityOn`, and
  `Cslib.QueryComplexity.promiseRandomizedComplexity` specialize
  `Cslib.RandomizedCost.simplexComplexity` to the promise relation
  `fun x z => x ∈ P → z = f x`.
* **Yao's minimax principle on a promise**:
  `Cslib.QueryComplexity.distributionalComplexityOn` and
  `Cslib.QueryComplexity.randomizedComplexityOn_eq_iSup_distributionalComplexityOn`, plus direct
  averaging lower bounds `Cslib.QueryComplexity.lt_randomizedComplexityOn_of_simplex` and
  `Cslib.QueryComplexity.lt_randomizedComplexityOn_of_distributional`.
* **Unconstrained off-promise degree and Minsky–Papert symmetrization**:
  `Cslib.QueryComplexity.approxDegreeOn` and `Cslib.QueryComplexity.degreeOn` minimize degree over
  multilinear polynomials constrained only on `x ∈ P` (with no off-promise boundedness constraint
  `-ε ≤ p x ≤ 1 + ε` on `x ∉ P`, unlike the bounded partial-function approximate degree of
  [BealsBuhrmanCleveMoscaDeWolf2001]), with the root-counting symmetrization lower bound
  `Cslib.QueryComplexity.le_approxDegreeOn_of_layer_alt` via
  `Cslib.BitString.exists_natDegree_le_eval_eq_layerAverage` [MinskyPapert1969,
  NisanSzegedy1994, BealsBuhrmanCleveMoscaDeWolf2001].

## References

* [N. Nisan, M. Szegedy, *On the Degree of Boolean Functions as Real Polynomials*][NisanSzegedy1994]
* [A. C.-C. Yao, *Probabilistic computations: toward a unified measure of complexity*][Yao1977]
* [R. Beals, H. Buhrman, R. Cleve, M. Mosca, R. de Wolf, *Quantum lower bounds by
  polynomials*][BealsBuhrmanCleveMoscaDeWolf2001]
-/

@[expose] public section

open scoped NNReal

namespace Cslib

open Convexity Finset Polynomial

namespace DecisionTree

variable {ι β : Type*}

/-- A deterministic decision tree `t` computes `f` on the promise domain `P` when `t.eval x = f x`
for every `x ∈ P`. -/
def ComputesOn (t : DecisionTree ι β) (P : Set (ι → Bool)) (f : (ι → Bool) → β) : Prop :=
  ∀ x ∈ P, t.eval x = f x

@[simp]
theorem computesOn_univ (t : DecisionTree ι β) (f : (ι → Bool) → β) :
    t.ComputesOn Set.univ f ↔ t.Computes f := by
  simp [ComputesOn, Computes]

theorem computesOn_mono {t : DecisionTree ι β} {P Q : Set (ι → Bool)} {f : (ι → Bool) → β}
    (hPQ : P ⊆ Q) (ht : t.ComputesOn Q f) : t.ComputesOn P f :=
  fun x hx => ht x (hPQ hx)

theorem computesOn_congr {t : DecisionTree ι β} {P : Set (ι → Bool)} {f g : (ι → Bool) → β}
    (hfg : ∀ x ∈ P, f x = g x) : t.ComputesOn P f ↔ t.ComputesOn P g :=
  ⟨fun ht x hx => (ht x hx).trans (hfg x hx), fun ht x hx => (ht x hx).trans (hfg x hx).symm⟩

theorem computesOn_promise_iff_solvedBy (t : DecisionTree ι Bool)
    (prob : Complexity.PromiseProblem (ι → Bool)) [DecidablePred (· ∈ prob.yes)] :
    t.ComputesOn prob.promise (fun x => decide (x ∈ prob.yes)) ↔ prob.SolvedBy t.eval := by
  refine ⟨fun ht => ⟨fun x hx => ?_, fun x hx => ?_⟩, fun ht x hx => ?_⟩
  · simpa [hx] using ht x (Or.inl hx)
  · have hnx : x ∉ prob.yes := Set.disjoint_right.1 prob.disjoint hx
    simpa [hnx] using ht x (Or.inr hx)
  · rcases hx with hx | hx
    · simp [ht.1 x hx, hx]
    · have hnx : x ∉ prob.yes := Set.disjoint_right.1 prob.disjoint hx
      simp [ht.2 x hx, hnx]

/-- Deterministic decision tree complexity of `f` restricted to the promise domain `P`. -/
@[nolint unusedArguments]
noncomputable def complexityOn [Finite ι] (P : Set (ι → Bool)) (f : (ι → Bool) → β) : ℕ :=
  sInf {d | ∃ t : DecisionTree ι β, t.ComputesOn P f ∧ t.depth ≤ d}

section FiniteDet

variable [Finite ι]

theorem complexityOn_le_depth {P : Set (ι → Bool)} {f : (ι → Bool) → β} {t : DecisionTree ι β}
    (ht : t.ComputesOn P f) : complexityOn P f ≤ t.depth :=
  Nat.sInf_le ⟨t, ht, le_rfl⟩

theorem exists_computesOn_depth_eq_complexityOn (P : Set (ι → Bool)) (f : (ι → Bool) → β) :
    ∃ t : DecisionTree ι β, t.ComputesOn P f ∧ t.depth = complexityOn P f := by
  obtain ⟨t₀, ht₀, _⟩ := exists_computes_depth_eq_complexity f
  have hne : {d | ∃ t : DecisionTree ι β, t.ComputesOn P f ∧ t.depth ≤ d}.Nonempty :=
    ⟨t₀.depth, t₀, fun x _ => congrFun (computes_iff.1 ht₀) x, le_rfl⟩
  obtain ⟨t, ht, hd⟩ := Nat.sInf_mem hne
  exact ⟨t, ht, le_antisymm hd (complexityOn_le_depth ht)⟩

theorem complexityOn_le_iff {P : Set (ι → Bool)} {f : (ι → Bool) → β} {d : ℕ} :
    complexityOn P f ≤ d ↔ ∃ t : DecisionTree ι β, t.ComputesOn P f ∧ t.depth ≤ d := by
  refine ⟨fun h => ?_, fun ⟨t, ht, hd⟩ => (complexityOn_le_depth ht).trans hd⟩
  obtain ⟨t, ht, hd⟩ := exists_computesOn_depth_eq_complexityOn P f
  exact ⟨t, ht, hd ▸ h⟩

theorem complexityOn_mono {P Q : Set (ι → Bool)} {f : (ι → Bool) → β} (hPQ : P ⊆ Q) :
    complexityOn P f ≤ complexityOn Q f := by
  obtain ⟨t, ht, hd⟩ := exists_computesOn_depth_eq_complexityOn Q f
  exact hd ▸ complexityOn_le_depth (DecisionTree.computesOn_mono hPQ ht)

theorem complexityOn_le_complexity (P : Set (ι → Bool)) (f : (ι → Bool) → β) :
    complexityOn P f ≤ complexity f := by
  obtain ⟨t, ht, hd⟩ := exists_computes_depth_eq_complexity f
  exact hd ▸ complexityOn_le_depth fun x _ => congrFun (computes_iff.1 ht) x

theorem complexityOn_univ (f : (ι → Bool) → β) :
    complexityOn Set.univ f = complexity f := by
  refine le_antisymm (complexityOn_le_complexity Set.univ f) ?_
  obtain ⟨t, ht, hd⟩ := exists_computesOn_depth_eq_complexityOn Set.univ f
  exact hd ▸ complexity_le_depth ((computesOn_univ t f).1 ht)

theorem complexityOn_congr {P : Set (ι → Bool)} {f g : (ι → Bool) → β}
    (hfg : ∀ x ∈ P, f x = g x) : complexityOn P f = complexityOn P g := by
  refine le_antisymm ?_ ?_
  · obtain ⟨t, ht, hd⟩ := exists_computesOn_depth_eq_complexityOn P g
    exact hd ▸ complexityOn_le_depth ((DecisionTree.computesOn_congr hfg).2 ht)
  · obtain ⟨t, ht, hd⟩ := exists_computesOn_depth_eq_complexityOn P f
    exact hd ▸ complexityOn_le_depth ((DecisionTree.computesOn_congr hfg).1 ht)

end FiniteDet

end DecisionTree

namespace RandomizedDecisionTree

variable {ι β : Type*}

/-- A randomized decision tree `μ` computes `f` on `P` with error at most `ε` when
`μ.errorProb f x ≤ ε` for every `x ∈ P`. -/
def ComputesOn (μ : RandomizedDecisionTree ι β) (ε : ℝ) (P : Set (ι → Bool))
    (f : (ι → Bool) → β) : Prop :=
  ∀ x ∈ P, μ.errorProb f x ≤ ε

@[simp]
theorem computesOn_univ (μ : RandomizedDecisionTree ι β) (ε : ℝ) (f : (ι → Bool) → β) :
    μ.ComputesOn ε Set.univ f ↔ μ.Computes ε f := by
  simp [ComputesOn, Computes]

theorem errorProb_promiseRel_pos (μ : RandomizedDecisionTree ι β) {P : Set (ι → Bool)}
    (f : (ι → Bool) → β) {x : ι → Bool} (hx : x ∈ P) :
    StdSimplex.errorProb (fun t : DecisionTree ι β => x ∈ P → t.eval x = f x) μ =
      μ.errorProb f x := by
  change StdSimplex.errorProb (fun t : DecisionTree ι β => x ∈ P → t.eval x = f x) μ =
    StdSimplex.errorProb (fun t : DecisionTree ι β => t.eval x = f x) μ
  congr 1
  ext t
  exact ⟨fun h => h hx, fun h _ => h⟩

theorem errorProb_promiseRel_neg (μ : RandomizedDecisionTree ι β) {P : Set (ι → Bool)}
    (f : (ι → Bool) → β) {x : ι → Bool} (hx : x ∉ P) :
    StdSimplex.errorProb (fun t : DecisionTree ι β => x ∈ P → t.eval x = f x) μ = 0 :=
  StdSimplex.errorProb_eq_zero_iff.mpr fun _ _ hxP => absurd hxP hx

theorem computesOn_iff_solves (μ : RandomizedDecisionTree ι β) (ε : ℝ≥0) (P : Set (ι → Bool))
    (f : (ι → Bool) → β) :
    μ.ComputesOn (ε : ℝ) P f ↔
      ∀ x, StdSimplex.errorProb (fun t : DecisionTree ι β => x ∈ P → t.eval x = f x) μ ≤ ε := by
  refine ⟨fun h x => ?_, fun h x hx => ?_⟩
  · by_cases hx : x ∈ P
    · rw [errorProb_promiseRel_pos μ f hx]
      exact h x hx
    · rw [errorProb_promiseRel_neg μ f hx]
      exact ε.coe_nonneg
  · have := h x
    rwa [errorProb_promiseRel_pos μ f hx] at this

theorem errorProb_congr_pointwise (μ : RandomizedDecisionTree ι β) {f g : (ι → Bool) → β}
    {x : ι → Bool} (hfg : f x = g x) : μ.errorProb f x = μ.errorProb g x := by
  simp [RandomizedDecisionTree.errorProb, hfg]

theorem computesOn_congr {μ : RandomizedDecisionTree ι β} {ε : ℝ} {P : Set (ι → Bool)}
    {f g : (ι → Bool) → β} (hfg : ∀ x ∈ P, f x = g x) :
    μ.ComputesOn ε P f ↔ μ.ComputesOn ε P g := by
  refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · rw [← errorProb_congr_pointwise μ (hfg x hx)]
    exact h x hx
  · rw [errorProb_congr_pointwise μ (hfg x hx)]
    exact h x hx

/-- A randomized decision tree solves a Boolean `PromiseProblem` with bounded error `ε`. -/
def SolvesPromise (μ : RandomizedDecisionTree ι Bool) (ε : ℝ)
    (prob : Complexity.PromiseProblem (ι → Bool)) : Prop :=
  (∀ x ∈ prob.yes, μ.errorProb (fun _ => true) x ≤ ε) ∧
    (∀ x ∈ prob.no, μ.errorProb (fun _ => false) x ≤ ε)

theorem solvesPromise_iff_computesOn (μ : RandomizedDecisionTree ι Bool) (ε : ℝ)
    (prob : Complexity.PromiseProblem (ι → Bool)) {f : (ι → Bool) → Bool}
    (hf : prob.SolvedBy f) :
    μ.SolvesPromise ε prob ↔ μ.ComputesOn ε prob.promise f := by
  constructor
  · rintro ⟨hy, hn⟩ x (hx | hx)
    · rw [errorProb_congr_pointwise μ (f := f) (g := fun _ => true) (hf.1 x hx)]
      exact hy x hx
    · rw [errorProb_congr_pointwise μ (f := f) (g := fun _ => false) (hf.2 x hx)]
      exact hn x hx
  · intro h
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [errorProb_congr_pointwise μ (f := fun _ => true) (g := f) (hf.1 x hx).symm]
      exact h x (Or.inl hx)
    · rw [errorProb_congr_pointwise μ (f := fun _ => false) (g := f) (hf.2 x hx).symm]
      exact h x (Or.inr hx)

end RandomizedDecisionTree

namespace QueryComplexity

open RandomizedDecisionTree

variable {ι β : Type*} {ε δ : ℝ≥0} {P Q : Set (ι → Bool)} {f g : (ι → Bool) → β}
  {ν : StdSimplex ℝ (ι → Bool)} {d : ℕ}

/-- The randomized decision tree complexity `R_ε(f|_P)` on a promise domain `P`: the least
depth of a randomized decision tree that errs with probability at most `ε` on every `x ∈ P`. -/
@[nolint unusedArguments]
noncomputable def randomizedComplexityOn [Finite ι] (ε : ℝ≥0) (P : Set (ι → Bool))
    (f : (ι → Bool) → β) : ℕ :=
  (DecisionTree.randomizedCost ι β).simplexComplexity ε (fun x z => x ∈ P → z = f x)

/-- The distributional complexity `D^ν_ε(f|_P)` on a promise domain `P`. -/
@[nolint unusedArguments]
noncomputable def distributionalComplexityOn [Finite ι] (ε : ℝ≥0) (ν : StdSimplex ℝ (ι → Bool))
    (P : Set (ι → Bool)) (f : (ι → Bool) → β) : ℕ :=
  (DecisionTree.randomizedCost ι β).simplexDistributionalComplexity ε ν
    (fun x z => x ∈ P → z = f x)

/-- Expected error of a deterministic tree on distribution `ν`, restricted to promise inputs `P`. -/
noncomputable def distributionalErrorOn (t : DecisionTree ι β) (ν : StdSimplex ℝ (ι → Bool))
    (P : Set (ι → Bool)) (f : (ι → Bool) → β) : ℝ :=
  StdSimplex.errorProb (fun x => x ∈ P → t.eval x = f x) ν

theorem distributionalErrorOn_eq_of_support_subset (t : DecisionTree ι β)
    (ν : StdSimplex ℝ (ι → Bool)) (hν : ∀ x ∈ ν.weights.support, x ∈ P) (f : (ι → Bool) → β) :
    distributionalErrorOn t ν P f = t.distributionalError ν f := by
  classical
  simp only [distributionalErrorOn, DecisionTree.distributionalError, StdSimplex.errorProb,
    Finsupp.sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxP : x ∈ P := hν x (by simpa using hx)
  simp [hxP]

/-- Randomized query complexity of a `Complexity.PromiseProblem (ι → Bool)` at error `ε`. -/
noncomputable def promiseRandomizedComplexity [Finite ι] (ε : ℝ≥0)
    (prob : Complexity.PromiseProblem (ι → Bool)) : ℕ :=
  open Classical in
  @randomizedComplexityOn ι Bool _ ε prob.promise (fun x => decide (x ∈ prob.yes))

section FinitePromise

variable [Finite ι]

private theorem exists_exact_rel_tree (P : Set (ι → Bool)) (f : (ι → Bool) → β) :
    ∃ t : DecisionTree ι β, ∀ x, x ∈ P → (DecisionTree.randomizedCost ι β).eval t x = f x :=
  let ⟨t, ht, _⟩ := DecisionTree.exists_computes_depth_eq_complexity f
  ⟨t, fun x _ => congrFun (DecisionTree.computes_iff.1 ht) x⟩

theorem randomizedComplexityOn_univ (ε : ℝ≥0) (f : (ι → Bool) → β) :
    randomizedComplexityOn ε Set.univ f = randomizedComplexity ε f := by
  simp only [randomizedComplexityOn, randomizedComplexity, Set.mem_univ, forall_const]

theorem distributionalComplexityOn_univ (ε : ℝ≥0) (ν : StdSimplex ℝ (ι → Bool))
    (f : (ι → Bool) → β) :
    distributionalComplexityOn ε ν Set.univ f = distributionalComplexity ε ν f := by
  simp only [distributionalComplexityOn, distributionalComplexity, Set.mem_univ, forall_const]

theorem randomizedComplexityOn_le_depth {μ : RandomizedDecisionTree ι β}
    (h : μ.ComputesOn (ε : ℝ) P f) :
    randomizedComplexityOn ε P f ≤ μ.depth :=
  RandomizedCost.simplexComplexity_le_maxCost ((computesOn_iff_solves μ ε P f).1 h)

theorem exists_computesOn_depth_eq_randomizedComplexityOn (ε : ℝ≥0) (P : Set (ι → Bool))
    (f : (ι → Bool) → β) :
    ∃ μ : RandomizedDecisionTree ι β,
      μ.ComputesOn (ε : ℝ) P f ∧ μ.depth = randomizedComplexityOn ε P f := by
  obtain ⟨μ, hsol, hd⟩ := RandomizedCost.exists_simplexComplexity_eq
    (C := DecisionTree.randomizedCost ι β) (R := fun x z => x ∈ P → z = f x) (ε := ε)
    (exists_exact_rel_tree P f)
  exact ⟨μ, (computesOn_iff_solves μ ε P f).2 hsol, hd⟩

theorem randomizedComplexityOn_mono_domain (hPQ : P ⊆ Q) :
    randomizedComplexityOn ε P f ≤ randomizedComplexityOn ε Q f := by
  obtain ⟨μ, hμ, hd⟩ := exists_computesOn_depth_eq_randomizedComplexityOn ε Q f
  exact hd ▸ randomizedComplexityOn_le_depth fun x hx => hμ x (hPQ hx)

theorem randomizedComplexityOn_le_randomizedComplexity (ε : ℝ≥0) (P : Set (ι → Bool))
    (f : (ι → Bool) → β) :
    randomizedComplexityOn ε P f ≤ randomizedComplexity ε f := by
  rw [← randomizedComplexityOn_univ]
  exact randomizedComplexityOn_mono_domain (Set.subset_univ P)

theorem randomizedComplexityOn_antitone_error (hεδ : ε ≤ δ) :
    randomizedComplexityOn δ P f ≤ randomizedComplexityOn ε P f := by
  obtain ⟨μ, hμ, hd⟩ := exists_computesOn_depth_eq_randomizedComplexityOn ε P f
  exact hd ▸ randomizedComplexityOn_le_depth fun x hx => (hμ x hx).trans hεδ

theorem randomizedComplexityOn_congr (hfg : ∀ x ∈ P, f x = g x) :
    randomizedComplexityOn ε P f = randomizedComplexityOn ε P g := by
  refine le_antisymm ?_ ?_
  · obtain ⟨μ, hμ, hd⟩ := exists_computesOn_depth_eq_randomizedComplexityOn ε P g
    exact hd ▸ randomizedComplexityOn_le_depth ((computesOn_congr hfg).2 hμ)
  · obtain ⟨μ, hμ, hd⟩ := exists_computesOn_depth_eq_randomizedComplexityOn ε P f
    exact hd ▸ randomizedComplexityOn_le_depth ((computesOn_congr hfg).1 hμ)

theorem promiseRandomizedComplexity_eq_of_solvedBy (ε : ℝ≥0)
    (prob : Complexity.PromiseProblem (ι → Bool)) {f : (ι → Bool) → Bool}
    (hf : prob.SolvedBy f) :
    promiseRandomizedComplexity ε prob = randomizedComplexityOn ε prob.promise f := by
  refine randomizedComplexityOn_congr fun x hx => ?_
  classical
  rcases hx with hx | hx
  · simp [hx, hf.1 x hx]
  · have hnx : x ∉ prob.yes := Set.disjoint_right.1 prob.disjoint hx
    simp [hnx, hf.2 x hx]

theorem distributionalComplexityOn_le_depth {t : DecisionTree ι β}
    (h : distributionalErrorOn t ν P f ≤ ε) :
    distributionalComplexityOn ε ν P f ≤ t.depth :=
  RandomizedCost.simplexDistributionalComplexity_le_cost h

theorem exists_distributionalErrorOn_le_depth_eq_distributionalComplexityOn
    (ν : StdSimplex ℝ (ι → Bool)) (P : Set (ι → Bool)) (f : (ι → Bool) → β) :
    ∃ t : DecisionTree ι β,
      distributionalErrorOn t ν P f ≤ ε ∧ t.depth = distributionalComplexityOn ε ν P f :=
  RandomizedCost.exists_simplexDistributionalComplexity_eq
    (C := DecisionTree.randomizedCost ι β) (R := fun x z => x ∈ P → z = f x) (ε := ε) ν
    (exists_exact_rel_tree P f)

/-- **Easy direction of Yao's principle on a promise**: `D^ν_ε(f|_P) ≤ R_ε(f|_P)`. -/
theorem distributionalComplexityOn_le_randomizedComplexityOn (ε : ℝ≥0)
    (ν : StdSimplex ℝ (ι → Bool)) (P : Set (ι → Bool)) (f : (ι → Bool) → β) :
    distributionalComplexityOn ε ν P f ≤ randomizedComplexityOn ε P f :=
  RandomizedCost.simplexDistributionalComplexity_le_simplexComplexity
    (C := DecisionTree.randomizedCost ι β) (R := fun x z => x ∈ P → z = f x) (ε := ε) ν
    (exists_exact_rel_tree P f)

theorem randomizedComplexityOn_le_iff_forall_distributionalComplexityOn_le :
    randomizedComplexityOn ε P f ≤ d ↔
      ∀ ν : StdSimplex ℝ (ι → Bool), distributionalComplexityOn ε ν P f ≤ d :=
  RandomizedCost.simplexComplexity_le_iff_forall_simplexDistributionalComplexity_le
    (C := DecisionTree.randomizedCost ι β) (R := fun x z => x ∈ P → z = f x) (ε := ε) (d := d)
    (exists_exact_rel_tree P f)

/-- **Yao's minimax principle on a promise**: `R_ε(f|_P) = ⨆ ν, D^ν_ε(f|_P)`. -/
theorem randomizedComplexityOn_eq_iSup_distributionalComplexityOn (ε : ℝ≥0)
    (P : Set (ι → Bool)) (f : (ι → Bool) → β) :
    randomizedComplexityOn ε P f =
      ⨆ ν : StdSimplex ℝ (ι → Bool), distributionalComplexityOn ε ν P f :=
  RandomizedCost.simplexComplexity_eq_iSup_simplexDistributionalComplexity
    (C := DecisionTree.randomizedCost ι β) (R := fun x z => x ∈ P → z = f x) (ε := ε)
    (exists_exact_rel_tree P f)

theorem exists_distributionalComplexityOn_eq_randomizedComplexityOn (ε : ℝ≥0)
    (P : Set (ι → Bool)) (f : (ι → Bool) → β) :
    ∃ ν : StdSimplex ℝ (ι → Bool),
      distributionalComplexityOn ε ν P f = randomizedComplexityOn ε P f :=
  RandomizedCost.exists_simplexDistributionalComplexity_eq_simplexComplexity
    (C := DecisionTree.randomizedCost ι β) (R := fun x z => x ∈ P → z = f x) (ε := ε)
    (exists_exact_rel_tree P f)

/-- Lower bound for `randomizedComplexityOn` from a `StdSimplex` supported on `P`. -/
theorem lt_randomizedComplexityOn_of_simplex (ν : StdSimplex ℝ (ι → Bool))
    (hν : ∀ x ∈ ν.weights.support, x ∈ P)
    (hdet : ∀ t : DecisionTree ι β, t.depth ≤ d → (ε : ℝ) < t.distributionalError ν f) :
    d < randomizedComplexityOn ε P f := by
  by_contra! hle
  obtain ⟨t, ht_err, ht_d⟩ := exists_distributionalErrorOn_le_depth_eq_distributionalComplexityOn
    (ε := ε) ν P f
  have htd : t.depth ≤ d :=
    ht_d ▸ (distributionalComplexityOn_le_randomizedComplexityOn ε ν P f).trans hle
  have hlt := hdet t htd
  rw [← distributionalErrorOn_eq_of_support_subset t ν hν f] at hlt
  exact absurd hlt (not_lt.2 ht_err)

/-- Direct finite-distribution lower bound criterion for `randomizedComplexityOn`: if weights
`w` sum to `1`, vanish outside `P`, and force every depth-`≤ d` deterministic decision tree to
incur expected error strictly greater than `ε`, then `d < randomizedComplexityOn ε P f`. -/
theorem lt_randomizedComplexityOn_of_distributional [Fintype ι] [DecidableEq ι]
    [DecidableEq β] {w : (ι → Bool) → ℝ} (hw₀ : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1)
    (hsupp : ∀ x, x ∉ P → w x = 0)
    (hdet : ∀ t : DecisionTree ι β, t.depth ≤ d →
      (ε : ℝ) < ∑ x, w x * if t.eval x = f x then 0 else 1) :
    d < randomizedComplexityOn ε P f := by
  by_contra! hle
  obtain ⟨μ, hμ, hd⟩ := exists_computesOn_depth_eq_randomizedComplexityOn ε P f
  have htot : ∑ t ∈ μ.weights.support, μ.weights t = 1 := by
    simpa [Finsupp.sum] using μ.total
  have h1 : (ε : ℝ) < ∑ t ∈ μ.weights.support,
      μ.weights t * ∑ x : ι → Bool, w x * (if t.eval x = f x then (0 : ℝ) else 1) := by
    have hlt : ∀ t ∈ μ.weights.support,
        (ε : ℝ) < ∑ x : ι → Bool, w x * (if t.eval x = f x then (0 : ℝ) else 1) := by
      intro t ht
      refine hdet t ?_
      have htd : t.depth ≤ μ.depth :=
        Finset.le_sup (f := DecisionTree.depth) (by simpa using ht)
      exact htd.trans (hd ▸ hle)
    have hsum_strict : ∑ t ∈ μ.weights.support, μ.weights t * (ε : ℝ) <
        ∑ t ∈ μ.weights.support,
          μ.weights t * ∑ x : ι → Bool, w x * (if t.eval x = f x then (0 : ℝ) else 1) :=
      Finset.sum_lt_sum_of_nonempty μ.support_weights_nonempty fun t ht =>
        mul_lt_mul_of_pos_left (hlt t ht)
          (lt_of_le_of_ne (μ.weights_nonneg t) (Ne.symm (Finsupp.mem_support_iff.1 ht)))
    have hμw : ∑ t ∈ μ.weights.support, μ.weights t * (ε : ℝ) = ε := by
      rw [← Finset.sum_mul, htot, one_mul]
    exact hμw ▸ hsum_strict
  have h2 : (∑ t ∈ μ.weights.support,
      μ.weights t * ∑ x : ι → Bool, w x * (if t.eval x = f x then (0 : ℝ) else 1)) =
      ∑ x : ι → Bool, w x * μ.errorProb f x := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp_rw [mul_left_comm (μ.weights _) (w x)]
    rw [← Finset.mul_sum]
    congr 1
    simp only [RandomizedDecisionTree.errorProb, StdSimplex.errorProb, Finsupp.sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    split_ifs <;> simp_all
  have h3 : ∑ x : ι → Bool, w x * μ.errorProb f x ≤ ε := by
    calc ∑ x : ι → Bool, w x * μ.errorProb f x
        ≤ ∑ x : ι → Bool, w x * (ε : ℝ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hx : x ∈ P
          · exact mul_le_mul_of_nonneg_left (hμ x hx) (hw₀ x)
          · simp [hsupp x hx]
      _ = ε := by rw [← Finset.sum_mul, hsum, one_mul]
  exact absurd (h1.trans_eq h2) (not_lt.2 h3)

end FinitePromise

/-! ### Polynomial degree and approximate degree on a promise domain -/

section DegreeOn

variable {n : ℕ} {ε δ : ℝ≥0} {P Q : Set (BitString n)} {f g : BooleanFunction n}

/-- The **unconstrained off-promise approximate degree on a promise domain `P`**: the least degree
of a multilinear real polynomial approximating `bitVal ℝ ∘ f` within `ε` on every `x ∈ P`, with
no boundedness constraint imposed on `p x` for off-promise inputs `x ∉ P` (unlike the standard
bounded partial-function approximate degree requiring `-ε ≤ p x ≤ 1 + ε` outside `P`; for example,
on `P = {x | BitString.weight x ≤ 1}`, `∑ i, BitString.bitVal ℝ (x i)` gives unconstrained degree
`1` for `OR`). -/
noncomputable def approxDegreeOn {n : ℕ} (ε : ℝ≥0) (P : Set (BitString n))
    (f : BooleanFunction n) : ℕ :=
  sInf {D | ∃ p ∈ BitString.lowDegree ℝ (Fin n) D,
    ∀ x ∈ P, |p x - BitString.bitVal ℝ (f x)| ≤ ε}

/-- The **unconstrained off-promise exact real degree on a promise domain `P`**: the least degree
of a multilinear real polynomial agreeing with `bitVal ℝ ∘ f` on every `x ∈ P`, with no
boundedness constraint imposed on `p x` for off-promise inputs `x ∉ P`. -/
noncomputable def degreeOn {n : ℕ} (P : Set (BitString n)) (f : BooleanFunction n) : ℕ :=
  sInf {D | ∃ p ∈ BitString.lowDegree ℝ (Fin n) D,
    ∀ x ∈ P, p x = BitString.bitVal ℝ (f x)}

theorem approxDegreeOn_le_of_mem_lowDegree {D : ℕ} {p : BitString n → ℝ}
    (hp : p ∈ BitString.lowDegree ℝ (Fin n) D)
    (hf : ∀ x ∈ P, |p x - BitString.bitVal ℝ (f x)| ≤ ε) :
    approxDegreeOn ε P f ≤ D :=
  Nat.sInf_le ⟨p, hp, hf⟩

theorem degreeOn_le_of_mem_lowDegree {D : ℕ} {p : BitString n → ℝ}
    (hp : p ∈ BitString.lowDegree ℝ (Fin n) D)
    (hf : ∀ x ∈ P, p x = BitString.bitVal ℝ (f x)) :
    degreeOn P f ≤ D :=
  Nat.sInf_le ⟨p, hp, hf⟩

theorem exists_mem_lowDegree_approxDegreeOn (ε : ℝ≥0) (P : Set (BitString n))
    (f : BooleanFunction n) :
    ∃ p ∈ BitString.lowDegree ℝ (Fin n) (approxDegreeOn ε P f),
      ∀ x ∈ P, |p x - BitString.bitVal ℝ (f x)| ≤ ε :=
  Nat.sInf_mem (s := {D | ∃ p ∈ BitString.lowDegree ℝ (Fin n) D,
    ∀ x ∈ P, |p x - BitString.bitVal ℝ (f x)| ≤ ε})
    ⟨Fintype.card (Fin n), fun x => BitString.bitVal ℝ (f x),
      BitString.mem_lowDegree_self _, fun _ _ => by simp⟩

theorem exists_mem_lowDegree_degreeOn (P : Set (BitString n)) (f : BooleanFunction n) :
    ∃ p ∈ BitString.lowDegree ℝ (Fin n) (degreeOn P f),
      ∀ x ∈ P, p x = BitString.bitVal ℝ (f x) :=
  Nat.sInf_mem (s := {D | ∃ p ∈ BitString.lowDegree ℝ (Fin n) D,
    ∀ x ∈ P, p x = BitString.bitVal ℝ (f x)})
    ⟨Fintype.card (Fin n), fun x => BitString.bitVal ℝ (f x),
      BitString.mem_lowDegree_self _, fun _ _ => rfl⟩

theorem approxDegreeOn_le_iff_mem_lowDegree {D : ℕ} :
    approxDegreeOn ε P f ≤ D ↔
      ∃ p ∈ BitString.lowDegree ℝ (Fin n) D,
        ∀ x ∈ P, |p x - BitString.bitVal ℝ (f x)| ≤ ε := by
  constructor
  · intro h
    obtain ⟨p, hp, hf⟩ := exists_mem_lowDegree_approxDegreeOn ε P f
    exact ⟨p, BitString.lowDegree_mono h hp, hf⟩
  · rintro ⟨p, hp, hf⟩
    exact approxDegreeOn_le_of_mem_lowDegree hp hf

theorem degreeOn_le_iff_mem_lowDegree {D : ℕ} :
    degreeOn P f ≤ D ↔
      ∃ p ∈ BitString.lowDegree ℝ (Fin n) D,
        ∀ x ∈ P, p x = BitString.bitVal ℝ (f x) := by
  constructor
  · intro h
    obtain ⟨p, hp, hf⟩ := exists_mem_lowDegree_degreeOn P f
    exact ⟨p, BitString.lowDegree_mono h hp, hf⟩
  · rintro ⟨p, hp, hf⟩
    exact degreeOn_le_of_mem_lowDegree hp hf

theorem approxDegreeOn_zero (P : Set (BitString n)) (f : BooleanFunction n) :
    approxDegreeOn 0 P f = degreeOn P f := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_degreeOn P f
    exact approxDegreeOn_le_of_mem_lowDegree hp fun x hx => by simp [hpf x hx]
  · obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_approxDegreeOn 0 P f
    exact degreeOn_le_of_mem_lowDegree hp fun x hx =>
      sub_eq_zero.1 (abs_nonpos_iff.1 (by simpa using hpf x hx))

theorem approxDegreeOn_le_degreeOn (ε : ℝ≥0) (P : Set (BitString n)) (f : BooleanFunction n) :
    approxDegreeOn ε P f ≤ degreeOn P f := by
  obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_degreeOn P f
  exact approxDegreeOn_le_of_mem_lowDegree hp fun x hx => by simp [hpf x hx]

theorem approxDegreeOn_mono_domain (hPQ : P ⊆ Q) :
    approxDegreeOn ε P f ≤ approxDegreeOn ε Q f := by
  obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_approxDegreeOn ε Q f
  exact approxDegreeOn_le_of_mem_lowDegree hp fun x hx => hpf x (hPQ hx)

theorem degreeOn_mono_domain (hPQ : P ⊆ Q) :
    degreeOn P f ≤ degreeOn Q f := by
  obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_degreeOn Q f
  exact degreeOn_le_of_mem_lowDegree hp fun x hx => hpf x (hPQ hx)

theorem approxDegreeOn_antitone_error (hεδ : ε ≤ δ) :
    approxDegreeOn δ P f ≤ approxDegreeOn ε P f := by
  obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_approxDegreeOn ε P f
  exact approxDegreeOn_le_of_mem_lowDegree hp fun x hx => (hpf x hx).trans hεδ

theorem approxDegreeOn_univ (ε : ℝ≥0) (f : BooleanFunction n) :
    approxDegreeOn ε Set.univ f = approxDegree ε f := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_approxDegree (ε := ε) (f := f)
    exact approxDegreeOn_le_of_mem_lowDegree hp fun x _ => hpf x
  · obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_approxDegreeOn ε Set.univ f
    exact approxDegree_le_of_mem_lowDegree hp fun x => hpf x (Set.mem_univ x)

theorem degreeOn_univ (f : BooleanFunction n) :
    degreeOn Set.univ f = degree f := by
  rw [← approxDegreeOn_zero, approxDegreeOn_univ, approxDegree_zero]

theorem approxDegreeOn_le_approxDegree (ε : ℝ≥0) (P : Set (BitString n))
    (f : BooleanFunction n) :
    approxDegreeOn ε P f ≤ approxDegree ε f := by
  rw [← approxDegreeOn_univ]
  exact approxDegreeOn_mono_domain (Set.subset_univ P)

theorem degreeOn_le_degree (P : Set (BitString n)) (f : BooleanFunction n) :
    degreeOn P f ≤ degree f := by
  rw [← degreeOn_univ]
  exact degreeOn_mono_domain (Set.subset_univ P)

theorem approxDegreeOn_congr (hfg : ∀ x ∈ P, f x = g x) :
    approxDegreeOn ε P f = approxDegreeOn ε P g := by
  refine congrArg sInf (Set.ext fun D => ?_)
  constructor <;> rintro ⟨p, hp, h⟩ <;> refine ⟨p, hp, fun x hx => ?_⟩
  · simpa [hfg x hx] using h x hx
  · simpa [hfg x hx] using h x hx

theorem degreeOn_congr (hfg : ∀ x ∈ P, f x = g x) :
    degreeOn P f = degreeOn P g := by
  simp only [← approxDegreeOn_zero]
  exact approxDegreeOn_congr hfg

theorem degreeOn_le_card (P : Set (BitString n)) (f : BooleanFunction n) :
    degreeOn P f ≤ n := by
  have h := BitString.mem_lowDegree_self (fun x : BitString n => BitString.bitVal ℝ (f x))
  rw [Fintype.card_fin] at h
  exact degreeOn_le_of_mem_lowDegree h fun _ _ => rfl

end DegreeOn

end QueryComplexity

namespace DecisionTree

open QueryComplexity

theorem degreeOn_le_complexityOn {n : ℕ} (P : Set (BitString n)) (f : BooleanFunction n) :
    degreeOn P f ≤ complexityOn P f := by
  obtain ⟨t, ht, hd⟩ := exists_computesOn_depth_eq_complexityOn P f
  rw [← hd]
  have hle : degree t.eval ≤ t.depth :=
    (degree_le_complexity t.eval).trans (complexity_le_depth (computes_iff.mpr rfl))
  rw [degreeOn_congr (fun x hx => (ht x hx).symm)]
  exact (degreeOn_le_degree P t.eval).trans hle

theorem approxDegreeOn_le_complexityOn {n : ℕ} {ε : ℝ≥0} (P : Set (BitString n))
    (f : BooleanFunction n) :
    approxDegreeOn ε P f ≤ complexityOn P f :=
  (approxDegreeOn_le_degreeOn ε P f).trans (degreeOn_le_complexityOn P f)

end DecisionTree

namespace QueryComplexity

/-! ### Minsky–Papert symmetrization lower bounds on promise domains -/

private theorem layerAverage_sub_bitVal_le {n : ℕ} {p : BitString n → ℝ} {k : ℕ} (hk : k ≤ n)
    {b : Bool} {ε : ℝ}
    (h : ∀ x : BitString n, BitString.weight x = k → |p x - BitString.bitVal ℝ b| ≤ ε) :
    |BitString.layerAverage p k - BitString.bitVal ℝ b| ≤ ε := by
  let L : Finset (BitString n) := {x | BitString.weight x = k}
  have hne : L.Nonempty := by
    obtain ⟨x, hx⟩ := BitString.weightLayer_nonempty hk
    exact ⟨x, by simpa [L, BitString.mem_weightLayer] using hx⟩
  have hc : (#L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hne.card_ne_zero
  have hL : BitString.layerAverage p k - BitString.bitVal ℝ b =
      (∑ x ∈ L, (p x - BitString.bitVal ℝ b)) / (#L : ℝ) := by
    simp only [BitString.layerAverage, L, Finset.expect_eq_sum_div_card]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div,
      mul_div_cancel_left₀ _ hc]
  rw [hL]
  calc |(∑ x ∈ L, (p x - BitString.bitVal ℝ b)) / (#L : ℝ)|
      = |∑ x ∈ L, (p x - BitString.bitVal ℝ b)| / (#L : ℝ) := by
        rw [abs_div, Nat.abs_cast]
    _ ≤ (∑ x ∈ L, |p x - BitString.bitVal ℝ b|) / (#L : ℝ) :=
        div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
    _ ≤ (∑ _x ∈ L, ε) / (#L : ℝ) := by
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x hx => ?_) (Nat.cast_nonneg _)
        exact h x (Finset.mem_filter.1 hx).2
    _ = ε := by simp [Finset.sum_const, nsmul_eq_mul, hc]

private theorem exists_root_Ioo_of_opposite_signs (q : ℝ[X]) {a b : ℝ} (hab : a < b)
    (hsign : (q.eval a < 0 ∧ 0 < q.eval b) ∨ (0 < q.eval a ∧ q.eval b < 0)) :
    ∃ r ∈ Set.Ioo a b, q.IsRoot r := by
  have hcont : ContinuousOn (fun x => q.eval x) (Set.Icc a b) := q.continuous.continuousOn
  rcases hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hmem : (0 : ℝ) ∈ Set.Ioo (q.eval a) (q.eval b) := ⟨ha, hb⟩
    obtain ⟨r, hrI, hr⟩ := intermediate_value_Ioo hab.le hcont hmem
    exact ⟨r, hrI, hr⟩
  · have hmem : (0 : ℝ) ∈ Set.Ioo (q.eval b) (q.eval a) := ⟨hb, ha⟩
    obtain ⟨r, hrI, hr⟩ := intermediate_value_Ioo' hab.le hcont hmem
    exact ⟨r, hrI, hr⟩

/-- **Symmetric-promise degree lower bound** [MinskyPapert1969, NisanSzegedy1994]: if a Boolean
function `f` is constant on Hamming-weight layers `w 0 < w 1 < ⋯ < w r ≤ n` inside the promise
domain `P`, and alternates values between consecutive layers (`g i ≠ g (i + 1)`), then any
real polynomial approximating `f` within `ε < 1 / 2` on `P` has degree at least `r`. -/
theorem le_approxDegreeOn_of_layer_alt {n r : ℕ} {ε : ℝ≥0} (hε : (ε : ℝ) < 1 / 2)
    {P : Set (BitString n)} {f : BooleanFunction n} (w : Fin (r + 1) → ℕ)
    (hw_mono : StrictMono w) (hw_le : ∀ i, w i ≤ n)
    (hw_mem : ∀ i, ∀ x : BitString n, BitString.weight x = w i → x ∈ P)
    (g : Fin (r + 1) → Bool)
    (hval : ∀ i, ∀ x : BitString n, BitString.weight x = w i → f x = g i)
    (halt : ∀ i : Fin r, g i.castSucc ≠ g i.succ) :
    r ≤ approxDegreeOn ε P f := by
  obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_approxDegreeOn ε P f
  obtain ⟨q, hq_deg, hq_eval⟩ := BitString.exists_natDegree_le_eval_eq_layerAverage hp
  let q' : ℝ[X] := q - Polynomial.C (1 / 2 : ℝ)
  have hgap (i : Fin (r + 1)) :
      (g i = true → 0 < q'.eval (w i : ℝ)) ∧ (g i = false → q'.eval (w i : ℝ) < 0) := by
    have havg : |BitString.layerAverage p (w i) - BitString.bitVal ℝ (g i)| ≤ ε := by
      refine layerAverage_sub_bitVal_le (hw_le i) fun x hx => ?_
      simpa [hval i x hx] using hpf x (hw_mem i x hx)
    have hqe : q'.eval (w i : ℝ) = BitString.layerAverage p (w i) - 1 / 2 := by
      simpa [q'] using congrArg (· - (1 / 2 : ℝ)) (hq_eval (w i) (by simpa using hw_le i))
    obtain ⟨hl, hu⟩ := abs_le.1 havg
    constructor <;> intro hgi
    · have hbv : BitString.bitVal ℝ (g i) = 1 := by simp [hgi]
      rw [hbv] at hl
      linarith
    · have hbv : BitString.bitVal ℝ (g i) = 0 := by simp [hgi]
      rw [hbv] at hu
      linarith
  have hq'_ne : q' ≠ 0 := by
    intro h0
    have h0eval : q'.eval (w 0 : ℝ) = 0 := by simp [h0]
    cases hg0 : g 0
    · exact ((hgap 0).2 hg0).ne h0eval
    · exact ((hgap 0).1 hg0).ne' h0eval
  have hroot (i : Fin r) : ∃ x ∈ Set.Ioo (w i.castSucc : ℝ) (w i.succ : ℝ), q'.IsRoot x := by
    refine exists_root_Ioo_of_opposite_signs q' (Nat.cast_lt.2 (hw_mono i.castSucc_lt_succ)) ?_
    cases h0 : g i.castSucc <;> cases h1 : g i.succ
    · exact absurd (h0.trans h1.symm) (halt i)
    · exact Or.inl ⟨(hgap i.castSucc).2 h0, (hgap i.succ).1 h1⟩
    · exact Or.inr ⟨(hgap i.castSucc).1 h0, (hgap i.succ).2 h1⟩
    · exact absurd (h0.trans h1.symm) (halt i)
  choose ρ hρ_mem hρ_root using hroot
  have hρ_inj : Function.Injective ρ :=
    StrictMono.injective fun i j hlt =>
      ((hρ_mem i).2.trans_le
        (Nat.cast_le.2 (hw_mono.monotone (show i.succ ≤ j.castSucc from hlt)))).trans (hρ_mem j).1
  have hcard : r ≤ q'.roots.toFinset.card := by
    have hsub : (Finset.univ : Finset (Fin r)).image ρ ⊆ q'.roots.toFinset := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots hq'_ne).2 (hρ_root i))
    calc r = (Finset.univ : Finset (Fin r)).card := by simp
      _ = ((Finset.univ : Finset (Fin r)).image ρ).card :=
          (Finset.card_image_of_injective _ hρ_inj).symm
      _ ≤ q'.roots.toFinset.card := Finset.card_le_card hsub
  have hdeg : q'.natDegree ≤ approxDegreeOn ε P f := by
    calc q'.natDegree
        = (q - Polynomial.C (1 / 2 : ℝ)).natDegree := rfl
      _ ≤ max q.natDegree (Polynomial.C (1 / 2 : ℝ)).natDegree := Polynomial.natDegree_sub_le _ _
      _ = q.natDegree := by simp
      _ ≤ approxDegreeOn ε P f := hq_deg
  exact hcard.trans ((q'.roots.toFinset_card_le.trans (Polynomial.card_roots' q')).trans hdeg)

theorem le_degreeOn_of_layer_alt {n r : ℕ} {P : Set (BitString n)} {f : BooleanFunction n}
    (w : Fin (r + 1) → ℕ) (hw_mono : StrictMono w) (hw_le : ∀ i, w i ≤ n)
    (hw_mem : ∀ i, ∀ x : BitString n, BitString.weight x = w i → x ∈ P)
    (g : Fin (r + 1) → Bool)
    (hval : ∀ i, ∀ x : BitString n, BitString.weight x = w i → f x = g i)
    (halt : ∀ i : Fin r, g i.castSucc ≠ g i.succ) :
    r ≤ degreeOn P f :=
  (le_approxDegreeOn_of_layer_alt (ε := 0) (by norm_num) w hw_mono hw_le hw_mem g hval halt).trans
    (approxDegreeOn_le_degreeOn 0 P f)

/-- On inputs of Hamming weight at most `m ≤ n`, `parity n` has approximate degree (for any
`ε < 1 / 2`) and exact promise degree at least `m`. -/
theorem le_approxDegreeOn_parity_weight_le {n m : ℕ} (hm : m ≤ n) {ε : ℝ≥0}
    (hε : (ε : ℝ) < 1 / 2) :
    m ≤ approxDegreeOn ε {x : BitString n | BitString.weight x ≤ m} (parity n) := by
  refine le_approxDegreeOn_of_layer_alt hε (fun i => i.val) (fun _ _ h => h)
    (fun i => (Nat.lt_succ_iff.1 i.isLt).trans hm)
    (fun i x hx => by simpa [Set.mem_ofPred_eq, hx] using Nat.lt_succ_iff.1 i.isLt)
    (fun i => decide (i.val % 2 = 1))
    (fun i x hx => by
      dsimp only [BitString.weight] at hx
      simp [parity, parityOn, hx])
    fun i => by
      simp only [Fin.val_castSucc, Fin.val_succ, ne_eq, decide_eq_decide]
      omega

theorem le_degreeOn_parity_weight_le {n m : ℕ} (hm : m ≤ n) :
    m ≤ degreeOn {x : BitString n | BitString.weight x ≤ m} (parity n) :=
  (le_approxDegreeOn_parity_weight_le hm (ε := 0) (by norm_num)).trans
    (approxDegreeOn_le_degreeOn 0 _ _)

/-- For the Deutsch–Jozsa promise over `2 * m` bits (`1 ≤ m`) the promise degree is at
least `2`. -/
theorem two_le_degreeOn_deutschJozsa {m : ℕ} (hm : 1 ≤ m)
    {f : BooleanFunction (2 * m)} (hf0 : f (fun _ => false) = true)
    (hf1 : f (fun _ => true) = true)
    (hfbal : ∀ x : BitString (2 * m), BitString.weight x = m → f x = false) :
    2 ≤ degreeOn {x : BitString (2 * m) | BitString.weight x = 0 ∨
      BitString.weight x = m ∨ BitString.weight x = 2 * m} f := by
  let w : Fin 3 → ℕ := ![0, m, 2 * m]
  let g : Fin 3 → Bool := ![true, false, true]
  refine le_degreeOn_of_layer_alt w ?_ ?_ ?_ g ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [w] at hij ⊢ <;> omega
  · intro i
    fin_cases i
    · dsimp [w]; omega
    · dsimp [w]; omega
    · dsimp [w]; omega
  · intro i x hx
    fin_cases i
    · left; simpa [w] using hx
    · right; left; simpa [w] using hx
    · right; right; simpa [w] using hx
  · intro i x hx
    fin_cases i
    · have hx0 : x = fun _ => false := by
        funext j
        by_contra hj
        have hpos : 0 < BitString.weight x := Finset.card_pos.2 ⟨j, by simpa using hj⟩
        simp [w] at hx
        omega
      simp [g, hx0, hf0]
    · exact hfbal x (by simpa [w] using hx)
    · have hx1 : x = fun _ => true := by
        funext j
        by_contra hj
        have hw0 : 0 < BitString.weight (fun k => !x k) :=
          Finset.card_pos.2 ⟨j, by simp [hj]⟩
        have hwn := BitString.weight_not_add x
        simp only [Fintype.card_fin] at hwn
        simp [w] at hx
        omega
      simp [g, hx1, hf1]
  · intro i
    fin_cases i <;> decide

end QueryComplexity

end Cslib
