/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Init -- shake: keep
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.Continuity
public import Aesop.BuiltinRules
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Finite probability distributions

A `Law α` is a probability distribution on `α` with finite support. The type `α` itself may be
infinite. A random
variable is a function `X` on a type that carries a law `μ`, and its distribution is `μ.map X`. The
probabilities are
arbitrary real numbers, and a law says nothing about how it can be sampled.

The laws on a type are exactly Mathlib's `PMF`s of finite support (`Law.equivPMF`, in
`Shared.Probability.PMF`), but
their probabilities and expectations are real numbers and need no measurability.
`Shared.Probability.Measure.Comparison`
identifies products, conditioning, independence and the standard laws with Mathlib's.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

/-- A probability distribution with finite support, given by its expectations: there are finitely
many outcomes
`x i`, with probabilities `p i`, and `ex φ` is the mean of `φ`. -/
structure Law (α : Type*) where
  /-- The expectation of a real function. -/
  ex : (α → ℝ) → ℝ
  isAverage : ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ) (x : ι → α),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∀ φ, ex φ = ∑ i, p i * φ (x i)

variable {α β γ ι : Type*}

namespace Law

/-! ## Probabilities -/

open Classical in
/-- The probability of an event. -/
def pr (μ : Law α) (E : α → Prop) : ℝ := μ.ex fun a => if E a then 1 else 0

/-- The probability of one outcome. -/
def mass (μ : Law α) (a : α) : ℝ := μ.pr (· = a)

theorem finite_support (μ : Law α) : {a | μ.mass a ≠ 0}.Finite := by
  obtain ⟨ι, _, p, x, -, -, h⟩ := μ.isAverage
  refine (Set.finite_range x).subset fun a ha => ?_
  by_contra hx
  exact ha ((h _).trans (Finset.sum_eq_zero fun i _ =>
      by rw [ite_eq_right fun e => hx ⟨i, e⟩, mul_zero]))

/-- The outcomes of nonzero probability. -/
def support (μ : Law α) : Finset α := μ.finite_support.toFinset

/-- The expectation is the usual weighted sum. -/
theorem ex_eq_sum_support (μ : Law α) (φ : α → ℝ) : μ.ex φ = ∑ a ∈ μ.support, μ.mass a * φ a := by
  classical
  obtain ⟨ι, _, p, x, -, -, h⟩ := μ.isAverage
  rw [Finset.sum_subset (Finset.subset_union_left (s₂ := Finset.univ.image x)) fun a _ ha => by
    rw [show μ.mass a = 0 by simpa [support] using ha, zero_mul]]
  simp only [mass, pr, h, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

theorem mass_nonneg (μ : Law α) (a : α) : 0 ≤ μ.mass a := by
  obtain ⟨ι, _, p, x, hp, -, h⟩ := μ.isAverage
  exact (h _).ge.trans' (Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (by split_ifs <;> norm_num))

theorem sum_support_mass (μ : Law α) : ∑ a ∈ μ.support, μ.mass a = 1 := by
  obtain ⟨ι, _, p, x, -, hp, h⟩ := μ.isAverage
  simpa [h, hp] using (μ.ex_eq_sum_support fun _ => 1).symm

/-- The variance of a real random variable. -/
def variance (μ : Law α) (X : α → ℝ) : ℝ := μ.ex fun a => (X a - μ.ex X) ^ 2

/-! ## Building laws -/

/-- The law that gives probability `p a` to each `a` in `s`. -/
def ofFinset (s : Finset α) (p : α → ℝ) (nonneg : ∀ a ∈ s, 0 ≤ p a) (total : ∑ a ∈ s,
    p a = 1) : Law α where
  ex φ := ∑ a ∈ s, p a * φ a
  isAverage :=
    have sum (f : α → ℝ) : ∑ a ∈ s, f a = ∑ i, f (s.equivFin.symm i) :=
      (Finset.sum_coe_sort s f).symm.trans (Equiv.sum_comp s.equivFin.symm fun a => f a).symm
    ⟨Fin s.card, inferInstance, fun i => p (s.equivFin.symm i), fun i => s.equivFin.symm i,
      fun i => nonneg _ (s.equivFin.symm i).property, (sum p).symm.trans total, fun _ => sum _⟩

/-- The law that always gives `a`. -/
protected def pure (a : α) : Law α where
  ex φ := φ a
  isAverage := ⟨Unit, inferInstance, fun _ => 1, fun _ => a, by simp⟩

/-- Draw `a` from `μ`, and then draw from `f a`. -/
protected def bind (μ : Law α) (f : α → Law β) : Law β where
  ex φ := μ.ex fun a => (f a).ex φ
  isAverage := by
    obtain ⟨ι, _, p, x, p0, p1, hp⟩ := μ.isAverage
    choose κ fin q y q0 q1 hq using fun i => (f (x i)).isAverage
    refine ⟨Σ i, κ i, inferInstance, fun k => p k.1 * q k.1 k.2, fun k => y k.1 k.2,
      fun k => mul_nonneg (p0 _) (q0 _ _), ?_, fun φ => ?_⟩
    · simp only [Fintype.sum_sigma, ← Finset.mul_sum, q1, mul_one, p1]
    · simp only [Fintype.sum_sigma, hp, hq, Finset.mul_sum, mul_assoc]

/-- The law of `f a`, for `a` drawn from `μ`. -/
def map (μ : Law α) (f : α → β) : Law β := μ.bind fun a => Law.pure (f a)

/-- Experiments can be written in `do` notation. -/
instance : Monad Law where
  pure := Law.pure
  bind := Law.bind

/-- The law of two independent samples. -/
def prod (μ : Law α) (ν : Law β) : Law (α × β) := μ.bind fun a => ν.map fun b => (a, b)

open Classical in
/-- The law of independent samples, one from each `μ i`. -/
def pi [Finite ι] {α : ι → Type*} (μ : ∀ i, Law (α i)) : Law (∀ i, α i) :=
  letI := Fintype.ofFinite ι
  ofFinset (Fintype.piFinset fun i => (μ i).support) (fun x => ∏ i, (μ i).mass (x i))
    (fun _ _ => Finset.prod_nonneg fun _ _ => mass_nonneg _ _)
    (by rw [← Finset.prod_univ_sum]; exact Finset.prod_eq_one fun i _ => sum_support_mass _)

/-- The law of independent samples from `μ`, one for each element of `ι`. -/
abbrev iid (μ : Law α) (ι : Type*) [Finite ι] : Law (ι → α) := pi fun _ => μ

open Classical in
/-- The law `μ` conditioned on `E`. It is meaningful only if `0 < μ.pr E`; otherwise it is `μ`
itself. -/
protected def cond (μ : Law α) (E : α → Prop) : Law α :=
  if h : 0 < μ.pr E then
    ofFinset μ.support (fun a => μ.mass a * (if E a then 1 else 0) / μ.pr E)
      (fun a _ => div_nonneg (mul_nonneg (μ.mass_nonneg a) (by split_ifs <;> norm_num)) h.le)
      (by rw [← Finset.sum_div, ← ex_eq_sum_support]; exact div_self h.ne')
  else μ

end Law

/-! ## Standard laws -/

/-- The uniform law on a nonempty finite set. -/
def unifOn (s : Finset α) (h : s.Nonempty) : Law α :=
  .ofFinset s (fun _ => (s.card : ℝ)⁻¹) (fun _ _ => by positivity) (by simp [h.ne_empty])

/-- The uniform law on a nonempty finite type. -/
def unif (Ω : Type*) [Finite Ω] [Nonempty Ω] : Law Ω :=
  letI := Fintype.ofFinite Ω
  unifOn Finset.univ Finset.univ_nonempty

/-- The law of a function of uniform coins. -/
def law {Ω : Type*} [Finite Ω] [Nonempty Ω] (X : Ω → α) : Law α := (unif Ω).map X

/-- A coin that shows `true` with probability `p`. A value of `p` outside `[0, 1]` counts as the
nearer end. -/
def coin (p : ℝ) : Law Bool :=
  .ofFinset Finset.univ (fun b => if b then max 0 (min 1 p) else 1 - max 0 (min 1 p))
    (fun b _ => by cases b <;> simp) (by simp)

/-- A bit that is 1 with probability `p`. -/
def bernoulliBit (p : ℝ) : Law (ZMod 2) := (coin p).map fun b => if b then 1 else 0

/-- Independent bits, each of which is 1 with probability `p`. -/
def bernoulliBits (ι : Type*) [Finite ι] (p : ℝ) : Law (ι → ZMod 2) := (bernoulliBit p).iid ι

/-- The random set that contains each element independently with probability `p`. -/
def randomSubset (ι : Type*) [Fintype ι] (p : ℝ) : Law (Finset ι) :=
  ((coin p).iid ι).map fun b => Finset.univ.filter fun i => b i

/-- The number of successes in `n` independent trials with success probability `p`. -/
def binomial (n : ℕ) (p : ℝ) : Law ℕ := (randomSubset (Fin n) p).map Finset.card

/-! ## Statistical distance -/

/-- Statistical (total variation) distance: the largest difference between the probabilities of an
event. -/
def statDist (μ ν : Law α) : ℝ := ⨆ E : α → Prop, |μ.pr E - ν.pr E|

/-- The two laws are within statistical distance `ε`. -/
def Close (ε : ℝ) (μ ν : Law α) : Prop := ∀ E : α → Prop, |μ.pr E - ν.pr E| ≤ ε

namespace Law

/-- `π` is a coupling of `μ` and `ν`. -/
def IsCoupling (π : Law (α × β)) (μ : Law α) (ν : Law β) : Prop :=
    π.map Prod.fst = μ ∧ π.map Prod.snd = ν

/-- The probability that two independent samples are equal. -/
def collision (μ : Law α) : ℝ := μ.ex μ.mass

/-! ## Independence -/

variable {Ω : Type*}

/-- The random variables `X` and `Y` are independent. -/
def Indep (μ : Law Ω) (X : Ω → α) (Y : Ω → β) : Prop := (μ.map fun ω =>
    (X ω, Y ω)) = (μ.map X).prod (μ.map Y)

/-- `X` and `Y` are independent given `Z`. In other words, `X → Z → Y` is a Markov chain. -/
def CondIndep (μ : Law Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : Prop :=
  ∀ z, 0 < μ.pr (Z · = z) → (μ.cond (Z · = z)).Indep X Y

/-- The random variables `X i` are mutually independent. -/
def MutuallyIndep [Finite ι] {α : ι → Type*} (μ : Law Ω) (X : ∀ i, Ω → α i) : Prop :=
  (μ.map fun ω i => X i ω) = pi fun i => μ.map (X i)

/-- Any `k` or fewer coordinates are independent and uniform. -/
def KWiseUniform [Finite α] [Nonempty α] (μ : Law (ι → α)) (k : ℕ) : Prop :=
  ∀ S : Finset ι, S.card ≤ k → (μ.map fun x (i : S) => x i) = unif (S → α)

end Law

attribute [irreducible] Law.pi Law.cond unif coin

end Cslib.CryptoNotes
