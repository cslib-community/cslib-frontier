/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import CslibFrontier.Foundations.Probability.FinDist
import Mathlib.Tactic.Positivity

/-!
# Probabilistic polynomials over commutative rings

Core definitions for probabilistic polynomials over an arbitrary commutative ring `R` and arbitrary
Boolean encoding basis `{a, b}`, together with the target Boolean functions `AND_m`, `DISJ_n`, and
`COMP_n` studied in [AlmanChattopadhyayWilliams2025].

## Main definitions

* `Cslib.Circuits.Boolean.ProbabilisticPoly.encodeBit`,
  `Cslib.Circuits.Boolean.ProbabilisticPoly.encodeBits`: Boolean encoding into any basis `{a, b}`
  of a commutative ring.
* `Cslib.Circuits.Boolean.ProbabilisticPoly.ProbPoly`: finite probability distribution over
  multivariate polynomials `MvPolynomial σ R`, with predicates `ProbPoly.SparsityLe`,
  `ProbPoly.DegreeLe`, `ProbPoly.errorProb`, `ProbPoly.ComputesWithError`, the uniform
  constructor `ProbPoly.uniform`, and `ProbPoly.ofFinDist` for a finite distribution of seeds.
* `Cslib.Circuits.Boolean.ProbabilisticPoly.distErrorProb`: the *distributional* error of one
  fixed polynomial against a distribution of inputs, as opposed to the *pointwise* error
  `ProbPoly.errorProb` of a random polynomial on one input.
* `Cslib.Circuits.Boolean.ProbabilisticPoly.orBool`,
  `Cslib.Circuits.Boolean.ProbabilisticPoly.andBool`,
  `Cslib.Circuits.Boolean.ProbabilisticPoly.disjBool`,
  `Cslib.Circuits.Boolean.ProbabilisticPoly.compBool`: `OR_m`, `AND_m`, `DISJ_n`, and `COMP_n`.

## Main results

* `Cslib.Circuits.Boolean.ProbabilisticPoly.ProbPoly.exists_le_of_sum_weight_mul_le`: averaging
  over the seeds of an event of positive mass.
* `Cslib.Circuits.Boolean.ProbabilisticPoly.ProbPoly.ComputesWithError.exists_distErrorProb_le`:
  from pointwise to distributional error: a random polynomial with pointwise error at most `ε`
  contains, for every distribution of inputs, a polynomial with distributional error at most `ε`.

## Implementation notes

* `ProbPoly` carries an explicit finite seed space `Seed` with real probability masses `weight`
  summing to `1`, rather than a `PMF`, so finite expectation and subcube double-counting arguments
  reduce directly to `Finset.sum` identities over `ℝ`.
* Complexity bounds (`SparsityLe`, `DegreeLe`) are quantified over the support (`P.weight ω ≠ 0`)
  rather than all seeds, matching standard worst-case support definitions of probabilistic
  polynomials.
* `encodeBit_false`, `encodeBit_true`, `encodeBit_zero_one`, and `encodeBits_apply` serve as the
  normal-form `@[simp]` interface for basis encodings across the submodules.

## References

* [J. Alman, A. Chattopadhyay, and R. R. Williams, *Sparsity Lower Bounds for Probabilistic
  Polynomials*][AlmanChattopadhyayWilliams2025]
-/

@[expose] public section

namespace Cslib.Circuits.Boolean.ProbabilisticPoly

open Finset BitString MvPolynomial

/-- Encode a Boolean value into a commutative ring `R` using `a` for `false` and `b` for `true`. -/
def encodeBit {R : Type*} (a b : R) (x : Bool) : R :=
  if x then b else a

/-- `encodeBit a b` sends `false` to `a`. -/
@[simp]
theorem encodeBit_false {R : Type*} (a b : R) : encodeBit a b false = a := rfl

/-- `encodeBit a b` sends `true` to `b`. -/
@[simp]
theorem encodeBit_true {R : Type*} (a b : R) : encodeBit a b true = b := rfl

/-- Over the standard `{0, 1}` basis, `encodeBit 0 1` agrees with `BitString.bitVal`. -/
@[simp]
theorem encodeBit_zero_one {R : Type*} [CommRing R] (x : Bool) :
    encodeBit (0 : R) 1 x = bitVal R x := by
  cases x <;> rfl

/-- Pointwise encoding of a Boolean vector `x : σ → Bool` into `σ → R` over basis `{a, b}`. -/
def encodeBits {R : Type*} {σ : Type*} (a b : R) (x : σ → Bool) : σ → R :=
  fun i => encodeBit a b (x i)

/-- Coordinate evaluation of `encodeBits`. -/
@[simp]
theorem encodeBits_apply {R : Type*} {σ : Type*} (a b : R) (x : σ → Bool) (i : σ) :
    encodeBits a b x i = encodeBit a b (x i) := rfl

/-- A finite probability distribution over multivariate polynomials in `MvPolynomial σ R`. -/
structure ProbPoly.{u, v, w} (R : Type u) [CommRing R] (σ : Type v) where
  /-- Finite sample space indexing the distribution. -/
  Seed : Type w
  /-- Finiteness of the sample space. -/
  fintypeSeed : Fintype Seed
  /-- Probability mass of each seed. -/
  weight : Seed → ℝ
  /-- All probability masses are nonnegative. -/
  weight_nonneg : ∀ ω, 0 ≤ weight ω
  /-- Total probability mass equals `1`. -/
  sum_weight_eq_one : ∑ ω, weight ω = 1
  /-- Polynomial selected at each seed. -/
  poly : Seed → MvPolynomial σ R

attribute [instance] ProbPoly.fintypeSeed

namespace ProbPoly

variable {R : Type*} [CommRing R] {σ : Type*}

/-- Every polynomial in the support of `P` has sparsity (nonzero monomial count) at most `S`. -/
def SparsityLe (P : ProbPoly R σ) (S : ℕ) : Prop :=
  ∀ ω, P.weight ω ≠ 0 → (P.poly ω).support.card ≤ S

/-- Every polynomial in the support of `P` has total degree at most `D`. -/
def DegreeLe (P : ProbPoly R σ) (D : ℕ) : Prop :=
  ∀ ω, P.weight ω ≠ 0 → (P.poly ω).totalDegree ≤ D

/-- Pointwise error probability of `P` on input `x` when computing `f` over basis `{a, b}`. -/
noncomputable def errorProb (P : ProbPoly R σ) (a b : R) (f : (σ → Bool) → Bool)
    (x : σ → Bool) : ℝ :=
  open Classical in
  ∑ ω, if MvPolynomial.eval (encodeBits a b x) (P.poly ω) = encodeBit a b (f x) then 0
    else P.weight ω

/-- `P` computes `f` over basis `{a, b}` with worst-case pointwise error at most `ε`. -/
def ComputesWithError (P : ProbPoly R σ) (a b : R) (f : (σ → Bool) → Bool) (ε : ℝ) : Prop :=
  ∀ x : σ → Bool, P.errorProb a b f x ≤ ε

/-- Uniform distribution over a nonempty finite family of polynomials. -/
noncomputable def uniform (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    (poly : Ω → MvPolynomial σ R) : ProbPoly R σ where
  Seed := Ω
  fintypeSeed := inferInstance
  weight := fun _ => (Fintype.card Ω : ℝ)⁻¹
  weight_nonneg := fun _ => by positivity
  sum_weight_eq_one := by
    have hpos : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hpos
  poly := poly

/-- The random polynomial `poly ω`, for a seed `ω` drawn from a finite distribution `D`. -/
def ofFinDist {Ω : Type*} [Fintype Ω] (D : Cslib.Probability.FinDist ℝ Ω)
    (poly : Ω → MvPolynomial σ R) : ProbPoly R σ where
  Seed := Ω
  fintypeSeed := inferInstance
  weight := D.pmf
  weight_nonneg := D.nonneg
  sum_weight_eq_one := D.sum_eq_one
  poly := poly

/-- **Averaging over an event of seeds.** If an event `G` of seeds has mass at least `q > 0` and
a nonnegative quantity `X` has mean at most `c`, then some seed of positive mass in `G` has
`X ω ≤ c / q`. -/
theorem exists_le_of_sum_weight_mul_le (P : ProbPoly R σ) (G : P.Seed → Prop) [DecidablePred G]
    {X : P.Seed → ℝ} (hX : ∀ ω, 0 ≤ X ω) {q c : ℝ} (hq : 0 < q)
    (hG : q ≤ ∑ ω ∈ Finset.univ with G ω, P.weight ω) (hc : ∑ ω, P.weight ω * X ω ≤ c) :
    ∃ ω, P.weight ω ≠ 0 ∧ G ω ∧ X ω ≤ c / q := by
  by_contra! h
  have hc0 : 0 ≤ c := (Finset.sum_nonneg fun ω _ => mul_nonneg (P.weight_nonneg ω) (hX ω)).trans hc
  obtain ⟨ω₀, hω₀, hw₀⟩ : ∃ ω ∈ Finset.univ.filter G, P.weight ω ≠ 0 := by
    by_contra! h0
    have : ∑ ω ∈ Finset.univ with G ω, P.weight ω = 0 := Finset.sum_eq_zero h0
    linarith
  have hlt : ∑ ω ∈ Finset.univ with G ω, P.weight ω * (c / q) <
      ∑ ω ∈ Finset.univ with G ω, P.weight ω * X ω := by
    refine Finset.sum_lt_sum (fun ω hω => ?_) ⟨ω₀, hω₀, ?_⟩
    · by_cases hw : P.weight ω = 0
      · simp [hw]
      · exact mul_le_mul_of_nonneg_left (h ω hw (Finset.mem_filter.1 hω).2).le (P.weight_nonneg ω)
    · exact mul_lt_mul_of_pos_left (h ω₀ hw₀ (Finset.mem_filter.1 hω₀).2)
        (lt_of_le_of_ne (P.weight_nonneg ω₀) (Ne.symm hw₀))
  have hsub : ∑ ω ∈ Finset.univ with G ω, P.weight ω * X ω ≤ ∑ ω, P.weight ω * X ω :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ω _ _ =>
      mul_nonneg (P.weight_nonneg ω) (hX ω)
  rw [← Finset.sum_mul] at hlt
  have : q * (c / q) ≤ (∑ ω ∈ Finset.univ with G ω, P.weight ω) * (c / q) :=
    mul_le_mul_of_nonneg_right hG (div_nonneg hc0 hq.le)
  rw [mul_div_cancel₀ _ hq.ne'] at this
  linarith

/-- Every worst-case error bound of a probabilistic polynomial is nonnegative. -/
theorem ComputesWithError.error_nonneg {P : ProbPoly R σ} {a b : R} {f : (σ → Bool) → Bool}
    {ε : ℝ} (herr : P.ComputesWithError a b f ε) : 0 ≤ ε :=
  (Finset.sum_nonneg fun ω _ => by
    split_ifs
    · exact le_rfl
    · exact P.weight_nonneg ω).trans (herr fun _ => false)

/-- On an input `x` with `f x = true`, the total weight of seeds whose polynomial fails to
evaluate to `b` on `x` is at most `ε`. -/
theorem ComputesWithError.sum_weight_eval_ne_le_of_true {P : ProbPoly R σ} {a b : R}
    {f : (σ → Bool) → Bool} {ε : ℝ} (herr : P.ComputesWithError a b f ε)
    {x : σ → Bool} (hfx : f x = true) :
    open Classical in
    ∑ ω : P.Seed,
      (if MvPolynomial.eval (encodeBits a b x) (P.poly ω) = b then (0 : ℝ) else P.weight ω) ≤
        ε := by
  have h := herr x
  rw [ProbPoly.errorProb, hfx, encodeBit_true] at h
  exact h

/-- On an input `x` with `f x = true`, the total weight of seeds whose polynomial evaluates to `b`
on `x` is at least `1 - ε`. -/
theorem ComputesWithError.one_sub_le_sum_weight_eval_eq_of_true {P : ProbPoly R σ} {a b : R}
    {f : (σ → Bool) → Bool} {ε : ℝ} (herr : P.ComputesWithError a b f ε)
    {x : σ → Bool} (hfx : f x = true) :
    open Classical in
    1 - ε ≤ ∑ ω ∈ Finset.univ with MvPolynomial.eval (encodeBits a b x) (P.poly ω) = b,
      P.weight ω := by
  classical
  have hbad := herr.sum_weight_eval_ne_le_of_true hfx
  have hsplit : ∑ ω : P.Seed, P.weight ω =
      (∑ ω ∈ Finset.univ with MvPolynomial.eval (encodeBits a b x) (P.poly ω) = b,
        P.weight ω) +
        ∑ ω : P.Seed,
          (if MvPolynomial.eval (encodeBits a b x) (P.poly ω) = b then (0 : ℝ)
            else P.weight ω) := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : MvPolynomial.eval (encodeBits a b x) (P.poly ω) = b <;> simp [h]
  exact sub_le_iff_le_add.2
    ((P.sum_weight_eq_one.symm.trans hsplit).le.trans (add_le_add le_rfl hbad))

end ProbPoly

open Classical in
/-- The *distributional* error of one fixed polynomial `Q` computing `f` over the basis `{a, b}`:
the probability that it is wrong on an input drawn from `ν`. -/
noncomputable def distErrorProb {R : Type*} [CommRing R] {σ : Type*} [Fintype (σ → Bool)]
    (ν : Cslib.Probability.FinDist ℝ (σ → Bool)) (Q : MvPolynomial σ R) (a b : R)
    (f : (σ → Bool) → Bool) : ℝ :=
  ν.prob fun x => MvPolynomial.eval (encodeBits a b x) Q ≠ encodeBit a b (f x)

/-- **From pointwise to distributional error.** If a random polynomial is wrong with probability
at most `ε` on every input, then for every distribution `ν` of inputs some polynomial in its
support is wrong with probability at most `ε` on an input drawn from `ν`. -/
theorem ProbPoly.ComputesWithError.exists_distErrorProb_le {R : Type*} [CommRing R] {σ : Type*}
    [Fintype (σ → Bool)] {P : ProbPoly R σ} {a b : R} {f : (σ → Bool) → Bool} {ε : ℝ}
    (herr : P.ComputesWithError a b f ε) (ν : Cslib.Probability.FinDist ℝ (σ → Bool)) :
    ∃ ω, P.weight ω ≠ 0 ∧ distErrorProb ν (P.poly ω) a b f ≤ ε := by
  classical
  -- The mean distributional error is the mean pointwise error.
  have hmean : ∑ ω, P.weight ω * distErrorProb ν (P.poly ω) a b f ≤ ε :=
    calc ∑ ω, P.weight ω * distErrorProb ν (P.poly ω) a b f
        = ∑ x, ν.pmf x * P.errorProb a b f x := by
          simp only [distErrorProb, Cslib.Probability.FinDist.prob, ProbPoly.errorProb,
            Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun ω _ => ?_
          split_ifs <;> simp_all [mul_comm]
      _ ≤ ∑ x, ν.pmf x * ε :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (herr x) (ν.nonneg x)
      _ = ε := by rw [← Finset.sum_mul, ν.sum_eq_one, one_mul]
  obtain ⟨ω, hω, -, hle⟩ := P.exists_le_of_sum_weight_mul_le (fun _ => True)
    (X := fun ω => distErrorProb ν (P.poly ω) a b f) (fun ω => ν.prob_nonneg _) one_pos
    (by simp [P.sum_weight_eq_one]) hmean
  exact ⟨ω, hω, by simpa using hle⟩

/-- The `m`-variable disjunction `OR_m`. -/
def orBool (m : ℕ) (x : BitString m) : Bool :=
  decide (∃ i : Fin m, x i = true)

/-- The `m`-variable conjunction `AND_m`. -/
def andBool (m : ℕ) (x : BitString m) : Bool :=
  decide (∀ i : Fin m, x i = true)

/-- The `n`-bit set disjointness function `DISJ_n(x, y) = ∀ i, ¬(x_i ∧ y_i)` on `Fin n ⊕ Fin n`. -/
def disjBool (n : ℕ) (z : (Fin n ⊕ Fin n) → Bool) : Bool :=
  decide (∀ i : Fin n, !(z (.inl i) && z (.inr i)))

/-- The `n`-bit bitwise complements function `COMP_n(x, y) = ∀ i, x_i ≠ y_i` on `Fin n ⊕ Fin n`. -/
def compBool (n : ℕ) (z : (Fin n ⊕ Fin n) → Bool) : Bool :=
  decide (∀ i : Fin n, z (.inl i) ≠ z (.inr i))

end Cslib.Circuits.Boolean.ProbabilisticPoly
