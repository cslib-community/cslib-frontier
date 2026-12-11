/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
public import CslibFrontier.Computability.QueryComplexity.DegreeSeparation
public import CslibFrontier.Foundations.BooleanAnalysis.MonomialSparsity
import CslibFrontier.Computability.QueryComplexity.ApproximateDegree.Or
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sparsity and approximate sparsity of Boolean functions

For a Boolean function `f : BooleanFunction n`, its *sparsity* `QueryComplexity.sparsity f` is
the number of nonzero non-constant monomials in its real multilinear polynomial representation
`f(x) = ∑_{S ⊆ [n]} α_S x_S`, and its *`ε`-approximate sparsity* `approxSparsity ε f` is the
minimum sparsity of a real-valued function `g : BitString n → ℝ` satisfying `|g(x) - f(x)| ≤ ε`
for every `x` ([ChattopadhyayDahiyaLovett2026]; [McGuire2026], Sections 1 and 2.2).

Just as `QueryComplexity.approxDegree` relates to `QueryComplexity.degree`
(`CslibFrontier.Computability.QueryComplexity.ApproximateDegree`), `approxSparsity` is attained
for every `ε ≥ 0` (`exists_approxSparsity`), agrees with exact `sparsity` at `ε = 0`
(`approxSparsity_zero`), decreases with `ε` (`approxSparsity_antitone`), vanishes for `ε ≥ 1 / 2`
(`approxSparsity_eq_zero_of_le`), is invariant under output negation (`sparsity_not`,
`approxSparsity_not`), and is bounded by the degree via the count of monomials of degree at most
`adeg_ε(f)` (`approxSparsity_le_pow_approxDegree`).

We also record the concrete sparsity bounds for the two sharpness witnesses discussed in
[McGuire2026], Section 2.2:
* Disjunction `OR_n = threshold n 1`:
  `approxSparsity (1 / 3) (threshold n 1) ≤ (n + 1) ^ (√(2n) + 1)` via Nisan–Szegedy's `O(√n)`
  approximate-degree upper bound.
* Iterated Kushilevitz function `kushilevitzIter t`: `sparsity (kushilevitzIter t) ≤ 42 ^ (3 ^ t)`
  via composition of degree-`3` polynomials.

## Main definitions

* `Cslib.QueryComplexity.sparsity`: exact monomial sparsity `spar(f)`.
* `Cslib.QueryComplexity.monomialL1Norm`: monomial `ℓ₁`-norm `‖f‖₁ = ∑_S |α_S|`.
* `Cslib.QueryComplexity.approxSparsity`: `ε`-approximate sparsity `spar̃_ε(f)`.

## Main results

* `Cslib.QueryComplexity.exists_approxSparsity`: `approxSparsity ε f` is attained.
* `Cslib.QueryComplexity.approxSparsity_zero`: `spar̃_0(f) = spar(f)`.
* `Cslib.QueryComplexity.approxSparsity_le_sparsity`: `spar̃_ε(f) ≤ spar(f)`.
* `Cslib.QueryComplexity.approxSparsity_antitone`: `spar̃_ε(f)` decreases as `ε` grows.
* `Cslib.QueryComplexity.approxSparsity_eq_zero_of_le`: `spar̃_ε(f) = 0` for `ε ≥ 1 / 2`.
* `Cslib.QueryComplexity.one_le_approxSparsity_of_nonconst`: non-constant `f` has `spar̃_ε(f) ≥ 1`
  whenever `2 ε < 1`.
* `Cslib.QueryComplexity.sparsity_le_pow_degree`,
  `Cslib.QueryComplexity.approxSparsity_le_pow_approxDegree`: sparsity bounds from degree.
* `Cslib.QueryComplexity.approxSparsity_threshold_one_right_le`: `O(√n log n)` log approximate
  sparsity for `OR_n`.
* `Cslib.QueryComplexity.sparsity_kushilevitzIter_le`: `2^{O(3^t)}` sparsity bound for
  `kushilevitzIter t`.

## References

* [S. McGuire, *Dimension-free log-rank for lifting AND-functions*][McGuire2026]
* [A. Chattopadhyay, Y. Dahiya, S. Lovett, *Restriction trees for sparsity and
  applications*][ChattopadhyayDahiyaLovett2026]
* [N. Nisan, M. Szegedy, *On the degree of Boolean functions as real polynomials*][NisanSzegedy1994]
* [N. Nisan, A. Wigderson, *On rank vs. communication complexity*][NisanWigderson1995]
-/

public section

open scoped NNReal

namespace Cslib.QueryComplexity

open BitString Finset

variable {n : ℕ}

/-- The monomial sparsity `spar(f)` of a Boolean function `f : BooleanFunction n`: the number of
nonzero non-constant monomials in its real multilinear representation ([McGuire2026], Section 1). -/
@[expose] noncomputable def sparsity (f : BooleanFunction n) : ℕ :=
  BitString.monomialSparsity fun x => bitVal ℝ (f x)

/-- The monomial `ℓ₁`-norm `‖f‖₁ = ∑_S |α_S|` of a Boolean function `f` ([McGuire2026],
Section 1). -/
@[expose] noncomputable def monomialL1Norm (f : BooleanFunction n) : ℝ :=
  BitString.monomialL1Norm fun x => bitVal ℝ (f x)

/-- The `ε`-approximate sparsity `spar̃_ε(f)` of a Boolean function `f`: the minimum monomial
sparsity of a real function `g : BitString n → ℝ` within `ε` of `f` on every input
([ChattopadhyayDahiyaLovett2026]; [McGuire2026], Section 2.2). The exact representation
`bitVal ℝ ∘ f` witnesses feasibility for every `ε ≥ 0`. -/
@[expose] noncomputable def approxSparsity (ε : ℝ≥0) (f : BooleanFunction n) : ℕ :=
  sInf {s : ℕ | ∃ g : BitString n → ℝ,
    BitString.monomialSparsity g ≤ s ∧ ∀ x, |g x - bitVal ℝ (f x)| ≤ ε}

/-- Any real `ε`-approximator `g` of `f` bounds `approxSparsity ε f` by `monomialSparsity g`. -/
theorem approxSparsity_le_of_approx {ε : ℝ≥0} {f : BooleanFunction n} {g : BitString n → ℝ}
    (hg : ∀ x, |g x - bitVal ℝ (f x)| ≤ ε) :
    approxSparsity ε f ≤ BitString.monomialSparsity g :=
  Nat.sInf_le ⟨g, le_rfl, hg⟩

/-- `approxSparsity ε f` is attained by a real `ε`-approximator of sparsity at most
`approxSparsity ε f` (in fact equal to it). -/
theorem exists_approxSparsity (ε : ℝ≥0) (f : BooleanFunction n) :
    ∃ g : BitString n → ℝ,
      BitString.monomialSparsity g = approxSparsity ε f ∧
      ∀ x, |g x - bitVal ℝ (f x)| ≤ ε := by
  have hne : {s : ℕ | ∃ g : BitString n → ℝ,
      BitString.monomialSparsity g ≤ s ∧ ∀ x, |g x - bitVal ℝ (f x)| ≤ ε}.Nonempty :=
    ⟨sparsity f, fun x => bitVal ℝ (f x), le_rfl, fun x => by simp⟩
  obtain ⟨g, hle, happrox⟩ := Nat.sInf_mem hne
  exact ⟨g, le_antisymm hle (approxSparsity_le_of_approx happrox), happrox⟩

/-- `spar̃_ε(f) ≤ spar(f)`. -/
theorem approxSparsity_le_sparsity (ε : ℝ≥0) (f : BooleanFunction n) :
    approxSparsity ε f ≤ sparsity f :=
  approxSparsity_le_of_approx fun x => by simp

/-- Exact representation: `spar̃_0(f) = spar(f)`. -/
@[simp]
theorem approxSparsity_zero (f : BooleanFunction n) : approxSparsity 0 f = sparsity f := by
  refine le_antisymm (approxSparsity_le_sparsity 0 f) ?_
  obtain ⟨g, hsg, happrox⟩ := exists_approxSparsity 0 f
  have hEq : g = fun x => bitVal ℝ (f x) :=
    funext fun x => sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using happrox x))
  rw [← hsg, hEq, sparsity]

/-- `spar̃_ε(f)` decreases as the error budget `ε` grows. -/
theorem approxSparsity_antitone {ε δ : ℝ≥0} (hεδ : ε ≤ δ) (f : BooleanFunction n) :
    approxSparsity δ f ≤ approxSparsity ε f := by
  obtain ⟨g, hsg, happrox⟩ := exists_approxSparsity ε f
  rw [← hsg]
  exact approxSparsity_le_of_approx fun x => (happrox x).trans hεδ

/-- For `ε ≥ 1 / 2`, the constant `1 / 2` approximates every Boolean function, so
`spar̃_ε(f) = 0`. -/
theorem approxSparsity_eq_zero_of_le {ε : ℝ≥0} (hε : (1 / 2 : ℝ) ≤ ε) (f : BooleanFunction n) :
    approxSparsity ε f = 0 := by
  have h0 : BitString.monomialSparsity (fun _ : BitString n => (1 / 2 : ℝ)) = 0 :=
    (monomialSparsity_eq_zero_iff _).mpr fun _ _ => rfl
  refine Nat.le_zero.mp (h0 ▸ approxSparsity_le_of_approx fun x => ?_)
  cases f x <;> norm_num [abs_of_pos, hε]

/-- `spar(f) = 0` if and only if `f` is constant. -/
theorem sparsity_eq_zero_iff (f : BooleanFunction n) :
    sparsity f = 0 ↔ ∀ x y : BitString n, f x = f y := by
  rw [sparsity, monomialSparsity_eq_zero_iff]
  constructor
  · intro h x y
    have hxy := h x y
    cases hx : f x <;> cases hy : f y <;> simp_all
  · intro h x y
    rw [h x y]

/-- Negating the output of a Boolean function preserves its sparsity. -/
theorem sparsity_not (f : BooleanFunction n) : sparsity (fun x => !f x) = sparsity f :=
  monomialSparsity_bitVal_not f

/-- Negating the output of a Boolean function preserves its `ε`-approximate sparsity. -/
theorem approxSparsity_not (ε : ℝ≥0) (f : BooleanFunction n) :
    approxSparsity ε (fun x => !f x) = approxSparsity ε f := by
  have key (h : BooleanFunction n) : approxSparsity ε h ≤ approxSparsity ε (fun x => !h x) := by
    obtain ⟨g, hsg, happrox⟩ := exists_approxSparsity ε (fun x => !h x)
    rw [← hsg, ← monomialSparsity_const_sub (1 : ℝ) g]
    refine approxSparsity_le_of_approx fun x => ?_
    have hx := happrox x
    rw [bitVal_not, ← abs_neg] at hx
    convert hx using 2
    ring
  refine le_antisymm ?_ (key f)
  simpa only [Bool.not_not] using key fun x => !f x

/-- Any non-constant Boolean function has `spar̃_ε(f) ≥ 1` whenever `2 ε < 1` ([McGuire2026],
Section 5, proof of Theorem 4). -/
theorem one_le_approxSparsity_of_nonconst {ε : ℝ≥0} (hε : 2 * (ε : ℝ) < 1)
    {f : BooleanFunction n} (hnc : ∃ x y, f x ≠ f y) :
    1 ≤ approxSparsity ε f := by
  obtain ⟨g, hsg, happrox⟩ := exists_approxSparsity ε f
  rw [← hsg]
  by_contra hlt
  have h0 : BitString.monomialSparsity g = 0 := by omega
  have hconst := (monomialSparsity_eq_zero_iff g).mp h0
  obtain ⟨x, y, hxy⟩ := hnc
  have hx := happrox x
  have hy := happrox y
  rw [hconst y x] at hy
  cases hfx : f x <;> cases hfy : f y <;> simp_all
  · have h1 := abs_sub_le (bitVal ℝ false) (g x) (bitVal ℝ true)
    rw [abs_sub_comm (bitVal ℝ false) (g x)] at h1
    simp only [bitVal_false, bitVal_true, zero_sub, sub_zero, abs_neg, abs_one] at h1
    linarith
  · have h1 := abs_sub_le (bitVal ℝ true) (g x) (bitVal ℝ false)
    rw [abs_sub_comm (bitVal ℝ true) (g x)] at h1
    simp only [bitVal_false, bitVal_true, sub_zero, abs_one] at h1
    linarith

/-- Sparsity is bounded by the degree: `spar(f) ≤ (n + 1) ^ deg(f)`. -/
theorem sparsity_le_pow_degree (f : BooleanFunction n) :
    sparsity f ≤ (n + 1) ^ degree f := by
  have hdeg : (fun x => bitVal ℝ (f x)) ∈ lowDegree ℝ (Fin n) (degree f) :=
    degree_le_iff_mem_lowDegree.mp le_rfl
  unfold sparsity
  simpa only [Fintype.card_fin] using monomialSparsity_le_pow_of_mem_lowDegree hdeg

/-- Approximate sparsity is bounded by approximate degree: `spar̃_ε(f) ≤ (n + 1) ^ adeg_ε(f)`
([McGuire2026], Section 2.2). -/
theorem approxSparsity_le_pow_approxDegree (ε : ℝ≥0) (f : BooleanFunction n) :
    approxSparsity ε f ≤ (n + 1) ^ approxDegree ε f := by
  obtain ⟨p, hp, happrox⟩ := exists_mem_lowDegree_approxDegree (ε := ε) (f := f)
  exact (approxSparsity_le_of_approx happrox).trans
    (by simpa only [Fintype.card_fin] using monomialSparsity_le_pow_of_mem_lowDegree hp)

/-- **Approximate sparsity of disjunction** ([McGuire2026], Section 2.2): combining the
Nisan–Szegedy `O(√n)` approximate-degree bound for `OR_n` (`threshold n 1`) with the degree bound
on monomial count yields `spar̃_{1/3}(OR_n) ≤ (n + 1) ^ (⌊√(2n)⌋ + 1)`. -/
theorem approxSparsity_threshold_one_right_le (n : ℕ) :
    approxSparsity (1 / 3) (threshold n 1) ≤ (n + 1) ^ (Nat.sqrt (2 * n) + 1) := by
  refine (approxSparsity_le_pow_approxDegree (1 / 3) (threshold n 1)).trans ?_
  exact Nat.pow_le_pow_right (Nat.succ_pos n) (approxDegree_threshold_one_right_le_sqrt (n := n))

/-- **Sparsity of the iterated Kushilevitz function** ([McGuire2026], Section 2.2):
the `t`-fold iterated composition `kushilevitzIter t` on `6 ^ t` variables has monomial support
size at most `42 ^ (3 ^ t)` (hence `spar(kushilevitzIter t) ≤ 42 ^ (3 ^ t)`). -/
theorem sparsity_kushilevitzIter_le (t : ℕ) :
    sparsity (kushilevitzIter t) ≤ 42 ^ (3 ^ t) := by
  suffices h :
      #(monomialSupport fun x => bitVal ℝ (kushilevitzIter t x)) ≤ 42 ^ ((3 ^ t - 1) / 2) by
    refine (monomialSparsity_le_card_monomialSupport _).trans (h.trans ?_)
    exact Nat.pow_le_pow_right (by norm_num) ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
  have hk6_deg : (fun x : BitString 6 => bitVal ℝ (kushilevitz6 x)) ∈ lowDegree ℝ (Fin 6) 3 :=
    degree_le_iff_mem_lowDegree.mp degree_kushilevitz6.le
  have hk6_supp : #(monomialSupport fun x : BitString 6 => bitVal ℝ (kushilevitz6 x)) ≤ 42 := by
    have hle := card_monomialSupport_le_sum_choose_of_mem_lowDegree hk6_deg
    have h42 : ∑ k ∈ range 4, Nat.choose 6 k = 42 := by decide
    rw [Fintype.card_fin] at hle
    exact hle.trans_eq h42
  induction t with
  | zero =>
    have hdeg0 : (fun x : BitString (6 ^ 0) => bitVal ℝ (kushilevitzIter 0 x)) =
        monomial ℝ ({⟨0, Nat.one_pos⟩} : Finset (Fin (6 ^ 0))) := by
      funext x
      rw [kushilevitzIter_zero, monomial_singleton]
    have hsub : monomialSupport (monomial ℝ ({⟨0, Nat.one_pos⟩} : Finset (Fin (6 ^ 0)))) ⊆
        {({⟨0, Nat.one_pos⟩} : Finset (Fin (6 ^ 0)))} := fun S hS => by
      rw [mem_monomialSupport, monomialCoeff_monomial] at hS
      rw [mem_singleton]
      by_contra hne
      exact hS (ite_eq_right (Ne.symm hne))
    have hcard :
        #(monomialSupport fun x : BitString (6 ^ 0) => bitVal ℝ (kushilevitzIter 0 x)) ≤ 1 := by
      rw [hdeg0]
      exact (card_le_card hsub).trans_eq (card_singleton _)
    exact hcard.trans (by norm_num)
  | succ t ih =>
    have hcomp := card_monomialSupport_comp_le (R := ℝ)
      (fun y : BitString 6 => bitVal ℝ (kushilevitz6 y))
      (fun j : Fin 6 => fun x : BitString (6 ^ (t + 1)) =>
        kushilevitzIter t fun i : Fin (6 ^ t) => x (finProdFinEquiv (i, j)))
    have hslice (j : Fin 6) :
        #(monomialSupport fun x : BitString (6 ^ (t + 1)) =>
          bitVal ℝ (kushilevitzIter t fun i : Fin (6 ^ t) => x (finProdFinEquiv (i, j)))) ≤
          42 ^ ((3 ^ t - 1) / 2) := by
      let e : Fin (6 ^ t) ↪ Fin (6 ^ (t + 1)) :=
        ⟨fun i => finProdFinEquiv (i, j), fun _ _ h =>
          congrArg Prod.fst (finProdFinEquiv.injective h)⟩
      exact (card_monomialSupport_comp_embedding_le e fun y =>
        bitVal ℝ (kushilevitzIter t y)).trans ih
    have hprod_le (T : Finset (Fin 6))
        (hT : T ∈ monomialSupport fun y : BitString 6 => bitVal ℝ (kushilevitz6 y)) :
        ∏ j ∈ T, #(monomialSupport fun x : BitString (6 ^ (t + 1)) =>
          bitVal ℝ (kushilevitzIter t fun i : Fin (6 ^ t) => x (finProdFinEquiv (i, j)))) ≤
        (42 ^ ((3 ^ t - 1) / 2)) ^ 3 := by
      have hcardT : #T ≤ 3 := by
        by_contra hlt
        exact (mem_monomialSupport.mp hT)
          (subsetMobius_eq_zero_of_mem_lowDegree hk6_deg (Nat.lt_of_not_ge hlt))
      calc ∏ j ∈ T, #(monomialSupport fun x : BitString (6 ^ (t + 1)) =>
            bitVal ℝ (kushilevitzIter t fun i : Fin (6 ^ t) => x (finProdFinEquiv (i, j))))
          ≤ ∏ _j ∈ T, 42 ^ ((3 ^ t - 1) / 2) :=
            Finset.prod_le_prod fun j _ => hslice j
        _ = (42 ^ ((3 ^ t - 1) / 2)) ^ #T := by simp
        _ ≤ (42 ^ ((3 ^ t - 1) / 2)) ^ 3 :=
            Nat.pow_le_pow_right (by positivity) hcardT
    have hsum :
        ∑ T ∈ monomialSupport (fun y : BitString 6 => bitVal ℝ (kushilevitz6 y)),
          ∏ j ∈ T, #(monomialSupport fun x : BitString (6 ^ (t + 1)) =>
            bitVal ℝ (kushilevitzIter t fun i : Fin (6 ^ t) => x (finProdFinEquiv (i, j)))) ≤
        42 * (42 ^ ((3 ^ t - 1) / 2)) ^ 3 := by
      calc _ ≤ ∑ _T ∈ monomialSupport (fun y : BitString 6 => bitVal ℝ (kushilevitz6 y)),
              (42 ^ ((3 ^ t - 1) / 2)) ^ 3 := Finset.sum_le_sum hprod_le
        _ = #(monomialSupport fun y : BitString 6 => bitVal ℝ (kushilevitz6 y)) *
              (42 ^ ((3 ^ t - 1) / 2)) ^ 3 := by simp
        _ ≤ 42 * (42 ^ ((3 ^ t - 1) / 2)) ^ 3 := Nat.mul_le_mul_right _ hk6_supp
    have hexp_eq : 42 * (42 ^ ((3 ^ t - 1) / 2)) ^ 3 = 42 ^ ((3 ^ (t + 1) - 1) / 2) := by
      rw [← pow_mul, ← pow_succ']
      congr 1
      have hodd : ∀ k : ℕ, 3 ^ k % 2 = 1 := fun k => by
        induction k with
        | zero => rfl
        | succ k ihk => rw [pow_succ]; omega
      have hodd_t := hodd t
      have hge1 : 1 ≤ 3 ^ t := Nat.one_le_pow t 3 (by norm_num)
      rw [pow_succ]
      omega
    have hfun : (fun x : BitString (6 ^ (t + 1)) => bitVal ℝ (kushilevitzIter (t + 1) x)) =
        fun x => bitVal ℝ (kushilevitz6 fun j : Fin 6 =>
          kushilevitzIter t fun i : Fin (6 ^ t) => x (finProdFinEquiv (i, j))) :=
      funext fun x => congrArg (bitVal ℝ) (kushilevitzIter_succ t x)
    rw [hfun]
    exact hcomp.trans (hsum.trans_eq hexp_eq)

end Cslib.QueryComplexity
